#include "types.h"
#include "param.h"
#include "memlayout.h"
#include "riscv.h"
#include "spinlock.h"
#include "proc.h"
#include "defs.h"
#include "elf.h"
#include "fs.h"
#include "sleeplock.h"
#include "file.h"
#include "stat.h"
#include <stdbool.h>

static int loadseg(pde_t *, uint64, struct inode *, uint, uint);

// map ELF permissions to PTE permission bits.
int
flags2perm(int flags)
{
  int perm = 0;
  if (flags & 0x1)
    perm = PTE_X;
  if (flags & 0x2)
    perm |= PTE_W;
  return perm;
}

// utility function for shebang (#!...) defining
static bool
has_shebang(struct inode *ip)
{
  char buf[2];
  int n = readi(ip, 0, (uint64)buf, 0, sizeof(buf));

  return n == sizeof(buf) && buf[0] == '#' && buf[1] == '!';
}

// utility function for interpreter path search shebang
static char *
readinterp(struct inode *ip, char line[MAXPATH], uint *offset)
{
  int n = readi(ip, 0, (uint64)line, 2, MAXPATH);
  if (n <= 0)
    return 0;

  int start = 0;
  while (start < n && (line[start] == ' ' || line[start] == '\t'))
    start++;

  int end = start;
  while (end < n && line[end] != ' ' && line[end] != '\t' &&
         line[end] != '\r' && line[end] != '\n' && line[end] != '\0')
    end++;

  int rest = end;
  while (rest < n &&
         (line[rest] == ' ' || line[rest] == '\t' || line[rest] == '\r'))
    rest++;
  if (end == start || rest == MAXPATH || (rest < n && line[rest] != '\n'))
    return 0;

  if (offset)
    *offset = 2 + rest + (rest < n);
  line[end] = '\0';
  return line + start;
}

// read-only open of the current script, start after its shebang
uint
scriptoffset(struct inode *ip)
{
  char line[MAXPATH];
  uint offset;

  if (ip == myproc()->script && has_shebang(ip) && readinterp(ip, line, &offset))
    return offset;
  return 0;
}

//
// the implementation of the exec() system call
//
int
kexec(char *path, char **argv)
{
  char *s, *last;
  int i, off;
  uint64 argc, sz = 0, sp, ustack[MAXARG], stackbase;
  struct elfhdr elf;
  struct inode *ip, *script = 0;
  struct proghdr ph;
  pagetable_t pagetable = 0, oldpagetable;
  struct proc *p = myproc();

  // buffer for string after #! - interpreter path stred here
  char interpline[MAXPATH];

  // argv interprete: path, script path, script args
  char *scriptargv[MAXARG];

  begin_op();

  // Open the executable file.
  if ((ip = namei(path)) == 0) {
    end_op();
    return -1;
  }
  ilock(ip);

  if (ip->type == T_FILE && has_shebang(ip)) {
    // get interpreter path
    char *interp = readinterp(ip, interpline, 0);
    if (interp == 0)
      goto bad;

    // get interpreter name & script path
    int nargs = 2;
    scriptargv[0] = interp;
    scriptargv[1] = path;

    for (int j = argv[0] ? 1 : 0; argv[j]; j++) {
      if (nargs == NELEM(scriptargv) - 1)
        goto bad;
      scriptargv[nargs++] = argv[j];
    }
    scriptargv[nargs] = 0;

    script = ip;
    iunlock(script);

    // keep the script referenced while loading its interpreter
    if ((ip = namei(interp)) == 0) {
      iput(script);
      end_op();
      return -1;
    }

    ilock(ip);
    argv = scriptargv;
  }

  // Read the ELF header.
  if (readi(ip, 0, (uint64)&elf, 0, sizeof(elf)) != sizeof(elf))
    goto bad;

  // Is this really an ELF file?
  if (elf.magic != ELF_MAGIC)
    goto bad;

  if ((pagetable = proc_pagetable(p)) == 0)
    goto bad;

  // Load program into memory.
  for (i = 0, off = elf.phoff; i < elf.phnum; i++, off += sizeof(ph)) {
    if (readi(ip, 0, (uint64)&ph, off, sizeof(ph)) != sizeof(ph))
      goto bad;
    if (ph.type != ELF_PROG_LOAD)
      continue;
    if (ph.memsz < ph.filesz)
      goto bad;
    if (ph.vaddr + ph.memsz < ph.vaddr)
      goto bad;
    if (ph.vaddr % PGSIZE != 0)
      goto bad;
    uint64 sz1;
    if ((sz1 = uvmalloc(pagetable, sz, ph.vaddr + ph.memsz,
                        flags2perm(ph.flags))) == 0)
      goto bad;
    sz = sz1;
    if (loadseg(pagetable, ph.vaddr, ip, ph.off, ph.filesz) < 0)
      goto bad;
  }
  iunlockput(ip);
  end_op();
  ip = 0;

  p = myproc();
  uint64 oldsz = p->sz;

  // Allocate some pages at the next page boundary.
  // Make the first inaccessible as a stack guard.
  // Use the rest as the user stack.
  sz = PGROUNDUP(sz);
  uint64 sz1;
  if ((sz1 = uvmalloc(pagetable, sz, sz + (USERSTACK + 1) * PGSIZE, PTE_W)) ==
      0)
    goto bad;
  sz = sz1;
  uvmclear(pagetable, sz - (USERSTACK + 1) * PGSIZE);
  sp = sz;
  stackbase = sp - USERSTACK * PGSIZE;

  // Copy argument strings into new stack, remember their
  // addresses in ustack[].
  for (argc = 0; argv[argc]; argc++) {
    sp -= strlen(argv[argc]) + 1;
    sp -= sp % 16; // riscv sp must be 16-byte aligned
    if (sp < stackbase)
      goto bad;
    if (copyout(pagetable, sz, sp, argv[argc], strlen(argv[argc]) + 1) < 0)
      goto bad;
    ustack[argc] = sp;
  }
  ustack[argc] = 0;

  // push a copy of ustack[], the array of argv[] pointers.
  sp -= (argc + 1) * sizeof(uint64);
  sp -= sp % 16;
  if (sp < stackbase)
    goto bad;
  if (copyout(pagetable, sz, sp, (char *)ustack, (argc + 1) * sizeof(uint64)) <
      0)
    goto bad;

  if (p->script) {
    begin_op();
    iput(p->script);
    end_op();
  }
  p->script = script;

  // a0 and a1 contain arguments to user main(argc, argv)
  // argc is returned via the system call return
  // value, which goes in a0.
  p->trapframe->a1 = sp;

  // Save program name for debugging.
  for (last = s = path; *s; s++)
    if (*s == '/')
      last = s + 1;
  safestrcpy(p->name, last, sizeof(p->name));

  // Commit to the user image.
  oldpagetable = p->pagetable;
  p->pagetable = pagetable;
  p->sz = sz;
  p->trapframe->epc = elf.entry; // initial program counter = ulib.c:start()
  p->trapframe->sp = sp;         // initial stack pointer
  proc_freepagetable(oldpagetable, oldsz);

  return argc; // this ends up in a0, the first argument to main(argc, argv)

bad:
  if (pagetable)
    proc_freepagetable(pagetable, sz);
  if (ip) {
    iunlockput(ip);
    end_op();
  }
  if (script) {
    begin_op();
    iput(script);
    end_op();
  }
  return -1;
}

// Load an ELF program segment into pagetable at virtual address va.
// va must be page-aligned
// and the pages from va to va+sz must already be mapped.
// Returns 0 on success, -1 on failure.
static int
loadseg(pagetable_t pagetable, uint64 va, struct inode *ip, uint offset,
        uint sz)
{
  uint i, n;
  uint64 pa;

  for (i = 0; i < sz; i += PGSIZE) {
    pa = walkaddr(pagetable, va + i);
    if (pa == 0)
      panic("loadseg: address should exist");
    if (sz - i < PGSIZE)
      n = sz - i;
    else
      n = PGSIZE;
    if (readi(ip, 0, (uint64)pa, offset + i, n) != n)
      return -1;
  }

  return 0;
}
