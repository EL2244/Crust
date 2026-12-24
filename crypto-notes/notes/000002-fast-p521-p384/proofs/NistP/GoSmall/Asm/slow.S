#include "fastp_asm.h"
/* Written by dump.py from the bytes that go1.27.5 linked for linux; do not edit. */
FASTP_TEXT go_small
Lgo_drainslowly:
  push %rbp
  mov %rsp,%rbp
  sub $0x200,%rsp
  movq 0x210(%rsp),%xmm0
  movq %xmm0,%rax
  mov $0x40,%ecx
  nopw 0x0(%rax,%rax,1)
  nopw 0x0(%rax,%rax,1)
  nopw 0x0(%rax,%rax,1)
  nopl 0x0(%rax)
Lgo_drainslowly_0:
  movq $0x0,-0x8(%rsp,%rcx,8)
  dec %ecx
  jne Lgo_drainslowly_0
  movq $0x0,(%rax)
  add $0x200,%rsp
  pop %rbp
  ret
