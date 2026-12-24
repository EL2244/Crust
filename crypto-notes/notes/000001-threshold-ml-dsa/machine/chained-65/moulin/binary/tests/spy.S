/* Saves all registers at entries, callbacks and returns, and calls spy.c on a stack of its own. */
.text
#if defined(__x86_64__)
.macro SAVE to
  mov %rax, \to+0(%rip); mov %rcx, \to+8(%rip); mov %rdx, \to+16(%rip); mov %rbx, \to+24(%rip)
  mov %rsp, \to+32(%rip); mov %rbp, \to+40(%rip); mov %rsi, \to+48(%rip); mov %rdi, \to+56(%rip)
  mov %r8, \to+64(%rip); mov %r9, \to+72(%rip); mov %r10, \to+80(%rip); mov %r11, \to+88(%rip)
  mov %r12, \to+96(%rip); mov %r13, \to+104(%rip); mov %r14, \to+112(%rip); mov %r15, \to+120(%rip)
  lea spy_alt+262144(%rip), %rsp
  pushfq; popq \to+128(%rip)
  mov $-1, %eax; mov $0, %edx; and $0xff, %eax; xsave spy_xs(%rip)
.endm
.macro LOAD from
  mov $0xff, %eax; mov $0, %edx; xrstor spy_xs(%rip)
  pushq \from+128(%rip); popfq
  mov \from+0(%rip), %rax; mov \from+8(%rip), %rcx; mov \from+16(%rip), %rdx; mov \from+24(%rip), %rbx
  mov \from+40(%rip), %rbp; mov \from+48(%rip), %rsi; mov \from+56(%rip), %rdi
  mov \from+64(%rip), %r8; mov \from+72(%rip), %r9; mov \from+80(%rip), %r10; mov \from+88(%rip), %r11
  mov \from+96(%rip), %r12; mov \from+104(%rip), %r13; mov \from+112(%rip), %r14; mov \from+120(%rip), %r15
  mov \from+32(%rip), %rsp
.endm
.macro WRAP name
.globl __wrap_moulin_\name
.type __wrap_moulin_\name,@function
__wrap_moulin_\name:
  endbr64
  lea __real_moulin_\name(%rip), %rax
  mov %rax, spy_target(%rip)
  jmp spy_enter
.endm
#include "names.inc"
spy_enter:
  SAVE spy_in
  call at_entry
  LOAD spy_in
  jmp *spy_target(%rip)
.globl spy_back
spy_back:
  SAVE spy_out
  call at_return
  LOAD spy_out
  jmp *spy_ret(%rip)
.macro CB k
.globl spy_cb\k
spy_cb\k:
  endbr64
  movl $\k, spy_k(%rip)
  jmp spy_cb
.endm
CB 1
CB 2
CB 3
spy_cb:
  SAVE spy_c
  call at_cb
  LOAD spy_c
  jmp *spy_cbt(%rip)
.globl spy_cbback
spy_cbback:
  SAVE spy_c2
  call at_cbret
  LOAD spy_c2
  jmp *spy_cbret(%rip)
#else
/* t: a register whose value is known (the address that was called or returned to), or free at an entry */
.macro ADR t, at
  adrp \t, \at; add \t, \t, :lo12:\at
.endm
.macro SAVE to, t
  ADR \t, \to
  .irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30
  str x\n, [\t, #8*\n]
  .endr
  mov x0, sp; str x0, [\t, #248]; mrs x0, nzcv; str x0, [\t, #256]
  ADR x0, spy_xs
  .irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
  str q\n, [x0, #16*\n]
  .endr
  mrs x1, fpcr; str x1, [x0, #512]
  ADR x0, spy_alt; add x0, x0, #64, lsl #12; mov sp, x0
.endm
.macro LOAD from, t, n0, go
  ADR x0, spy_xs
  .irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
  ldr q\n, [x0, #16*\n]
  .endr
  ADR \t, \from
  ldr x0, [\t, #248]; mov sp, x0; ldr x0, [\t, #256]; msr nzcv, x0
  .irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30
  .if \n - \n0
  ldr x\n, [\t, #8*\n]
  .endif
  .endr
  adrp \t, \go; ldr \t, [\t, :lo12:\go]
.endm
.macro WRAP name
.globl __wrap_moulin_\name
.type __wrap_moulin_\name,%function
__wrap_moulin_\name:
  ADR x16, __real_moulin_\name
  adrp x17, spy_target; str x16, [x17, :lo12:spy_target]
  b spy_enter
.endm
#include "names.inc"
spy_enter:
  SAVE spy_in, x16
  bl at_entry
  LOAD spy_in, x16, 16, spy_target
  br x16
.globl spy_back
spy_back:
  SAVE spy_out, x30
  bl at_return
  LOAD spy_out, x30, 30, spy_ret
  ret
.macro CB k
.globl spy_cb\k
spy_cb\k:
  SAVE spy_c, x9
  mov w0, #\k; adrp x1, spy_k; str w0, [x1, :lo12:spy_k]
  b spy_cb
.endm
CB 1
CB 2
CB 3
spy_cb:
  bl at_cb
  LOAD spy_c, x16, 16, spy_cbt
  br x16
.globl spy_cbback
spy_cbback:
  SAVE spy_c2, x30
  bl at_cbret
  LOAD spy_c2, x30, 30, spy_cbret
  ret
#endif
.section .note.GNU-stack,"",%progbits
