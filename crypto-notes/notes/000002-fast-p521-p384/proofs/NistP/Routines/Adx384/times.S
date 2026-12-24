#include "fastp_asm.h"
FASTP_TEXT cut_text
  .p2align 4
Lu_full384mul:
  movq 0(,%rcx,1), %rdx
  mulxq 0(%rsi), %r8, %r9
  mulxq 16(%rsi), %rax, %r11
  xorl %ebp, %ebp
  mulxq 8(%rsi), %rbx, %r10
  adcq %rbx, %r9
  mulxq 32(%rsi), %rbx, %r13
  adcq %rax, %r10
  mulxq 24(%rsi), %rdi, %r12
  adcq %rdi, %r11
  movq %r8, 8(%rsp)
  adcq %rbx, %r12
  mulxq 40(%rsi), %rax, %r14
  adcq %rax, %r13
  adcq %rbp, %r14
  movq 8(%rcx,%rbp,1), %rdx
  mulxq 0(%rsi), %rdi, %rbx
  xorl %ebp, %ebp
  adcxq %rdi, %r9
  mulxq 8(%rsi), %r8, %rax
  adoxq %rbx, %r8
  mulxq 16(%rsi), %rdi, %rbx
  adcxq %r8, %r10
  adoxq %rax, %rdi
  adcxq %rdi, %r11
  movq %r9, 16(%rsp)
  mulxq 24(%rsi), %r8, %rax
  adoxq %rbx, %r8
  mulxq 32(%rsi), %rdi, %rbx
  adcxq %r8, %r12
  adoxq %rax, %rdi
  mulxq 40(%rsi), %r8, %r15
  adoxq %rbx, %r8
  adcxq %rdi, %r13
  adoxq %rbp, %r15
  adcq %r8, %r14
  adcq %rbp, %r15
  movq 16(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 8(%rsi), %r8, %rax
  mulxq 0(%rsi), %rdi, %r9
  adoxq %r9, %r8
  adcxq %rdi, %r10
  mulxq 16(%rsi), %rdi, %r9
  adcxq %r8, %r11
  adoxq %rax, %rdi
  adcxq %rdi, %r12
  mulxq 24(%rsi), %r8, %rax
  adoxq %r9, %r8
  movq %r10, 24(%rsp)
  adcxq %r8, %r13
  mulxq 32(%rsi), %rdi, %r9
  adoxq %rax, %rdi
  adcxq %rdi, %r14
  mulxq 40(%rsi), %r8, %rbx
  adoxq %r9, %r8
  adoxq %rbp, %rbx
  adcq %r8, %r15
  adcq %rbp, %rbx
  movq 24(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 8(%rsi), %r9, %rax
  mulxq 0(%rsi), %rdi, %r10
  adoxq %r10, %r9
  adcxq %rdi, %r11
  mulxq 16(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %r9, %r12
  mulxq 24(%rsi), %r9, %rax
  adoxq %r10, %r9
  adcxq %rdi, %r13
  mulxq 32(%rsi), %rdi, %r10
  adcxq %r9, %r14
  mulxq 40(%rsi), %r9, %r8
  adoxq %rax, %rdi
  adoxq %r10, %r9
  adoxq %rbp, %r8
  adcxq %rdi, %r15
  adcq %r9, %rbx
  adcq %rbp, %r8
  movq 32(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %r10
  adcxq %rdi, %r12
  mulxq 8(%rsi), %rax, %rdi
  adoxq %r10, %rax
  adcxq %rax, %r13
  mulxq 16(%rsi), %r10, %rax
  adoxq %rdi, %r10
  adcxq %r10, %r14
  mulxq 24(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %rdi, %r15
  mulxq 32(%rsi), %rax, %rdi
  adoxq %r10, %rax
  mulxq 40(%rsi), %r10, %r9
  adoxq %rdi, %r10
  adoxq %rbp, %r9
  movq 40(%rcx,%rbp,1), %rdx
  adcxq %rax, %rbx
  adcq %r10, %r8
  adcq %rbp, %r9
  mulxq 0(%rsi), %rdi, %rcx
  xorl %ebp, %ebp
  adcxq %rdi, %r13
  mulxq 8(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r14
  mulxq 16(%rsi), %rcx, %rax
  adoxq %rdi, %rcx
  adcxq %rcx, %r15
  mulxq 24(%rsi), %rdi, %rcx
  adoxq %rax, %rdi
  adcxq %rdi, %rbx
  mulxq 32(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  mulxq 40(%rsi), %rcx, %r10
  adoxq %rdi, %rcx
  adcxq %rax, %r8
  adoxq %rbp, %r10
  adcq %rcx, %r9
  leaq 1(%rbp), %rdi
  adcq %rbp, %r10
  jmp Lu_full384reduce
  .p2align 4
Lu_full384mulwaits:
  movq 0(,%rcx,1), %rdx
  xorl %ebp, %ebp
  mulxq 8(%rsi), %rbx, %r10
  mulxq 0(%rsi), %r8, %r9
  adcq %rbx, %r9
  mulxq 16(%rsi), %rax, %r11
  adcq %rax, %r10
  mulxq 24(%rsi), %rdi, %r12
  adcq %rdi, %r11
  mulxq 32(%rsi), %rbx, %r13
  adcq %rbx, %r12
  mulxq 40(%rsi), %rax, %r14
  movq %r8, 32(%rsp)
  movq 8(%rcx,%rbp,1), %rdx
  adcq %rax, %r13
  adcq %rbp, %r14
  mulxq 8(%rsi), %r8, %rax
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %rbx
  adoxq %rbx, %r8
  adcxq %rdi, %r9
  mulxq 16(%rsi), %rdi, %rbx
  adoxq %rax, %rdi
  adcxq %r8, %r10
  mulxq 24(%rsi), %r8, %rax
  adoxq %rbx, %r8
  movq %r9, 40(%rsp)
  adcxq %rdi, %r11
  mulxq 32(%rsi), %rdi, %rbx
  adoxq %rax, %rdi
  adcxq %r8, %r12
  mulxq 40(%rsi), %r8, %r15
  adcxq %rdi, %r13
  adoxq %rbx, %r8
  adoxq %rbp, %r15
  adcq %r8, %r14
  adcq %rbp, %r15
  movq 16(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %r9
  mulxq 8(%rsi), %r8, %rax
  adoxq %r9, %r8
  adcxq %rdi, %r10
  adcxq %r8, %r11
  mulxq 16(%rsi), %rdi, %r9
  adoxq %rax, %rdi
  adcxq %rdi, %r12
  mulxq 24(%rsi), %r8, %rax
  adoxq %r9, %r8
  mulxq 32(%rsi), %rdi, %r9
  adcxq %r8, %r13
  adoxq %rax, %rdi
  mulxq 40(%rsi), %r8, %rbx
  adoxq %r9, %r8
  adcxq %rdi, %r14
  movq 24(%rcx,%rbp,1), %rdx
  adoxq %rbp, %rbx
  adcq %r8, %r15
  mulxq 8(%rsi), %r9, %rax
  adcq %rbp, %rbx
  xorl %ebp, %ebp
  movq %r10, 48(%rsp)
  mulxq 0(%rsi), %rdi, %r10
  adoxq %r10, %r9
  adcxq %rdi, %r11
  adcxq %r9, %r12
  mulxq 16(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  mulxq 24(%rsi), %r9, %rax
  adcxq %rdi, %r13
  adoxq %r10, %r9
  adcxq %r9, %r14
  mulxq 40(%rsi), %r9, %r8
  mulxq 32(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adoxq %r10, %r9
  movq 32(%rcx,%rbp,1), %rdx
  adcxq %rdi, %r15
  adoxq %rbp, %r8
  adcq %r9, %rbx
  adcq %rbp, %r8
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %r10
  adcxq %rdi, %r12
  mulxq 8(%rsi), %rax, %rdi
  adoxq %r10, %rax
  adcxq %rax, %r13
  mulxq 16(%rsi), %r10, %rax
  adoxq %rdi, %r10
  adcxq %r10, %r14
  mulxq 24(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %rdi, %r15
  mulxq 32(%rsi), %rax, %rdi
  adoxq %r10, %rax
  adcxq %rax, %rbx
  mulxq 40(%rsi), %r10, %r9
  adoxq %rdi, %r10
  movq 40(%rcx,%rbp,1), %rdx
  adoxq %rbp, %r9
  adcq %r10, %r8
  adcq %rbp, %r9
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %rcx
  adcxq %rdi, %r13
  mulxq 8(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r14
  mulxq 16(%rsi), %rcx, %rax
  adoxq %rdi, %rcx
  adcxq %rcx, %r15
  movq %r13, 72(%rsp)
  mulxq 24(%rsi), %rdi, %rcx
  movq %r15, 88(%rsp)
  adoxq %rax, %rdi
  adcxq %rdi, %rbx
  mulxq 32(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  movq %rbx, 96(%rsp)
  mulxq 40(%rsi), %rcx, %r10
  movq %r14, 80(%rsp)
  adoxq %rdi, %rcx
  movq %r12, 64(%rsp)
  movq %r11, 56(%rsp)
  adoxq %rbp, %r10
  adcxq %rax, %r8
  movq %r8, 104(%rsp)
  adcq %rcx, %r9
  movq %r9, 112(%rsp)
  adcq %rbp, %r10
  movq %r10, 120(%rsp)
  ret
  .p2align 4
Lu_full384mulwide:
  xorl %ebp, %ebp
  movq 0(,%rcx,1), %rdx
  mulxq 0(%rsi), %r8, %r9
  mulxq 8(%rsi), %rbx, %r10
  adcxq %rbx, %r9
  adoxq 32(%rsp), %r8
  mulxq 16(%rsi), %rax, %r11
  adcxq %rax, %r10
  adoxq 40(%rsp), %r9
  mulxq 24(%rsi), %rdi, %r12
  movq %r8, 8(%rsp)
  mulxq 32(%rsi), %rbx, %r13
  adoxq 48(%rsp), %r10
  adcxq %rdi, %r11
  adoxq 56(%rsp), %r11
  adcxq %rbx, %r12
  mulxq 40(%rsi), %rax, %r14
  adoxq 64(%rsp), %r12
  adcxq %rax, %r13
  movq 8(%rcx,%rbp,1), %rdx
  mulxq 0(%rsi), %rdi, %rbx
  adoxq 72(%rsp), %r13
  mulxq 8(%rsi), %r8, %rax
  adoxq %rbp, %r14
  adcq %rbp, %r14
  xorl %ebp, %ebp
  adoxq %rbx, %r8
  adcxq %rdi, %r9
  adcxq %r8, %r10
  mulxq 16(%rsi), %rdi, %rbx
  adoxq %rax, %rdi
  adcxq %rdi, %r11
  mulxq 24(%rsi), %r8, %rax
  adoxq %rbx, %r8
  mulxq 32(%rsi), %rdi, %rbx
  adoxq %rax, %rdi
  movq %r9, 16(%rsp)
  adcxq %r8, %r12
  mulxq 40(%rsi), %r8, %r15
  adoxq %rbx, %r8
  adoxq %rbp, %r15
  adcxq %rdi, %r13
  adcq %r8, %r14
  adcq %rbp, %r15
  movq 16(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %r9
  mulxq 8(%rsi), %r8, %rax
  adoxq %r9, %r8
  adcxq %rdi, %r10
  adcxq %r8, %r11
  mulxq 16(%rsi), %rdi, %r9
  adoxq %rax, %rdi
  mulxq 24(%rsi), %r8, %rax
  adcxq %rdi, %r12
  adoxq %r9, %r8
  mulxq 32(%rsi), %rdi, %r9
  adoxq %rax, %rdi
  adcxq %r8, %r13
  mulxq 40(%rsi), %r8, %rbx
  adoxq %r9, %r8
  adcxq %rdi, %r14
  adoxq %rbp, %rbx
  adcq %r8, %r15
  movq 24(%rcx,%rbp,1), %rdx
  adcq %rbp, %rbx
  xorl %ebp, %ebp
  movq %r10, 24(%rsp)
  mulxq 0(%rsi), %rdi, %r10
  mulxq 8(%rsi), %r9, %rax
  adoxq %r10, %r9
  adcxq %rdi, %r11
  mulxq 16(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %r9, %r12
  adcxq %rdi, %r13
  mulxq 24(%rsi), %r9, %rax
  adoxq %r10, %r9
  mulxq 32(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %r9, %r14
  mulxq 40(%rsi), %r9, %r8
  adoxq %r10, %r9
  adoxq %rbp, %r8
  adcxq %rdi, %r15
  movq 32(%rcx,%rbp,1), %rdx
  adcq %r9, %rbx
  adcq %rbp, %r8
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %r10
  adcxq %rdi, %r12
  mulxq 8(%rsi), %rax, %rdi
  adoxq %r10, %rax
  adcxq %rax, %r13
  mulxq 16(%rsi), %r10, %rax
  adoxq %rdi, %r10
  adcxq %r10, %r14
  mulxq 24(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %rdi, %r15
  mulxq 32(%rsi), %rax, %rdi
  adoxq %r10, %rax
  mulxq 40(%rsi), %r10, %r9
  adoxq %rdi, %r10
  adcxq %rax, %rbx
  adoxq %rbp, %r9
  adcq %r10, %r8
  adcq %rbp, %r9
  movq 40(%rcx,%rbp,1), %rdx
  mulxq 0(%rsi), %rdi, %rcx
  xorl %ebp, %ebp
  adcxq %rdi, %r13
  mulxq 8(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r14
  mulxq 16(%rsi), %rcx, %rax
  adoxq %rdi, %rcx
  adcxq %rcx, %r15
  mulxq 24(%rsi), %rdi, %rcx
  adoxq %rax, %rdi
  adcxq %rdi, %rbx
  mulxq 32(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r8
  mulxq 40(%rsi), %rcx, %r10
  adoxq %rdi, %rcx
  adoxq %rbp, %r10
  adcq %rcx, %r9
  adcq %rbp, %r10
  addq 80(%rsp), %r14
  adcq 88(%rsp), %r15
  adcq 96(%rsp), %rbx
  adcq 104(%rsp), %r8
  adcq 112(%rsp), %r9
  adcq 120(%rsp), %r10
  adcq %rbp, %rbp
  leaq 1(%rbp), %rdi
  jmp Lu_full384reduce
  .p2align 4
Lu_full384sqr:
  movq 0(,%rsi,1), %rdx
  mulxq 8(%rsi), %rcx, %rdi
  mulxq 24(%rsi), %r9, %r12
  xorl %ebp, %ebp
  mulxq 32(%rsi), %r8, %r13
  mulxq 40(%rsi), %rax, %r14
  mulxq 16(%rsi), %r10, %r11
  adcq %r10, %rdi
  movq 8(%rsi,%rbp,1), %rdx
  mulxq 16(%rsi), %rbx, %r10
  adcq %r9, %r11
  adcq %r8, %r12
  mulxq 24(%rsi), %r9, %r8
  adcq %rax, %r13
  adcq %rbp, %r14
  xorl %ebp, %ebp
  adcxq %rbx, %r11
  adoxq %r10, %r9
  adcxq %r9, %r12
  mulxq 32(%rsi), %rax, %rbx
  adoxq %r8, %rax
  mulxq 40(%rsi), %r10, %r15
  adoxq %rbx, %r10
  adoxq %rbp, %r15
  adcxq %rax, %r13
  adcq %r10, %r14
  adcq %rbp, %r15
  movq 16(%rsi,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 24(%rsi), %r10, %r9
  mulxq 32(%rsi), %r8, %rax
  adoxq %r9, %r8
  adcxq %r10, %r13
  mulxq 40(%rsi), %r10, %rbx
  adoxq %rax, %r10
  adcxq %r8, %r14
  adoxq %rbp, %rbx
  adcq %r10, %r15
  adcq %rbp, %rbx
  movq 24(%rsi,%rbp,1), %rdx
  mulxq 32(%rsi), %r10, %r9
  xorl %ebp, %ebp
  adcxq %r10, %r15
  mulxq 40(%rsi), %rax, %r8
  adoxq %r9, %rax
  adoxq %rbp, %r8
  adcq %rax, %rbx
  movq 32(%rsi,%rbp,1), %rdx
  adcq %rbp, %r8
  xorl %ebp, %ebp
  mulxq 40(%rsi), %r10, %r9
  adcq %r10, %r8
  adcq %rbp, %r9
  xorl %r10d, %r10d
  xorl %eax, %eax
  movq (%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  movq %rax, 8(%rsp)
  adcxq %rcx, %rcx
  adoxq %rbp, %rcx
  adcxq %rdi, %rdi
  adcxq %r11, %r11
  adcxq %r12, %r12
  adcxq %r13, %r13
  movq %rcx, 16(%rsp)
  movq 8(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %rdi
  adoxq %rbp, %r11
  movq 16(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  movq 24(%rsi,%r10,1), %rdx
  adoxq %rax, %r12
  adoxq %rbp, %r13
  mulxq %rdx, %rax, %rbp
  adcxq %r14, %r14
  adoxq %rax, %r14
  adcxq %r15, %r15
  movq 32(%rsi,%r10,1), %rdx
  adcxq %rbx, %rbx
  adoxq %rbp, %r15
  movq %rdi, 24(%rsp)
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %rbx
  movq 40(%rsi,%r10,1), %rdx
  adcxq %r8, %r8
  adoxq %rbp, %r8
  adcxq %r9, %r9
  adcxq %r10, %r10
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %r9
  adoxq %rbp, %r10
  xorl %ebp, %ebp
  leaq 1(%rbp), %rdi
  jmp Lu_full384reduce
  .p2align 4
Lu_full384sqrless:
  movq 0(,%rsi,1), %rdx
  movl $0xffffffff, %eax
  mulxq 8(%rsi), %rbx, %r10
  subq 0(%r15), %rax
  movq %rax, 8(%rsp)
  movq $-1, %r11
  movq $-1, %r13
  mulxq 16(%rsi), %r9, %r8
  movq Lu_constants+1000(%rip), %rcx
  sbbq 8(%r15), %rcx
  movq $-2, %rdi
  movq $-1, %r12
  sbbq 16(%r15), %rdi
  sbbq 24(%r15), %r11
  sbbq 32(%r15), %r12
  sbbq 40(%r15), %r13
  xorl %ebp, %ebp
  adcxq %rbx, %rcx
  adoxq %r10, %r9
  adcxq %r9, %rdi
  mulxq 24(%rsi), %rax, %rbx
  adoxq %r8, %rax
  adcxq %rax, %r11
  mulxq 40(%rsi), %r8, %r14
  mulxq 32(%rsi), %r10, %r9
  adoxq %rbx, %r10
  adcxq %r10, %r12
  adoxq %r9, %r8
  adoxq %rbp, %r14
  adcq %r8, %r13
  movq 8(%rsi,%rbp,1), %rdx
  adcq %rbp, %r14
  mulxq 16(%rsi), %rbx, %r10
  xorl %ebp, %ebp
  mulxq 24(%rsi), %r9, %r8
  adoxq %r10, %r9
  adcxq %rbx, %r11
  mulxq 32(%rsi), %rax, %rbx
  adoxq %r8, %rax
  adcxq %r9, %r12
  adcxq %rax, %r13
  mulxq 40(%rsi), %r10, %r15
  adoxq %rbx, %r10
  adoxq %rbp, %r15
  adcq %r10, %r14
  movq 16(%rsi,%rbp,1), %rdx
  adcq %rbp, %r15
  xorl %ebp, %ebp
  mulxq 24(%rsi), %r10, %r9
  adcxq %r10, %r13
  mulxq 32(%rsi), %r8, %rax
  adoxq %r9, %r8
  mulxq 40(%rsi), %r10, %rbx
  adoxq %rax, %r10
  adcxq %r8, %r14
  adoxq %rbp, %rbx
  adcq %r10, %r15
  movq 24(%rsi,%rbp,1), %rdx
  adcq %rbp, %rbx
  mulxq 32(%rsi), %r10, %r9
  xorl %ebp, %ebp
  mulxq 40(%rsi), %rax, %r8
  adoxq %r9, %rax
  movq 32(%rsi,%rbp,1), %rdx
  adcxq %r10, %r15
  adoxq %rbp, %r8
  adcq %rax, %rbx
  adcq %rbp, %r8
  xorl %ebp, %ebp
  mulxq 40(%rsi), %r10, %r9
  adcq %r10, %r8
  adcq %rbp, %r9
  xorl %r10d, %r10d
  movq (%rsi,%r10,1), %rdx
  xorl %eax, %eax
  mulxq %rdx, %rax, %rbp
  adcxq 8(%rsp), %rax
  adoxq 8(%rsp), %rax
  adcxq %rcx, %rcx
  adoxq %rbp, %rcx
  movq %rcx, 16(%rsp)
  movq %rax, 8(%rsp)
  adcxq %rdi, %rdi
  adcxq %r11, %r11
  adcxq %r12, %r12
  adcxq %r13, %r13
  adcxq %r14, %r14
  adcxq %r15, %r15
  adcxq %rbx, %rbx
  adcxq %r8, %r8
  movq 8(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  movq 16(%rsi,%r10,1), %rdx
  adoxq %rax, %rdi
  adoxq %rbp, %r11
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %r12
  adoxq %rbp, %r13
  movq 24(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %r14
  adoxq %rbp, %r15
  movq %rdi, 24(%rsp)
  movq 32(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %rbx
  adoxq %rbp, %r8
  movq 40(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  adcxq %r9, %r9
  adcxq %r10, %r10
  adoxq %rax, %r9
  adoxq %rbp, %r10
  xorl %ebp, %ebp
  leaq 1(%rbp), %rdi
  jmp Lu_full384reduce
  .p2align 4
Lu_full384reduce:
  addq %r8, %r11
  movq %rbp, %rcx
  adcq %r9, %r12
  adcq %r10, %r13
  adcq %r9, %r14
  adcq %r10, %r15
  adcq $0, %rcx
  movq %r8, %rax
  shlq $32, %rax
  shldq $32, %r10, %rbp
  shldq $32, %r9, %r10
  shldq $32, %r8, %r9
  subq %rax, %r11
  sbbq %r9, %rax
  sbbq %r10, %r9
  sbbq %rbp, %r10
  sbbq $0, %rbp
  addq %r8, %r9
  adcq %rdi, %r10
  adcq $0, %rbp
  addq %rax, %r12
  adcq %r9, %r13
  adcq %r10, %r14
  movq %r14, %rax
  adcq %rbp, %r15
  movl $0, %ebp
  movq %r14, %r8
  movq %r15, %r9
  adcq %rcx, %rbx
  adcq $0, %rbp
  movq %rbx, %r10
  addq 8(%rsp), %r8
  adcq 16(%rsp), %r9
  adcq 24(%rsp), %r10
  movq $-1, %rdx
  movq %rbp, %rcx
  adcq %r15, %r11
  adcq %rbx, %r12
  adcq $0, %rcx
  shlq $32, %rax
  movq %rbp, %rdi
  shldq $32, %rbx, %rbp
  shldq $32, %r15, %rbx
  shldq $32, %r14, %r15
  subq %rax, %r8
  sbbq %r15, %rax
  sbbq %rbx, %r15
  sbbq %rbp, %rbx
  sbbq $0, %rbp
  addq %r14, %r15
  adcq %rdi, %rbx
  adcq $0, %rbp
  addq %rax, %r9
  adcq %r15, %r10
  adcq %rbx, %r11
  adcq %rbp, %r12
  adcq %rcx, %r13
  adcq $0, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  adcq %rax, %r8
  adcq %rcx, %r9
  leaq (%rdx,%rdx,1), %rdi
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  ret
  .p2align 4
Lfastp384_times_adx:
#@ stack 13456
  endbr64
  subq $13416, %rsp
  movq %r15, 800(%rsp)
  movq %r14, 808(%rsp)
  movq %r13, 816(%rsp)
  movq %r12, 824(%rsp)
  movq %rbp, 832(%rsp)
  movq %rbx, 840(%rsp)
  movq %rdi, 848(%rsp)
  vmovdqu (%rdx), %xmm0
  vmovdqu %xmm0, 4192(%rsp)
  vmovdqu 16(%rdx), %xmm0
  vmovdqu %xmm0, 4208(%rsp)
  vmovdqu 32(%rdx), %xmm0
  vmovdqu %xmm0, 4224(%rsp)
  vmovdqu 48(%rdx), %xmm0
  vmovdqu %xmm0, 4240(%rsp)
  vmovdqu 64(%rdx), %xmm0
  vmovdqu %xmm0, 4256(%rsp)
  vmovdqu 80(%rdx), %xmm0
  vmovdqu %xmm0, 4272(%rsp)
  vmovdqu 96(%rdx), %xmm0
  vmovdqu %xmm0, 4288(%rsp)
  vmovdqu 112(%rdx), %xmm0
  vmovdqu %xmm0, 4304(%rsp)
  vmovdqu 128(%rdx), %xmm0
  vmovdqu %xmm0, 4320(%rsp)
#@ cut recode
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  movq $0xecec196accc52973, %r14
  movq $0x581a0db248b0a77a, %r15
  movq $0xc7634d81f4372ddf, %rbx
  movq $0xffffffffffffffff, %rbp
  movq $0xffffffffffffffff, %rax
  movq $0xffffffffffffffff, %rcx
  subq %r8, %r14
  sbbq %r9, %r15
  sbbq %r10, %rbx
  sbbq %r11, %rbp
  sbbq %r12, %rax
  sbbq %r13, %rcx
  movl %r8d, %edi
  andl $1, %edi
  subq $1, %rdi
  movq %r8, %rdx
  cmovc %r14, %r8
  cmovc %rdx, %r14
  movq %r9, %rdx
  cmovc %r15, %r9
  cmovc %rdx, %r15
  movq %r10, %rdx
  cmovc %rbx, %r10
  cmovc %rdx, %rbx
  movq %r11, %rdx
  cmovc %rbp, %r11
  cmovc %rdx, %rbp
  movq %r12, %rdx
  cmovc %rax, %r12
  cmovc %rdx, %rax
  movq %r13, %rdx
  cmovc %rcx, %r13
  cmovc %rdx, %rcx
  movq $0xecec196accc52973, %rdx
  addq %r14, %rdx
  shrq $8, %r14
  orq %r15, %r14
  orq %rbx, %r14
  orq %rbp, %r14
  orq %rax, %r14
  orq %rcx, %r14
  cmpq $1, %r14
  cmovc %rdx, %r8
  movq $0x581a0db248b0a77a, %rdx
  cmovc %rdx, %r9
  movq $0xc7634d81f4372ddf, %rdx
  cmovc %rdx, %r10
  movq $0xffffffffffffffff, %rdx
  cmovc %rdx, %r11
  movq $0xffffffffffffffff, %rdx
  cmovc %rdx, %r12
  movq $0xffffffffffffffff, %rdx
  cmovc %rdx, %r13
  sbbq %rdx, %rdx
  xorq %rdx, %rdi
  movl $1, %edx
  shrdq $1, %r9, %r8
  movq %r8, 880(%rsp)
  shrdq $1, %r10, %r9
  movq %r9, 888(%rsp)
  shrdq $1, %r11, %r10
  movq %r10, 896(%rsp)
  shrdq $1, %r12, %r11
  movq %r11, 904(%rsp)
  shrdq $1, %r13, %r12
  movq %r12, 912(%rsp)
  shrdq $1, %rdx, %r13
  movq %r13, 920(%rsp)
  xorl %r8d, %r8d
  xorl %r9d, %r9d
  xorl %r10d, %r10d
  xorl %r11d, %r11d
  xorl %r12d, %r12d
  xorl %r13d, %r13d
  xorl %r14d, %r14d
  xorl %r15d, %r15d
  xorl %ebx, %ebx
  xorl %ebp, %ebp
  xorl %eax, %eax
  xorl %ecx, %ecx
  vpxor %xmm0, %xmm0, %xmm0
  vmovdqu %xmm0, 928(%rsp)
  vmovq %rdi, %xmm0
  vpunpcklqdq %xmm0, %xmm0, %xmm0
  vmovdqu %xmm0, 864(%rsp)
Lfastp384_times_adx_table:
  leaq 4288(%rsp), %rsi
  call Lu_full384sqr
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384sqr
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4240(%rsp), %rsi
  call Lu_full384load
  call Lu_full384plusself
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4192(%rsp), %rsi
  call Lu_full384sqr
  leaq 4336(%rsp), %rcx
  call Lu_full384less
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  call Lu_full384plusself
  leaq 4336(%rsp), %rcx
  call Lu_full384plus
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  call Lu_full384sqr
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 4192(%rsp), %rcx
  call Lu_full384mul
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  call Lu_full384sqr
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 4480(%rsp), %r15
  call Lu_full384sqrless
  leaq 4528(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rcx
  call Lu_full384less
  leaq 4576(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  call Lu_full384load
  leaq 4528(%rsp), %rcx
  call Lu_full384less
  leaq 4528(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 4528(%rsp), %rcx
  leaq 4432(%rsp), %r15
  call Lu_full384mulless
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4576(%rsp), %rsi
  call Lu_full384sqr
  leaq 4528(%rsp), %rdi
  call Lu_full384store
  leaq 4528(%rsp), %rcx
  call Lu_full384mul
  leaq 4624(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  leaq 4576(%rsp), %rcx
  call Lu_full384mul
  leaq 1072(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 4528(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 4624(%rsp), %rcx
  call Lu_full384mul
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 4384(%rsp), %r15
  call Lu_full384sqrless
  leaq 4624(%rsp), %rcx
  call Lu_full384less
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rcx
  call Lu_full384less
  leaq 4528(%rsp), %rdi
  call Lu_full384store
  leaq 4624(%rsp), %rcx
  call Lu_full384less
  leaq 4576(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4624(%rsp), %rdi
  call Lu_full384store
  leaq 4624(%rsp), %rsi
  leaq 4528(%rsp), %rcx
  leaq 4432(%rsp), %r15
  call Lu_full384mulplus
  leaq 4624(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 4624(%rsp), %rcx
  call Lu_full384mulwaits
  leaq 4528(%rsp), %rsi
  leaq 4576(%rsp), %rcx
  call Lu_full384mulwide
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4624(%rsp), %rsi
  call Lu_full384sqr
  leaq 4528(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 4528(%rsp), %rcx
  call Lu_full384mul
  leaq 4576(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 4576(%rsp), %r15
  call Lu_full384sqrless
  leaq 4672(%rsp), %rdi
  call Lu_full384store
  leaq 4576(%rsp), %rcx
  call Lu_full384less
  leaq 4576(%rsp), %rdi
  call Lu_full384store
  leaq 4576(%rsp), %rcx
  call Lu_full384mulwaits
  leaq 4528(%rsp), %rsi
  call Lu_full384sqrwide
  leaq 4528(%rsp), %rdi
  call Lu_full384store
  leaq 4576(%rsp), %rsi
  call Lu_full384sqrwaits
  leaq 4336(%rsp), %rsi
  leaq 4528(%rsp), %rcx
  call Lu_full384mulwide
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4528(%rsp), %rsi
  call Lu_full384sqr
  leaq 4576(%rsp), %rdi
  call Lu_full384store
  leaq 4672(%rsp), %rsi
  leaq 4576(%rsp), %rcx
  call Lu_full384mul
  leaq 4672(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 4672(%rsp), %r15
  call Lu_full384sqrless
  leaq 4720(%rsp), %rdi
  call Lu_full384store
  leaq 4672(%rsp), %rcx
  call Lu_full384less
  leaq 4768(%rsp), %rdi
  call Lu_full384store
  leaq 4576(%rsp), %rsi
  call Lu_full384sqr
  leaq 4576(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  call Lu_full384plusself
  leaq 4816(%rsp), %rdi
  call Lu_full384store
  leaq 4816(%rsp), %rsi
  leaq 4768(%rsp), %rcx
  leaq 4576(%rsp), %r15
  call Lu_full384mulplus
  leaq 4816(%rsp), %rdi
  call Lu_full384store
  leaq 4768(%rsp), %rsi
  call Lu_full384sqrwaits
  leaq 4336(%rsp), %rsi
  leaq 4816(%rsp), %rcx
  call Lu_full384mulwide
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4816(%rsp), %rsi
  call Lu_full384sqr
  leaq 4768(%rsp), %rdi
  call Lu_full384store
  leaq 4720(%rsp), %rsi
  leaq 4768(%rsp), %rcx
  call Lu_full384mul
  leaq 4864(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 4864(%rsp), %r15
  call Lu_full384sqrless
  leaq 4912(%rsp), %rdi
  call Lu_full384store
  leaq 4864(%rsp), %rcx
  call Lu_full384less
  leaq 4864(%rsp), %rdi
  call Lu_full384store
  leaq 4864(%rsp), %rcx
  call Lu_full384mulwaits
  leaq 4768(%rsp), %rsi
  call Lu_full384sqrwide
  leaq 4768(%rsp), %rdi
  call Lu_full384store
  leaq 4864(%rsp), %rsi
  call Lu_full384sqrwaits
  leaq 4336(%rsp), %rsi
  leaq 4768(%rsp), %rcx
  call Lu_full384mulwide
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4768(%rsp), %rsi
  call Lu_full384sqr
  leaq 4864(%rsp), %rdi
  call Lu_full384store
  leaq 4912(%rsp), %rsi
  leaq 4864(%rsp), %rcx
  call Lu_full384mul
  leaq 4912(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 4912(%rsp), %r15
  call Lu_full384sqrless
  leaq 4960(%rsp), %rdi
  call Lu_full384store
  leaq 4912(%rsp), %rcx
  call Lu_full384less
  leaq 5008(%rsp), %rdi
  call Lu_full384store
  leaq 4864(%rsp), %rsi
  call Lu_full384sqr
  leaq 4864(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  call Lu_full384plusself
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 5008(%rsp), %rcx
  leaq 4864(%rsp), %r15
  call Lu_full384mulplus
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4624(%rsp), %rsi
  leaq 4528(%rsp), %rcx
  call Lu_full384mul
  leaq 4528(%rsp), %rdi
  call Lu_full384store
  leaq 4528(%rsp), %rsi
  call Lu_full384sqr
  leaq 5008(%rsp), %rdi
  call Lu_full384store
  leaq 5008(%rsp), %rcx
  call Lu_full384mul
  leaq 5056(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  leaq 5008(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 5056(%rsp), %rcx
  call Lu_full384mul
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 5008(%rsp), %rcx
  call Lu_full384mul
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4624(%rsp), %rsi
  leaq 5056(%rsp), %rcx
  call Lu_full384mul
  call Lu_full384opposite
  leaq 4624(%rsp), %rdi
  call Lu_full384store
  leaq 4672(%rsp), %rsi
  call Lu_full384load
  leaq 4384(%rsp), %rcx
  call Lu_full384less
  leaq 5008(%rsp), %rdi
  call Lu_full384store
  leaq 4720(%rsp), %rsi
  call Lu_full384load
  leaq 4384(%rsp), %rcx
  call Lu_full384less
  leaq 5056(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  leaq 4480(%rsp), %rcx
  call Lu_full384less
  leaq 5104(%rsp), %rdi
  call Lu_full384store
  leaq 4816(%rsp), %rsi
  leaq 4768(%rsp), %rcx
  call Lu_full384mul
  leaq 4768(%rsp), %rdi
  call Lu_full384store
  leaq 5008(%rsp), %rsi
  leaq 5104(%rsp), %rcx
  call Lu_full384mul
  leaq 5152(%rsp), %rdi
  call Lu_full384store
  leaq 5056(%rsp), %rsi
  leaq 4768(%rsp), %rcx
  call Lu_full384mul
  leaq 5200(%rsp), %rdi
  call Lu_full384store
  leaq 5152(%rsp), %rsi
  leaq 5200(%rsp), %rcx
  call Lu_full384mul
  call Lu_full384plusself
  leaq 5248(%rsp), %rdi
  call Lu_full384store
  leaq 5056(%rsp), %rsi
  leaq 5152(%rsp), %rcx
  call Lu_full384mul
  call Lu_full384plusself
  leaq 5056(%rsp), %rdi
  call Lu_full384store
  leaq 5248(%rsp), %rsi
  call Lu_full384sqr
  leaq 5296(%rsp), %rdi
  call Lu_full384store
  leaq 5296(%rsp), %rcx
  call Lu_full384mul
  leaq 5344(%rsp), %rdi
  call Lu_full384store
  leaq 5056(%rsp), %rsi
  call Lu_full384sqr
  leaq 5392(%rsp), %rdi
  call Lu_full384store
  leaq 5392(%rsp), %rcx
  call Lu_full384mul
  leaq 5056(%rsp), %rdi
  call Lu_full384store
  leaq 1072(%rsp), %rsi
  leaq 4528(%rsp), %rcx
  call Lu_full384mul
  leaq 1072(%rsp), %rdi
  call Lu_full384store
  leaq 1072(%rsp), %rsi
  leaq 5248(%rsp), %rcx
  call Lu_full384mul
  leaq 1072(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  leaq 5296(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 5344(%rsp), %rcx
  call Lu_full384mul
  leaq 4528(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 5296(%rsp), %rcx
  call Lu_full384mul
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4624(%rsp), %rsi
  leaq 5344(%rsp), %rcx
  call Lu_full384mul
  leaq 5248(%rsp), %rdi
  call Lu_full384store
  leaq 4672(%rsp), %rsi
  leaq 5296(%rsp), %rcx
  call Lu_full384mul
  leaq 4672(%rsp), %rdi
  call Lu_full384store
  leaq 4720(%rsp), %rsi
  leaq 5296(%rsp), %rcx
  call Lu_full384mul
  leaq 4720(%rsp), %rdi
  call Lu_full384store
  leaq 5104(%rsp), %rsi
  leaq 5200(%rsp), %rcx
  call Lu_full384mul
  leaq 5104(%rsp), %rdi
  call Lu_full384store
  leaq 4768(%rsp), %rsi
  leaq 5152(%rsp), %rcx
  call Lu_full384mul
  leaq 4768(%rsp), %rdi
  call Lu_full384store
  leaq 5008(%rsp), %rsi
  leaq 5200(%rsp), %rcx
  call Lu_full384mul
  leaq 5008(%rsp), %rdi
  call Lu_full384store
  leaq 4576(%rsp), %rsi
  call Lu_full384load
  leaq 4432(%rsp), %rcx
  call Lu_full384less
  leaq 5152(%rsp), %rdi
  call Lu_full384store
  leaq 5152(%rsp), %rsi
  leaq 5104(%rsp), %rcx
  call Lu_full384mul
  leaq 5152(%rsp), %rdi
  call Lu_full384store
  leaq 5152(%rsp), %rsi
  call Lu_full384sqr
  leaq 4672(%rsp), %rcx
  call Lu_full384less
  leaq 4384(%rsp), %rcx
  call Lu_full384less
  leaq 5200(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  call Lu_full384load
  leaq 5200(%rsp), %rcx
  call Lu_full384less
  leaq 5296(%rsp), %rdi
  call Lu_full384store
  leaq 5152(%rsp), %rsi
  call Lu_full384load
  call Lu_full384plusself
  leaq 5152(%rsp), %rdi
  call Lu_full384store
  leaq 5152(%rsp), %rsi
  leaq 5296(%rsp), %rcx
  leaq 4528(%rsp), %r15
  call Lu_full384mulless
  leaq 5152(%rsp), %rdi
  call Lu_full384store
  leaq 4576(%rsp), %rsi
  call Lu_full384load
  leaq 4432(%rsp), %rcx
  call Lu_full384plus
  leaq 4576(%rsp), %rdi
  call Lu_full384store
  leaq 4576(%rsp), %rsi
  leaq 5104(%rsp), %rcx
  call Lu_full384mul
  leaq 4576(%rsp), %rdi
  call Lu_full384store
  leaq 4576(%rsp), %rsi
  call Lu_full384sqr
  leaq 4672(%rsp), %rcx
  call Lu_full384less
  leaq 4384(%rsp), %rcx
  call Lu_full384less
  leaq 4672(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  call Lu_full384load
  leaq 4672(%rsp), %rcx
  call Lu_full384less
  leaq 5104(%rsp), %rdi
  call Lu_full384store
  leaq 4576(%rsp), %rsi
  call Lu_full384load
  call Lu_full384plusself
  leaq 4576(%rsp), %rdi
  call Lu_full384store
  leaq 4576(%rsp), %rsi
  leaq 5104(%rsp), %rcx
  leaq 4528(%rsp), %r15
  call Lu_full384mulplus
  leaq 4576(%rsp), %rdi
  call Lu_full384store
  leaq 4816(%rsp), %rsi
  call Lu_full384load
  leaq 4432(%rsp), %rcx
  call Lu_full384plus
  leaq 5104(%rsp), %rdi
  call Lu_full384store
  leaq 5104(%rsp), %rsi
  leaq 4768(%rsp), %rcx
  call Lu_full384mul
  leaq 5104(%rsp), %rdi
  call Lu_full384store
  leaq 5104(%rsp), %rsi
  call Lu_full384sqr
  leaq 4720(%rsp), %rcx
  call Lu_full384less
  leaq 4384(%rsp), %rcx
  call Lu_full384less
  leaq 5296(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rcx
  call Lu_full384less
  leaq 5344(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 5104(%rsp), %rdi
  call Lu_full384store
  leaq 5104(%rsp), %rsi
  leaq 5344(%rsp), %rcx
  leaq 4528(%rsp), %r15
  call Lu_full384mulless
  leaq 5104(%rsp), %rdi
  call Lu_full384store
  leaq 4816(%rsp), %rsi
  call Lu_full384load
  leaq 4432(%rsp), %rcx
  call Lu_full384less
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 4768(%rsp), %rcx
  call Lu_full384mul
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  call Lu_full384sqr
  leaq 4720(%rsp), %rcx
  call Lu_full384less
  leaq 4384(%rsp), %rcx
  call Lu_full384less
  leaq 4768(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rcx
  call Lu_full384less
  leaq 5344(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 5344(%rsp), %rcx
  leaq 4528(%rsp), %r15
  call Lu_full384mulplus
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4816(%rsp), %rsi
  call Lu_full384load
  leaq 4624(%rsp), %rcx
  call Lu_full384plus
  leaq 5344(%rsp), %rdi
  call Lu_full384store
  leaq 5344(%rsp), %rsi
  leaq 5008(%rsp), %rcx
  call Lu_full384mul
  leaq 5344(%rsp), %rdi
  call Lu_full384store
  leaq 5344(%rsp), %rsi
  call Lu_full384sqr
  leaq 4720(%rsp), %rcx
  call Lu_full384less
  leaq 4480(%rsp), %rcx
  call Lu_full384less
  leaq 5440(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rcx
  call Lu_full384less
  leaq 5488(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 5344(%rsp), %rdi
  call Lu_full384store
  leaq 5344(%rsp), %rsi
  leaq 5488(%rsp), %rcx
  leaq 5248(%rsp), %r15
  call Lu_full384mulless
  leaq 5344(%rsp), %rdi
  call Lu_full384store
  leaq 4816(%rsp), %rsi
  call Lu_full384load
  leaq 4624(%rsp), %rcx
  call Lu_full384less
  leaq 4624(%rsp), %rdi
  call Lu_full384store
  leaq 4624(%rsp), %rsi
  leaq 5008(%rsp), %rcx
  call Lu_full384mul
  leaq 4624(%rsp), %rdi
  call Lu_full384store
  leaq 4624(%rsp), %rsi
  call Lu_full384sqr
  leaq 4720(%rsp), %rcx
  call Lu_full384less
  leaq 4480(%rsp), %rcx
  call Lu_full384less
  leaq 4720(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rcx
  call Lu_full384less
  leaq 4816(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4624(%rsp), %rdi
  call Lu_full384store
  leaq 4624(%rsp), %rsi
  leaq 4816(%rsp), %rcx
  leaq 5248(%rsp), %r15
  call Lu_full384mulplus
  leaq 4624(%rsp), %rdi
  call Lu_full384store
  leaq 4912(%rsp), %rsi
  leaq 5392(%rsp), %rcx
  call Lu_full384mul
  leaq 4816(%rsp), %rdi
  call Lu_full384store
  leaq 4864(%rsp), %rsi
  leaq 5056(%rsp), %rcx
  call Lu_full384mul
  leaq 4864(%rsp), %rdi
  call Lu_full384store
  leaq 4960(%rsp), %rsi
  leaq 5392(%rsp), %rcx
  call Lu_full384mul
  leaq 4912(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 5056(%rsp), %rcx
  call Lu_full384mul
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4816(%rsp), %rsi
  call Lu_full384load
  leaq 4384(%rsp), %rcx
  call Lu_full384less
  leaq 4960(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  leaq 4480(%rsp), %rcx
  call Lu_full384less
  leaq 5008(%rsp), %rdi
  call Lu_full384store
  leaq 4960(%rsp), %rsi
  leaq 5008(%rsp), %rcx
  call Lu_full384mul
  leaq 5056(%rsp), %rdi
  call Lu_full384store
  leaq 4816(%rsp), %rsi
  call Lu_full384load
  leaq 4672(%rsp), %rcx
  call Lu_full384less
  leaq 5392(%rsp), %rdi
  call Lu_full384store
  leaq 5056(%rsp), %rsi
  leaq 5392(%rsp), %rcx
  call Lu_full384mul
  leaq 5488(%rsp), %rdi
  call Lu_full384store
  leaq 4816(%rsp), %rsi
  call Lu_full384load
  leaq 5200(%rsp), %rcx
  call Lu_full384less
  leaq 5536(%rsp), %rdi
  call Lu_full384store
  leaq 5488(%rsp), %rsi
  leaq 5536(%rsp), %rcx
  call Lu_full384mul
  leaq 5584(%rsp), %rdi
  call Lu_full384store
  leaq 4912(%rsp), %rsi
  call Lu_full384load
  leaq 4384(%rsp), %rcx
  call Lu_full384less
  leaq 5632(%rsp), %rdi
  call Lu_full384store
  leaq 5584(%rsp), %rsi
  leaq 5632(%rsp), %rcx
  call Lu_full384mul
  leaq 5680(%rsp), %rdi
  call Lu_full384store
  leaq 4912(%rsp), %rsi
  call Lu_full384load
  leaq 4480(%rsp), %rcx
  call Lu_full384less
  leaq 5728(%rsp), %rdi
  call Lu_full384store
  leaq 5680(%rsp), %rsi
  leaq 5728(%rsp), %rcx
  call Lu_full384mul
  leaq 5776(%rsp), %rdi
  call Lu_full384store
  leaq 4912(%rsp), %rsi
  call Lu_full384load
  leaq 4672(%rsp), %rcx
  call Lu_full384less
  leaq 5824(%rsp), %rdi
  call Lu_full384store
  leaq 5776(%rsp), %rsi
  leaq 5824(%rsp), %rcx
  call Lu_full384mul
  leaq 5872(%rsp), %rdi
  call Lu_full384store
  leaq 4912(%rsp), %rsi
  call Lu_full384load
  leaq 5200(%rsp), %rcx
  call Lu_full384less
  leaq 5920(%rsp), %rdi
  call Lu_full384store
  leaq 5872(%rsp), %rsi
  leaq 5920(%rsp), %rcx
  call Lu_full384mul
  leaq 5968(%rsp), %rdi
  call Lu_full384store
  leaq 4912(%rsp), %rsi
  call Lu_full384load
  leaq 4720(%rsp), %rcx
  call Lu_full384less
  leaq 6016(%rsp), %rdi
  call Lu_full384store
  leaq 5968(%rsp), %rsi
  leaq 6016(%rsp), %rcx
  call Lu_full384mul
  leaq 6064(%rsp), %rdi
  call Lu_full384store
  leaq 4912(%rsp), %rsi
  call Lu_full384load
  leaq 4768(%rsp), %rcx
  call Lu_full384less
  leaq 6112(%rsp), %rdi
  call Lu_full384store
  leaq 6064(%rsp), %rsi
  leaq 6112(%rsp), %rcx
  call Lu_full384mul
  leaq 6160(%rsp), %rdi
  call Lu_full384store
  leaq 4912(%rsp), %rsi
  call Lu_full384load
  leaq 5296(%rsp), %rcx
  call Lu_full384less
  leaq 6208(%rsp), %rdi
  call Lu_full384store
  leaq 6160(%rsp), %rsi
  leaq 6208(%rsp), %rcx
  call Lu_full384mul
  leaq 6256(%rsp), %rdi
  call Lu_full384store
  leaq 4912(%rsp), %rsi
  call Lu_full384load
  leaq 5440(%rsp), %rcx
  call Lu_full384less
  leaq 6304(%rsp), %rdi
  call Lu_full384store
  leaq 6256(%rsp), %rsi
  leaq 6304(%rsp), %rcx
  call Lu_full384mul
  call Lu_full384plusself
  leaq 6352(%rsp), %rdi
  call Lu_full384store
  leaq 6352(%rsp), %rsi
  call Lu_full384sqr
  leaq 6400(%rsp), %rdi
  call Lu_full384store
  leaq 6400(%rsp), %rcx
  call Lu_full384mul
  leaq 6448(%rsp), %rdi
  call Lu_full384store
  leaq 1072(%rsp), %rsi
  leaq 6352(%rsp), %rcx
  call Lu_full384mul
  leaq 1072(%rsp), %rdi
  call Lu_full384store
  leaq 1072(%rsp), %rsi
  leaq 4288(%rsp), %rcx
  call Lu_full384mul
  leaq 1072(%rsp), %rdi
  call Lu_full384store
  leaq 4816(%rsp), %rsi
  leaq 6400(%rsp), %rcx
  call Lu_full384mul
  leaq 4816(%rsp), %rdi
  call Lu_full384store
  leaq 4912(%rsp), %rsi
  leaq 6400(%rsp), %rcx
  call Lu_full384mul
  leaq 4912(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  leaq 6400(%rsp), %rcx
  call Lu_full384mul
  leaq 1120(%rsp), %rdi
  call Lu_full384store
  leaq 4528(%rsp), %rsi
  leaq 6448(%rsp), %rcx
  call Lu_full384mul
  leaq 1168(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 6400(%rsp), %rcx
  call Lu_full384mul
  leaq 1216(%rsp), %rdi
  call Lu_full384store
  leaq 5248(%rsp), %rsi
  leaq 6448(%rsp), %rcx
  call Lu_full384mul
  leaq 1264(%rsp), %rdi
  call Lu_full384store
  leaq 4672(%rsp), %rsi
  leaq 6400(%rsp), %rcx
  call Lu_full384mul
  leaq 1312(%rsp), %rdi
  call Lu_full384store
  leaq 4576(%rsp), %rsi
  leaq 6448(%rsp), %rcx
  call Lu_full384mul
  leaq 1360(%rsp), %rdi
  call Lu_full384store
  leaq 5200(%rsp), %rsi
  leaq 6400(%rsp), %rcx
  call Lu_full384mul
  leaq 1408(%rsp), %rdi
  call Lu_full384store
  leaq 5152(%rsp), %rsi
  leaq 6448(%rsp), %rcx
  call Lu_full384mul
  leaq 1456(%rsp), %rdi
  call Lu_full384store
  leaq 4720(%rsp), %rsi
  leaq 6400(%rsp), %rcx
  call Lu_full384mul
  leaq 1504(%rsp), %rdi
  call Lu_full384store
  leaq 4624(%rsp), %rsi
  leaq 6448(%rsp), %rcx
  call Lu_full384mul
  leaq 1552(%rsp), %rdi
  call Lu_full384store
  leaq 4768(%rsp), %rsi
  leaq 6400(%rsp), %rcx
  call Lu_full384mul
  leaq 1600(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 6448(%rsp), %rcx
  call Lu_full384mul
  leaq 1648(%rsp), %rdi
  call Lu_full384store
  leaq 5296(%rsp), %rsi
  leaq 6400(%rsp), %rcx
  call Lu_full384mul
  leaq 1696(%rsp), %rdi
  call Lu_full384store
  leaq 5104(%rsp), %rsi
  leaq 6448(%rsp), %rcx
  call Lu_full384mul
  leaq 1744(%rsp), %rdi
  call Lu_full384store
  leaq 5440(%rsp), %rsi
  leaq 6400(%rsp), %rcx
  call Lu_full384mul
  leaq 1792(%rsp), %rdi
  call Lu_full384store
  leaq 5344(%rsp), %rsi
  leaq 6448(%rsp), %rcx
  call Lu_full384mul
  leaq 1840(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  leaq 5344(%rsp), %rcx
  call Lu_full384plus
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  leaq 6256(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  call Lu_full384sqr
  leaq 4912(%rsp), %rcx
  call Lu_full384less
  leaq 1792(%rsp), %rcx
  call Lu_full384less
  leaq 4096(%rsp), %rdi
  call Lu_full384store
  leaq 1792(%rsp), %rcx
  call Lu_full384less
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  leaq 4480(%rsp), %rcx
  leaq 1840(%rsp), %r15
  call Lu_full384mulless
  leaq 4144(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  leaq 5344(%rsp), %rcx
  call Lu_full384less
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  leaq 6256(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  call Lu_full384sqr
  leaq 4912(%rsp), %rcx
  call Lu_full384less
  leaq 1792(%rsp), %rcx
  call Lu_full384less
  leaq 2656(%rsp), %rdi
  call Lu_full384store
  leaq 1792(%rsp), %rcx
  call Lu_full384less
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  leaq 4480(%rsp), %rcx
  leaq 1840(%rsp), %r15
  call Lu_full384mulplus
  leaq 2704(%rsp), %rdi
  call Lu_full384store
  leaq 6160(%rsp), %rsi
  leaq 6304(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 6304(%rsp), %rsi
  leaq 6208(%rsp), %rcx
  call Lu_full384mul
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  leaq 5104(%rsp), %rcx
  call Lu_full384plus
  leaq 4672(%rsp), %rdi
  call Lu_full384store
  leaq 4672(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4672(%rsp), %rdi
  call Lu_full384store
  leaq 4672(%rsp), %rsi
  call Lu_full384sqr
  leaq 4912(%rsp), %rcx
  call Lu_full384less
  leaq 1696(%rsp), %rcx
  call Lu_full384less
  leaq 4000(%rsp), %rdi
  call Lu_full384store
  leaq 1696(%rsp), %rcx
  call Lu_full384less
  leaq 4720(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4672(%rsp), %rdi
  call Lu_full384store
  leaq 4672(%rsp), %rsi
  leaq 4720(%rsp), %rcx
  leaq 1744(%rsp), %r15
  call Lu_full384mulless
  leaq 4048(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  leaq 5104(%rsp), %rcx
  call Lu_full384less
  leaq 4672(%rsp), %rdi
  call Lu_full384store
  leaq 4672(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  call Lu_full384sqr
  leaq 4912(%rsp), %rcx
  call Lu_full384less
  leaq 1696(%rsp), %rcx
  call Lu_full384less
  leaq 2752(%rsp), %rdi
  call Lu_full384store
  leaq 1696(%rsp), %rcx
  call Lu_full384less
  leaq 4672(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  leaq 4672(%rsp), %rcx
  leaq 1744(%rsp), %r15
  call Lu_full384mulplus
  leaq 2800(%rsp), %rdi
  call Lu_full384store
  leaq 6064(%rsp), %rsi
  leaq 4480(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 6112(%rsp), %rcx
  call Lu_full384mul
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  leaq 4432(%rsp), %rcx
  call Lu_full384plus
  leaq 4672(%rsp), %rdi
  call Lu_full384store
  leaq 4672(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4672(%rsp), %rdi
  call Lu_full384store
  leaq 4672(%rsp), %rsi
  call Lu_full384sqr
  leaq 4912(%rsp), %rcx
  call Lu_full384less
  leaq 1600(%rsp), %rcx
  call Lu_full384less
  leaq 3904(%rsp), %rdi
  call Lu_full384store
  leaq 1600(%rsp), %rcx
  call Lu_full384less
  leaq 4720(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4672(%rsp), %rdi
  call Lu_full384store
  leaq 4672(%rsp), %rsi
  leaq 4720(%rsp), %rcx
  leaq 1648(%rsp), %r15
  call Lu_full384mulless
  leaq 3952(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  leaq 4432(%rsp), %rcx
  call Lu_full384less
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  call Lu_full384sqr
  leaq 4912(%rsp), %rcx
  call Lu_full384less
  leaq 1600(%rsp), %rcx
  call Lu_full384less
  leaq 2848(%rsp), %rdi
  call Lu_full384store
  leaq 1600(%rsp), %rcx
  call Lu_full384less
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  leaq 4432(%rsp), %rcx
  leaq 1648(%rsp), %r15
  call Lu_full384mulplus
  leaq 2896(%rsp), %rdi
  call Lu_full384store
  leaq 5968(%rsp), %rsi
  leaq 4480(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 6016(%rsp), %rcx
  call Lu_full384mul
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  leaq 4624(%rsp), %rcx
  call Lu_full384plus
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  call Lu_full384sqr
  leaq 4912(%rsp), %rcx
  call Lu_full384less
  leaq 1504(%rsp), %rcx
  call Lu_full384less
  leaq 3808(%rsp), %rdi
  call Lu_full384store
  leaq 1504(%rsp), %rcx
  call Lu_full384less
  leaq 4672(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 4672(%rsp), %rcx
  leaq 1552(%rsp), %r15
  call Lu_full384mulless
  leaq 3856(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  leaq 4624(%rsp), %rcx
  call Lu_full384less
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  call Lu_full384sqr
  leaq 4912(%rsp), %rcx
  call Lu_full384less
  leaq 1504(%rsp), %rcx
  call Lu_full384less
  leaq 2944(%rsp), %rdi
  call Lu_full384store
  leaq 1504(%rsp), %rcx
  call Lu_full384less
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  leaq 4480(%rsp), %rcx
  leaq 1552(%rsp), %r15
  call Lu_full384mulplus
  leaq 2992(%rsp), %rdi
  call Lu_full384store
  leaq 5872(%rsp), %rsi
  leaq 4432(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 5920(%rsp), %rcx
  call Lu_full384mul
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  leaq 5152(%rsp), %rcx
  call Lu_full384plus
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  call Lu_full384sqr
  leaq 4912(%rsp), %rcx
  call Lu_full384less
  leaq 1408(%rsp), %rcx
  call Lu_full384less
  leaq 3712(%rsp), %rdi
  call Lu_full384store
  leaq 1408(%rsp), %rcx
  call Lu_full384less
  leaq 4624(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 4624(%rsp), %rcx
  leaq 1456(%rsp), %r15
  call Lu_full384mulless
  leaq 3760(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  leaq 5152(%rsp), %rcx
  call Lu_full384less
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  call Lu_full384sqr
  leaq 4912(%rsp), %rcx
  call Lu_full384less
  leaq 1408(%rsp), %rcx
  call Lu_full384less
  leaq 3040(%rsp), %rdi
  call Lu_full384store
  leaq 1408(%rsp), %rcx
  call Lu_full384less
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  leaq 4480(%rsp), %rcx
  leaq 1456(%rsp), %r15
  call Lu_full384mulplus
  leaq 3088(%rsp), %rdi
  call Lu_full384store
  leaq 5776(%rsp), %rsi
  leaq 4432(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 5824(%rsp), %rcx
  call Lu_full384mul
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  leaq 4576(%rsp), %rcx
  call Lu_full384plus
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  call Lu_full384sqr
  leaq 4912(%rsp), %rcx
  call Lu_full384less
  leaq 1312(%rsp), %rcx
  call Lu_full384less
  leaq 3616(%rsp), %rdi
  call Lu_full384store
  leaq 1312(%rsp), %rcx
  call Lu_full384less
  leaq 4624(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 4624(%rsp), %rcx
  leaq 1360(%rsp), %r15
  call Lu_full384mulless
  leaq 3664(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  leaq 4576(%rsp), %rcx
  call Lu_full384less
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  call Lu_full384sqr
  leaq 4912(%rsp), %rcx
  call Lu_full384less
  leaq 1312(%rsp), %rcx
  call Lu_full384less
  leaq 3136(%rsp), %rdi
  call Lu_full384store
  leaq 1312(%rsp), %rcx
  call Lu_full384less
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  leaq 4480(%rsp), %rcx
  leaq 1360(%rsp), %r15
  call Lu_full384mulplus
  leaq 3184(%rsp), %rdi
  call Lu_full384store
  leaq 5680(%rsp), %rsi
  leaq 4432(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 5728(%rsp), %rcx
  call Lu_full384mul
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  leaq 5248(%rsp), %rcx
  call Lu_full384plus
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  call Lu_full384sqr
  leaq 4912(%rsp), %rcx
  call Lu_full384less
  leaq 1216(%rsp), %rcx
  call Lu_full384less
  leaq 3520(%rsp), %rdi
  call Lu_full384store
  leaq 1216(%rsp), %rcx
  call Lu_full384less
  leaq 4624(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 4624(%rsp), %rcx
  leaq 1264(%rsp), %r15
  call Lu_full384mulless
  leaq 3568(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  leaq 5248(%rsp), %rcx
  call Lu_full384less
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  call Lu_full384sqr
  leaq 4912(%rsp), %rcx
  call Lu_full384less
  leaq 1216(%rsp), %rcx
  call Lu_full384less
  leaq 3232(%rsp), %rdi
  call Lu_full384store
  leaq 1216(%rsp), %rcx
  call Lu_full384less
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  leaq 4480(%rsp), %rcx
  leaq 1264(%rsp), %r15
  call Lu_full384mulplus
  leaq 3280(%rsp), %rdi
  call Lu_full384store
  leaq 5584(%rsp), %rsi
  leaq 4432(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 5632(%rsp), %rcx
  call Lu_full384mul
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  leaq 4528(%rsp), %rcx
  call Lu_full384plus
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  call Lu_full384sqr
  leaq 4912(%rsp), %rcx
  call Lu_full384less
  leaq 1120(%rsp), %rcx
  call Lu_full384less
  leaq 3424(%rsp), %rdi
  call Lu_full384store
  leaq 1120(%rsp), %rcx
  call Lu_full384less
  leaq 4624(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4480(%rsp), %rsi
  leaq 4624(%rsp), %rcx
  leaq 1168(%rsp), %r15
  call Lu_full384mulless
  leaq 3472(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  leaq 4528(%rsp), %rcx
  call Lu_full384less
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384sqr
  leaq 4912(%rsp), %rcx
  call Lu_full384less
  leaq 1120(%rsp), %rcx
  call Lu_full384less
  leaq 3328(%rsp), %rdi
  call Lu_full384store
  leaq 1120(%rsp), %rcx
  call Lu_full384less
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  call Lu_full384plusself
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  leaq 1168(%rsp), %r15
  call Lu_full384mulplus
  leaq 3376(%rsp), %rdi
  call Lu_full384store
  leaq 5488(%rsp), %rsi
  leaq 4432(%rsp), %rcx
  call Lu_full384mul
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 5536(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4864(%rsp), %rsi
  call Lu_full384load
  leaq 5152(%rsp), %rcx
  call Lu_full384less
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 4336(%rsp), %rcx
  call Lu_full384mul
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  call Lu_full384sqr
  leaq 4816(%rsp), %rcx
  call Lu_full384less
  leaq 1408(%rsp), %rcx
  call Lu_full384less
  leaq 2560(%rsp), %rdi
  call Lu_full384store
  leaq 1408(%rsp), %rsi
  call Lu_full384load
  leaq 2560(%rsp), %rcx
  call Lu_full384less
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  call Lu_full384load
  call Lu_full384plusself
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 4480(%rsp), %rcx
  leaq 1456(%rsp), %r15
  call Lu_full384mulless
  leaq 2608(%rsp), %rdi
  call Lu_full384store
  leaq 4864(%rsp), %rsi
  call Lu_full384load
  leaq 5152(%rsp), %rcx
  call Lu_full384plus
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 4336(%rsp), %rcx
  call Lu_full384mul
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384sqr
  leaq 4816(%rsp), %rcx
  call Lu_full384less
  leaq 1408(%rsp), %rcx
  call Lu_full384less
  leaq 1888(%rsp), %rdi
  call Lu_full384store
  leaq 1408(%rsp), %rsi
  call Lu_full384load
  leaq 1888(%rsp), %rcx
  call Lu_full384less
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  call Lu_full384plusself
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 4432(%rsp), %rcx
  leaq 1456(%rsp), %r15
  call Lu_full384mulplus
  leaq 1936(%rsp), %rdi
  call Lu_full384store
  leaq 5056(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  leaq 5392(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4864(%rsp), %rsi
  call Lu_full384load
  leaq 4576(%rsp), %rcx
  call Lu_full384less
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 4336(%rsp), %rcx
  call Lu_full384mul
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  call Lu_full384sqr
  leaq 4816(%rsp), %rcx
  call Lu_full384less
  leaq 1312(%rsp), %rcx
  call Lu_full384less
  leaq 2464(%rsp), %rdi
  call Lu_full384store
  leaq 1312(%rsp), %rsi
  call Lu_full384load
  leaq 2464(%rsp), %rcx
  call Lu_full384less
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  call Lu_full384load
  call Lu_full384plusself
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 4480(%rsp), %rcx
  leaq 1360(%rsp), %r15
  call Lu_full384mulless
  leaq 2512(%rsp), %rdi
  call Lu_full384store
  leaq 4864(%rsp), %rsi
  call Lu_full384load
  leaq 4576(%rsp), %rcx
  call Lu_full384plus
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 4336(%rsp), %rcx
  call Lu_full384mul
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384sqr
  leaq 4816(%rsp), %rcx
  call Lu_full384less
  leaq 1312(%rsp), %rcx
  call Lu_full384less
  leaq 1984(%rsp), %rdi
  call Lu_full384store
  leaq 1312(%rsp), %rsi
  call Lu_full384load
  leaq 1984(%rsp), %rcx
  call Lu_full384less
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  call Lu_full384plusself
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 4432(%rsp), %rcx
  leaq 1360(%rsp), %r15
  call Lu_full384mulplus
  leaq 2032(%rsp), %rdi
  call Lu_full384store
  leaq 4960(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4384(%rsp), %rsi
  leaq 5008(%rsp), %rcx
  call Lu_full384mul
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4864(%rsp), %rsi
  call Lu_full384load
  leaq 5248(%rsp), %rcx
  call Lu_full384less
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 4336(%rsp), %rcx
  call Lu_full384mul
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  call Lu_full384sqr
  leaq 4816(%rsp), %rcx
  call Lu_full384less
  leaq 1216(%rsp), %rcx
  call Lu_full384less
  leaq 2368(%rsp), %rdi
  call Lu_full384store
  leaq 1216(%rsp), %rsi
  call Lu_full384load
  leaq 2368(%rsp), %rcx
  call Lu_full384less
  leaq 4480(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  call Lu_full384load
  call Lu_full384plusself
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 4480(%rsp), %rcx
  leaq 1264(%rsp), %r15
  call Lu_full384mulless
  leaq 2416(%rsp), %rdi
  call Lu_full384store
  leaq 4864(%rsp), %rsi
  call Lu_full384load
  leaq 5248(%rsp), %rcx
  call Lu_full384plus
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4432(%rsp), %rsi
  leaq 4336(%rsp), %rcx
  call Lu_full384mul
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384sqr
  leaq 4816(%rsp), %rcx
  call Lu_full384less
  leaq 1216(%rsp), %rcx
  call Lu_full384less
  leaq 2080(%rsp), %rdi
  call Lu_full384store
  leaq 1216(%rsp), %rsi
  call Lu_full384load
  leaq 2080(%rsp), %rcx
  call Lu_full384less
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  call Lu_full384plusself
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 4432(%rsp), %rcx
  leaq 1264(%rsp), %r15
  call Lu_full384mulplus
  leaq 2128(%rsp), %rdi
  call Lu_full384store
  leaq 4864(%rsp), %rsi
  call Lu_full384load
  leaq 4528(%rsp), %rcx
  call Lu_full384less
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384sqr
  leaq 4816(%rsp), %rcx
  call Lu_full384less
  leaq 1120(%rsp), %rcx
  call Lu_full384less
  leaq 2272(%rsp), %rdi
  call Lu_full384store
  leaq 1120(%rsp), %rsi
  call Lu_full384load
  leaq 2272(%rsp), %rcx
  call Lu_full384less
  leaq 4432(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  call Lu_full384plusself
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 4432(%rsp), %rcx
  leaq 1168(%rsp), %r15
  call Lu_full384mulless
  leaq 2320(%rsp), %rdi
  call Lu_full384store
  leaq 4864(%rsp), %rsi
  call Lu_full384load
  leaq 4528(%rsp), %rcx
  call Lu_full384plus
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  call Lu_full384mul
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384sqr
  leaq 4816(%rsp), %rcx
  call Lu_full384less
  leaq 1120(%rsp), %rcx
  call Lu_full384less
  leaq 2176(%rsp), %rdi
  call Lu_full384store
  leaq 1120(%rsp), %rsi
  call Lu_full384load
  leaq 2176(%rsp), %rcx
  call Lu_full384less
  leaq 4384(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  call Lu_full384load
  call Lu_full384plusself
  leaq 4336(%rsp), %rdi
  call Lu_full384store
  leaq 4336(%rsp), %rsi
  leaq 4384(%rsp), %rcx
  leaq 1168(%rsp), %r15
  call Lu_full384mulplus
  leaq 2224(%rsp), %rdi
  call Lu_full384store
Lfastp384_times_adx_planes:
  leaq 1120(%rsp), %rsi
  leaq 10336(%rsp), %rdi
  movl $2, %r8d
Lfastp384_times_adx_group:
  movl $12, %ecx
Lfastp384_times_adx_word:
  vmovq 0(%rsi), %xmm0
  vmovq 768(%rsi), %xmm8
  vpunpcklbw %xmm8, %xmm0, %xmm0
  vmovq 96(%rsi), %xmm1
  vmovq 864(%rsi), %xmm8
  vpunpcklbw %xmm8, %xmm1, %xmm1
  vmovq 192(%rsi), %xmm2
  vmovq 960(%rsi), %xmm8
  vpunpcklbw %xmm8, %xmm2, %xmm2
  vmovq 288(%rsi), %xmm3
  vmovq 1056(%rsi), %xmm8
  vpunpcklbw %xmm8, %xmm3, %xmm3
  vmovq 384(%rsi), %xmm4
  vmovq 1152(%rsi), %xmm8
  vpunpcklbw %xmm8, %xmm4, %xmm4
  vmovq 480(%rsi), %xmm5
  vmovq 1248(%rsi), %xmm8
  vpunpcklbw %xmm8, %xmm5, %xmm5
  vmovq 576(%rsi), %xmm6
  vmovq 1344(%rsi), %xmm8
  vpunpcklbw %xmm8, %xmm6, %xmm6
  vmovq 672(%rsi), %xmm7
  vmovq 1440(%rsi), %xmm8
  vpunpcklbw %xmm8, %xmm7, %xmm7
  vpunpckhbw %xmm4, %xmm0, %xmm8
  vpunpcklbw %xmm4, %xmm0, %xmm0
  vpunpckhbw %xmm5, %xmm1, %xmm4
  vpunpcklbw %xmm5, %xmm1, %xmm1
  vpunpckhbw %xmm6, %xmm2, %xmm5
  vpunpcklbw %xmm6, %xmm2, %xmm2
  vpunpckhbw %xmm7, %xmm3, %xmm6
  vpunpcklbw %xmm7, %xmm3, %xmm3
  vpunpckhbw %xmm2, %xmm0, %xmm9
  vpunpcklbw %xmm2, %xmm0, %xmm0
  vpunpckhbw %xmm5, %xmm8, %xmm2
  vpunpcklbw %xmm5, %xmm8, %xmm8
  vpunpckhbw %xmm3, %xmm1, %xmm5
  vpunpcklbw %xmm3, %xmm1, %xmm1
  vpunpckhbw %xmm6, %xmm4, %xmm3
  vpunpcklbw %xmm6, %xmm4, %xmm4
  vpunpckhbw %xmm1, %xmm0, %xmm10
  vpunpcklbw %xmm1, %xmm0, %xmm0
  vpunpckhbw %xmm5, %xmm9, %xmm1
  vpunpcklbw %xmm5, %xmm9, %xmm9
  vpunpckhbw %xmm4, %xmm8, %xmm5
  vpunpcklbw %xmm4, %xmm8, %xmm8
  vpunpckhbw %xmm3, %xmm2, %xmm4
  vpunpcklbw %xmm3, %xmm2, %xmm2
  vmovdqu %xmm0, 0(%rdi)
  vmovdqu %xmm10, 16(%rdi)
  vmovdqu %xmm9, 32(%rdi)
  vmovdqu %xmm1, 48(%rdi)
  vmovdqu %xmm8, 64(%rdi)
  vmovdqu %xmm5, 80(%rdi)
  vmovdqu %xmm2, 96(%rdi)
  vmovdqu %xmm4, 112(%rdi)
  addq $8, %rsi
  addq $256, %rdi
  decl %ecx
  jne Lfastp384_times_adx_word
  addq $1440, %rsi
  subq $2944, %rdi
  decl %r8d
  jne Lfastp384_times_adx_group
  leaq 880(%rsp), %rbx
  leaq 8800(%rsp), %rbp
  leaq Lu_constants+2928(%rip), %r12
  movl $4, %r13d
Lfastp384_times_adx_digits:
  vmovdqu (%rbx), %xmm0
  vpshufb Lu_constants+2992(%rip), %xmm0, %xmm1
  vpxor %xmm0, %xmm0, %xmm0
  vpslld $0, %xmm1, %xmm2
  vpand Lu_constants+3008(%rip), %xmm2, %xmm2
  vpor %xmm2, %xmm0, %xmm0
  vpslld $2, %xmm1, %xmm2
  vpand Lu_constants+3024(%rip), %xmm2, %xmm2
  vpor %xmm2, %xmm0, %xmm0
  vpslld $4, %xmm1, %xmm2
  vpand Lu_constants+3040(%rip), %xmm2, %xmm2
  vpor %xmm2, %xmm0, %xmm0
  vpslld $6, %xmm1, %xmm2
  vpand Lu_constants+3056(%rip), %xmm2, %xmm2
  vpor %xmm2, %xmm0, %xmm0
  vpcmpgtb Lu_constants+3072(%rip), %xmm0, %xmm1
  vpxor Lu_constants+3088(%rip), %xmm1, %xmm1
  vpxor %xmm1, %xmm0, %xmm0
  vpand Lu_constants+3072(%rip), %xmm0, %xmm0
  vpxor 864(%rsp), %xmm1, %xmm1
  vpxor (%r12), %xmm1, %xmm1
  vpshufb Lu_constants+2144(%rip), %xmm1, %xmm2
  vmovdqu %xmm2, 944(%rsp)
  vpshufb Lu_constants+2368(%rip), %xmm1, %xmm2
  vmovdqu %xmm2, 960(%rsp)
  vpshufb Lu_constants+2384(%rip), %xmm1, %xmm2
  vmovdqu %xmm2, 976(%rsp)
  vpshufb Lu_constants+2400(%rip), %xmm1, %xmm2
  vmovdqu %xmm2, 992(%rsp)
  vpshufb Lu_constants+2416(%rip), %xmm1, %xmm2
  vmovdqu %xmm2, 1008(%rsp)
  vpshufb Lu_constants+2432(%rip), %xmm1, %xmm2
  vmovdqu %xmm2, 1024(%rsp)
  vpshufb Lu_constants+2448(%rip), %xmm1, %xmm2
  vmovdqu %xmm2, 1040(%rsp)
  vpshufb Lu_constants+3104(%rip), %xmm1, %xmm2
  vmovdqu %xmm2, 1056(%rsp)
  leaq 10336(%rsp), %rdi
  movq %rbp, %rsi
  leaq 944(%rsp), %rdx
  call Lu_full384look2x16x96
  leaq 944(%rsp), %rsi
  leaq 1488(%rbp), %r8
  movl $16, %r9d
Lfastp384_times_adx_negate:
  vmovdqu (%rsi), %xmm0
  vmovq %xmm0, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  subq %rdx, %rax
  addq %rax, 0(%r8)
  adcq %rcx, 8(%r8)
  adcq %rdi, 16(%r8)
  adcq %rdx, 24(%r8)
  adcq %rdx, 32(%r8)
  adcq %rdx, 40(%r8)
  addq $8, %rsi
  subq $96, %r8
  decl %r9d
  jne Lfastp384_times_adx_negate
  addq $12, %rbx
  subq $1536, %rbp
  addq $16, %r12
  decl %r13d
  jne Lfastp384_times_adx_digits
Lfastp384_times_adx_start:
  vmovdqu 4192(%rsp), %xmm0
  vmovdqu %xmm0, 176(%rsp)
  vmovdqu 4208(%rsp), %xmm0
  vmovdqu %xmm0, 192(%rsp)
  vmovdqu 4224(%rsp), %xmm0
  vmovdqu %xmm0, 208(%rsp)
  vmovdqu 4240(%rsp), %xmm0
  vmovdqu %xmm0, 320(%rsp)
  vmovdqu 4256(%rsp), %xmm0
  vmovdqu %xmm0, 336(%rsp)
  vmovdqu 4272(%rsp), %xmm0
  vmovdqu %xmm0, 352(%rsp)
  leaq Lu_constants+3120(%rip), %rax
  vmovdqu (%rax), %xmm0
  vmovdqu %xmm0, 368(%rsp)
  vmovdqu 16(%rax), %xmm0
  vmovdqu %xmm0, 384(%rsp)
  vmovdqu 32(%rax), %xmm0
  vmovdqu %xmm0, 400(%rsp)
  leaq 1072(%rsp), %rsi
  call Lu_full384sqr
  leaq 416(%rsp), %rdi
  call Lu_full384store
  leaq 176(%rsp), %rsi
  call Lu_full384load
  leaq 416(%rsp), %rcx
  call Lu_full384less
  leaq 464(%rsp), %rdi
  call Lu_full384store
  call Lu_full384load
  leaq 416(%rsp), %rcx
  call Lu_full384plus
  leaq 416(%rsp), %rdi
  call Lu_full384store
  leaq 464(%rsp), %rsi
  leaq 416(%rsp), %rcx
  call Lu_full384mul
  leaq 416(%rsp), %rdi
  call Lu_full384store
  call Lu_full384plusself
  leaq 416(%rsp), %rcx
  call Lu_full384plus
  leaq 272(%rsp), %rdi
  call Lu_full384store
  leaq 320(%rsp), %rsi
  call Lu_full384sqr
  call Lu_full384opposite
  leaq 128(%rsp), %rdi
  call Lu_full384store
  leaq 4288(%rsp), %rax
  vmovq %rax, %xmm13
  movl $63, %eax
Lfastp384_times_adx_window:
  vmovq %rax, %xmm14
  movl $6, %eax
  vmovq %rax, %xmm15
  leaq 256(%rsp), %rsi
  jmp Lfastp384_times_adx_double
  .p2align 6, 0xcc
Lfastp384_times_adx_tangent:
  xorl %ebp, %ebp
  movq -32(,%rsi,1), %rdx
  mulxq 8(%rsi), %rax, %r14
  mulxq -24(%rsi), %rcx, %rdi
  mulxq 0(%rsi), %r8, %r13
  mulxq -16(%rsi), %r10, %r11
  adcq %r10, %rdi
  mulxq -8(%rsi), %r9, %r12
  adcq %r9, %r11
  adcq %r8, %r12
  movq -24(%rsi,%rbp,1), %rdx
  mulxq -8(%rsi), %r9, %r8
  adcq %rax, %r13
  adcq %rbp, %r14
  xorl %ebp, %ebp
  mulxq -16(%rsi), %rbx, %r10
  adoxq %r10, %r9
  adcxq %rbx, %r11
  adcxq %r9, %r12
  mulxq 0(%rsi), %rax, %rbx
  adoxq %r8, %rax
  adcxq %rax, %r13
  mulxq 8(%rsi), %r10, %r15
  adoxq %rbx, %r10
  adoxq %rbp, %r15
  adcq %r10, %r14
  movq -16(%rsi,%rbp,1), %rdx
  adcq %rbp, %r15
  mulxq -8(%rsi), %r10, %r9
  xorl %ebp, %ebp
  adcxq %r10, %r13
  mulxq 0(%rsi), %r8, %rax
  adoxq %r9, %r8
  adcxq %r8, %r14
  mulxq 8(%rsi), %r10, %rbx
  adoxq %rax, %r10
  adoxq %rbp, %rbx
  adcq %r10, %r15
  adcq %rbp, %rbx
  movq -8(%rsi,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 8(%rsi), %rax, %r8
  mulxq 0(%rsi), %r10, %r9
  adoxq %r9, %rax
  adoxq %rbp, %r8
  adcxq %r10, %r15
  movq (%rsi,%rbp,1), %rdx
  adcq %rax, %rbx
  mulxq 8(%rsi), %r10, %r9
  adcq %rbp, %r8
  xorl %ebp, %ebp
  adcq %r10, %r8
  adcq %rbp, %r9
  xorl %r10d, %r10d
  movq -32(%rsi,%r10,1), %rdx
  xorl %eax, %eax
  mulxq %rdx, %rax, %rbp
  movq %rax, 24(%rsp)
  movq -24(%rsi,%r10,1), %rdx
  adcxq %rcx, %rcx
  adcxq %rdi, %rdi
  adcxq %r11, %r11
  adoxq %rbp, %rcx
  mulxq %rdx, %rax, %rbp
  movq -16(%rsi,%r10,1), %rdx
  movq %rcx, 32(%rsp)
  adcxq %r12, %r12
  adoxq %rax, %rdi
  adoxq %rbp, %r11
  mulxq %rdx, %rax, %rbp
  movq -8(%rsi,%r10,1), %rdx
  adcxq %r13, %r13
  adoxq %rax, %r12
  adoxq %rbp, %r13
  movq %rdi, 40(%rsp)
  mulxq %rdx, %rax, %rbp
  movq (%rsi,%r10,1), %rdx
  adcxq %r14, %r14
  adcxq %r15, %r15
  adcxq %rbx, %rbx
  adcxq %r8, %r8
  adoxq %rax, %r14
  adoxq %rbp, %r15
  mulxq %rdx, %rax, %rbp
  movq %r12, 56(%rsp)
  movq 8(%rsi,%r10,1), %rdx
  adoxq %rax, %rbx
  adoxq %rbp, %r8
  movq %r8, 96(%rsp)
  mulxq %rdx, %rax, %rbp
  adcxq %r9, %r9
  adcxq %r10, %r10
  movq %r14, 72(%rsp)
  movq 64(,%rsi,1), %rdx
  mulxq 72(%rsi), %rcx, %rdi
  movq %r13, 64(%rsp)
  adoxq %rax, %r9
  movq %r9, 104(%rsp)
  mulxq 104(%rsi), %rax, %r14
  adoxq %rbp, %r10
  movq %r10, 112(%rsp)
  movq %r11, 48(%rsp)
  mulxq 80(%rsi), %r10, %r11
  xorl %ebp, %ebp
  xorl %ebp, %ebp
  mulxq 96(%rsi), %r8, %r13
  mulxq 88(%rsi), %r9, %r12
  movq 72(%rsi,%rbp,1), %rdx
  movq %rbx, 88(%rsp)
  adcq %r10, %rdi
  mulxq 80(%rsi), %rbx, %r10
  adcq %r9, %r11
  adcq %r8, %r12
  adcq %rax, %r13
  adcq %rbp, %r14
  xorl %ebp, %ebp
  movq %r15, 80(%rsp)
  mulxq 88(%rsi), %r9, %r8
  adcxq %rbx, %r11
  adoxq %r10, %r9
  mulxq 96(%rsi), %rax, %rbx
  adoxq %r8, %rax
  adcxq %r9, %r12
  adcxq %rax, %r13
  mulxq 104(%rsi), %r10, %r15
  adoxq %rbx, %r10
  movq 80(%rsi,%rbp,1), %rdx
  mulxq 96(%rsi), %r8, %rax
  adoxq %rbp, %r15
  adcq %r10, %r14
  adcq %rbp, %r15
  mulxq 88(%rsi), %r10, %r9
  xorl %ebp, %ebp
  adoxq %r9, %r8
  adcxq %r10, %r13
  mulxq 104(%rsi), %r10, %rbx
  adoxq %rax, %r10
  adcxq %r8, %r14
  movq 88(%rsi,%rbp,1), %rdx
  mulxq 104(%rsi), %rax, %r8
  adoxq %rbp, %rbx
  adcq %r10, %r15
  adcq %rbp, %rbx
  xorl %ebp, %ebp
  mulxq 96(%rsi), %r10, %r9
  adoxq %r9, %rax
  adcxq %r10, %r15
  adoxq %rbp, %r8
  adcq %rax, %rbx
  adcq %rbp, %r8
  movq 96(%rsi,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 104(%rsi), %r10, %r9
  adcq %r10, %r8
  adcq %rbp, %r9
  xorl %r10d, %r10d
  xorl %eax, %eax
  movq 64(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  movq 72(%rsi,%r10,1), %rdx
  movq %rax, 0(%rsp)
  adcxq %rcx, %rcx
  adoxq %rbp, %rcx
  mulxq %rdx, %rax, %rbp
  adcxq %rdi, %rdi
  adcxq %r11, %r11
  adoxq %rax, %rdi
  adoxq %rbp, %r11
  adcxq %r12, %r12
  movq 80(%rsi,%r10,1), %rdx
  movq %rdi, 16(%rsp)
  movq %rcx, 8(%rsp)
  mulxq %rdx, %rax, %rbp
  adcxq %r13, %r13
  adoxq %rax, %r12
  movq 88(%rsi,%r10,1), %rdx
  adoxq %rbp, %r13
  adcxq %r14, %r14
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %r14
  adcxq %r15, %r15
  adcxq %rbx, %rbx
  adoxq %rbp, %r15
  movq 96(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %rbx
  adcxq %r8, %r8
  adcxq %r9, %r9
  adoxq %rbp, %r8
  movq 104(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %r9
  adcxq %r10, %r10
  adoxq %rbp, %r10
  xorl %ebp, %ebp
  addq %r8, %r11
  adcq %r9, %r12
  adcq %r10, %r13
  adcq %r9, %r14
  movq %rbp, %rcx
  adcq %r10, %r15
  adcq $0, %rcx
  shldq $32, %r10, %rbp
  shldq $32, %r9, %r10
  movq %r8, %rax
  shlq $32, %rax
  shldq $32, %r8, %r9
  subq %rax, %r11
  sbbq %r9, %rax
  sbbq %r10, %r9
  sbbq %rbp, %r10
  sbbq $0, %rbp
  addq %r8, %r9
  adcq $1, %r10
  adcq $0, %rbp
  addq %rax, %r12
  adcq %r9, %r13
  adcq %r10, %r14
  adcq %rbp, %r15
  movq %r14, %r8
  movl $0, %ebp
  adcq %rcx, %rbx
  adcq $0, %rbp
  addq 0(%rsp), %r8
  movq %r15, %r9
  adcq 8(%rsp), %r9
  movq %rbp, %rcx
  movq %rbx, %r10
  adcq 16(%rsp), %r10
  movq %rbp, %rdi
  adcq %r15, %r11
  adcq %rbx, %r12
  adcq $0, %rcx
  movq %r14, %rax
  shlq $32, %rax
  shldq $32, %rbx, %rbp
  shldq $32, %r15, %rbx
  shldq $32, %r14, %r15
  subq %rax, %r8
  sbbq %r15, %rax
  sbbq %rbx, %r15
  sbbq %rbp, %rbx
  movq $-1, %rdx
  sbbq $0, %rbp
  addq %r14, %r15
  adcq %rdi, %rbx
  adcq $0, %rbp
  addq %rax, %r9
  adcq %r15, %r10
  adcq %rbx, %r11
  adcq %rbp, %r12
  adcq %rcx, %r13
  sbbq %rdx, %rdx
  movq %rdx, %r14
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  subq %r8, %rax
  sbbq %r9, %rcx
  leaq (%rdx,%rdx,1), %rdi
  movq %rax, -128(%rsi)
  sbbq %r10, %rdi
  sbbq %r11, %r14
  movq %rcx, -120(%rsi)
  movq %rdi, -112(%rsi)
  movq %rdx, %r15
  sbbq %r12, %r15
  movq %r14, -104(%rsi)
  movq %r15, -96(%rsi)
  sbbq %r13, %rdx
  xorl %ebp, %ebp
  movq %rdx, -88(%rsi)
  movq 64(,%rsi,1), %rdx
  mulxq 16(%rsi), %r8, %r9
  mulxq 24(%rsi), %rcx, %r10
  adcxq %rcx, %r9
  mulxq 40(%rsi), %rax, %r12
  adoxq 24(%rsp), %r8
  adoxq 32(%rsp), %r9
  mulxq 32(%rsi), %rbx, %r11
  adcxq %rbx, %r10
  adoxq 40(%rsp), %r10
  adcxq %rax, %r11
  mulxq 48(%rsi), %rdi, %r13
  mulxq 56(%rsi), %rcx, %r14
  movq 72(%rsi,%rbp,1), %rdx
  adcxq %rdi, %r12
  adoxq 48(%rsp), %r11
  movq %r8, 0(%rsp)
  adoxq 56(%rsp), %r12
  adcxq %rcx, %r13
  mulxq 16(%rsi), %rdi, %rcx
  mulxq 24(%rsi), %rbx, %r8
  adoxq 64(%rsp), %r13
  adoxq %rbp, %r14
  adcq %rbp, %r14
  xorl %ebp, %ebp
  adoxq %rcx, %rbx
  adcxq %rdi, %r9
  adcxq %rbx, %r10
  mulxq 32(%rsi), %rax, %rdi
  adoxq %r8, %rax
  mulxq 40(%rsi), %rcx, %rbx
  adcxq %rax, %r11
  adoxq %rdi, %rcx
  movq %r9, 8(%rsp)
  mulxq 48(%rsi), %r8, %rax
  mulxq 56(%rsi), %rdi, %r15
  adoxq %rbx, %r8
  adcxq %rcx, %r12
  adcxq %r8, %r13
  adoxq %rax, %rdi
  adoxq %rbp, %r15
  movq 80(%rsi,%rbp,1), %rdx
  adcq %rdi, %r14
  adcq %rbp, %r15
  xorl %ebp, %ebp
  mulxq 24(%rsi), %r9, %r8
  mulxq 16(%rsi), %rdi, %rcx
  adoxq %rcx, %r9
  adcxq %rdi, %r10
  adcxq %r9, %r11
  mulxq 32(%rsi), %rax, %rdi
  adoxq %r8, %rax
  adcxq %rax, %r12
  mulxq 40(%rsi), %rcx, %r9
  adoxq %rdi, %rcx
  mulxq 56(%rsi), %rdi, %rbx
  adcxq %rcx, %r13
  mulxq 48(%rsi), %r8, %rax
  adoxq %r9, %r8
  movq %r10, 16(%rsp)
  adcxq %r8, %r14
  adoxq %rax, %rdi
  adoxq %rbp, %rbx
  adcq %rdi, %r15
  movq 88(%rsi,%rbp,1), %rdx
  mulxq 24(%rsi), %r10, %r9
  mulxq 16(%rsi), %rdi, %rcx
  adcq %rbp, %rbx
  xorl %ebp, %ebp
  adoxq %rcx, %r10
  adcxq %rdi, %r11
  adcxq %r10, %r12
  mulxq 32(%rsi), %rax, %rdi
  adoxq %r9, %rax
  adcxq %rax, %r13
  mulxq 40(%rsi), %rcx, %r10
  adoxq %rdi, %rcx
  mulxq 48(%rsi), %r9, %rax
  adoxq %r10, %r9
  adcxq %rcx, %r14
  adcxq %r9, %r15
  mulxq 56(%rsi), %rdi, %r8
  adoxq %rax, %rdi
  adoxq %rbp, %r8
  adcq %rdi, %rbx
  movq 96(%rsi,%rbp,1), %rdx
  adcq %rbp, %r8
  xorl %ebp, %ebp
  mulxq 16(%rsi), %rdi, %rcx
  adcxq %rdi, %r12
  mulxq 24(%rsi), %r10, %rax
  adoxq %rcx, %r10
  mulxq 32(%rsi), %rdi, %rcx
  adoxq %rax, %rdi
  adcxq %r10, %r13
  mulxq 40(%rsi), %r10, %rax
  adoxq %rcx, %r10
  adcxq %rdi, %r14
  mulxq 48(%rsi), %rdi, %rcx
  adoxq %rax, %rdi
  adcxq %r10, %r15
  adcxq %rdi, %rbx
  mulxq 56(%rsi), %r10, %r9
  adoxq %rcx, %r10
  adoxq %rbp, %r9
  adcq %r10, %r8
  movq 104(%rsi,%rbp,1), %rdx
  adcq %rbp, %r9
  xorl %ebp, %ebp
  mulxq 16(%rsi), %rdi, %rcx
  adcxq %rdi, %r13
  mulxq 24(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r14
  mulxq 32(%rsi), %rcx, %rax
  adoxq %rdi, %rcx
  adcxq %rcx, %r15
  mulxq 40(%rsi), %rdi, %rcx
  adoxq %rax, %rdi
  adcxq %rdi, %rbx
  mulxq 48(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r8
  mulxq 56(%rsi), %rcx, %r10
  adoxq %rdi, %rcx
  adoxq %rbp, %r10
  adcq %rcx, %r9
  adcq %rbp, %r10
  addq 72(%rsp), %r14
  adcq 80(%rsp), %r15
  adcq 88(%rsp), %rbx
  adcq 96(%rsp), %r8
  adcq 104(%rsp), %r9
  adcq 112(%rsp), %r10
  adcq %rbp, %rbp
  addq %r8, %r11
  adcq %r9, %r12
  adcq %r10, %r13
  leaq 1(%rbp), %rdi
  adcq %r9, %r14
  movq %r8, %rax
  movq %rbp, %rcx
  adcq %r10, %r15
  adcq $0, %rcx
  shldq $32, %r10, %rbp
  shldq $32, %r9, %r10
  shldq $32, %r8, %r9
  shlq $32, %rax
  subq %rax, %r11
  sbbq %r9, %rax
  sbbq %r10, %r9
  sbbq %rbp, %r10
  sbbq $0, %rbp
  addq %r8, %r9
  adcq %rdi, %r10
  adcq $0, %rbp
  addq %rax, %r12
  adcq %r9, %r13
  adcq %r10, %r14
  adcq %rbp, %r15
  movq %r14, %r8
  adcq %rcx, %rbx
  movq %rbx, %r10
  movl $0, %ebp
  adcq $0, %rbp
  addq 0(%rsp), %r8
  movq %r15, %r9
  adcq 8(%rsp), %r9
  adcq 16(%rsp), %r10
  movq %rbp, %rdi
  movq %rbp, %rcx
  adcq %r15, %r11
  adcq %rbx, %r12
  adcq $0, %rcx
  shldq $32, %rbx, %rbp
  movq %r14, %rax
  shlq $32, %rax
  shldq $32, %r15, %rbx
  shldq $32, %r14, %r15
  subq %rax, %r8
  sbbq %r15, %rax
  sbbq %rbx, %r15
  sbbq %rbp, %rbx
  sbbq $0, %rbp
  addq %r14, %r15
  adcq %rdi, %rbx
  adcq $0, %rbp
  addq %rax, %r9
  adcq %r15, %r10
  adcq %rbx, %r11
  adcq %rbp, %r12
  movq $-1, %rdx
  adcq %rcx, %r13
  adcq $0, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  adcq %rax, %r8
  adcq %rcx, %r9
  leaq (%rdx,%rdx,1), %rdi
  adcq %rdi, %r10
  movq %r8, 16(%rsi)
  movq %r9, 24(%rsi)
  movq %r10, 32(%rsi)
  adcq %rdx, %r11
  adcq %rdx, %r12
  movq %r11, 40(%rsi)
  movq %r12, 48(%rsi)
  adcq %rdx, %r13
  movq %r13, 56(%rsi)
Lfastp384_times_adx_double:
  movq -128(,%rsi,1), %rdx
  mulxq -80(%rsi), %r8, %r9
  mulxq -72(%rsi), %rcx, %r10
  xorl %ebp, %ebp
  adcq %rcx, %r9
  mulxq -48(%rsi), %rdi, %r13
  mulxq -40(%rsi), %rcx, %r14
  mulxq -64(%rsi), %rbx, %r11
  mulxq -56(%rsi), %rax, %r12
  adcq %rbx, %r10
  movq %r8, 0(%rsp)
  movq -120(%rsi,%rbp,1), %rdx
  adcq %rax, %r11
  adcq %rdi, %r12
  adcq %rcx, %r13
  adcq %rbp, %r14
  xorl %ebp, %ebp
  mulxq -72(%rsi), %rbx, %r8
  mulxq -80(%rsi), %rdi, %rcx
  adcxq %rdi, %r9
  adoxq %rcx, %rbx
  adcxq %rbx, %r10
  movq %r9, 8(%rsp)
  mulxq -64(%rsi), %rax, %rdi
  adoxq %r8, %rax
  adcxq %rax, %r11
  mulxq -56(%rsi), %rcx, %rbx
  adoxq %rdi, %rcx
  adcxq %rcx, %r12
  mulxq -48(%rsi), %r8, %rax
  adoxq %rbx, %r8
  adcxq %r8, %r13
  mulxq -40(%rsi), %rdi, %r15
  movq -112(%rsi,%rbp,1), %rdx
  mulxq -72(%rsi), %r9, %r8
  adoxq %rax, %rdi
  adoxq %rbp, %r15
  adcq %rdi, %r14
  mulxq -80(%rsi), %rdi, %rcx
  adcq %rbp, %r15
  xorl %ebp, %ebp
  adcxq %rdi, %r10
  adoxq %rcx, %r9
  adcxq %r9, %r11
  mulxq -56(%rsi), %rcx, %r9
  mulxq -64(%rsi), %rax, %rdi
  adoxq %r8, %rax
  adoxq %rdi, %rcx
  adcxq %rax, %r12
  mulxq -48(%rsi), %r8, %rax
  adoxq %r9, %r8
  adcxq %rcx, %r13
  adcxq %r8, %r14
  mulxq -40(%rsi), %rdi, %rbx
  adoxq %rax, %rdi
  adoxq %rbp, %rbx
  adcq %rdi, %r15
  movq %r10, 16(%rsp)
  adcq %rbp, %rbx
  movq -104(%rsi,%rbp,1), %rdx
  mulxq -80(%rsi), %rdi, %rcx
  mulxq -72(%rsi), %r10, %r9
  xorl %ebp, %ebp
  adcxq %rdi, %r11
  mulxq -64(%rsi), %rax, %rdi
  adoxq %rcx, %r10
  adoxq %r9, %rax
  adcxq %r10, %r12
  mulxq -56(%rsi), %rcx, %r10
  adoxq %rdi, %rcx
  mulxq -40(%rsi), %rdi, %r8
  adcxq %rax, %r13
  adcxq %rcx, %r14
  mulxq -48(%rsi), %r9, %rax
  adoxq %r10, %r9
  adoxq %rax, %rdi
  adoxq %rbp, %r8
  adcxq %r9, %r15
  adcq %rdi, %rbx
  adcq %rbp, %r8
  movq -96(%rsi,%rbp,1), %rdx
  mulxq -80(%rsi), %rdi, %rcx
  xorl %ebp, %ebp
  adcxq %rdi, %r12
  mulxq -72(%rsi), %r10, %rax
  adoxq %rcx, %r10
  mulxq -64(%rsi), %rdi, %rcx
  adoxq %rax, %rdi
  adcxq %r10, %r13
  mulxq -56(%rsi), %r10, %rax
  adoxq %rcx, %r10
  adcxq %rdi, %r14
  mulxq -48(%rsi), %rdi, %rcx
  adoxq %rax, %rdi
  adcxq %r10, %r15
  mulxq -40(%rsi), %r10, %r9
  adoxq %rcx, %r10
  adoxq %rbp, %r9
  adcxq %rdi, %rbx
  adcq %r10, %r8
  adcq %rbp, %r9
  movq -88(%rsi,%rbp,1), %rdx
  mulxq -80(%rsi), %rdi, %rcx
  xorl %ebp, %ebp
  adcxq %rdi, %r13
  mulxq -72(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r14
  mulxq -64(%rsi), %rcx, %rax
  adoxq %rdi, %rcx
  adcxq %rcx, %r15
  mulxq -56(%rsi), %rdi, %rcx
  adoxq %rax, %rdi
  adcxq %rdi, %rbx
  mulxq -48(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r8
  mulxq -40(%rsi), %rcx, %r10
  adoxq %rdi, %rcx
  adoxq %rbp, %r10
  adcq %rcx, %r9
  adcq %rbp, %r10
  addq %r8, %r11
  movq %rbp, %rcx
  adcq %r9, %r12
  adcq %r10, %r13
  movq %r8, %rax
  adcq %r9, %r14
  adcq %r10, %r15
  adcq $0, %rcx
  shldq $32, %r10, %rbp
  shldq $32, %r9, %r10
  shlq $32, %rax
  shldq $32, %r8, %r9
  subq %rax, %r11
  movq $-1, %rdx
  sbbq %r9, %rax
  sbbq %r10, %r9
  sbbq %rbp, %r10
  sbbq $0, %rbp
  addq %r8, %r9
  adcq $1, %r10
  adcq $0, %rbp
  addq %rax, %r12
  adcq %r9, %r13
  adcq %r10, %r14
  adcq %rbp, %r15
  movl $0, %ebp
  movq %r14, %r8
  adcq %rcx, %rbx
  adcq $0, %rbp
  addq 0(%rsp), %r8
  movq %r15, %r9
  adcq 8(%rsp), %r9
  movq %rbp, %rcx
  movq %rbx, %r10
  movq %rbp, %rdi
  adcq 16(%rsp), %r10
  adcq %r15, %r11
  adcq %rbx, %r12
  adcq $0, %rcx
  movq %r14, %rax
  shldq $32, %rbx, %rbp
  shldq $32, %r15, %rbx
  shlq $32, %rax
  shldq $32, %r14, %r15
  subq %rax, %r8
  sbbq %r15, %rax
  sbbq %rbx, %r15
  sbbq %rbp, %rbx
  sbbq $0, %rbp
  addq %r14, %r15
  adcq %rdi, %rbx
  adcq $0, %rbp
  addq %rax, %r9
  adcq %r15, %r10
  adcq %rbx, %r11
  adcq %rbp, %r12
  adcq %rcx, %r13
  adcq $0, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  adcq %rax, %r8
  adcq %rcx, %r9
  leaq (%rdx,%rdx,1), %rdi
  adcq %rdi, %r10
  adcq %rdx, %r11
  movq %r8, -32(%rsi)
  adcq %rdx, %r12
  adcq %rdx, %r13
  movq %r9, -24(%rsi)
  movq %r10, -16(%rsi)
  movq %r11, -8(%rsi)
  movq %r12, 0(%rsi)
  movq %r13, 8(%rsi)
  movq 16(,%rsi,1), %rdx
  mulxq 24(%rsi), %rcx, %rdi
  mulxq 48(%rsi), %r8, %r13
  mulxq 32(%rsi), %r10, %r11
  xorl %ebp, %ebp
  mulxq 56(%rsi), %rax, %r14
  mulxq 40(%rsi), %r9, %r12
  adoxq -24(%rsi), %rcx
  adcxq %r10, %rdi
  adcxq %r9, %r11
  adcxq %r8, %r12
  movq 24(%rsi,%rbp,1), %rdx
  mulxq 40(%rsi), %r9, %r8
  mulxq 32(%rsi), %rbx, %r10
  adcxq %rax, %r13
  adoxq -16(%rsi), %rdi
  adoxq -8(%rsi), %r11
  adoxq 0(%rsi), %r12
  adoxq 8(%rsi), %r13
  adoxq %rbp, %r14
  adcq %rbp, %r14
  xorl %ebp, %ebp
  adoxq %r10, %r9
  mulxq 56(%rsi), %r10, %r15
  adcxq %rbx, %r11
  mulxq 48(%rsi), %rax, %rbx
  adoxq %r8, %rax
  adoxq %rbx, %r10
  adoxq %rbp, %r15
  adcxq %r9, %r12
  adcxq %rax, %r13
  adcq %r10, %r14
  movq 32(%rsi,%rbp,1), %rdx
  mulxq 40(%rsi), %r10, %r9
  mulxq 48(%rsi), %r8, %rax
  adcq %rbp, %r15
  xorl %ebp, %ebp
  adoxq %r9, %r8
  adcxq %r10, %r13
  adcxq %r8, %r14
  mulxq 56(%rsi), %r10, %rbx
  adoxq %rax, %r10
  movq 40(%rsi,%rbp,1), %rdx
  mulxq 56(%rsi), %rax, %r8
  adoxq %rbp, %rbx
  adcq %r10, %r15
  adcq %rbp, %rbx
  xorl %ebp, %ebp
  mulxq 48(%rsi), %r10, %r9
  adoxq %r9, %rax
  adoxq %rbp, %r8
  adcxq %r10, %r15
  adcq %rax, %rbx
  adcq %rbp, %r8
  movq 48(%rsi,%rbp,1), %rdx
  mulxq 56(%rsi), %r10, %r9
  xorl %ebp, %ebp
  adcq %r10, %r8
  adcq %rbp, %r9
  xorl %r10d, %r10d
  movq 16(%rsi,%r10,1), %rdx
  xorl %eax, %eax
  mulxq %rdx, %rax, %rbp
  adcxq -32(%rsi), %rax
  adcxq %rcx, %rcx
  adoxq -32(%rsi), %rax
  adcxq %rdi, %rdi
  movq 24(%rsi,%r10,1), %rdx
  movq %rax, 0(%rsp)
  adoxq %rbp, %rcx
  adcxq %r11, %r11
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %rdi
  adcxq %r12, %r12
  movq %rcx, 8(%rsp)
  movq 32(%rsi,%r10,1), %rdx
  adoxq %rbp, %r11
  adcxq %r13, %r13
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %r12
  adoxq %rbp, %r13
  movq 40(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  movq 48(%rsi,%r10,1), %rdx
  adcxq %r14, %r14
  adoxq %rax, %r14
  adcxq %r15, %r15
  movq %rdi, 16(%rsp)
  adoxq %rbp, %r15
  mulxq %rdx, %rax, %rbp
  adcxq %rbx, %rbx
  adcxq %r8, %r8
  adcxq %r9, %r9
  movq 56(%rsi,%r10,1), %rdx
  adoxq %rax, %rbx
  adoxq %rbp, %r8
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %r9
  adcxq %r10, %r10
  adoxq %rbp, %r10
  xorl %ebp, %ebp
  addq %r8, %r11
  adcq %r9, %r12
  adcq %r10, %r13
  adcq %r9, %r14
  movq %rbp, %rcx
  adcq %r10, %r15
  adcq $0, %rcx
  movq %r8, %rax
  shldq $32, %r10, %rbp
  shldq $32, %r9, %r10
  shlq $32, %rax
  shldq $32, %r8, %r9
  subq %rax, %r11
  sbbq %r9, %rax
  sbbq %r10, %r9
  sbbq %rbp, %r10
  sbbq $0, %rbp
  addq %r8, %r9
  adcq $1, %r10
  adcq $0, %rbp
  addq %rax, %r12
  adcq %r9, %r13
  adcq %r10, %r14
  adcq %rbp, %r15
  movq %r14, %r8
  adcq %rcx, %rbx
  movq %rbx, %r10
  movl $0, %ebp
  adcq $0, %rbp
  movq %r15, %r9
  addq 0(%rsp), %r8
  adcq 8(%rsp), %r9
  adcq 16(%rsp), %r10
  adcq %r15, %r11
  adcq %rbx, %r12
  movq %rbp, %rdi
  movq %rbp, %rcx
  movq %r14, %rax
  adcq $0, %rcx
  shldq $32, %rbx, %rbp
  shldq $32, %r15, %rbx
  shldq $32, %r14, %r15
  shlq $32, %rax
  subq %rax, %r8
  sbbq %r15, %rax
  sbbq %rbx, %r15
  sbbq %rbp, %rbx
  sbbq $0, %rbp
  addq %r14, %r15
  adcq %rdi, %rbx
  adcq $0, %rbp
  addq %rax, %r9
  adcq %r15, %r10
  adcq %rbx, %r11
  adcq %rbp, %r12
  movq $-1, %rdx
  adcq %rcx, %r13
  adcq $0, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  adcq %rax, %r8
  adcq %rcx, %r9
  movq %r8, -80(%rsi)
  movq %r9, -72(%rsi)
  leaq (%rdx,%rdx,1), %rdi
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  movq %r10, -64(%rsi)
  movq %r11, -56(%rsi)
  movq %r12, -48(%rsi)
  movq %r13, -40(%rsi)
  addq -32(%rsi), %r8
  adcq -24(%rsi), %r9
  adcq -16(%rsi), %r10
  adcq -8(%rsi), %r11
  adcq 0(%rsi), %r12
  adcq 8(%rsi), %r13
  sbbq %rdx, %rdx
  movq %rdx, %rcx
  movl %edx, %eax
  andq Lu_constants+832(%rip), %rdx
  negq %rcx
  addq %rdx, %r8
  movq %r8, -32(%rsi)
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  xorl %ebp, %ebp
  movq %r9, -24(%rsi)
  movq %r10, -16(%rsi)
  movq %r11, -8(%rsi)
  movq %r12, 0(%rsi)
  movq %r13, 8(%rsi)
  movq 64(,%rsi,1), %rdx
  mulxq 136(%rsi), %rax, %r12
  mulxq 112(%rsi), %r8, %r9
  mulxq 120(%rsi), %rcx, %r10
  mulxq 144(%rsi), %rdi, %r13
  mulxq 128(%rsi), %rbx, %r11
  movq %r8, 0(%rsp)
  adcq %rcx, %r9
  mulxq 152(%rsi), %rcx, %r14
  movq 72(%rsi,%rbp,1), %rdx
  adcq %rbx, %r10
  adcq %rax, %r11
  adcq %rdi, %r12
  adcq %rcx, %r13
  adcq %rbp, %r14
  xorl %ebp, %ebp
  mulxq 120(%rsi), %rbx, %r8
  mulxq 112(%rsi), %rdi, %rcx
  adoxq %rcx, %rbx
  adcxq %rdi, %r9
  mulxq 128(%rsi), %rax, %rdi
  adoxq %r8, %rax
  adcxq %rbx, %r10
  mulxq 136(%rsi), %rcx, %rbx
  adoxq %rdi, %rcx
  mulxq 152(%rsi), %rdi, %r15
  adcxq %rax, %r11
  mulxq 144(%rsi), %r8, %rax
  adoxq %rbx, %r8
  adcxq %rcx, %r12
  movq %r9, 8(%rsp)
  adcxq %r8, %r13
  adoxq %rax, %rdi
  adoxq %rbp, %r15
  movq 80(%rsi,%rbp,1), %rdx
  adcq %rdi, %r14
  adcq %rbp, %r15
  mulxq 112(%rsi), %rdi, %rcx
  mulxq 120(%rsi), %r9, %r8
  xorl %ebp, %ebp
  adoxq %rcx, %r9
  adcxq %rdi, %r10
  mulxq 128(%rsi), %rax, %rdi
  adoxq %r8, %rax
  adcxq %r9, %r11
  mulxq 136(%rsi), %rcx, %r9
  movq %r10, 16(%rsp)
  adcxq %rax, %r12
  mulxq 144(%rsi), %r8, %rax
  adoxq %rdi, %rcx
  adoxq %r9, %r8
  mulxq 152(%rsi), %rdi, %rbx
  adoxq %rax, %rdi
  adoxq %rbp, %rbx
  adcxq %rcx, %r13
  adcxq %r8, %r14
  adcq %rdi, %r15
  adcq %rbp, %rbx
  movq 88(%rsi,%rbp,1), %rdx
  mulxq 112(%rsi), %rdi, %rcx
  mulxq 120(%rsi), %r10, %r9
  xorl %ebp, %ebp
  adcxq %rdi, %r11
  adoxq %rcx, %r10
  mulxq 128(%rsi), %rax, %rdi
  adcxq %r10, %r12
  mulxq 136(%rsi), %rcx, %r10
  adoxq %r9, %rax
  adcxq %rax, %r13
  mulxq 144(%rsi), %r9, %rax
  adoxq %rdi, %rcx
  adcxq %rcx, %r14
  adoxq %r10, %r9
  adcxq %r9, %r15
  mulxq 152(%rsi), %rdi, %r8
  adoxq %rax, %rdi
  adoxq %rbp, %r8
  adcq %rdi, %rbx
  adcq %rbp, %r8
  movq 96(%rsi,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 120(%rsi), %r10, %rax
  mulxq 112(%rsi), %rdi, %rcx
  adoxq %rcx, %r10
  adcxq %rdi, %r12
  mulxq 128(%rsi), %rdi, %rcx
  adcxq %r10, %r13
  adoxq %rax, %rdi
  mulxq 136(%rsi), %r10, %rax
  adcxq %rdi, %r14
  adoxq %rcx, %r10
  adcxq %r10, %r15
  mulxq 144(%rsi), %rdi, %rcx
  adoxq %rax, %rdi
  mulxq 152(%rsi), %r10, %r9
  adoxq %rcx, %r10
  adoxq %rbp, %r9
  movq 104(%rsi,%rbp,1), %rdx
  adcxq %rdi, %rbx
  adcq %r10, %r8
  adcq %rbp, %r9
  mulxq 112(%rsi), %rdi, %rcx
  xorl %ebp, %ebp
  adcxq %rdi, %r13
  mulxq 120(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r14
  mulxq 128(%rsi), %rcx, %rax
  adoxq %rdi, %rcx
  adcxq %rcx, %r15
  mulxq 136(%rsi), %rdi, %rcx
  adoxq %rax, %rdi
  adcxq %rdi, %rbx
  mulxq 144(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r8
  mulxq 152(%rsi), %rcx, %r10
  adoxq %rdi, %rcx
  movq %r8, %rax
  adoxq %rbp, %r10
  adcq %rcx, %r9
  adcq %rbp, %r10
  movq %rbp, %rcx
  addq %r8, %r11
  adcq %r9, %r12
  adcq %r10, %r13
  adcq %r9, %r14
  adcq %r10, %r15
  adcq $0, %rcx
  shldq $32, %r10, %rbp
  shldq $32, %r9, %r10
  shldq $32, %r8, %r9
  shlq $32, %rax
  subq %rax, %r11
  sbbq %r9, %rax
  sbbq %r10, %r9
  sbbq %rbp, %r10
  sbbq $0, %rbp
  addq %r8, %r9
  adcq $1, %r10
  adcq $0, %rbp
  addq %rax, %r12
  adcq %r9, %r13
  adcq %r10, %r14
  adcq %rbp, %r15
  adcq %rcx, %rbx
  movl $0, %ebp
  adcq $0, %rbp
  movq %rbp, %rcx
  movq %rbp, %rdi
  movq %r14, %rax
  movq %rbx, %r10
  movq $-1, %rdx
  movq %r15, %r9
  movq %r14, %r8
  addq 0(%rsp), %r8
  adcq 8(%rsp), %r9
  adcq 16(%rsp), %r10
  adcq %r15, %r11
  adcq %rbx, %r12
  adcq $0, %rcx
  shldq $32, %rbx, %rbp
  shldq $32, %r15, %rbx
  shlq $32, %rax
  shldq $32, %r14, %r15
  subq %rax, %r8
  sbbq %r15, %rax
  sbbq %rbx, %r15
  sbbq %rbp, %rbx
  sbbq $0, %rbp
  addq %r14, %r15
  adcq %rdi, %rbx
  adcq $0, %rbp
  addq %rax, %r9
  adcq %r15, %r10
  adcq %rbx, %r11
  adcq %rbp, %r12
  adcq %rcx, %r13
  adcq $0, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  movq %r8, 112(%rsi)
  movq %r9, 120(%rsi)
  movq %r10, 128(%rsi)
  adcq %rdx, %r11
  movq %r11, 136(%rsi)
  adcq %rdx, %r12
  adcq %rdx, %r13
  movq %r12, 144(%rsi)
  movq %r13, 152(%rsi)
  movq -32(,%rsi,1), %rdx
  mulxq 48(%rsi), %rdi, %r13
  mulxq 16(%rsi), %r8, %r9
  movq %r8, 24(%rsp)
  xorl %ebp, %ebp
  mulxq 40(%rsi), %rax, %r12
  mulxq 24(%rsi), %rcx, %r10
  adcq %rcx, %r9
  mulxq 56(%rsi), %rcx, %r14
  mulxq 32(%rsi), %rbx, %r11
  adcq %rbx, %r10
  movq -24(%rsi,%rbp,1), %rdx
  adcq %rax, %r11
  adcq %rdi, %r12
  adcq %rcx, %r13
  adcq %rbp, %r14
  xorl %ebp, %ebp
  mulxq 16(%rsi), %rdi, %rcx
  adcxq %rdi, %r9
  mulxq 24(%rsi), %rbx, %r8
  adoxq %rcx, %rbx
  adcxq %rbx, %r10
  mulxq 32(%rsi), %rax, %rdi
  adoxq %r8, %rax
  mulxq 40(%rsi), %rcx, %rbx
  adoxq %rdi, %rcx
  adcxq %rax, %r11
  adcxq %rcx, %r12
  movq %r9, 32(%rsp)
  mulxq 48(%rsi), %r8, %rax
  adoxq %rbx, %r8
  mulxq 56(%rsi), %rdi, %r15
  movq -16(%rsi,%rbp,1), %rdx
  adcxq %r8, %r13
  adoxq %rax, %rdi
  adoxq %rbp, %r15
  mulxq 24(%rsi), %r9, %r8
  adcq %rdi, %r14
  adcq %rbp, %r15
  mulxq 16(%rsi), %rdi, %rcx
  xorl %ebp, %ebp
  adcxq %rdi, %r10
  adoxq %rcx, %r9
  mulxq 32(%rsi), %rax, %rdi
  adoxq %r8, %rax
  adcxq %r9, %r11
  adcxq %rax, %r12
  mulxq 40(%rsi), %rcx, %r9
  adoxq %rdi, %rcx
  adcxq %rcx, %r13
  mulxq 56(%rsi), %rdi, %rbx
  movq %r10, 40(%rsp)
  mulxq 48(%rsi), %r8, %rax
  adoxq %r9, %r8
  adoxq %rax, %rdi
  adcxq %r8, %r14
  adoxq %rbp, %rbx
  movq -8(%rsi,%rbp,1), %rdx
  adcq %rdi, %r15
  adcq %rbp, %rbx
  mulxq 16(%rsi), %rdi, %rcx
  xorl %ebp, %ebp
  mulxq 24(%rsi), %r10, %r9
  adoxq %rcx, %r10
  adcxq %rdi, %r11
  mulxq 32(%rsi), %rax, %rdi
  adoxq %r9, %rax
  adcxq %r10, %r12
  mulxq 40(%rsi), %rcx, %r10
  adoxq %rdi, %rcx
  adcxq %rax, %r13
  adcxq %rcx, %r14
  mulxq 48(%rsi), %r9, %rax
  adoxq %r10, %r9
  mulxq 56(%rsi), %rdi, %r8
  adoxq %rax, %rdi
  adoxq %rbp, %r8
  movq (%rsi,%rbp,1), %rdx
  adcxq %r9, %r15
  adcq %rdi, %rbx
  adcq %rbp, %r8
  xorl %ebp, %ebp
  mulxq 16(%rsi), %rdi, %rcx
  mulxq 24(%rsi), %r10, %rax
  adoxq %rcx, %r10
  adcxq %rdi, %r12
  movq %r12, 56(%rsp)
  adcxq %r10, %r13
  mulxq 32(%rsi), %rdi, %rcx
  adoxq %rax, %rdi
  mulxq 40(%rsi), %r10, %rax
  adoxq %rcx, %r10
  adcxq %rdi, %r14
  adcxq %r10, %r15
  mulxq 48(%rsi), %rdi, %rcx
  adoxq %rax, %rdi
  adcxq %rdi, %rbx
  mulxq 56(%rsi), %r10, %r9
  adoxq %rcx, %r10
  movq 8(%rsi,%rbp,1), %rdx
  mulxq 16(%rsi), %rdi, %rcx
  movq %r11, 48(%rsp)
  adoxq %rbp, %r9
  adcq %r10, %r8
  adcq %rbp, %r9
  xorl %ebp, %ebp
  adcxq %rdi, %r13
  mulxq 24(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r14
  movq %r13, 64(%rsp)
  mulxq 32(%rsi), %rcx, %rax
  adoxq %rdi, %rcx
  adcxq %rcx, %r15
  mulxq 40(%rsi), %rdi, %rcx
  adoxq %rax, %rdi
  adcxq %rdi, %rbx
  mulxq 48(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r8
  mulxq 56(%rsi), %rcx, %r10
  adoxq %rdi, %rcx
  adoxq %rbp, %r10
  movq %r14, 72(%rsp)
  adcq %rcx, %r9
  adcq %rbp, %r10
  movq %r8, 96(%rsp)
  xorl %ebp, %ebp
  movq %r10, 112(%rsp)
  movq %r9, 104(%rsp)
  movq -128(,%rsi,1), %rdx
  mulxq -96(%rsi), %r8, %r13
  mulxq -112(%rsi), %r10, %r11
  mulxq -120(%rsi), %rcx, %rdi
  adcxq %r10, %rdi
  mulxq -88(%rsi), %rax, %r14
  mulxq -104(%rsi), %r9, %r12
  adoxq 32(%rsp), %rcx
  adcxq %r9, %r11
  movq %rbx, 88(%rsp)
  adcxq %r8, %r12
  adoxq 40(%rsp), %rdi
  adcxq %rax, %r13
  movq -120(%rsi,%rbp,1), %rdx
  mulxq -112(%rsi), %rbx, %r10
  adoxq 48(%rsp), %r11
  adoxq 56(%rsp), %r12
  adoxq 64(%rsp), %r13
  adoxq %rbp, %r14
  mulxq -104(%rsi), %r9, %r8
  adcq %rbp, %r14
  xorl %ebp, %ebp
  adoxq %r10, %r9
  adcxq %rbx, %r11
  adcxq %r9, %r12
  mulxq -96(%rsi), %rax, %rbx
  adoxq %r8, %rax
  movq %r15, 80(%rsp)
  mulxq -88(%rsi), %r10, %r15
  adoxq %rbx, %r10
  adcxq %rax, %r13
  adoxq %rbp, %r15
  adcq %r10, %r14
  movq -112(%rsi,%rbp,1), %rdx
  mulxq -96(%rsi), %r8, %rax
  mulxq -104(%rsi), %r10, %r9
  adcq %rbp, %r15
  xorl %ebp, %ebp
  adoxq %r9, %r8
  adcxq %r10, %r13
  adcxq %r8, %r14
  mulxq -88(%rsi), %r10, %rbx
  adoxq %rax, %r10
  movq -104(%rsi,%rbp,1), %rdx
  mulxq -88(%rsi), %rax, %r8
  adoxq %rbp, %rbx
  adcq %r10, %r15
  adcq %rbp, %rbx
  mulxq -96(%rsi), %r10, %r9
  xorl %ebp, %ebp
  movq -96(%rsi,%rbp,1), %rdx
  adcxq %r10, %r15
  adoxq %r9, %rax
  adoxq %rbp, %r8
  adcq %rax, %rbx
  adcq %rbp, %r8
  mulxq -88(%rsi), %r10, %r9
  xorl %ebp, %ebp
  adcq %r10, %r8
  adcq %rbp, %r9
  movq -128(,%rsi,1), %rdx
  xorl %r10d, %r10d
  addq 72(%rsp), %r14
  adcq 80(%rsp), %r15
  adcq 88(%rsp), %rbx
  adcq 96(%rsp), %r8
  adcq 104(%rsp), %r9
  adcq 112(%rsp), %r10
  adcq %rbp, %rbp
  xorl %eax, %eax
  mulxq %rdx, %rax, %rdx
  adcxq 24(%rsp), %rax
  adcxq %rcx, %rcx
  adoxq 24(%rsp), %rax
  adoxq %rdx, %rcx
  movq %rax, 0(%rsp)
  movq -120(,%rsi,1), %rdx
  mulxq %rdx, %rax, %rdx
  adcxq %rdi, %rdi
  adoxq %rax, %rdi
  adcxq %r11, %r11
  adoxq %rdx, %r11
  movq -112(,%rsi,1), %rdx
  mulxq %rdx, %rax, %rdx
  adcxq %r12, %r12
  adoxq %rax, %r12
  adcxq %r13, %r13
  adoxq %rdx, %r13
  adcxq %r14, %r14
  movq -104(,%rsi,1), %rdx
  mulxq %rdx, %rax, %rdx
  adoxq %rax, %r14
  adcxq %r15, %r15
  adcxq %rbx, %rbx
  adoxq %rdx, %r15
  movq -96(,%rsi,1), %rdx
  mulxq %rdx, %rax, %rdx
  adoxq %rax, %rbx
  adcxq %r8, %r8
  adcxq %r9, %r9
  adoxq %rdx, %r8
  movq -88(,%rsi,1), %rdx
  movq %rdi, 16(%rsp)
  mulxq %rdx, %rax, %rdx
  adoxq %rax, %r9
  adcxq %r10, %r10
  adcxq %rbp, %rbp
  adoxq %rdx, %r10
  movl $0, %eax
  adoxq %rax, %rbp
  addq %r8, %r11
  adcq %r9, %r12
  adcq %r10, %r13
  movq %rcx, 8(%rsp)
  movq %rbp, %rcx
  adcq %r9, %r14
  adcq %r10, %r15
  movq %r8, %rax
  leaq 1(%rbp), %rdi
  adcq $0, %rcx
  shlq $32, %rax
  movq $-1, %rdx
  shldq $32, %r10, %rbp
  shldq $32, %r9, %r10
  shldq $32, %r8, %r9
  subq %rax, %r11
  sbbq %r9, %rax
  sbbq %r10, %r9
  sbbq %rbp, %r10
  sbbq $0, %rbp
  addq %r8, %r9
  adcq %rdi, %r10
  adcq $0, %rbp
  addq %rax, %r12
  adcq %r9, %r13
  adcq %r10, %r14
  adcq %rbp, %r15
  adcq %rcx, %rbx
  movq %rbx, %r10
  movq %r14, %r8
  movq %r14, %rax
  movl $0, %ebp
  adcq $0, %rbp
  movq %rbp, %rcx
  movq %r15, %r9
  addq 0(%rsp), %r8
  movq %rbp, %rdi
  adcq 8(%rsp), %r9
  adcq 16(%rsp), %r10
  adcq %r15, %r11
  adcq %rbx, %r12
  adcq $0, %rcx
  shldq $32, %rbx, %rbp
  shldq $32, %r15, %rbx
  shlq $32, %rax
  shldq $32, %r14, %r15
  subq %rax, %r8
  sbbq %r15, %rax
  sbbq %rbx, %r15
  sbbq %rbp, %rbx
  sbbq $0, %rbp
  addq %r14, %r15
  adcq %rdi, %rbx
  adcq $0, %rbp
  addq %rax, %r9
  adcq %r15, %r10
  adcq %rbx, %r11
  adcq %rbp, %r12
  adcq %rcx, %r13
  adcq $0, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  movq %r8, 64(%rsi)
  movq %r9, 72(%rsi)
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  movq %r10, 80(%rsi)
  movq %r11, 88(%rsi)
  movq %r12, 96(%rsi)
  adcq %rdx, %r13
  movq %r13, 104(%rsi)
  vmovq %xmm15, %rax
  decl %eax
  vmovq %rax, %xmm15
  jne Lfastp384_times_adx_tangent
Lfastp384_times_adx_add:
  leaq 368(%rsp), %rsi
  call Lu_full384sqr
  leaq 416(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  vmovq %xmm13, %rsi
  leaq 416(%rsp), %rcx
  leaq 176(%rsp), %r15
  call Lu_full384mulless
  leaq 464(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 368(%rsp), %rsi
  leaq 416(%rsp), %rcx
  call Lu_full384mul
  leaq 416(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 464(%rsp), %rsi
  call Lu_full384sqr
  leaq 512(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  vmovq %xmm13, %rsi
  leaq 48(%rsi), %rsi
  leaq 416(%rsp), %rcx
  leaq 320(%rsp), %r15
  call Lu_full384mulless
  leaq 416(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movl %r8d, %edx
  andl $1, %edx
  negq %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  sbbq %rdx, %rdx
  shrdq $1, %r9, %r8
  shrdq $1, %r10, %r9
  shrdq $1, %r11, %r10
  shrdq $1, %r12, %r11
  shrdq $1, %r13, %r12
  shrdq $1, %rdx, %r13
  leaq 560(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 176(%rsp), %rsi
  leaq 512(%rsp), %rcx
  call Lu_full384mul
  leaq 608(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 464(%rsp), %rsi
  leaq 512(%rsp), %rcx
  call Lu_full384mul
  leaq 512(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 560(%rsp), %rsi
  leaq 608(%rsp), %r15
  call Lu_full384sqrless
  leaq 512(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 176(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 608(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 608(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 512(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 656(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 368(%rsp), %rsi
  leaq 464(%rsp), %rcx
  call Lu_full384mul
  leaq 368(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 320(%rsp), %rsi
  leaq 512(%rsp), %rcx
  call Lu_full384mulwaits
  leaq 416(%rsp), %rsi
  leaq 608(%rsp), %rcx
  call Lu_full384mulwide
  leaq 320(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 560(%rsp), %rsi
  leaq 320(%rsp), %rcx
  call Lu_full384mulwaits
  leaq 608(%rsp), %rsi
  leaq 656(%rsp), %rcx
  call Lu_full384mulwide
  leaq 272(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 320(%rsp), %rsi
  call Lu_full384sqr
  notq %r8
  notq %r9
  notq %r10
  notq %r11
  notq %r12
  notq %r13
  addq Lu_constants+248(%rip), %r8
  adcq Lu_constants+1000(%rip), %r9
  adcq $-2, %r10
  adcq $-1, %r11
  adcq $-1, %r12
  adcq $-1, %r13
  leaq 128(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  vmovq %xmm13, %rax
  addq $96, %rax
  vmovq %rax, %xmm13
  vmovq %xmm14, %rax
  decl %eax
  jne Lfastp384_times_adx_window
Lfastp384_times_adx_end:
  leaq 368(%rsp), %rsi
  leaq 1072(%rsp), %rcx
  call Lu_full384mul
  leaq 368(%rsp), %rdi
  call Lu_full384store
  leaq 320(%rsp), %rsi
  call Lu_full384load
  call Lu_full384half
  leaq 320(%rsp), %rdi
  call Lu_full384store
  vmovq 848(%rsp), %xmm0
  vmovq %xmm0, %rdi
  vmovdqu 176(%rsp), %xmm0
  vmovdqu %xmm0, 0(%rdi)
  vmovdqu 192(%rsp), %xmm0
  vmovdqu %xmm0, 16(%rdi)
  vmovdqu 208(%rsp), %xmm0
  vmovdqu %xmm0, 32(%rdi)
  vmovdqu 320(%rsp), %xmm0
  vmovdqu %xmm0, 48(%rdi)
  vmovdqu 336(%rsp), %xmm0
  vmovdqu %xmm0, 64(%rdi)
  vmovdqu 352(%rsp), %xmm0
  vmovdqu %xmm0, 80(%rdi)
  vmovdqu 368(%rsp), %xmm0
  vmovdqu %xmm0, 96(%rdi)
  vmovdqu 384(%rsp), %xmm0
  vmovdqu %xmm0, 112(%rdi)
  vmovdqu 400(%rsp), %xmm0
  vmovdqu %xmm0, 128(%rdi)
  vmovq 800(%rsp), %xmm0
  vmovq %xmm0, %r15
  vmovq 808(%rsp), %xmm0
  vmovq %xmm0, %r14
  vmovq 816(%rsp), %xmm0
  vmovq %xmm0, %r13
  vmovq 824(%rsp), %xmm0
  vmovq %xmm0, %r12
  vmovq 832(%rsp), %xmm0
  vmovq %xmm0, %rbp
  vmovq 840(%rsp), %xmm0
  vmovq %xmm0, %rbx
  addq $13416, %rsp
  ret
  .p2align 4
Lu_full384half:
  movl %r8d, %edx
  andl $1, %edx
  negq %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  sbbq %rdx, %rdx
  shrdq $1, %r9, %r8
  shrdq $1, %r10, %r9
  shrdq $1, %r11, %r10
  shrdq $1, %r12, %r11
  shrdq $1, %r13, %r12
  shrdq $1, %rdx, %r13
  ret
  .p2align 4
Lu_full384less:
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  ret
  .p2align 4
Lu_full384load:
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  ret
  .p2align 4
Lu_full384look2x16x96:
  vpxor Lu_constants+1096(%rip), %xmm0, %xmm1
  vpaddb Lu_constants+1024(%rip), %xmm1, %xmm1
  vmovdqu %xmm1, %xmm11
  vpxor Lu_constants+1040(%rip), %xmm0, %xmm1
  vpaddb Lu_constants+1024(%rip), %xmm1, %xmm1
  vmovdqu %xmm1, %xmm12
  leaq Lu_constants+2768(%rip), %rax
  movl $2, %r8d
Lu_full384look2x16x96_half:
  movl $6, %ecx
Lu_full384look2x16x96_word:
  vmovdqu 0(%rdi), %xmm0
  vpshufb %xmm11, %xmm0, %xmm0
  vmovdqu 128(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm0, %xmm0
  vmovdqu 16(%rdi), %xmm1
  vpshufb %xmm11, %xmm1, %xmm1
  vmovdqu 144(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm1, %xmm1
  vmovdqu 32(%rdi), %xmm2
  vpshufb %xmm11, %xmm2, %xmm2
  vmovdqu 160(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm2, %xmm2
  vmovdqu 48(%rdi), %xmm3
  vpshufb %xmm11, %xmm3, %xmm3
  vmovdqu 176(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm3, %xmm3
  vmovdqu 64(%rdi), %xmm4
  vpshufb %xmm11, %xmm4, %xmm4
  vmovdqu 192(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm4, %xmm4
  vmovdqu 80(%rdi), %xmm5
  vpshufb %xmm11, %xmm5, %xmm5
  vmovdqu 208(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm5, %xmm5
  vmovdqu 96(%rdi), %xmm6
  vpshufb %xmm11, %xmm6, %xmm6
  vmovdqu 224(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm6, %xmm6
  vmovdqu 112(%rdi), %xmm7
  vpshufb %xmm11, %xmm7, %xmm7
  vmovdqu 240(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm7, %xmm7
  vpunpckhbw %xmm1, %xmm0, %xmm8
  vpunpcklbw %xmm1, %xmm0, %xmm0
  vpunpckhbw %xmm3, %xmm2, %xmm1
  vpunpcklbw %xmm3, %xmm2, %xmm2
  vpunpckhbw %xmm5, %xmm4, %xmm3
  vpunpcklbw %xmm5, %xmm4, %xmm4
  vpunpckhbw %xmm7, %xmm6, %xmm5
  vpunpcklbw %xmm7, %xmm6, %xmm6
  vpunpckhwd %xmm2, %xmm0, %xmm9
  vpunpcklwd %xmm2, %xmm0, %xmm0
  vpunpckhwd %xmm6, %xmm4, %xmm2
  vpunpcklwd %xmm6, %xmm4, %xmm4
  vpunpckhwd %xmm1, %xmm8, %xmm6
  vpunpcklwd %xmm1, %xmm8, %xmm8
  vpunpckhwd %xmm5, %xmm3, %xmm1
  vpunpcklwd %xmm5, %xmm3, %xmm3
  vpunpckhdq %xmm4, %xmm0, %xmm10
  vpunpckldq %xmm4, %xmm0, %xmm0
  vpunpckhdq %xmm2, %xmm9, %xmm4
  vpunpckldq %xmm2, %xmm9, %xmm9
  vpunpckhdq %xmm3, %xmm8, %xmm2
  vpunpckldq %xmm3, %xmm8, %xmm8
  vpunpckhdq %xmm1, %xmm6, %xmm3
  vpunpckldq %xmm1, %xmm6, %xmm6
  vpxor 0(%rax), %xmm0, %xmm0
  vmovq %xmm0, 1440(%rsi)
  vmovhps %xmm0, 1344(%rsi)
  vpxor 16(%rax), %xmm10, %xmm10
  vmovq %xmm10, 1248(%rsi)
  vmovhps %xmm10, 1152(%rsi)
  vpxor 32(%rax), %xmm9, %xmm9
  vmovq %xmm9, 1056(%rsi)
  vmovhps %xmm9, 960(%rsi)
  vpxor 48(%rax), %xmm4, %xmm4
  vmovq %xmm4, 864(%rsi)
  vmovhps %xmm4, 768(%rsi)
  vpxor 64(%rax), %xmm8, %xmm8
  vmovq %xmm8, 672(%rsi)
  vmovhps %xmm8, 576(%rsi)
  vpxor 80(%rax), %xmm2, %xmm2
  vmovq %xmm2, 480(%rsi)
  vmovhps %xmm2, 384(%rsi)
  vpxor 96(%rax), %xmm6, %xmm6
  vmovq %xmm6, 288(%rsi)
  vmovhps %xmm6, 192(%rsi)
  vpxor 112(%rax), %xmm3, %xmm3
  vmovq %xmm3, 96(%rsi)
  vmovhps %xmm3, 0(%rsi)
  addq $256, %rdi
  addq $8, %rsi
  decl %ecx
  jne Lu_full384look2x16x96_word
  movq %rdx, %rax
  decl %r8d
  jne Lu_full384look2x16x96_half
  ret
  .p2align 4
Lu_full384mulless:
  movq 0(,%rcx,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %r8, %r9
  mulxq 8(%rsi), %rbx, %r10
  adcq %rbx, %r9
  mulxq 16(%rsi), %rax, %r11
  adcq %rax, %r10
  mulxq 24(%rsi), %rdi, %r12
  adcq %rdi, %r11
  mulxq 32(%rsi), %rbx, %r13
  adcq %rbx, %r12
  mulxq 40(%rsi), %rax, %r14
  adcq %rax, %r13
  adcq %rbp, %r14
  subq 0(%r15), %r8
  sbbq 8(%r15), %r9
  sbbq 16(%r15), %r10
  sbbq 24(%r15), %r11
  sbbq 32(%r15), %r12
  sbbq 40(%r15), %r13
  sbbq $-1, %r14
  movq %r8, 8(%rsp)
  movq 8(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %rbx
  adcxq %rdi, %r9
  mulxq 8(%rsi), %r8, %rax
  adoxq %rbx, %r8
  adcxq %r8, %r10
  mulxq 16(%rsi), %rdi, %rbx
  adoxq %rax, %rdi
  adcxq %rdi, %r11
  mulxq 24(%rsi), %r8, %rax
  adoxq %rbx, %r8
  adcxq %r8, %r12
  mulxq 32(%rsi), %rdi, %rbx
  adoxq %rax, %rdi
  adcxq %rdi, %r13
  mulxq 40(%rsi), %r8, %r15
  adoxq %rbx, %r8
  adoxq %rbp, %r15
  adcq %r8, %r14
  adcq %rbp, %r15
  movq %r9, 16(%rsp)
  movq 16(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %r9
  adcxq %rdi, %r10
  mulxq 8(%rsi), %r8, %rax
  adoxq %r9, %r8
  adcxq %r8, %r11
  mulxq 16(%rsi), %rdi, %r9
  adoxq %rax, %rdi
  adcxq %rdi, %r12
  mulxq 24(%rsi), %r8, %rax
  adoxq %r9, %r8
  adcxq %r8, %r13
  mulxq 32(%rsi), %rdi, %r9
  adoxq %rax, %rdi
  adcxq %rdi, %r14
  mulxq 40(%rsi), %r8, %rbx
  adoxq %r9, %r8
  adoxq %rbp, %rbx
  adcq %r8, %r15
  adcq %rbp, %rbx
  movq %r10, 24(%rsp)
  movq 24(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %r10
  adcxq %rdi, %r11
  mulxq 8(%rsi), %r9, %rax
  adoxq %r10, %r9
  adcxq %r9, %r12
  mulxq 16(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %rdi, %r13
  mulxq 24(%rsi), %r9, %rax
  adoxq %r10, %r9
  adcxq %r9, %r14
  mulxq 32(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %rdi, %r15
  mulxq 40(%rsi), %r9, %r8
  adoxq %r10, %r9
  adoxq %rbp, %r8
  adcq %r9, %rbx
  adcq %rbp, %r8
  movq 32(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %r10
  adcxq %rdi, %r12
  mulxq 8(%rsi), %rax, %rdi
  adoxq %r10, %rax
  adcxq %rax, %r13
  mulxq 16(%rsi), %r10, %rax
  adoxq %rdi, %r10
  adcxq %r10, %r14
  mulxq 24(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %rdi, %r15
  mulxq 32(%rsi), %rax, %rdi
  adoxq %r10, %rax
  adcxq %rax, %rbx
  mulxq 40(%rsi), %r10, %r9
  adoxq %rdi, %r10
  adoxq %rbp, %r9
  adcq %r10, %r8
  adcq %rbp, %r9
  movq 40(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %rcx
  adcxq %rdi, %r13
  mulxq 8(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r14
  mulxq 16(%rsi), %rcx, %rax
  adoxq %rdi, %rcx
  adcxq %rcx, %r15
  mulxq 24(%rsi), %rdi, %rcx
  adoxq %rax, %rdi
  adcxq %rdi, %rbx
  mulxq 32(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r8
  mulxq 40(%rsi), %rcx, %r10
  adoxq %rdi, %rcx
  adoxq %rbp, %r10
  adcq %rcx, %r9
  adcq %rbp, %r10
  leaq 0(%rbp), %rdi
  jmp Lu_full384reduce
  .p2align 4
Lu_full384mulplus:
  movq 0(,%rcx,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %r8, %r9
  adoxq 0(%r15), %r8
  mulxq 8(%rsi), %rbx, %r10
  adcxq %rbx, %r9
  adoxq 8(%r15), %r9
  mulxq 16(%rsi), %rax, %r11
  adcxq %rax, %r10
  adoxq 16(%r15), %r10
  mulxq 24(%rsi), %rdi, %r12
  adcxq %rdi, %r11
  adoxq 24(%r15), %r11
  mulxq 32(%rsi), %rbx, %r13
  adcxq %rbx, %r12
  adoxq 32(%r15), %r12
  mulxq 40(%rsi), %rax, %r14
  adcxq %rax, %r13
  adoxq 40(%r15), %r13
  adoxq %rbp, %r14
  adcq %rbp, %r14
  movq %r8, 8(%rsp)
  movq 8(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %rbx
  adcxq %rdi, %r9
  mulxq 8(%rsi), %r8, %rax
  adoxq %rbx, %r8
  adcxq %r8, %r10
  mulxq 16(%rsi), %rdi, %rbx
  adoxq %rax, %rdi
  adcxq %rdi, %r11
  mulxq 24(%rsi), %r8, %rax
  adoxq %rbx, %r8
  adcxq %r8, %r12
  mulxq 32(%rsi), %rdi, %rbx
  adoxq %rax, %rdi
  adcxq %rdi, %r13
  mulxq 40(%rsi), %r8, %r15
  adoxq %rbx, %r8
  adoxq %rbp, %r15
  adcq %r8, %r14
  adcq %rbp, %r15
  movq %r9, 16(%rsp)
  movq 16(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %r9
  adcxq %rdi, %r10
  mulxq 8(%rsi), %r8, %rax
  adoxq %r9, %r8
  adcxq %r8, %r11
  mulxq 16(%rsi), %rdi, %r9
  adoxq %rax, %rdi
  adcxq %rdi, %r12
  mulxq 24(%rsi), %r8, %rax
  adoxq %r9, %r8
  adcxq %r8, %r13
  mulxq 32(%rsi), %rdi, %r9
  adoxq %rax, %rdi
  adcxq %rdi, %r14
  mulxq 40(%rsi), %r8, %rbx
  adoxq %r9, %r8
  adoxq %rbp, %rbx
  adcq %r8, %r15
  adcq %rbp, %rbx
  movq %r10, 24(%rsp)
  movq 24(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %r10
  adcxq %rdi, %r11
  mulxq 8(%rsi), %r9, %rax
  adoxq %r10, %r9
  adcxq %r9, %r12
  mulxq 16(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %rdi, %r13
  mulxq 24(%rsi), %r9, %rax
  adoxq %r10, %r9
  adcxq %r9, %r14
  mulxq 32(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %rdi, %r15
  mulxq 40(%rsi), %r9, %r8
  adoxq %r10, %r9
  adoxq %rbp, %r8
  adcq %r9, %rbx
  adcq %rbp, %r8
  movq 32(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %r10
  adcxq %rdi, %r12
  mulxq 8(%rsi), %rax, %rdi
  adoxq %r10, %rax
  adcxq %rax, %r13
  mulxq 16(%rsi), %r10, %rax
  adoxq %rdi, %r10
  adcxq %r10, %r14
  mulxq 24(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %rdi, %r15
  mulxq 32(%rsi), %rax, %rdi
  adoxq %r10, %rax
  adcxq %rax, %rbx
  mulxq 40(%rsi), %r10, %r9
  adoxq %rdi, %r10
  adoxq %rbp, %r9
  adcq %r10, %r8
  adcq %rbp, %r9
  movq 40(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %rcx
  adcxq %rdi, %r13
  mulxq 8(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r14
  mulxq 16(%rsi), %rcx, %rax
  adoxq %rdi, %rcx
  adcxq %rcx, %r15
  mulxq 24(%rsi), %rdi, %rcx
  adoxq %rax, %rdi
  adcxq %rdi, %rbx
  mulxq 32(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r8
  mulxq 40(%rsi), %rcx, %r10
  adoxq %rdi, %rcx
  adoxq %rbp, %r10
  adcq %rcx, %r9
  adcq %rbp, %r10
  leaq 1(%rbp), %rdi
  jmp Lu_full384reduce
  .p2align 4
Lu_full384opposite:
  notq %r8
  notq %r9
  notq %r10
  notq %r11
  notq %r12
  notq %r13
  addq Lu_constants+248(%rip), %r8
  adcq Lu_constants+1000(%rip), %r9
  adcq $-2, %r10
  adcq $-1, %r11
  adcq $-1, %r12
  adcq $-1, %r13
  ret
  .p2align 4
Lu_full384plus:
  addq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  ret
  .p2align 4
Lu_full384plusself:
  addq %r8, %r8
  adcq %r9, %r9
  adcq %r10, %r10
  adcq %r11, %r11
  adcq %r12, %r12
  adcq %r13, %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  ret
  .p2align 4
Lu_full384sqrwaits:
  movq 0(,%rsi,1), %rdx
  xorl %ebp, %ebp
  mulxq 8(%rsi), %rcx, %rdi
  mulxq 16(%rsi), %r10, %r11
  adcq %r10, %rdi
  mulxq 24(%rsi), %r9, %r12
  adcq %r9, %r11
  mulxq 32(%rsi), %r8, %r13
  adcq %r8, %r12
  mulxq 40(%rsi), %rax, %r14
  adcq %rax, %r13
  adcq %rbp, %r14
  movq 8(%rsi,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 16(%rsi), %rbx, %r10
  adcxq %rbx, %r11
  mulxq 24(%rsi), %r9, %r8
  adoxq %r10, %r9
  adcxq %r9, %r12
  mulxq 32(%rsi), %rax, %rbx
  adoxq %r8, %rax
  adcxq %rax, %r13
  mulxq 40(%rsi), %r10, %r15
  adoxq %rbx, %r10
  adoxq %rbp, %r15
  adcq %r10, %r14
  adcq %rbp, %r15
  movq 16(%rsi,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 24(%rsi), %r10, %r9
  adcxq %r10, %r13
  mulxq 32(%rsi), %r8, %rax
  adoxq %r9, %r8
  adcxq %r8, %r14
  mulxq 40(%rsi), %r10, %rbx
  adoxq %rax, %r10
  adoxq %rbp, %rbx
  adcq %r10, %r15
  adcq %rbp, %rbx
  movq 24(%rsi,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 32(%rsi), %r10, %r9
  adcxq %r10, %r15
  mulxq 40(%rsi), %rax, %r8
  adoxq %r9, %rax
  adoxq %rbp, %r8
  adcq %rax, %rbx
  adcq %rbp, %r8
  movq 32(%rsi,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 40(%rsi), %r10, %r9
  adcq %r10, %r8
  adcq %rbp, %r9
  xorl %r10d, %r10d
  xorl %eax, %eax
  movq (%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  movq %rax, 32(%rsp)
  adcxq %rcx, %rcx
  adoxq %rbp, %rcx
  movq %rcx, 40(%rsp)
  movq 8(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  adcxq %rdi, %rdi
  adoxq %rax, %rdi
  movq %rdi, 48(%rsp)
  adcxq %r11, %r11
  adoxq %rbp, %r11
  movq 16(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  adcxq %r12, %r12
  adoxq %rax, %r12
  adcxq %r13, %r13
  adoxq %rbp, %r13
  movq 24(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  adcxq %r14, %r14
  adoxq %rax, %r14
  adcxq %r15, %r15
  adoxq %rbp, %r15
  movq 32(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  adcxq %rbx, %rbx
  adoxq %rax, %rbx
  adcxq %r8, %r8
  adoxq %rbp, %r8
  movq 40(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  adcxq %r9, %r9
  adoxq %rax, %r9
  adcxq %r10, %r10
  adoxq %rbp, %r10
  xorl %ebp, %ebp
  movq %r11, 56(%rsp)
  movq %r12, 64(%rsp)
  movq %r13, 72(%rsp)
  movq %r14, 80(%rsp)
  movq %r15, 88(%rsp)
  movq %rbx, 96(%rsp)
  movq %r8, 104(%rsp)
  movq %r9, 112(%rsp)
  movq %r10, 120(%rsp)
  ret
  .p2align 4
Lu_full384sqrwide:
  movq 0(,%rsi,1), %rdx
  xorl %ebp, %ebp
  mulxq 8(%rsi), %rcx, %rdi
  adoxq 40(%rsp), %rcx
  mulxq 16(%rsi), %r10, %r11
  adcxq %r10, %rdi
  adoxq 48(%rsp), %rdi
  mulxq 24(%rsi), %r9, %r12
  adcxq %r9, %r11
  adoxq 56(%rsp), %r11
  mulxq 32(%rsi), %r8, %r13
  adcxq %r8, %r12
  adoxq 64(%rsp), %r12
  mulxq 40(%rsi), %rax, %r14
  adcxq %rax, %r13
  adoxq 72(%rsp), %r13
  adoxq %rbp, %r14
  adcq %rbp, %r14
  movq 8(%rsi,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 16(%rsi), %rbx, %r10
  adcxq %rbx, %r11
  mulxq 24(%rsi), %r9, %r8
  adoxq %r10, %r9
  adcxq %r9, %r12
  mulxq 32(%rsi), %rax, %rbx
  adoxq %r8, %rax
  adcxq %rax, %r13
  mulxq 40(%rsi), %r10, %r15
  adoxq %rbx, %r10
  adoxq %rbp, %r15
  adcq %r10, %r14
  adcq %rbp, %r15
  movq 16(%rsi,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 24(%rsi), %r10, %r9
  adcxq %r10, %r13
  mulxq 32(%rsi), %r8, %rax
  adoxq %r9, %r8
  adcxq %r8, %r14
  mulxq 40(%rsi), %r10, %rbx
  adoxq %rax, %r10
  adoxq %rbp, %rbx
  adcq %r10, %r15
  adcq %rbp, %rbx
  movq 24(%rsi,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 32(%rsi), %r10, %r9
  adcxq %r10, %r15
  mulxq 40(%rsi), %rax, %r8
  adoxq %r9, %rax
  adoxq %rbp, %r8
  adcq %rax, %rbx
  adcq %rbp, %r8
  movq 32(%rsi,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 40(%rsi), %r10, %r9
  adcq %r10, %r8
  adcq %rbp, %r9
  xorl %r10d, %r10d
  addq 80(%rsp), %r14
  adcq 88(%rsp), %r15
  adcq 96(%rsp), %rbx
  adcq 104(%rsp), %r8
  adcq 112(%rsp), %r9
  adcq 120(%rsp), %r10
  adcq %rbp, %rbp
  xorl %eax, %eax
  movq 0(,%rsi,1), %rdx
  mulxq %rdx, %rax, %rdx
  adcxq 32(%rsp), %rax
  adoxq 32(%rsp), %rax
  movq %rax, 8(%rsp)
  adcxq %rcx, %rcx
  adoxq %rdx, %rcx
  movq %rcx, 16(%rsp)
  movq 8(,%rsi,1), %rdx
  mulxq %rdx, %rax, %rdx
  adcxq %rdi, %rdi
  adoxq %rax, %rdi
  movq %rdi, 24(%rsp)
  adcxq %r11, %r11
  adoxq %rdx, %r11
  movq 16(,%rsi,1), %rdx
  mulxq %rdx, %rax, %rdx
  adcxq %r12, %r12
  adoxq %rax, %r12
  adcxq %r13, %r13
  adoxq %rdx, %r13
  movq 24(,%rsi,1), %rdx
  mulxq %rdx, %rax, %rdx
  adcxq %r14, %r14
  adoxq %rax, %r14
  adcxq %r15, %r15
  adoxq %rdx, %r15
  movq 32(,%rsi,1), %rdx
  mulxq %rdx, %rax, %rdx
  adcxq %rbx, %rbx
  adoxq %rax, %rbx
  adcxq %r8, %r8
  adoxq %rdx, %r8
  movq 40(,%rsi,1), %rdx
  mulxq %rdx, %rax, %rdx
  adcxq %r9, %r9
  adoxq %rax, %r9
  adcxq %r10, %r10
  adoxq %rdx, %r10
  movl $0, %eax
  adcxq %rbp, %rbp
  adoxq %rax, %rbp
  leaq 1(%rbp), %rdi
  jmp Lu_full384reduce
  .p2align 4
Lu_full384store:
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  ret
FASTP_RODATA small_data5883
  .p2align 3, 0x0
Lu_constants:
  .quad 0xffffff
  .quad 0x2fffffe
  .quad 0x20001fd
  .quad 0x1fffffe
  .quad 0x2fffffc
  .quad 0x2fffdfd
  .quad 0x2fffffd
  .quad 0x1fffffd
  .quad 0x20000000000000
  .quad 0xffffff00ffffff
  .quad 0xc0000000005f1fff
  .quad 0xc000000000ff3fff
  .quad 0xc000000000df1fff
  .quad 0xc000000000bf40ff
  .quad 0xc000000000bf2000
  .quad 0xc000000000df3fff
  .quad 0xc0000000001f2000
  .quad 0xc0000000001e5fff
  .quad 0xc0000000005e5f00
  .quad 0x4000300020001
  .quad 0x302010003020100
  .quad 0x1010101010101010
  .quad 0x7070707070707070
  .quad 0x703060205010400
  .quad 0x1fffffff1fffffff
  .quad 0x1000000010000000
  .quad 0x1
  .quad 0x1ffffffe
  .quad 0x1fffffff
  .quad 0x7ffffffc10000000
  .quad 0x400000000
  .quad 0x100000000
  .quad 0x40004fffffffb
  .quad 0x3fffffffffffc
  .quad 0x4fffafffffff7
  .quad 0x4fffffffffffb
  .quad 0xffffffffffff
  .quad 0x4
  .quad 0x20002fffffffd
  .quad 0x1fffffffffffe
  .quad 0x2fffcfffffffb
  .quad 0x2fffffffffffd
  .quad 0x0
  .quad 0x3fffbfffffff9
  .quad 0x30003fffffffc
  .quad 0x5fffffffffffa
  .quad 0x5fff9fffffff5
  .quad 0x50005fffffffa
  .quad 0x7fffffffffff
  .quad 0x7ffffffffffb
  .quad 0x17fffffffffff
  .quad 0x5fffffffffffd
  .quad 0x1fffffffffffa
  .quad 0x1fffffffffffc
  .quad 0x7ffffffffffe
  .quad 0x7ffffffffffd
  .quad 0x4ffffffffffff
  .quad 0x17ffffffffffd
  .quad 0xfffffffffffe
  .quad 0x1fafffffffffe00
  .quad 0x1fbfffffffffe00
  .quad 0x1fcfffffffffe00
  .quad 0x1fdfffffffffe00
  .quad 0xfe7ffffffffe00
  .quad 0xff7ffffffffe00
  .quad 0x800000000000
  .quad 0x1800000000000
  .quad 0x5000000000000
  .quad 0x2000000000000
  .quad 0x3000000000000
  .quad 0x4000000000000
  .quad 0x1fffffffffffe00
  .quad 0xfffffffffffe00
  .quad 0x7ffffffffffc
  .quad 0x4fffffffffffd
  .quad 0x17ffffffffffb
  .quad 0x1fffffffffffd
  .quad 0x3ffffffffffff
  .quad 0xfffffffffffffffc
  .quad 0x1000000000000
  .quad 0x3fffffffffffe
  .quad 0xfffffffffffc
  .quad 0xffffffffffffffff
  .quad 0xfffffffffffffffe
  .quad 0x7ffffffffffa
  .quad 0x1ffffffffffff
  .quad 0x6fffffffffffc
  .quad 0x1fffffffffff9
  .quad 0x5ffffffffffff
  .quad 0x7ffffffffff7
  .quad 0x27fffffffffff
  .quad 0xafffffffffffb
  .quad 0x2fffffffffff5
  .quad 0x2fffffffffffa
  .quad 0x8ffffffffffff
  .quad 0xfffffffffff7
  .quad 0x2fffffffffffe
  .quad 0xafffffffffffa
  .quad 0x3fffffffffffa
  .quad 0xfffffffffffa
  .quad 0x8fffffffffffe
  .quad 0x8
  .quad 0x10
  .quad 0x1000000010
  .quad 0xffffffff00000001
  .quad 0xffffffff
  .quad 0xfffffffffffffff
  .quad 0x7ffffffffff8
  .quad 0x9fffffffffffb
  .quad 0x27ffffffffff6
  .quad 0x2fffffffffffb
  .quad 0x7ffffffffffff
  .quad 0xfffffffffffffffa
  .quad 0x6fffffffffffd
  .quad 0x17ffffffffff9
  .quad 0xfffffffffffffffd
  .quad 0x6000000000000
  .quad 0x10007fffffffdfff
  .quad 0x2000ffffffffdfff
  .quad 0x3fffffffffffc000
  .quad 0x1fffffffffffc000
  .quad 0x2fffffffffffa000
  .quad 0x5fffffffffffa000
  .quad 0x1fffffffffffe000
  .quad 0xfffffffffffe000
  .quad 0xffffffff00000000
  .quad 0x302010003020100
  .quad 0x302010003020100
  .quad 0x7070707070707070
  .quad 0x7070707070707070
  .quad 0x1010101010101010
  .quad 0x1010101010101010
  .quad 0x3ffffffffffffff
  .quad 0x3ffffffffffffff
  .quad 0x3ffffffffffffff
  .quad 0x0
  .quad 0x1
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x1ffffffffffffff0
  .quad 0x1ffffffffffffff8
  .quad 0x1ffffffffffffff8
  .quad 0x0
  .quad 0x1ffffffffffffff
  .quad 0x8090a0b0c0d0e0f
  .quad 0x1020304050607
  .quad 0x3fffffff00000000
  .quad 0x3fffffff
  .quad 0x20000000
  .quad 0x8000000000000
  .quad 0x800000000000000
  .quad 0xfffffffffffff
  .quad 0x1
  .quad 0x1
  .quad 0x4000000
  .quad 0x0
  .quad 0x0
  .quad 0x4000000
  .quad 0x2000000
  .quad 0x400000000000000
  .quad 0x0
  .quad 0x8000000
  .quad 0x0
  .quad 0x8000000
  .quad 0x0
  .quad 0x8000000
  .quad 0x0
  .quad 0x8000000
  .quad 0xf800000000000000
  .quad 0x200000000
  .quad 0x25ffdffbbffdffe2
  .quad 0xffffffffffffffb
  .quad 0xbfffffffffffffc
  .quad 0x3fffffffffffffe
  .quad 0x5ffdffbbffdffea
  .quad 0x17fffffffffffff9
  .quad 0xbb6fb71e91386409
  .quad 0x3bb5c9b8899c47ae
  .quad 0x7fcc0148f709a5d0
  .quad 0x51868783bf2f966b
  .quad 0x1ff
  .quad 0x80
  .quad 0x10001fffffffe
  .quad 0x1fffdfffffffd
  .quad 0x101010101
  .quad 0x10204081
  .quad 0x1f
  .quad 0x7
  .quad 0x20001fffffffe
  .quad 0x1fffdfffffffc
  .quad 0xfe80000000000000
  .quad 0xfdffffffffffffff
  .quad 0x4000000000
  .quad 0xfdfffffffffffffd
  .quad 0xfe00000000000000
  .quad 0xfdfffffffffffffa
  .quad 0xfe312a7dad000044
  .quad 0xfd692afb5a45ffd7
  .quad 0xfe3196fdbe000044
  .quad 0xfd69d1fb7c43ffd8
  .quad 0xfd9746fdbe000048
  .quad 0xfc6259fb7c43ff06
  .quad 0xfe245207b9575104
  .quad 0xfd556be72b6b9629
  .quad 0xfe32e8e353f063c4
  .quad 0xfd6bde827c107ff5
  .quad 0xfdd8c9ea8c1f1f28
  .quad 0xfcc3b0b403119623
  .quad 0xfe30bdfd9c000044
  .quad 0xfd6883fb3847ffd7
  .quad 0xfe31589aad6a7664
  .quad 0xfd69755c4429e615
  .quad 0xfe0bc2ab21c47cb4
  .quad 0xfd2fa64dc3d7916c
  .quad 0xfe32f0a845bbaa34
  .quad 0xfd6be98f65c79ae7
  .quad 0xfe32efbd40f90b54
  .quad 0xfe28ce0055a645d4
  .quad 0xfd6be8237e2d2589
  .quad 0xfd5c25ac23506fed
  .quad 0xfe32f0bdd7163304
  .quad 0xfd6be9af98e66f24
  .quad 0xfe245204e64da6a4
  .quad 0xfdcaaf417c051fc8
  .quad 0xfd556be32db19cd9
  .quad 0xfcadf86aa8581523
  .quad 0x27ffffffffff9
  .quad 0xfffffffffffd
  .quad 0x5fffffffffffe
  .quad 0xfffffffffff9
  .quad 0x27ffffffffffe
  .quad 0x7fffffffffffb
  .quad 0x27ffffffffff8
  .quad 0xfffffffffffb
  .quad 0x6fffffffffffe
  .quad 0x3ff
  .quad 0x1fffff
  .quad 0x7fffffff
  .quad 0x3ffffffffff
  .quad 0xffff
  .quad 0x7ffffff
  .quad 0x1fffffffff
  .quad 0xffff800000000004
  .quad 0xfffe800000000001
  .quad 0xfffb000000000003
  .quad 0xfffe800000000005
  .quad 0xfffe000000000003
  .quad 0xffff800000000002
  .quad 0xfffd000000000003
  .quad 0xffff800000000003
  .quad 0xffff800000000001
  .quad 0xfffc000000000001
  .quad 0x4fffffffffffe
  .quad 0x1001001001001
  .quad 0x100200400801
  .quad 0xfffffffffffffffb
  .quad 0x17ffffffffffa
  .quad 0xf
  .quad 0x1fffffffffffff
  .quad 0x0
  .quad 0xff0000000000
  .quad 0xb0b0b0b0a0a0a0a
  .quad 0xc0c0c0c0b0b0b0b
  .quad 0x804020180402010
  .quad 0x804020180402010
  .quad 0x3f3f3f3f3f3f3f3f
  .quad 0x3f3f3f3f3f3f3f3f
  .quad 0x0
  .quad 0x101010101010101
  .quad 0x8040201008040201
  .quad 0x8040201008040201
  .quad 0x101010101010101
  .quad 0x101010101010101
  .quad 0x202020202020101
  .quad 0x303030303030202
  .quad 0x2010080402018040
  .quad 0x2010080402018040
  .quad 0x202020202020202
  .quad 0x202020202020202
  .quad 0x404040403030303
  .quad 0x505050504040404
  .quad 0x404040404040404
  .quad 0x404040404040404
  .quad 0x606050505050505
  .quad 0x707060606060606
  .quad 0x201804020100804
  .quad 0x201804020100804
  .quad 0x808080808080808
  .quad 0x808080808080808
  .quad 0x707070707070707
  .quad 0x808080808080808
  .quad 0x909090909090808
  .quad 0xa0a0a0a0a0a0909
  .quad 0x2020202020202020
  .quad 0x2020202020202020
  .quad 0x202020202020202
  .quad 0x303030303030303
  .quad 0x404040404040404
  .quad 0x505050505050505
  .quad 0x606060606060606
  .quad 0x707070707070707
  .quad 0x808080808080808
  .quad 0x909090909090909
  .quad 0xa0a0a0a0a0a0a0a
  .quad 0xb0b0b0b0b0b0b0b
  .quad 0xc0c0c0c0c0c0c0c
  .quad 0xd0d0d0d0d0d0d0d
  .quad 0xc0c0c0c0c0b0b0b
  .quad 0xd0d0d0d0d0c0c0c
  .quad 0x1008040201804020
  .quad 0x1008040201804020
  .quad 0x7f7f7f7f7f7f7f7f
  .quad 0x7f7f7f7f7f7f7f7f
  .quad 0x101000000000000
  .quad 0x202010101010101
  .quad 0x202020202020201
  .quad 0x303030303030302
  .quad 0x4020100804020180
  .quad 0x4020100804020180
  .quad 0x605050505050505
  .quad 0x706060606060606
  .quad 0x180402010080402
  .quad 0x180402010080402
  .quad 0x707070707070606
  .quad 0x808080808080707
  .quad 0x909090808080808
  .quad 0xa0a0a0909090909
  .quad 0x402018040201008
  .quad 0x402018040201008
  .quad 0x4040404040404040
  .quad 0x4040404040404040
  .quad 0xb0b0b0a0a0a0a0a
  .quad 0xc0c0c0b0b0b0b0b
  .quad 0x101010101000000
  .quad 0x202020202010101
  .quad 0x303020202020202
  .quad 0x404030303030303
  .quad 0x404040404040403
  .quad 0x505050505050504
  .quad 0x606060605050505
  .quad 0x707070706060606
  .quad 0x807070707070707
  .quad 0x908080808080808
  .quad 0x3030303030303030
  .quad 0x3030303030303030
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x5050505050505050
  .quad 0x5050505050505050
  .quad 0x6060606060606060
  .quad 0x6060606060606060
  .quad 0xff00ff00ff00ff
  .quad 0xff00ff00ff00ff
  .quad 0xff00ff00ff00ff
  .quad 0xff00ff00ff00ff
  .quad 0xff00ff00ff00ff
  .quad 0xff00ff00ff00ff
  .quad 0xff00ff00ff00ff
  .quad 0xffff00ff00ff00ff
  .quad 0x8605040383020100
  .quad 0x8c0b0a0989080706
  .quad 0x3f0000003f
  .quad 0x3f0000003f
  .quad 0x3f0000003f00
  .quad 0x3f0000003f00
  .quad 0x3f0000003f0000
  .quad 0x3f0000003f0000
  .quad 0x3f0000003f000000
  .quad 0x3f0000003f000000
  .quad 0x1f1f1f1f1f1f1f1f
  .quad 0x1f1f1f1f1f1f1f1f
  .quad 0xffffffffffffffff
  .quad 0xffffffffffffffff
  .quad 0xe0e0e0e0e0e0e0e
  .quad 0xf0f0f0f0f0f0f0f
  .quad 0x1
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x60
  .quad 0x0
  .quad 0xc0
  .quad 0x0
  .quad 0x120
  .quad 0xc0
  .quad 0x0
  .quad 0xc0
  .quad 0x60
  .quad 0xc0
  .quad 0xc0
  .quad 0xc0
  .quad 0x120
  .quad 0x180
  .quad 0x0
  .quad 0x180
  .quad 0x60
  .quad 0x240
  .quad 0x0
  .quad 0x240
  .quad 0x60
  .quad 0x300
  .quad 0x0
  .quad 0x300
  .quad 0x60
  .p2align 6, 0x0
Lu_wide:
  .quad 0x8080010080808080, 0x8080090880808080, 0x8080010080808080, 0x8080090880808080
  .quad 0xffdc6ffde0000000, 0xffdc6ffde0000000, 0xffdc6ffde0000000, 0xffdc6ffde0000000
  .quad 0xffcc1ffc30000000, 0xffcc1ffc30000000, 0xffcc1ffc30000000, 0xffcc1ffc30000000
  .quad 0xffdefffde0000019, 0xffdefffde0000019, 0xffdefffde0000019, 0xffdefffde0000019
  .quad 0xffd03ffc30000001, 0xffd03ffc30000001, 0xffd03ffc30000001, 0xffd03ffc30000001
  .quad 0xffc1dfdddffc3077, 0xffc1dfdddffc3077, 0xffc1dfdddffc3077, 0xffc1dfdddffc3077
  .quad 0x9fe21ffc3063, 0x9fe21ffc3063, 0x9fe21ffc3063, 0x9fe21ffc3063
  .quad 0xffafffc3019, 0xffafffc3019, 0xffafffc3019, 0xffafffc3019
  .quad 0xdff1bffde042, 0xdff1bffde042, 0xdff1bffde042, 0xdff1bffde042
  .quad 0xfa7c00db000003d0, 0xfa7c00db000003d0, 0xfa7c00db000003d0, 0xfa7c00db000003d0
  .quad 0x3ff0effde012, 0x3ff0effde012, 0x3ff0effde012, 0x3ff0effde012
  .quad 0xb4fce3ffc2fdd, 0xb4fce3ffc2fdd, 0xb4fce3ffc2fdd, 0xb4fce3ffc2fdd
  .quad 0xdffa20000008, 0xdffa20000008, 0xdffa20000008, 0xdffa20000008
  .quad 0xc02aa003d0530, 0xc02aa003d0530, 0xc02aa003d0530, 0xc02aa003d0530
  .quad 0xfff21ffdc0000072, 0xfff21ffdc0000072, 0xfff21ffdc0000072, 0xfff21ffdc0000072
  .quad 0x5000002d, 0x5000002d, 0x5000002d, 0x5000002d
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffd66ffde0000000, 0xffd66ffde0000000, 0xffd66ffde0000000, 0xffd66ffde0000000
  .quad 0xffc81ffb30000000, 0xffc81ffb30000000, 0xffc81ffb30000000, 0xffc81ffb30000000
  .quad 0xffd8fffde000001d, 0xffd8fffde000001d, 0xffd8fffde000001d, 0xffd8fffde000001d
  .quad 0xffcc3ffb30000006, 0xffcc3ffb30000006, 0xffcc3ffb30000006, 0xffcc3ffb30000006
  .quad 0xffb6dfd9dffb307e, 0xffb6dfd9dffb307e, 0xffb6dfd9dffb307e, 0xffb6dfd9dffb307e
  .quad 0x9fde1ffb3067, 0x9fde1ffb3067, 0x9fde1ffb3067, 0x9fde1ffb3067
  .quad 0xffafffb3019, 0xffafffb3019, 0xffafffb3019, 0xffafffb3019
  .quad 0xdfeebffde047, 0xdfeebffde047, 0xdfeebffde047, 0xdfeebffde047
  .quad 0xfa0c00eb00000430, 0xfa0c00eb00000430, 0xfa0c00eb00000430, 0xfa0c00eb00000430
  .quad 0x3ff1effde012, 0x3ff1effde012, 0x3ff1effde012, 0x3ff1effde012
  .quad 0xc4fca3ffb2fd9, 0xc4fca3ffb2fd9, 0xc4fca3ffb2fd9, 0xc4fca3ffb2fd9
  .quad 0xdffa20000008, 0xdffa20000008, 0xdffa20000008, 0xdffa20000008
  .quad 0xc02ea004d0570, 0xc02ea004d0570, 0xc02ea004d0570, 0xc02ea004d0570
  .quad 0xfff21fffc0000083, 0xfff21fffc0000083, 0xfff21fffc0000083, 0xfff21fffc0000083
  .quad 0x25000002d, 0x25000002d, 0x25000002d, 0x25000002d
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x30003fffffffc, 0x0, 0x30003fffffffc
  .quad 0x0, 0x2fffffffffffd, 0x0, 0x2fffffffffffd
  .quad 0x0, 0x3fffbfffffff9, 0x0, 0x3fffbfffffff9
  .quad 0x0, 0x3fffffffffffc, 0x0, 0x3fffffffffffc
  .quad 0xffb626fb8e000000, 0xffec63bed7800000, 0xffb626fb8e000000, 0xffec63bed7800000
  .quad 0xff96c1f662ff0000, 0xffe25c7e9abf0000, 0xff96c1f662ff0000, 0xffe25c7e9abf0000
  .quad 0xffb9dffb8e000005, 0xffee77fed7800005, 0xffb9dffb8e000005, 0xffee77fed7800005
  .quad 0xff9d33f662ffffc6, 0xffe584fe9abffff9, 0xff9d33f662ffffc6, 0xffe584fe9abffff9
  .quad 0xff7d3dd76df6643a, 0xffdea3714f7e9b0c, 0xff7d3dd76df6643a, 0xffdea3714f7e9b0c
  .quad 0x199e051f66436, 0x6273a07e9b08, 0x199e051f66436, 0x6273a07e9b08
  .quad 0xa0e2dff66370, 0x3e3977fe9ad6, 0xa0e2dff66370, 0x3e3977fe9ad6
  .quad 0xdf11bfc8efa, 0xf777aeffd7b1, 0xdf11bfc8efa, 0xf777aeffd7b1
  .quad 0xf47cc27bb0000be0, 0xfcf7b0880c000280, 0xf47cc27bb0000be0, 0xfcf7b0880c000280
  .quad 0x3af7efb8e5a, 0xd8f149bed790, 0x3af7efb8e5a, 0xd8f149bed790
  .quad 0x1a649b33f662f8, 0x5072384fe9ab8, 0x1a649b33f662f8, 0x5072384fe9ab8
  .quad 0x1ddf72000025, 0x1b7a28800007, 0x1ddf72000025, 0x1b7a28800007
  .quad 0x5c3a5a099dd50, 0xbf13528165740, 0x5c3a5a099dd50, 0xbf13528165740
  .quad 0xffe041f51c010123, 0xfffa7c7baf010043, 0xffe041f51c010123, 0xfffa7c7baf010043
  .quad 0xcff8d50000ce, 0x53fdc3400025, 0xcff8d50000ce, 0x53fdc3400025
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffdcd17e43000000, 0xffe1bfbe8f7e0000, 0xffdcd17e43000000, 0xffe1bfbe8f7e0000
  .quad 0xffd104fc277f0000, 0xffd7e47ce6be0000, 0xffd104fc277f0000, 0xffd7e47ce6be0000
  .quad 0xffdf2ffe43000005, 0xffe3f7fe8f7ee004, 0xffdf2ffe43000005, 0xffe3f7fe8f7ee004
  .quad 0xffd4c1fc277fffeb, 0xffdb54fce6be73f0, 0xffd4c1fc277fffeb, 0xffdb54fce6be73f0
  .quad 0xffc2bae992fc2801, 0xffcbc66c877e852c, 0xffc2bae992fc2801, 0xffcbc66c877e852c
  .quad 0xe0ed0cfc27fd, 0xf56f68817829, 0xe0ed0cfc27fd, 0xf56f68817829
  .quad 0x2724ffc27a9, 0x8d33f7fe57e1, 0x2724ffc27a9, 0x8d33f7fe57e1
  .quad 0x62f785ff4369, 0xf7781f035fd6, 0x62f785ff4369, 0xf7781f035fd6
  .quad 0xfb01e13038000520, 0xfbcf3102cc18c460, 0xfb01e13038000520, 0xfbcf3102cc18c460
  .quad 0x49e0ad7e4323, 0xa4e705bfd39b, 0x49e0ad7e4323, 0xa4e705bfd39b
  .quad 0x9cc52c1fc2778, 0x7db1954fc84b9, 0x9cc52c1fc2778, 0x7db1954fc84b9
  .quad 0xaf59d00000c, 0x957770807e0a, 0xaf59d00000c, 0x957770807e0a
  .quad 0xe61d6103d8d70, 0x84193a860c8a0, 0xe61d6103d8d70, 0x84193a860c8a0
  .quad 0xfff604f886010081, 0xfff8bc791f03446b, 0xfff604f886010081, 0xfff8bc791f03446b
  .quad 0x67fae4800053, 0x4bfb5742d042, 0x67fae4800053, 0x4bfb5742d042
  .quad 0x2000000000000, 0x0, 0x2000000000000, 0x0
  .quad 0x2, 0x0, 0x2, 0x0
  .quad 0x2, 0x0, 0x2, 0x0
  .quad 0x2, 0x0, 0x2, 0x0
  .quad 0x2, 0x0, 0x2, 0x0
  .quad 0x2, 0x0, 0x2, 0x0
  .quad 0x2, 0x0, 0x2, 0x0
  .quad 0x2, 0x0, 0x2, 0x0
  .quad 0xffb626fb8e000000, 0xffdc6330b8e50000, 0xffb626fb8e000000, 0xffdc6330b8e50000
  .quad 0xff96c1f662ff0000, 0xffcc0f631ac90000, 0xff96c1f662ff0000, 0xffcc0f631ac90000
  .quad 0xffb9dffb8e000005, 0xffdef356054f171c, 0xffb9dffb8e000005, 0xffdef356054f171c
  .quad 0xff9d33f662ffffc6, 0xffd02fc700e3a0ba, 0xff9d33f662ffffc6, 0xffd02fc700e3a0ba
  .quad 0xff7d3dd76df6643a, 0xffc232b9a69ba6c5, 0xff7d3dd76df6643a, 0xffc232b9a69ba6c5
  .quad 0x199e051f66436, 0x10a83ddccb35f, 0x199e051f66436, 0x10a83ddccb35f
  .quad 0xa0e2dff66370, 0x782abc64b032, 0xa0e2dff66370, 0x782abc64b032
  .quad 0xdf11bfc8efa, 0x8817ee0a208b, 0xdf11bfc8efa, 0x8817ee0a208b
  .quad 0xf47cc27bb0000be0, 0xfa74a43e4b1825b0, 0xf47cc27bb0000be0, 0xfa74a43e4b1825b0
  .quad 0x3af7efb8e5a, 0x6801db65cbaf, 0x3af7efb8e5a, 0x6801db65cbaf
  .quad 0x1a649b33f662f8, 0xb5531dca267ff, 0x1a649b33f662f8, 0xb5531dca267ff
  .quad 0x1ddf72000025, 0x812719a96464, 0x1ddf72000025, 0x812719a96464
  .quad 0x5c3a5a099dd50, 0x9745a4efb40c0, 0x5c3a5a099dd50, 0x9745a4efb40c0
  .quad 0xffe041f51c010123, 0xfff2c3ecc092c2e1, 0xffe041f51c010123, 0xfff2c3ecc092c2e1
  .quad 0xcff8d50000ce, 0xa38b6a9d6e4d, 0xcff8d50000ce, 0xa38b6a9d6e4d
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffe2bd2d47500000, 0xffe2c9c49a0c0000, 0xffe2bd2d47500000, 0xffe2c9c49a0c0000
  .quad 0xffd947a7d31d0000, 0xffd95814cd090000, 0xffd947a7d31d0000, 0xffd95814cd090000
  .quad 0xffe4ed6388308571, 0xffe4f9db3facb1f4, 0xffe4ed6388308571, 0xffe4f9db3facb1f4
  .quad 0xffdca8379735c332, 0xffdcb847bd6b25e2, 0xffdca8379735c332, 0xffdcb847bd6b25e2
  .quad 0xffcd8e7873a2907b, 0xffcdc5f0027c4268, 0xffcd8e7873a2907b, 0xffcdc5f0027c4268
  .quad 0xf1720f28d38e, 0x111786b807070, 0xf1720f28d38e, 0x111786b807070
  .quad 0x21773f391ccd, 0xb70fa56c127c, 0x21773f391ccd, 0xb70fa56c127c
  .quad 0x35a2bdbf62e2, 0x66c05ae4dda4, 0x35a2bdbf62e2, 0x66c05ae4dda4
  .quad 0xfbea9ce10fc30bb0, 0xfbef897e54b4a4b0, 0xfbea9ce10fc30bb0, 0xfbef897e54b4a4b0
  .quad 0xe8b91a87bae4, 0xcd03d630c0a0, 0xe8b91a87bae4, 0xcd03d630c0a0
  .quad 0x777ce36c3e9f4, 0x7726feb2a7842, 0x777ce36c3e9f4, 0x7726feb2a7842
  .quad 0xbd82ffc9c53, 0x157508b65d38, 0xbd82ffc9c53, 0x157508b65d38
  .quad 0x8f48cfafca270, 0x6e6a5f9197900, 0x8f48cfafca270, 0x6e6a5f9197900
  .quad 0xfff939ec4763f774, 0xfff92d66091e89a9, 0xfff939ec4763f774, 0xfff92d66091e89a9
  .quad 0xd95eb38174eb, 0xfd3548d30930, 0xd95eb38174eb, 0xfd3548d30930
  .quad 0x0, 0x3000000000000, 0x0, 0x3000000000000
  .quad 0x0, 0x3, 0x0, 0x3
  .quad 0x0, 0x3, 0x0, 0x3
  .quad 0x0, 0x3, 0x0, 0x3
  .quad 0x0, 0x3, 0x0, 0x3
  .quad 0x0, 0x3, 0x0, 0x3
  .quad 0x0, 0x3, 0x0, 0x3
  .quad 0x0, 0x3, 0x0, 0x3
  .quad 0xffe1bfbe8f7e0000, 0xffe1bfbe8f7e0000, 0xffe1bfbe8f7e0000, 0xffe1bfbe8f7e0000
  .quad 0xffd7e47ce6be0000, 0xffd7e47ce6be0000, 0xffd7e47ce6be0000, 0xffd7e47ce6be0000
  .quad 0xffe3f7fe8f7ee004, 0xffe3f7fe8f7ee004, 0xffe3f7fe8f7ee004, 0xffe3f7fe8f7ee004
  .quad 0xffdb54fce6be73f0, 0xffdb54fce6be73f0, 0xffdb54fce6be73f0, 0xffdb54fce6be73f0
  .quad 0xffcbc66c877e852c, 0xffcbc66c877e852c, 0xffcbc66c877e852c, 0xffcbc66c877e852c
  .quad 0xf56f68817829, 0xf56f68817829, 0xf56f68817829, 0xf56f68817829
  .quad 0x8d33f7fe57e1, 0x8d33f7fe57e1, 0x8d33f7fe57e1, 0x8d33f7fe57e1
  .quad 0xf7781f035fd6, 0xf7781f035fd6, 0xf7781f035fd6, 0xf7781f035fd6
  .quad 0xfbcf3102cc18c460, 0xfbcf3102cc18c460, 0xfbcf3102cc18c460, 0xfbcf3102cc18c460
  .quad 0xa4e705bfd39b, 0xa4e705bfd39b, 0xa4e705bfd39b, 0xa4e705bfd39b
  .quad 0x7db1954fc84b9, 0x7db1954fc84b9, 0x7db1954fc84b9, 0x7db1954fc84b9
  .quad 0x957770807e0a, 0x957770807e0a, 0x957770807e0a, 0x957770807e0a
  .quad 0x84193a860c8a0, 0x84193a860c8a0, 0x84193a860c8a0, 0x84193a860c8a0
  .quad 0xfff8bc791f03446b, 0xfff8bc791f03446b, 0xfff8bc791f03446b, 0xfff8bc791f03446b
  .quad 0x4bfb5742d042, 0x4bfb5742d042, 0x4bfb5742d042, 0x4bfb5742d042
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffe209fe94000000, 0xffdd9bff5a000000, 0xffe209fe94000000, 0xffdd9bff5a000000
  .quad 0xffd84bfcf2000000, 0xffd23ffd4c000000, 0xffd84bfcf2000000, 0xffd23ffd4c000000
  .quad 0xffe43ffe94000019, 0xffdff5ff5a00001d, 0xffe43ffe94000019, 0xffdff5ff5a00001d
  .quad 0xffdbb7fcf200000b, 0xffd5f3fd4c00000d, 0xffdbb7fcf200000b, 0xffd5f3fd4c00000d
  .quad 0xffcc53e203fcf252, 0xffc3d1dbb5fcf25f, 0xffcc53e203fcf252, 0xffc3d1dbb5fcf25f
  .quad 0xfbe4dbfcf23f, 0x7ddd01fcf248, 0xfbe4dbfcf23f, 0x7ddd01fcf248
  .quad 0x75fe6ffcf20c, 0xffc69fcf20d, 0x75fe6ffcf20c, 0xffc69fcf20d
  .quad 0x63f027fe9428, 0x7ecebff002c, 0x63f027fe9428, 0x7ecebff002c
  .quad 0xfbd1808020000290, 0xfb20c098dffa62f0, 0xfbd1808020000290, 0xfb20c098dffa62f0
  .quad 0x97fa19fe9408, 0x3bfa45ff0008, 0x97fa19fe9408, 0x3bfa45ff0008
  .quad 0x7bdd9b7fcf1e0, 0x96dd33ffd4bd9, 0x7bdd9b7fcf1e0, 0x96dd33ffd4bd9
  .quad 0xc3fd3c000004, 0xc7fd00000004, 0xc3fd3c000004, 0xc7fd00000004
  .quad 0x4823ac030e370, 0xac273c030e410, 0x4823ac030e370, 0xac273c030e410
  .quad 0xfff8ec0128000058, 0xfff5fbfee8005a65, 0xfff8ec0128000058, 0xfff5fbfee8005a65
  .quad 0xb0035e000014, 0x480142005a16, 0xb0035e000014, 0x480142005a16
  .quad 0x3000000000000, 0x0, 0x3000000000000, 0x0
  .quad 0x3, 0x0, 0x3, 0x0
  .quad 0x3, 0x0, 0x3, 0x0
  .quad 0x3, 0x0, 0x3, 0x0
  .quad 0x3, 0x0, 0x3, 0x0
  .quad 0x3, 0x0, 0x3, 0x0
  .quad 0x3, 0x0, 0x3, 0x0
  .quad 0x3, 0x0, 0x3, 0x0
  .quad 0xffcdf215e1d10000, 0xffbabfc3677e0000, 0xffcdf215e1d10000, 0xffbabfc3677e0000
  .quad 0xffb7edf9cb6f0000, 0xff9e547d7ac00000, 0xffb7edf9cb6f0000, 0xff9e547d7ac00000
  .quad 0xffd0f240038ca869, 0xffbe6403677e0063, 0xffd0f240038ca869, 0xffbe6403677e0063
  .quad 0xffbcee68310c86ee, 0xffa49cfd7ac0004e, 0xffbcee68310c86ee, 0xffa49cfd7ac0004e
  .quad 0xffa776cc6c7e695b, 0xff854f14377deb59, 0xffa776cc6c7e695b, 0xff854f14377deb59
  .quad 0x909f6ac586a0, 0xf60d6881eb06, 0x909f6ac586a0, 0xf60d6881eb06
  .quad 0x1d635091941b, 0x1a3d7ffdeaac, 0x1d635091941b, 0x1a3d7ffdeaac
  .quad 0x1448adfb74e1, 0x4f473700d77a, 0x1448adfb74e1, 0x4f473700d77a
  .quad 0xf82f3fad503fc4b0, 0xf566304dcbd702e0, 0xf82f3fad503fc4b0, 0xf566304dcbd702e0
  .quad 0x77a0ac4e17e5, 0x411b61c0d768, 0x77a0ac4e17e5, 0x411b61c0d768
  .quad 0x1105904b314bde, 0x180edd7cfe7a32, 0x1105904b314bde, 0x180edd7cfe7a32
  .quad 0xdd107ef328f2, 0xb3882880fff7, 0xdd107ef328f2, 0xb3882880fff7
  .quad 0xb6c90d2f35c50, 0xa760ba8915b20, 0xb6c90d2f35c50, 0xa760ba8915b20
  .quad 0xffeb3e1ce0d11480, 0xffe4ec85430290a5, 0xffeb3e1ce0d11480, 0xffe4ec85430290a5
  .quad 0x3db17b5daeed, 0xa408e7428fd1, 0x3db17b5daeed, 0xa408e7428fd1
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffa47810b1ca0000, 0xffbcc84af7db0000, 0xffa47810b1ca0000, 0xffbcc84af7db0000
  .quad 0xff831bcb5e500000, 0xffa4db0c62d40000, 0xff831bcb5e500000, 0xffa4db0c62d40000
  .quad 0xffa893e3b1ca1858, 0xffc0251e16db9950, 0xffa893e3b1ca1858, 0xffc0251e16db9950
  .quad 0xff8a53715e50d324, 0xffaa94dcbfd4fa05, 0xff8a53715e50d324, 0xffaa94dcbfd4fa05
  .quad 0xff5c9dd748279aeb, 0xff886f0087e959a0, 0xff5c9dd748279aeb, 0xff886f0087e959a0
  .quad 0x106da1663c371, 0xafe913fefa53, 0x106da1663c371, 0xafe913fefa53
  .quad 0x2b2db19ddad7, 0x36a7dc85eff4, 0x2b2db19ddad7, 0x36a7dc85eff4
  .quad 0x34b9d64ab66c, 0xa0cf692a3dc8, 0x34b9d64ab66c, 0xa0cf692a3dc8
  .quad 0xf2582d1cd0aade00, 0xf61fa5d153bcf0d0, 0xf2582d1cd0aade00, 0xf61fa5d153bcf0d0
  .quad 0x77291df4573f, 0xac85d819ca2, 0x77291df4573f, 0xac85d819ca2
  .quad 0x1fb53b1b71e73f, 0x1633c7966306da, 0x1fb53b1b71e73f, 0x1633c7966306da
  .quad 0x3017ffa6a173, 0x5380da573d75, 0x3017ffa6a173, 0x5380da573d75
  .quad 0x8d2d3f119050, 0x3dbfc7a7ece30, 0x8d2d3f119050, 0x3dbfc7a7ece30
  .quad 0xffdbdc0065d3d781, 0xffe7177bb692af17, 0xffdbdc0065d3d781, 0xffe7177bb692af17
  .quad 0xa45e81a603ab, 0x5daeb664d390, 0xa45e81a603ab, 0x5daeb664d390
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x2
  .quad 0xffd8533ed4890000, 0xffe0982859c60000, 0xffd8533ed4890000, 0xffe0982859c60000
  .quad 0xffcac5f526f70000, 0xffd64c5e4b220000, 0xffcac5f526f70000, 0xffd64c5e4b220000
  .quad 0xffdad3c00984a780, 0xffe2d89cadb54837, 0xffdad3c00984a780, 0xffe2d89cadb54837
  .quad 0xffcec750cd93c74d, 0xffd9cd97634e0e66, 0xffcec750cd93c74d, 0xffd9cd97634e0e66
  .quad 0xffba97643631b756, 0xffc9d338f44b5762, 0xffba97643631b756, 0xffc9d338f44b5762
  .quad 0xea88353b3049, 0x11d326764f088, 0xea88353b3049, 0x11d326764f088
  .quad 0xb90b14a47e00, 0xd631f019509b, 0xb90b14a47e00, 0xd631f019509b
  .quad 0xefd4e5a59081, 0xc1bbbfd45f05, 0xefd4e5a59081, 0xc1bbbfd45f05
  .quad 0xfa5874445e9d1c70, 0xfb9e4c02e0dc5ed0, 0xfa5874445e9d1c70, 0xfb9e4c02e0dc5ed0
  .quad 0x446e600d7a7f, 0xea1cb385f2a9, 0x446e600d7a7f, 0xea1cb385f2a9
  .quad 0xb92b000b8f7c1, 0x8509c4521fef8, 0xb92b000b8f7c1, 0x8509c4521fef8
  .quad 0x9b0b6fbf785b, 0x95214cb2fc19, 0x9b0b6fbf785b, 0x95214cb2fc19
  .quad 0xfb662f12936c0, 0x2f5e1dcbf6610, 0xfb662f12936c0, 0x2f5e1dcbf6610
  .quad 0xfff31a2338ff51db, 0xfff82ac368426b94, 0xfff31a2338ff51db, 0xfff82ac368426b94
  .quad 0x18ca12e3bf3d, 0xa98c908ab0e1, 0x18ca12e3bf3d, 0xa98c908ab0e1
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffe6968946200000, 0xffe6968946200000, 0xffe6968946200000, 0xffe6968946200000
  .quad 0xffda4a46db390000, 0xffda4a46db390000, 0xffda4a46db390000, 0xffda4a46db390000
  .quad 0xffe8d7002053d31c, 0xffe8d7002053d31c, 0xffe8d7002053d31c, 0xffe8d7002053d31c
  .quad 0xffddcb8784074282, 0xffddcb8784074282, 0xffddcb8784074282, 0xffddcb8784074282
  .quad 0xffd511ba99b4d621, 0xffd511ba99b4d621, 0xffd511ba99b4d621, 0xffd511ba99b4d621
  .quad 0x15ec2fee772c1, 0x15ec2fee772c1, 0x15ec2fee772c1, 0x15ec2fee772c1
  .quad 0x9f6be69bee63, 0x9f6be69bee63, 0x9f6be69bee63, 0x9f6be69bee63
  .quad 0x993e47f50f, 0x993e47f50f, 0x993e47f50f, 0x993e47f50f
  .quad 0xfc01fc40e06dcb10, 0xfc01fc40e06dcb10, 0xfc01fc40e06dcb10, 0xfc01fc40e06dcb10
  .quad 0x58ede2f66bc8, 0x58ede2f66bc8, 0x58ede2f66bc8, 0x58ede2f66bc8
  .quad 0x7515dd691ceab, 0x7515dd691ceab, 0x7515dd691ceab, 0x7515dd691ceab
  .quad 0xcb60667ec69a, 0xcb60667ec69a, 0xcb60667ec69a, 0xcb60667ec69a
  .quad 0xf64811a8baa70, 0xf64811a8baa70, 0xf64811a8baa70, 0xf64811a8baa70
  .quad 0xfff7f5a307a9b382, 0xfff7f5a307a9b382, 0xfff7f5a307a9b382, 0xfff7f5a307a9b382
  .quad 0x74649f524b04, 0x74649f524b04, 0x74649f524b04, 0x74649f524b04
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffd75a2368a70000, 0xffe6abf762f40000, 0xffd75a2368a70000, 0xffe6abf762f40000
  .quad 0xffc9693df4490000, 0xffdec16af7480000, 0xffc9693df4490000, 0xffdec16af7480000
  .quad 0xffd9e28a394a336e, 0xffe8bdfeb9212b65, 0xffd9e28a394a336e, 0xffe8bdfeb9212b65
  .quad 0xffcd7a408aa9cf5e, 0xffe1e57b5e836c49, 0xffcd7a408aa9cf5e, 0xffe1e57b5e836c49
  .quad 0xffb88f81e2fea01d, 0xffd48b63918781a9, 0xffb88f81e2fea01d, 0xffd48b63918781a9
  .quad 0xa6d7cd310ff4, 0xc727319519bb, 0xa6d7cd310ff4, 0xc727319519bb
  .quad 0x16f78024d959, 0x5c8571baac1c, 0x16f78024d959, 0x5c8571baac1c
  .quad 0x13398762c997, 0xd874f2dc089, 0x13398762c997, 0xd874f2dc089
  .quad 0xfa23d9ff24ee81b0, 0xfc844f89e5ef4450, 0xfa23d9ff24ee81b0, 0xfc844f89e5ef4450
  .quad 0xc61cb2520c97, 0x20baff3f708b, 0xc61cb2520c97, 0x20baff3f708b
  .quad 0xbf44a04e6595f, 0x5eab76409dbed, 0xbf44a04e6595f, 0x5eab76409dbed
  .quad 0xe4526c4b9895, 0xecccf8cc1013, 0xe4526c4b9895, 0xecccf8cc1013
  .quad 0x22313a3535dc0, 0xef414e30fbaa0, 0x22313a3535dc0, 0xef414e30fbaa0
  .quad 0xfff31de1bdf7c220, 0xfffa9e3407f50938, 0xfff31de1bdf7c220, 0xfffa9e3407f50938
  .quad 0xce1affdc317, 0x7a25b2c0f2ec, 0xce1affdc317, 0x7a25b2c0f2ec
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffe2b9f38ef90000, 0xffe4d20a41230000, 0xffe2b9f38ef90000, 0xffe4d20a41230000
  .quad 0xffd94356bd190000, 0xffdc2e01432e0000, 0xffd94356bd190000, 0xffdc2e01432e0000
  .quad 0xffe4ea37c1cca8f2, 0xffe6f235010227fd, 0xffe4ea37c1cca8f2, 0xffe6f235010227fd
  .quad 0xffdca40b6e745bf1, 0xffdf6e6e8b7d28ca, 0xffdca40b6e745bf1, 0xffdf6e6e8b7d28ca
  .quad 0xffcdf9c5cf035ddd, 0xffd1520bedc2c358, 0xffcdf9c5cf035ddd, 0xffd1520bedc2c358
  .quad 0x162b120646892, 0xebf4cc2cc8ab, 0x162b120646892, 0xebf4cc2cc8ab
  .quad 0xafd1d1dec295, 0xd8344ebf38b3, 0xafd1d1dec295, 0xd8344ebf38b3
  .quad 0x9b8d6e6e75f5, 0x5e1641cea565, 0x9b8d6e6e75f5, 0x5e1641cea565
  .quad 0xfbf08053b22eeef0, 0xfc3fdbb3a96f9280, 0xfbf08053b22eeef0, 0xfc3fdbb3a96f9280
  .quad 0xdee58ce52f95, 0x2354b251ad79, 0xdee58ce52f95, 0x2354b251ad79
  .quad 0x77920d9040253, 0x6a5bb2bcbc6ca, 0x77920d9040253, 0x6a5bb2bcbc6ca
  .quad 0xbb54c880ee37, 0x1a66bda9aba3, 0xbb54c880ee37, 0x1a66bda9aba3
  .quad 0x2e798911f2ca0, 0x1bb1ad4ec6400, 0x2e798911f2ca0, 0x1bb1ad4ec6400
  .quad 0xfff8e794cfc0adb7, 0xfff9f44c6f1949a8, 0xfff8e794cfc0adb7, 0xfff9f44c6f1949a8
  .quad 0x86e24ea98462, 0xb3e146f4e089, 0x86e24ea98462, 0xb3e146f4e089
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffe6abfe09b60000, 0xffdc82fd320b0000, 0xffe6abfe09b60000, 0xffdc82fd320b0000
  .quad 0xffdec165478b0000, 0xffd09a82becc0000, 0xffdec165478b0000, 0xffd09a82becc0000
  .quad 0xffe8be05a3c8d169, 0xffdee35f9a745068, 0xffe8be05a3c8d169, 0xffdee35f9a745068
  .quad 0xffe1e577975e0cc0, 0xffd45b77259048c5, 0xffe1e577975e0cc0, 0xffd45b77259048c5
  .quad 0xffd4f7e5add77929, 0xffc19dc30b9222c2, 0xffd4f7e5add77929, 0xffc19dc30b9222c2
  .quad 0x1339ca423a2fc, 0x5387020d3bbf, 0x1339ca423a2fc, 0x5387020d3bbf
  .quad 0x6f0c75b4c3f9, 0xa4f8f80f290, 0x6f0c75b4c3f9, 0xa4f8f80f290
  .quad 0x729ce446fb3e, 0xa548aff32f5f, 0x729ce446fb3e, 0xa548aff32f5f
  .quad 0xfc8aa0765808dba0, 0xfafa1e8270d43670, 0xfc8aa0765808dba0, 0xfafa1e8270d43670
  .quad 0x263e1d75640f, 0xe40d782eb4f7, 0x263e1d75640f, 0xe40d782eb4f7
  .quad 0x5eab527192a7c, 0x9ebf4371b0c7d, 0x5eab527192a7c, 0x9ebf4371b0c7d
  .quad 0x487affc6b463, 0xae5f05019e27, 0x487affc6b463, 0xae5f05019e27
  .quad 0x82a9a47294370, 0x8127557644d10, 0x82a9a47294370, 0x8127557644d10
  .quad 0xfffa392fd5e9c9ca, 0xfff60624b94b2e6b, 0xfffa392fd5e9c9ca, 0xfff60624b94b2e6b
  .quad 0x151f981e56ed, 0x4532b2e94dcb, 0x151f981e56ed, 0x4532b2e94dcb
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffe6ac26692f0000, 0xffe6ac26692f0000, 0xffe6ac26692f0000, 0xffe6ac26692f0000
  .quad 0xffdec199f85e0000, 0xffdec199f85e0000, 0xffdec199f85e0000, 0xffdec199f85e0000
  .quad 0xffe8be2da2fb5cbd, 0xffe8be2da2fb5cbd, 0xffe8be2da2fb5cbd, 0xffe8be2da2fb5cbd
  .quad 0xffe1e5ab26017081, 0xffe1e5ab26017081, 0xffe1e5ab26017081, 0xffe1e5ab26017081
  .quad 0xffd4e70a17419750, 0xffd4e70a17419750, 0xffd4e70a17419750, 0xffd4e70a17419750
  .quad 0x12275dbbb466c, 0x12275dbbb466c, 0x12275dbbb466c, 0x12275dbbb466c
  .quad 0xe98a0bf6d08d, 0xe98a0bf6d08d, 0xe98a0bf6d08d, 0xe98a0bf6d08d
  .quad 0xfb31d975a7b, 0xfb31d975a7b, 0xfb31d975a7b, 0xfb31d975a7b
  .quad 0xfc8477cd6cb8ee80, 0xfc8477cd6cb8ee80, 0xfc8477cd6cb8ee80, 0xfc8477cd6cb8ee80
  .quad 0x277d9636fa34, 0x277d9636fa34, 0x277d9636fa34, 0x277d9636fa34
  .quad 0x5eaa3f0054ff6, 0x5eaa3f0054ff6, 0x5eaa3f0054ff6, 0x5eaa3f0054ff6
  .quad 0x486e6837b45e, 0x486e6837b45e, 0x486e6837b45e, 0x486e6837b45e
  .quad 0x9300727470000, 0x9300727470000, 0x9300727470000, 0x9300727470000
  .quad 0xfffa9b279dd86371, 0xfffa9b279dd86371, 0xfffa9b279dd86371, 0xfffa9b279dd86371
  .quad 0x7718823c2c8c, 0x7718823c2c8c, 0x7718823c2c8c, 0x7718823c2c8c
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffe3c77eaf000000, 0xffe3c77eaf000000, 0xffe3c77eaf000000, 0xffe3c77eaf000000
  .quad 0xffdab8fd357f0000, 0xffdab8fd357f0000, 0xffdab8fd357f0000, 0xffdab8fd357f0000
  .quad 0xffe5effeaf000005, 0xffe5effeaf000005, 0xffe5effeaf000005, 0xffe5effeaf000005
  .quad 0xffde09fd357ffff2, 0xffde09fd357ffff2, 0xffde09fd357ffff2, 0xffde09fd357ffff2
  .quad 0xffcf46ec9efd35e2, 0xffcf46ec9efd35e2, 0xffcf46ec9efd35e2, 0xffcf46ec9efd35e2
  .quad 0xc4ef40fd35de, 0xc4ef40fd35de, 0xc4ef40fd35de, 0xc4ef40fd35de
  .quad 0x7c74effd359d, 0x7c74effd359d, 0x7c74effd359d, 0x7c74effd359d
  .quad 0xeef85dffaf4f, 0xeef85dffaf4f, 0xeef85dffaf4f, 0xeef85dffaf4f
  .quad 0xfc1f60f0180003f0, 0xfc1f60f0180003f0, 0xfc1f60f0180003f0, 0xfc1f60f0180003f0
  .quad 0xb1e9937eaf19, 0xb1e9937eaf19, 0xb1e9937eaf19, 0xb1e9937eaf19
  .quad 0x70e5c09fd3578, 0x70e5c09fd3578, 0x70e5c09fd3578, 0x70e5c09fd3578
  .quad 0x36f951000008, 0x36f951000008, 0x36f951000008, 0x36f951000008
  .quad 0x7e18a502cac20, 0x7e18a502cac20, 0x7e18a502cac20, 0x7e18a502cac20
  .quad 0xfff9f8f95e010064, 0xfff9f8f95e010064, 0xfff9f8f95e010064, 0xfff9f8f95e010064
  .quad 0xa7fb8680003c, 0xa7fb8680003c, 0xa7fb8680003c, 0xa7fb8680003c
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffec63bed7800000, 0xffec63bed7800000, 0xffec63bed7800000, 0xffec63bed7800000
  .quad 0xffe25c7e9abf0000, 0xffe25c7e9abf0000, 0xffe25c7e9abf0000, 0xffe25c7e9abf0000
  .quad 0xffee77fed7800005, 0xffee77fed7800005, 0xffee77fed7800005, 0xffee77fed7800005
  .quad 0xffe584fe9abffff9, 0xffe584fe9abffff9, 0xffe584fe9abffff9, 0xffe584fe9abffff9
  .quad 0xffde63716f7e9b0c, 0xffde63716f7e9b0c, 0xffde63716f7e9b0c, 0xffde63716f7e9b0c
  .quad 0x2273c07e9b08, 0x2273c07e9b08, 0x2273c07e9b08, 0x2273c07e9b08
  .quad 0x1e3997fe9ad6, 0x1e3997fe9ad6, 0x1e3997fe9ad6, 0x1e3997fe9ad6
  .quad 0xd777aeffd7b1, 0xd777aeffd7b1, 0xd777aeffd7b1, 0xd777aeffd7b1
  .quad 0xfcf5b0880c000280, 0xfcf5b0880c000280, 0xfcf5b0880c000280, 0xfcf5b0880c000280
  .quad 0xd8f149bed78f, 0xd8f149bed78f, 0xd8f149bed78f, 0xd8f149bed78f
  .quad 0x5072384fe9ab8, 0x5072384fe9ab8, 0x5072384fe9ab8, 0x5072384fe9ab8
  .quad 0xfb7a08800007, 0xfb7a08800007, 0xfb7a08800007, 0xfb7a08800007
  .quad 0x7f13328165740, 0x7f13328165740, 0x7f13328165740, 0x7f13328165740
  .quad 0xfffa3c7baf010043, 0xfffa3c7baf010043, 0xfffa3c7baf010043, 0xfffa3c7baf010043
  .quad 0x33fdc3400025, 0x33fdc3400025, 0x33fdc3400025, 0x33fdc3400025
  .quad 0x2000000000000, 0x2000000000000, 0x2000000000000, 0x2000000000000
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0xffdb13fe28000000, 0xffdb13fe28000000, 0xffdb13fe28000000, 0xffdb13fe28000000
  .quad 0xffce97fbe4000000, 0xffce97fbe4000000, 0xffce97fbe4000000, 0xffce97fbe4000000
  .quad 0xffdd7ffe28000019, 0xffdd7ffe28000019, 0xffdd7ffe28000019, 0xffdd7ffe28000019
  .quad 0xffd26ffbe4000005, 0xffd26ffbe4000005, 0xffd26ffbe4000005, 0xffd26ffbe4000005
  .quad 0xffbf67dea7fbe471, 0xffbf67dea7fbe471, 0xffbf67dea7fbe471, 0xffbf67dea7fbe471
  .quad 0xb7e257fbe45e, 0xb7e257fbe45e, 0xb7e257fbe45e, 0xb7e257fbe45e
  .quad 0x4bfb7ffbe418, 0x4bfb7ffbe418, 0x4bfb7ffbe418, 0x4bfb7ffbe418
  .quad 0x27ef4ffe2841, 0x27ef4ffe2841, 0x27ef4ffe2841, 0x27ef4ffe2841
  .quad 0xfab900c0400003c0, 0xfab900c0400003c0, 0xfab900c0400003c0, 0xfab900c0400003c0
  .quad 0x2ff233fe2811, 0x2ff233fe2811, 0x2ff233fe2811, 0x2ff233fe2811
  .quad 0xa7bd06ffbe3e0, 0xa7bd06ffbe3e0, 0xa7bd06ffbe3e0, 0xa7bd06ffbe3e0
  .quad 0xe7f9d8000008, 0xe7f9d8000008, 0xe7f9d8000008, 0xe7f9d8000008
  .quad 0x5028b8041c4c0, 0x5028b8041c4c0, 0x5028b8041c4c0, 0x5028b8041c4c0
  .quad 0xfff5980050000075, 0xfff5980050000075, 0xfff5980050000075, 0xfff5980050000075
  .quad 0xc002bc000029, 0xc002bc000029, 0xc002bc000029, 0xc002bc000029
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffdd077ee5000000, 0xffdd077ee5000000, 0xffdd077ee5000000, 0xffdd077ee5000000
  .quad 0xffd170fcc9800000, 0xffd170fcc9800000, 0xffd170fcc9800000, 0xffd170fcc9800000
  .quad 0xffdf65fee500001a, 0xffdf65fee500001a, 0xffdf65fee500001a, 0xffdf65fee500001a
  .quad 0xffd52dfcc9800008, 0xffd52dfcc9800008, 0xffd52dfcc9800008, 0xffd52dfcc9800008
  .quad 0xffc360ddf0fc93e6, 0xffc360ddf0fc93e6, 0xffc360ddf0fc93e6, 0xffc360ddf0fc93e6
  .quad 0x11ae026fc93d2, 0x11ae026fc93d2, 0x11ae026fc93d2, 0x11ae026fc93d2
  .quad 0xa87badfc9392, 0xa87badfc9392, 0xa87badfc9392, 0xa87badfc9392
  .quad 0x1eedf9feaf37, 0x1eedf9feaf37, 0x1eedf9feaf37, 0x1eedf9feaf37
  .quad 0xfb0b20a4f7fca350, 0xfb0b20a4f7fca350, 0xfb0b20a4f7fca350, 0xfb0b20a4f7fca350
  .quad 0xddf5657eaf0d, 0xddf5657eaf0d, 0xddf5657eaf0d, 0xddf5657eaf0d
  .quad 0x9a852c1fcc95e, 0x9a852c1fcc95e, 0x9a852c1fcc95e, 0x9a852c1fcc95e
  .quad 0xe6fb31000006, 0xe6fb31000006, 0xe6fb31000006, 0xe6fb31000006
  .quad 0x7a26b1036cc50, 0x7a26b1036cc50, 0x7a26b1036cc50, 0x7a26b1036cc50
  .quad 0xfff62cff8a00366b, 0xfff62cff8a00366b, 0xfff62cff8a00366b, 0xfff62cff8a00366b
  .quad 0x9001e8803620, 0x9001e8803620, 0x9001e8803620, 0x9001e8803620
  .quad 0x2000000000000, 0x2000000000000, 0x2000000000000, 0x2000000000000
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00
  .quad 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00
  .quad 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0
  .quad 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0
  .quad 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00
  .quad 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0
  .quad 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00
  .quad 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0
  .quad 0x1fafffffffffe00, 0x3ff8ffffffffc000, 0x1fafffffffffe00, 0x3ff8ffffffffc000
  .quad 0x1fbfffffffffe00, 0x3ff9ffffffffc000, 0x1fbfffffffffe00, 0x3ff9ffffffffc000
  .quad 0x1fcfffffffffe00, 0x3ffaffffffffc000, 0x1fcfffffffffe00, 0x3ffaffffffffc000
  .quad 0x1fdfffffffffe00, 0x3ffbffffffffc000, 0x1fdfffffffffe00, 0x3ffbffffffffc000
  .quad 0xfe7ffffffffe00, 0x1ffd7fffffffc000, 0xfe7ffffffffe00, 0x1ffd7fffffffc000
  .quad 0xff7ffffffffe00, 0x1ffe7fffffffc000, 0xff7ffffffffe00, 0x1ffe7fffffffc000
  .quad 0x800000000000, 0x1800000000000, 0x800000000000, 0x1800000000000
  .quad 0x1800000000000, 0x2800000000000, 0x1800000000000, 0x2800000000000
  .quad 0x5000000000000, 0x7000000000000, 0x5000000000000, 0x7000000000000
  .quad 0x2000000000000, 0x4000000000000, 0x2000000000000, 0x4000000000000
  .quad 0x3000000000000, 0x5000000000000, 0x3000000000000, 0x5000000000000
  .quad 0x4000000000000, 0x6000000000000, 0x4000000000000, 0x6000000000000
  .quad 0xfffffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00, 0xff7ffffffffe00
  .quad 0x1fffffffffffe00, 0x1fbfffffffffe00, 0x1fffffffffffe00, 0x1fbfffffffffe00
  .quad 0xfffffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00, 0xff7ffffffffe00
  .quad 0xfffffffffffe00, 0xfe7ffffffffe00, 0xfffffffffffe00, 0xfe7ffffffffe00
  .quad 0x1fffffffffffe00, 0x1fafffffffffe00, 0x1fffffffffffe00, 0x1fafffffffffe00
  .quad 0xfffffffffffe00, 0xfe7ffffffffe00, 0xfffffffffffe00, 0xfe7ffffffffe00
  .quad 0x1fffffffffffe00, 0x1fdfffffffffe00, 0x1fffffffffffe00, 0x1fdfffffffffe00
  .quad 0xfffffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00, 0xff7ffffffffe00
  .quad 0xfffffffffffe00, 0xfe7ffffffffe00, 0xfffffffffffe00, 0xfe7ffffffffe00
  .quad 0x1fffffffffffe00, 0x1fcfffffffffe00, 0x1fffffffffffe00, 0x1fcfffffffffe00
  .quad 0xfffffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00, 0xff7ffffffffe00
  .quad 0x1ffeffffffffe000, 0x1fafffffffffe00, 0x1ffeffffffffe000, 0x1fafffffffffe00
  .quad 0x1ffeffffffffe000, 0x1fbfffffffffe00, 0x1ffeffffffffe000, 0x1fbfffffffffe00
  .quad 0x1ffeffffffffe000, 0x1fcfffffffffe00, 0x1ffeffffffffe000, 0x1fcfffffffffe00
  .quad 0x2ffe7fffffffc000, 0x2f97ffffffffc00, 0x2ffe7fffffffc000, 0x2f97ffffffffc00
  .quad 0x2ffe7fffffffc000, 0x2fa7ffffffffc00, 0x2ffe7fffffffc000, 0x2fa7ffffffffc00
  .quad 0xfff7ffffffff00, 0xfeffffffffff0, 0xfff7ffffffff00, 0xfeffffffffff0
  .quad 0x2ffe7fffffffc000, 0x2fc7ffffffffc00, 0x2ffe7fffffffc000, 0x2fc7ffffffffc00
  .quad 0x7ffbffffffff00, 0x7f3fffffffff0, 0x7ffbffffffff00, 0x7f3fffffffff0
  .quad 0x3ffdffffffffa000, 0x3f8fffffffffa00, 0x3ffdffffffffa000, 0x3f8fffffffffa00
  .quad 0x7ffbffffffff00, 0x7fbfffffffff0, 0x7ffbffffffff00, 0x7fbfffffffff0
  .quad 0x3ffdffffffffa000, 0x3f9fffffffffa00, 0x3ffdffffffffa000, 0x3f9fffffffffa00
  .quad 0xfff7ffffffff00, 0xfeffffffffff0, 0xfff7ffffffff00, 0xfeffffffffff0
  .quad 0x0, 0x800000000000, 0x0, 0x800000000000
  .quad 0x0, 0x1800000000000, 0x0, 0x1800000000000
  .quad 0x0, 0x5000000000000, 0x0, 0x5000000000000
  .quad 0x0, 0x2000000000000, 0x0, 0x2000000000000
  .quad 0x0, 0x4000000000000, 0x0, 0x4000000000000
  .quad 0xff7ffffffffe00, 0xfffffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00
  .quad 0x1fbfffffffffe00, 0x1fffffffffffe00, 0x1fbfffffffffe00, 0x1fffffffffffe00
  .quad 0xff7ffffffffe00, 0xfffffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00
  .quad 0xfe7ffffffffe00, 0xfffffffffffe00, 0xfe7ffffffffe00, 0xfffffffffffe00
  .quad 0x1fafffffffffe00, 0x1fffffffffffe00, 0x1fafffffffffe00, 0x1fffffffffffe00
  .quad 0xfe7ffffffffe00, 0xfffffffffffe00, 0xfe7ffffffffe00, 0xfffffffffffe00
  .quad 0x1fdfffffffffe00, 0x1fffffffffffe00, 0x1fdfffffffffe00, 0x1fffffffffffe00
  .quad 0xff7ffffffffe00, 0xfffffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00
  .quad 0xfe7ffffffffe00, 0xfffffffffffe00, 0xfe7ffffffffe00, 0xfffffffffffe00
  .quad 0x1fcfffffffffe00, 0x1fffffffffffe00, 0x1fcfffffffffe00, 0x1fffffffffffe00
  .quad 0xff7ffffffffe00, 0xfffffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00
  .quad 0x1000000000000, 0x5000000000000, 0x1000000000000, 0x5000000000000
  .quad 0x1000000000000, 0x2000000000000, 0x1000000000000, 0x2000000000000
  .quad 0x1000000000000, 0x3000000000000, 0x1000000000000, 0x3000000000000
  .quad 0x1000000000000, 0x4000000000000, 0x1000000000000, 0x4000000000000
  .quad 0x1fafffffffffe00, 0x3ff8ffffffffc000, 0x1fafffffffffe00, 0x3ff8ffffffffc000
  .quad 0x1fbfffffffffe00, 0x3ff9ffffffffc000, 0x1fbfffffffffe00, 0x3ff9ffffffffc000
  .quad 0x1fcfffffffffe00, 0x3ffaffffffffc000, 0x1fcfffffffffe00, 0x3ffaffffffffc000
  .quad 0x2f97ffffffffc00, 0x5ff67fffffff8000, 0x2f97ffffffffc00, 0x5ff67fffffff8000
  .quad 0x2fa7ffffffffc00, 0x5ff77fffffff8000, 0x2fa7ffffffffc00, 0x5ff77fffffff8000
  .quad 0xfeffffffffff0, 0x1ffdffffffffe00, 0xfeffffffffff0, 0x1ffdffffffffe00
  .quad 0x2fc7ffffffffc00, 0x5ff97fffffff8000, 0x2fc7ffffffffc00, 0x5ff97fffffff8000
  .quad 0x7f3fffffffff0, 0xffebfffffffe00, 0x7f3fffffffff0, 0xffebfffffffe00
  .quad 0x3f8fffffffffa00, 0x7ff4ffffffff4000, 0x3f8fffffffffa00, 0x7ff4ffffffff4000
  .quad 0x7fbfffffffff0, 0xfff3fffffffe00, 0x7fbfffffffff0, 0xfff3fffffffe00
  .quad 0x3f9fffffffffa00, 0x7ff5ffffffff4000, 0x3f9fffffffffa00, 0x7ff5ffffffff4000
  .quad 0xfeffffffffff0, 0x1ffdffffffffe00, 0xfeffffffffff0, 0x1ffdffffffffe00
  .quad 0x800000000000, 0x0, 0x800000000000, 0x0
  .quad 0x1800000000000, 0x0, 0x1800000000000, 0x0
  .quad 0x5000000000000, 0x0, 0x5000000000000, 0x0
  .quad 0x4000000000000, 0x0, 0x4000000000000, 0x0
  .quad 0x1fafffffffffe00, 0x1fafffffffffe00, 0x1fafffffffffe00, 0x1fafffffffffe00
  .quad 0x1fbfffffffffe00, 0x1fbfffffffffe00, 0x1fbfffffffffe00, 0x1fbfffffffffe00
  .quad 0x1fcfffffffffe00, 0x1fcfffffffffe00, 0x1fcfffffffffe00, 0x1fcfffffffffe00
  .quad 0x2f97ffffffffc00, 0x2f97ffffffffc00, 0x2f97ffffffffc00, 0x2f97ffffffffc00
  .quad 0x2fa7ffffffffc00, 0x2fa7ffffffffc00, 0x2fa7ffffffffc00, 0x2fa7ffffffffc00
  .quad 0xfeffffffffff0, 0xfeffffffffff0, 0xfeffffffffff0, 0xfeffffffffff0
  .quad 0x2fc7ffffffffc00, 0x2fc7ffffffffc00, 0x2fc7ffffffffc00, 0x2fc7ffffffffc00
  .quad 0x7f3fffffffff0, 0x7f3fffffffff0, 0x7f3fffffffff0, 0x7f3fffffffff0
  .quad 0x3f8fffffffffa00, 0x3f8fffffffffa00, 0x3f8fffffffffa00, 0x3f8fffffffffa00
  .quad 0x7fbfffffffff0, 0x7fbfffffffff0, 0x7fbfffffffff0, 0x7fbfffffffff0
  .quad 0x3f9fffffffffa00, 0x3f9fffffffffa00, 0x3f9fffffffffa00, 0x3f9fffffffffa00
  .quad 0xfeffffffffff0, 0xfeffffffffff0, 0xfeffffffffff0, 0xfeffffffffff0
  .quad 0xffffffffffff000, 0x1fffffffffffe00, 0xffffffffffff000, 0x1fffffffffffe00
  .quad 0xffffffffffff000, 0x1fffffffffffe00, 0xffffffffffff000, 0x1fffffffffffe00
  .quad 0xffffffffffff000, 0x1fffffffffffe00, 0xffffffffffff000, 0x1fffffffffffe00
  .quad 0x17ffffffffffe000, 0x2fffffffffffc00, 0x17ffffffffffe000, 0x2fffffffffffc00
  .quad 0x17ffffffffffe000, 0x2fffffffffffc00, 0x17ffffffffffe000, 0x2fffffffffffc00
  .quad 0x7fffffffffff80, 0xffffffffffff0, 0x7fffffffffff80, 0xffffffffffff0
  .quad 0x17ffffffffffe000, 0x2fffffffffffc00, 0x17ffffffffffe000, 0x2fffffffffffc00
  .quad 0x3fffffffffff80, 0x7fffffffffff0, 0x3fffffffffff80, 0x7fffffffffff0
  .quad 0x1fffffffffffd000, 0x3fffffffffffa00, 0x1fffffffffffd000, 0x3fffffffffffa00
  .quad 0x3fffffffffff80, 0x7fffffffffff0, 0x3fffffffffff80, 0x7fffffffffff0
  .quad 0x1fffffffffffd000, 0x3fffffffffffa00, 0x1fffffffffffd000, 0x3fffffffffffa00
  .quad 0x7fffffffffff80, 0xffffffffffff0, 0x7fffffffffff80, 0xffffffffffff0
  .quad 0x7ffffffffff8, 0xfffffffffffffffb, 0x7ffffffffff8, 0xfffffffffffffffb
  .quad 0x27fffffffffff, 0x1800000000000, 0x27fffffffffff, 0x1800000000000
  .quad 0x9fffffffffffb, 0x5fffffffffffd, 0x9fffffffffffb, 0x5fffffffffffd
  .quad 0x27ffffffffff6, 0x17ffffffffffa, 0x27ffffffffff6, 0x17ffffffffffa
  .quad 0x2fffffffffffb, 0xfffffffffffd, 0x2fffffffffffb, 0xfffffffffffd
  .quad 0x7ffffffffffd, 0xffffffffffffffff, 0x7ffffffffffd, 0xffffffffffffffff
  .quad 0x4fffffffffffb, 0x2fffffffffffd, 0x4fffffffffffb, 0x2fffffffffffd
  .quad 0x7ffffffffffb, 0xfffffffffffffffd, 0x7ffffffffffb, 0xfffffffffffffffd
  .quad 0x7fffffffffff, 0x0, 0x7fffffffffff, 0x0
  .quad 0x7ffffffffffff, 0x5000000000000, 0x7ffffffffffff, 0x5000000000000
  .quad 0xfffffffffffffffc, 0xfffffffffffffffa, 0xfffffffffffffffc, 0xfffffffffffffffa
  .quad 0x1000000000000, 0x1800000000000, 0x1000000000000, 0x1800000000000
  .quad 0x3fffffffffffe, 0x6fffffffffffd, 0x3fffffffffffe, 0x6fffffffffffd
  .quad 0xfffffffffffc, 0x17ffffffffff9, 0xfffffffffffc, 0x17ffffffffff9
  .quad 0xfffffffffffe, 0x1fffffffffffd, 0xfffffffffffe, 0x1fffffffffffd
  .quad 0xffffffffffffffff, 0xfffffffffffffffe, 0xffffffffffffffff, 0xfffffffffffffffe
  .quad 0x1fffffffffffe, 0x2fffffffffffd, 0x1fffffffffffe, 0x2fffffffffffd
  .quad 0xfffffffffffffffe, 0xfffffffffffffffd, 0xfffffffffffffffe, 0xfffffffffffffffd
  .quad 0xffe209fe94000000, 0xffb4bfc3677e0000, 0xffdd9bff5a000000, 0xffe209fe94000000
  .quad 0xffd84bfcf2000000, 0xff9a547c7ac00000, 0xffd23ffd4c000000, 0xffd84bfcf2000000
  .quad 0xffe43ffe94000019, 0xffb86403677e0063, 0xffdff5ff5a00001d, 0xffe43ffe94000019
  .quad 0xffdbb7fcf200000b, 0xffa09cfc7ac0004b, 0xffd5f3fd4c00000d, 0xffdbb7fcf200000b
  .quad 0xffcc53e203fcf252, 0xff7a4f11377ceb64, 0xffc3d1dbb5fcf25f, 0xffccb3e1d3fcf252
  .quad 0xfbe4dbfcf23f, 0xf60a6880eb11, 0x7ddd01fcf248, 0x15be4abfcf23f
  .quad 0x75fe6ffcf20c, 0x1a3a7ffceaaf, 0xffc69fcf20d, 0xa5fe3ffcf20c
  .quad 0x63f027fe9428, 0x4f483700d78b, 0x7ecebff002c, 0x93f027fe9428
  .quad 0xfbd1808020000290, 0xf4f6309dcbd703c0, 0xfb20c098dffa62f0, 0xfbd4808020000290
  .quad 0x97fa19fe9408, 0x411861c0d76c, 0x3bfa45ff0008, 0x97fa19fe9408
  .quad 0x7bdd9b7fcf1e0, 0x190ed97cfd7a32, 0x96dd33ffd4bd9, 0x7bdd9b7fcf1e0
  .quad 0xc3fd3c000004, 0xb3882880fff7, 0xc7fd00000004, 0xf3fd6c000004
  .quad 0x4823ac030e370, 0xa763ba8a15b90, 0xac273c030e410, 0xa823dc030e370
  .quad 0xfff8ec0128000058, 0xffe4ec83430290ba, 0xfff5fbfee8005a65, 0xfff94c0128000058
  .quad 0xb0035e000014, 0xa406e7428fdd, 0x480142005a16, 0xe0035e000014
  .quad 0x3000000000000, 0x0, 0x0, 0x0
  .quad 0x3, 0x0, 0x0, 0x0
  .quad 0x3, 0x0, 0x0, 0x0
  .quad 0x3, 0x0, 0x0, 0x0
  .quad 0x3, 0x0, 0x0, 0x0
  .quad 0x3, 0x0, 0x0, 0x0
  .quad 0x3, 0x0, 0x0, 0x0
  .quad 0x3, 0x0, 0x0, 0x0
  .quad 0x0, 0x3fffffffffffc, 0x4fffffffffffb, 0x0
  .quad 0x0, 0x3fffbfffffff9, 0x4fffafffffff7, 0x0
  .quad 0x0, 0x2fffffffffffd, 0x3fffffffffffc, 0x0
  .quad 0x0, 0x30003fffffffc, 0x40004fffffffb, 0x0
  .quad 0x0, 0x3fffffffffffc, 0x0, 0x0
  .quad 0x0, 0x3fffbfffffff9, 0x0, 0x0
  .quad 0x0, 0x2fffffffffffd, 0x0, 0x0
  .quad 0x0, 0x30003fffffffc, 0x0, 0x0
  .quad 0xffc7f215e1d10000, 0xffba1e66183d0000, 0xffbcc84af7db0000, 0xffe6ebfe01df0000
  .quad 0xffb3edf8cb6f0000, 0xffa0b196c8d00000, 0xffa4db0c62d40000, 0xffdf1ace75630000
  .quad 0xffcaf240038ca86c, 0xffbd87cab5fde9fd, 0xffc0251e16db9950, 0xffe8fc0c8d2ba780
  .quad 0xffb8ee67310c86ee, 0xffa6856aa20fff0b, 0xffaa94dcbfd4fa05, 0xffe23af216f3e6b1
  .quad 0xff9d36c78c7d6961, 0xff8407f128a70df7, 0xff886f0087e959a0, 0xffd5a2f8c432342c
  .quad 0x1509a8ac486a4, 0x149b0637e1331, 0xafe913fefa53, 0x16a63b805e154
  .quad 0xfd617090941b, 0xd9e4058cd5b5, 0x36a7dc85eff4, 0xf9f167342a26
  .quad 0xf446adfb74ef, 0xc03362fb61a5, 0xa0cf692a3dc8, 0x6d00d6898159
  .quad 0xf7cd3fcd503fc560, 0xf5a52fe42ea20bc0, 0xf61fa5d153bcf0d0, 0xfc943c2cac9e4d30
  .quad 0x779dac4e17e9, 0xf64ae5eb573c, 0xac85d819ca2, 0xa976b36ae507
  .quad 0x12058c4b304bdb, 0x177acbe5607962, 0x1633c7966306da, 0x5d18a4528dfe7
  .quad 0xbd115ef328f1, 0x49dfd18a9ab0, 0x5380da573d75, 0xcfacb5a7120d
  .quad 0x76cded3035c90, 0x96932dbca9b60, 0x3dbfc7a7ece30, 0xa1f581ce41a0
  .quad 0xffebfe1de0d11494, 0xffe595121cb10a3b, 0xffe7177bb692af17, 0xfffaaaa23e03cf98
  .quad 0x1db27b5daef5, 0xc141acd5a869, 0x5daeb664d390, 0x8a80ac817404
  .quad 0x2000000000000, 0x0, 0x0, 0x0
  .quad 0x2, 0x0, 0x0, 0x0
  .quad 0x2, 0x0, 0x0, 0x0
  .quad 0x2, 0x0, 0x0, 0x0
  .quad 0x2, 0x0, 0x0, 0x0
  .quad 0x2, 0x0, 0x0, 0x0
  .quad 0x2, 0x0, 0x0, 0x0
  .quad 0x2, 0x0, 0x0, 0x0
  .quad 0x0, 0x2, 0x1, 0x0
  .quad 0x0, 0x0, 0x3fffffffffffc, 0x0
  .quad 0x0, 0x0, 0x3fffbfffffff9, 0x0
  .quad 0x0, 0x0, 0x2fffffffffffd, 0x0
  .quad 0x0, 0x0, 0x30003fffffffc, 0x0
  .quad 0xffd02bebaed70000, 0xffd659b200da0000, 0xffe096f1742b0000, 0xffe2bdd4cc670000
  .quad 0xffbf65e9a7860000, 0xffc802ff38550000, 0xffd64a969cf00000, 0xffd9485bfe190000
  .quad 0xffd2ec2385936c6e, 0xffd8e9ee124606e6, 0xffe2d769cba606de, 0xffe4ee0962198cf1
  .quad 0xffc3e68332b84c42, 0xffcc23a778c4c176, 0xffd9cbdfc5d6eec7, 0xffdca8ebcb651cac
  .quad 0xffac3fcb30d5e5d1, 0xffb76d196833e78b, 0xffc969d62320a44d, 0xffcdd689a60978b2
  .quad 0x1651cfbcf57ef, 0x1569361224a52, 0xb61100f8f9b4, 0x1384969af6a82
  .quad 0xe99eb0d34f13, 0xa11d94ea913c, 0x2b4dc2132929, 0x711bf8bfc475
  .quad 0xbf447fa02467, 0x66873b346106, 0x22e6fe4896d5, 0xcfc865468f30
  .quad 0xf91105f5607b89e0, 0xfa0125470f3578a0, 0xfb942c0cc0a20020, 0xfbf4543dc83cd960
  .quad 0x57fb1c7d7102, 0x4eaabf341633, 0x2829a67967c6, 0xddc12126b98c
  .quad 0xec83cdb2ebcfc, 0xc593be411088e, 0x851218e07a1e8, 0x77784ee5a0caf
  .quad 0x6bc4c0181f9, 0x127ef27dd731, 0x85e19aec0be2, 0xc4e3bb09b92
  .quad 0x82186091a3030, 0x7c2270f24c880, 0x9cbe89fdb6da0, 0x450cf733886c0
  .quad 0xffefb83274ecb8f9, 0xfff31e6086d6f06a, 0xfff7d1a5096bf474, 0xfff89c7223050b7b
  .quad 0x379ba9f24317, 0xfdbad6a34010, 0x505e20fd5cec, 0x3be485ed844a
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x4, 0x0, 0x5, 0x0
  .quad 0xffe2b8b118630000, 0xffe2c3a2768e0000, 0xffd7577b44b00000, 0xffe6aac2b66f0000
  .quad 0xffd941b3dfc40000, 0xffd94feec02e0000, 0xffc965c8f8660000, 0xffdebfc9c0780000
  .quad 0xffe4e8f84784c91d, 0xffe4f3c8a71783b1, 0xffd9dfe869dfcf4e, 0xffe8bccd45bc4243
  .quad 0xffdca27182fa57be, 0xffdcb0535c3f0c7d, 0xffcd76de82a51c81, 0xffe1e3e4f0f1e9de
  .quad 0xffcd9b8e9cf11a4f, 0xffce0cd05e1b7fdc, 0xffb91bb19d0dbac2, 0xffd45d18aa423c82
  .quad 0x106d1ed9fe9a1, 0x163c477f84fe0, 0x137f919273592, 0x9b1afef6e24a
  .quad 0x719bae4555aa, 0x9ee3f6026f58, 0x3eaed8cc8eb6, 0x44f11f3d54c8
  .quad 0x60f6ecd676ef, 0x16755c6ca25d, 0x89140ea9741b, 0x77aa4c7a4dd1
  .quad 0xfbeca7a272a23270, 0xfbe999c4921822d0, 0xfa2ad3bfb7d6ff30, 0xfc8ac2d0c7611450
  .quad 0x9cdf42a81ded, 0x23396a7a772e, 0x8243360965b9, 0x53b5851e6aa
  .quad 0x779a930138999, 0x7750f51e1eb82, 0xbf5699a65f0dd, 0x5eb3bcff682cf
  .quad 0x371a1d8172fd, 0xf64c327caf10, 0xb63759ccc7d6, 0xf8c49f7a04a3
  .quad 0x90d389ba5f900, 0xfbb747267c340, 0x9ebacef8b9900, 0x218404302c390
  .quad 0xfff929ae62d6c10a, 0xfff93306aa481b81, 0xfff3b7e63d8e33c7, 0xfffa3b8497d98b71
  .quad 0xc8f2efe79836, 0xd2a43e5d3f56, 0xa6d33bbc3c28, 0x176b796a30b0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x6, 0x4, 0x1, 0x1
  .quad 0xffe6abd0bffe0000, 0xffe6ac264d140000, 0xffdc7d3eeae10000, 0xffe6ac264d140000
  .quad 0xffdec12a52d80000, 0xffdec199d3f90000, 0xffd092e1a5380000, 0xffdec199d3f90000
  .quad 0xffe8bdd8c5e0957c, 0xffe8be2d87143ebe, 0xffdeddafe807e189, 0xffe8be2d87143ebe
  .quad 0xffe1e53de5d03bdb, 0xffe1e5ab024dba29, 0xffd45404c181a4b1, 0xffe1e5ab024dba29
  .quad 0xffd4a2251b8c7ad8, 0xffd50f433e8a87a5, 0xffc2f88d1955993b, 0xffd50f433e8a87a5
  .quad 0xde30563ac744, 0x14aaf370a1cad, 0x1b901c22f2468, 0x14aaf370a1cad
  .quad 0xdd59002cef79, 0xf3c42f438981, 0xf57d563b21df, 0xf3c42f438981
  .quad 0x600012323d0d, 0xcf8182cdf7ff, 0x14c9c322745c, 0xcf8182cdf7ff
  .quad 0xfc897001722351b0, 0xfc9074afa7f51fd0, 0xfaf03a98d9b85c90, 0xfc9074afa7f51fd0
  .quad 0x4247a525b837, 0x30f3b354e55c, 0xa0670e789d18, 0x30f3b354e55c
  .quad 0x5eac84b0c0261, 0x5eaa3fb3339b6, 0x9ee66fc60b7b2, 0x5eaa3fb3339b6
  .quad 0xb7e38fc4450e, 0x58487399a484, 0x5af666a5f411, 0x58487399a484
  .quad 0xd8fee90581b90, 0x6ac7a67a73bb0, 0x393f0e2205510, 0x6ac7a67a73bb0
  .quad 0xfffa4cdb524cd774, 0xfffadb59df5b4d3e, 0xfff6b995692ad9e1, 0xfffadb59df5b4d3e
  .quad 0x28c9d15ca14b, 0xb74ac30dcce5, 0xf874ad523213, 0xb74ac30dcce5
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x4, 0x1, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x30003fffffffc
  .quad 0x0, 0x0, 0x0, 0x2fffffffffffd
  .quad 0x0, 0x0, 0x0, 0x3fffbfffffff9
  .quad 0x0, 0x0, 0x0, 0x3fffffffffffc
  .quad 0xffb026fb8e000000, 0xffdcd17e43000000, 0xffb026fb8e000000, 0xffe663bed7800000
  .quad 0xff92c1f562ff0000, 0xffd104fc277f0000, 0xff92c1f562ff0000, 0xffde5c7d9abf0000
  .quad 0xffb3dffb8e000005, 0xffdf2ffe43000005, 0xffb3dffb8e000005, 0xffe877fed7800005
  .quad 0xff9933f562ffffc2, 0xffd4c1fc277fffeb, 0xff9933f562ffffc2, 0xffe184fd9abffff4
  .quad 0xff723dd46df56445, 0xffc2bae992fc2801, 0xff723dd46df56445, 0xffd3a36e4f7d9b17
  .quad 0x199dd51f56441, 0xe0ed0cfc27fd, 0x199dd51f56441, 0x6270a07d9b13
  .quad 0xa0dfdff56373, 0x2724ffc27a9, 0xa0dfdff56373, 0x3e3677fd9ad9
  .quad 0xdf21bfc8f0d, 0x62f785ff4369, 0xdf21bfc8f0d, 0xf778aeffd7c6
  .quad 0xf40cc2cbb0000cd0, 0xfb01e13038000520, 0xf40cc2cbb0000cd0, 0xfc87b0d80c000380
  .quad 0x3ab7efb8e5f, 0x49e0ad7e4323, 0x3ab7efb8e5f, 0xd8ec49bed796
  .quad 0x1b649733f562f8, 0x9cc52c1fc2778, 0x1b649733f562f8, 0x6071f84fd9ab8
  .quad 0x1ddf72000025, 0xaf59d00000c, 0x1ddf72000025, 0x1b7a28800007
  .quad 0x5c3d5a0a9ddc0, 0xe61d6103d8d70, 0x5c3d5a0a9ddc0, 0xbf165282657b0
  .quad 0xffe041f31c010139, 0xfff604f886010081, 0xffe041f31c010139, 0xfffa7c79af01005a
  .quad 0xcff6d50000dc, 0x67fae4800053, 0xcff6d50000dc, 0x53fbc3400035
  .quad 0x0, 0x2000000000000, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0xffe2bc45eb700000, 0xffe2079891a90000, 0xffd66330b8f70000, 0xffe2c8dd47cf0000
  .quad 0xffd946545d6e0000, 0xffd848e0b48e0000, 0xffc80f621adb0000, 0xffd956c1649e0000
  .quad 0xffe4ec7f2cd37ac3, 0xffe43d9f8f895cbf, 0xffd8f356056118cf, 0xffe4f8f6edd36d63
  .quad 0xffdca6f023d84ce3, 0xffdbb4f36e2e0816, 0xffcc2fc600f59c87, 0xffdcb70056d15364
  .quad 0xffcda73bf72b5cf2, 0xffcbd43b533adb6b, 0xffb7322fa688a7c4, 0xffcd7b80784152e7
  .quad 0x10be33e51b542, 0x80b271084ede, 0x109f9dd9bb5cd, 0xc8b67b0032c4
  .quad 0x2f6eb730f625, 0x22acfe4d64f1, 0x7953bc57b44b, 0x27f110e19211
  .quad 0xa5050434aee4, 0xb6d3d5a62b7a, 0x879dedda297d, 0x74327d304975
  .quad 0xfbf16d484bcce0d0, 0xfbd654f86ddbc1b0, 0xfa049cde49f868d0, 0xfbf03ae4c483faa0
  .quad 0xdf31780e9c33, 0xbcc306b2f466, 0x6353db59d05e, 0x55d2995644e
  .quad 0x778315e2da0fb, 0x7bedc345a44e5, 0xc552ddca168f9, 0x772d30e7375f2
  .quad 0xea36593cbe5b, 0x7e9e959ed21, 0x7e8c19a966ff, 0xf4512db67ec2
  .quad 0x797d7c643fa30, 0x8fa72463291b0, 0x97cfa4d2b5760, 0xbbd1fa609f010
  .quad 0xfff8d0891a9cdb01, 0xfff9375f52241a13, 0xfff2c465c074c7ad, 0xfff925f2c4f12f77
  .quad 0x6fef846bcf4a, 0xcb4ece8b0fa4, 0xa4046a7f7740, 0xf5b602d781e0
  .quad 0x0, 0x0, 0x0, 0x3000000000000
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0xffe663bed7800000, 0xffe663bed7800000, 0xffe663bed7800000, 0xffe663bed7800000
  .quad 0xffde5c7d9abf0000, 0xffde5c7d9abf0000, 0xffde5c7d9abf0000, 0xffde5c7d9abf0000
  .quad 0xffe877fed7800005, 0xffe877fed7800005, 0xffe877fed7800005, 0xffe877fed7800005
  .quad 0xffe184fd9abffff4, 0xffe184fd9abffff4, 0xffe184fd9abffff4, 0xffe184fd9abffff4
  .quad 0xffd3636e6f7d9b17, 0xffd3636e6f7d9b17, 0xffd3636e6f7d9b17, 0xffd3636e6f7d9b17
  .quad 0x2270c07d9b13, 0x2270c07d9b13, 0x2270c07d9b13, 0x2270c07d9b13
  .quad 0x1e3697fd9ad9, 0x1e3697fd9ad9, 0x1e3697fd9ad9, 0x1e3697fd9ad9
  .quad 0xd778aeffd7c6, 0xd778aeffd7c6, 0xd778aeffd7c6, 0xd778aeffd7c6
  .quad 0xfc85b0d80c000380, 0xfc85b0d80c000380, 0xfc85b0d80c000380, 0xfc85b0d80c000380
  .quad 0xd8ec49bed795, 0xd8ec49bed795, 0xd8ec49bed795, 0xd8ec49bed795
  .quad 0x6071f84fd9ab8, 0x6071f84fd9ab8, 0x6071f84fd9ab8, 0x6071f84fd9ab8
  .quad 0xfb7a08800007, 0xfb7a08800007, 0xfb7a08800007, 0xfb7a08800007
  .quad 0x7f163282657b0, 0x7f163282657b0, 0x7f163282657b0, 0x7f163282657b0
  .quad 0xfffa3c79af01005a, 0xfffa3c79af01005a, 0xfffa3c79af01005a, 0xfffa3c79af01005a
  .quad 0x33fbc3400035, 0x33fbc3400035, 0x33fbc3400035, 0x33fbc3400035
  .quad 0x2000000000000, 0x2000000000000, 0x2000000000000, 0x2000000000000
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x8080010080808080, 0x8080090880808080, 0x8080010080808080, 0x8080090880808080
  .quad 0x8080010080808080, 0x8080090880808080, 0x8080010080808080, 0x8080090880808080
  .quad 0xffe663bed7800000, 0xffe663bed7800000, 0xffe663bed7800000, 0xffe663bed7800000
  .quad 0xffde5c7d9abf0000, 0xffde5c7d9abf0000, 0xffde5c7d9abf0000, 0xffde5c7d9abf0000
  .quad 0xffe877fed7800005, 0xffe877fed7800005, 0xffe877fed7800005, 0xffe877fed7800005
  .quad 0xffe184fd9abffff4, 0xffe184fd9abffff4, 0xffe184fd9abffff4, 0xffe184fd9abffff4
  .quad 0xffd3636e6f7d9b17, 0xffd3636e6f7d9b17, 0xffd3636e6f7d9b17, 0xffd3636e6f7d9b17
  .quad 0x2270c07d9b13, 0x2270c07d9b13, 0x2270c07d9b13, 0x2270c07d9b13
  .quad 0x1e3697fd9ad9, 0x1e3697fd9ad9, 0x1e3697fd9ad9, 0x1e3697fd9ad9
  .quad 0xd778aeffd7c6, 0xd778aeffd7c6, 0xd778aeffd7c6, 0xd778aeffd7c6
  .quad 0xfc85b0d80c000380, 0xfc85b0d80c000380, 0xfc85b0d80c000380, 0xfc85b0d80c000380
  .quad 0xd8ec49bed795, 0xd8ec49bed795, 0xd8ec49bed795, 0xd8ec49bed795
  .quad 0x6071f84fd9ab8, 0x6071f84fd9ab8, 0x6071f84fd9ab8, 0x6071f84fd9ab8
  .quad 0xfb7a08800007, 0xfb7a08800007, 0xfb7a08800007, 0xfb7a08800007
  .quad 0x7f163282657b0, 0x7f163282657b0, 0x7f163282657b0, 0x7f163282657b0
  .quad 0xfffa3c79af01005a, 0xfffa3c79af01005a, 0xfffa3c79af01005a, 0xfffa3c79af01005a
  .quad 0x33fbc3400035, 0x33fbc3400035, 0x33fbc3400035, 0x33fbc3400035
  .quad 0x2000000000000, 0x2000000000000, 0x2000000000000, 0x2000000000000
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffdd077ee5000000, 0xffdd077ee5000000, 0xffdd077ee5000000, 0xffdd077ee5000000
  .quad 0xffd170fcc9800000, 0xffd170fcc9800000, 0xffd170fcc9800000, 0xffd170fcc9800000
  .quad 0xffdf65fee500001a, 0xffdf65fee500001a, 0xffdf65fee500001a, 0xffdf65fee500001a
  .quad 0xffd52dfcc9800008, 0xffd52dfcc9800008, 0xffd52dfcc9800008, 0xffd52dfcc9800008
  .quad 0xffc360ddf0fc93e6, 0xffc360ddf0fc93e6, 0xffc360ddf0fc93e6, 0xffc360ddf0fc93e6
  .quad 0x11ae026fc93d2, 0x11ae026fc93d2, 0x11ae026fc93d2, 0x11ae026fc93d2
  .quad 0xa87badfc9392, 0xa87badfc9392, 0xa87badfc9392, 0xa87badfc9392
  .quad 0x1eedf9feaf37, 0x1eedf9feaf37, 0x1eedf9feaf37, 0x1eedf9feaf37
  .quad 0xfb0b20a4f7fca350, 0xfb0b20a4f7fca350, 0xfb0b20a4f7fca350, 0xfb0b20a4f7fca350
  .quad 0xddf5657eaf0d, 0xddf5657eaf0d, 0xddf5657eaf0d, 0xddf5657eaf0d
  .quad 0x9a852c1fcc95e, 0x9a852c1fcc95e, 0x9a852c1fcc95e, 0x9a852c1fcc95e
  .quad 0xe6fb31000006, 0xe6fb31000006, 0xe6fb31000006, 0xe6fb31000006
  .quad 0x7a26b1036cc50, 0x7a26b1036cc50, 0x7a26b1036cc50, 0x7a26b1036cc50
  .quad 0xfff62cff8a00366b, 0xfff62cff8a00366b, 0xfff62cff8a00366b, 0xfff62cff8a00366b
  .quad 0x9001e8803620, 0x9001e8803620, 0x9001e8803620, 0x9001e8803620
  .quad 0x2000000000000, 0x2000000000000, 0x2000000000000, 0x2000000000000
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x800ffffdffef7ff, 0x800fffffffff7ff, 0x800ffffdffef7ff, 0x800fffffffff7ff
  .quad 0x800ffffdffef7ff, 0x800fffffffff7ff, 0x800ffffdff8f7ff, 0x800fffffffcf7ff
  .quad 0x800ffffffffe001, 0x800fffffffff7ff, 0x800ffffffffe001, 0x800fffffffff7ff
  .quad 0x800ffffffffe001, 0x800fffffffff7ff, 0x800fffffffce004, 0x800fffffffcf7ff
  .quad 0x800fffffffff7ff, 0x2000f7ff, 0x800fffffffff7ff, 0x2000f7ff
  .quad 0x800fffffffff7ff, 0x2000f7ff, 0x800fffffffcf7ff, 0x2000f7ff
  .quad 0x0, 0x4, 0x1, 0x5
  .quad 0x2, 0x6, 0x3, 0x7
  .quad 0x800ffffffffd7fe, 0x800fffffffff7ff, 0x800ffffffffd7fe, 0x800fffffffff7ff
  .quad 0x800ffffffffd7fe, 0x800fffffffff7ff, 0x800fffffffcd7fb, 0x800fffffffcf7ff
  .quad 0x400000000000, 0x0, 0x400000000000, 0x0
  .quad 0x400000000000, 0x0, 0x3400000000000, 0x3000000000000
  .quad 0xb0a, 0x70605040302, 0xb0a, 0x70605040302
  .quad 0xb0a, 0x70605040302, 0xb0a, 0x70605040302
  .quad 0x2001, 0x0, 0x2001, 0x0
  .quad 0x2001, 0x0, 0x2004, 0x0
  .quad 0x80800b0a80808080, 0x8080808080808080, 0x80800b0a80808080, 0x8080808080808080
  .quad 0x80800b0a80808080, 0x8080808080808080, 0x80800b0a80808080, 0x8080808080808080
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x3, 0x3
  .quad 0x80800b0a80800b0a, 0x8080808080808080, 0x80800b0a80800b0a, 0x8080808080808080
  .quad 0x80800b0a80800b0a, 0x8080808080808080, 0x80800b0a80800b0a, 0x8080808080808080
  .quad 0x2fffffffffffd, 0x3fffffffffffc, 0x2fffffffffffd, 0x3fffffffffffc
  .quad 0x2fffffffffffd, 0x3fffffffffffc, 0x2fffffffffffd, 0x3fffffffffffc
  .quad 0x30003fffffffc, 0x3fffffffffffc, 0x30003fffffffc, 0x3fffffffffffc
  .quad 0x30003fffffffc, 0x3fffffffffffc, 0x30003fffffffc, 0x3fffffffffffc
  .quad 0x4fffafffffff7, 0x4fffffffffffb, 0x4fffafffffff7, 0x4fffffffffffb
  .quad 0x4fffafffffff7, 0x4fffffffffffb, 0x4fffafffffff7, 0x4fffffffffffb
  .quad 0x3fffbfffffff9, 0x3fffffffffffc, 0x3fffbfffffff9, 0x3fffffffffffc
  .quad 0x3fffbfffffff9, 0x3fffffffffffc, 0x3fffbfffffff9, 0x3fffffffffffc
  .quad 0x3fffffffffffc, 0x4fffffffffffb, 0x3fffffffffffc, 0x4fffffffffffb
  .quad 0x3fffffffffffc, 0x4fffffffffffb, 0x3fffffffffffc, 0x4fffffffffffb
  .quad 0xff80000000000000, 0xff00000000000000, 0xff80000000000000, 0xff00000000000000
  .quad 0xff80000000000000, 0xff00000000000000, 0xff80000000000000, 0xff00000000000000
  .quad 0xffc0000000000000, 0xff40000000000000, 0xffc0000000000000, 0xff40000000000000
  .quad 0xffc0000000000000, 0xff40000000000000, 0xffc0000000000000, 0xff40000000000000
  .quad 0xc0000000000000, 0xff40000000000000, 0xc0000000000000, 0xff40000000000000
  .quad 0xc0000000000000, 0xff40000000000000, 0xc0000000000000, 0xff40000000000000
  .quad 0x40004fffffffb, 0x4fffffffffffb, 0x40004fffffffb, 0x4fffffffffffb
  .quad 0x40004fffffffb, 0x4fffffffffffb, 0x40004fffffffb, 0x4fffffffffffb
  .quad 0xff80000000000000, 0x0, 0xff80000000000000, 0x0
  .quad 0xff80000000000000, 0x0, 0xff80000000000000, 0x0
  .quad 0xc000c000bf, 0xfc0000001bf, 0xc000c000bf, 0xfc0000001bf
  .quad 0xc000c000bf, 0xfc0000001bf, 0xc000c000bf, 0xfc0000001bf
  .quad 0xff3feefffeff, 0xffc00000013f, 0xff3feefffeff, 0xffc00000013f
  .quad 0xff3feefffeff, 0xffc00000013f, 0xff3feefffeff, 0xffc00000013f
  .quad 0xf0bfff40003f, 0xffc00000013f, 0xf0bfff40003f, 0xffc00000013f
  .quad 0xf0bfff40003f, 0xffc00000013f, 0xf0bfff40003f, 0xffc00000013f
  .quad 0x0, 0x100000000, 0x0, 0x100000000
  .quad 0x0, 0x100000000, 0x0, 0x100000000
  .quad 0xfe000ffffebff, 0xffc0010000c00, 0xfe000ffffebff, 0xffc0010000c00
  .quad 0xfe000ffffebff, 0xffc0010000c00, 0xfe000ffffebff, 0xffc0010000c00
  .quad 0x0, 0x20000000, 0x0, 0x20000000
  .quad 0x0, 0x20000000, 0x0, 0x20000000
  .quad 0x400000000000, 0x0, 0x400000000000, 0x0
  .quad 0x400000000000, 0x0, 0x400000000000, 0x0
  .quad 0x0, 0x0, 0x2, 0x2
  .quad 0x1, 0x1, 0x0, 0x0
  .quad 0xe0c000c000bf, 0xfc0000001bf, 0xc000c000bf, 0xfc0000001bf
  .quad 0xc000c000bf, 0xfc0000001bf, 0xc000c000bf, 0xfc0000001bf
  .quad 0xdf3fcefffeff, 0xdfc00000013f, 0xff3feefffeff, 0xffc00000013f
  .quad 0xff3feefffeff, 0xffc00000013f, 0xff3feefffeff, 0xffc00000013f
  .quad 0xb0bfff40003f, 0xdfc00000013f, 0xf0bfff40003f, 0xffc00000013f
  .quad 0xf0bfff40003f, 0xffc00000013f, 0xf0bfff40003f, 0xffc00000013f
  .quad 0xde002ffffebfd, 0xdfc0010000bf0, 0xfe000ffffebff, 0xffc0010000c00
  .quad 0xfe000ffffebff, 0xffc0010000c00, 0xfe000ffffebff, 0xffc0010000c00
  .quad 0x2, 0x2, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x2400000000000, 0x2000000000000, 0x400000000000, 0x0
  .quad 0x400000000000, 0x0, 0x400000000000, 0x0
  .quad 0xc000c000bf, 0xfc0000001bf, 0xc000c000bf, 0xfc0000001bf
  .quad 0xc000c000bf, 0xfc0000001bf, 0xd0c000c000bf, 0xfc0000001bf
  .quad 0xff3feefffeff, 0xffc00000013f, 0xff3feefffeff, 0xffc00000013f
  .quad 0xff3feefffeff, 0xffc00000013f, 0xcf3fbefffeff, 0xcfc00000013f
  .quad 0xf0bfff40003f, 0xffc00000013f, 0xf0bfff40003f, 0xffc00000013f
  .quad 0xf0bfff40003f, 0xffc00000013f, 0x90bfff40003f, 0xcfc00000013f
  .quad 0xfe000ffffebff, 0xffc0010000c00, 0xfe000ffffebff, 0xffc0010000c00
  .quad 0xfe000ffffebff, 0xffc0010000c00, 0xce003ffffebfc, 0xcfc0010000bf0
  .quad 0x0, 0x2, 0x4, 0x6
  .quad 0x1, 0x3, 0x5, 0x7
  .quad 0x800ffffdffef7ff, 0x800fffffffff7ff, 0x800ffffdffaf7ff, 0x800fffffffdf7ff
  .quad 0x800ffffdff6f7ff, 0x800fffffffbf7ff, 0x800ffffdffef7ff, 0x800fffffffff7ff
  .quad 0x800ffffffffe001, 0x800fffffffff7ff, 0x800fffffffde003, 0x800fffffffdf7ff
  .quad 0x800fffffffbe005, 0x800fffffffbf7ff, 0x800ffffffffe001, 0x800fffffffff7ff
  .quad 0x800fffffffff7ff, 0x2000f7ff, 0x800fffffffdf7ff, 0x2000f7ff
  .quad 0x800fffffffbf7ff, 0x2000f7ff, 0x800fffffffff7ff, 0x2000f7ff
  .quad 0x800ffffffffd7fe, 0x800fffffffff7ff, 0x800fffffffdd7fc, 0x800fffffffdf7ff
  .quad 0x800fffffffbd7fa, 0x800fffffffbf7ff, 0x800ffffffffd7fe, 0x800fffffffff7ff
  .quad 0x400000000000, 0x0, 0x2400000000000, 0x2000000000000
  .quad 0x4400000000000, 0x4000000000000, 0x400000000000, 0x0
  .quad 0x2001, 0x0, 0x2003, 0x0
  .quad 0x2005, 0x0, 0x2001, 0x0
  .quad 0x0, 0x0, 0x2, 0x2
  .quad 0x4, 0x4, 0x0, 0x0
  .quad 0xe0c000c000bf, 0xfc0000001bf, 0xc000c000bf, 0xfc0000001bf
  .quad 0xc000c000bf, 0xfc0000001bf, 0xc0c000c000bf, 0xfc0000001bf
  .quad 0xdf3fcefffeff, 0xdfc00000013f, 0xff3feefffeff, 0xffc00000013f
  .quad 0xff3feefffeff, 0xffc00000013f, 0xbf3faefffeff, 0xbfc00000013f
  .quad 0xb0bfff40003f, 0xdfc00000013f, 0xf0bfff40003f, 0xffc00000013f
  .quad 0xf0bfff40003f, 0xffc00000013f, 0x70bfff40003f, 0xbfc00000013f
  .quad 0xde002ffffebfd, 0xdfc0010000bf0, 0xfe000ffffebff, 0xffc0010000c00
  .quad 0xfe000ffffebff, 0xffc0010000c00, 0xbe004ffffebfb, 0xbfc0010000bf0
  .quad 0x2, 0x2, 0x0, 0x0
  .quad 0x0, 0x0, 0x4, 0x4
  .quad 0x2400000000000, 0x2000000000000, 0x400000000000, 0x0
  .quad 0x400000000000, 0x0, 0x4400000000000, 0x4000000000000
  .quad 0xc000c000bf, 0xfc0000001bf, 0xe0c000c000bf, 0xfc0000001bf
  .quad 0xc0c000c000bf, 0xfc0000001bf, 0xc000c000bf, 0xfc0000001bf
  .quad 0xff3feefffeff, 0xffc00000013f, 0xdf3fcefffeff, 0xdfc00000013f
  .quad 0xbf3faefffeff, 0xbfc00000013f, 0xff3feefffeff, 0xffc00000013f
  .quad 0xf0bfff40003f, 0xffc00000013f, 0xb0bfff40003f, 0xdfc00000013f
  .quad 0x70bfff40003f, 0xbfc00000013f, 0xf0bfff40003f, 0xffc00000013f
  .quad 0xfe000ffffebff, 0xffc0010000c00, 0xde002ffffebfd, 0xdfc0010000bf0
  .quad 0xbe004ffffebfb, 0xbfc0010000bf0, 0xfe000ffffebff, 0xffc0010000c00
  .quad 0xffffffffffff000, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0xffffffffffff000, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0xffffffffffff000, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0x17ffffffffffe000, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0x17ffffffffffe000, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0x7fffffffffff80, 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0
  .quad 0x17ffffffffffe000, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0x3fffffffffff80, 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0
  .quad 0x1fffffffffffd000, 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00
  .quad 0x3fffffffffff80, 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0
  .quad 0x1fffffffffffd000, 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00
  .quad 0x7fffffffffff80, 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0
  .quad 0x0, 0xfffffffffffe, 0xfffffffffffe, 0x0
  .quad 0x0, 0x1fffffffffffe, 0x1fffffffffffe, 0x0
  .quad 0x7ffffffffffc, 0xfffffffffff9, 0x7ffffffffffc, 0x7ffffffffffc
  .quad 0x17fffffffffff, 0x27ffffffffffe, 0x17fffffffffff, 0x17fffffffffff
  .quad 0x4fffffffffffd, 0x7fffffffffffb, 0x4fffffffffffd, 0x4fffffffffffd
  .quad 0x17ffffffffffb, 0x27ffffffffff8, 0x17ffffffffffb, 0x17ffffffffffb
  .quad 0x1fffffffffffd, 0x2fffffffffffb, 0x1fffffffffffd, 0x1fffffffffffd
  .quad 0x7ffffffffffe, 0xfffffffffffd, 0x7ffffffffffe, 0x7ffffffffffe
  .quad 0x2fffffffffffd, 0x4fffffffffffb, 0x2fffffffffffd, 0x2fffffffffffd
  .quad 0x7ffffffffffd, 0xfffffffffffb, 0x7ffffffffffd, 0x7ffffffffffd
  .quad 0x7fffffffffff, 0xfffffffffffe, 0x7fffffffffff, 0x7fffffffffff
  .quad 0x3ffffffffffff, 0x6fffffffffffe, 0x3ffffffffffff, 0x3ffffffffffff
  .quad 0xfffffffffffffffc, 0x7ffffffffff8, 0xfffffffffff9, 0xfffffffffffffffc
  .quad 0x1000000000000, 0x27fffffffffff, 0x27ffffffffffe, 0x1000000000000
  .quad 0x3fffffffffffe, 0x9fffffffffffb, 0x7fffffffffffb, 0x3fffffffffffe
  .quad 0xfffffffffffc, 0x27ffffffffff6, 0x27ffffffffff8, 0xfffffffffffc
  .quad 0xfffffffffffe, 0x2fffffffffffb, 0x2fffffffffffb, 0xfffffffffffe
  .quad 0xffffffffffffffff, 0x7ffffffffffd, 0xfffffffffffd, 0xffffffffffffffff
  .quad 0x1fffffffffffe, 0x4fffffffffffb, 0x4fffffffffffb, 0x1fffffffffffe
  .quad 0xfffffffffffffffe, 0x7ffffffffffb, 0xfffffffffffb, 0xfffffffffffffffe
  .quad 0x0, 0x7fffffffffff, 0xfffffffffffe, 0x0
  .quad 0x4000000000000, 0x7ffffffffffff, 0x6fffffffffffe, 0x4000000000000
  .quad 0xfffffffffffffffc, 0xfffffffffffffffc, 0xfffffffffffffffa, 0xfffffffffffffffc
  .quad 0x1000000000000, 0x1000000000000, 0x1800000000000, 0x1000000000000
  .quad 0x3fffffffffffe, 0x3fffffffffffe, 0x6fffffffffffd, 0x3fffffffffffe
  .quad 0xfffffffffffc, 0xfffffffffffc, 0x17ffffffffff9, 0xfffffffffffc
  .quad 0xfffffffffffe, 0xfffffffffffe, 0x1fffffffffffd, 0xfffffffffffe
  .quad 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffe, 0xffffffffffffffff
  .quad 0x1fffffffffffe, 0x1fffffffffffe, 0x2fffffffffffd, 0x1fffffffffffe
  .quad 0xfffffffffffffffe, 0xfffffffffffffffe, 0xfffffffffffffffd, 0xfffffffffffffffe
  .quad 0x4000000000000, 0x4000000000000, 0x6000000000000, 0x4000000000000
  .quad 0x1fafffffffffe00, 0x1fafffffffffe00, 0x1fffffffffffe00, 0x3ff8ffffffffc000
  .quad 0x1fbfffffffffe00, 0x1fbfffffffffe00, 0x1fffffffffffe00, 0x3ff9ffffffffc000
  .quad 0x1fcfffffffffe00, 0x1fcfffffffffe00, 0x1fffffffffffe00, 0x3ffaffffffffc000
  .quad 0x1fdfffffffffe00, 0x1fdfffffffffe00, 0x1fffffffffffe00, 0x3ffbffffffffc000
  .quad 0xfe7ffffffffe00, 0xfe7ffffffffe00, 0xfffffffffffe00, 0x1ffd7fffffffc000
  .quad 0xff7ffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00, 0x1ffe7fffffffc000
  .quad 0x800000000000, 0x800000000000, 0x0, 0x1800000000000
  .quad 0x1800000000000, 0x1800000000000, 0x0, 0x2800000000000
  .quad 0x5000000000000, 0x5000000000000, 0x0, 0x7000000000000
  .quad 0x2000000000000, 0x2000000000000, 0x0, 0x4000000000000
  .quad 0x3000000000000, 0x3000000000000, 0x0, 0x5000000000000
  .quad 0x4000000000000, 0x4000000000000, 0x0, 0x6000000000000
  .quad 0x1fafffffffffe00, 0x1ffeffffffffe000, 0x1fffffffffffe00, 0x1fafffffffffe00
  .quad 0x1fbfffffffffe00, 0x1ffeffffffffe000, 0x1fffffffffffe00, 0x1fbfffffffffe00
  .quad 0x1fcfffffffffe00, 0x1ffeffffffffe000, 0x1fffffffffffe00, 0x1fcfffffffffe00
  .quad 0x2f97ffffffffc00, 0x2ffe7fffffffc000, 0x2fffffffffffc00, 0x2f97ffffffffc00
  .quad 0x2fa7ffffffffc00, 0x2ffe7fffffffc000, 0x2fffffffffffc00, 0x2fa7ffffffffc00
  .quad 0xfeffffffffff0, 0xfff7ffffffff00, 0xffffffffffff0, 0xfeffffffffff0
  .quad 0x2fc7ffffffffc00, 0x2ffe7fffffffc000, 0x2fffffffffffc00, 0x2fc7ffffffffc00
  .quad 0x7f3fffffffff0, 0x7ffbffffffff00, 0x7fffffffffff0, 0x7f3fffffffff0
  .quad 0x3f8fffffffffa00, 0x3ffdffffffffa000, 0x3fffffffffffa00, 0x3f8fffffffffa00
  .quad 0x7fbfffffffff0, 0x7ffbffffffff00, 0x7fffffffffff0, 0x7fbfffffffff0
  .quad 0x3f9fffffffffa00, 0x3ffdffffffffa000, 0x3fffffffffffa00, 0x3f9fffffffffa00
  .quad 0xfeffffffffff0, 0xfff7ffffffff00, 0xffffffffffff0, 0xfeffffffffff0
  .quad 0x1fafffffffffe00, 0x1fafffffffffe00, 0x1fffffffffffe00, 0x3ff8ffffffffc000
  .quad 0x1fbfffffffffe00, 0x1fbfffffffffe00, 0x1fffffffffffe00, 0x3ff9ffffffffc000
  .quad 0x1fcfffffffffe00, 0x1fcfffffffffe00, 0x1fffffffffffe00, 0x3ffaffffffffc000
  .quad 0x2f97ffffffffc00, 0x2f97ffffffffc00, 0x2fffffffffffc00, 0x5ff67fffffff8000
  .quad 0x2fa7ffffffffc00, 0x2fa7ffffffffc00, 0x2fffffffffffc00, 0x5ff77fffffff8000
  .quad 0xfeffffffffff0, 0xfeffffffffff0, 0xffffffffffff0, 0x1ffdffffffffe00
  .quad 0x2fc7ffffffffc00, 0x2fc7ffffffffc00, 0x2fffffffffffc00, 0x5ff97fffffff8000
  .quad 0x7f3fffffffff0, 0x7f3fffffffff0, 0x7fffffffffff0, 0xffebfffffffe00
  .quad 0x3f8fffffffffa00, 0x3f8fffffffffa00, 0x3fffffffffffa00, 0x7ff4ffffffff4000
  .quad 0x7fbfffffffff0, 0x7fbfffffffff0, 0x7fffffffffff0, 0xfff3fffffffe00
  .quad 0x3f9fffffffffa00, 0x3f9fffffffffa00, 0x3fffffffffffa00, 0x7ff5ffffffff4000
  .quad 0xfeffffffffff0, 0xfeffffffffff0, 0xffffffffffff0, 0x1ffdffffffffe00
  .quad 0x800000000000, 0x800000000000, 0x0, 0x800000000000
  .quad 0x1800000000000, 0x800000000000, 0x0, 0x1800000000000
  .quad 0x5000000000000, 0x1000000000000, 0x0, 0x5000000000000
  .quad 0x2000000000000, 0x1000000000000, 0x0, 0x2000000000000
  .quad 0x3000000000000, 0x1000000000000, 0x0, 0x3000000000000
  .quad 0x4000000000000, 0x1000000000000, 0x0, 0x4000000000000
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0
  .quad 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0
  .quad 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00
  .quad 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0
  .quad 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00
  .quad 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0
  .quad 0x17ffffffffffd, 0x0, 0x17ffffffffffd, 0x0
  .quad 0x17ffffffffffd, 0x0, 0x17ffffffffffd, 0x0
  .quad 0x17ffffffffffd, 0x0, 0x17ffffffffffd, 0x0
  .quad 0x17ffffffffffd, 0x0, 0x2fffffffffffd, 0x0
  .quad 0x2fffffffffffd, 0x0, 0x2fffffffffffd, 0x0
  .quad 0x2fffffffffffd, 0x0, 0x2fffffffffffd, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x1, 0x1, 0x1, 0x1
  .quad 0x7ffffffffffd, 0x0, 0x7ffffffffffd, 0x0
  .quad 0x7ffffffffffd, 0x0, 0x7ffffffffffd, 0x0
  .quad 0x7ffffffffffd, 0x0, 0x7ffffffffffd, 0x0
  .quad 0x7ffffffffffd, 0x0, 0xfffffffffffd, 0x0
  .quad 0xfffffffffffd, 0x0, 0xfffffffffffd, 0x0
  .quad 0xfffffffffffd, 0x0, 0xfffffffffffd, 0x0
  .quad 0x0, 0xfffffffffffe, 0x0, 0xfffffffffffe
  .quad 0x0, 0xfffffffffffe, 0x0, 0x1fffffffffffe
  .quad 0x0, 0x1fffffffffffe, 0x0, 0x1fffffffffffe
  .quad 0x0, 0x1fffffffffffe, 0x0, 0x1fffffffffffe
  .quad 0x0, 0xfffffffffffe, 0x0, 0xfffffffffffe
  .quad 0x0, 0xfffffffffffe, 0x0, 0xfffffffffffe
  .quad 0x1000000000000, 0x0, 0x1000000000000, 0x0
  .quad 0x1000000000000, 0x0, 0x1000000000000, 0x0
  .quad 0x2000000000000, 0x0, 0x2000000000000, 0x0
  .quad 0x2000000000000, 0x0, 0x2000000000000, 0x0
  .quad 0x2f, 0x2f, 0x2f, 0x2f
  .quad 0x2f, 0x2f, 0x30, 0x30
  .quad 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff
  .quad 0x7fffffffffff, 0x7fffffffffff, 0xffffffffffff, 0xffffffffffff
  .quad 0x1000000000000, 0x0, 0x1000000000000, 0x0
  .quad 0x1000000000000, 0x0, 0x2000000000000, 0x0
  .quad 0x2, 0x1, 0x2, 0x1
  .quad 0x2, 0x1, 0x2, 0x1
  .quad 0x0, 0x7ffffffffffd, 0x0, 0x7ffffffffffd
  .quad 0x0, 0x7ffffffffffd, 0x0, 0xfffffffffffd
  .quad 0x0, 0xfffffffffffd, 0x0, 0xfffffffffffd
  .quad 0x0, 0xfffffffffffd, 0x0, 0xfffffffffffd
  .quad 0x0, 0x7ffffffffffd, 0x0, 0x7ffffffffffd
  .quad 0x0, 0x7ffffffffffd, 0x0, 0x7ffffffffffd
  .quad 0x0, 0x1000000000000, 0x0, 0x1000000000000
  .quad 0x0, 0x1000000000000, 0x0, 0x1000000000000
  .quad 0x0, 0x2000000000000, 0x0, 0x2000000000000
  .quad 0x0, 0x2000000000000, 0x0, 0x2000000000000
  .quad 0x0, 0x1000000000000, 0x0, 0x1000000000000
  .quad 0x0, 0x1000000000000, 0x0, 0x2000000000000
  .quad 0x0, 0x7ffffffffffb, 0x0, 0x7ffffffffffb
  .quad 0x0, 0x7ffffffffffb, 0x0, 0x7ffffffffffb
  .quad 0x0, 0xfffffffffffb, 0x0, 0xfffffffffffb
  .quad 0x0, 0xfffffffffff6, 0x0, 0xfffffffffff6
  .quad 0x0, 0x7ffffffffffb, 0x0, 0xfffffffffffb
  .quad 0x0, 0xfffffffffffb, 0x0, 0xfffffffffff6
  .quad 0x5, 0x5, 0x4, 0x4
  .quad 0x4, 0x4, 0x4, 0x4
  .quad 0x1, 0x0, 0xd, 0xc
  .quad 0x3, 0x2, 0xf, 0xe
  .quad 0x1, 0x0, 0xd, 0xc
  .quad 0x3, 0x2, 0x0, 0x0
  .quad 0x3, 0x2, 0x9, 0x8
  .quad 0x5, 0x4, 0xb, 0xa
  .quad 0x5, 0x4, 0x9, 0x8
  .quad 0x7, 0x6, 0xb, 0xa
  .quad 0x5, 0x4, 0x9, 0x8
  .quad 0x7, 0x6, 0x0, 0x0
  .quad 0x2000000000000, 0x0, 0x2000000000000, 0x0
  .quad 0x2000000000000, 0x0, 0x4000000000000, 0x0
  .quad 0x4000000000000, 0x0, 0x4000000000000, 0x0
  .quad 0x4000000000000, 0x0, 0x4000000000000, 0x0
  .quad 0x10007fffffffdfff, 0x10007fffffffdfff, 0x10007fffffffdfff, 0x2000ffffffffdfff
  .quad 0x0, 0x6, 0x1, 0x7
  .quad 0x2, 0x4, 0x3, 0x5
  .quad 0x5, 0x4, 0x5, 0x4
  .quad 0x2, 0x5, 0x3, 0x0
  .quad 0x5, 0x6, 0x5, 0x6
  .quad 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0xffffffffffff
  .quad 0x1fffffffffffc000, 0x1fffffffffffc000, 0x1fffffffffffc000, 0x3fffffffffffc000
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0x1fffffffffffe
  .quad 0x17ffffffffffd, 0x17ffffffffffd, 0x17ffffffffffd, 0x2fffffffffffd
  .quad 0x2fffffffffffa000, 0x2fffffffffffa000, 0x2fffffffffffa000, 0x5fffffffffffa000
  .quad 0xfffffffffffe000, 0xfffffffffffe000, 0xfffffffffffe000, 0x1fffffffffffe000
  .quad 0x5ffffffd5ffffffa, 0x5ffffffd5ffffffa, 0x5ffffffd5ffffffa, 0x5ffffffd5ffffffa
  .quad 0x5ffffffd5ffffffd, 0x5ffffffd5ffffffd, 0x5ffffffd5ffffffd, 0x5ffffffd5ffffffd
  .quad 0x39, 0x0, 0x0, 0x0
  .quad 0x3ffffffffffffff, 0x3ffffffffffffff, 0x3ffffffffffffff, 0x3ffffffffffffff
  .quad 0x1fffffff, 0x1fffffff, 0x1fffffff, 0x1fffffff
  .quad 0xafffffffffffffcb, 0x5fffdffbbffdffd6, 0x57ffdffbbffdffda, 0x4fffdffbbffdffde
  .quad 0xa7fffffbbffdffd4, 0x97fffffbbffdffd7, 0x87fffffbbffdffd9, 0x77fffffbbffdffdb
  .quad 0x4400200000000000, 0x4400200000000000, 0x4400200000000000, 0x4400200000000000
  .quad 0x13fffffffffffff8, 0x13fffffffffffffb, 0x13fffffffffffffb, 0x13fffffffffffffb
  .quad 0x13fffffffffffffb, 0x13fffffffffffffb, 0x13fffffffffffffb, 0x13fffffffffffffb
  .quad 0xffffffffffffffb, 0x0, 0x0, 0x0
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0xffffffffffffffa, 0xffffffffffffffc, 0xffffffffffffffc, 0xffffffffffffffc
  .quad 0xffffffffffffffc, 0xffffffffffffffc, 0xffffffffffffffc, 0xffffffffffffffc
  .quad 0x7fffffffffffffe, 0x7fffffffffffffe, 0x7fffffffffffffe, 0x7fffffffffffffe
  .quad 0x7fffffffffffffe, 0x7fffffffffffffe, 0x7fffffffffffffe, 0x7fffffffffffffe
  .quad 0x7fffffffffffffe, 0x7fffffffffffffe, 0x7fffffffffffffe, 0x7fffffffffffffe
  .quad 0x3fffffffffffffe, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x8fffffffffffffdb, 0x3fffdffbbffdffde, 0x37ffdffbbffdffe2, 0x2fffdffbbffdffe6
  .quad 0x87fffffbbffdffdc, 0x77fffffbbffdffdf, 0x67fffffbbffdffe1, 0x57fffffbbffdffe3
  .quad 0x1bfffffffffffff4, 0x1bfffffffffffff9, 0x1bfffffffffffff9, 0x1bfffffffffffff9
  .quad 0x1bfffffffffffff9, 0x1bfffffffffffff9, 0x1bfffffffffffff9, 0x1bfffffffffffff9
  .quad 0x8081848505040100, 0x8283868707060302, 0x8081848505040100, 0x8283868707060302
  .quad 0x80090807800a0908, 0x8004030280050403, 0x8007060580080706, 0x8002010080030201
  .quad 0x400000006, 0x400000006, 0x2, 0x2
  .quad 0x1f0000001f, 0x1f0000001f, 0x1f0000001f, 0x1f0000001f
  .quad 0xf0000000f, 0xf0000000f, 0xf0000000f, 0xf0000000f
  .quad 0x8000000180000001, 0x8000000180000001, 0x8000000180000001, 0x8000000180000001
  .quad 0x3ffffffffffffff, 0x3ffffffffffffff, 0x3ffffffffffffff, 0x3ffffffffffffff
  .quad 0x3ffffbfffffffff, 0x3ffffbfffffffff, 0x3ffffbfffffffff, 0x3ffffbfffffffff
  .quad 0x1ffffffffffffff, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x4000000000, 0x4000000000, 0x4000000000, 0x4000000000
  .quad 0x3ffffffffffffff, 0x3ffffffffffffff, 0x3ffffffffffffff, 0x3ffffffffffffff
  .quad 0x3ffffdfffffffff, 0x3ffffdfffffffff, 0x3ffffdfffffffff, 0x3ffffdfffffffff
  .quad 0x1ffffffffffffff, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x2000000000, 0x2000000000, 0x2000000000, 0x2000000000
  .quad 0x1000000010, 0x1000000010, 0x1000000010, 0x1000000010
  .quad 0xff64fff700000000, 0xff64fff700000000, 0xff64fff700000000, 0xff64fff700000000
  .quad 0xff29ffe9ffff0000, 0xff29ffe9ffff0000, 0xff29ffe9ffff0000, 0xff29ffe9ffff0000
  .quad 0xff6afff700000025, 0xff6afff700000025, 0xff6afff700000025, 0xff6afff700000025
  .quad 0xff34ffe9ffffffa8, 0xff34ffe9ffffffa8, 0xff34ffe9ffffffa8, 0xff34ffe9ffffffa8
  .quad 0xfee9ff9cffea025e, 0xfee9ff9cffea025e, 0xfee9ff9cffea025e, 0xfee9ff9cffea025e
  .quad 0x1ffaeffea023f, 0x1ffaeffea023f, 0x1ffaeffea023f, 0x1ffaeffea023f
  .quad 0xffccffea00c4, 0xffccffea00c4, 0xffccffea00c4, 0xffccffea00c4
  .quad 0xffe0fff801d2, 0xffe0fff801d2, 0xffe0fff801d2, 0xffe0fff801d2
  .quad 0xe870050000001700, 0xe870050000001700, 0xe870050000001700, 0xe870050000001700
  .quad 0xff74fff700a0, 0xff74fff700a0, 0xff74fff700a0, 0xff74fff700a0
  .quad 0x38ff32ffe9ffca, 0x38ff32ffe9ffca, 0x38ff32ffe9ffca, 0x38ff32ffe9ffca
  .quad 0xffc900000040, 0xffc900000040, 0xffc900000040, 0xffc900000040
  .quad 0x87001601a00, 0x87001601a00, 0x87001601a00, 0x87001601a00
  .quad 0xffbbfff20001024c, 0xffbbfff20001024c, 0xffbbfff20001024c, 0xffbbfff20001024c
  .quad 0xfff800000175, 0xfff800000175, 0xfff800000175, 0xfff800000175
  .quad 0xffc7fffd00000000, 0xffc7fffd00000000, 0xffc7fffd00000000, 0xffc7fffd00000000
  .quad 0xffb3fff8ffff0000, 0xffb3fff8ffff0000, 0xffb3fff8ffff0000, 0xffb3fff8ffff0000
  .quad 0xffcafffd0000001d, 0xffcafffd0000001d, 0xffcafffd0000001d, 0xffcafffd0000001d
  .quad 0xffb8fff8fffffff9, 0xffb8fff8fffffff9, 0xffb8fff8fffffff9, 0xffb8fff8fffffff9
  .quad 0xff9dffd2fff900bc, 0xff9dffd2fff900bc, 0xff9dffd2fff900bc, 0xff9dffd2fff900bc
  .quad 0x1ffd8fff900a5, 0x1ffd8fff900a5, 0x1ffd8fff900a5, 0x1ffd8fff900a5
  .quad 0xfff4fff90030, 0xfff4fff90030, 0xfff4fff90030, 0xfff4fff90030
  .quad 0xffecfffe007c, 0xffecfffe007c, 0xffecfffe007c, 0xffecfffe007c
  .quad 0xf7d00170000006b0, 0xf7d00170000006b0, 0xf7d00170000006b0, 0xf7d00170000006b0
  .quad 0xffe0fffd0025, 0xffe0fffd0025, 0xffe0fffd0025, 0xffe0fffd0025
  .quad 0x11ffb6fff8ffd8, 0x11ffb6fff8ffd8, 0x11ffb6fff8ffd8, 0x11ffb6fff8ffd8
  .quad 0xfff300000010, 0xfff300000010, 0xfff300000010, 0xfff300000010
  .quad 0x39000700830, 0x39000700830, 0x39000700830, 0x39000700830
  .quad 0xffeafffe000100bd, 0xffeafffe000100bd, 0xffeafffe000100bd, 0xffeafffe000100bd
  .quad 0x100000058, 0x100000058, 0x100000058, 0x100000058
  .quad 0xfed2ffee00000000, 0xfed2ffee00000000, 0xfed2ffee00000000, 0xfed2ffee00000000
  .quad 0xfe5cffd3ffff0000, 0xfe5cffd3ffff0000, 0xfe5cffd3ffff0000, 0xfe5cffd3ffff0000
  .quad 0xfedcffee00000045, 0xfedcffee00000045, 0xfedcffee00000045, 0xfedcffee00000045
  .quad 0xfe70ffd3ffffff4a, 0xfe70ffd3ffffff4a, 0xfe70ffd3ffffff4a, 0xfe70ffd3ffffff4a
  .quad 0xfddfff40ffd404ad, 0xfddfff40ffd404ad, 0xfddfff40ffd404ad, 0xfddfff40ffd404ad
  .quad 0x1ff64ffd40473, 0x1ff64ffd40473, 0x1ff64ffd40473, 0x1ff64ffd40473
  .quad 0xff99ffd40187, 0xff99ffd40187, 0xff99ffd40187, 0xff99ffd40187
  .quad 0xffc8ffef03a0, 0xffc8ffef03a0, 0xffc8ffef03a0, 0xffc8ffef03a0
  .quad 0xd1b009e000002d80, 0xd1b009e000002d80, 0xd1b009e000002d80, 0xd1b009e000002d80
  .quad 0xfee8ffee0142, 0xfee8ffee0142, 0xfee8ffee0142, 0xfee8ffee0142
  .quad 0x70fe6effd3ff9c, 0x70fe6effd3ff9c, 0x70fe6effd3ff9c, 0x70fe6effd3ff9c
  .quad 0xff930000007f, 0xff930000007f, 0xff930000007f, 0xff930000007f
  .quad 0x107002c03350, 0x107002c03350, 0x107002c03350, 0x107002c03350
  .quad 0xff77ffe600010486, 0xff77ffe600010486, 0xff77ffe600010486, 0xff77ffe600010486
  .quad 0xfff0000002ed, 0xfff0000002ed, 0xfff0000002ed, 0xfff0000002ed
  .quad 0x0, 0x0, 0x1, 0x1
  .quad 0x0, 0x1, 0x0, 0x0
  .quad 0x28, 0x2a, 0x2c, 0x2e
  .quad 0xffffffffffffffff, 0x0, 0xffffffffffffffff, 0xffffffffffffffff
  .quad 0x29, 0x2b, 0x2d, 0x2f
  .quad 0x0, 0xffffffffffffffff, 0x0, 0x0
  .quad 0x0, 0x4, 0x2, 0x6
  .quad 0x0, 0x1, 0x4, 0x5
  .quad 0x1, 0x5, 0x3, 0x7
  .quad 0x2, 0x3, 0x6, 0x7
  .quad 0x0, 0x1, 0x0, 0x1
  .quad 0xecec196accc52974, 0x581a0db248b0a77a, 0xc7634d81f4372ddf, 0xffffffffffffffff
  .quad 0xc7634d81f4372ddf, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff
  .quad 0xecec196accc5296d, 0x581a0dac48b0a77a, 0xc7634d81f4372ddf, 0xffffffffffffffe1
  .quad 0xc7634d81f4372ddf, 0xffffffffffffffe1, 0xffffffe1ffffffff, 0xffffffffffffffff
  .quad 0x1, 0x5, 0x9, 0xd
  .quad 0x0, 0xffffffffffffffff, 0x0, 0xffffffffffffffff
  .quad 0xfe00ffbffffffffe, 0xfe80ff7efffffffe, 0xff00ff7fffffffff, 0xff80ff7fffffffff
  .quad 0xfe80ff7fffffffff, 0xff00ff7fffffffff, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xff00000000000000, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe80000000000000, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfe00ffc0fffffffb, 0xfe80ff7bfffffffb, 0xff00ff7fffffffff, 0xff80ff7fffffffff
  .quad 0xfe80ff7fffffffff, 0xff00ff7fffffffff, 0xff80ff7fffffffff, 0x1ff7fffffffff
  .quad 0xfe7ffffffffffffe, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0x1, 0x0, 0x0, 0x0
  .quad 0xfe00ffc0ffffffff, 0xfe80ff7efffffffe, 0xff00ff7fffffffff, 0xff80ff7fffffffff
  .quad 0xfe00ffbafffffff9, 0xfe80ff7efffffffe, 0xff00ff7fffffffff, 0xff80ff7fffffffff
  .quad 0xfd6a2a715a45ffd6, 0xfe5a29546bfdad20, 0xff00ff7c94ffffff, 0xff80ff7fffffffff
  .quad 0xfe3229c1adfc8409, 0xfefd946929fed68f, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfefc950000000010, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe5929fed6800022, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0x2, 0x2, 0x1, 0x1
  .quad 0xffb026fb8e000000, 0xffdcd17e43000000, 0xffb026fb8e000000, 0xffe663bed7800000
  .quad 0xff92c1f562ff0000, 0xffd104fc277f0000, 0xff92c1f562ff0000, 0xffde5c7d9abf0000
  .quad 0xffb3dffb8e000005, 0xffdf2ffe43000005, 0xffb3dffb8e000005, 0xffe877fed7800005
  .quad 0xff9933f562ffffc2, 0xffd4c1fc277fffeb, 0xff9933f562ffffc2, 0xffe184fd9abffff4
  .quad 0xff723dd46df56445, 0xffc2bae992fc2801, 0xff723dd46df56445, 0xffd3a36e4f7d9b17
  .quad 0x199dd51f56441, 0xe0ed0cfc27fd, 0x199dd51f56441, 0x6270a07d9b13
  .quad 0xa0dfdff56373, 0x2724ffc27a9, 0xa0dfdff56373, 0x3e3677fd9ad9
  .quad 0xdf21bfc8f0d, 0x62f785ff4369, 0xdf21bfc8f0d, 0xf778aeffd7c6
  .quad 0xf40cc2cbb0000cd0, 0xfb01e13038000520, 0xf40cc2cbb0000cd0, 0xfc87b0d80c000380
  .quad 0x3ab7efb8e5f, 0x49e0ad7e4323, 0x3ab7efb8e5f, 0xd8ec49bed796
  .quad 0x1b649733f562f8, 0x9cc52c1fc2778, 0x1b649733f562f8, 0x6071f84fd9ab8
  .quad 0x1ddf72000025, 0xaf59d00000c, 0x1ddf72000025, 0x1b7a28800007
  .quad 0x5c3d5a0a9ddc0, 0xe61d6103d8d70, 0x5c3d5a0a9ddc0, 0xbf165282657b0
  .quad 0xffe041f31c010139, 0xfff604f886010081, 0xffe041f31c010139, 0xfffa7c79af01005a
  .quad 0xcff6d50000dc, 0x67fae4800053, 0xcff6d50000dc, 0x53fbc3400035
  .quad 0x0, 0x2000000000000, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0xffe2bc45eb700000, 0xffe2079891a90000, 0xffd66330b8f70000, 0xffe2c8dd47cf0000
  .quad 0xffd946545d6e0000, 0xffd848e0b48e0000, 0xffc80f621adb0000, 0xffd956c1649e0000
  .quad 0xffe4ec7f2cd37b54, 0xffe43d9f8f895d05, 0xffd8f35605611a3f, 0xffe4f8f6edd36dd1
  .quad 0xffdca6f023d84d91, 0xffdbb4f36e2e0869, 0xffcc2fc600f59e45, 0xffdcb70056d153e4
  .quad 0xffcda6e4f72b5c27, 0xffcbd411533adb09, 0xffb73152a688a5c1, 0xffcd7b3e7841524d
  .quad 0x10b8c3e51b403, 0x808871084e44, 0x1091cdd9bb2a4, 0xc8747b0031d2
  .quad 0x2fa8b730f577, 0x22c8fe4d649d, 0x79e6bc57b292, 0x281d10e1918d
  .quad 0xa4de0434adaf, 0xb6c1d5a62ae6, 0x8739edda2665, 0x74167d304891
  .quad 0xfbf16ad84bccd5f0, 0xfbd653d86ddbbc80, 0xfa04969e49f84cf0, 0xfbf03924c483f2a0
  .quad 0xdfb8780e9bac, 0xbd0406b2f425, 0x64addb59cf04, 0x5c1299563ea
  .quad 0x778315e2da030, 0x7bedc345a4483, 0xc552ddca166f6, 0x772d30e737558
  .quad 0xea70593cbe21, 0x805e959ed05, 0x7f1f19a9666c, 0xf47d2db67e96
  .quad 0x79d47c643f2f0, 0x8fd1246328e30, 0x98aca4d2b4500, 0xbc13fa609ea90
  .quad 0xfff8d0b01a9cda7a, 0xfff93771522419d2, 0xfff2c4c9c074c653, 0xfff9260ec4f12f13
  .quad 0x7016846bce15, 0xcb60ce8b0f10, 0xa4686a7f7428, 0xf5d202d780fc
  .quad 0x0, 0x0, 0x0, 0x3000000000000
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0xfe32964233fc9d87, 0xfefdad695bfedf0f, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfd6ad1727c43ffd7, 0xfe5a5b54c7fdbe20, 0xff00ff7cadffffff, 0xff80ff7fffffffff
  .quad 0xfd98458be3fc9d8b, 0xfee7191c33fedf0f, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfc63589e7c43ff05, 0xfe0d32d30bfdbe22, 0xff00ff6619ffffff, 0xff80ff7fffffffff
  .quad 0xfefcae0000000010, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe595bfedf000022, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfee61a0000000010, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe253d3deb665e6d, 0xfefa00c4180e82d1, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfe0c33fedf000024, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfd566b8f2b6b9628, 0xfe53cf43d3687161, 0xff00ff799ca0de36, 0xff80ff7fffffffff
  .quad 0xfef99ca0de3664d0, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe5339d81e019642, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfe3361093c9e5ef3, 0xfefde44c8c256b91, 0xff80ff7fffffffff, 0x3ff7fffffffff
  .quad 0xfd6bf46d7c107ff1, 0xfe5a5ed46f822769, 0xff00ff7cfa429650, 0xff80ff7fffffffff
  .quad 0xfefcfa429650eab0, 0xff80000000000000, 0x0, 0x0
  .quad 0xfdd9967854ad185b, 0xfef74349b5235b0e, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfe59f5d480e169ce, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfcc3b59403119622, 0xfe2e780ae0dd5024, 0xff00ff76f2ebccfd, 0xff80ff7fffffffff
  .quad 0xfef6f2ebccfd5130, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe2de82609de9104, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfe31bd4127fc6a8b, 0xfefd7b68f7fece0f, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfe31e3eee6090505, 0xfefd87b048f89fa8, 0xff80ff7fffffffff, 0x2ff7fffffffff
  .quad 0xfd6983713847ffd6, 0xfe59f7540ffd9c20, 0xff00ff7c7bffffff, 0xff80ff7fffffffff
  .quad 0xfefc7c0000000010, 0xff80000000000000, 0x0, 0x0
  .quad 0xfd69fc854429e612, 0xfe599a9e6febffdb, 0xff00ff7c9e370c3a, 0xff80ff7fffffffff
  .quad 0xfe58f7fece000022, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfefc9e370c3aea20, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe593cbdb5885eaf, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfe33ed9e361cd3bb, 0xfefda7fb384fe890, 0xff80ff7fffffffff, 0x1ff7fffffffff
  .quad 0xfe0cba96e35500aa, 0xfef4743f3574c391, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfd2fbd18c3d7916b, 0xfe485e3611454b6d, 0xff00ff73f14750b7, 0xff80ff7fffffffff
  .quad 0xfef3f14750b783b0, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe47e4bd3fe17a62, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfd6c36a865c79ae5, 0xfe5a45f230975427, 0xff00ff7cfc513f21, 0xff80ff7fffffffff
  .quad 0xfefcfc513f21ac50, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe59f92e3c404d90, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfe24ea0b1859ffb8, 0xfef9a993533ae23c, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfe33217330558106, 0xfefdd421e0fee12a, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfe28d7ab035259dc, 0xfefaf62ab9654a78, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfd564cab2db19cd8, 0xfe53f4d28a0188ba, 0xff00ff799ca01964, 0xff80ff7fffffffff
  .quad 0xfd6c7fbb7e2d2588, 0xfe5a85adfc1fe672, 0xff00ff7cfc17e837, 0xff80ff7fffffffff
  .quad 0xfd5c659823506fec, 0xfe55a6ef21a34402, 0xff00ff7abba54165, 0xff80ff7fffffffff
  .quad 0xfefcfc17e837d8b0, 0xff80000000000000, 0x0, 0x0
  .quad 0xfefabba541653b30, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe59f8c7087a8db2, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfe5578000f482fc2, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfe33cb63c78e00cc, 0xfefd5320b840228d, 0xff80ff7fffffffff, 0x4ff7fffffffff
  .quad 0xfd6c9a6b98e66f1f, 0xfe5ab695bf84d635, 0xff00ff7cfc56bf08, 0xff80ff7fffffffff
  .quad 0xfefcfc56bf085770, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe59f937cb1dbe2d, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfdcb30900a26cf9b, 0xfef4507a35e59584, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfcae6c7aa8581522, 0xfe2809f2f373513b, 0xff00ff73b452cb9c, 0xff80ff7fffffffff
  .quad 0xfef99ca019640da0, 0xff80000000000000, 0x0, 0x0
  .quad 0xfef3b452cb9c9d00, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe5339d6d49cbbd2, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfe276a48f884a0d4, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0x20001fffffffe, 0x1fffdfffffffc, 0x1fffffffffffe, 0x1fffffffffffe
  .quad 0x3fafffffffffc00, 0x3fafffffffffc00, 0x3fafffffffffc00, 0x3fafffffffffc00
  .quad 0x3fbfffffffffc00, 0x3fbfffffffffc00, 0x3fbfffffffffc00, 0x3fbfffffffffc00
  .quad 0x3fcfffffffffc00, 0x3fcfffffffffc00, 0x3fcfffffffffc00, 0x3fcfffffffffc00
  .quad 0x5f97ffffffff800, 0x5f97ffffffff800, 0x5f97ffffffff800, 0x5f97ffffffff800
  .quad 0x5fa7ffffffff800, 0x5fa7ffffffff800, 0x5fa7ffffffff800, 0x5fa7ffffffff800
  .quad 0x1fefffffffffe0, 0x1fefffffffffe0, 0x1fefffffffffe0, 0x1fefffffffffe0
  .quad 0x5fc7ffffffff800, 0x5fc7ffffffff800, 0x5fc7ffffffff800, 0x5fc7ffffffff800
  .quad 0xff3ffffffffe0, 0xff3ffffffffe0, 0xff3ffffffffe0, 0xff3ffffffffe0
  .quad 0x7f8fffffffff400, 0x7f8fffffffff400, 0x7f8fffffffff400, 0x7f8fffffffff400
  .quad 0xffbffffffffe0, 0xffbffffffffe0, 0xffbffffffffe0, 0xffbffffffffe0
  .quad 0x7f9fffffffff400, 0x7f9fffffffff400, 0x7f9fffffffff400, 0x7f9fffffffff400
  .quad 0x1fefffffffffe0, 0x1fefffffffffe0, 0x1fefffffffffe0, 0x1fefffffffffe0
  .quad 0x800000000000, 0x800000000000, 0x800000000000, 0x800000000000
  .quad 0x1800000000000, 0x1800000000000, 0x1800000000000, 0x1800000000000
  .quad 0x5000000000000, 0x5000000000000, 0x5000000000000, 0x5000000000000
  .quad 0x1800000000000, 0x1800000000000, 0x1800000000000, 0x1800000000000
  .quad 0x2000000000000, 0x2000000000000, 0x2000000000000, 0x2000000000000
  .quad 0x800000000000, 0x800000000000, 0x800000000000, 0x800000000000
  .quad 0x1800000000000, 0x1800000000000, 0x1800000000000, 0x1800000000000
  .quad 0x3000000000000, 0x3000000000000, 0x3000000000000, 0x3000000000000
  .quad 0x800000000000, 0x800000000000, 0x800000000000, 0x800000000000
  .quad 0x800000000000, 0x800000000000, 0x800000000000, 0x800000000000
  .quad 0x4000000000000, 0x4000000000000, 0x4000000000000, 0x4000000000000
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00
  .quad 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00
  .quad 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00
  .quad 0x5fffffffffff800, 0x5fffffffffff800, 0x5fffffffffff800, 0x5fffffffffff800
  .quad 0x5fffffffffff800, 0x5fffffffffff800, 0x5fffffffffff800, 0x5fffffffffff800
  .quad 0x1fffffffffffe0, 0x1fffffffffffe0, 0x1fffffffffffe0, 0x1fffffffffffe0
  .quad 0x5fffffffffff800, 0x5fffffffffff800, 0x5fffffffffff800, 0x5fffffffffff800
  .quad 0xfffffffffffe0, 0xfffffffffffe0, 0xfffffffffffe0, 0xfffffffffffe0
  .quad 0x7fffffffffff400, 0x7fffffffffff400, 0x7fffffffffff400, 0x7fffffffffff400
  .quad 0xfffffffffffe0, 0xfffffffffffe0, 0xfffffffffffe0, 0xfffffffffffe0
  .quad 0x7fffffffffff400, 0x7fffffffffff400, 0x7fffffffffff400, 0x7fffffffffff400
  .quad 0x1fffffffffffe0, 0x1fffffffffffe0, 0x1fffffffffffe0, 0x1fffffffffffe0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x1ff7ffffffffc00, 0x1ff7ffffffffc00, 0x1ff7ffffffffc00, 0x1ff7ffffffffc00
  .quad 0x3fbfffffffffc00, 0x3fbfffffffffc00, 0x3fbfffffffffc00, 0x3fbfffffffffc00
  .quad 0x1ff7ffffffffc00, 0x1ff7ffffffffc00, 0x1ff7ffffffffc00, 0x1ff7ffffffffc00
  .quad 0x1fe7ffffffffc00, 0x1fe7ffffffffc00, 0x1fe7ffffffffc00, 0x1fe7ffffffffc00
  .quad 0x3fafffffffffc00, 0x3fafffffffffc00, 0x3fafffffffffc00, 0x3fafffffffffc00
  .quad 0x1fe7ffffffffc00, 0x1fe7ffffffffc00, 0x1fe7ffffffffc00, 0x1fe7ffffffffc00
  .quad 0x3fdfffffffffc00, 0x3fdfffffffffc00, 0x3fdfffffffffc00, 0x3fdfffffffffc00
  .quad 0x1ff7ffffffffc00, 0x1ff7ffffffffc00, 0x1ff7ffffffffc00, 0x1ff7ffffffffc00
  .quad 0x1fe7ffffffffc00, 0x1fe7ffffffffc00, 0x1fe7ffffffffc00, 0x1fe7ffffffffc00
  .quad 0x3fcfffffffffc00, 0x3fcfffffffffc00, 0x3fcfffffffffc00, 0x3fcfffffffffc00
  .quad 0x1ff7ffffffffc00, 0x1ff7ffffffffc00, 0x1ff7ffffffffc00, 0x1ff7ffffffffc00
  .quad 0x800000000000, 0x800000000000, 0x800000000000, 0x800000000000
  .quad 0x1800000000000, 0x1800000000000, 0x1800000000000, 0x1800000000000
  .quad 0x5000000000000, 0x5000000000000, 0x5000000000000, 0x5000000000000
  .quad 0x1800000000000, 0x1800000000000, 0x1800000000000, 0x1800000000000
  .quad 0x2000000000000, 0x2000000000000, 0x2000000000000, 0x2000000000000
  .quad 0x800000000000, 0x800000000000, 0x800000000000, 0x800000000000
  .quad 0x1800000000000, 0x1800000000000, 0x1800000000000, 0x1800000000000
  .quad 0x3000000000000, 0x3000000000000, 0x3000000000000, 0x3000000000000
  .quad 0x800000000000, 0x800000000000, 0x800000000000, 0x800000000000
  .quad 0x800000000000, 0x800000000000, 0x800000000000, 0x800000000000
  .quad 0x4000000000000, 0x4000000000000, 0x4000000000000, 0x4000000000000
  .quad 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00
  .quad 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00
  .quad 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00
  .quad 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00
  .quad 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00
  .quad 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00
  .quad 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00
  .quad 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00
  .quad 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00
  .quad 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00
  .quad 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x1, 0x2, 0x3
  .quad 0x4, 0x5, 0x6, 0x7
  .quad 0x28, 0x29, 0x2a, 0x2b
  .quad 0x2c, 0x2d, 0x2e, 0x2f
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x7, 0xf, 0x6
  .quad 0x8, 0x8, 0x8, 0x9
  .quad 0x9, 0x5, 0x6, 0x7
  .quad 0x0, 0x1, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x1, 0x2, 0x3
  .quad 0x4, 0x5, 0x6, 0x8
  .quad 0x2, 0x5, 0x8, 0xb
  .quad 0x36, 0x39, 0x3c, 0x3f
  .quad 0xffffffffffffffff, 0x0, 0xffffffffffffffff, 0x0
  .quad 0x9, 0x0, 0x3, 0x6
  .quad 0x49, 0x407, 0x407, 0x407
  .quad 0xa8, 0x81, 0x81, 0x81
  .quad 0x12, 0xb, 0xe, 0x11
  .quad 0x7, 0xf, 0xf, 0xf
  .quad 0x10, 0x0, 0x0, 0x0
  .quad 0x1, 0x4, 0x7, 0xa
  .quad 0x35, 0x38, 0x3b, 0x3e
  .quad 0x0, 0x3, 0x6, 0x9
  .quad 0x34, 0x37, 0x3a, 0x3d
  .quad 0x0, 0x0, 0x1, 0x0
  .quad 0x8, 0x8, 0x8, 0x8
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe
  .quad 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe
  .quad 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe
  .quad 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe
  .quad 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe
  .quad 0xfffffffffff9, 0xfffffffffff9, 0xfffffffffff9, 0xfffffffffff9
  .quad 0x27ffffffffffe, 0x27ffffffffffe, 0x27ffffffffffe, 0x27ffffffffffe
  .quad 0x7fffffffffffb, 0x7fffffffffffb, 0x7fffffffffffb, 0x7fffffffffffb
  .quad 0x27ffffffffff8, 0x27ffffffffff8, 0x27ffffffffff8, 0x27ffffffffff8
  .quad 0x2fffffffffffb, 0x2fffffffffffb, 0x2fffffffffffb, 0x2fffffffffffb
  .quad 0xfffffffffffd, 0xfffffffffffd, 0xfffffffffffd, 0xfffffffffffd
  .quad 0x27ffffffffffe, 0x27ffffffffffe, 0x27ffffffffffe, 0x27ffffffffffe
  .quad 0x4fffffffffffb, 0x4fffffffffffb, 0x4fffffffffffb, 0x4fffffffffffb
  .quad 0xfffffffffffb, 0xfffffffffffb, 0xfffffffffffb, 0xfffffffffffb
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe
  .quad 0x6fffffffffffe, 0x6fffffffffffe, 0x6fffffffffffe, 0x6fffffffffffe
  .quad 0x7, 0x11, 0x1b, 0x25
  .quad 0x2, 0xc, 0x16, 0x20
  .quad 0x1, 0xd, 0x19, 0x25
  .quad 0x7, 0x13, 0x1f, 0x2b
  .quad 0x17fffffffffffffa, 0x17fffffffffffffa, 0xbfffffffffffffa, 0x0
  .quad 0x17fffffffffffffa, 0x17fffffffffffffa, 0xbfffffffffffffd, 0x0
  .quad 0x7fffffffffffffc, 0x7fffffffffffffe, 0x7fffffffffffffe, 0x0
  .quad 0x7fffffffffffffe, 0x7fffffffffffffe, 0x7fffffffffffffe, 0x0
  .quad 0xffffffffffffff8, 0xffffffffffffffc, 0xffffffffffffffc, 0x0
  .quad 0xffffffffffffffc, 0xffffffffffffffc, 0xffffffffffffffc, 0x0
  .quad 0x13fffffffffffff6, 0x13fffffffffffffb, 0x13fffffffffffffb, 0x0
  .quad 0x13fffffffffffffb, 0x13fffffffffffffb, 0x13fffffffffffffb, 0x0
  .quad 0x67ffffffffffffcc, 0x67ffffffffffffe6, 0x67ffffffffffffe6, 0x0
  .quad 0x67ffffffffffffe6, 0x67ffffffffffffe6, 0x67ffffffffffffe6, 0x0
  .quad 0x3fffffffffffffe, 0x3ffffffffffffff, 0x3ffffffffffffff, 0x0
  .quad 0x3ffffffffffffff, 0x3ffffffffffffff, 0x3ffffffffffffff, 0x0
  .quad 0x6fffffffffffffc8, 0x6fffffffffffffe4, 0x6fffffffffffffe4, 0x0
  .quad 0x6fffffffffffffe4, 0x6fffffffffffffe4, 0x6fffffffffffffe4, 0x0
  .quad 0xbfffffffffffffa, 0xbfffffffffffffd, 0xbfffffffffffffd, 0x0
  .quad 0xbfffffffffffffd, 0xbfffffffffffffd, 0xbfffffffffffffd, 0x0
