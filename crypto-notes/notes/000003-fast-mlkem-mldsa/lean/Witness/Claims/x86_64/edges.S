#include "fastp_asm.h"
/* The entry, exit and copy code of edge_x86.S, each with a fault. */

FASTP_TEXT enter_clobbers
FASTP_LOCAL enter_clobbers
  stmxcsr -8(%rsp)
  movl $8127, -4(%rsp)
  ldmxcsr -4(%rsp)
  movl -8(%rsp), %eax
  movq %rax, %rcx
  retq
FASTP_END enter_clobbers

FASTP_TEXT enter_slips
/* Returns with rsp 8 bytes too low. */
FASTP_LOCAL enter_slips
  movq (%rsp), %rax
  pushq %rax
  retq
FASTP_END enter_slips

FASTP_TEXT enter_reaches
/* Uses 16 bytes of stack. */
FASTP_LOCAL enter_reaches
  stmxcsr -16(%rsp)
  movl $8127, -4(%rsp)
  ldmxcsr -4(%rsp)
  movl -16(%rsp), %eax
  retq
FASTP_END enter_reaches

FASTP_TEXT enter_defaces
/* Writes the return address again. */
FASTP_LOCAL enter_defaces
  movq (%rsp), %rax
  movq %rax, (%rsp)
  stmxcsr -8(%rsp)
  movl $8127, -4(%rsp)
  ldmxcsr -4(%rsp)
  movl -8(%rsp), %eax
  retq
FASTP_END enter_defaces

FASTP_TEXT enter_wanders
FASTP_LOCAL enter_wanders
  stmxcsr -8(%rsp)
  movl $8127, -4(%rsp)
  ldmxcsr -4(%rsp)
  movl -8(%rsp), %eax
Lenter_wanders_here:
  jmp Lenter_wanders_here
FASTP_END enter_wanders

FASTP_TEXT enter_skips
/* Jumps over the fence. */
FASTP_LOCAL enter_skips
  stmxcsr -8(%rsp)
  movl $8127, -4(%rsp)
  ldmxcsr -4(%rsp)
  movl -8(%rsp), %eax
  jmp Lenter_skips_end
  lfence
Lenter_skips_end:
  retq
FASTP_END enter_skips

FASTP_TEXT enter_returns
FASTP_LOCAL enter_returns
  stmxcsr -8(%rsp)
  movl $8127, -4(%rsp)
  ldmxcsr -4(%rsp)
  movl -8(%rsp), %eax
  retq
  lfence
  retq
FASTP_END enter_returns

FASTP_TEXT enter_tells
FASTP_LOCAL enter_tells
  testq $1, %rcx
  jne Lenter_tells_odd
  nop
Lenter_tells_odd:
  retq
FASTP_END enter_tells

FASTP_TEXT enter_far
FASTP_LOCAL enter_far
  subq $1024, %rsp
  addq $1024, %rsp
  stmxcsr -8(%rsp)
  movl $8127, -4(%rsp)
  ldmxcsr -4(%rsp)
  movl -8(%rsp), %eax
  retq
FASTP_END enter_far

FASTP_TEXT leave_narrows
/* Sets MXCSR to the value that it has by default. */
FASTP_LOCAL leave_narrows
  movl $8127, -8(%rsp)
  ldmxcsr -8(%rsp)
  movl %esi, %eax
  retq
FASTP_END leave_narrows

FASTP_TEXT copy_branches
FASTP_LOCAL copy_branches
  testq $1, (%rsi)
  jne Lcopy_branches_odd
  nop
Lcopy_branches_odd:
  vmovdqu -32(%rsi,%rdx,1), %ymm1
  subq $32, %rdx
  xorl %eax, %eax
Lcopy_branches_more:
  vmovdqu (%rsi,%rax,1), %ymm0
  vmovdqu %ymm0, (%rdi,%rax,1)
  addq $32, %rax
  cmpq %rdx, %rax
  jb Lcopy_branches_more
  vmovdqu %ymm1, (%rdi,%rdx,1)
  retq
FASTP_END copy_branches

FASTP_TEXT copy_reads
FASTP_LOCAL copy_reads
  movq -8(%rsi), %rax
  vmovdqu -32(%rsi,%rdx,1), %ymm1
  subq $32, %rdx
  xorl %eax, %eax
Lcopy_reads_more:
  vmovdqu (%rsi,%rax,1), %ymm0
  vmovdqu %ymm0, (%rdi,%rax,1)
  addq $32, %rax
  cmpq %rdx, %rax
  jb Lcopy_reads_more
  vmovdqu %ymm1, (%rdi,%rdx,1)
  retq
FASTP_END copy_reads

FASTP_TEXT copy_overreads
FASTP_LOCAL copy_overreads
  movq -4(%rsi,%rdx,1), %rax
  vmovdqu -32(%rsi,%rdx,1), %ymm1
  subq $32, %rdx
  xorl %eax, %eax
Lcopy_overreads_more:
  vmovdqu (%rsi,%rax,1), %ymm0
  vmovdqu %ymm0, (%rdi,%rax,1)
  addq $32, %rax
  cmpq %rdx, %rax
  jb Lcopy_overreads_more
  vmovdqu %ymm1, (%rdi,%rdx,1)
  retq
FASTP_END copy_overreads

FASTP_TEXT copy_writes
FASTP_LOCAL copy_writes
  movq %rax, -8(%rdi)
  vmovdqu -32(%rsi,%rdx,1), %ymm1
  subq $32, %rdx
  xorl %eax, %eax
Lcopy_writes_more:
  vmovdqu (%rsi,%rax,1), %ymm0
  vmovdqu %ymm0, (%rdi,%rax,1)
  addq $32, %rax
  cmpq %rdx, %rax
  jb Lcopy_writes_more
  vmovdqu %ymm1, (%rdi,%rdx,1)
  retq
FASTP_END copy_writes

FASTP_TEXT copy_clobbers
FASTP_LOCAL copy_clobbers
  movq %rdi, %rbx
  vmovdqu -32(%rsi,%rdx,1), %ymm1
  subq $32, %rdx
  xorl %eax, %eax
Lcopy_clobbers_more:
  vmovdqu (%rsi,%rax,1), %ymm0
  vmovdqu %ymm0, (%rdi,%rax,1)
  addq $32, %rax
  cmpq %rdx, %rax
  jb Lcopy_clobbers_more
  vmovdqu %ymm1, (%rdi,%rdx,1)
  retq
FASTP_END copy_clobbers

FASTP_TEXT copy_rounds
FASTP_LOCAL copy_rounds
  ldmxcsr (%rsp)
  vmovdqu -32(%rsi,%rdx,1), %ymm1
  subq $32, %rdx
  xorl %eax, %eax
Lcopy_rounds_more:
  vmovdqu (%rsi,%rax,1), %ymm0
  vmovdqu %ymm0, (%rdi,%rax,1)
  addq $32, %rax
  cmpq %rdx, %rax
  jb Lcopy_rounds_more
  vmovdqu %ymm1, (%rdi,%rdx,1)
  retq
FASTP_END copy_rounds

FASTP_TEXT copy_spills
/* Writes the return address again. */
FASTP_LOCAL copy_spills
  movq (%rsp), %rax
  movq %rax, (%rsp)
  vmovdqu -32(%rsi,%rdx,1), %ymm1
  subq $32, %rdx
  xorl %eax, %eax
Lcopy_spills_more:
  vmovdqu (%rsi,%rax,1), %ymm0
  vmovdqu %ymm0, (%rdi,%rax,1)
  addq $32, %rax
  cmpq %rdx, %rax
  jb Lcopy_spills_more
  vmovdqu %ymm1, (%rdi,%rdx,1)
  retq
FASTP_END copy_spills

FASTP_TEXT copy_wanders
FASTP_LOCAL copy_wanders
  vmovdqu -32(%rsi,%rdx,1), %ymm1
  subq $32, %rdx
  xorl %eax, %eax
Lcopy_wanders_more:
  vmovdqu (%rsi,%rax,1), %ymm0
  vmovdqu %ymm0, (%rdi,%rax,1)
  addq $32, %rax
  cmpq %rdx, %rax
  jb Lcopy_wanders_more
  vmovdqu %ymm1, (%rdi,%rdx,1)
Lcopy_wanders_here:
  jmp Lcopy_wanders_here
FASTP_END copy_wanders

FASTP_TEXT copy_early
FASTP_LOCAL copy_early
  subq $32, %rdx
  vmovdqu (%rsi,%rdx,1), %ymm1
  vmovdqu %ymm1, (%rdi,%rdx,1)
  xorl %eax, %eax
Lcopy_early_more:
  vmovdqu (%rsi,%rax,1), %ymm0
  vmovdqu %ymm0, (%rdi,%rax,1)
  addq $32, %rax
  cmpq %rdx, %rax
  jb Lcopy_early_more
  retq
FASTP_END copy_early

FASTP_TEXT copy_far
FASTP_LOCAL copy_far
  vmovdqu -32(%rsi,%rdx,1), %ymm1
  subq $32, %rdx
  xorl %eax, %eax
Lcopy_far_more:
  vmovdqu (%rsi,%rax,1), %ymm0
  vmovdqu %ymm0, (%rdi,%rax,1)
  addq $32, %rax
  cmpq %rdx, %rax
  jb Lcopy_far_more
  vmovdqu %ymm1, (%rdi,%rdx,1)
  subq $1024, %rsp
  addq $1024, %rsp
  retq
FASTP_END copy_far
