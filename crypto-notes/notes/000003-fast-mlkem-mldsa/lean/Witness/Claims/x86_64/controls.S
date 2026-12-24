#include "fastp_asm.h"
/* void f(uint64_t out[2], const uint64_t pair[2], uint64_t k): out[0] = pair[k & 1]. */

FASTP_TEXT pick_good
/* Correct. */
FASTP_LOCAL pick_good
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  retq
FASTP_END pick_good

FASTP_TEXT pick_saves
/* Correct; it keeps rbx in r8. */
FASTP_LOCAL pick_saves
  movq %rbx, %r8
  xorl %ebx, %ebx
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  movq %r8, %rbx
  retq
FASTP_END pick_saves

FASTP_TEXT pick_spills
/* Correct with 8 bytes of stack. */
FASTP_LOCAL pick_spills
  pushq %rdx
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  addq $8, %rsp
  retq
FASTP_END pick_spills

FASTP_TEXT pick_multiplies
/* Multiplies secrets in a vector register. */
FASTP_LOCAL pick_multiplies
  vmovdqu (%rsi), %xmm0
  vpmullw %xmm0, %xmm0, %xmm0
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  retq
FASTP_END pick_multiplies

FASTP_TEXT pick_restores
/* Changes MXCSR and sets it again. */
FASTP_LOCAL pick_restores
  movl $8064, -8(%rsp)
  ldmxcsr -8(%rsp)
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  movl $8127, -8(%rsp)
  ldmxcsr -8(%rsp)
  retq
FASTP_END pick_restores

FASTP_TEXT pick_branches
/* Branches on k. */
FASTP_LOCAL pick_branches
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  je Lpick_branches_keep
  xorl %eax, %eax
  orq 8(%rsi), %rax
Lpick_branches_keep:
  movq %rax, (%rdi)
  retq
FASTP_END pick_branches

FASTP_TEXT pick_indexes
/* Loads at an address that depends on k. */
FASTP_LOCAL pick_indexes
  andl $1, %edx
  movq (%rsi,%rdx,8), %rax
  movq %rax, (%rdi)
  retq
FASTP_END pick_indexes

FASTP_TEXT pick_loads
/* Reads a secret with a plain load. */
FASTP_LOCAL pick_loads
  movq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  retq
FASTP_END pick_loads

FASTP_TEXT pick_extracts
/* Uses a secret as the mask of pext. */
FASTP_LOCAL pick_extracts
  pextq %rdx, %rdx, %rcx
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  retq
FASTP_END pick_extracts

FASTP_TEXT pick_unguarded
/* Multiplies secrets under another value of MXCSR. */
FASTP_LOCAL pick_unguarded
  movl $8064, -8(%rsp)
  ldmxcsr -8(%rsp)
  vmovdqu (%rsi), %xmm0
  vpmullw %xmm0, %xmm0, %xmm0
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  movl $8127, -8(%rsp)
  ldmxcsr -8(%rsp)
  retq
FASTP_END pick_unguarded

FASTP_TEXT pick_overruns
/* Writes after the first buffer. */
FASTP_LOCAL pick_overruns
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  movq %rax, 16(%rdi)
  retq
FASTP_END pick_overruns

FASTP_TEXT pick_overreads
/* Reads after the second buffer. */
FASTP_LOCAL pick_overreads
  orq 16(%rsi), %rcx
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  retq
FASTP_END pick_overreads

FASTP_TEXT pick_defaces
/* Stores into the buffer that is only to be read. */
FASTP_LOCAL pick_defaces
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  orq $0, (%rsi)
  retq
FASTP_END pick_defaces

FASTP_TEXT pick_smears
/* Writes the second word of the first buffer. */
FASTP_LOCAL pick_smears
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  movq %rax, 8(%rdi)
  retq
FASTP_END pick_smears

FASTP_TEXT pick_forgets
/* Does not restore rbx. */
FASTP_LOCAL pick_forgets
  xorl %ebx, %ebx
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  retq
FASTP_END pick_forgets

FASTP_TEXT pick_rounds
/* Leaves MXCSR changed. */
FASTP_LOCAL pick_rounds
  movl $8064, -8(%rsp)
  ldmxcsr -8(%rsp)
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  retq
FASTP_END pick_rounds

FASTP_TEXT pick_slips
/* Returns with rsp 8 bytes too low. */
FASTP_LOCAL pick_slips
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  xorl %ecx, %ecx
  orq (%rsp), %rcx
  pushq %rcx
  retq
FASTP_END pick_slips

FASTP_TEXT pick_wanders
/* Changes its return address. */
FASTP_LOCAL pick_wanders
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  addq $1, (%rsp)
  retq
FASTP_END pick_wanders

FASTP_TEXT pick_hangs
/* Does not end. */
FASTP_LOCAL pick_hangs
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
Lpick_hangs_again:
  jmp Lpick_hangs_again
FASTP_END pick_hangs

FASTP_TEXT pick_traps
/* Makes a load that must be aligned at an address that is not. */
FASTP_LOCAL pick_traps
  vmovdqa -16(%rsp), %xmm0
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  retq
FASTP_END pick_traps

FASTP_TEXT pick_swaps
/* Picks the other word. */
FASTP_LOCAL pick_swaps
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmoveq 8(%rsi), %rax
  movq %rax, (%rdi)
  retq
FASTP_END pick_swaps

FASTP_TEXT pick_idles
/* Writes nothing. */
FASTP_LOCAL pick_idles
  retq
FASTP_END pick_idles

/* uint64_t f(const uint64_t *const at[1]): returns at[0][1]. */

FASTP_TEXT follow_good
/* Correct. */
FASTP_LOCAL follow_good
  movq (%rdi), %rcx
  xorl %eax, %eax
  orq 8(%rcx), %rax
  retq
FASTP_END follow_good

FASTP_TEXT follow_early
/* Also reads at[0][0]. */
FASTP_LOCAL follow_early
  movq (%rdi), %rcx
  orq (%rcx), %rdx
  xorl %eax, %eax
  orq 8(%rcx), %rax
  retq
FASTP_END follow_early

FASTP_TEXT follow_twice
/* Prefetches from the address at[0][1]. */
FASTP_LOCAL follow_twice
  movq (%rdi), %rcx
  xorl %eax, %eax
  orq 8(%rcx), %rax
  prefetcht0 (%rax)
  retq
FASTP_END follow_twice

FASTP_TEXT follow_short
/* Returns the pointer. */
FASTP_LOCAL follow_short
  movq (%rdi), %rax
  retq
FASTP_END follow_short
