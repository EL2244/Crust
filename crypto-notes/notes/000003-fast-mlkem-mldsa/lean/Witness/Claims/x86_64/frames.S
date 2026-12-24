#include "fastp_asm.h"
/* As pick_good in controls.S. */

FASTP_TEXT pick_near
/* Keeps k at the end of the red zone. */
FASTP_LOCAL pick_near
  movq %rdx, -128(%rsp)
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, -128(%rsp)
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  retq
FASTP_END pick_near

FASTP_TEXT pick_far
/* Moves rsp out of the stack area and back. */
FASTP_LOCAL pick_far
  subq $1024, %rsp
  addq $1024, %rsp
  xorl %eax, %eax
  orq (%rsi), %rax
  testq $1, %rdx
  cmovneq 8(%rsi), %rax
  movq %rax, (%rdi)
  retq
FASTP_END pick_far

FASTP_TEXT store_deep
/* void f(void): stores below the red zone. */
FASTP_LOCAL store_deep
  movq %rdx, -136(%rsp)
  retq
FASTP_END store_deep
