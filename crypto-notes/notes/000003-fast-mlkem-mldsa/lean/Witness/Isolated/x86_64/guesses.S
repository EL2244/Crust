#include "fastp_asm.h"
/* Routines whose path depends on a register that is no input, or on SF, which lzcnt leaves unspecified. */

FASTP_TEXT enter_returns
FASTP_LOCAL enter_returns
  lzcntq %rcx, %rcx
  retq
FASTP_END enter_returns

FASTP_TEXT enter_looks
FASTP_LOCAL enter_looks
  testq $1, %rcx
  jne Llooks_odd
  nop
Llooks_odd:
  retq
FASTP_END enter_looks

FASTP_TEXT enter_guesses
FASTP_LOCAL enter_guesses
  lzcntq %rcx, %rcx
  js Lguesses_set
  nop
Lguesses_set:
  retq
FASTP_END enter_guesses

FASTP_TEXT copy_guesses
FASTP_LOCAL copy_guesses
  lzcntq %rcx, %rcx
  js Lcopy_guesses_set
  nop
Lcopy_guesses_set:
  vmovdqu (%rsi), %ymm0
  vmovdqu -32(%rsi,%rdx,1), %ymm1
  vmovdqu %ymm0, (%rdi)
  vmovdqu %ymm1, -32(%rdi,%rdx,1)
  retq
FASTP_END copy_guesses
