#include "fastp_asm.h"
/* Further routines with one fault, and pieces that Leaves.lean joins with the code of edge_x86.S. */

FASTP_TEXT enter_peeks
/* Reads the frame of the caller. */
FASTP_LOCAL enter_peeks
  movq 8(%rsp), %rax
  stmxcsr -8(%rsp)
  movl $8127, -4(%rsp)
  ldmxcsr -4(%rsp)
  movl -8(%rsp), %eax
  retq
FASTP_END enter_peeks

FASTP_TEXT enter_default
/* Sets MXCSR to 0x1f80. */
FASTP_LOCAL enter_default
  stmxcsr -8(%rsp)
  movl $8064, -4(%rsp)
  ldmxcsr -4(%rsp)
  movl -8(%rsp), %eax
  retq
FASTP_END enter_default

FASTP_TEXT enter_byte
/* Returns the low byte of MXCSR. */
FASTP_LOCAL enter_byte
  stmxcsr -8(%rsp)
  movl $8127, -4(%rsp)
  ldmxcsr -4(%rsp)
  movzbl -8(%rsp), %eax
  retq
FASTP_END enter_byte

FASTP_TEXT enter_looks
/* Branches on the return address. */
FASTP_LOCAL enter_looks
  testq $4, (%rsp)
  jne Lenter_looks_odd
  nop
Lenter_looks_odd:
  retq
FASTP_END enter_looks

FASTP_TEXT enter_trusts
/* Is right if two unspecified values of SF are equal. */
FASTP_LOCAL enter_trusts
  xorl %eax, %eax
  xorl %ecx, %ecx
  movl $1, %edx
  lzcntl %edx, %esi
  cmovsl %edx, %eax
  lzcntl %edx, %esi
  cmovsl %edx, %ecx
  xorl %ecx, %eax
  retq
FASTP_END enter_trusts

FASTP_TEXT piece_byte
/* Piece: returns the low byte of the result. */
FASTP_LOCAL piece_byte
  movzbl %al, %eax
  retq
FASTP_END piece_byte

FASTP_TEXT piece_nonzero
/* Piece: clears ZF. */
FASTP_LOCAL piece_nonzero
  movl $1, %ecx
  testl %ecx, %ecx
  movl $0, %ecx
  retq
FASTP_END piece_nonzero

FASTP_TEXT piece_counts
/* Piece: leaves SF and OF unspecified. */
FASTP_LOCAL piece_counts
  movl $2147483648, %ecx
  lzcntl %ecx, %ecx
  retq
FASTP_END piece_counts

FASTP_TEXT piece_halves
/* Piece: clears 256 bits of zmm16 to zmm31. */
FASTP_LOCAL piece_halves
  movl $15, %edx
  kmovq %rdx, %k1
  vpxorq %zmm16, %zmm16, %zmm16{%k1}
  vpxorq %zmm17, %zmm17, %zmm17{%k1}
  vpxorq %zmm18, %zmm18, %zmm18{%k1}
  vpxorq %zmm19, %zmm19, %zmm19{%k1}
  vpxorq %zmm20, %zmm20, %zmm20{%k1}
  vpxorq %zmm21, %zmm21, %zmm21{%k1}
  vpxorq %zmm22, %zmm22, %zmm22{%k1}
  vpxorq %zmm23, %zmm23, %zmm23{%k1}
  vpxorq %zmm24, %zmm24, %zmm24{%k1}
  vpxorq %zmm25, %zmm25, %zmm25{%k1}
  vpxorq %zmm26, %zmm26, %zmm26{%k1}
  vpxorq %zmm27, %zmm27, %zmm27{%k1}
  vpxorq %zmm28, %zmm28, %zmm28{%k1}
  vpxorq %zmm29, %zmm29, %zmm29{%k1}
  vpxorq %zmm30, %zmm30, %zmm30{%k1}
  vpxorq %zmm31, %zmm31, %zmm31{%k1}
  retq
FASTP_END piece_halves

FASTP_TEXT copy_above
/* Reads the frame of the caller. */
FASTP_LOCAL copy_above
  orq 8(%rsp), %rax
  vmovdqu -32(%rsi,%rdx,1), %ymm1
  subq $32, %rdx
  xorl %eax, %eax
Lcopy_above_more:
  vmovdqu (%rsi,%rax,1), %ymm0
  vmovdqu %ymm0, (%rdi,%rax,1)
  addq $32, %rax
  cmpq %rdx, %rax
  jb Lcopy_above_more
  vmovdqu %ymm1, (%rdi,%rdx,1)
  retq
FASTP_END copy_above

FASTP_TEXT copy_past
/* Reads after the destination. */
FASTP_LOCAL copy_past
  movq (%rdi,%rdx,1), %rax
  vmovdqu -32(%rsi,%rdx,1), %ymm1
  subq $32, %rdx
  xorl %eax, %eax
Lcopy_past_more:
  vmovdqu (%rsi,%rax,1), %ymm0
  vmovdqu %ymm0, (%rdi,%rax,1)
  addq $32, %rax
  cmpq %rdx, %rax
  jb Lcopy_past_more
  vmovdqu %ymm1, (%rdi,%rdx,1)
  retq
FASTP_END copy_past
