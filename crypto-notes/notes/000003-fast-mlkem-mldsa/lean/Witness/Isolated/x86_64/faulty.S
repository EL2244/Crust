#include "fastp_asm.h"
/* The entry, exit and copy code of edge_x86.S, each with one fault. */

FASTP_TEXT enter_touches
/* Stores to the return address without changing it. */
FASTP_LOCAL enter_touches
  orq $0, (%rsp)
  stmxcsr -8(%rsp)
  movl $8127, -4(%rsp)
  ldmxcsr -4(%rsp)
  movl -8(%rsp), %eax
  retq
FASTP_END enter_touches

FASTP_TEXT enter_stays
/* Drops the return address and does not return. */
FASTP_LOCAL enter_stays
  stmxcsr -8(%rsp)
  movl $8127, -4(%rsp)
  ldmxcsr -4(%rsp)
  movl -8(%rsp), %eax
  leaq 8(%rsp), %rsp
Lenter_stays_here:
  jmp Lenter_stays_here
FASTP_END enter_stays

FASTP_TEXT enter_calls
/* Calls other code before the fence. */
FASTP_LOCAL enter_calls
  callq enter_stays
  stmxcsr -8(%rsp)
  movl $8127, -4(%rsp)
  ldmxcsr -4(%rsp)
  movl -8(%rsp), %eax
  lfence
  retq
FASTP_END enter_calls

FASTP_TEXT enter_jne
/* Skips the fence if ZF is clear. */
FASTP_LOCAL enter_jne
  jne Lenter_jne_bare
  stmxcsr -8(%rsp)
  movl $8127, -4(%rsp)
  ldmxcsr -4(%rsp)
  movl -8(%rsp), %eax
  lfence
  retq
Lenter_jne_bare:
  stmxcsr -8(%rsp)
  movl $8127, -4(%rsp)
  ldmxcsr -4(%rsp)
  movl -8(%rsp), %eax
  retq
FASTP_END enter_jne

FASTP_TEXT leave_masks
/* Clears bit 15 of the saved mode. */
FASTP_LOCAL leave_masks
  movl %edi, -8(%rsp)
  andl $32767, -8(%rsp)
  orl $63, -8(%rsp)
  ldmxcsr -8(%rsp)
  movl %esi, %eax
  retq
FASTP_END leave_masks

FASTP_TEXT leave_carries
/* Leaves the carry flag. */
FASTP_LOCAL leave_carries
  movl $63, %ecx
  vmovd %ecx, %xmm0
  vmovd %edi, %xmm1
  vpor %xmm0, %xmm1, %xmm1
  vmovd %xmm1, -8(%rsp)
  lfence
  ldmxcsr -8(%rsp)
  movl %esi, %eax
  vpxor %xmm0, %xmm0, %xmm0
  vpxor %xmm1, %xmm1, %xmm1
  vpxor %xmm2, %xmm2, %xmm2
  vpxor %xmm3, %xmm3, %xmm3
  vpxor %xmm4, %xmm4, %xmm4
  vpxor %xmm5, %xmm5, %xmm5
  vpxor %xmm6, %xmm6, %xmm6
  vpxor %xmm7, %xmm7, %xmm7
  vpxor %xmm8, %xmm8, %xmm8
  vpxor %xmm9, %xmm9, %xmm9
  vpxor %xmm10, %xmm10, %xmm10
  vpxor %xmm11, %xmm11, %xmm11
  vpxor %xmm12, %xmm12, %xmm12
  vpxor %xmm13, %xmm13, %xmm13
  vpxor %xmm14, %xmm14, %xmm14
  vpxor %xmm15, %xmm15, %xmm15
  movl $1, %ecx
  movl $0, %edx
  movl $0, %esi
  movl $0, %edi
  movl $0, %r8d
  movl $0, %r9d
  movl $0, %r10d
  movl $0, %r11d
  decl %ecx
  retq
FASTP_END leave_carries

FASTP_TEXT leave_one
/* Clears 64 bits of each vector register. */
FASTP_LOCAL leave_one
  orl $63, %edi
  movl %edi, -8(%rsp)
  lfence
  ldmxcsr -8(%rsp)
  movl %esi, %eax
  kmovq %k1, %rcx
  movl $1, %edx
  kmovq %rdx, %k1
  vpxorq %zmm0, %zmm0, %zmm0{%k1}
  vpxorq %zmm1, %zmm1, %zmm1{%k1}
  vpxorq %zmm2, %zmm2, %zmm2{%k1}
  vpxorq %zmm3, %zmm3, %zmm3{%k1}
  vpxorq %zmm4, %zmm4, %zmm4{%k1}
  vpxorq %zmm5, %zmm5, %zmm5{%k1}
  vpxorq %zmm6, %zmm6, %zmm6{%k1}
  vpxorq %zmm7, %zmm7, %zmm7{%k1}
  vpxorq %zmm8, %zmm8, %zmm8{%k1}
  vpxorq %zmm9, %zmm9, %zmm9{%k1}
  vpxorq %zmm10, %zmm10, %zmm10{%k1}
  vpxorq %zmm11, %zmm11, %zmm11{%k1}
  vpxorq %zmm12, %zmm12, %zmm12{%k1}
  vpxorq %zmm13, %zmm13, %zmm13{%k1}
  vpxorq %zmm14, %zmm14, %zmm14{%k1}
  vpxorq %zmm15, %zmm15, %zmm15{%k1}
  kmovq %rcx, %k1
  xorl %ecx, %ecx
  xorl %edx, %edx
  xorl %esi, %esi
  xorl %edi, %edi
  xorl %r8d, %r8d
  xorl %r9d, %r9d
  xorl %r10d, %r10d
  xorl %r11d, %r11d
  retq
FASTP_END leave_one

FASTP_TEXT leave_four
/* Clears 256 bits of each vector register. */
FASTP_LOCAL leave_four
  orl $63, %edi
  movl %edi, -8(%rsp)
  lfence
  ldmxcsr -8(%rsp)
  movl %esi, %eax
  kmovq %k1, %rcx
  movl $15, %edx
  kmovq %rdx, %k1
  vpxorq %zmm0, %zmm0, %zmm0{%k1}
  vpxorq %zmm1, %zmm1, %zmm1{%k1}
  vpxorq %zmm2, %zmm2, %zmm2{%k1}
  vpxorq %zmm3, %zmm3, %zmm3{%k1}
  vpxorq %zmm4, %zmm4, %zmm4{%k1}
  vpxorq %zmm5, %zmm5, %zmm5{%k1}
  vpxorq %zmm6, %zmm6, %zmm6{%k1}
  vpxorq %zmm7, %zmm7, %zmm7{%k1}
  vpxorq %zmm8, %zmm8, %zmm8{%k1}
  vpxorq %zmm9, %zmm9, %zmm9{%k1}
  vpxorq %zmm10, %zmm10, %zmm10{%k1}
  vpxorq %zmm11, %zmm11, %zmm11{%k1}
  vpxorq %zmm12, %zmm12, %zmm12{%k1}
  vpxorq %zmm13, %zmm13, %zmm13{%k1}
  vpxorq %zmm14, %zmm14, %zmm14{%k1}
  vpxorq %zmm15, %zmm15, %zmm15{%k1}
  kmovq %rcx, %k1
  xorl %ecx, %ecx
  xorl %edx, %edx
  xorl %esi, %esi
  xorl %edi, %edi
  xorl %r8d, %r8d
  xorl %r9d, %r9d
  xorl %r10d, %r10d
  xorl %r11d, %r11d
  retq
FASTP_END leave_four

FASTP_TEXT copy_wide
/* Reads bytes 32 to 63 of the source, also if it is shorter. */
FASTP_LOCAL copy_wide
  vmovdqu 32(%rsi), %ymm0
  vmovdqu -32(%rsi,%rdx,1), %ymm1
  subq $32, %rdx
  xorl %eax, %eax
Lcopy_wide_more:
  vmovdqu (%rsi,%rax,1), %ymm0
  vmovdqu %ymm0, (%rdi,%rax,1)
  addq $32, %rax
  cmpq %rdx, %rax
  jb Lcopy_wide_more
  vmovdqu %ymm1, (%rdi,%rdx,1)
  retq
FASTP_END copy_wide

FASTP_TEXT copy_peeks
/* Reads before the source. */
FASTP_LOCAL copy_peeks
  orq -8(%rsi), %rax
  vmovdqu -32(%rsi,%rdx,1), %ymm1
  subq $32, %rdx
  xorl %eax, %eax
Lcopy_peeks_more:
  vmovdqu (%rsi,%rax,1), %ymm0
  vmovdqu %ymm0, (%rdi,%rax,1)
  addq $32, %rax
  cmpq %rdx, %rax
  jb Lcopy_peeks_more
  vmovdqu %ymm1, (%rdi,%rdx,1)
  retq
FASTP_END copy_peeks

FASTP_TEXT copy_idles
/* Copies nothing. */
FASTP_LOCAL copy_idles
  retq
FASTP_END copy_idles

FASTP_TEXT copy_touches
/* Stores to the return address without changing it. */
FASTP_LOCAL copy_touches
  orq $0, (%rsp)
  vmovdqu -32(%rsi,%rdx,1), %ymm1
  subq $32, %rdx
  xorl %eax, %eax
Lcopy_touches_more:
  vmovdqu (%rsi,%rax,1), %ymm0
  vmovdqu %ymm0, (%rdi,%rax,1)
  addq $32, %rax
  cmpq %rdx, %rax
  jb Lcopy_touches_more
  vmovdqu %ymm1, (%rdi,%rdx,1)
  retq
FASTP_END copy_touches

FASTP_TEXT copy_switches
/* Changes MXCSR and restores it. */
FASTP_LOCAL copy_switches
  stmxcsr (%rdi)
  movl $8064, 4(%rdi)
  ldmxcsr 4(%rdi)
  ldmxcsr (%rdi)
  vmovdqu -32(%rsi,%rdx,1), %ymm1
  subq $32, %rdx
  xorl %eax, %eax
Lcopy_switches_more:
  vmovdqu (%rsi,%rax,1), %ymm0
  vmovdqu %ymm0, (%rdi,%rax,1)
  addq $32, %rax
  cmpq %rdx, %rax
  jb Lcopy_switches_more
  vmovdqu %ymm1, (%rdi,%rdx,1)
  retq
FASTP_END copy_switches
