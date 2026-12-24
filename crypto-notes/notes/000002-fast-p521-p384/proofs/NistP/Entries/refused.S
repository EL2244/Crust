#include "fastp_asm.h"
/* Functions out = in + 1 on eight bytes; all but the first have one fault. */
FASTP_TEXT refused_code
FASTP_FUNC all_right
  xorl %eax, %eax
  addq (%rsi), %rax
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END all_right
FASTP_FUNC no_result
  xorl %eax, %eax
  ret
FASTP_END no_result
FASTP_FUNC wrong_result
  xorl %eax, %eax
  addq (%rsi), %rax
  addq $2, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END wrong_result
FASTP_FUNC secret_branch
  xorl %eax, %eax
  addq (%rsi), %rax
  je Lb_x
  nop
  Lb_x: addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END secret_branch
FASTP_FUNC secret_index
  xorl %eax, %eax
  addq (%rsi), %rax
  movq %rax, %rcx
  andl $7, %ecx
  movsbq (%rsi,%rcx,1), %rcx
  xorl %ecx, %ecx
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END secret_index
FASTP_FUNC plain_load
  movq (%rsi), %rax
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END plain_load
FASTP_FUNC secret_pdep_mask
  xorl %eax, %eax
  addq (%rsi), %rax
  pdepq %rax, %rax, %rcx
  xorl %ecx, %ecx
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END secret_pdep_mask
FASTP_FUNC secret_prefetch
  xorl %eax, %eax
  addq (%rsi), %rax
  prefetcht0 (%rax)
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END secret_prefetch
FASTP_FUNC secret_load_mask
  xorl %eax, %eax
  addq (%rsi), %rax
  kmovq %rax, %k1
  vmovdqu8 (%rsi), %xmm16{%k1}{z}
  kxorq %k1, %k1, %k1
  vpxorq %xmm16, %xmm16, %xmm16
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END secret_load_mask
FASTP_FUNC product_without_mxcsr
  vmovq (%rsi), %xmm0
  vpmuludq %xmm0, %xmm0, %xmm0
  vpxor %xmm0, %xmm0, %xmm0
  xorl %eax, %eax
  addq (%rsi), %rax
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END product_without_mxcsr
FASTP_FUNC left_in_register
  xorl %ecx, %ecx
  addq (%rsi), %rcx
  addq $1, %rcx
  movq %rcx, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END left_in_register
FASTP_FUNC left_in_flags
  xorl %ecx, %ecx
  addq (%rsi), %rcx
  addq $1, %rcx
  movq %rcx, (%rdi)
  movl $0, %ecx
  movl $0, %eax
  ret
FASTP_END left_in_flags
FASTP_FUNC left_in_mask
  xorl %eax, %eax
  addq (%rsi), %rax
  kmovq %rax, %k7
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END left_in_mask
FASTP_FUNC left_in_zmm31
  xorl %eax, %eax
  addq (%rsi), %rax
  vpbroadcastq %rax, %zmm31
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END left_in_zmm31
FASTP_FUNC left_in_upper_half
  xorl %eax, %eax
  addq (%rsi), %rax
  vpbroadcastq %rax, %ymm1
  pxor %xmm1, %xmm1
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END left_in_upper_half
FASTP_FUNC left_on_stack
  xorl %eax, %eax
  addq (%rsi), %rax
  movq %rax, -16(%rsp)
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END left_on_stack
FASTP_FUNC left_in_status
  xorl %eax, %eax
  addq (%rsi), %rax
  addq $1, %rax
  movq %rax, (%rdi)
  testq %rsp, %rsp
  ret
FASTP_END left_in_status
FASTP_FUNC rbx_changed
  xorl %ebx, %ebx
  xorl %eax, %eax
  addq (%rsi), %rax
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END rbx_changed
FASTP_FUNC mxcsr_changed
  movl $8127, -8(%rsp)
  ldmxcsr -8(%rsp)
  xorl %eax, %eax
  addq (%rsi), %rax
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END mxcsr_changed
FASTP_FUNC read_past_input
  xorl %eax, %eax
  addq (%rsi), %rax
  cmpq 1(%rsi), %rax
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END read_past_input
FASTP_FUNC store_to_input
  xorl %eax, %eax
  addq (%rsi), %rax
  movq %rax, (%rsi)
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END store_to_input
FASTP_FUNC store_below_stack
  xorl %eax, %eax
  movq %rax, -72(%rsp)
  addq (%rsi), %rax
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  ret
FASTP_END store_below_stack
FASTP_FUNC store_to_return_address
  xorl %eax, %eax
  addq (%rsi), %rax
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  addq $0, (%rsp)
  xorl %eax, %eax
  ret
FASTP_END store_to_return_address
FASTP_FUNC no_return
  xorl %eax, %eax
  addq (%rsi), %rax
  addq $1, %rax
  movq %rax, (%rdi)
  xorl %eax, %eax
  addq $8, %rsp
  ud2
FASTP_END no_return
