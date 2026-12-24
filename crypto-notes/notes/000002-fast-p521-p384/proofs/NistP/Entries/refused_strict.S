#include "fastp_asm.h"
/* Functions out = in + 1 on eight bytes that break one rule of Strict or Ordered, with three that break none. */
FASTP_TEXT refused_code
FASTP_FUNC strict_right
  xorl %ecx, %ecx
  addq (%rsi), %rcx
  addq $1, %rcx
  movq %rcx, (%rdi)
  xorl %ecx, %ecx
  xorl %eax, %eax
  ret
FASTP_END strict_right
FASTP_FUNC input_read_twice
  xorl %ecx, %ecx
  cmpq (%rsi), %rcx
  xorl %ecx, %ecx
  addq (%rsi), %rcx
  addq $1, %rcx
  movq %rcx, (%rdi)
  xorl %ecx, %ecx
  xorl %eax, %eax
  ret
FASTP_END input_read_twice
FASTP_FUNC output_written_twice
  xorl %ecx, %ecx
  addq (%rsi), %rcx
  addq $1, %rcx
  movq %rcx, (%rdi)
  movq %rcx, (%rdi)
  xorl %ecx, %ecx
  xorl %eax, %eax
  ret
FASTP_END output_written_twice
FASTP_FUNC output_read
  xorl %ecx, %ecx
  addq (%rsi), %rcx
  addq $1, %rcx
  cmpq (%rdi), %rcx
  movq %rcx, (%rdi)
  xorl %ecx, %ecx
  xorl %eax, %eax
  ret
FASTP_END output_read
FASTP_FUNC upper_half_dirty
  xorl %ecx, %ecx
  addq (%rsi), %rcx
  addq $1, %rcx
  movq %rcx, (%rdi)
  vpxor %ymm1, %ymm1, %ymm1
  xorl %ecx, %ecx
  xorl %eax, %eax
  ret
FASTP_END upper_half_dirty
FASTP_FUNC flags_not_cleared
  xorl %ecx, %ecx
  addq (%rsi), %rcx
  addq $1, %rcx
  movq %rcx, (%rdi)
  xorl %ecx, %ecx
  xorl %eax, %eax
  testq %rsp, %rsp
  ret
FASTP_END flags_not_cleared
FASTP_FUNC below_red_zone
  xorl %ecx, %ecx
  addq (%rsi), %rcx
  addq $1, %rcx
  movq %rcx, (%rdi)
  xorl %eax, %eax
  movq %rax, -136(%rsp)
  addq -136(%rsp), %rax
  xorl %ecx, %ecx
  ret
FASTP_END below_red_zone
FASTP_FUNC return_without_call
  xorl %ecx, %ecx
  addq (%rsi), %rcx
  addq $1, %rcx
  movq %rcx, (%rdi)
  leaq Ls_x(%rip), %rcx
  pushq %rcx
  ret
  Ls_x: xorl %ecx, %ecx
  xorl %eax, %eax
  ret
FASTP_END return_without_call
FASTP_FUNC page_skipped
  xorl %ecx, %ecx
  addq (%rsi), %rcx
  addq $1, %rcx
  movq %rcx, (%rdi)
  xorl %ecx, %ecx
  movq %rcx, -4104(%rsp)
  xorl %eax, %eax
  ret
FASTP_END page_skipped
FASTP_FUNC stack_pointer_skips_page
  xorl %ecx, %ecx
  addq (%rsi), %rcx
  addq $1, %rcx
  movq %rcx, (%rdi)
  leaq -4104(%rsp), %rsp
  leaq 4104(%rsp), %rsp
  xorl %ecx, %ecx
  xorl %eax, %eax
  ret
FASTP_END stack_pointer_skips_page
FASTP_FUNC fences_right
  xorl %ecx, %ecx
  addq (%rsi), %rcx
  addq $1, %rcx
  stmxcsr -8(%rsp)
  movl $8127, -16(%rsp)
  ldmxcsr -16(%rsp)
  lfence
  vmovq %rcx, %xmm0
  vpmuludq %xmm0, %xmm0, %xmm0
  vpxor %xmm0, %xmm0, %xmm0
  lfence
  ldmxcsr -8(%rsp)
  movq %rcx, (%rdi)
  xorl %ecx, %ecx
  xorl %eax, %eax
  ret
FASTP_END fences_right
FASTP_FUNC first_fence_missing
  xorl %ecx, %ecx
  addq (%rsi), %rcx
  addq $1, %rcx
  stmxcsr -8(%rsp)
  movl $8127, -16(%rsp)
  ldmxcsr -16(%rsp)
  vmovq %rcx, %xmm0
  vpmuludq %xmm0, %xmm0, %xmm0
  vpxor %xmm0, %xmm0, %xmm0
  lfence
  ldmxcsr -8(%rsp)
  movq %rcx, (%rdi)
  xorl %ecx, %ecx
  xorl %eax, %eax
  ret
FASTP_END first_fence_missing
FASTP_FUNC second_fence_missing
  xorl %ecx, %ecx
  addq (%rsi), %rcx
  addq $1, %rcx
  stmxcsr -8(%rsp)
  movl $8127, -16(%rsp)
  ldmxcsr -16(%rsp)
  lfence
  vmovq %rcx, %xmm0
  vpmuludq %xmm0, %xmm0, %xmm0
  vpxor %xmm0, %xmm0, %xmm0
  ldmxcsr -8(%rsp)
  movq %rcx, (%rdi)
  xorl %ecx, %ecx
  xorl %eax, %eax
  ret
FASTP_END second_fence_missing
FASTP_FUNC loaded_pointer
  xorl %ecx, %ecx
  addq (%rsi), %rcx
  addq $1, %rcx
  movq %rdi, -8(%rsp)
  movq -8(%rsp), %rdx
  movq %rcx, (%rdx)
  xorl %ecx, %ecx
  xorl %eax, %eax
  ret
FASTP_END loaded_pointer
FASTP_FUNC loaded_pointer_fenced
  xorl %ecx, %ecx
  addq (%rsi), %rcx
  addq $1, %rcx
  movq %rdi, -8(%rsp)
  movq -8(%rsp), %rdx
  lfence
  movq %rcx, (%rdx)
  xorl %ecx, %ecx
  xorl %eax, %eax
  ret
FASTP_END loaded_pointer_fenced
