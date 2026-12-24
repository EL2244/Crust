#include "fastp_asm.h"
/* Units that add cells 1 and 2 of a space into cell 0; all but the first have one fault. */
FASTP_TEXT refused_code
FASTP_FUNC all_right
  movq 8(%rsp), %rax
  vmovq 8(%rax), %xmm0
  vmovq 16(%rax), %xmm1
  vpaddq %xmm1, %xmm0, %xmm0
  vmovq %xmm0, (%rax)
  vzeroupper
  ret
FASTP_END all_right
FASTP_FUNC no_result
  movq 8(%rsp), %rax
  vmovq 8(%rax), %xmm0
  vmovq 16(%rax), %xmm1
  vpaddq %xmm1, %xmm0, %xmm0
  vzeroupper
  ret
FASTP_END no_result
FASTP_FUNC wrong_result
  movq 8(%rsp), %rax
  vmovq 8(%rax), %xmm0
  vmovq 16(%rax), %xmm1
  vpsubq %xmm1, %xmm0, %xmm0
  vmovq %xmm0, (%rax)
  vzeroupper
  ret
FASTP_END wrong_result
FASTP_FUNC out_of_range
  movq 8(%rsp), %rax
  vmovq 8(%rax), %xmm0
  vmovq 16(%rax), %xmm1
  vpaddq %xmm1, %xmm0, %xmm0
  vmovq %xmm0, %rcx
  addq $388, %rcx
  vmovq %rcx, %xmm0
  vmovq %xmm0, (%rax)
  vzeroupper
  ret
FASTP_END out_of_range
FASTP_FUNC secret_branch
  movq 8(%rsp), %rax
  vmovq 8(%rax), %xmm0
  vmovq 16(%rax), %xmm1
  cmpq $0, 8(%rax)
  je Lb_x
  nop
  Lb_x: nop
  vpaddq %xmm1, %xmm0, %xmm0
  vmovq %xmm0, (%rax)
  vzeroupper
  ret
FASTP_END secret_branch
FASTP_FUNC secret_index
  movq 8(%rsp), %rax
  vmovq 8(%rax), %xmm0
  vmovq 16(%rax), %xmm1
  vmovq %xmm0, %rcx
  andl $1, %ecx
  vmovq (%rax,%rcx,8), %xmm2
  vpaddq %xmm1, %xmm0, %xmm0
  vmovq %xmm0, (%rax)
  vzeroupper
  ret
FASTP_END secret_index
FASTP_FUNC plain_load
  movq 8(%rsp), %rax
  vmovq 8(%rax), %xmm0
  vmovq 16(%rax), %xmm1
  movq 8(%rax), %rcx
  vpaddq %xmm1, %xmm0, %xmm0
  vmovq %xmm0, (%rax)
  vzeroupper
  ret
FASTP_END plain_load
FASTP_FUNC product_without_mxcsr
  movq 8(%rsp), %rax
  vmovq 8(%rax), %xmm0
  vmovq 16(%rax), %xmm1
  vpmuludq %xmm1, %xmm0, %xmm2
  vpaddq %xmm1, %xmm0, %xmm0
  vmovq %xmm0, (%rax)
  vzeroupper
  ret
FASTP_END product_without_mxcsr
FASTP_FUNC bp_changed
  movq 8(%rsp), %rax
  vmovq 8(%rax), %xmm0
  vmovq 16(%rax), %xmm1
  xorl %ebp, %ebp
  vpaddq %xmm1, %xmm0, %xmm0
  vmovq %xmm0, (%rax)
  vzeroupper
  ret
FASTP_END bp_changed
FASTP_FUNC upper_half_left
  movq 8(%rsp), %rax
  vmovq 8(%rax), %xmm0
  vmovq 16(%rax), %xmm1
  vpaddq %xmm1, %xmm0, %xmm0
  vmovq %xmm0, (%rax)
  ret
FASTP_END upper_half_left
FASTP_FUNC source_changed
  movq 8(%rsp), %rax
  vmovq 8(%rax), %xmm0
  vmovq 16(%rax), %xmm1
  movq $7, 16(%rax)
  vpaddq %xmm1, %xmm0, %xmm0
  vmovq %xmm0, (%rax)
  vzeroupper
  ret
FASTP_END source_changed
FASTP_FUNC neighbour_changed
  movq 8(%rsp), %rax
  vmovq 8(%rax), %xmm0
  vmovq 16(%rax), %xmm1
  movq $7, 24(%rax)
  vpaddq %xmm1, %xmm0, %xmm0
  vmovq %xmm0, (%rax)
  vzeroupper
  ret
FASTP_END neighbour_changed
FASTP_FUNC read_past_task
  movq 8(%rsp), %rax
  vmovq 8(%rax), %xmm0
  vmovq 16(%rax), %xmm1
  vmovq 24(%rax), %xmm2
  vpaddq %xmm1, %xmm0, %xmm0
  vmovq %xmm0, (%rax)
  vzeroupper
  ret
FASTP_END read_past_task
FASTP_FUNC store_below_stack
  movq 8(%rsp), %rax
  vmovq 8(%rax), %xmm0
  vmovq 16(%rax), %xmm1
  movq $7, -8(%rsp)
  vpaddq %xmm1, %xmm0, %xmm0
  vmovq %xmm0, (%rax)
  vzeroupper
  ret
FASTP_END store_below_stack
FASTP_FUNC argument_changed
  movq 8(%rsp), %rax
  vmovq 8(%rax), %xmm0
  vmovq 16(%rax), %xmm1
  movq $7, 8(%rsp)
  vpaddq %xmm1, %xmm0, %xmm0
  vmovq %xmm0, (%rax)
  vzeroupper
  ret
FASTP_END argument_changed
FASTP_FUNC no_return
  movq 8(%rsp), %rax
  vmovq 8(%rax), %xmm0
  vmovq 16(%rax), %xmm1
  vpaddq %xmm1, %xmm0, %xmm0
  vmovq %xmm0, (%rax)
  vzeroupper
  ud2
FASTP_END no_return
