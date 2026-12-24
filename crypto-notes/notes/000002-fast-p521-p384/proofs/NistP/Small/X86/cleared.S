#include "fastp_asm.h"
/* Calls out = in0 + 1 on eight bytes, with the arguments of a machine; each clears slots and registers; all but the first have one fault. */
FASTP_TEXT cleared_code
FASTP_FUNC all_right
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END all_right
FASTP_FUNC no_result
  call Lc_clear
  xorl %eax, %eax
  jmp Ld_all
FASTP_END no_result
FASTP_FUNC wrong_result
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  addq $2, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END wrong_result
FASTP_FUNC secret_branch
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  je Lb_x
  nop
  jmp Lb_y
Lb_x:
  nop
  nop
Lb_y:
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END secret_branch
FASTP_FUNC plain_load
  call Lc_clear
  movq (%rcx), %rax
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END plain_load
FASTP_FUNC secret_index
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  movzbl %al, %edx
  addq (%rsi,%rdx,8), %r10
  xorl %edx, %edx
  xorl %r10d, %r10d
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END secret_index
FASTP_FUNC secret_prefetch
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  prefetcht1 (%rsi,%rax,1)
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END secret_prefetch
FASTP_FUNC table_branch
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  xorl %r10d, %r10d
  addq (%rdx), %r10
  je Lt_x
  nop
  jmp Lt_y
Lt_x:
  nop
  nop
Lt_y:
  xorl %r10d, %r10d
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END table_branch
FASTP_FUNC left_in_register
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  movq %rax, %rdx
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_rest
FASTP_END left_in_register
FASTP_FUNC left_in_flags
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  addq $1, %rax
  movq %rax, (%r9)
  cmpq $1, %rax
  movl $0, %eax
  jmp Ld_all
FASTP_END left_in_flags
FASTP_FUNC left_in_vector
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  vmovq %rax, %xmm7
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END left_in_vector
FASTP_FUNC left_in_slot
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  movq %rax, (%rsi)
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END left_in_slot
FASTP_FUNC left_in_field
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  movq %rax, 4096(%rsi)
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END left_in_field
FASTP_FUNC left_on_stack
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  movq %rax, -16(%rsp)
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END left_on_stack
FASTP_FUNC left_in_status
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  addq $1, %rax
  movq %rax, (%r9)
  testq %rsp, %rsp
  jmp Ld_all
FASTP_END left_in_status
FASTP_FUNC rbx_changed
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  xorl %ebx, %ebx
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END rbx_changed
FASTP_FUNC store_to_input
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  movq %r9, (%rcx)
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END store_to_input
FASTP_FUNC store_to_tables
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  movq %r9, (%rdx)
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END store_to_tables
FASTP_FUNC read_past_input
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  addq 8(%rcx), %r10
  xorl %r10d, %r10d
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END read_past_input
FASTP_FUNC store_below_stack
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  movq %r9, -32(%rsp)
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END store_below_stack
FASTP_FUNC slot_not_zero
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  movq %r9, (%rsi)
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END slot_not_zero
FASTP_FUNC no_return
  int3
FASTP_END no_return
FASTP_FUNC branch_to_next
  call Lc_clear
  xorl %eax, %eax
  addq (%rcx), %rax
  je Lx_x
Lx_x:
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END branch_to_next
FASTP_FUNC not_cleared
  vzeroall
  xorl %eax, %eax
  addq (%rcx), %rax
  addq $1, %rax
  movq %rax, (%r9)
  xorl %eax, %eax
  jmp Ld_all
FASTP_END not_cleared
FASTP_FUNC clear_all
Lc_clear:
  vzeroall
  vpxord %xmm16, %xmm16, %xmm16
  vpxord %xmm17, %xmm17, %xmm17
  vpxord %xmm18, %xmm18, %xmm18
  vpxord %xmm19, %xmm19, %xmm19
  vpxord %xmm20, %xmm20, %xmm20
  vpxord %xmm21, %xmm21, %xmm21
  vpxord %xmm22, %xmm22, %xmm22
  vpxord %xmm23, %xmm23, %xmm23
  vpxord %xmm24, %xmm24, %xmm24
  vpxord %xmm25, %xmm25, %xmm25
  vpxord %xmm26, %xmm26, %xmm26
  vpxord %xmm27, %xmm27, %xmm27
  vpxord %xmm28, %xmm28, %xmm28
  vpxord %xmm29, %xmm29, %xmm29
  vpxord %xmm30, %xmm30, %xmm30
  vpxord %xmm31, %xmm31, %xmm31
  kxorw %k0, %k0, %k0
  kxorw %k1, %k1, %k1
  kxorw %k2, %k2, %k2
  kxorw %k3, %k3, %k3
  kxorw %k4, %k4, %k4
  kxorw %k5, %k5, %k5
  kxorw %k6, %k6, %k6
  kxorw %k7, %k7, %k7
  vmovdqu64 %zmm0, 0(%rsi)
  vmovdqu64 %zmm0, 64(%rsi)
  vmovdqu64 %zmm0, 128(%rsi)
  vmovdqu64 %zmm0, 192(%rsi)
  vmovdqu64 %zmm0, 256(%rsi)
  vmovdqu64 %zmm0, 320(%rsi)
  vmovdqu64 %zmm0, 384(%rsi)
  vmovdqu64 %zmm0, 448(%rsi)
  vmovdqu64 %zmm0, 512(%rsi)
  vmovdqu64 %zmm0, 576(%rsi)
  vmovdqu64 %zmm0, 640(%rsi)
  vmovdqu64 %zmm0, 704(%rsi)
  vmovdqu64 %zmm0, 768(%rsi)
  vmovdqu64 %zmm0, 832(%rsi)
  vmovdqu64 %zmm0, 896(%rsi)
  vmovdqu64 %zmm0, 960(%rsi)
  vmovdqu64 %zmm0, 1024(%rsi)
  vmovdqu64 %zmm0, 1088(%rsi)
  vmovdqu64 %zmm0, 1152(%rsi)
  vmovdqu64 %zmm0, 1216(%rsi)
  vmovdqu64 %zmm0, 1280(%rsi)
  vmovdqu64 %zmm0, 1344(%rsi)
  vmovdqu64 %zmm0, 1408(%rsi)
  vmovdqu64 %zmm0, 1472(%rsi)
  vmovdqu64 %zmm0, 1536(%rsi)
  vmovdqu64 %zmm0, 1600(%rsi)
  vmovdqu64 %zmm0, 1664(%rsi)
  vmovdqu64 %zmm0, 1728(%rsi)
  vmovdqu64 %zmm0, 1792(%rsi)
  vmovdqu64 %zmm0, 1856(%rsi)
  vmovdqu64 %zmm0, 1920(%rsi)
  vmovdqu64 %zmm0, 1984(%rsi)
  vmovdqu64 %zmm0, 2048(%rsi)
  vmovdqu64 %zmm0, 2112(%rsi)
  vmovdqu64 %zmm0, 2176(%rsi)
  vmovdqu64 %zmm0, 2240(%rsi)
  vmovdqu64 %zmm0, 2304(%rsi)
  vmovdqu64 %zmm0, 2368(%rsi)
  vmovdqu64 %zmm0, 2432(%rsi)
  vmovdqu64 %zmm0, 2496(%rsi)
  vmovdqu64 %zmm0, 2560(%rsi)
  vmovdqu64 %zmm0, 2624(%rsi)
  vmovdqu64 %zmm0, 2688(%rsi)
  vmovdqu64 %zmm0, 2752(%rsi)
  vmovdqu64 %zmm0, 2816(%rsi)
  vmovdqu64 %zmm0, 2880(%rsi)
  vmovdqu64 %zmm0, 2944(%rsi)
  vmovdqu64 %zmm0, 3008(%rsi)
  vmovdqu64 %zmm0, 3072(%rsi)
  vmovdqu64 %zmm0, 3136(%rsi)
  vmovdqu64 %zmm0, 3200(%rsi)
  vmovdqu64 %zmm0, 3264(%rsi)
  vmovdqu64 %zmm0, 3328(%rsi)
  vmovdqu64 %zmm0, 3392(%rsi)
  vmovdqu64 %zmm0, 3456(%rsi)
  vmovdqu64 %zmm0, 3520(%rsi)
  vmovdqu64 %zmm0, 3584(%rsi)
  vmovdqu64 %zmm0, 3648(%rsi)
  vmovdqu64 %zmm0, 3712(%rsi)
  vmovdqu64 %zmm0, 3776(%rsi)
  vmovdqu64 %zmm0, 3840(%rsi)
  vmovdqu64 %zmm0, 3904(%rsi)
  vmovdqu64 %zmm0, 3968(%rsi)
  ret
FASTP_END clear_all
FASTP_FUNC done_all
Ld_all:
  movl $0, %edx
Ld_rest:
  movl $0, %ecx
  movl $0, %esi
  movl $0, %edi
  movl $0, %r8d
  movl $0, %r9d
  movl $0, %r10d
  movl $0, %r11d
  ret
FASTP_END done_all
