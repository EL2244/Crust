#include "fastp_asm.h"
FASTP_TEXT cut_text
  .p2align 6, 0xcc
  .p2align 4
Lfastp384_comb:
#@ stack 12912
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %r14
  movq %rdi, %r12
  movq %rsp, %r13
  subq $12768, %rsp
  andq $-32, %rsp
  leaq 8736(%rsp), %r14
  xorl %ebp, %ebp
  movq $0xf0f0f0f0f0f0f0f0, %rax
  kmovq %rax, %k2
  leaq Lfastp384_comb(%rip), %rax
  movl $18, %r10d
Lfastp384_comb_calls:
  prefetcht1 (%rax)
  prefetcht1 64(%rax)
  subq $-128, %rax
  decl %r10d
  jne Lfastp384_comb_calls
  leaq Lu_ifma384lanes0(%rip), %rax
  movl $28, %r10d
Lfastp384_comb_texts:
  prefetcht1 (%rax)
  prefetcht1 64(%rax)
  subq $-128, %rax
  decl %r10d
  jne Lfastp384_comb_texts
  xorl %eax, %eax
  vmovq 0(%rsi), %xmm0
  vmovq %xmm0, %rcx
  movq $0x8989f34a999d6b46, %rax
  adcq %rcx, %rax
  movq %rax, 0(%rsp)
  vmovq 8(%rsi), %xmm0
  vmovq %xmm0, %rcx
  movq $0x53f2f926dba7ac42, %rax
  adcq %rcx, %rax
  movq %rax, 8(%rsp)
  vmovq 16(%rsi), %xmm0
  vmovq %xmm0, %rcx
  movq $0x1c4e593f05e46910, %rax
  adcq %rcx, %rax
  movq %rax, 16(%rsp)
  vmovq 24(%rsi), %xmm0
  vmovq %xmm0, %rcx
  movq $0x00, %rax
  adcq %rcx, %rax
  movq %rax, 24(%rsp)
  vmovq 32(%rsi), %xmm0
  vmovq %xmm0, %rcx
  movq $0x00, %rax
  adcq %rcx, %rax
  movq %rax, 32(%rsp)
  vmovq 40(%rsi), %xmm0
  vmovq %xmm0, %rcx
  movq $0x00, %rax
  adcq %rcx, %rax
  movq %rax, 40(%rsp)
  movl $0, %eax
  movq %rax, 48(%rsp)
  xorl %ecx, %ecx
  vpbroadcastq 0(%rsp), %ymm0
  vmovdqu Lu_wide+29888(%rip), %ymm1
  vpsrlvq %ymm1, %ymm0, %ymm2
  vpbroadcastq Lu_constants+1480(%rip), %ymm3
  vpandq %ymm3, %ymm2, %ymm2
  vpxorq %xmm4, %xmm4, %xmm4
  vpbroadcastq Lu_constants+1488(%rip), %ymm5
  vpmadd52luq %ymm5, %ymm2, %ymm4
  vpsrlq $28, %ymm4, %ymm2
  vmovdqu Lu_wide+39456(%rip), %ymm4
  vpsrlvq %ymm4, %ymm0, %ymm6
  vpbroadcastq Lu_constants+208(%rip), %ymm7
  vpandq %ymm7, %ymm6, %ymm6
  vpsubq %ymm7, %ymm6, %ymm6
  vpbroadcastq Lu_constants+1496(%rip), %ymm8
  vpternlogq $40, %ymm8, %ymm6, %ymm2
  vmovdqu Lu_wide+39488(%rip), %ymm9
  vpternlogq $60, %ymm9, %ymm9, %ymm6
  vmovdqu64 %ymm6, 640(%rsp)
  vpbroadcastq 6(%rsp), %ymm6
  vpsrlvq %ymm1, %ymm6, %ymm10
  vpandq %ymm3, %ymm10, %ymm10
  vpxorq %xmm11, %xmm11, %xmm11
  vpmadd52luq %ymm5, %ymm10, %ymm11
  vpsrlq $28, %ymm11, %ymm10
  vpsrlvq %ymm4, %ymm6, %ymm11
  vpandq %ymm7, %ymm11, %ymm11
  vpsubq %ymm7, %ymm11, %ymm11
  vpternlogq $40, %ymm8, %ymm11, %ymm10
  vpternlogq $60, %ymm9, %ymm9, %ymm11
  vmovdqu64 %ymm11, 672(%rsp)
  vpbroadcastq 12(%rsp), %ymm11
  vpsrlvq %ymm1, %ymm11, %ymm12
  vpandq %ymm3, %ymm12, %ymm12
  vpxorq %xmm13, %xmm13, %xmm13
  vpmadd52luq %ymm5, %ymm12, %ymm13
  vpsrlq $28, %ymm13, %ymm12
  vpsrlvq %ymm4, %ymm11, %ymm13
  vpandq %ymm7, %ymm13, %ymm13
  vpsubq %ymm7, %ymm13, %ymm13
  vpternlogq $40, %ymm8, %ymm13, %ymm12
  vpternlogq $60, %ymm9, %ymm9, %ymm13
  vmovdqu64 %ymm13, 704(%rsp)
  vpbroadcastq 18(%rsp), %ymm13
  vpsrlvq %ymm1, %ymm13, %ymm14
  vpandq %ymm3, %ymm14, %ymm14
  vpxorq %xmm15, %xmm15, %xmm15
  vpmadd52luq %ymm5, %ymm14, %ymm15
  vpsrlq $28, %ymm15, %ymm14
  vpsrlvq %ymm4, %ymm13, %ymm15
  vpandq %ymm7, %ymm15, %ymm15
  vpsubq %ymm7, %ymm15, %ymm15
  vpternlogq $40, %ymm8, %ymm15, %ymm14
  vpternlogq $60, %ymm9, %ymm9, %ymm15
  vmovdqu64 %ymm15, 736(%rsp)
  vpbroadcastq 24(%rsp), %ymm15
  vpsrlvq %ymm1, %ymm15, %ymm16
  vpandq %ymm3, %ymm16, %ymm16
  vpxorq %xmm17, %xmm17, %xmm17
  vpmadd52luq %ymm5, %ymm16, %ymm17
  vpsrlq $28, %ymm17, %ymm16
  vpsrlvq %ymm4, %ymm15, %ymm17
  vpandq %ymm7, %ymm17, %ymm17
  vpsubq %ymm7, %ymm17, %ymm17
  vpternlogq $40, %ymm8, %ymm17, %ymm16
  vpternlogq $60, %ymm9, %ymm9, %ymm17
  vmovdqu64 %ymm17, 768(%rsp)
  vpbroadcastq 30(%rsp), %ymm17
  vpsrlvq %ymm1, %ymm17, %ymm18
  vpandq %ymm3, %ymm18, %ymm18
  vpxorq %xmm19, %xmm19, %xmm19
  vpmadd52luq %ymm5, %ymm18, %ymm19
  vpsrlq $28, %ymm19, %ymm18
  vpsrlvq %ymm4, %ymm17, %ymm19
  vpandq %ymm7, %ymm19, %ymm19
  vpsubq %ymm7, %ymm19, %ymm19
  vpternlogq $40, %ymm8, %ymm19, %ymm18
  vpternlogq $60, %ymm9, %ymm9, %ymm19
  vmovdqu64 %ymm19, 800(%rsp)
  vpbroadcastq 36(%rsp), %ymm19
  vpsrlvq %ymm1, %ymm19, %ymm20
  vpandq %ymm3, %ymm20, %ymm20
  vpxorq %xmm21, %xmm21, %xmm21
  vpmadd52luq %ymm5, %ymm20, %ymm21
  vpsrlq $28, %ymm21, %ymm20
  vpsrlvq %ymm4, %ymm19, %ymm21
  vpandq %ymm7, %ymm21, %ymm21
  vpsubq %ymm7, %ymm21, %ymm21
  vpternlogq $40, %ymm8, %ymm21, %ymm20
  vpternlogq $60, %ymm9, %ymm9, %ymm21
  vmovdqu64 %ymm21, 832(%rsp)
  vpbroadcastq 42(%rsp), %ymm21
  vpsrlvq %ymm1, %ymm21, %ymm1
  vpandq %ymm3, %ymm1, %ymm1
  vpxorq %xmm22, %xmm22, %xmm22
  vpmadd52luq %ymm5, %ymm1, %ymm22
  vpsrlq $28, %ymm22, %ymm1
  vpsrlvq %ymm4, %ymm21, %ymm4
  vpandq %ymm7, %ymm4, %ymm4
  vpsubq %ymm7, %ymm4, %ymm4
  vpternlogq $40, %ymm8, %ymm4, %ymm1
  vpternlogq $60, %ymm9, %ymm9, %ymm4
  vmovdqu64 %ymm4, 864(%rsp)
  vmovdqu Lu_wide+29920(%rip), %ymm4
  vpsrlvq %ymm4, %ymm0, %ymm9
  vpandq %ymm3, %ymm9, %ymm9
  vpxorq %xmm22, %xmm22, %xmm22
  vpmadd52luq %ymm5, %ymm9, %ymm22
  vpsrlq $28, %ymm22, %ymm9
  vmovdqu64 Lu_wide+39520(%rip), %ymm22
  vpsrlvq %ymm22, %ymm0, %ymm0
  vpandq %ymm7, %ymm0, %ymm0
  vpsubq %ymm7, %ymm0, %ymm0
  vpternlogq $40, %ymm8, %ymm0, %ymm9
  vmovdqu64 Lu_wide+39552(%rip), %ymm23
  vpternlogq $60, %ymm23, %ymm23, %ymm0
  vmovdqu64 %ymm0, 896(%rsp)
  vpsllq $32, %ymm9, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vpshufd $216, %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rsp)
  vpsrlvq %ymm4, %ymm6, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpxorq %xmm2, %xmm2, %xmm2
  vpmadd52luq %ymm5, %ymm0, %ymm2
  vpsrlq $28, %ymm2, %ymm0
  vpsrlvq %ymm22, %ymm6, %ymm2
  vpandq %ymm7, %ymm2, %ymm2
  vpsubq %ymm7, %ymm2, %ymm2
  vpternlogq $40, %ymm8, %ymm2, %ymm0
  vpternlogq $60, %ymm23, %ymm23, %ymm2
  vmovdqu64 %ymm2, 928(%rsp)
  vpsllq $32, %ymm0, %ymm0
  vpaddq %ymm0, %ymm10, %ymm0
  vpshufd $216, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rsp)
  vpsrlvq %ymm4, %ymm11, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpxorq %xmm2, %xmm2, %xmm2
  vpmadd52luq %ymm5, %ymm0, %ymm2
  vpsrlq $28, %ymm2, %ymm0
  vpsrlvq %ymm22, %ymm11, %ymm2
  vpandq %ymm7, %ymm2, %ymm2
  vpsubq %ymm7, %ymm2, %ymm2
  vpternlogq $40, %ymm8, %ymm2, %ymm0
  vpternlogq $60, %ymm23, %ymm23, %ymm2
  vmovdqu64 %ymm2, 960(%rsp)
  vpsllq $32, %ymm0, %ymm0
  vpaddq %ymm0, %ymm12, %ymm0
  vpshufd $216, %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rsp)
  vpsrlvq %ymm4, %ymm13, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpxorq %xmm2, %xmm2, %xmm2
  vpmadd52luq %ymm5, %ymm0, %ymm2
  vpsrlq $28, %ymm2, %ymm0
  vpsrlvq %ymm22, %ymm13, %ymm2
  vpandq %ymm7, %ymm2, %ymm2
  vpsubq %ymm7, %ymm2, %ymm2
  vpternlogq $40, %ymm8, %ymm2, %ymm0
  vpternlogq $60, %ymm23, %ymm23, %ymm2
  vmovdqu64 %ymm2, 992(%rsp)
  vpsllq $32, %ymm0, %ymm0
  vpaddq %ymm0, %ymm14, %ymm0
  vpshufd $216, %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rsp)
  vpsrlvq %ymm4, %ymm15, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpxorq %xmm2, %xmm2, %xmm2
  vpmadd52luq %ymm5, %ymm0, %ymm2
  vpsrlq $28, %ymm2, %ymm0
  vpsrlvq %ymm22, %ymm15, %ymm2
  vpandq %ymm7, %ymm2, %ymm2
  vpsubq %ymm7, %ymm2, %ymm2
  vpternlogq $40, %ymm8, %ymm2, %ymm0
  vpternlogq $60, %ymm23, %ymm23, %ymm2
  vmovdqu64 %ymm2, 1024(%rsp)
  vpsllq $32, %ymm0, %ymm0
  vpaddq %ymm0, %ymm16, %ymm0
  vpshufd $216, %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rsp)
  vpsrlvq %ymm4, %ymm17, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpxorq %xmm2, %xmm2, %xmm2
  vpmadd52luq %ymm5, %ymm0, %ymm2
  vpsrlq $28, %ymm2, %ymm0
  vpsrlvq %ymm22, %ymm17, %ymm2
  vpandq %ymm7, %ymm2, %ymm2
  vpsubq %ymm7, %ymm2, %ymm2
  vpternlogq $40, %ymm8, %ymm2, %ymm0
  vpternlogq $60, %ymm23, %ymm23, %ymm2
  vmovdqu64 %ymm2, 1056(%rsp)
  vpsllq $32, %ymm0, %ymm0
  vpaddq %ymm0, %ymm18, %ymm0
  vpshufd $216, %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rsp)
  vpsrlvq %ymm4, %ymm19, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpxorq %xmm2, %xmm2, %xmm2
  vpmadd52luq %ymm5, %ymm0, %ymm2
  vpsrlq $28, %ymm2, %ymm0
  vpsrlvq %ymm22, %ymm19, %ymm2
  vpandq %ymm7, %ymm2, %ymm2
  vpsubq %ymm7, %ymm2, %ymm2
  vpternlogq $40, %ymm8, %ymm2, %ymm0
  vpternlogq $60, %ymm23, %ymm23, %ymm2
  vmovdqu64 %ymm2, 1088(%rsp)
  vpsllq $32, %ymm0, %ymm0
  vpaddq %ymm0, %ymm20, %ymm0
  vpshufd $216, %ymm0, %ymm0
  vmovdqu64 %ymm0, 320(%rsp)
  vpsrlvq %ymm4, %ymm21, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpxorq %xmm2, %xmm2, %xmm2
  vpmadd52luq %ymm5, %ymm0, %ymm2
  vpsrlq $28, %ymm2, %ymm0
  vpsrlvq %ymm22, %ymm21, %ymm2
  vpandq %ymm7, %ymm2, %ymm2
  vpsubq %ymm7, %ymm2, %ymm2
  vpternlogq $40, %ymm8, %ymm2, %ymm0
  vpternlogq $60, %ymm23, %ymm23, %ymm2
  vmovdqu64 %ymm2, 1120(%rsp)
  vpsllq $32, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vpshufd $216, %ymm0, %ymm0
  vmovdqu64 %ymm0, 352(%rsp)
  leaq Lu_ifma384lanes2(%rip), %r10
Lfastp384_comb_steps:
  leaq 1184(%rsp), %rdi
  leaq 1440(%rsp), %rbx
  leaq 1696(%rsp), %r9
  leaq 1952(%rsp), %r11
  leaq Lu_ifma384lanes0_comb+6144(%rip), %rsi
  leaq 192(%rsp), %rdx
  call Lu_ifma384lanes0
  leaq 2208(%rsp), %rdi
  leaq 2464(%rsp), %rbx
  leaq 2720(%rsp), %r9
  leaq 2976(%rsp), %r11
  leaq Lu_ifma384lanes0_comb+0(%rip), %rsi
  leaq 128(%rsp), %rdx
Lu_calls1:
  prefetcht1 Lu_calls1+512(%rip)
  call Lu_ifma384lanes0
  leaq 3232(%rsp), %rdi
  leaq 3488(%rsp), %rbx
  leaq 3744(%rsp), %r9
  leaq 4000(%rsp), %r11
  leaq Lu_ifma384lanes0_comb+12288(%rip), %rsi
  leaq 256(%rsp), %rdx
  call Lu_ifma384lanes0
  leaq 4256(%rsp), %rdi
  leaq 1696(%rsp), %rsi
  leaq 2720(%rsp), %rdx
Lu_calls2:
  prefetcht1 Lu_calls2+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 4512(%rsp), %rdi
  leaq 4768(%rsp), %rbx
  leaq 5024(%rsp), %r9
  leaq 5280(%rsp), %r11
  leaq Lu_ifma384lanes0_comb+18432(%rip), %rsi
  leaq 320(%rsp), %rdx
  call Lu_ifma384lanes0
  leaq 5536(%rsp), %rdi
  leaq 3744(%rsp), %rsi
  leaq 4256(%rsp), %rdx
Lu_calls3:
  prefetcht1 Lu_calls3+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 5792(%rsp), %rdi
  leaq 3744(%rsp), %rsi
  leaq 5024(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 3744(%rsp), %rdi
  leaq 5024(%rsp), %rsi
  leaq 5536(%rsp), %rdx
Lu_calls4:
  prefetcht1 Lu_calls4+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 6048(%rsp), %rdi
  leaq 6304(%rsp), %rbx
  leaq 6560(%rsp), %r9
  leaq 6816(%rsp), %r11
  leaq Lu_ifma384lanes0_comb+19968(%rip), %rsi
  leaq 320(%rsp), %rdx
  leaq 832(%rsp), %rcx
  leaq 1088(%rsp), %r8
  call Lu_ifma384lanes2
  leaq 7072(%rsp), %rdi
  leaq 7328(%rsp), %rbx
  leaq 7584(%rsp), %r9
  leaq 7840(%rsp), %r11
  leaq Lu_ifma384lanes0_comb+13824(%rip), %rsi
  leaq 256(%rsp), %rdx
  leaq 768(%rsp), %rcx
  leaq 1024(%rsp), %r8
Lu_calls5:
  prefetcht1 Lu_calls5+512(%rip)
  call Lu_ifma384lanes2
  leaq 8096(%rsp), %rdi
  leaq 8352(%rsp), %rbx
  leaq 8608(%rsp), %r9
  leaq 8864(%rsp), %r11
  leaq Lu_ifma384lanes0_comb+7680(%rip), %rsi
  leaq 192(%rsp), %rdx
  leaq 704(%rsp), %rcx
  leaq 960(%rsp), %r8
  call Lu_ifma384lanes2
  leaq 9120(%rsp), %rdi
  leaq 9376(%rsp), %rbx
  leaq 9632(%rsp), %r9
  leaq 9888(%rsp), %r11
  leaq Lu_ifma384lanes0_comb+1536(%rip), %rsi
  leaq 128(%rsp), %rdx
  leaq 640(%rsp), %rcx
  leaq 896(%rsp), %r8
Lu_calls6:
  prefetcht1 Lu_calls6+512(%rip)
  call Lu_ifma384lanes2
  leaq 10144(%rsp), %rdi
  leaq 5024(%rsp), %rsi
  leaq 4256(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 4256(%rsp), %rdi
  leaq 3744(%rsp), %rsi
Lu_calls7:
  prefetcht1 Lu_calls7+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes3
  leaq 5024(%rsp), %rdi
  leaq 5792(%rsp), %rsi
  leaq 2720(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2720(%rsp), %rdi
  leaq 1696(%rsp), %rsi
  leaq 5792(%rsp), %rdx
Lu_calls8:
  prefetcht1 Lu_calls8+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1696(%rsp), %rdi
  leaq 6560(%rsp), %rsi
  leaq 5536(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 5536(%rsp), %rdi
  leaq 7584(%rsp), %rsi
  leaq 10144(%rsp), %rdx
Lu_calls9:
  prefetcht1 Lu_calls9+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 5792(%rsp), %rdi
  leaq 5280(%rsp), %rsi
  leaq 4256(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 5280(%rsp), %rdi
  leaq 4000(%rsp), %rsi
  leaq 4256(%rsp), %rdx
Lu_calls10:
  prefetcht1 Lu_calls10+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 4000(%rsp), %rdi
  leaq 8608(%rsp), %rsi
  leaq 5024(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 5024(%rsp), %rdi
  leaq 1952(%rsp), %rsi
  leaq 4256(%rsp), %rdx
Lu_calls11:
  prefetcht1 Lu_calls11+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1952(%rsp), %rdi
  leaq 9632(%rsp), %rsi
  leaq 2720(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2720(%rsp), %rdi
  leaq 2976(%rsp), %rsi
  leaq 4256(%rsp), %rdx
Lu_calls12:
  prefetcht1 Lu_calls12+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2976(%rsp), %rdi
  leaq 6560(%rsp), %rbx
  leaq 1696(%rsp), %rsi
  leaq 5792(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 5792(%rsp), %rdi
  leaq 7584(%rsp), %rbx
  leaq 5536(%rsp), %rsi
  leaq 5280(%rsp), %rdx
Lu_calls13:
  prefetcht1 Lu_calls13+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 5280(%rsp), %rdi
  leaq 8608(%rsp), %rbx
  leaq 4000(%rsp), %rsi
  leaq 5024(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 5024(%rsp), %rdi
  leaq 9632(%rsp), %rbx
  leaq 1952(%rsp), %rsi
  leaq 2720(%rsp), %rdx
Lu_calls14:
  prefetcht1 Lu_calls14+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 2720(%rsp), %rdi
  leaq 1184(%rsp), %rsi
  leaq 2208(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 10144(%rsp), %rdi
  leaq 10400(%rsp), %rbx
  leaq 2976(%rsp), %rsi
  leaq 5792(%rsp), %rdx
Lu_calls15:
  prefetcht1 Lu_calls15+512(%rip)
  call Lu_ifma384lanes5
  leaq 2976(%rsp), %rdi
  leaq 5792(%rsp), %rbx
  leaq 5280(%rsp), %rsi
  leaq 5024(%rsp), %rdx
  call Lu_ifma384lanes5
  leaq 5024(%rsp), %rdi
  leaq 4256(%rsp), %rsi
  leaq 3744(%rsp), %rdx
Lu_calls16:
  prefetcht1 Lu_calls16+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 4256(%rsp), %rdi
  leaq 3232(%rsp), %rsi
  leaq 2720(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 5280(%rsp), %rdi
  leaq 10144(%rsp), %rsi
  leaq 2976(%rsp), %rdx
Lu_calls17:
  prefetcht1 Lu_calls17+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 10656(%rsp), %rdi
  leaq 4512(%rsp), %rsi
  leaq 4256(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 10912(%rsp), %rdi
  leaq 3232(%rsp), %rsi
  leaq 4512(%rsp), %rdx
Lu_calls18:
  prefetcht1 Lu_calls18+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 3232(%rsp), %rdi
  leaq 1696(%rsp), %rsi
  leaq 6560(%rsp), %rdx
  leaq 6816(%rsp), %rcx
  leaq 5024(%rsp), %r8
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 1696(%rsp), %rdi
  leaq 5536(%rsp), %rsi
  leaq 7584(%rsp), %rdx
  leaq 7840(%rsp), %rcx
  leaq 5024(%rsp), %r8
Lu_calls19:
  prefetcht1 Lu_calls19+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 5536(%rsp), %rdi
  leaq 4000(%rsp), %rsi
  leaq 8608(%rsp), %rdx
  leaq 8864(%rsp), %rcx
  leaq 5024(%rsp), %r8
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 4000(%rsp), %rdi
  leaq 1952(%rsp), %rsi
  leaq 9632(%rsp), %rdx
  leaq 9888(%rsp), %rcx
  leaq 5024(%rsp), %r8
Lu_calls20:
  prefetcht1 Lu_calls20+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 1952(%rsp), %rdi
  leaq 5280(%rsp), %rsi
  call Lu_ifma384lanes7
  leaq 5024(%rsp), %rdi
  leaq 4512(%rsp), %rsi
  leaq 2720(%rsp), %rdx
Lu_calls21:
  prefetcht1 Lu_calls21+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2720(%rsp), %rdi
  leaq 10656(%rsp), %rsi
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes3
  leaq 4512(%rsp), %rdi
  leaq 10912(%rsp), %rsi
  leaq 2208(%rsp), %rdx
Lu_calls22:
  prefetcht1 Lu_calls22+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2208(%rsp), %rdi
  leaq 1184(%rsp), %rsi
  leaq 10912(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1184(%rsp), %rdi
  leaq 1952(%rsp), %rsi
Lu_calls23:
  prefetcht1 Lu_calls23+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes3
  leaq 6560(%rsp), %rdi
  leaq 6816(%rsp), %rbx
  leaq 3232(%rsp), %rsi
  leaq 1696(%rsp), %rdx
  call Lu_ifma384lanes5
  leaq 1696(%rsp), %rdi
  leaq 3232(%rsp), %rbx
  leaq 5536(%rsp), %rsi
  leaq 4000(%rsp), %rdx
Lu_calls24:
  prefetcht1 Lu_calls24+512(%rip)
  call Lu_ifma384lanes5
  leaq 4000(%rsp), %rdi
  leaq 6048(%rsp), %rsi
  leaq 4256(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 4256(%rsp), %rdi
  leaq 7072(%rsp), %rsi
  leaq 5024(%rsp), %rdx
Lu_calls25:
  prefetcht1 Lu_calls25+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 5024(%rsp), %rdi
  leaq 4768(%rsp), %rsi
  leaq 2720(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 4768(%rsp), %rdi
  leaq 3488(%rsp), %rsi
  leaq 2720(%rsp), %rdx
Lu_calls26:
  prefetcht1 Lu_calls26+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 3488(%rsp), %rdi
  leaq 8096(%rsp), %rsi
  leaq 4512(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 4512(%rsp), %rdi
  leaq 1440(%rsp), %rsi
  leaq 2720(%rsp), %rdx
Lu_calls27:
  prefetcht1 Lu_calls27+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1440(%rsp), %rdi
  leaq 2464(%rsp), %rsi
  leaq 2720(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2464(%rsp), %rdi
  leaq 9120(%rsp), %rsi
  leaq 2208(%rsp), %rdx
Lu_calls28:
  prefetcht1 Lu_calls28+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2208(%rsp), %rdi
  leaq 6560(%rsp), %rsi
  leaq 2976(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2976(%rsp), %rdi
  leaq 1696(%rsp), %rsi
  leaq 10144(%rsp), %rdx
Lu_calls29:
  prefetcht1 Lu_calls29+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1696(%rsp), %rdi
  leaq 10400(%rsp), %rsi
  leaq 1184(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 5536(%rsp), %rdi
  leaq 5792(%rsp), %rsi
  leaq 1184(%rsp), %rdx
Lu_calls30:
  prefetcht1 Lu_calls30+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 5792(%rsp), %rdi
  leaq 6048(%rsp), %rbx
  leaq 4000(%rsp), %rsi
  leaq 5024(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 5024(%rsp), %rdi
  leaq 6560(%rsp), %rbx
  leaq 4256(%rsp), %rsi
  leaq 4768(%rsp), %rdx
Lu_calls31:
  prefetcht1 Lu_calls31+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 4768(%rsp), %rdi
  leaq 7072(%rsp), %rbx
  leaq 3488(%rsp), %rsi
  leaq 4512(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 4512(%rsp), %rdi
  leaq 7584(%rsp), %rbx
  leaq 2464(%rsp), %rsi
  leaq 1440(%rsp), %rdx
Lu_calls32:
  prefetcht1 Lu_calls32+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 1440(%rsp), %rdi
  leaq 7840(%rsp), %rbx
  leaq 2208(%rsp), %rsi
  leaq 1696(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 1696(%rsp), %rdi
  leaq 8096(%rsp), %rbx
  leaq 2976(%rsp), %rsi
  leaq 5536(%rsp), %rdx
Lu_calls33:
  prefetcht1 Lu_calls33+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 5536(%rsp), %rdi
  leaq 3744(%rsp), %rsi
  leaq 1952(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1952(%rsp), %rdi
  leaq 3744(%rsp), %rbx
  leaq 4768(%rsp), %rsi
  leaq 4512(%rsp), %rdx
Lu_calls34:
  prefetcht1 Lu_calls34+512(%rip)
  call Lu_ifma384lanes5
  leaq 4512(%rsp), %rdi
  leaq 4768(%rsp), %rbx
  leaq 5792(%rsp), %rsi
  leaq 5024(%rsp), %rdx
  call Lu_ifma384lanes5
  leaq 5024(%rsp), %rdi
  leaq 5792(%rsp), %rbx
  leaq 1440(%rsp), %rsi
  leaq 1696(%rsp), %rdx
Lu_calls35:
  prefetcht1 Lu_calls35+512(%rip)
  call Lu_ifma384lanes5
  leaq 1440(%rsp), %rdi
  leaq 1952(%rsp), %rsi
  leaq 4512(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1696(%rsp), %rdi
  leaq 5024(%rsp), %rsi
  leaq 5536(%rsp), %rdx
Lu_calls36:
  prefetcht1 Lu_calls36+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 5536(%rsp), %rdi
  leaq 10656(%rsp), %rsi
  leaq 1440(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1440(%rsp), %rdi
  leaq 1952(%rsp), %rsi
  leaq 1696(%rsp), %rdx
Lu_calls37:
  prefetcht1 Lu_calls37+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1952(%rsp), %rdi
  leaq 2720(%rsp), %rsi
  leaq 10656(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2720(%rsp), %rdi
  leaq 1184(%rsp), %rsi
  leaq 5280(%rsp), %rdx
Lu_calls38:
  prefetcht1 Lu_calls38+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1184(%rsp), %rdi
  leaq 4512(%rsp), %rsi
  leaq 1440(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 5280(%rsp), %rdi
  leaq 5024(%rsp), %rsi
  leaq 5536(%rsp), %rdx
Lu_calls39:
  prefetcht1 Lu_calls39+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 5024(%rsp), %rdi
  leaq 4000(%rsp), %rsi
  leaq 6048(%rsp), %rdx
  leaq 6304(%rsp), %rcx
  leaq 1952(%rsp), %r8
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 4000(%rsp), %rdi
  leaq 4256(%rsp), %rsi
  leaq 6560(%rsp), %rdx
  leaq 7328(%rsp), %rcx
  leaq 1952(%rsp), %r8
Lu_calls40:
  prefetcht1 Lu_calls40+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 4256(%rsp), %rdi
  leaq 2208(%rsp), %rsi
  leaq 7840(%rsp), %rdx
  leaq 6816(%rsp), %rcx
  leaq 2720(%rsp), %r8
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 2208(%rsp), %rdi
  leaq 2976(%rsp), %rsi
  leaq 8096(%rsp), %rdx
  leaq 3232(%rsp), %rcx
  leaq 2720(%rsp), %r8
Lu_calls41:
  prefetcht1 Lu_calls41+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 2720(%rsp), %rdi
  leaq 3488(%rsp), %rsi
  leaq 7072(%rsp), %rdx
  leaq 8352(%rsp), %rcx
  leaq 1952(%rsp), %r8
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 2976(%rsp), %rdi
  leaq 2464(%rsp), %rsi
  leaq 7584(%rsp), %rdx
  leaq 9376(%rsp), %rcx
  leaq 1952(%rsp), %r8
Lu_calls42:
  prefetcht1 Lu_calls42+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 1952(%rsp), %rdi
  leaq 1184(%rsp), %rsi
  call Lu_ifma384lanes7
  leaq 2464(%rsp), %rdi
  leaq 5280(%rsp), %rsi
Lu_calls43:
  prefetcht1 Lu_calls43+512(%rip)
  call Lu_ifma384lanes7
  leaq 3232(%rsp), %rdi
  leaq 1952(%rsp), %rsi
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes3
  leaq 3488(%rsp), %rdi
  leaq 2464(%rsp), %rsi
Lu_calls44:
  prefetcht1 Lu_calls44+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes3
  leaq 2464(%rsp), %rdi
  leaq 4512(%rsp), %rsi
  leaq 1696(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1696(%rsp), %rdi
  leaq 4512(%rsp), %rbx
  leaq 5024(%rsp), %rsi
  leaq 4000(%rsp), %rdx
Lu_calls45:
  prefetcht1 Lu_calls45+512(%rip)
  call Lu_ifma384lanes5
  leaq 4000(%rsp), %rdi
  leaq 5024(%rsp), %rbx
  leaq 4256(%rsp), %rsi
  leaq 2208(%rsp), %rdx
  call Lu_ifma384lanes5
  leaq 2208(%rsp), %rdi
  leaq 4256(%rsp), %rbx
  leaq 2720(%rsp), %rsi
  leaq 2976(%rsp), %rdx
Lu_calls46:
  prefetcht1 Lu_calls46+512(%rip)
  call Lu_ifma384lanes5
  leaq 2720(%rsp), %rdi
  leaq 1696(%rsp), %rsi
  leaq 1440(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1440(%rsp), %rdi
  leaq 4768(%rsp), %rsi
  leaq 3232(%rsp), %rdx
Lu_calls47:
  prefetcht1 Lu_calls47+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1696(%rsp), %rdi
  leaq 4000(%rsp), %rsi
  leaq 5536(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2976(%rsp), %rdi
  leaq 5792(%rsp), %rsi
  leaq 3488(%rsp), %rdx
Lu_calls48:
  prefetcht1 Lu_calls48+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 4000(%rsp), %rdi
  leaq 2208(%rsp), %rsi
  leaq 2464(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2208(%rsp), %rdi
  leaq 3744(%rsp), %rsi
  leaq 3232(%rsp), %rdx
Lu_calls49:
  prefetcht1 Lu_calls49+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2464(%rsp), %rdi
  leaq 3744(%rsp), %rbx
  leaq 2720(%rsp), %rsi
  leaq 1440(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 1440(%rsp), %rdi
  leaq 4768(%rsp), %rbx
  leaq 1696(%rsp), %rsi
  leaq 2976(%rsp), %rdx
Lu_calls50:
  prefetcht1 Lu_calls50+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 2976(%rsp), %rdi
  leaq 5536(%rsp), %rbx
  leaq 4000(%rsp), %rsi
  leaq 2208(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 2208(%rsp), %rdi
  leaq 5792(%rsp), %rbx
  leaq 2464(%rsp), %rsi
  leaq 1440(%rsp), %rdx
Lu_calls51:
  prefetcht1 Lu_calls51+512(%rip)
  call Lu_ifma384lanes5
  leaq 2464(%rsp), %rdi
  leaq 3232(%rsp), %rsi
  leaq 1184(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1184(%rsp), %rdi
  leaq 3232(%rsp), %rbx
  leaq 2976(%rsp), %rsi
  leaq 1440(%rsp), %rdx
Lu_calls52:
  prefetcht1 Lu_calls52+512(%rip)
  call Lu_ifma384lanes5
  leaq 1440(%rsp), %rdi
  leaq 3488(%rsp), %rsi
  leaq 5280(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2976(%rsp), %rdi
  leaq 2208(%rsp), %rsi
  leaq 1184(%rsp), %rdx
Lu_calls53:
  prefetcht1 Lu_calls53+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 3488(%rsp), %rdi
  leaq 2720(%rsp), %rsi
  leaq 3744(%rsp), %rdx
  leaq 4512(%rsp), %rcx
  leaq 2464(%rsp), %r8
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 2720(%rsp), %rdi
  leaq 1696(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq 5024(%rsp), %rcx
  leaq 1440(%rsp), %r8
Lu_calls54:
  prefetcht1 Lu_calls54+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 1440(%rsp), %rdi
  leaq 4000(%rsp), %rsi
  leaq 5536(%rsp), %rdx
  leaq 4256(%rsp), %rcx
  leaq 2464(%rsp), %r8
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 1696(%rsp), %rdi
  leaq 2976(%rsp), %rsi
Lu_calls55:
  prefetcht1 Lu_calls55+512(%rip)
  call Lu_ifma384lanes7
  leaq 2464(%rsp), %rdi
  leaq 1696(%rsp), %rsi
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes3
  leaq 3744(%rsp), %rdi
  leaq 4000(%rsp), %rbx
  leaq 3488(%rsp), %rsi
  leaq 2720(%rsp), %rdx
Lu_calls56:
  prefetcht1 Lu_calls56+512(%rip)
  call Lu_ifma384lanes5
  leaq 3488(%rsp), %rdi
  leaq 4256(%rsp), %rbx
  leaq 1440(%rsp), %rsi
  leaq 2720(%rsp), %rdx
  call Lu_ifma384lanes5
  leaq 1440(%rsp), %rdi
  leaq 3744(%rsp), %rsi
  leaq 1184(%rsp), %rdx
Lu_calls57:
  prefetcht1 Lu_calls57+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1184(%rsp), %rdi
  leaq 3488(%rsp), %rsi
  leaq 2208(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2208(%rsp), %rdi
  leaq 5792(%rsp), %rsi
  leaq 2464(%rsp), %rdx
Lu_calls58:
  prefetcht1 Lu_calls58+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2720(%rsp), %rdi
  leaq 3232(%rsp), %rsi
  leaq 2464(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 3232(%rsp), %rdi
  leaq 10656(%rsp), %rsi
  leaq 1952(%rsp), %rdx
Lu_calls59:
  prefetcht1 Lu_calls59+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1952(%rsp), %rdi
  leaq 3488(%rsp), %rbx
  leaq 1440(%rsp), %rsi
  leaq 2208(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 2208(%rsp), %rdi
  leaq 3744(%rsp), %rbx
  leaq 1184(%rsp), %rsi
  leaq 2720(%rsp), %rdx
Lu_calls60:
  prefetcht1 Lu_calls60+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 2720(%rsp), %rdi
  leaq 3232(%rsp), %rsi
  leaq 1696(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1696(%rsp), %rdi
  leaq 3232(%rsp), %rbx
  leaq 1952(%rsp), %rsi
  leaq 2208(%rsp), %rdx
Lu_calls61:
  prefetcht1 Lu_calls61+512(%rip)
  call Lu_ifma384lanes5
  leaq 1952(%rsp), %rdi
  leaq 2464(%rsp), %rsi
  leaq 2976(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2208(%rsp), %rdi
  leaq 1696(%rsp), %rsi
  leaq 2720(%rsp), %rdx
Lu_calls62:
  prefetcht1 Lu_calls62+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2464(%rsp), %rdi
  leaq 1440(%rsp), %rsi
  leaq 3488(%rsp), %rdx
  leaq 4000(%rsp), %rcx
  leaq 1952(%rsp), %r8
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 1440(%rsp), %rdi
  leaq 2208(%rsp), %rsi
Lu_calls63:
  prefetcht1 Lu_calls63+512(%rip)
  call Lu_ifma384lanes8
  leaq 2720(%rsp), %rdi
  leaq 2208(%rsp), %rsi
  leaq 1440(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2976(%rsp), %rdi
  leaq 1184(%rsp), %rsi
  leaq 3744(%rsp), %rdx
  leaq 4256(%rsp), %rcx
  leaq 1952(%rsp), %r8
Lu_calls64:
  prefetcht1 Lu_calls64+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 1184(%rsp), %rdi
  leaq 2720(%rsp), %rsi
  call Lu_ifma384lanes9
  leaq 1952(%rsp), %rdi
  leaq 1440(%rsp), %rsi
  leaq 1184(%rsp), %rdx
Lu_calls65:
  prefetcht1 Lu_calls65+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1184(%rsp), %rdi
  leaq 1440(%rsp), %rbx
  leaq 2464(%rsp), %rsi
  leaq 2976(%rsp), %rdx
  call Lu_ifma384lanes5
  leaq 2464(%rsp), %rdi
  leaq 1696(%rsp), %rsi
  leaq 1952(%rsp), %rdx
Lu_calls66:
  prefetcht1 Lu_calls66+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1696(%rsp), %rdi
  leaq 1184(%rsp), %rsi
  leaq 1952(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1184(%rsp), %rdi
  leaq 2464(%rsp), %rsi
Lu_calls67:
  prefetcht1 Lu_calls67+512(%rip)
  call Lu_ifma384lanes7
  leaq 2720(%rsp), %rdi
  leaq 1184(%rsp), %rsi
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes3
  leaq 1184(%rsp), %rdi
  leaq 2208(%rsp), %rsi
  leaq 1952(%rsp), %rdx
Lu_calls68:
  prefetcht1 Lu_calls68+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1952(%rsp), %rdi
  leaq 3232(%rsp), %rsi
  leaq 2720(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2208(%rsp), %rdi
  leaq 2720(%rsp), %rsi
  leaq 2464(%rsp), %rdx
Lu_calls69:
  prefetcht1 Lu_calls69+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2464(%rsp), %rdi
  leaq 2720(%rsp), %rbx
  leaq 1696(%rsp), %rsi
  leaq 1952(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 1952(%rsp), %rdi
  leaq 1184(%rsp), %rsi
Lu_calls70:
  prefetcht1 Lu_calls70+512(%rip)
  call Lu_ifma384lanes7
  leaq 2976(%rsp), %rdi
  leaq 1952(%rsp), %rsi
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes3
  leaq 1952(%rsp), %rdi
  leaq 1696(%rsp), %rsi
  leaq 2720(%rsp), %rdx
  leaq 1440(%rsp), %rcx
  leaq 2208(%rsp), %r8
Lu_calls71:
  prefetcht1 Lu_calls71+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 1440(%rsp), %rdi
  leaq 2976(%rsp), %rsi
  leaq 1184(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1184(%rsp), %rdi
  leaq 1696(%rsp), %rbx
  leaq 2464(%rsp), %rsi
  leaq 2976(%rsp), %rdx
  leaq 1952(%rsp), %rcx
Lu_calls72:
  prefetcht1 Lu_calls72+512(%rip)
  call Lu_ifma384lanes10
  leaq 2208(%rsp), %rdi
  leaq 1184(%rsp), %rsi
  leaq 1696(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2720(%rsp), %rdi
  leaq 3232(%rsp), %rbx
  leaq 2208(%rsp), %rsi
  leaq 2464(%rsp), %rdx
Lu_calls73:
  prefetcht1 Lu_calls73+512(%rip)
  call Lu_ifma384lanes11
  leaq 3488(%rsp), %rdi
  leaq 2720(%rsp), %rsi
  leaq 3232(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 3744(%rsp), %rdi
  leaq 4000(%rsp), %rbx
  leaq 2720(%rsp), %rsi
  leaq 2208(%rsp), %rdx
  leaq 3488(%rsp), %rcx
  leaq 1952(%rsp), %r8
Lu_calls74:
  prefetcht1 Lu_calls74+512(%rip)
  call Lu_ifma384lanes12
  leaq 4256(%rsp), %rdi
  leaq 3744(%rsp), %rsi
  leaq 4000(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 4512(%rsp), %rdi
  leaq 4768(%rsp), %rbx
  leaq 4256(%rsp), %rsi
  leaq 2208(%rsp), %rdx
  leaq 3744(%rsp), %rcx
  leaq 3488(%rsp), %r8
Lu_calls75:
  prefetcht1 Lu_calls75+512(%rip)
  call Lu_ifma384lanes13
  leaq 5024(%rsp), %rdi
  leaq 4512(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 5280(%rsp), %rdi
  leaq 5536(%rsp), %rbx
  leaq 5024(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq 3488(%rsp), %rcx
Lu_calls76:
  prefetcht1 Lu_calls76+512(%rip)
  call Lu_ifma384lanes14
  leaq 5792(%rsp), %rdi
  leaq 5280(%rsp), %rsi
  leaq 5536(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 6048(%rsp), %rdi
  leaq 6304(%rsp), %rbx
  leaq 4768(%rsp), %rsi
  leaq 3488(%rsp), %rdx
  leaq 5792(%rsp), %rcx
  leaq 5024(%rsp), %r8
Lu_calls77:
  prefetcht1 Lu_calls77+512(%rip)
  call Lu_ifma384lanes15
  leaq 6560(%rsp), %rdi
  leaq 6048(%rsp), %rsi
  leaq 6304(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 6816(%rsp), %rdi
  leaq 7072(%rsp), %rbx
  leaq 6560(%rsp), %rsi
  leaq 5792(%rsp), %rdx
  leaq 5024(%rsp), %rcx
  leaq 6304(%rsp), %r8
  leaq 1952(%rsp), %r9
  leaq 2976(%rsp), %r11
Lu_calls78:
  prefetcht1 Lu_calls78+512(%rip)
  call Lu_ifma384lanes16
  leaq 7328(%rsp), %rdi
  leaq 6816(%rsp), %rsi
  leaq 7072(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1184(%rsp), %rdi
  leaq 1696(%rsp), %rbx
  leaq 6560(%rsp), %rsi
  leaq 7328(%rsp), %rdx
  leaq 2464(%rsp), %rcx
Lu_calls79:
  prefetcht1 Lu_calls79+512(%rip)
  call Lu_ifma384lanes17
  leaq 2208(%rsp), %rdi
  leaq 1184(%rsp), %rsi
  leaq 1696(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2720(%rsp), %rdi
  leaq 3232(%rsp), %rbx
  leaq 2208(%rsp), %rsi
  leaq 6560(%rsp), %rdx
  leaq 7328(%rsp), %rcx
Lu_calls80:
  prefetcht1 Lu_calls80+512(%rip)
  call Lu_ifma384lanes18
  leaq 3488(%rsp), %rdi
  leaq 2720(%rsp), %rsi
  leaq 3232(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 3744(%rsp), %rdi
  leaq 4000(%rsp), %rbx
  leaq 2720(%rsp), %rsi
  leaq 2208(%rsp), %rdx
  leaq 3488(%rsp), %rcx
  leaq 1952(%rsp), %r8
Lu_calls81:
  prefetcht1 Lu_calls81+512(%rip)
  call Lu_ifma384lanes19
  leaq 4256(%rsp), %rdi
  leaq 3744(%rsp), %rsi
  leaq 4000(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 4512(%rsp), %rdi
  leaq 4768(%rsp), %rbx
  leaq 4256(%rsp), %rsi
  leaq 2208(%rsp), %rdx
  leaq 3744(%rsp), %rcx
  leaq 3488(%rsp), %r8
  leaq 6560(%rsp), %r9
Lu_calls82:
  prefetcht1 Lu_calls82+512(%rip)
  call Lu_ifma384lanes20
  leaq 5024(%rsp), %rdi
  leaq 4512(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 5280(%rsp), %rdi
  leaq 5536(%rsp), %rbx
  leaq 5024(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq 3488(%rsp), %rcx
Lu_calls83:
  prefetcht1 Lu_calls83+512(%rip)
  call Lu_ifma384lanes14
  leaq 5792(%rsp), %rdi
  leaq 5280(%rsp), %rsi
  leaq 5536(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 6048(%rsp), %rdi
  leaq 6304(%rsp), %rbx
  leaq 4768(%rsp), %rsi
  leaq 3488(%rsp), %rdx
  leaq 5792(%rsp), %rcx
  leaq 5024(%rsp), %r8
Lu_calls84:
  prefetcht1 Lu_calls84+512(%rip)
  call Lu_ifma384lanes15
  leaq 6560(%rsp), %rdi
  leaq 6048(%rsp), %rsi
  leaq 6304(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 6816(%rsp), %rdi
  leaq 7072(%rsp), %rbx
  leaq 6560(%rsp), %rsi
  leaq 5792(%rsp), %rdx
  leaq 5024(%rsp), %rcx
  leaq 6304(%rsp), %r8
  leaq 1952(%rsp), %r9
  leaq 2976(%rsp), %r11
Lu_calls85:
  prefetcht1 Lu_calls85+512(%rip)
  call Lu_ifma384lanes21
  leaq 7328(%rsp), %rdi
  leaq 6816(%rsp), %rsi
  leaq 7072(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1184(%rsp), %rdi
  leaq 1696(%rsp), %rbx
  leaq 6560(%rsp), %rsi
  leaq 7328(%rsp), %rdx
  leaq 2464(%rsp), %rcx
Lu_calls86:
  prefetcht1 Lu_calls86+512(%rip)
  call Lu_ifma384lanes22
  leaq 2208(%rsp), %rdi
  leaq 1184(%rsp), %rsi
  leaq 1696(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 2720(%rsp), %rdi
  leaq 3232(%rsp), %rbx
  leaq 2208(%rsp), %rsi
  leaq 6560(%rsp), %rdx
  leaq 7328(%rsp), %rcx
Lu_calls87:
  prefetcht1 Lu_calls87+512(%rip)
  call Lu_ifma384lanes18
  leaq 3488(%rsp), %rdi
  leaq 2720(%rsp), %rsi
  leaq 3232(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 3744(%rsp), %rdi
  leaq 4000(%rsp), %rbx
  leaq 2720(%rsp), %rsi
  leaq 2208(%rsp), %rdx
  leaq 3488(%rsp), %rcx
  leaq 1952(%rsp), %r8
Lu_calls88:
  prefetcht1 Lu_calls88+512(%rip)
  call Lu_ifma384lanes23
  leaq 4256(%rsp), %rdi
  leaq 3744(%rsp), %rsi
  leaq 4000(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 4512(%rsp), %rdi
  leaq 4768(%rsp), %rbx
  leaq 4256(%rsp), %rsi
  leaq 2208(%rsp), %rdx
  leaq 3744(%rsp), %rcx
  leaq 3488(%rsp), %r8
  leaq 7328(%rsp), %r9
Lu_calls89:
  prefetcht1 Lu_calls89+512(%rip)
  call Lu_ifma384lanes24
  leaq 5024(%rsp), %rdi
  leaq 4512(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 5280(%rsp), %rdi
  leaq 5536(%rsp), %rbx
  leaq 5024(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq 3488(%rsp), %rcx
Lu_calls90:
  prefetcht1 Lu_calls90+512(%rip)
  call Lu_ifma384lanes14
  leaq 5792(%rsp), %rdi
  leaq 5280(%rsp), %rsi
  leaq 5536(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 6048(%rsp), %rdi
  leaq 6304(%rsp), %rbx
  leaq 4768(%rsp), %rsi
  leaq 3488(%rsp), %rdx
  leaq 5792(%rsp), %rcx
  leaq 5024(%rsp), %r8
Lu_calls91:
  prefetcht1 Lu_calls91+512(%rip)
  call Lu_ifma384lanes15
  leaq 6560(%rsp), %rdi
  leaq 6048(%rsp), %rsi
  leaq 6304(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 6816(%rsp), %rdi
  leaq 7072(%rsp), %rbx
  leaq 6560(%rsp), %rsi
  leaq 5792(%rsp), %rdx
  leaq 5024(%rsp), %rcx
  leaq 6304(%rsp), %r8
  leaq 1952(%rsp), %r9
  leaq 1440(%rsp), %r11
Lu_calls92:
  prefetcht1 Lu_calls92+512(%rip)
  call Lu_ifma384lanes25
  leaq 7328(%rsp), %rdi
  leaq 6816(%rsp), %rsi
  leaq 7072(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 1440(%rsp), %rdi
  leaq 1952(%rsp), %rbx
  leaq 6560(%rsp), %rsi
  leaq 7328(%rsp), %rdx
Lu_calls93:
  prefetcht1 Lu_calls93+512(%rip)
  call Lu_ifma384lanes26
  leaq 2464(%rsp), %rdi
  leaq 1440(%rsp), %rsi
  leaq 1952(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
Lfastp384_comb_end:
  vmovdqu 2464(%rsp), %ymm0
  vpbroadcastq Lu_constants+288(%rip), %ymm1
  vpandq %ymm1, %ymm0, %ymm2
  vpsraq $48, %ymm0, %ymm0
  vpaddq 2496(%rsp), %ymm0, %ymm0
  vpandq %ymm1, %ymm0, %ymm3
  vpsraq $48, %ymm0, %ymm0
  vpaddq 2528(%rsp), %ymm0, %ymm0
  vpandq %ymm1, %ymm0, %ymm4
  vpsraq $48, %ymm0, %ymm0
  vpaddq 2560(%rsp), %ymm0, %ymm0
  vpandq %ymm1, %ymm0, %ymm5
  vpsraq $48, %ymm0, %ymm0
  vpaddq 2592(%rsp), %ymm0, %ymm0
  vpandq %ymm1, %ymm0, %ymm6
  vpsraq $48, %ymm0, %ymm0
  vpaddq 2624(%rsp), %ymm0, %ymm0
  vpandq %ymm1, %ymm0, %ymm7
  vpsraq $48, %ymm0, %ymm0
  vpaddq 2656(%rsp), %ymm0, %ymm0
  vpandq %ymm1, %ymm0, %ymm8
  vpsraq $48, %ymm0, %ymm0
  vpaddq 2688(%rsp), %ymm0, %ymm0
  vpsraq $48, %ymm0, %ymm9
  vpaddq %ymm9, %ymm2, %ymm2
  vpsllq $32, %ymm9, %ymm10
  vpsubq %ymm10, %ymm2, %ymm2
  vpaddq %ymm9, %ymm4, %ymm4
  vpaddq %ymm10, %ymm4, %ymm4
  vpandq %ymm1, %ymm0, %ymm0
  vpandq %ymm1, %ymm2, %ymm9
  vpsraq $48, %ymm2, %ymm2
  vpaddq %ymm2, %ymm3, %ymm2
  vpandq %ymm1, %ymm2, %ymm3
  vpsraq $48, %ymm2, %ymm2
  vpaddq %ymm2, %ymm4, %ymm2
  vpandq %ymm1, %ymm2, %ymm4
  vpsraq $48, %ymm2, %ymm2
  vpaddq %ymm2, %ymm5, %ymm2
  vpandq %ymm1, %ymm2, %ymm5
  vpsraq $48, %ymm2, %ymm2
  vpaddq %ymm2, %ymm6, %ymm2
  vpandq %ymm1, %ymm2, %ymm6
  vpsraq $48, %ymm2, %ymm2
  vpaddq %ymm2, %ymm7, %ymm2
  vpandq %ymm1, %ymm2, %ymm7
  vpsraq $48, %ymm2, %ymm2
  vpaddq %ymm2, %ymm8, %ymm2
  vpandq %ymm1, %ymm2, %ymm8
  vpsraq $48, %ymm2, %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vpsraq $48, %ymm0, %ymm2
  vpaddq %ymm2, %ymm9, %ymm9
  vpsllq $32, %ymm2, %ymm10
  vpsubq %ymm10, %ymm9, %ymm9
  vpaddq %ymm2, %ymm4, %ymm2
  vpaddq %ymm10, %ymm2, %ymm2
  vpandq %ymm1, %ymm0, %ymm0
  vpandq %ymm1, %ymm9, %ymm4
  vpsraq $48, %ymm9, %ymm9
  vpaddq %ymm9, %ymm3, %ymm3
  vpandq %ymm1, %ymm3, %ymm9
  vpsraq $48, %ymm3, %ymm3
  vpaddq %ymm3, %ymm2, %ymm2
  vpandq %ymm1, %ymm2, %ymm3
  vpsraq $48, %ymm2, %ymm2
  vpaddq %ymm2, %ymm5, %ymm2
  vpandq %ymm1, %ymm2, %ymm5
  vpsraq $48, %ymm2, %ymm2
  vpaddq %ymm2, %ymm6, %ymm2
  vpandq %ymm1, %ymm2, %ymm6
  vpsraq $48, %ymm2, %ymm2
  vpaddq %ymm2, %ymm7, %ymm2
  vpandq %ymm1, %ymm2, %ymm7
  vpsraq $48, %ymm2, %ymm2
  vpaddq %ymm2, %ymm8, %ymm2
  vpandq %ymm1, %ymm2, %ymm1
  vpsraq $48, %ymm2, %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vpsrlq $0, %ymm4, %ymm2
  vpsllq $48, %ymm9, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $16, %ymm9, %ymm4
  vpsllq $32, %ymm3, %ymm8
  vpaddq %ymm8, %ymm4, %ymm4
  vpsrlq $32, %ymm3, %ymm3
  vpsllq $16, %ymm5, %ymm5
  vpaddq %ymm5, %ymm3, %ymm3
  vpsrlq $0, %ymm6, %ymm5
  vpsllq $48, %ymm7, %ymm6
  vpaddq %ymm6, %ymm5, %ymm5
  vpsrlq $16, %ymm7, %ymm6
  vpsllq $32, %ymm1, %ymm7
  vpaddq %ymm7, %ymm6, %ymm6
  vpsrlq $32, %ymm1, %ymm1
  vpsllq $16, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu Lu_wide+39584(%rip), %ymm1
  vmovdqa64 %ymm2, %ymm7
  vpermt2q %ymm4, %ymm1, %ymm7
  vmovdqa64 %ymm3, %ymm8
  vpermt2q %ymm5, %ymm1, %ymm8
  vmovdqu Lu_wide+39616(%rip), %ymm9
  vmovdqa64 %ymm7, %ymm10
  vpermt2q %ymm8, %ymm9, %ymm10
  vmovdqu64 %ymm10, 0(%r12)
  vmovdqa64 %ymm6, %ymm10
  vpermt2q %ymm0, %ymm1, %ymm10
  vmovdqa64 %ymm8, %ymm1
  vpermt2q %ymm10, %ymm9, %ymm1
  vmovdqu64 %ymm1, 16(%r12)
  vmovdqu Lu_wide+39648(%rip), %ymm1
  vpermt2q %ymm4, %ymm1, %ymm2
  vpermt2q %ymm5, %ymm1, %ymm3
  vpermt2q %ymm3, %ymm9, %ymm2
  vmovdqu64 %ymm2, 48(%r12)
  vpermt2q %ymm0, %ymm1, %ymm6
  vpermt2q %ymm6, %ymm9, %ymm3
  vmovdqu64 %ymm3, 64(%r12)
  vmovdqu Lu_wide+39680(%rip), %ymm0
  vpermt2q %ymm8, %ymm0, %ymm7
  vmovdqu64 %ymm7, 96(%r12)
  vpermt2q %ymm10, %ymm0, %ymm8
  vmovdqu64 %ymm8, 112(%r12)
  movq %r13, %rsp
  vmovq 32(%rsp), %xmm0
  vmovq %xmm0, %rbx
  vmovq 24(%rsp), %xmm0
  vmovq %xmm0, %rbp
  vmovq 16(%rsp), %xmm0
  vmovq %xmm0, %r12
  vmovq 8(%rsp), %xmm0
  vmovq %xmm0, %r13
  vmovq 0(%rsp), %xmm0
  vmovq %xmm0, %r14
  addq $40, %rsp
  nop
  ret
  .p2align 4
Lu_ifma384lanes0:
  vmovdqu 0(%rdx), %ymm15
  vptestmd Lu_wide+37920(%rip), %ymm15, %k1
  vmovdqu 32(%rdx), %ymm14
  vptestmd Lu_wide+37920(%rip), %ymm14, %k3
  prefetcht1 0(%r10)
  prefetcht1 64(%r10)
  prefetcht1 128(%r10)
  prefetcht1 192(%r10)
  prefetcht1 256(%r10)
  prefetcht1 320(%r10)
  prefetcht1 384(%r10)
  prefetcht1 448(%r10)
  addq $512, %r10
  vmovdqu 0(%rsi), %ymm0
  vpermt2d 32(%rsi), %ymm15, %ymm0
  vmovdqu 64(%rsi), %ymm1
  vpermt2d 96(%rsi), %ymm15, %ymm1
  vmovdqa32 %ymm1, %ymm0{%k1}
  vmovdqu 128(%rsi), %ymm1
  vpermt2d 160(%rsi), %ymm15, %ymm1
  vmovdqu 192(%rsi), %ymm2
  vpermt2d 224(%rsi), %ymm15, %ymm2
  vmovdqa32 %ymm2, %ymm1{%k1}
  vpunpckldq %ymm1, %ymm0, %ymm2
  vpunpckhdq %ymm1, %ymm0, %ymm0
  vmovdqu 3072(%rsi), %ymm1
  vpermt2d 3104(%rsi), %ymm14, %ymm1
  vmovdqu 3136(%rsi), %ymm3
  vpermt2d 3168(%rsi), %ymm14, %ymm3
  vmovdqa32 %ymm3, %ymm1{%k3}
  vmovdqu 3200(%rsi), %ymm3
  vpermt2d 3232(%rsi), %ymm14, %ymm3
  vmovdqu 3264(%rsi), %ymm4
  vpermt2d 3296(%rsi), %ymm14, %ymm4
  vmovdqa32 %ymm4, %ymm3{%k3}
  vpunpckldq %ymm3, %ymm1, %ymm4
  vpunpckhdq %ymm3, %ymm1, %ymm1
  vpbroadcastq Lu_constants+288(%rip), %ymm3
  vpandq %ymm3, %ymm2, %ymm5
  vpandq %ymm3, %ymm0, %ymm6
  vpandq %ymm3, %ymm4, %ymm7
  vpandq %ymm3, %ymm1, %ymm8
  vpbroadcastq Lu_constants+1464(%rip), %ymm9
  vpaddq %ymm9, %ymm7, %ymm10
  vpsubq %ymm5, %ymm10, %ymm10
  vmovdqu64 %ymm10, 0(%rdi)
  vpaddq %ymm7, %ymm5, %ymm5
  vmovdqu64 %ymm5, 0(%rbx)
  vpaddq %ymm8, %ymm9, %ymm5
  vpsubq %ymm6, %ymm5, %ymm5
  vmovdqu64 %ymm5, 0(%r9)
  vpaddq %ymm8, %ymm6, %ymm5
  vmovdqu64 %ymm5, 0(%r11)
  vmovdqu 256(%rsi), %ymm5
  vpermt2d 288(%rsi), %ymm15, %ymm5
  vmovdqu 320(%rsi), %ymm6
  vpermt2d 352(%rsi), %ymm15, %ymm6
  vmovdqa32 %ymm6, %ymm5{%k1}
  vmovdqu 384(%rsi), %ymm6
  vpermt2d 416(%rsi), %ymm15, %ymm6
  vmovdqu 448(%rsi), %ymm7
  vpermt2d 480(%rsi), %ymm15, %ymm7
  vmovdqa32 %ymm7, %ymm6{%k1}
  vpunpckldq %ymm6, %ymm5, %ymm7
  vpunpckhdq %ymm6, %ymm5, %ymm5
  vmovdqu 3328(%rsi), %ymm6
  vpermt2d 3360(%rsi), %ymm14, %ymm6
  vmovdqu 3392(%rsi), %ymm8
  vpermt2d 3424(%rsi), %ymm14, %ymm8
  vmovdqa32 %ymm8, %ymm6{%k3}
  vmovdqu 3456(%rsi), %ymm8
  vpermt2d 3488(%rsi), %ymm14, %ymm8
  vmovdqu 3520(%rsi), %ymm9
  vpermt2d 3552(%rsi), %ymm14, %ymm9
  vmovdqa32 %ymm9, %ymm8{%k3}
  vpunpckldq %ymm8, %ymm6, %ymm9
  vpunpckhdq %ymm8, %ymm6, %ymm6
  vpshrdq $48, %ymm7, %ymm2, %ymm2
  vpandq %ymm3, %ymm2, %ymm2
  vpshrdq $48, %ymm5, %ymm0, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpshrdq $48, %ymm9, %ymm4, %ymm4
  vpandq %ymm3, %ymm4, %ymm4
  vpshrdq $48, %ymm6, %ymm1, %ymm1
  vpandq %ymm3, %ymm1, %ymm1
  vpaddq %ymm4, %ymm3, %ymm8
  vpsubq %ymm2, %ymm8, %ymm8
  vmovdqu64 %ymm8, 32(%rdi)
  vpaddq %ymm4, %ymm2, %ymm2
  vmovdqu64 %ymm2, 32(%rbx)
  vpaddq %ymm1, %ymm3, %ymm2
  vpsubq %ymm0, %ymm2, %ymm2
  vmovdqu64 %ymm2, 32(%r9)
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%r11)
  vmovdqu 512(%rsi), %ymm0
  vpermt2d 544(%rsi), %ymm15, %ymm0
  vmovdqu 576(%rsi), %ymm1
  vpermt2d 608(%rsi), %ymm15, %ymm1
  vmovdqa32 %ymm1, %ymm0{%k1}
  vmovdqu 640(%rsi), %ymm1
  vpermt2d 672(%rsi), %ymm15, %ymm1
  vmovdqu 704(%rsi), %ymm2
  vpermt2d 736(%rsi), %ymm15, %ymm2
  vmovdqa32 %ymm2, %ymm1{%k1}
  vpunpckldq %ymm1, %ymm0, %ymm2
  vpunpckhdq %ymm1, %ymm0, %ymm0
  vmovdqu 3584(%rsi), %ymm1
  vpermt2d 3616(%rsi), %ymm14, %ymm1
  vmovdqu 3648(%rsi), %ymm4
  vpermt2d 3680(%rsi), %ymm14, %ymm4
  vmovdqa32 %ymm4, %ymm1{%k3}
  vmovdqu 3712(%rsi), %ymm4
  vpermt2d 3744(%rsi), %ymm14, %ymm4
  vmovdqu 3776(%rsi), %ymm8
  vpermt2d 3808(%rsi), %ymm14, %ymm8
  vmovdqa32 %ymm8, %ymm4{%k3}
  vpunpckldq %ymm4, %ymm1, %ymm8
  vpunpckhdq %ymm4, %ymm1, %ymm1
  vpshrdq $32, %ymm2, %ymm7, %ymm4
  vpandq %ymm3, %ymm4, %ymm4
  vpshrdq $32, %ymm0, %ymm5, %ymm5
  vpandq %ymm3, %ymm5, %ymm5
  vpshrdq $32, %ymm8, %ymm9, %ymm7
  vpandq %ymm3, %ymm7, %ymm7
  vpshrdq $32, %ymm1, %ymm6, %ymm6
  vpandq %ymm3, %ymm6, %ymm6
  vpbroadcastq Lu_constants+1472(%rip), %ymm9
  vpaddq %ymm9, %ymm7, %ymm10
  vpsubq %ymm4, %ymm10, %ymm10
  vmovdqu64 %ymm10, 64(%rdi)
  vpaddq %ymm7, %ymm4, %ymm4
  vmovdqu64 %ymm4, 64(%rbx)
  vpaddq %ymm6, %ymm9, %ymm4
  vpsubq %ymm5, %ymm4, %ymm4
  vmovdqu64 %ymm4, 64(%r9)
  vpaddq %ymm6, %ymm5, %ymm4
  vmovdqu64 %ymm4, 64(%r11)
  vpsrlq $16, %ymm2, %ymm2
  vpsrlq $16, %ymm0, %ymm0
  vpsrlq $16, %ymm8, %ymm4
  vpsrlq $16, %ymm1, %ymm1
  vpbroadcastq Lu_constants+312(%rip), %ymm5
  vpaddq %ymm5, %ymm4, %ymm6
  vpsubq %ymm2, %ymm6, %ymm6
  vmovdqu64 %ymm6, 96(%rdi)
  vpaddq %ymm4, %ymm2, %ymm2
  vmovdqu64 %ymm2, 96(%rbx)
  vpaddq %ymm1, %ymm5, %ymm2
  vpsubq %ymm0, %ymm2, %ymm2
  vmovdqu64 %ymm2, 96(%r9)
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%r11)
  vmovdqu 768(%rsi), %ymm0
  vpermt2d 800(%rsi), %ymm15, %ymm0
  vmovdqu 832(%rsi), %ymm1
  vpermt2d 864(%rsi), %ymm15, %ymm1
  vmovdqa32 %ymm1, %ymm0{%k1}
  vmovdqu 896(%rsi), %ymm1
  vpermt2d 928(%rsi), %ymm15, %ymm1
  vmovdqu 960(%rsi), %ymm2
  vpermt2d 992(%rsi), %ymm15, %ymm2
  vmovdqa32 %ymm2, %ymm1{%k1}
  vpunpckldq %ymm1, %ymm0, %ymm2
  vpunpckhdq %ymm1, %ymm0, %ymm0
  vmovdqu 3840(%rsi), %ymm1
  vpermt2d 3872(%rsi), %ymm14, %ymm1
  vmovdqu 3904(%rsi), %ymm4
  vpermt2d 3936(%rsi), %ymm14, %ymm4
  vmovdqa32 %ymm4, %ymm1{%k3}
  vmovdqu 3968(%rsi), %ymm4
  vpermt2d 4000(%rsi), %ymm14, %ymm4
  vmovdqu 4032(%rsi), %ymm6
  vpermt2d 4064(%rsi), %ymm14, %ymm6
  vmovdqa32 %ymm6, %ymm4{%k3}
  vpunpckldq %ymm4, %ymm1, %ymm6
  vpunpckhdq %ymm4, %ymm1, %ymm1
  vpandq %ymm3, %ymm2, %ymm4
  vpandq %ymm3, %ymm0, %ymm7
  vpandq %ymm3, %ymm6, %ymm8
  vpandq %ymm3, %ymm1, %ymm9
  vpaddq %ymm8, %ymm5, %ymm10
  vpsubq %ymm4, %ymm10, %ymm10
  vmovdqu64 %ymm10, 128(%rdi)
  vpaddq %ymm8, %ymm4, %ymm4
  vmovdqu64 %ymm4, 128(%rbx)
  vpaddq %ymm9, %ymm5, %ymm4
  vpsubq %ymm7, %ymm4, %ymm4
  vmovdqu64 %ymm4, 128(%r9)
  vpaddq %ymm9, %ymm7, %ymm4
  vmovdqu64 %ymm4, 128(%r11)
  vmovdqu 1024(%rsi), %ymm4
  vpermt2d 1056(%rsi), %ymm15, %ymm4
  vmovdqu 1088(%rsi), %ymm7
  vpermt2d 1120(%rsi), %ymm15, %ymm7
  vmovdqa32 %ymm7, %ymm4{%k1}
  vmovdqu 1152(%rsi), %ymm7
  vpermt2d 1184(%rsi), %ymm15, %ymm7
  vmovdqu 1216(%rsi), %ymm8
  vpermt2d 1248(%rsi), %ymm15, %ymm8
  vmovdqa32 %ymm8, %ymm7{%k1}
  vpunpckldq %ymm7, %ymm4, %ymm8
  vpunpckhdq %ymm7, %ymm4, %ymm4
  vmovdqu 4096(%rsi), %ymm7
  vpermt2d 4128(%rsi), %ymm14, %ymm7
  vmovdqu 4160(%rsi), %ymm9
  vpermt2d 4192(%rsi), %ymm14, %ymm9
  vmovdqa32 %ymm9, %ymm7{%k3}
  vmovdqu 4224(%rsi), %ymm9
  vpermt2d 4256(%rsi), %ymm14, %ymm9
  vmovdqu 4288(%rsi), %ymm10
  vpermt2d 4320(%rsi), %ymm14, %ymm10
  vmovdqa32 %ymm10, %ymm9{%k3}
  vpunpckldq %ymm9, %ymm7, %ymm10
  vpunpckhdq %ymm9, %ymm7, %ymm7
  vpshrdq $48, %ymm8, %ymm2, %ymm2
  vpandq %ymm3, %ymm2, %ymm2
  vpshrdq $48, %ymm4, %ymm0, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpshrdq $48, %ymm10, %ymm6, %ymm6
  vpandq %ymm3, %ymm6, %ymm6
  vpshrdq $48, %ymm7, %ymm1, %ymm1
  vpandq %ymm3, %ymm1, %ymm1
  vpaddq %ymm6, %ymm5, %ymm9
  vpsubq %ymm2, %ymm9, %ymm9
  vmovdqu64 %ymm9, 160(%rdi)
  vpaddq %ymm6, %ymm2, %ymm2
  vmovdqu64 %ymm2, 160(%rbx)
  vpaddq %ymm1, %ymm5, %ymm2
  vpsubq %ymm0, %ymm2, %ymm2
  vmovdqu64 %ymm2, 160(%r9)
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%r11)
  vmovdqu 1280(%rsi), %ymm0
  vpermt2d 1312(%rsi), %ymm15, %ymm0
  vmovdqu 1344(%rsi), %ymm1
  vpermt2d 1376(%rsi), %ymm15, %ymm1
  vmovdqa32 %ymm1, %ymm0{%k1}
  vmovdqu 1408(%rsi), %ymm1
  vpermt2d 1440(%rsi), %ymm15, %ymm1
  vmovdqu 1472(%rsi), %ymm2
  vpermt2d 1504(%rsi), %ymm15, %ymm2
  vmovdqa32 %ymm2, %ymm1{%k1}
  vpunpckldq %ymm1, %ymm0, %ymm2
  vpunpckhdq %ymm1, %ymm0, %ymm0
  vmovdqu 4352(%rsi), %ymm1
  vpermt2d 4384(%rsi), %ymm14, %ymm1
  vmovdqu 4416(%rsi), %ymm6
  vpermt2d 4448(%rsi), %ymm14, %ymm6
  vmovdqa32 %ymm6, %ymm1{%k3}
  vmovdqu 4480(%rsi), %ymm6
  vpermt2d 4512(%rsi), %ymm14, %ymm6
  vmovdqu 4544(%rsi), %ymm9
  vpermt2d 4576(%rsi), %ymm14, %ymm9
  vmovdqa32 %ymm9, %ymm6{%k3}
  vpunpckldq %ymm6, %ymm1, %ymm9
  vpunpckhdq %ymm6, %ymm1, %ymm1
  vpshrdq $32, %ymm2, %ymm8, %ymm6
  vpandq %ymm3, %ymm6, %ymm6
  vpshrdq $32, %ymm0, %ymm4, %ymm4
  vpandq %ymm3, %ymm4, %ymm4
  vpshrdq $32, %ymm9, %ymm10, %ymm8
  vpandq %ymm3, %ymm8, %ymm8
  vpshrdq $32, %ymm1, %ymm7, %ymm7
  vpandq %ymm3, %ymm7, %ymm3
  vpaddq %ymm8, %ymm5, %ymm7
  vpsubq %ymm6, %ymm7, %ymm7
  vmovdqu64 %ymm7, 192(%rdi)
  vpaddq %ymm8, %ymm6, %ymm6
  vmovdqu64 %ymm6, 192(%rbx)
  vpaddq %ymm3, %ymm5, %ymm6
  vpsubq %ymm4, %ymm6, %ymm6
  vmovdqu64 %ymm6, 192(%r9)
  vpaddq %ymm3, %ymm4, %ymm3
  vmovdqu64 %ymm3, 192(%r11)
  vpsrlq $16, %ymm2, %ymm2
  vpsrlq $16, %ymm0, %ymm0
  vpsrlq $16, %ymm9, %ymm3
  vpsrlq $16, %ymm1, %ymm1
  vpaddq %ymm3, %ymm5, %ymm4
  vpsubq %ymm2, %ymm4, %ymm4
  vmovdqu64 %ymm4, 224(%rdi)
  vpaddq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 224(%rbx)
  vpaddq %ymm1, %ymm5, %ymm2
  vpsubq %ymm0, %ymm2, %ymm2
  vmovdqu64 %ymm2, 224(%r9)
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%r11)
  nop
  nop
  nop
  nop
  ret
  .p2align 4
Lu_ifma384lanes1:
  prefetcht1 0(%r10)
  prefetcht1 64(%r10)
  prefetcht1 128(%r10)
  prefetcht1 192(%r10)
  addq $256, %r10
  vmovdqu64 224(%rdx), %ymm16
  vmovdqu64 224(%rsi), %ymm17
  vmovdqu64 96(%rax), %ymm18
  vpxorq %xmm19, %xmm19, %xmm19
  vmovdqu64 128(%rsi), %ymm20
  vpmadd52huq %ymm20, %ymm16, %ymm18
  vmovdqu64 192(%rdx), %ymm21
  vmovdqa64 %ymm19, %ymm22
  vmovdqu64 64(%rax), %ymm23
  vpmadd52luq %ymm16, %ymm20, %ymm22
  vmovdqu64 160(%rsi), %ymm24
  vpmadd52huq %ymm24, %ymm16, %ymm23
  vmovdqu64 96(%rsi), %ymm25
  vmovdqu 32(%rax), %ymm0
  vpmadd52huq %ymm21, %ymm17, %ymm0
  vmovdqu64 0(%rsi), %ymm26
  vmovdqu 0(%rax), %ymm1
  vpmadd52huq %ymm16, %ymm17, %ymm1
  vpmadd52luq %ymm21, %ymm24, %ymm22
  vmovdqu64 192(%rsi), %ymm27
  vpsllq $4, %ymm1, %ymm1
  vpaddq %ymm25, %ymm17, %ymm28
  vmovdqu64 160(%rdx), %ymm29
  vpmadd52luq %ymm29, %ymm27, %ymm22
  vmovdqu64 96(%rdx), %ymm30
  vmovdqu64 192(%rax), %ymm31
  vmovdqu 64(%rdx), %ymm2
  vpmadd52huq %ymm21, %ymm24, %ymm18
  vpaddq %ymm30, %ymm16, %ymm3
  vmovdqu 128(%rax), %ymm4
  vpmadd52huq %ymm29, %ymm17, %ymm23
  vpmadd52huq %ymm3, %ymm28, %ymm4
  vpmadd52huq %ymm27, %ymm16, %ymm0
  vpmadd52huq %ymm2, %ymm26, %ymm31
  vmovdqu 256(%rax), %ymm5
  vpmadd52huq %ymm29, %ymm27, %ymm18
  vmovdqu 32(%rdx), %ymm6
  vmovdqu 160(%rax), %ymm7
  vmovdqa64 %ymm4, %ymm8
  vmovdqu 128(%rdx), %ymm9
  vmovdqu 64(%rsi), %ymm10
  vpmadd52huq %ymm9, %ymm27, %ymm8
  vmovdqu 32(%rsi), %ymm11
  vpmadd52huq %ymm6, %ymm11, %ymm31
  vpmadd52luq %ymm3, %ymm28, %ymm5
  vpmadd52huq %ymm21, %ymm20, %ymm8
  vpmadd52huq %ymm21, %ymm27, %ymm23
  vpsllq $4, %ymm0, %ymm0
  vpsllq $4, %ymm23, %ymm12
  vpmadd52luq %ymm16, %ymm27, %ymm12
  vpmadd52luq %ymm16, %ymm17, %ymm0
  vpmadd52huq %ymm9, %ymm17, %ymm18
  vpsllq $4, %ymm18, %ymm13
  vpaddq %ymm20, %ymm26, %ymm18
  vmovdqu 288(%rax), %ymm14
  vpaddq %ymm21, %ymm2, %ymm23
  vpmadd52luq %ymm9, %ymm17, %ymm22
  vmovdqu 0(%rdx), %ymm15
  vpmadd52luq %ymm21, %ymm17, %ymm12
  vpmadd52huq %ymm15, %ymm10, %ymm31
  vpmadd52luq %ymm29, %ymm17, %ymm13
  vpmadd52huq %ymm23, %ymm18, %ymm4
  vpmadd52huq %ymm15, %ymm11, %ymm14
  vpsraq $20, %ymm1, %ymm17
  vpmadd52huq %ymm23, %ymm28, %ymm17
  vpmadd52luq %ymm3, %ymm18, %ymm19
  vpmadd52huq %ymm30, %ymm25, %ymm7
  vpsllq $4, %ymm31, %ymm31
  vpmadd52huq %ymm6, %ymm26, %ymm14
  vpmadd52luq %ymm30, %ymm26, %ymm31
  vpmadd52huq %ymm29, %ymm24, %ymm8
  vpmadd52luq %ymm16, %ymm24, %ymm13
  vpsubq %ymm7, %ymm8, %ymm7
  vpsllq $4, %ymm7, %ymm7
  vpsubq %ymm1, %ymm22, %ymm8
  vpaddq %ymm7, %ymm8, %ymm7
  vmovdqa64 %ymm5, %ymm16
  vpaddq %ymm29, %ymm6, %ymm22
  vpaddq %ymm27, %ymm10, %ymm8
  vpmadd52luq %ymm9, %ymm27, %ymm16
  vpmadd52luq %ymm22, %ymm8, %ymm19
  vpmadd52luq %ymm21, %ymm20, %ymm16
  vpmadd52luq %ymm21, %ymm27, %ymm13
  vpaddq %ymm24, %ymm11, %ymm21
  vmovdqa64 %ymm0, %ymm27
  vpsllq $4, %ymm14, %ymm14
  vpmadd52luq %ymm6, %ymm10, %ymm31
  vpmadd52luq %ymm29, %ymm24, %ymm16
  vpmadd52luq %ymm15, %ymm10, %ymm14
  vpmadd52luq %ymm23, %ymm21, %ymm19
  vpmadd52huq %ymm22, %ymm21, %ymm4
  vpmadd52luq %ymm15, %ymm25, %ymm31
  vpmadd52huq %ymm3, %ymm8, %ymm17
  vpmadd52luq %ymm30, %ymm25, %ymm27
  vpsubq %ymm27, %ymm16, %ymm16
  vpaddq %ymm9, %ymm15, %ymm27
  vpmadd52luq %ymm27, %ymm28, %ymm19
  vpmadd52huq %ymm27, %ymm8, %ymm4
  vpsllq $4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm19, %ymm4
  vpmadd52luq %ymm22, %ymm21, %ymm5
  vpmadd52luq %ymm27, %ymm8, %ymm5
  vpmadd52luq %ymm2, %ymm11, %ymm31
  vmovdqa64 %ymm17, %ymm19
  vpmadd52huq %ymm9, %ymm24, %ymm19
  vpaddq %ymm31, %ymm7, %ymm31
  vmovdqu64 %ymm31, 2432(%r14)
  vpaddq %ymm12, %ymm4, %ymm4
  vpsubq %ymm31, %ymm4, %ymm4
  vmovdqu64 224(%rax), %ymm31
  vpmadd52huq %ymm30, %ymm10, %ymm31
  vpmadd52huq %ymm27, %ymm21, %ymm17
  vpmadd52huq %ymm29, %ymm20, %ymm19
  vpmadd52huq %ymm2, %ymm25, %ymm31
  vpsubq %ymm31, %ymm19, %ymm19
  vpsllq $4, %ymm19, %ymm19
  vpaddq %ymm19, %ymm16, %ymm16
  vpsraq $20, %ymm0, %ymm19
  vpmadd52huq %ymm23, %ymm8, %ymm19
  vmovdqa64 %ymm1, %ymm31
  vpmadd52luq %ymm3, %ymm8, %ymm31
  vpmadd52luq %ymm23, %ymm28, %ymm31
  vpmadd52luq %ymm23, %ymm18, %ymm5
  vpmadd52luq %ymm6, %ymm11, %ymm14
  vpmadd52huq %ymm22, %ymm18, %ymm17
  vpmadd52huq %ymm22, %ymm28, %ymm19
  vpmadd52luq %ymm2, %ymm26, %ymm14
  vpsllq $4, %ymm17, %ymm17
  vpaddq %ymm17, %ymm5, %ymm5
  vpaddq %ymm13, %ymm5, %ymm5
  vpaddq %ymm14, %ymm16, %ymm14
  vpsubq %ymm14, %ymm5, %ymm5
  vpbroadcastq Lu_constants+248(%rip), %ymm17
  vmovdqu %ymm5, 2464(%r14)
  vmovdqu %ymm14, 2496(%r14)
  vmovdqu 320(%rax), %ymm5
  vmovdqa64 %ymm0, %ymm14
  vpmadd52huq %ymm2, %ymm10, %ymm5
  vpmadd52luq %ymm22, %ymm28, %ymm14
  vpmadd52luq %ymm17, %ymm1, %ymm31
  vpmadd52huq %ymm6, %ymm25, %ymm5
  vpmadd52huq %ymm3, %ymm21, %ymm19
  vpmadd52luq %ymm23, %ymm8, %ymm14
  vpmadd52luq %ymm17, %ymm0, %ymm14
  vpsubq %ymm1, %ymm12, %ymm1
  vmovdqu64 416(%rax), %ymm17
  vpmadd52huq %ymm27, %ymm28, %ymm17
  vmovdqa64 %ymm31, %ymm28
  vpmadd52luq %ymm29, %ymm20, %ymm28
  vpmadd52luq %ymm9, %ymm24, %ymm28
  vmovdqu64 448(%rax), %ymm24
  vpmadd52huq %ymm15, %ymm25, %ymm24
  vpmadd52huq %ymm22, %ymm8, %ymm17
  vmovdqa64 %ymm12, %ymm29
  vpmadd52luq %ymm2, %ymm25, %ymm29
  vpmadd52huq %ymm30, %ymm26, %ymm24
  vmovdqa64 %ymm19, %ymm8
  vpmadd52huq %ymm9, %ymm20, %ymm8
  vpmadd52huq %ymm30, %ymm11, %ymm5
  vpsubq %ymm5, %ymm8, %ymm5
  vpmadd52huq %ymm23, %ymm21, %ymm17
  vpmadd52huq %ymm2, %ymm11, %ymm24
  vmovdqu 352(%rax), %ymm8
  vpmadd52huq %ymm15, %ymm26, %ymm8
  vmovdqa64 %ymm13, %ymm23
  vpmadd52luq %ymm6, %ymm25, %ymm23
  vpmadd52luq %ymm27, %ymm21, %ymm31
  vpmadd52luq %ymm30, %ymm10, %ymm29
  vpsllq $4, %ymm8, %ymm8
  vpmadd52luq %ymm3, %ymm21, %ymm14
  vpmadd52huq %ymm27, %ymm18, %ymm19
  vpmadd52luq %ymm2, %ymm10, %ymm23
  vmovdqa64 %ymm14, %ymm21
  vpsllq $4, %ymm5, %ymm2
  vpsubq %ymm29, %ymm28, %ymm5
  vmovdqu64 2464(%r14), %ymm25
  vpmadd52luq %ymm6, %ymm26, %ymm8
  vpsllq $4, %ymm19, %ymm19
  vpmadd52huq %ymm3, %ymm18, %ymm17
  vpmadd52luq %ymm22, %ymm18, %ymm31
  vpaddq %ymm19, %ymm31, %ymm3
  vpmadd52huq %ymm6, %ymm10, %ymm24
  vpaddq %ymm2, %ymm5, %ymm2
  vpsubq %ymm24, %ymm17, %ymm5
  vpsllq $4, %ymm5, %ymm5
  vpmadd52luq %ymm9, %ymm20, %ymm21
  vpsraq $32, %ymm4, %ymm6
  vpaddq %ymm1, %ymm6, %ymm1
  vpsrlq $16, %ymm1, %ymm6
  vpsubq %ymm13, %ymm16, %ymm9
  vpaddq 2432(%r14), %ymm2, %ymm10
  vpaddq %ymm6, %ymm5, %ymm5
  vpsubq %ymm0, %ymm13, %ymm0
  vpmadd52luq %ymm30, %ymm11, %ymm23
  vmovdqu64 Lu_wide+0(%rip), %ymm19
  vpsubq %ymm23, %ymm21, %ymm13
  vpaddq %ymm5, %ymm13, %ymm5
  vpaddq 384(%rax), %ymm3, %ymm3
  vmovdqa64 %ymm5, %ymm20
  vpsubq %ymm12, %ymm7, %ymm12
  vpsraq $32, %ymm25, %ymm13
  vpsllq $4, %ymm17, %ymm17
  vpsubq %ymm7, %ymm2, %ymm21
  vpsraq $32, %ymm10, %ymm22
  vpmadd52luq %ymm27, %ymm18, %ymm14
  vpaddq %ymm0, %ymm13, %ymm0
  vpmadd52luq %ymm15, %ymm26, %ymm20
  vpshufb %ymm19, %ymm0, %ymm25{%k2}
  vpmadd52luq %ymm15, %ymm11, %ymm8
  vpaddq %ymm8, %ymm2, %ymm8
  vpshufb %ymm19, %ymm1, %ymm4{%k2}
  vpaddq %ymm6, %ymm16, %ymm1
  vpaddq %ymm17, %ymm14, %ymm6
  vpsrlq $16, %ymm0, %ymm0
  vpaddq %ymm7, %ymm3, %ymm3
  vpsubq %ymm8, %ymm3, %ymm3
  vpaddq %ymm21, %ymm22, %ymm7
  vpshufb %ymm19, %ymm7, %ymm10{%k2}
  vpaddq 2496(%r14), %ymm5, %ymm11
  vpaddq %ymm0, %ymm4, %ymm0
  vmovdqu %ymm0, 224(%rdi)
  vpsubq %ymm16, %ymm5, %ymm0
  vpsraq $32, %ymm3, %ymm4
  vpsraq $32, %ymm11, %ymm13
  vpaddq %ymm0, %ymm13, %ymm0
  vpaddq %ymm1, %ymm6, %ymm1
  vpsubq %ymm20, %ymm1, %ymm1
  vpsraq $32, %ymm1, %ymm6
  vpaddq %ymm9, %ymm6, %ymm6
  vpaddq %ymm12, %ymm4, %ymm4
  vpshufb %ymm19, %ymm0, %ymm11{%k2}
  vpshufb %ymm19, %ymm6, %ymm1{%k2}
  vpsraq $32, %ymm8, %ymm9
  vpsrlq $16, %ymm4, %ymm12
  vpaddq %ymm12, %ymm25, %ymm12
  vpsubq %ymm2, %ymm9, %ymm2
  vpsrlq $16, %ymm0, %ymm0
  vpaddq %ymm0, %ymm10, %ymm0
  vpshufb %ymm19, %ymm2, %ymm8{%k2}
  vpsraq $32, %ymm20, %ymm9
  vpshufb %ymm19, %ymm4, %ymm3{%k2}
  vpsrlq $16, %ymm7, %ymm4
  vpsrlq $16, %ymm6, %ymm6
  vmovdqu %ymm0, 96(%rdi)
  vpaddq %ymm4, %ymm1, %ymm0
  vpsrlq $16, %ymm2, %ymm1
  vpaddq %ymm1, %ymm11, %ymm1
  vmovdqu %ymm1, 64(%rdi)
  vpaddq %ymm6, %ymm3, %ymm1
  vpsubq %ymm5, %ymm9, %ymm2
  vmovdqu %ymm12, 192(%rdi)
  vpsrlq $16, %ymm2, %ymm3
  vpshufb %ymm19, %ymm2, %ymm20{%k2}
  vpaddq %ymm3, %ymm8, %ymm2
  vmovdqu %ymm2, 32(%rdi)
  vmovdqu64 %ymm20, 0(%rdi)
  vmovdqu %ymm0, 128(%rdi)
  vmovdqu %ymm1, 160(%rdi)
  testl %ebp, %ebp
  je Lu_ifma384lanes1_free0
  lfence
Lu_ifma384lanes1_free0:
  ret
  .p2align 4
Lu_ifma384lanes2:
  vmovdqu 0(%rdx), %ymm15
  vptestmd Lu_wide+37920(%rip), %ymm15, %k1
  vmovdqu 32(%rdx), %ymm14
  vptestmd Lu_wide+37920(%rip), %ymm14, %k3
  prefetcht1 0(%r10)
  prefetcht1 64(%r10)
  prefetcht1 128(%r10)
  prefetcht1 192(%r10)
  prefetcht1 256(%r10)
  prefetcht1 320(%r10)
  prefetcht1 384(%r10)
  prefetcht1 448(%r10)
  addq $512, %r10
  vmovdqu 0(%rcx), %ymm13
  vptestmq %ymm13, %ymm13, %k4
  vmovdqu 0(%r8), %ymm13
  vptestmq %ymm13, %ymm13, %k5
  vmovdqu 32(%rcx), %ymm13
  vptestmq %ymm13, %ymm13, %k6
  vmovdqu 32(%r8), %ymm13
  vptestmq %ymm13, %ymm13, %k7
  vmovdqu 0(%rsi), %ymm0
  vpermt2d 32(%rsi), %ymm15, %ymm0
  vmovdqu 64(%rsi), %ymm1
  vpermt2d 96(%rsi), %ymm15, %ymm1
  vmovdqa32 %ymm1, %ymm0{%k1}
  vmovdqu 128(%rsi), %ymm1
  vpermt2d 160(%rsi), %ymm15, %ymm1
  vmovdqu 192(%rsi), %ymm2
  vpermt2d 224(%rsi), %ymm15, %ymm2
  vmovdqa32 %ymm2, %ymm1{%k1}
  vpunpckldq %ymm1, %ymm0, %ymm2
  vpunpckhdq %ymm1, %ymm0, %ymm0
  vmovdqu 3072(%rsi), %ymm1
  vpermt2d 3104(%rsi), %ymm14, %ymm1
  vmovdqu 3136(%rsi), %ymm3
  vpermt2d 3168(%rsi), %ymm14, %ymm3
  vmovdqa32 %ymm3, %ymm1{%k3}
  vmovdqu 3200(%rsi), %ymm3
  vpermt2d 3232(%rsi), %ymm14, %ymm3
  vmovdqu 3264(%rsi), %ymm4
  vpermt2d 3296(%rsi), %ymm14, %ymm4
  vmovdqa32 %ymm4, %ymm3{%k3}
  vpunpckldq %ymm3, %ymm1, %ymm4
  vpunpckhdq %ymm3, %ymm1, %ymm1
  vpbroadcastq Lu_constants+288(%rip), %ymm3
  vpandq %ymm3, %ymm2, %ymm5
  vpbroadcastq Lu_constants+1464(%rip), %ymm6
  vpsubq %ymm5, %ymm6, %ymm5{%k4}
  vpandq %ymm3, %ymm0, %ymm7
  vpsubq %ymm7, %ymm6, %ymm7{%k5}
  vpandq %ymm3, %ymm4, %ymm8
  vpsubq %ymm8, %ymm6, %ymm8{%k6}
  vpandq %ymm3, %ymm1, %ymm9
  vpsubq %ymm9, %ymm6, %ymm9{%k7}
  vpaddq %ymm8, %ymm6, %ymm10
  vpsubq %ymm5, %ymm10, %ymm10
  vmovdqu64 %ymm10, 0(%rdi)
  vpaddq %ymm8, %ymm5, %ymm5
  vmovdqu64 %ymm5, 0(%rbx)
  vpaddq %ymm9, %ymm6, %ymm5
  vpsubq %ymm7, %ymm5, %ymm5
  vmovdqu64 %ymm5, 0(%r9)
  vpaddq %ymm9, %ymm7, %ymm5
  vmovdqu64 %ymm5, 0(%r11)
  vmovdqu 256(%rsi), %ymm5
  vpermt2d 288(%rsi), %ymm15, %ymm5
  vmovdqu 320(%rsi), %ymm6
  vpermt2d 352(%rsi), %ymm15, %ymm6
  vmovdqa32 %ymm6, %ymm5{%k1}
  vmovdqu 384(%rsi), %ymm6
  vpermt2d 416(%rsi), %ymm15, %ymm6
  vmovdqu 448(%rsi), %ymm7
  vpermt2d 480(%rsi), %ymm15, %ymm7
  vmovdqa32 %ymm7, %ymm6{%k1}
  vpunpckldq %ymm6, %ymm5, %ymm7
  vpunpckhdq %ymm6, %ymm5, %ymm5
  vmovdqu 3328(%rsi), %ymm6
  vpermt2d 3360(%rsi), %ymm14, %ymm6
  vmovdqu 3392(%rsi), %ymm8
  vpermt2d 3424(%rsi), %ymm14, %ymm8
  vmovdqa32 %ymm8, %ymm6{%k3}
  vmovdqu 3456(%rsi), %ymm8
  vpermt2d 3488(%rsi), %ymm14, %ymm8
  vmovdqu 3520(%rsi), %ymm9
  vpermt2d 3552(%rsi), %ymm14, %ymm9
  vmovdqa32 %ymm9, %ymm8{%k3}
  vpunpckldq %ymm8, %ymm6, %ymm9
  vpunpckhdq %ymm8, %ymm6, %ymm6
  vpshrdq $48, %ymm7, %ymm2, %ymm2
  vpandq %ymm3, %ymm2, %ymm2
  vpsubq %ymm2, %ymm3, %ymm2{%k4}
  vpshrdq $48, %ymm5, %ymm0, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpsubq %ymm0, %ymm3, %ymm0{%k5}
  vpshrdq $48, %ymm9, %ymm4, %ymm4
  vpandq %ymm3, %ymm4, %ymm4
  vpsubq %ymm4, %ymm3, %ymm4{%k6}
  vpshrdq $48, %ymm6, %ymm1, %ymm1
  vpandq %ymm3, %ymm1, %ymm1
  vpsubq %ymm1, %ymm3, %ymm1{%k7}
  vpaddq %ymm4, %ymm3, %ymm8
  vpsubq %ymm2, %ymm8, %ymm8
  vmovdqu64 %ymm8, 32(%rdi)
  vpaddq %ymm4, %ymm2, %ymm2
  vmovdqu64 %ymm2, 32(%rbx)
  vpaddq %ymm1, %ymm3, %ymm2
  vpsubq %ymm0, %ymm2, %ymm2
  vmovdqu64 %ymm2, 32(%r9)
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%r11)
  vmovdqu 512(%rsi), %ymm0
  vpermt2d 544(%rsi), %ymm15, %ymm0
  vmovdqu 576(%rsi), %ymm1
  vpermt2d 608(%rsi), %ymm15, %ymm1
  vmovdqa32 %ymm1, %ymm0{%k1}
  vmovdqu 640(%rsi), %ymm1
  vpermt2d 672(%rsi), %ymm15, %ymm1
  vmovdqu 704(%rsi), %ymm2
  vpermt2d 736(%rsi), %ymm15, %ymm2
  vmovdqa32 %ymm2, %ymm1{%k1}
  vpunpckldq %ymm1, %ymm0, %ymm2
  vpunpckhdq %ymm1, %ymm0, %ymm0
  vmovdqu 3584(%rsi), %ymm1
  vpermt2d 3616(%rsi), %ymm14, %ymm1
  vmovdqu 3648(%rsi), %ymm4
  vpermt2d 3680(%rsi), %ymm14, %ymm4
  vmovdqa32 %ymm4, %ymm1{%k3}
  vmovdqu 3712(%rsi), %ymm4
  vpermt2d 3744(%rsi), %ymm14, %ymm4
  vmovdqu 3776(%rsi), %ymm8
  vpermt2d 3808(%rsi), %ymm14, %ymm8
  vmovdqa32 %ymm8, %ymm4{%k3}
  vpunpckldq %ymm4, %ymm1, %ymm8
  vpunpckhdq %ymm4, %ymm1, %ymm1
  vpshrdq $32, %ymm2, %ymm7, %ymm4
  vpandq %ymm3, %ymm4, %ymm4
  vpbroadcastq Lu_constants+1472(%rip), %ymm7
  vpsubq %ymm4, %ymm7, %ymm4{%k4}
  vpshrdq $32, %ymm0, %ymm5, %ymm5
  vpandq %ymm3, %ymm5, %ymm5
  vpsubq %ymm5, %ymm7, %ymm5{%k5}
  vpshrdq $32, %ymm8, %ymm9, %ymm9
  vpandq %ymm3, %ymm9, %ymm9
  vpsubq %ymm9, %ymm7, %ymm9{%k6}
  vpshrdq $32, %ymm1, %ymm6, %ymm6
  vpandq %ymm3, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm6{%k7}
  vpaddq %ymm9, %ymm7, %ymm10
  vpsubq %ymm4, %ymm10, %ymm10
  vmovdqu64 %ymm10, 64(%rdi)
  vpaddq %ymm9, %ymm4, %ymm4
  vmovdqu64 %ymm4, 64(%rbx)
  vpaddq %ymm6, %ymm7, %ymm4
  vpsubq %ymm5, %ymm4, %ymm4
  vmovdqu64 %ymm4, 64(%r9)
  vpaddq %ymm6, %ymm5, %ymm4
  vmovdqu64 %ymm4, 64(%r11)
  vpsrlq $16, %ymm2, %ymm2
  vpbroadcastq Lu_constants+312(%rip), %ymm4
  vpsubq %ymm2, %ymm4, %ymm2{%k4}
  vpsrlq $16, %ymm0, %ymm0
  vpsubq %ymm0, %ymm4, %ymm0{%k5}
  vpsrlq $16, %ymm8, %ymm5
  vpsubq %ymm5, %ymm4, %ymm5{%k6}
  vpsrlq $16, %ymm1, %ymm1
  vpsubq %ymm1, %ymm4, %ymm1{%k7}
  vpaddq %ymm5, %ymm4, %ymm6
  vpsubq %ymm2, %ymm6, %ymm6
  vmovdqu64 %ymm6, 96(%rdi)
  vpaddq %ymm5, %ymm2, %ymm2
  vmovdqu64 %ymm2, 96(%rbx)
  vpaddq %ymm1, %ymm4, %ymm2
  vpsubq %ymm0, %ymm2, %ymm2
  vmovdqu64 %ymm2, 96(%r9)
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%r11)
  vmovdqu 768(%rsi), %ymm0
  vpermt2d 800(%rsi), %ymm15, %ymm0
  vmovdqu 832(%rsi), %ymm1
  vpermt2d 864(%rsi), %ymm15, %ymm1
  vmovdqa32 %ymm1, %ymm0{%k1}
  vmovdqu 896(%rsi), %ymm1
  vpermt2d 928(%rsi), %ymm15, %ymm1
  vmovdqu 960(%rsi), %ymm2
  vpermt2d 992(%rsi), %ymm15, %ymm2
  vmovdqa32 %ymm2, %ymm1{%k1}
  vpunpckldq %ymm1, %ymm0, %ymm2
  vpunpckhdq %ymm1, %ymm0, %ymm0
  vmovdqu 3840(%rsi), %ymm1
  vpermt2d 3872(%rsi), %ymm14, %ymm1
  vmovdqu 3904(%rsi), %ymm5
  vpermt2d 3936(%rsi), %ymm14, %ymm5
  vmovdqa32 %ymm5, %ymm1{%k3}
  vmovdqu 3968(%rsi), %ymm5
  vpermt2d 4000(%rsi), %ymm14, %ymm5
  vmovdqu 4032(%rsi), %ymm6
  vpermt2d 4064(%rsi), %ymm14, %ymm6
  vmovdqa32 %ymm6, %ymm5{%k3}
  vpunpckldq %ymm5, %ymm1, %ymm6
  vpunpckhdq %ymm5, %ymm1, %ymm1
  vpandq %ymm3, %ymm2, %ymm5
  vpsubq %ymm5, %ymm4, %ymm5{%k4}
  vpandq %ymm3, %ymm0, %ymm7
  vpsubq %ymm7, %ymm4, %ymm7{%k5}
  vpandq %ymm3, %ymm6, %ymm8
  vpsubq %ymm8, %ymm4, %ymm8{%k6}
  vpandq %ymm3, %ymm1, %ymm9
  vpsubq %ymm9, %ymm4, %ymm9{%k7}
  vpaddq %ymm8, %ymm4, %ymm10
  vpsubq %ymm5, %ymm10, %ymm10
  vmovdqu64 %ymm10, 128(%rdi)
  vpaddq %ymm8, %ymm5, %ymm5
  vmovdqu64 %ymm5, 128(%rbx)
  vpaddq %ymm9, %ymm4, %ymm5
  vpsubq %ymm7, %ymm5, %ymm5
  vmovdqu64 %ymm5, 128(%r9)
  vpaddq %ymm9, %ymm7, %ymm5
  vmovdqu64 %ymm5, 128(%r11)
  vmovdqu 1024(%rsi), %ymm5
  vpermt2d 1056(%rsi), %ymm15, %ymm5
  vmovdqu 1088(%rsi), %ymm7
  vpermt2d 1120(%rsi), %ymm15, %ymm7
  vmovdqa32 %ymm7, %ymm5{%k1}
  vmovdqu 1152(%rsi), %ymm7
  vpermt2d 1184(%rsi), %ymm15, %ymm7
  vmovdqu 1216(%rsi), %ymm8
  vpermt2d 1248(%rsi), %ymm15, %ymm8
  vmovdqa32 %ymm8, %ymm7{%k1}
  vpunpckldq %ymm7, %ymm5, %ymm8
  vpunpckhdq %ymm7, %ymm5, %ymm5
  vmovdqu 4096(%rsi), %ymm7
  vpermt2d 4128(%rsi), %ymm14, %ymm7
  vmovdqu 4160(%rsi), %ymm9
  vpermt2d 4192(%rsi), %ymm14, %ymm9
  vmovdqa32 %ymm9, %ymm7{%k3}
  vmovdqu 4224(%rsi), %ymm9
  vpermt2d 4256(%rsi), %ymm14, %ymm9
  vmovdqu 4288(%rsi), %ymm10
  vpermt2d 4320(%rsi), %ymm14, %ymm10
  vmovdqa32 %ymm10, %ymm9{%k3}
  vpunpckldq %ymm9, %ymm7, %ymm10
  vpunpckhdq %ymm9, %ymm7, %ymm7
  vpshrdq $48, %ymm8, %ymm2, %ymm2
  vpandq %ymm3, %ymm2, %ymm2
  vpsubq %ymm2, %ymm4, %ymm2{%k4}
  vpshrdq $48, %ymm5, %ymm0, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpsubq %ymm0, %ymm4, %ymm0{%k5}
  vpshrdq $48, %ymm10, %ymm6, %ymm6
  vpandq %ymm3, %ymm6, %ymm6
  vpsubq %ymm6, %ymm4, %ymm6{%k6}
  vpshrdq $48, %ymm7, %ymm1, %ymm1
  vpandq %ymm3, %ymm1, %ymm1
  vpsubq %ymm1, %ymm4, %ymm1{%k7}
  vpaddq %ymm6, %ymm4, %ymm9
  vpsubq %ymm2, %ymm9, %ymm9
  vmovdqu64 %ymm9, 160(%rdi)
  vpaddq %ymm6, %ymm2, %ymm2
  vmovdqu64 %ymm2, 160(%rbx)
  vpaddq %ymm1, %ymm4, %ymm2
  vpsubq %ymm0, %ymm2, %ymm2
  vmovdqu64 %ymm2, 160(%r9)
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%r11)
  vmovdqu 1280(%rsi), %ymm0
  vpermt2d 1312(%rsi), %ymm15, %ymm0
  vmovdqu 1344(%rsi), %ymm1
  vpermt2d 1376(%rsi), %ymm15, %ymm1
  vmovdqa32 %ymm1, %ymm0{%k1}
  vmovdqu 1408(%rsi), %ymm1
  vpermt2d 1440(%rsi), %ymm15, %ymm1
  vmovdqu 1472(%rsi), %ymm2
  vpermt2d 1504(%rsi), %ymm15, %ymm2
  vmovdqa32 %ymm2, %ymm1{%k1}
  vpunpckldq %ymm1, %ymm0, %ymm2
  vpunpckhdq %ymm1, %ymm0, %ymm0
  vmovdqu 4352(%rsi), %ymm1
  vpermt2d 4384(%rsi), %ymm14, %ymm1
  vmovdqu 4416(%rsi), %ymm6
  vpermt2d 4448(%rsi), %ymm14, %ymm6
  vmovdqa32 %ymm6, %ymm1{%k3}
  vmovdqu 4480(%rsi), %ymm6
  vpermt2d 4512(%rsi), %ymm14, %ymm6
  vmovdqu 4544(%rsi), %ymm9
  vpermt2d 4576(%rsi), %ymm14, %ymm9
  vmovdqa32 %ymm9, %ymm6{%k3}
  vpunpckldq %ymm6, %ymm1, %ymm9
  vpunpckhdq %ymm6, %ymm1, %ymm1
  vpshrdq $32, %ymm2, %ymm8, %ymm6
  vpandq %ymm3, %ymm6, %ymm6
  vpsubq %ymm6, %ymm4, %ymm6{%k4}
  vpshrdq $32, %ymm0, %ymm5, %ymm5
  vpandq %ymm3, %ymm5, %ymm5
  vpsubq %ymm5, %ymm4, %ymm5{%k5}
  vpshrdq $32, %ymm9, %ymm10, %ymm8
  vpandq %ymm3, %ymm8, %ymm8
  vpsubq %ymm8, %ymm4, %ymm8{%k6}
  vpshrdq $32, %ymm1, %ymm7, %ymm7
  vpandq %ymm3, %ymm7, %ymm3
  vpsubq %ymm3, %ymm4, %ymm3{%k7}
  vpaddq %ymm8, %ymm4, %ymm7
  vpsubq %ymm6, %ymm7, %ymm7
  vmovdqu64 %ymm7, 192(%rdi)
  vpaddq %ymm8, %ymm6, %ymm6
  vmovdqu64 %ymm6, 192(%rbx)
  vpaddq %ymm3, %ymm4, %ymm6
  vpsubq %ymm5, %ymm6, %ymm6
  vmovdqu64 %ymm6, 192(%r9)
  vpaddq %ymm3, %ymm5, %ymm3
  vmovdqu64 %ymm3, 192(%r11)
  vpsrlq $16, %ymm2, %ymm2
  vpsubq %ymm2, %ymm4, %ymm2{%k4}
  vpsrlq $16, %ymm0, %ymm0
  vpsubq %ymm0, %ymm4, %ymm0{%k5}
  vpsrlq $16, %ymm9, %ymm3
  vpsubq %ymm3, %ymm4, %ymm3{%k6}
  vpsrlq $16, %ymm1, %ymm1
  vpsubq %ymm1, %ymm4, %ymm1{%k7}
  vpaddq %ymm3, %ymm4, %ymm5
  vpsubq %ymm2, %ymm5, %ymm5
  vmovdqu64 %ymm5, 224(%rdi)
  vpaddq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 224(%rbx)
  vpaddq %ymm1, %ymm4, %ymm2
  vpsubq %ymm0, %ymm2, %ymm2
  vmovdqu64 %ymm2, 224(%r9)
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%r11)
  ret
  .p2align 4
Lu_ifma384lanes3:
  prefetcht1 0(%r10)
  prefetcht1 64(%r10)
  prefetcht1 128(%r10)
  prefetcht1 192(%r10)
  addq $256, %r10
  vmovdqu 64(%rax), %ymm0
  vmovdqu64 192(%rsi), %ymm16
  vpaddq %ymm16, %ymm16, %ymm17
  vmovdqu64 128(%rax), %ymm18
  vmovdqu64 224(%rsi), %ymm19
  vmovdqu64 160(%rsi), %ymm20
  vpaddq %ymm20, %ymm20, %ymm21
  vpxorq %xmm22, %xmm22, %xmm22
  vpmadd52huq %ymm16, %ymm16, %ymm0
  vmovdqu64 64(%rsi), %ymm23
  vmovdqu 32(%rax), %ymm1
  vmovdqu64 96(%rsi), %ymm24
  vpaddq %ymm24, %ymm19, %ymm25
  vpmadd52huq %ymm19, %ymm21, %ymm0
  vmovdqu 0(%rsi), %ymm2
  vmovdqu64 32(%rsi), %ymm26
  vmovdqa64 %ymm22, %ymm27
  vmovdqu 0(%rax), %ymm3
  vmovdqu 128(%rsi), %ymm4
  vpmadd52huq %ymm25, %ymm25, %ymm18
  vmovdqu 160(%rax), %ymm5
  vmovdqu 96(%rax), %ymm6
  vpaddq %ymm4, %ymm4, %ymm28
  vpmadd52huq %ymm19, %ymm19, %ymm3
  vpsllq $4, %ymm3, %ymm3
  vpmadd52luq %ymm19, %ymm28, %ymm27
  vpmadd52luq %ymm16, %ymm21, %ymm27
  vpsllq $4, %ymm0, %ymm0
  vpmadd52huq %ymm19, %ymm17, %ymm1
  vpmadd52huq %ymm16, %ymm21, %ymm6
  vmovdqu64 256(%rax), %ymm29
  vpaddq %ymm20, %ymm26, %ymm30
  vmovdqa64 %ymm18, %ymm31
  vpmadd52huq %ymm19, %ymm28, %ymm6
  vpaddq %ymm23, %ymm23, %ymm7
  vpsraq $20, %ymm3, %ymm8
  vmovdqa64 %ymm3, %ymm9
  vpmadd52luq %ymm25, %ymm25, %ymm29
  vpsllq $4, %ymm1, %ymm1
  vpmadd52huq %ymm30, %ymm30, %ymm18
  vmovdqu 288(%rax), %ymm10
  vpsubq %ymm3, %ymm27, %ymm11
  vpsllq $4, %ymm6, %ymm6
  vpmadd52huq %ymm16, %ymm28, %ymm31
  vpmadd52huq %ymm20, %ymm20, %ymm31
  vmovdqa64 %ymm29, %ymm27
  vpmadd52luq %ymm16, %ymm28, %ymm27
  vpmadd52luq %ymm16, %ymm16, %ymm6
  vpmadd52luq %ymm19, %ymm17, %ymm0
  vpmadd52luq %ymm19, %ymm19, %ymm1
  vpaddq %ymm4, %ymm2, %ymm17
  vpaddq %ymm17, %ymm17, %ymm12
  vpmadd52luq %ymm19, %ymm21, %ymm6
  vmovdqu 224(%rax), %ymm13
  vpaddq %ymm2, %ymm2, %ymm19
  vpmadd52huq %ymm24, %ymm24, %ymm5
  vpaddq %ymm16, %ymm23, %ymm16
  vpmadd52huq %ymm16, %ymm12, %ymm18
  vmovdqu 192(%rax), %ymm14
  vpmadd52huq %ymm26, %ymm26, %ymm14
  vpsubq %ymm5, %ymm31, %ymm5
  vpmadd52huq %ymm23, %ymm19, %ymm14
  vpsllq $4, %ymm14, %ymm14
  vpaddq %ymm16, %ymm16, %ymm21
  vpaddq %ymm30, %ymm30, %ymm31
  vpmadd52huq %ymm26, %ymm19, %ymm10
  vpmadd52luq %ymm16, %ymm31, %ymm22
  vpmadd52luq %ymm20, %ymm20, %ymm27
  vpmadd52luq %ymm25, %ymm12, %ymm22
  vpsllq $4, %ymm18, %ymm15
  vpmadd52huq %ymm25, %ymm21, %ymm8
  vmovdqa64 %ymm8, %ymm18
  vpaddq %ymm15, %ymm22, %ymm15
  vpsllq $4, %ymm10, %ymm10
  vpmadd52luq %ymm23, %ymm19, %ymm10
  vpmadd52huq %ymm24, %ymm7, %ymm13
  vmovdqa64 %ymm1, %ymm22
  vpmadd52luq %ymm30, %ymm30, %ymm29
  vpmadd52luq %ymm24, %ymm24, %ymm22
  vpmadd52luq %ymm25, %ymm21, %ymm9
  vpmadd52huq %ymm20, %ymm28, %ymm18
  vpmadd52huq %ymm30, %ymm12, %ymm8
  vpsubq %ymm13, %ymm18, %ymm13
  vpsllq $4, %ymm5, %ymm5
  vpbroadcastq Lu_constants+248(%rip), %ymm18
  vpmadd52luq %ymm18, %ymm3, %ymm9
  vmovdqa64 %ymm9, %ymm21
  vpsubq %ymm22, %ymm27, %ymm22
  vmovdqa64 %ymm1, %ymm27
  vpmadd52luq %ymm16, %ymm12, %ymm29
  vpmadd52luq %ymm20, %ymm28, %ymm21
  vpaddq %ymm5, %ymm11, %ymm5
  vpsllq $4, %ymm13, %ymm11
  vpaddq %ymm26, %ymm26, %ymm20
  vmovdqa64 %ymm0, %ymm28
  vpmadd52luq %ymm23, %ymm20, %ymm14
  vpaddq %ymm11, %ymm22, %ymm11
  vpmadd52luq %ymm24, %ymm7, %ymm28
  vmovdqu 448(%rax), %ymm7
  vpmadd52huq %ymm23, %ymm20, %ymm7
  vpsraq $20, %ymm1, %ymm22
  vpmadd52luq %ymm25, %ymm31, %ymm27
  vpmadd52luq %ymm26, %ymm26, %ymm10
  vpaddq %ymm10, %ymm11, %ymm10
  vmovdqu 416(%rax), %ymm13
  vpmadd52luq %ymm24, %ymm19, %ymm14
  vpmadd52huq %ymm16, %ymm16, %ymm22
  vpaddq %ymm14, %ymm5, %ymm14
  vpmadd52huq %ymm25, %ymm31, %ymm22
  vpmadd52huq %ymm16, %ymm31, %ymm13
  vpsllq $4, %ymm8, %ymm8
  vpsubq %ymm28, %ymm21, %ymm21
  vmovdqu64 352(%rax), %ymm28
  vpmadd52huq %ymm25, %ymm12, %ymm13
  vmovdqa64 %ymm22, %ymm25
  vpmadd52luq %ymm16, %ymm16, %ymm27
  vpmadd52huq %ymm17, %ymm17, %ymm22
  vmovdqu64 320(%rax), %ymm16
  vpaddq %ymm8, %ymm29, %ymm8
  vpmadd52huq %ymm24, %ymm20, %ymm16
  vpaddq %ymm6, %ymm8, %ymm8
  vpsubq %ymm3, %ymm0, %ymm3
  vpmadd52luq %ymm18, %ymm1, %ymm27
  vpaddq %ymm0, %ymm15, %ymm15
  vpmadd52luq %ymm30, %ymm12, %ymm9
  vmovdqa64 %ymm6, %ymm18
  vpsllq $4, %ymm13, %ymm12
  vpsubq %ymm14, %ymm15, %ymm15
  vpsubq %ymm10, %ymm8, %ymm8
  vpsubq %ymm1, %ymm6, %ymm1
  vpmadd52luq %ymm24, %ymm20, %ymm18
  vpmadd52huq %ymm4, %ymm4, %ymm25
  vpmadd52huq %ymm23, %ymm23, %ymm16
  vpsubq %ymm16, %ymm25, %ymm16
  vpmadd52huq %ymm2, %ymm2, %ymm28
  vpsllq $4, %ymm28, %ymm20
  vpmadd52luq %ymm26, %ymm19, %ymm20
  vpsllq $4, %ymm16, %ymm16
  vpaddq %ymm16, %ymm21, %ymm16
  vpaddq %ymm20, %ymm16, %ymm20
  vpsraq $32, %ymm20, %ymm21
  vpsubq %ymm16, %ymm21, %ymm21
  vpsrlq $16, %ymm21, %ymm25
  vpaddq %ymm16, %ymm14, %ymm14
  vpsubq %ymm5, %ymm16, %ymm16
  vpmadd52huq %ymm24, %ymm19, %ymm7
  vpsubq %ymm7, %ymm13, %ymm7
  vpsllq $4, %ymm7, %ymm7
  vmovdqu64 Lu_wide+0(%rip), %ymm19
  vpsraq $32, %ymm14, %ymm13
  vpaddq %ymm16, %ymm13, %ymm13
  vpmadd52luq %ymm23, %ymm23, %ymm18
  vmovdqa64 %ymm27, %ymm16
  vpmadd52luq %ymm4, %ymm4, %ymm16
  vpsraq $32, %ymm15, %ymm4
  vpaddq %ymm3, %ymm4, %ymm3
  vpshufb %ymm19, %ymm3, %ymm15{%k2}
  vpsrlq $16, %ymm3, %ymm3
  vpsraq $32, %ymm8, %ymm4
  vpaddq %ymm1, %ymm4, %ymm1
  vpsubq %ymm18, %ymm16, %ymm4
  vpaddq %ymm3, %ymm7, %ymm7
  vpaddq %ymm7, %ymm4, %ymm4
  vmovdqa64 %ymm4, %ymm16
  vpmadd52luq %ymm17, %ymm17, %ymm27
  vpaddq %ymm12, %ymm27, %ymm7
  vpsubq %ymm6, %ymm11, %ymm6
  vpaddq %ymm3, %ymm11, %ymm3
  vpaddq %ymm3, %ymm7, %ymm3
  vpmadd52luq %ymm2, %ymm2, %ymm16
  vpsubq %ymm11, %ymm4, %ymm2
  vpsraq $32, %ymm16, %ymm7
  vpsubq %ymm16, %ymm3, %ymm3
  vpsllq $4, %ymm22, %ymm11
  vpaddq %ymm11, %ymm9, %ymm9
  vpaddq 384(%rax), %ymm9, %ymm9
  vpaddq %ymm5, %ymm9, %ymm9
  vpsubq %ymm20, %ymm9, %ymm9
  vpshufb %ymm19, %ymm21, %ymm20{%k2}
  vpsubq %ymm4, %ymm7, %ymm7
  vpshufb %ymm19, %ymm7, %ymm16{%k2}
  vpshufb %ymm19, %ymm13, %ymm14{%k2}
  vpaddq %ymm4, %ymm10, %ymm4
  vpsubq %ymm0, %ymm5, %ymm0
  vmovdqu64 %ymm16, 0(%rdi)
  vpsraq $32, %ymm4, %ymm5
  vpaddq %ymm2, %ymm5, %ymm2
  vpsrlq $16, %ymm2, %ymm5
  vpaddq %ymm5, %ymm14, %ymm5
  vmovdqu %ymm5, 96(%rdi)
  vpsraq $32, %ymm3, %ymm5
  vpsrlq $16, %ymm7, %ymm7
  vpsraq $32, %ymm9, %ymm10
  vpaddq %ymm0, %ymm10, %ymm0
  vpaddq %ymm6, %ymm5, %ymm5
  vpsrlq $16, %ymm5, %ymm6
  vpaddq %ymm7, %ymm20, %ymm7
  vpsrlq $16, %ymm13, %ymm10
  vpshufb %ymm19, %ymm0, %ymm9{%k2}
  vpsrlq $16, %ymm0, %ymm0
  vpshufb %ymm19, %ymm5, %ymm3{%k2}
  vmovdqu %ymm7, 32(%rdi)
  vpaddq %ymm6, %ymm9, %ymm5
  vpshufb %ymm19, %ymm2, %ymm4{%k2}
  vpaddq %ymm25, %ymm4, %ymm2
  vmovdqu %ymm2, 64(%rdi)
  vpshufb %ymm19, %ymm1, %ymm8{%k2}
  vpaddq %ymm10, %ymm3, %ymm2
  vpaddq %ymm0, %ymm8, %ymm0
  vmovdqu %ymm0, 192(%rdi)
  vmovdqu %ymm5, 160(%rdi)
  vmovdqu %ymm2, 128(%rdi)
  vpsrlq $16, %ymm1, %ymm0
  vpaddq %ymm0, %ymm15, %ymm0
  vmovdqu %ymm0, 224(%rdi)
  testl %ebp, %ebp
  je Lu_ifma384lanes3_free0
  lfence
Lu_ifma384lanes3_free0:
  ret
  .p2align 4
Lu_ifma384lanes4:
  prefetcht1 0(%r10)
  prefetcht1 64(%r10)
  prefetcht1 128(%r10)
  prefetcht1 192(%r10)
  addq $256, %r10
  vmovdqu64 224(%rsi), %ymm16
  vmovdqu64 160(%rsi), %ymm17
  vmovdqu64 96(%rsi), %ymm18
  vpaddq %ymm18, %ymm16, %ymm19
  vmovdqu 64(%rax), %ymm0
  vmovdqu 32(%rax), %ymm1
  vmovdqu 96(%rax), %ymm2
  vmovdqu64 256(%rax), %ymm20
  vmovdqu 160(%rax), %ymm3
  vmovdqu 192(%rax), %ymm4
  vmovdqu 0(%rax), %ymm5
  vmovdqu64 128(%rax), %ymm21
  vmovdqu64 192(%rsi), %ymm22
  vpmadd52huq %ymm18, %ymm18, %ymm3
  vpmadd52huq %ymm19, %ymm19, %ymm21
  vpxorq %xmm23, %xmm23, %xmm23
  vmovdqa64 %ymm21, %ymm24
  vmovdqu 128(%rsi), %ymm6
  vmovdqu 288(%rax), %ymm7
  vpaddq %ymm17, %ymm17, %ymm25
  vpmadd52huq %ymm22, %ymm25, %ymm2
  vpaddq %ymm6, %ymm6, %ymm26
  vpmadd52huq %ymm16, %ymm26, %ymm2
  vmovdqu64 32(%rsi), %ymm27
  vpmadd52huq %ymm22, %ymm22, %ymm0
  vpmadd52huq %ymm27, %ymm27, %ymm4
  vpmadd52huq %ymm17, %ymm17, %ymm24
  vpmadd52huq %ymm16, %ymm25, %ymm0
  vpsllq $4, %ymm0, %ymm0
  vpmadd52luq %ymm19, %ymm19, %ymm20
  vpmadd52huq %ymm22, %ymm26, %ymm24
  vpmadd52huq %ymm16, %ymm16, %ymm5
  vpaddq %ymm22, %ymm22, %ymm28
  vpmadd52huq %ymm16, %ymm28, %ymm1
  vmovdqu 352(%rax), %ymm8
  vmovdqa64 %ymm23, %ymm29
  vpmadd52luq %ymm22, %ymm25, %ymm29
  vmovdqu64 64(%rsi), %ymm30
  vpmadd52luq %ymm16, %ymm28, %ymm0
  vpmadd52luq %ymm16, %ymm26, %ymm29
  vmovdqu 0(%rsi), %ymm9
  vpaddq %ymm9, %ymm9, %ymm28
  vmovdqu 224(%rax), %ymm10
  vpmadd52huq %ymm27, %ymm28, %ymm7
  vpsllq $4, %ymm7, %ymm7
  vpaddq %ymm17, %ymm27, %ymm31
  vpaddq %ymm22, %ymm30, %ymm11
  vpsubq %ymm3, %ymm24, %ymm3
  vmovdqa64 %ymm20, %ymm24
  vpsllq $4, %ymm3, %ymm3
  vpsllq $4, %ymm5, %ymm5
  vpsraq $20, %ymm5, %ymm12
  vpsubq %ymm5, %ymm29, %ymm13
  vpaddq %ymm11, %ymm11, %ymm29
  vpsllq $4, %ymm2, %ymm2
  vpaddq %ymm30, %ymm30, %ymm14
  vpaddq %ymm3, %ymm13, %ymm3
  vpmadd52huq %ymm19, %ymm29, %ymm12
  vmovdqa64 %ymm12, %ymm13
  vpmadd52huq %ymm17, %ymm26, %ymm13
  vmovdqa64 %ymm5, %ymm15
  vpmadd52huq %ymm30, %ymm28, %ymm4
  vpsllq $4, %ymm4, %ymm4
  vpmadd52luq %ymm16, %ymm25, %ymm2
  vpmadd52huq %ymm9, %ymm9, %ymm8
  vpmadd52luq %ymm31, %ymm31, %ymm20
  vpmadd52huq %ymm18, %ymm14, %ymm10
  vpmadd52luq %ymm18, %ymm28, %ymm4
  vmovdqu64 224(%rdx), %ymm25
  vpmadd52luq %ymm22, %ymm26, %ymm24
  vpsllq $4, %ymm1, %ymm1
  vpmadd52luq %ymm16, %ymm16, %ymm1
  vpmadd52luq %ymm19, %ymm29, %ymm15
  vmovdqa64 %ymm1, %ymm16
  vpmadd52luq %ymm18, %ymm18, %ymm16
  vpmadd52luq %ymm22, %ymm22, %ymm2
  vpmadd52luq %ymm17, %ymm17, %ymm24
  vpsubq %ymm10, %ymm13, %ymm10
  vpaddq %ymm31, %ymm31, %ymm22
  vpmadd52luq %ymm11, %ymm22, %ymm23
  vpsubq %ymm16, %ymm24, %ymm13
  vmovdqa64 %ymm1, %ymm16
  vpsraq $20, %ymm1, %ymm24
  vpmadd52huq %ymm31, %ymm31, %ymm21
  vpbroadcastq Lu_constants+248(%rip), %ymm29
  vpmadd52luq %ymm29, %ymm1, %ymm16
  vpsllq $4, %ymm10, %ymm10
  vpaddq %ymm10, %ymm13, %ymm10
  vpmadd52luq %ymm29, %ymm5, %ymm15
  vpaddq %ymm6, %ymm9, %ymm29
  vmovdqa64 %ymm15, %ymm13
  vpmadd52luq %ymm17, %ymm26, %ymm13
  vpmadd52huq %ymm19, %ymm22, %ymm24
  vpmadd52huq %ymm11, %ymm11, %ymm24
  vpaddq %ymm29, %ymm29, %ymm17
  vpmadd52huq %ymm11, %ymm17, %ymm21
  vpmadd52luq %ymm19, %ymm17, %ymm23
  vpsllq $4, %ymm21, %ymm21
  vpsllq $4, %ymm8, %ymm8
  vpaddq %ymm21, %ymm23, %ymm21
  vpaddq %ymm27, %ymm27, %ymm23
  vpmadd52luq %ymm30, %ymm23, %ymm4
  vpmadd52luq %ymm30, %ymm28, %ymm7
  vpmadd52luq %ymm31, %ymm17, %ymm15
  vpmadd52luq %ymm11, %ymm17, %ymm20
  vpmadd52huq %ymm31, %ymm17, %ymm12
  vmovdqu64 448(%rax), %ymm26
  vmovdqu64 416(%rax), %ymm31
  vpmadd52huq %ymm11, %ymm22, %ymm31
  vpmadd52luq %ymm19, %ymm22, %ymm16
  vmovdqu64 320(%rax), %ymm22
  vpaddq %ymm4, %ymm3, %ymm4
  vpmadd52luq %ymm27, %ymm27, %ymm7
  vpaddq %ymm7, %ymm10, %ymm7
  vpsllq $4, %ymm12, %ymm12
  vpmadd52luq %ymm11, %ymm11, %ymm16
  vpmadd52huq %ymm19, %ymm17, %ymm31
  vmovdqa64 %ymm24, %ymm17
  vpmadd52huq %ymm6, %ymm6, %ymm17
  vpsubq %ymm1, %ymm2, %ymm1
  vpmadd52huq %ymm18, %ymm28, %ymm26
  vpmadd52huq %ymm30, %ymm30, %ymm22
  vpaddq %ymm0, %ymm21, %ymm11
  vpsubq %ymm4, %ymm11, %ymm11
  vpsubq %ymm25, %ymm11, %ymm11
  vpsraq $32, %ymm11, %ymm19
  vpsubq %ymm5, %ymm0, %ymm5
  vpaddq %ymm12, %ymm20, %ymm12
  vpaddq %ymm2, %ymm12, %ymm12
  vpsubq %ymm7, %ymm12, %ymm12
  vmovdqa64 %ymm0, %ymm20
  vmovdqu64 192(%rdx), %ymm21
  vpsubq %ymm21, %ymm12, %ymm12
  vmovdqu64 160(%rdx), %ymm21
  vpmadd52huq %ymm30, %ymm23, %ymm26
  vpmadd52luq %ymm18, %ymm14, %ymm20
  vpmadd52huq %ymm18, %ymm23, %ymm22
  vpsubq %ymm22, %ymm17, %ymm14
  vmovdqa64 %ymm2, %ymm17
  vpmadd52luq %ymm18, %ymm23, %ymm17
  vpsllq $4, %ymm14, %ymm14
  vpsubq %ymm20, %ymm13, %ymm13
  vmovdqa64 %ymm16, %ymm18
  vpmadd52luq %ymm6, %ymm6, %ymm18
  vmovdqu 96(%rdx), %ymm6
  vpsubq %ymm6, %ymm4, %ymm4
  vpmadd52huq %ymm29, %ymm29, %ymm24
  vpmadd52luq %ymm30, %ymm30, %ymm17
  vpsubq %ymm26, %ymm31, %ymm6
  vpaddq %ymm5, %ymm19, %ymm5
  vpsrlq $16, %ymm5, %ymm19
  vpsllq $4, %ymm6, %ymm6
  vpsubq %ymm17, %ymm18, %ymm17
  vpaddq %ymm19, %ymm6, %ymm6
  vpaddq %ymm6, %ymm17, %ymm6
  vmovdqa64 %ymm6, %ymm17
  vpmadd52luq %ymm9, %ymm9, %ymm17
  vmovdqu64 Lu_wide+0(%rip), %ymm18
  vpaddq %ymm14, %ymm13, %ymm9
  vpaddq %ymm9, %ymm4, %ymm4
  vpsllq $4, %ymm24, %ymm13
  vpaddq %ymm13, %ymm15, %ymm13
  vpaddq 384(%rax), %ymm13, %ymm13
  vpsubq %ymm0, %ymm3, %ymm0
  vpmadd52luq %ymm29, %ymm29, %ymm16
  vmovdqu 0(%rdx), %ymm14
  vpsraq $32, %ymm4, %ymm15
  vpsubq %ymm3, %ymm9, %ymm20
  vpmadd52luq %ymm27, %ymm28, %ymm8
  vpsllq $4, %ymm31, %ymm22
  vmovdqu64 128(%rdx), %ymm23
  vpaddq %ymm22, %ymm16, %ymm16
  vmovdqu64 32(%rdx), %ymm22
  vpaddq %ymm3, %ymm13, %ymm3
  vpsubq %ymm14, %ymm17, %ymm13
  vpsraq $32, %ymm13, %ymm24
  vpsubq %ymm6, %ymm24, %ymm24
  vpshufb %ymm18, %ymm24, %ymm13{%k2}
  vmovdqu64 64(%rdx), %ymm26
  vpsubq %ymm26, %ymm7, %ymm7
  vpaddq %ymm8, %ymm9, %ymm8
  vpaddq %ymm6, %ymm7, %ymm7
  vpsraq $32, %ymm7, %ymm26
  vpshufb %ymm18, %ymm5, %ymm11{%k2}
  vpsraq $32, %ymm12, %ymm5
  vpsubq %ymm2, %ymm10, %ymm2
  vpaddq %ymm1, %ymm5, %ymm1
  vpaddq %ymm19, %ymm10, %ymm5
  vpsubq %ymm10, %ymm6, %ymm6
  vpshufb %ymm18, %ymm1, %ymm12{%k2}
  vpsrlq $16, %ymm1, %ymm1
  vpaddq %ymm6, %ymm26, %ymm6
  vpaddq %ymm20, %ymm15, %ymm10
  vpshufb %ymm18, %ymm10, %ymm4{%k2}
  vpsrlq $16, %ymm6, %ymm15
  vpaddq %ymm15, %ymm4, %ymm4
  vpsubq %ymm22, %ymm8, %ymm15
  vpshufb %ymm18, %ymm6, %ymm7{%k2}
  vpsraq $32, %ymm15, %ymm6
  vpaddq Lu_constants+304(%rip){1to4}, %ymm13, %ymm19
  vpsrlq $16, %ymm24, %ymm20
  vpsubq %ymm9, %ymm6, %ymm6
  vpsrlq $16, %ymm6, %ymm9
  vpaddq %ymm9, %ymm7, %ymm7
  vpshufb %ymm18, %ymm6, %ymm15{%k2}
  vpaddq %ymm20, %ymm15, %ymm6
  vpaddq %ymm5, %ymm16, %ymm5
  vpaddq Lu_constants+312(%rip){1to4}, %ymm6, %ymm9
  vmovdqu %ymm6, 32(%rdi)
  vpaddq %ymm13, %ymm19, %ymm15
  vpsubq %ymm17, %ymm5, %ymm5
  vpsubq %ymm23, %ymm5, %ymm5
  vpsrlq $16, %ymm10, %ymm10
  vpaddq %ymm1, %ymm11, %ymm1
  vmovdqu %ymm1, 224(%rdi)
  vpsubq %ymm8, %ymm3, %ymm3
  vpsubq %ymm21, %ymm3, %ymm3
  vpsraq $32, %ymm3, %ymm8
  vpaddq %ymm0, %ymm8, %ymm0
  vpsraq $32, %ymm5, %ymm8
  vpaddq Lu_constants+320(%rip){1to4}, %ymm7, %ymm11
  vpaddq %ymm7, %ymm11, %ymm11
  vpsubq %ymm14, %ymm15, %ymm14
  vpbroadcastq Lu_constants+328(%rip), %ymm15
  vpaddq %ymm2, %ymm8, %ymm2
  vpaddq %ymm6, %ymm9, %ymm6
  vmovdqu %ymm13, 0(%rdi)
  vpshufb %ymm18, %ymm2, %ymm5{%k2}
  vmovdqu %ymm7, 64(%rdi)
  vpsrlq $16, %ymm0, %ymm7
  vpaddq %ymm7, %ymm12, %ymm7
  vpsubq 64(%rdx), %ymm11, %ymm8
  vpaddq %ymm15, %ymm1, %ymm9
  vpshufb %ymm18, %ymm0, %ymm3{%k2}
  vpaddq %ymm4, %ymm15, %ymm0
  vpaddq %ymm4, %ymm0, %ymm0
  vpsubq 96(%rdx), %ymm0, %ymm0
  vpsubq %ymm22, %ymm6, %ymm6
  vmovdqu %ymm14, 0(%rbx)
  vmovdqu %ymm0, 96(%rbx)
  vpaddq %ymm10, %ymm5, %ymm0
  vpaddq %ymm0, %ymm15, %ymm5
  vpaddq %ymm0, %ymm5, %ymm5
  vpaddq %ymm1, %ymm9, %ymm1
  vpsubq %ymm25, %ymm1, %ymm1
  vmovdqu %ymm8, 64(%rbx)
  vmovdqu %ymm6, 32(%rbx)
  vpaddq %ymm7, %ymm15, %ymm6
  vpaddq %ymm7, %ymm6, %ymm6
  vpsubq 192(%rdx), %ymm6, %ymm6
  vpsubq %ymm23, %ymm5, %ymm5
  vmovdqu %ymm7, 192(%rdi)
  vmovdqu %ymm1, 224(%rbx)
  vpsrlq $16, %ymm2, %ymm1
  vpaddq %ymm1, %ymm3, %ymm1
  vpaddq %ymm1, %ymm15, %ymm2
  vpaddq %ymm1, %ymm2, %ymm2
  vmovdqu %ymm4, 96(%rdi)
  vmovdqu %ymm5, 128(%rbx)
  vmovdqu %ymm6, 192(%rbx)
  vmovdqu %ymm1, 160(%rdi)
  vpsubq %ymm21, %ymm2, %ymm1
  vmovdqu %ymm1, 160(%rbx)
  vmovdqu %ymm0, 128(%rdi)
  testl %ebp, %ebp
  je Lu_ifma384lanes4_free0
  lfence
Lu_ifma384lanes4_free0:
  ret
  .p2align 4
Lu_ifma384lanes5:
  vpbroadcastq Lu_constants+328(%rip), %ymm0
  vmovdqu 224(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu 224(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 224(%rdi)
  vpaddq %ymm1, %ymm3, %ymm1
  vmovdqu64 %ymm1, 224(%rbx)
  vmovdqu 192(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu 192(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 192(%rdi)
  vpaddq %ymm1, %ymm3, %ymm1
  vmovdqu64 %ymm1, 192(%rbx)
  vmovdqu 160(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu 160(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 160(%rdi)
  vpaddq %ymm1, %ymm3, %ymm1
  vmovdqu64 %ymm1, 160(%rbx)
  vmovdqu 128(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu 128(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 128(%rdi)
  vpaddq %ymm1, %ymm3, %ymm1
  vmovdqu64 %ymm1, 128(%rbx)
  vmovdqu 96(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 96(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vpaddq %ymm1, %ymm2, %ymm0
  vmovdqu64 %ymm0, 96(%rbx)
  vpbroadcastq Lu_constants+320(%rip), %ymm0
  vmovdqu 64(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 64(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpaddq %ymm1, %ymm2, %ymm0
  vmovdqu64 %ymm0, 64(%rbx)
  vpbroadcastq Lu_constants+312(%rip), %ymm0
  vmovdqu 32(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 32(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vpaddq %ymm1, %ymm2, %ymm0
  vmovdqu64 %ymm0, 32(%rbx)
  vpbroadcastq Lu_constants+304(%rip), %ymm0
  vmovdqu 0(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 0(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  vpaddq %ymm1, %ymm2, %ymm0
  vmovdqu64 %ymm0, 0(%rbx)
  ret
  .p2align 4
Lu_ifma384lanes6:
  prefetcht1 0(%r10)
  prefetcht1 64(%r10)
  prefetcht1 128(%r10)
  prefetcht1 192(%r10)
  addq $256, %r10
  vmovdqu64 96(%rax), %ymm16
  vmovdqu64 160(%rsi), %ymm17
  vmovdqu64 224(%r8), %ymm18
  vmovdqu 0(%rax), %ymm0
  vmovdqu64 192(%rdx), %ymm19
  vpmadd52huq %ymm19, %ymm17, %ymm16
  vmovdqu64 224(%rcx), %ymm20
  vmovdqu64 160(%r8), %ymm21
  vpmadd52huq %ymm18, %ymm20, %ymm0
  vmovdqu64 192(%rcx), %ymm22
  vmovdqu64 224(%rdx), %ymm23
  vpmadd52huq %ymm21, %ymm22, %ymm16
  vmovdqu64 32(%rax), %ymm24
  vpxorq %xmm25, %xmm25, %xmm25
  vmovdqa64 %ymm25, %ymm26
  vpmadd52luq %ymm19, %ymm17, %ymm26
  vmovdqu64 128(%r8), %ymm27
  vmovdqu64 224(%rsi), %ymm28
  vpmadd52huq %ymm23, %ymm28, %ymm0
  vpmadd52huq %ymm22, %ymm18, %ymm24
  vmovdqu64 96(%r8), %ymm29
  vpmadd52luq %ymm21, %ymm22, %ymm26
  vmovdqu 96(%rcx), %ymm1
  vmovdqu64 160(%rdx), %ymm30
  vmovdqu64 128(%rax), %ymm31
  vmovdqu 192(%r8), %ymm2
  vpmadd52huq %ymm2, %ymm20, %ymm24
  vpmadd52huq %ymm27, %ymm20, %ymm16
  vmovdqu 64(%rax), %ymm3
  vmovdqu 64(%rsi), %ymm4
  vpmadd52huq %ymm17, %ymm23, %ymm3
  vmovdqu 160(%rcx), %ymm5
  vpmadd52luq %ymm2, %ymm5, %ymm26
  vmovdqu 96(%rdx), %ymm6
  vmovdqu 192(%rsi), %ymm7
  vpmadd52huq %ymm7, %ymm23, %ymm24
  vpmadd52luq %ymm27, %ymm20, %ymm26
  vmovdqu 0(%rcx), %ymm8
  vmovdqu 32(%rdx), %ymm9
  vpmadd52huq %ymm19, %ymm7, %ymm3
  vpmadd52luq %ymm30, %ymm7, %ymm26
  vmovdqu 128(%rdx), %ymm10
  vpmadd52huq %ymm5, %ymm18, %ymm3
  vpaddq %ymm1, %ymm20, %ymm11
  vpaddq %ymm29, %ymm18, %ymm12
  vpmadd52huq %ymm12, %ymm11, %ymm31
  vmovdqu 64(%rcx), %ymm13
  vpmadd52huq %ymm21, %ymm20, %ymm3
  vpmadd52huq %ymm2, %ymm5, %ymm16
  vmovdqu %ymm11, 2592(%r14)
  vpaddq %ymm6, %ymm23, %ymm11
  vpsllq $4, %ymm0, %ymm0
  vmovdqu 96(%rsi), %ymm14
  vpmadd52huq %ymm30, %ymm28, %ymm3
  vpmadd52huq %ymm2, %ymm22, %ymm3
  vpaddq %ymm14, %ymm28, %ymm15
  vpmadd52huq %ymm19, %ymm28, %ymm24
  vpsllq $4, %ymm24, %ymm24
  vpmadd52luq %ymm23, %ymm28, %ymm24
  vpmadd52luq %ymm18, %ymm20, %ymm24
  vmovdqu64 %ymm24, 2464(%r14)
  vpsllq $4, %ymm3, %ymm24
  vpmadd52luq %ymm19, %ymm28, %ymm24
  vpmadd52huq %ymm30, %ymm7, %ymm16
  vpmadd52huq %ymm10, %ymm28, %ymm16
  vmovdqu 128(%rsi), %ymm3
  vpmadd52huq %ymm3, %ymm23, %ymm16
  vpmadd52luq %ymm10, %ymm28, %ymm26
  vpmadd52huq %ymm11, %ymm15, %ymm31
  vmovdqu64 %ymm31, 2560(%r14)
  vmovdqa64 %ymm31, %ymm31
  vpmadd52huq %ymm27, %ymm22, %ymm31
  vmovdqu64 128(%rcx), %ymm27
  vpmadd52huq %ymm27, %ymm18, %ymm16
  vpsllq $4, %ymm16, %ymm16
  vpmadd52luq %ymm30, %ymm28, %ymm16
  vpmadd52huq %ymm10, %ymm7, %ymm31
  vpmadd52huq %ymm19, %ymm3, %ymm31
  vmovdqu %ymm0, 2496(%r14)
  vpmadd52huq %ymm2, %ymm27, %ymm31
  vpmadd52luq %ymm2, %ymm20, %ymm24
  vmovdqu64 0(%rdx), %ymm28
  vpmadd52luq %ymm18, %ymm5, %ymm16
  vpmadd52huq %ymm21, %ymm5, %ymm31
  vpmadd52huq %ymm30, %ymm17, %ymm31
  vpmadd52luq %ymm18, %ymm22, %ymm24
  vpmadd52luq %ymm23, %ymm7, %ymm24
  vpmadd52luq %ymm2, %ymm22, %ymm16
  vpmadd52luq %ymm21, %ymm20, %ymm16
  vmovdqu64 192(%rax), %ymm20
  vmovdqu64 %ymm24, 2528(%r14)
  vpmadd52huq %ymm28, %ymm4, %ymm20
  vmovdqu64 160(%rax), %ymm21
  vpmadd52luq %ymm23, %ymm17, %ymm16
  vmovdqu64 0(%rsi), %ymm24
  vpmadd52huq %ymm6, %ymm14, %ymm21
  vpmadd52huq %ymm29, %ymm1, %ymm21
  vpsubq %ymm21, %ymm31, %ymm21
  vpaddq %ymm7, %ymm4, %ymm31
  vpmadd52luq %ymm23, %ymm3, %ymm26
  vpmadd52luq %ymm18, %ymm27, %ymm26
  vmovdqu64 0(%r8), %ymm18
  vpmadd52huq %ymm18, %ymm13, %ymm20
  vmovdqu64 64(%r8), %ymm23
  vpsubq %ymm0, %ymm26, %ymm0
  vpaddq %ymm2, %ymm23, %ymm26
  vpmadd52huq %ymm23, %ymm8, %ymm20
  vpsllq $4, %ymm21, %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqu 32(%r8), %ymm2
  vmovdqu64 32(%rcx), %ymm21
  vpmadd52luq %ymm19, %ymm7, %ymm16
  vmovdqu64 %ymm16, 2432(%r14)
  vpmadd52huq %ymm2, %ymm21, %ymm20
  vmovdqu64 64(%rdx), %ymm16
  vmovdqu 32(%rsi), %ymm7
  vpaddq %ymm19, %ymm16, %ymm19
  vpaddq %ymm22, %ymm13, %ymm22
  vpmadd52huq %ymm16, %ymm24, %ymm20
  vpmadd52huq %ymm9, %ymm7, %ymm20
  vpsllq $4, %ymm20, %ymm20
  vpmadd52luq %ymm9, %ymm4, %ymm20
  vpmadd52luq %ymm28, %ymm14, %ymm20
  vpmadd52luq %ymm23, %ymm21, %ymm20
  vpmadd52luq %ymm2, %ymm13, %ymm20
  vpmadd52luq %ymm16, %ymm7, %ymm20
  vpaddq %ymm17, %ymm7, %ymm23
  vmovdqu64 %ymm23, 2976(%r14)
  vpaddq %ymm27, %ymm8, %ymm7
  vpmadd52luq %ymm12, %ymm7, %ymm25
  vmovdqu 2560(%r14), %ymm13
  vpmadd52luq %ymm18, %ymm1, %ymm20
  vpmadd52huq %ymm26, %ymm7, %ymm13
  vpaddq %ymm10, %ymm28, %ymm28
  vmovdqu %ymm0, 2624(%r14)
  vpmadd52luq %ymm28, %ymm15, %ymm25
  vpaddq %ymm30, %ymm9, %ymm1
  vpmadd52luq %ymm29, %ymm8, %ymm20
  vmovdqu 2592(%r14), %ymm8
  vmovdqu 128(%r8), %ymm9
  vpmadd52huq %ymm1, %ymm23, %ymm13
  vpaddq %ymm9, %ymm18, %ymm18
  vpmadd52luq %ymm6, %ymm24, %ymm20
  vpmadd52luq %ymm8, %ymm18, %ymm25
  vmovdqu64 %ymm18, 2752(%r14)
  vpmadd52luq %ymm19, %ymm23, %ymm25
  vpmadd52huq %ymm18, %ymm22, %ymm13
  vmovdqu64 2496(%r14), %ymm18
  vpsraq $20, %ymm18, %ymm18
  vpmadd52huq %ymm12, %ymm22, %ymm18
  vpaddq %ymm5, %ymm21, %ymm21
  vpaddq %ymm3, %ymm24, %ymm24
  vpmadd52huq %ymm19, %ymm24, %ymm13
  vpaddq %ymm20, %ymm0, %ymm0
  vpmadd52luq %ymm26, %ymm21, %ymm25
  vpmadd52huq %ymm26, %ymm8, %ymm18
  vmovdqu64 160(%r8), %ymm20
  vpaddq %ymm20, %ymm2, %ymm2
  vpmadd52huq %ymm11, %ymm31, %ymm18
  vpmadd52luq %ymm2, %ymm22, %ymm25
  vpmadd52huq %ymm2, %ymm21, %ymm13
  vmovdqu64 %ymm22, 2720(%r14)
  vpmadd52luq %ymm11, %ymm24, %ymm25
  vpmadd52luq %ymm1, %ymm31, %ymm25
  vpmadd52huq %ymm19, %ymm15, %ymm18
  vpmadd52huq %ymm28, %ymm31, %ymm13
  vpsllq $4, %ymm13, %ymm13
  vpaddq %ymm13, %ymm25, %ymm13
  vmovdqu64 224(%rax), %ymm22
  vmovdqu64 2528(%r14), %ymm25
  vpaddq %ymm25, %ymm13, %ymm13
  vmovdqu64 256(%rax), %ymm25
  vpmadd52luq %ymm11, %ymm15, %ymm25
  vpmadd52huq %ymm6, %ymm4, %ymm22
  vpmadd52huq %ymm16, %ymm14, %ymm22
  vpsubq %ymm0, %ymm13, %ymm13
  vmovdqu %ymm0, 2560(%r14)
  vpmadd52luq %ymm12, %ymm8, %ymm25
  vmovdqa64 %ymm18, %ymm0
  vmovdqu 2464(%r14), %ymm8
  vmovdqu %ymm13, 2656(%r14)
  vmovdqa64 %ymm25, %ymm13
  vpmadd52luq %ymm6, %ymm14, %ymm8
  vmovdqu64 %ymm21, 2880(%r14)
  vmovdqu 288(%rax), %ymm6
  vpmadd52huq %ymm20, %ymm27, %ymm0
  vmovdqu 64(%rcx), %ymm14
  vpmadd52huq %ymm30, %ymm3, %ymm0
  vpmadd52luq 192(%r8), %ymm27, %ymm13
  vpmadd52luq %ymm30, %ymm17, %ymm13
  vmovdqu64 0(%rcx), %ymm30
  vpmadd52luq %ymm20, %ymm5, %ymm13
  vpmadd52huq %ymm10, %ymm17, %ymm0
  vmovdqu64 96(%rcx), %ymm17
  vpmadd52huq %ymm14, %ymm29, %ymm22
  vpmadd52huq %ymm9, %ymm5, %ymm0
  vmovdqu64 64(%r8), %ymm20
  vpmadd52huq %ymm20, %ymm17, %ymm22
  vpsubq %ymm22, %ymm0, %ymm0
  vmovdqu64 32(%r8), %ymm22
  vpmadd52huq %ymm22, %ymm30, %ymm6
  vpmadd52luq %ymm29, %ymm17, %ymm8
  vmovdqu64 %ymm18, 2688(%r14)
  vpmadd52luq 192(%rsi), %ymm10, %ymm13
  vmovdqu64 32(%rdx), %ymm17
  vpmadd52luq 192(%rdx), %ymm3, %ymm13
  vpmadd52luq 192(%rcx), %ymm9, %ymm13
  vmovdqu64 0(%rsi), %ymm18
  vpsllq $4, %ymm0, %ymm0
  vmovdqu64 32(%rcx), %ymm29
  vpsubq %ymm8, %ymm13, %ymm5
  vpaddq %ymm0, %ymm5, %ymm0
  vmovdqu %ymm2, 2944(%r14)
  vmovdqu 32(%rsi), %ymm5
  vmovdqu 0(%r8), %ymm8
  vmovdqu %ymm7, 2912(%r14)
  vpmadd52huq %ymm8, %ymm29, %ymm6
  vmovdqu 0(%rdx), %ymm13
  vpmadd52huq %ymm17, %ymm18, %ymm6
  vpmadd52huq %ymm13, %ymm5, %ymm6
  vpsllq $4, %ymm6, %ymm6
  vpmadd52luq %ymm20, %ymm30, %ymm6
  vmovdqu64 2688(%r14), %ymm30
  vpmadd52luq %ymm19, %ymm24, %ymm25
  vpmadd52luq %ymm26, %ymm7, %ymm25
  vpmadd52luq %ymm8, %ymm14, %ymm6
  vpmadd52huq %ymm28, %ymm23, %ymm30
  vpmadd52huq %ymm2, %ymm7, %ymm30
  vpmadd52luq %ymm28, %ymm31, %ymm25
  vmovdqu 2752(%r14), %ymm7
  vpmadd52luq %ymm16, %ymm18, %ymm6
  vpmadd52huq %ymm7, %ymm21, %ymm30
  vmovdqu 2720(%r14), %ymm8
  vpmadd52luq %ymm7, %ymm8, %ymm25
  vpmadd52luq %ymm2, %ymm21, %ymm25
  vpmadd52luq %ymm1, %ymm23, %ymm25
  vpmadd52huq %ymm1, %ymm24, %ymm30
  vpsllq $4, %ymm30, %ymm7
  vpaddq %ymm7, %ymm25, %ymm7
  vmovdqu64 2464(%r14), %ymm25
  vpsraq $20, %ymm25, %ymm25
  vpmadd52huq %ymm19, %ymm31, %ymm25
  vpmadd52huq %ymm12, %ymm21, %ymm25
  vpbroadcastq Lu_constants+248(%rip), %ymm21
  vmovdqu64 2496(%r14), %ymm30
  vpmadd52luq %ymm21, %ymm30, %ymm30
  vpmadd52huq %ymm1, %ymm15, %ymm25
  vpmadd52luq %ymm17, %ymm5, %ymm6
  vpmadd52luq %ymm22, %ymm29, %ymm6
  vmovdqu64 2432(%r14), %ymm21
  vpaddq %ymm21, %ymm7, %ymm7
  vmovdqu64 2592(%r14), %ymm21
  vpmadd52huq %ymm21, %ymm2, %ymm25
  vmovdqu 320(%rax), %ymm2
  vpmadd52luq %ymm12, %ymm8, %ymm30
  vpmadd52huq %ymm26, %ymm8, %ymm25
  vpmadd52huq %ymm11, %ymm23, %ymm25
  vmovdqu %ymm0, 2784(%r14)
  vmovdqu64 %ymm25, 2848(%r14)
  vpmadd52luq %ymm13, %ymm4, %ymm6
  vpaddq %ymm6, %ymm0, %ymm0
  vmovdqu %ymm0, 2816(%r14)
  vmovdqa64 %ymm25, %ymm23
  vpmadd52luq %ymm11, %ymm31, %ymm30
  vpmadd52luq %ymm19, %ymm15, %ymm30
  vmovdqu64 416(%rax), %ymm25
  vmovdqu 96(%rcx), %ymm6
  vpsubq %ymm0, %ymm7, %ymm0
  vmovdqu %ymm0, 2688(%r14)
  vpmadd52huq %ymm1, %ymm31, %ymm25
  vpmadd52huq %ymm20, %ymm14, %ymm2
  vmovdqu 2464(%r14), %ymm0
  vpmadd52luq Lu_constants+248(%rip){1to4}, %ymm0, %ymm0
  vpmadd52luq %ymm1, %ymm15, %ymm0
  vpmadd52huq %ymm9, %ymm27, %ymm23
  vpmadd52luq %ymm19, %ymm31, %ymm0
  vpmadd52luq %ymm26, %ymm21, %ymm30
  vpmadd52huq %ymm6, %ymm22, %ymm2
  vmovdqu64 2528(%r14), %ymm31
  vmovdqa64 %ymm30, %ymm7
  vpmadd52huq %ymm10, %ymm3, %ymm23
  vpmadd52luq 160(%rsi), %ymm10, %ymm7
  vmovdqu 2944(%r14), %ymm10
  vpmadd52luq 160(%r8), %ymm27, %ymm7
  vpmadd52luq %ymm20, %ymm6, %ymm31
  vpmadd52luq %ymm26, %ymm8, %ymm0
  vmovdqu64 448(%rax), %ymm27
  vmovdqu 0(%rcx), %ymm6
  vpmadd52luq 160(%rdx), %ymm3, %ymm7
  vpmadd52huq %ymm16, %ymm5, %ymm27
  vpmadd52huq %ymm28, %ymm15, %ymm25
  vpmadd52huq %ymm20, %ymm29, %ymm27
  vpmadd52luq 160(%rcx), %ymm9, %ymm7
  vmovdqu 96(%rdx), %ymm3
  vpmadd52luq %ymm3, %ymm4, %ymm31
  vmovdqu 2432(%r14), %ymm9
  vpmadd52huq %ymm10, %ymm8, %ymm25
  vmovdqu 96(%r8), %ymm8
  vpmadd52luq %ymm8, %ymm14, %ymm31
  vmovdqu 96(%rsi), %ymm14
  vpmadd52huq %ymm13, %ymm14, %ymm27
  vmovdqu 0(%r8), %ymm15
  vpmadd52huq %ymm16, %ymm4, %ymm2
  vpmadd52huq %ymm3, %ymm18, %ymm27
  vpmadd52huq %ymm17, %ymm4, %ymm27
  vpmadd52huq %ymm3, %ymm5, %ymm2
  vpmadd52huq %ymm8, %ymm29, %ymm2
  vpmadd52luq %ymm16, %ymm4, %ymm9
  vmovdqu 352(%rax), %ymm4
  vpmadd52huq %ymm11, %ymm24, %ymm25
  vpmadd52huq %ymm14, %ymm17, %ymm2
  vpsubq %ymm2, %ymm23, %ymm2
  vpsllq $4, %ymm2, %ymm2
  vmovdqu64 0(%r8), %ymm23
  vpmadd52luq %ymm16, %ymm14, %ymm31
  vpsubq %ymm31, %ymm7, %ymm7
  vpmadd52huq %ymm15, %ymm6, %ymm4
  vmovdqu64 2976(%r14), %ymm16
  vmovdqu64 2880(%r14), %ymm31
  vpmadd52huq %ymm26, %ymm31, %ymm25
  vpmadd52luq %ymm12, %ymm31, %ymm0
  vpaddq %ymm2, %ymm7, %ymm2
  vpmadd52huq %ymm13, %ymm18, %ymm4
  vpmadd52luq %ymm10, %ymm21, %ymm0
  vmovdqu64 2912(%r14), %ymm26
  vpsllq $4, %ymm4, %ymm4
  vpmadd52luq %ymm1, %ymm24, %ymm30
  vpmadd52luq %ymm17, %ymm14, %ymm9
  vpmadd52luq %ymm13, %ymm5, %ymm4
  vpmadd52luq %ymm3, %ymm5, %ymm9
  vmovdqu 2784(%r14), %ymm1
  vmovdqu 96(%rcx), %ymm3
  vpmadd52luq %ymm22, %ymm6, %ymm4
  vpmadd52huq %ymm19, %ymm16, %ymm25
  vmovdqu 2624(%r14), %ymm5
  vmovdqu 2848(%r14), %ymm7
  vpmadd52luq %ymm22, %ymm3, %ymm9
  vpmadd52luq %ymm17, %ymm18, %ymm4
  vmovdqu64 2752(%r14), %ymm17
  vmovdqu %ymm2, 3008(%r14)
  vmovdqu 128(%rcx), %ymm14
  vpmadd52luq %ymm15, %ymm29, %ymm4
  vpmadd52huq %ymm28, %ymm24, %ymm7
  vmovdqu64 64(%rcx), %ymm19
  vmovdqu 2528(%r14), %ymm15
  vpaddq %ymm4, %ymm2, %ymm2
  vpmadd52huq %ymm17, %ymm26, %ymm7
  vpmadd52luq %ymm16, %ymm28, %ymm30
  vpmadd52huq %ymm19, %ymm22, %ymm27
  vmovdqu %ymm2, 3040(%r14)
  vmovdqu 3008(%r14), %ymm4
  vpmadd52huq %ymm17, %ymm21, %ymm25
  vmovdqu64 2560(%r14), %ymm21
  vpmadd52luq %ymm8, %ymm29, %ymm9
  vpmadd52huq %ymm12, %ymm26, %ymm25
  vpmadd52luq %ymm10, %ymm26, %ymm30
  vpmadd52luq %ymm20, %ymm19, %ymm9
  vmovdqu 2688(%r14), %ymm10
  vmovdqu 128(%rsi), %ymm12
  vpmadd52huq %ymm8, %ymm6, %ymm27
  vpsraq $32, %ymm10, %ymm8
  vpmadd52luq %ymm11, %ymm16, %ymm0
  vpmadd52luq %ymm17, %ymm31, %ymm30
  vpsllq $4, %ymm7, %ymm7
  vmovdqu64 Lu_wide+0(%rip), %ymm16
  vpsubq 2496(%r14), %ymm15, %ymm11
  vmovdqu64 2912(%r14), %ymm17
  vpaddq %ymm7, %ymm30, %ymm7
  vpmadd52huq %ymm23, %ymm3, %ymm27
  vpsubq %ymm27, %ymm25, %ymm3
  vmovdqu64 2656(%r14), %ymm19
  vmovdqa64 %ymm0, %ymm20
  vpmadd52luq 128(%r8), %ymm14, %ymm20
  vpsraq $32, %ymm19, %ymm14
  vpsllq $4, %ymm3, %ymm3
  vmovdqu64 2432(%r14), %ymm22
  vpaddq %ymm11, %ymm14, %ymm11
  vpmadd52luq 2752(%r14), %ymm17, %ymm0
  vmovdqu 3040(%r14), %ymm14
  vpsubq %ymm15, %ymm5, %ymm15
  vpmadd52luq 128(%rdx), %ymm12, %ymm20
  vpsubq %ymm9, %ymm20, %ymm9
  vpsrlq $16, %ymm11, %ymm12
  vpaddq %ymm12, %ymm3, %ymm3
  vpaddq 384(%rax), %ymm7, %ymm7
  vpaddq %ymm1, %ymm12, %ymm12
  vpaddq %ymm4, %ymm21, %ymm17
  vmovdqu64 %ymm25, 3072(%r14)
  vmovdqu64 2624(%r14), %ymm20
  vpaddq %ymm20, %ymm7, %ymm7
  vpsubq %ymm2, %ymm7, %ymm2
  vpaddq %ymm3, %ymm9, %ymm3
  vmovdqa64 %ymm3, %ymm20
  vpmadd52luq %ymm13, %ymm18, %ymm20
  vpshufb %ymm16, %ymm11, %ymm19{%k2}
  vpsraq $32, %ymm14, %ymm7
  vpsraq $32, %ymm17, %ymm9
  vpmadd52luq %ymm28, %ymm24, %ymm0
  vpsubq %ymm1, %ymm3, %ymm11
  vpsllq $4, 3072(%r14), %ymm13
  vpmadd52luq %ymm23, %ymm6, %ymm20
  vpaddq %ymm13, %ymm0, %ymm0
  vmovdqu %ymm2, 2848(%r14)
  vpaddq %ymm12, %ymm0, %ymm0
  vpsubq 2464(%r14), %ymm22, %ymm2
  vpaddq %ymm2, %ymm8, %ymm2
  vpsrlq $16, %ymm2, %ymm6
  vmovdqu 2848(%r14), %ymm8
  vpsubq %ymm4, %ymm7, %ymm7
  vpsraq $32, %ymm8, %ymm12
  vpsraq $32, %ymm20, %ymm13
  vpsubq %ymm20, %ymm0, %ymm0
  vpshufb %ymm16, %ymm2, %ymm10{%k2}
  vpsrlq $16, %ymm7, %ymm2
  vpaddq %ymm6, %ymm19, %ymm6
  vpsubq %ymm5, %ymm4, %ymm4
  vpsubq %ymm22, %ymm1, %ymm1
  vpaddq %ymm15, %ymm12, %ymm5
  vpshufb %ymm16, %ymm5, %ymm8{%k2}
  vpsrlq $16, %ymm5, %ymm5
  vpaddq %ymm5, %ymm10, %ymm5
  vmovdqu %ymm5, 192(%rdi)
  vpsubq %ymm3, %ymm13, %ymm5
  vpaddq 2816(%r14), %ymm3, %ymm3
  vpshufb %ymm16, %ymm5, %ymm20{%k2}
  vmovdqu64 %ymm20, 0(%rdi)
  vpsrlq $16, %ymm5, %ymm5
  vmovdqu %ymm6, 224(%rdi)
  vpsraq $32, %ymm0, %ymm6
  vpsraq $32, %ymm3, %ymm10
  vpaddq %ymm11, %ymm10, %ymm10
  vpshufb %ymm16, %ymm10, %ymm3{%k2}
  vpshufb %ymm16, %ymm7, %ymm14{%k2}
  vpaddq %ymm1, %ymm6, %ymm1
  vpsrlq $16, %ymm10, %ymm6
  vpaddq %ymm4, %ymm9, %ymm4
  vpshufb %ymm16, %ymm4, %ymm17{%k2}
  vpaddq %ymm6, %ymm17, %ymm6
  vmovdqu %ymm6, 96(%rdi)
  vpaddq %ymm2, %ymm3, %ymm2
  vmovdqu %ymm2, 64(%rdi)
  vpaddq %ymm5, %ymm14, %ymm2
  vpsrlq $16, %ymm4, %ymm3
  vpshufb %ymm16, %ymm1, %ymm0{%k2}
  vpsrlq $16, %ymm1, %ymm1
  vpaddq %ymm1, %ymm8, %ymm1
  vpaddq %ymm3, %ymm0, %ymm0
  vmovdqu %ymm0, 128(%rdi)
  vmovdqu %ymm1, 160(%rdi)
  vmovdqu %ymm2, 32(%rdi)
  testl %ebp, %ebp
  je Lu_ifma384lanes6_free0
  lfence
Lu_ifma384lanes6_free0:
  nop
  nop
  ret
  .p2align 4
Lu_ifma384lanes7:
  vmovdqu 224(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  nop
  nop
  nop
  ret
  .p2align 4
Lu_ifma384lanes8:
  vpermq $177, 224(%rsi), %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vpermq $177, 192(%rsi), %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpermq $177, 160(%rsi), %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpermq $177, 128(%rsi), %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vpermq $177, 96(%rsi), %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vpermq $177, 64(%rsi), %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpermq $177, 32(%rsi), %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vpermq $177, 0(%rsi), %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  ret
  .p2align 4
Lu_ifma384lanes9:
  vpermq $78, 224(%rsi), %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vpermq $78, 192(%rsi), %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpermq $78, 160(%rsi), %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpermq $78, 128(%rsi), %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vpermq $78, 96(%rsi), %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vpermq $78, 64(%rsi), %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpermq $78, 32(%rsi), %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vpermq $78, 0(%rsi), %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  ret
  .p2align 4
Lu_ifma384lanes10:
  movl $0x88, %eax
  kmovw %eax, %k1
  movl $0x11, %eax
  kmovw %eax, %k3
  movl $0x22, %eax
  kmovw %eax, %k4
  vpbroadcastq 248(%rcx), %ymm0
  vpblendmq 240(%rsi){1to4}, %ymm0, %ymm1{%k1}
  vpbroadcastq 248(%rsi), %ymm2
  vpbroadcastq Lu_constants+328(%rip), %ymm3
  vpaddq %ymm3, %ymm2, %ymm4
  vpbroadcastq 224(%rdx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm1{%k3}
  vmovdqu64 %ymm1, 224(%rdi)
  vpbroadcastq Lu_constants+336(%rip), %ymm1
  vpblendmq %ymm0, %ymm1, %ymm0{%k4}
  vpaddq %ymm5, %ymm2, %ymm0{%k3}
  vmovdqu64 %ymm0, 224(%rbx)
  vpbroadcastq 216(%rcx), %ymm0
  vpblendmq 208(%rsi){1to4}, %ymm0, %ymm2{%k1}
  vpbroadcastq 216(%rsi), %ymm4
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 192(%rdx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm2{%k3}
  vmovdqu64 %ymm2, 192(%rdi)
  vpblendmq %ymm0, %ymm1, %ymm0{%k4}
  vpaddq %ymm6, %ymm4, %ymm0{%k3}
  vmovdqu64 %ymm0, 192(%rbx)
  vpbroadcastq 184(%rcx), %ymm0
  vpblendmq 176(%rsi){1to4}, %ymm0, %ymm2{%k1}
  vpbroadcastq 184(%rsi), %ymm4
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 160(%rdx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm2{%k3}
  vmovdqu64 %ymm2, 160(%rdi)
  vpblendmq %ymm0, %ymm1, %ymm0{%k4}
  vpaddq %ymm6, %ymm4, %ymm0{%k3}
  vmovdqu64 %ymm0, 160(%rbx)
  vpbroadcastq 152(%rcx), %ymm0
  vpblendmq 144(%rsi){1to4}, %ymm0, %ymm2{%k1}
  vpbroadcastq 152(%rsi), %ymm4
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 128(%rdx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm2{%k3}
  vmovdqu64 %ymm2, 128(%rdi)
  vpblendmq %ymm0, %ymm1, %ymm0{%k4}
  vpaddq %ymm6, %ymm4, %ymm0{%k3}
  vmovdqu64 %ymm0, 128(%rbx)
  vpbroadcastq 120(%rcx), %ymm0
  vpblendmq 112(%rsi){1to4}, %ymm0, %ymm2{%k1}
  vpbroadcastq 120(%rsi), %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpbroadcastq 96(%rdx), %ymm5
  vpsubq %ymm5, %ymm3, %ymm2{%k3}
  vmovdqu64 %ymm2, 96(%rdi)
  vpblendmq %ymm0, %ymm1, %ymm0{%k4}
  vpaddq %ymm5, %ymm4, %ymm0{%k3}
  vmovdqu64 %ymm0, 96(%rbx)
  vpbroadcastq 88(%rcx), %ymm0
  vpblendmq 80(%rsi){1to4}, %ymm0, %ymm2{%k1}
  vpbroadcastq 88(%rsi), %ymm3
  vpaddq Lu_constants+320(%rip){1to4}, %ymm3, %ymm4
  vpbroadcastq 64(%rdx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm2{%k3}
  vmovdqu64 %ymm2, 64(%rdi)
  vpblendmq %ymm0, %ymm1, %ymm0{%k4}
  vpaddq %ymm5, %ymm3, %ymm0{%k3}
  vmovdqu64 %ymm0, 64(%rbx)
  vpbroadcastq 56(%rcx), %ymm0
  vpblendmq 48(%rsi){1to4}, %ymm0, %ymm2{%k1}
  vpbroadcastq 56(%rsi), %ymm3
  vpaddq Lu_constants+312(%rip){1to4}, %ymm3, %ymm4
  vpbroadcastq 32(%rdx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm2{%k3}
  vmovdqu64 %ymm2, 32(%rdi)
  vpblendmq %ymm0, %ymm1, %ymm0{%k4}
  vpaddq %ymm5, %ymm3, %ymm0{%k3}
  vmovdqu64 %ymm0, 32(%rbx)
  vpbroadcastq 24(%rcx), %ymm0
  vpblendmq 16(%rsi){1to4}, %ymm0, %ymm1{%k1}
  vpbroadcastq 24(%rsi), %ymm2
  vpaddq Lu_constants+304(%rip){1to4}, %ymm2, %ymm3
  vpbroadcastq 0(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm1{%k3}
  vmovdqu64 %ymm1, 0(%rdi)
  vmovdqu Lu_wide+39392(%rip), %ymm1
  vpblendmq %ymm0, %ymm1, %ymm0{%k4}
  vpaddq %ymm4, %ymm2, %ymm0{%k3}
  vmovdqu64 %ymm0, 0(%rbx)
  nop
  nop
  ret
  .p2align 4
Lu_ifma384lanes11:
  movl $0x22, %eax
  kmovw %eax, %k1
  movl $0xcc, %eax
  kmovw %eax, %k3
  movl $0xee, %eax
  kmovw %eax, %k4
  vpbroadcastq 224(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpbroadcastq Lu_constants+328(%rip), %ymm1
  vmovdqa64 %ymm0, %ymm2
  vpsubq 248(%rdx){1to4}, %ymm1, %ymm2{%k1}
  vpblendmq 224(%rsi), %ymm2, %ymm2{%k3}
  vmovdqu64 %ymm2, 224(%rdi)
  vpblendmq 232(%rsi){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 224(%rbx)
  vpbroadcastq 192(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqa64 %ymm0, %ymm2
  vpsubq 216(%rdx){1to4}, %ymm1, %ymm2{%k1}
  vpblendmq 192(%rsi), %ymm2, %ymm2{%k3}
  vmovdqu64 %ymm2, 192(%rdi)
  vpblendmq 200(%rsi){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 192(%rbx)
  vpbroadcastq 160(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqa64 %ymm0, %ymm2
  vpsubq 184(%rdx){1to4}, %ymm1, %ymm2{%k1}
  vpblendmq 160(%rsi), %ymm2, %ymm2{%k3}
  vmovdqu64 %ymm2, 160(%rdi)
  vpblendmq 168(%rsi){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 160(%rbx)
  vpbroadcastq 128(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqa64 %ymm0, %ymm2
  vpsubq 152(%rdx){1to4}, %ymm1, %ymm2{%k1}
  vpblendmq 128(%rsi), %ymm2, %ymm2{%k3}
  vmovdqu64 %ymm2, 128(%rdi)
  vpblendmq 136(%rsi){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 128(%rbx)
  vpbroadcastq 96(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqa64 %ymm0, %ymm2
  vpsubq 120(%rdx){1to4}, %ymm1, %ymm2{%k1}
  vpblendmq 96(%rsi), %ymm2, %ymm1{%k3}
  vmovdqu64 %ymm1, 96(%rdi)
  vpblendmq 104(%rsi){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 96(%rbx)
  vpbroadcastq 64(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpbroadcastq Lu_constants+320(%rip), %ymm1
  vmovdqa64 %ymm0, %ymm2
  vpsubq 88(%rdx){1to4}, %ymm1, %ymm2{%k1}
  vpblendmq 64(%rsi), %ymm2, %ymm1{%k3}
  vmovdqu64 %ymm1, 64(%rdi)
  vpblendmq 72(%rsi){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 64(%rbx)
  vpbroadcastq 32(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpbroadcastq Lu_constants+312(%rip), %ymm1
  vmovdqa64 %ymm0, %ymm2
  vpsubq 56(%rdx){1to4}, %ymm1, %ymm2{%k1}
  vpblendmq 32(%rsi), %ymm2, %ymm1{%k3}
  vmovdqu64 %ymm1, 32(%rdi)
  vpblendmq 40(%rsi){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 32(%rbx)
  vpbroadcastq 0(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpbroadcastq Lu_constants+304(%rip), %ymm1
  vmovdqa64 %ymm0, %ymm2
  vpsubq 24(%rdx){1to4}, %ymm1, %ymm2{%k1}
  vpblendmq 0(%rsi), %ymm2, %ymm1{%k3}
  vmovdqu64 %ymm1, 0(%rdi)
  vpblendmq 8(%rsi){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 0(%rbx)
  nop
  ret
  .p2align 4
Lu_ifma384lanes12:
  movl $0x22, %eax
  kmovw %eax, %k1
  movl $0x88, %eax
  kmovw %eax, %k3
  movl $0x44, %eax
  kmovw %eax, %k4
  movl $0x11, %eax
  kmovw %eax, %k5
  vmovdqu 224(%rsi), %ymm0
  vmovdqu 224(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 240(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 232(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 224(%rcx){1to4}, %ymm3, %ymm3
  vpbroadcastq Lu_constants+328(%rip), %ymm4
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 248(%rcx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 224(%rdi)
  vpblendmq 240(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 224(%rbx)
  vmovdqu 192(%rsi), %ymm0
  vmovdqu 192(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 208(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 200(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 192(%rcx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 216(%rcx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 192(%rdi)
  vpblendmq 208(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 192(%rbx)
  vmovdqu 160(%rsi), %ymm0
  vmovdqu 160(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 176(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 168(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 160(%rcx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 184(%rcx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 160(%rdi)
  vpblendmq 176(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 160(%rbx)
  vmovdqu 128(%rsi), %ymm0
  vmovdqu 128(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 144(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 136(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 128(%rcx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 152(%rcx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 128(%rdi)
  vpblendmq 144(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 128(%rbx)
  vmovdqu 96(%rsi), %ymm0
  vmovdqu 96(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 112(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 104(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 96(%rcx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm4
  vpbroadcastq 120(%rcx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 96(%rdi)
  vpblendmq 112(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 96(%rbx)
  vmovdqu 64(%rsi), %ymm0
  vmovdqu 64(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 80(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 72(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 64(%rcx){1to4}, %ymm3, %ymm3
  vpaddq Lu_constants+320(%rip){1to4}, %ymm3, %ymm4
  vpbroadcastq 88(%rcx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 64(%rdi)
  vpblendmq 80(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 64(%rbx)
  vmovdqu 32(%rsi), %ymm0
  vmovdqu 32(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 48(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 40(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 32(%rcx){1to4}, %ymm3, %ymm3
  vpaddq Lu_constants+312(%rip){1to4}, %ymm3, %ymm4
  vpbroadcastq 56(%rcx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 32(%rdi)
  vpblendmq 48(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 32(%rbx)
  vmovdqu 0(%rsi), %ymm0
  vmovdqu 0(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 16(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 8(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 0(%rcx){1to4}, %ymm3, %ymm3
  vpaddq Lu_constants+304(%rip){1to4}, %ymm3, %ymm4
  vpbroadcastq 24(%rcx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 0(%rdi)
  vpblendmq 16(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 0(%rbx)
  nop
  nop
  nop
  ret
  .p2align 4
Lu_ifma384lanes13:
  movl $0x44, %eax
  kmovw %eax, %k1
  movl $0x11, %eax
  kmovw %eax, %k3
  movl $0x88, %eax
  kmovw %eax, %k4
  vmovdqu 224(%rdx), %ymm0
  vpblendmq 224(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 224(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 232(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 248(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 232(%r8){1to4}, %ymm3
  vpbroadcastq 224(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 248(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 224(%rdi)
  vpbroadcastq 240(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq Lu_constants+336(%rip), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 224(%rbx)
  vmovdqu 192(%rdx), %ymm0
  vpblendmq 192(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 192(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 200(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 216(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 200(%r8){1to4}, %ymm3
  vpbroadcastq 192(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 216(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq 208(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq Lu_constants+336(%rip), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 192(%rbx)
  vmovdqu 160(%rdx), %ymm0
  vpblendmq 160(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 160(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 168(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 184(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 168(%r8){1to4}, %ymm3
  vpbroadcastq 160(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 184(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq 176(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq Lu_constants+336(%rip), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 160(%rbx)
  vmovdqu 128(%rdx), %ymm0
  vpblendmq 128(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 128(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 136(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 152(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 136(%r8){1to4}, %ymm3
  vpbroadcastq 128(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 152(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 128(%rdi)
  vpbroadcastq 144(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq Lu_constants+336(%rip), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 128(%rbx)
  vmovdqu 96(%rdx), %ymm0
  vpblendmq 96(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 96(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 104(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 120(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 104(%r8){1to4}, %ymm3
  vpbroadcastq 96(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 120(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 96(%rdi)
  vpbroadcastq 112(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq Lu_constants+336(%rip), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 96(%rbx)
  vmovdqu 64(%rdx), %ymm0
  vpblendmq 64(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 64(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 72(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 88(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 72(%r8){1to4}, %ymm3
  vpbroadcastq 64(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 88(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq 80(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq Lu_constants+336(%rip), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 64(%rbx)
  vmovdqu 32(%rdx), %ymm0
  vpblendmq 32(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 32(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 40(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 56(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 40(%r8){1to4}, %ymm3
  vpbroadcastq 32(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 56(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 32(%rdi)
  vpbroadcastq 48(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq Lu_constants+336(%rip), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 32(%rbx)
  vmovdqu 0(%rdx), %ymm0
  vpblendmq 0(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 0(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 8(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 24(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 8(%r8){1to4}, %ymm3
  vpbroadcastq 0(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 24(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 0(%rdi)
  vpbroadcastq 16(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu Lu_wide+39424(%rip), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 0(%rbx)
  ret
  .p2align 4
Lu_ifma384lanes14:
  movl $0x77, %eax
  kmovw %eax, %k1
  movl $0x44, %eax
  kmovw %eax, %k3
  movl $0x22, %eax
  kmovw %eax, %k4
  vpbroadcastq 224(%rsi), %ymm0
  vpbroadcastq Lu_constants+328(%rip), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpbroadcastq 248(%rsi), %ymm2
  vpbroadcastq 240(%rsi), %ymm3
  vpsubq %ymm2, %ymm0, %ymm3{%k1}
  vmovdqu64 %ymm3, 224(%rdi)
  vmovdqu 224(%rdx), %ymm3
  vpblendmq 224(%rcx), %ymm3, %ymm3{%k3}
  vpsubq %ymm2, %ymm0, %ymm3{%k4}
  vmovdqu64 %ymm3, 224(%rbx)
  vpaddq 192(%rsi){1to4}, %ymm1, %ymm0
  vpbroadcastq 216(%rsi), %ymm2
  vpbroadcastq 208(%rsi), %ymm3
  vpsubq %ymm2, %ymm0, %ymm3{%k1}
  vmovdqu64 %ymm3, 192(%rdi)
  vmovdqu 192(%rdx), %ymm3
  vpblendmq 192(%rcx), %ymm3, %ymm3{%k3}
  vpsubq %ymm2, %ymm0, %ymm3{%k4}
  vmovdqu64 %ymm3, 192(%rbx)
  vpaddq 160(%rsi){1to4}, %ymm1, %ymm0
  vpbroadcastq 184(%rsi), %ymm2
  vpbroadcastq 176(%rsi), %ymm3
  vpsubq %ymm2, %ymm0, %ymm3{%k1}
  vmovdqu64 %ymm3, 160(%rdi)
  vmovdqu 160(%rdx), %ymm3
  vpblendmq 160(%rcx), %ymm3, %ymm3{%k3}
  vpsubq %ymm2, %ymm0, %ymm3{%k4}
  vmovdqu64 %ymm3, 160(%rbx)
  vpaddq 128(%rsi){1to4}, %ymm1, %ymm0
  vpbroadcastq 152(%rsi), %ymm2
  vpbroadcastq 144(%rsi), %ymm3
  vpsubq %ymm2, %ymm0, %ymm3{%k1}
  vmovdqu64 %ymm3, 128(%rdi)
  vmovdqu 128(%rdx), %ymm3
  vpblendmq 128(%rcx), %ymm3, %ymm3{%k3}
  vpsubq %ymm2, %ymm0, %ymm3{%k4}
  vmovdqu64 %ymm3, 128(%rbx)
  vpaddq 96(%rsi){1to4}, %ymm1, %ymm0
  vpbroadcastq 120(%rsi), %ymm1
  vpbroadcastq 112(%rsi), %ymm2
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vmovdqu64 %ymm2, 96(%rdi)
  vmovdqu 96(%rdx), %ymm2
  vpblendmq 96(%rcx), %ymm2, %ymm2{%k3}
  vpsubq %ymm1, %ymm0, %ymm2{%k4}
  vmovdqu64 %ymm2, 96(%rbx)
  vpbroadcastq 64(%rsi), %ymm0
  vpaddq Lu_constants+320(%rip){1to4}, %ymm0, %ymm0
  vpbroadcastq 88(%rsi), %ymm1
  vpbroadcastq 80(%rsi), %ymm2
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vmovdqu64 %ymm2, 64(%rdi)
  vmovdqu 64(%rdx), %ymm2
  vpblendmq 64(%rcx), %ymm2, %ymm2{%k3}
  vpsubq %ymm1, %ymm0, %ymm2{%k4}
  vmovdqu64 %ymm2, 64(%rbx)
  vpbroadcastq 32(%rsi), %ymm0
  vpaddq Lu_constants+312(%rip){1to4}, %ymm0, %ymm0
  vpbroadcastq 56(%rsi), %ymm1
  vpbroadcastq 48(%rsi), %ymm2
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vmovdqu64 %ymm2, 32(%rdi)
  vmovdqu 32(%rdx), %ymm2
  vpblendmq 32(%rcx), %ymm2, %ymm2{%k3}
  vpsubq %ymm1, %ymm0, %ymm2{%k4}
  vmovdqu64 %ymm2, 32(%rbx)
  vpbroadcastq 0(%rsi), %ymm0
  vpaddq Lu_constants+304(%rip){1to4}, %ymm0, %ymm0
  vpbroadcastq 24(%rsi), %ymm1
  vpbroadcastq 16(%rsi), %ymm2
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vmovdqu64 %ymm2, 0(%rdi)
  vmovdqu 0(%rdx), %ymm2
  vpblendmq 0(%rcx), %ymm2, %ymm2{%k3}
  vpsubq %ymm1, %ymm0, %ymm2{%k4}
  vmovdqu64 %ymm2, 0(%rbx)
  nop
  ret
  .p2align 4
Lu_ifma384lanes15:
  movl $0x22, %eax
  kmovw %eax, %k1
  movl $0x44, %eax
  kmovw %eax, %k3
  movl $0x88, %eax
  kmovw %eax, %k4
  movl $0x11, %eax
  kmovw %eax, %k5
  vpbroadcastq 240(%rsi), %ymm0
  vpblendmq 248(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 224(%rcx), %ymm0, %ymm0{%k3}
  vpblendmq 232(%r8){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 224(%rdi)
  vpbroadcastq 224(%rcx), %ymm0
  vpbroadcastq 232(%rcx), %ymm1
  vpaddq 248(%rcx){1to4}, %ymm0, %ymm1{%k5}
  vmovdqu64 %ymm1, 224(%rbx)
  vpbroadcastq 208(%rsi), %ymm0
  vpblendmq 216(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 192(%rcx), %ymm0, %ymm0{%k3}
  vpblendmq 200(%r8){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq 192(%rcx), %ymm0
  vpbroadcastq 200(%rcx), %ymm1
  vpaddq 216(%rcx){1to4}, %ymm0, %ymm1{%k5}
  vmovdqu64 %ymm1, 192(%rbx)
  vpbroadcastq 176(%rsi), %ymm0
  vpblendmq 184(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 160(%rcx), %ymm0, %ymm0{%k3}
  vpblendmq 168(%r8){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq 160(%rcx), %ymm0
  vpbroadcastq 168(%rcx), %ymm1
  vpaddq 184(%rcx){1to4}, %ymm0, %ymm1{%k5}
  vmovdqu64 %ymm1, 160(%rbx)
  vpbroadcastq 144(%rsi), %ymm0
  vpblendmq 152(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 128(%rcx), %ymm0, %ymm0{%k3}
  vpblendmq 136(%r8){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 128(%rdi)
  vpbroadcastq 128(%rcx), %ymm0
  vpbroadcastq 136(%rcx), %ymm1
  vpaddq 152(%rcx){1to4}, %ymm0, %ymm1{%k5}
  vmovdqu64 %ymm1, 128(%rbx)
  vpbroadcastq 112(%rsi), %ymm0
  vpblendmq 120(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 96(%rcx), %ymm0, %ymm0{%k3}
  vpblendmq 104(%r8){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 96(%rdi)
  vpbroadcastq 96(%rcx), %ymm0
  vpbroadcastq 104(%rcx), %ymm1
  vpaddq 120(%rcx){1to4}, %ymm0, %ymm1{%k5}
  vmovdqu64 %ymm1, 96(%rbx)
  vpbroadcastq 80(%rsi), %ymm0
  vpblendmq 88(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 64(%rcx), %ymm0, %ymm0{%k3}
  vpblendmq 72(%r8){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq 64(%rcx), %ymm0
  vpbroadcastq 72(%rcx), %ymm1
  vpaddq 88(%rcx){1to4}, %ymm0, %ymm1{%k5}
  vmovdqu64 %ymm1, 64(%rbx)
  vpbroadcastq 48(%rsi), %ymm0
  vpblendmq 56(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 32(%rcx), %ymm0, %ymm0{%k3}
  vpblendmq 40(%r8){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 32(%rdi)
  vpbroadcastq 32(%rcx), %ymm0
  vpbroadcastq 40(%rcx), %ymm1
  vpaddq 56(%rcx){1to4}, %ymm0, %ymm1{%k5}
  vmovdqu64 %ymm1, 32(%rbx)
  vpbroadcastq 16(%rsi), %ymm0
  vpblendmq 24(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 0(%rcx), %ymm0, %ymm0{%k3}
  vpblendmq 8(%r8){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 0(%rdi)
  vpbroadcastq 0(%rcx), %ymm0
  vpbroadcastq 8(%rcx), %ymm1
  vpaddq 24(%rcx){1to4}, %ymm0, %ymm1{%k5}
  vmovdqu64 %ymm1, 0(%rbx)
  ret
  .p2align 4
Lu_ifma384lanes16:
  movl $0xcc, %eax
  kmovw %eax, %k1
  movl $0x11, %eax
  kmovw %eax, %k3
  movl $0x88, %eax
  kmovw %eax, %k4
  movl $0x33, %eax
  kmovw %eax, %k5
  vpbroadcastq 240(%rcx), %ymm0
  vpblendmq 224(%rsi), %ymm0, %ymm0{%k1}
  vpbroadcastq 224(%rsi), %ymm1
  vpbroadcastq Lu_constants+328(%rip), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpsubq 232(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 224(%r9), %ymm0
  vpblendmq 224(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 224(%r8), %ymm1
  vpaddq 224(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 224(%rbx)
  vpbroadcastq 208(%rcx), %ymm0
  vpblendmq 192(%rsi), %ymm0, %ymm0{%k1}
  vpaddq 192(%rsi){1to4}, %ymm2, %ymm1
  vpsubq 200(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 192(%r9), %ymm0
  vpblendmq 192(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 192(%r8), %ymm1
  vpaddq 192(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 192(%rbx)
  vpbroadcastq 176(%rcx), %ymm0
  vpblendmq 160(%rsi), %ymm0, %ymm0{%k1}
  vpaddq 160(%rsi){1to4}, %ymm2, %ymm1
  vpsubq 168(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 160(%r9), %ymm0
  vpblendmq 160(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 160(%r8), %ymm1
  vpaddq 160(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 160(%rbx)
  vpbroadcastq 144(%rcx), %ymm0
  vpblendmq 128(%rsi), %ymm0, %ymm0{%k1}
  vpaddq 128(%rsi){1to4}, %ymm2, %ymm1
  vpsubq 136(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 128(%r9), %ymm0
  vpblendmq 128(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 128(%r8), %ymm1
  vpaddq 128(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 128(%rbx)
  vpbroadcastq 112(%rcx), %ymm0
  vpblendmq 96(%rsi), %ymm0, %ymm0{%k1}
  vpaddq 96(%rsi){1to4}, %ymm2, %ymm1
  vpsubq 104(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 96(%r9), %ymm0
  vpblendmq 96(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 96(%r8), %ymm1
  vpaddq 96(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 96(%rbx)
  vpbroadcastq 80(%rcx), %ymm0
  vpblendmq 64(%rsi), %ymm0, %ymm0{%k1}
  vpbroadcastq 64(%rsi), %ymm1
  vpaddq Lu_constants+320(%rip){1to4}, %ymm1, %ymm1
  vpsubq 72(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 64(%r9), %ymm0
  vpblendmq 64(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 64(%r8), %ymm1
  vpaddq 64(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 64(%rbx)
  vpbroadcastq 48(%rcx), %ymm0
  vpblendmq 32(%rsi), %ymm0, %ymm0{%k1}
  vpbroadcastq 32(%rsi), %ymm1
  vpaddq Lu_constants+312(%rip){1to4}, %ymm1, %ymm1
  vpsubq 40(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 32(%rdi)
  vmovdqu 32(%r9), %ymm0
  vpblendmq 32(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 32(%r8), %ymm1
  vpaddq 32(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 32(%rbx)
  vpbroadcastq 16(%rcx), %ymm0
  vpblendmq 0(%rsi), %ymm0, %ymm0{%k1}
  vpbroadcastq 0(%rsi), %ymm1
  vpaddq Lu_constants+304(%rip){1to4}, %ymm1, %ymm1
  vpsubq 8(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 0(%rdi)
  vmovdqu 0(%r9), %ymm0
  vpblendmq 0(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 0(%r8), %ymm1
  vpaddq 0(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 0(%rbx)
  nop
  nop
  nop
  nop
  nop
  ret
  .p2align 4
Lu_ifma384lanes17:
  movl $0x66, %eax
  kmovw %eax, %k1
  movl $0x11, %eax
  kmovw %eax, %k3
  movl $0x22, %eax
  kmovw %eax, %k4
  vpbroadcastq 224(%rdx), %ymm0
  vpbroadcastq 240(%rdx), %ymm1
  vpbroadcastq 232(%rcx), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 232(%rsi), %ymm3
  vpaddq 232(%rdx){1to4}, %ymm3, %ymm3
  vpbroadcastq Lu_constants+328(%rip), %ymm4
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 248(%rdx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm2{%k3}
  vmovdqu64 %ymm2, 224(%rdi)
  vmovdqu 224(%rsi), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k4}
  vpaddq %ymm6, %ymm3, %ymm2{%k3}
  vmovdqu64 %ymm2, 224(%rbx)
  vpbroadcastq 192(%rdx), %ymm0
  vpbroadcastq 208(%rdx), %ymm1
  vpbroadcastq 200(%rcx), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 200(%rsi), %ymm3
  vpaddq 200(%rdx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 216(%rdx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm2{%k3}
  vmovdqu64 %ymm2, 192(%rdi)
  vmovdqu 192(%rsi), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k4}
  vpaddq %ymm6, %ymm3, %ymm2{%k3}
  vmovdqu64 %ymm2, 192(%rbx)
  vpbroadcastq 160(%rdx), %ymm0
  vpbroadcastq 176(%rdx), %ymm1
  vpbroadcastq 168(%rcx), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 168(%rsi), %ymm3
  vpaddq 168(%rdx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 184(%rdx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm2{%k3}
  vmovdqu64 %ymm2, 160(%rdi)
  vmovdqu 160(%rsi), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k4}
  vpaddq %ymm6, %ymm3, %ymm2{%k3}
  vmovdqu64 %ymm2, 160(%rbx)
  vpbroadcastq 128(%rdx), %ymm0
  vpbroadcastq 144(%rdx), %ymm1
  vpbroadcastq 136(%rcx), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 136(%rsi), %ymm3
  vpaddq 136(%rdx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 152(%rdx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm2{%k3}
  vmovdqu64 %ymm2, 128(%rdi)
  vmovdqu 128(%rsi), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k4}
  vpaddq %ymm6, %ymm3, %ymm2{%k3}
  vmovdqu64 %ymm2, 128(%rbx)
  vpbroadcastq 96(%rdx), %ymm0
  vpbroadcastq 112(%rdx), %ymm1
  vpbroadcastq 104(%rcx), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 104(%rsi), %ymm3
  vpaddq 104(%rdx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm4
  vpbroadcastq 120(%rdx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm2{%k3}
  vmovdqu64 %ymm2, 96(%rdi)
  vmovdqu 96(%rsi), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k4}
  vpaddq %ymm5, %ymm3, %ymm2{%k3}
  vmovdqu64 %ymm2, 96(%rbx)
  vpbroadcastq 64(%rdx), %ymm0
  vpbroadcastq 80(%rdx), %ymm1
  vpbroadcastq 72(%rcx), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 72(%rsi), %ymm3
  vpaddq 72(%rdx){1to4}, %ymm3, %ymm3
  vpaddq Lu_constants+320(%rip){1to4}, %ymm3, %ymm4
  vpbroadcastq 88(%rdx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm2{%k3}
  vmovdqu64 %ymm2, 64(%rdi)
  vmovdqu 64(%rsi), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k4}
  vpaddq %ymm5, %ymm3, %ymm2{%k3}
  vmovdqu64 %ymm2, 64(%rbx)
  vpbroadcastq 32(%rdx), %ymm0
  vpbroadcastq 48(%rdx), %ymm1
  vpbroadcastq 40(%rcx), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 40(%rsi), %ymm3
  vpaddq 40(%rdx){1to4}, %ymm3, %ymm3
  vpaddq Lu_constants+312(%rip){1to4}, %ymm3, %ymm4
  vpbroadcastq 56(%rdx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm2{%k3}
  vmovdqu64 %ymm2, 32(%rdi)
  vmovdqu 32(%rsi), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k4}
  vpaddq %ymm5, %ymm3, %ymm2{%k3}
  vmovdqu64 %ymm2, 32(%rbx)
  vpbroadcastq 0(%rdx), %ymm0
  vpbroadcastq 16(%rdx), %ymm1
  vpbroadcastq 8(%rcx), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 8(%rsi), %ymm3
  vpaddq 8(%rdx){1to4}, %ymm3, %ymm3
  vpaddq Lu_constants+304(%rip){1to4}, %ymm3, %ymm4
  vpbroadcastq 24(%rdx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm2{%k3}
  vmovdqu64 %ymm2, 0(%rdi)
  vmovdqu 0(%rsi), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k4}
  vpaddq %ymm5, %ymm3, %ymm2{%k3}
  vmovdqu64 %ymm2, 0(%rbx)
  nop
  nop
  nop
  nop
  nop
  ret
  .p2align 4
Lu_ifma384lanes18:
  movl $0xcc, %eax
  kmovw %eax, %k1
  movl $0x22, %eax
  kmovw %eax, %k3
  movl $0xee, %eax
  kmovw %eax, %k4
  vpbroadcastq 224(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpblendmq 224(%rsi), %ymm0, %ymm1{%k1}
  vpbroadcastq Lu_constants+264(%rip), %ymm2
  vpsubq 232(%rdx){1to4}, %ymm2, %ymm3
  vpsubq 232(%rcx){1to4}, %ymm3, %ymm1{%k3}
  vmovdqu64 %ymm1, 224(%rdi)
  vpblendmq 232(%rsi){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 224(%rbx)
  vpbroadcastq 192(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpblendmq 192(%rsi), %ymm0, %ymm1{%k1}
  vpsubq 200(%rdx){1to4}, %ymm2, %ymm3
  vpsubq 200(%rcx){1to4}, %ymm3, %ymm1{%k3}
  vmovdqu64 %ymm1, 192(%rdi)
  vpblendmq 200(%rsi){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 192(%rbx)
  vpbroadcastq 160(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpblendmq 160(%rsi), %ymm0, %ymm1{%k1}
  vpsubq 168(%rdx){1to4}, %ymm2, %ymm3
  vpsubq 168(%rcx){1to4}, %ymm3, %ymm1{%k3}
  vmovdqu64 %ymm1, 160(%rdi)
  vpblendmq 168(%rsi){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 160(%rbx)
  vpbroadcastq 128(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpblendmq 128(%rsi), %ymm0, %ymm1{%k1}
  vpsubq 136(%rdx){1to4}, %ymm2, %ymm3
  vpsubq 136(%rcx){1to4}, %ymm3, %ymm1{%k3}
  vmovdqu64 %ymm1, 128(%rdi)
  vpblendmq 136(%rsi){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 128(%rbx)
  vpbroadcastq 96(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpblendmq 96(%rsi), %ymm0, %ymm1{%k1}
  vpsubq 104(%rdx){1to4}, %ymm2, %ymm2
  vpsubq 104(%rcx){1to4}, %ymm2, %ymm1{%k3}
  vmovdqu64 %ymm1, 96(%rdi)
  vpblendmq 104(%rsi){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 96(%rbx)
  vpbroadcastq 64(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpblendmq 64(%rsi), %ymm0, %ymm1{%k1}
  vpbroadcastq Lu_constants+344(%rip), %ymm2
  vpsubq 72(%rdx){1to4}, %ymm2, %ymm2
  vpsubq 72(%rcx){1to4}, %ymm2, %ymm1{%k3}
  vmovdqu64 %ymm1, 64(%rdi)
  vpblendmq 72(%rsi){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 64(%rbx)
  vpbroadcastq 32(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpblendmq 32(%rsi), %ymm0, %ymm1{%k1}
  vpbroadcastq Lu_constants+328(%rip), %ymm2
  vpsubq 40(%rdx){1to4}, %ymm2, %ymm2
  vpsubq 40(%rcx){1to4}, %ymm2, %ymm1{%k3}
  vmovdqu64 %ymm1, 32(%rdi)
  vpblendmq 40(%rsi){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 32(%rbx)
  vpbroadcastq 0(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpblendmq 0(%rsi), %ymm0, %ymm1{%k1}
  vpbroadcastq Lu_constants+352(%rip), %ymm2
  vpsubq 8(%rdx){1to4}, %ymm2, %ymm2
  vpsubq 8(%rcx){1to4}, %ymm2, %ymm1{%k3}
  vmovdqu64 %ymm1, 0(%rdi)
  vpblendmq 8(%rsi){1to4}, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 0(%rbx)
  nop
  nop
  nop
  ret
  .p2align 4
Lu_ifma384lanes19:
  movl $0x22, %eax
  kmovw %eax, %k1
  movl $0x88, %eax
  kmovw %eax, %k3
  movl $0x44, %eax
  kmovw %eax, %k4
  movl $0x11, %eax
  kmovw %eax, %k5
  vmovdqu 224(%rsi), %ymm0
  vmovdqu 224(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 240(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 232(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 224(%rcx){1to4}, %ymm3, %ymm3
  vpbroadcastq Lu_constants+328(%rip), %ymm4
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 248(%rcx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 224(%rdi)
  vpblendmq 232(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 224(%rbx)
  vmovdqu 192(%rsi), %ymm0
  vmovdqu 192(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 208(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 200(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 192(%rcx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 216(%rcx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 192(%rdi)
  vpblendmq 200(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 192(%rbx)
  vmovdqu 160(%rsi), %ymm0
  vmovdqu 160(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 176(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 168(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 160(%rcx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 184(%rcx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 160(%rdi)
  vpblendmq 168(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 160(%rbx)
  vmovdqu 128(%rsi), %ymm0
  vmovdqu 128(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 144(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 136(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 128(%rcx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 152(%rcx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 128(%rdi)
  vpblendmq 136(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 128(%rbx)
  vmovdqu 96(%rsi), %ymm0
  vmovdqu 96(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 112(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 104(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 96(%rcx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm4
  vpbroadcastq 120(%rcx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 96(%rdi)
  vpblendmq 104(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 96(%rbx)
  vmovdqu 64(%rsi), %ymm0
  vmovdqu 64(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 80(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 72(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 64(%rcx){1to4}, %ymm3, %ymm3
  vpaddq Lu_constants+320(%rip){1to4}, %ymm3, %ymm4
  vpbroadcastq 88(%rcx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 64(%rdi)
  vpblendmq 72(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 64(%rbx)
  vmovdqu 32(%rsi), %ymm0
  vmovdqu 32(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 48(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 40(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 32(%rcx){1to4}, %ymm3, %ymm3
  vpaddq Lu_constants+312(%rip){1to4}, %ymm3, %ymm4
  vpbroadcastq 56(%rcx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 32(%rdi)
  vpblendmq 40(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 32(%rbx)
  vmovdqu 0(%rsi), %ymm0
  vmovdqu 0(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 16(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 8(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 0(%rcx){1to4}, %ymm3, %ymm3
  vpaddq Lu_constants+304(%rip){1to4}, %ymm3, %ymm4
  vpbroadcastq 24(%rcx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 0(%rdi)
  vpblendmq 8(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 0(%rbx)
  ret
  .p2align 4
Lu_ifma384lanes20:
  movl $0x44, %eax
  kmovw %eax, %k1
  movl $0x11, %eax
  kmovw %eax, %k3
  movl $0x88, %eax
  kmovw %eax, %k4
  vmovdqu 224(%rdx), %ymm0
  vpblendmq 224(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 224(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 232(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 248(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 232(%r8){1to4}, %ymm3
  vpbroadcastq 224(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 248(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 224(%rdi)
  vpbroadcastq 240(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq 248(%r9), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 224(%rbx)
  vmovdqu 192(%rdx), %ymm0
  vpblendmq 192(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 192(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 200(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 216(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 200(%r8){1to4}, %ymm3
  vpbroadcastq 192(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 216(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq 208(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq 216(%r9), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 192(%rbx)
  vmovdqu 160(%rdx), %ymm0
  vpblendmq 160(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 160(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 168(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 184(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 168(%r8){1to4}, %ymm3
  vpbroadcastq 160(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 184(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq 176(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq 184(%r9), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 160(%rbx)
  vmovdqu 128(%rdx), %ymm0
  vpblendmq 128(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 128(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 136(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 152(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 136(%r8){1to4}, %ymm3
  vpbroadcastq 128(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 152(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 128(%rdi)
  vpbroadcastq 144(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq 152(%r9), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 128(%rbx)
  vmovdqu 96(%rdx), %ymm0
  vpblendmq 96(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 96(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 104(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 120(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 104(%r8){1to4}, %ymm3
  vpbroadcastq 96(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 120(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 96(%rdi)
  vpbroadcastq 112(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq 120(%r9), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 96(%rbx)
  vmovdqu 64(%rdx), %ymm0
  vpblendmq 64(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 64(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 72(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 88(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 72(%r8){1to4}, %ymm3
  vpbroadcastq 64(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 88(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq 80(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq 88(%r9), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 64(%rbx)
  vmovdqu 32(%rdx), %ymm0
  vpblendmq 32(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 32(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 40(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 56(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 40(%r8){1to4}, %ymm3
  vpbroadcastq 32(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 56(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 32(%rdi)
  vpbroadcastq 48(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq 56(%r9), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 32(%rbx)
  vmovdqu 0(%rdx), %ymm0
  vpblendmq 0(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 0(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 8(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 24(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 8(%r8){1to4}, %ymm3
  vpbroadcastq 0(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 24(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 0(%rdi)
  vpbroadcastq 16(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq 24(%r9), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 0(%rbx)
  nop
  nop
  nop
  ret
  .p2align 4
Lu_ifma384lanes21:
  movl $0xcc, %eax
  kmovw %eax, %k1
  movl $0x11, %eax
  kmovw %eax, %k3
  movl $0x88, %eax
  kmovw %eax, %k4
  movl $0x33, %eax
  kmovw %eax, %k5
  vpbroadcastq 240(%rcx), %ymm0
  vpblendmq 224(%rsi), %ymm0, %ymm0{%k1}
  vpbroadcastq 224(%rsi), %ymm1
  vpbroadcastq Lu_constants+328(%rip), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpsubq 232(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 224(%rdi)
  vpbroadcastq 232(%r9), %ymm0
  vpblendmq 224(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 224(%r8), %ymm1
  vpaddq 224(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 224(%rbx)
  vpbroadcastq 208(%rcx), %ymm0
  vpblendmq 192(%rsi), %ymm0, %ymm0{%k1}
  vpaddq 192(%rsi){1to4}, %ymm2, %ymm1
  vpsubq 200(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq 200(%r9), %ymm0
  vpblendmq 192(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 192(%r8), %ymm1
  vpaddq 192(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 192(%rbx)
  vpbroadcastq 176(%rcx), %ymm0
  vpblendmq 160(%rsi), %ymm0, %ymm0{%k1}
  vpaddq 160(%rsi){1to4}, %ymm2, %ymm1
  vpsubq 168(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq 168(%r9), %ymm0
  vpblendmq 160(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 160(%r8), %ymm1
  vpaddq 160(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 160(%rbx)
  vpbroadcastq 144(%rcx), %ymm0
  vpblendmq 128(%rsi), %ymm0, %ymm0{%k1}
  vpaddq 128(%rsi){1to4}, %ymm2, %ymm1
  vpsubq 136(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 128(%rdi)
  vpbroadcastq 136(%r9), %ymm0
  vpblendmq 128(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 128(%r8), %ymm1
  vpaddq 128(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 128(%rbx)
  vpbroadcastq 112(%rcx), %ymm0
  vpblendmq 96(%rsi), %ymm0, %ymm0{%k1}
  vpaddq 96(%rsi){1to4}, %ymm2, %ymm1
  vpsubq 104(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 96(%rdi)
  vpbroadcastq 104(%r9), %ymm0
  vpblendmq 96(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 96(%r8), %ymm1
  vpaddq 96(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 96(%rbx)
  vpbroadcastq 80(%rcx), %ymm0
  vpblendmq 64(%rsi), %ymm0, %ymm0{%k1}
  vpbroadcastq 64(%rsi), %ymm1
  vpaddq Lu_constants+320(%rip){1to4}, %ymm1, %ymm1
  vpsubq 72(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq 72(%r9), %ymm0
  vpblendmq 64(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 64(%r8), %ymm1
  vpaddq 64(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 64(%rbx)
  vpbroadcastq 48(%rcx), %ymm0
  vpblendmq 32(%rsi), %ymm0, %ymm0{%k1}
  vpbroadcastq 32(%rsi), %ymm1
  vpaddq Lu_constants+312(%rip){1to4}, %ymm1, %ymm1
  vpsubq 40(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 32(%rdi)
  vpbroadcastq 40(%r9), %ymm0
  vpblendmq 32(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 32(%r8), %ymm1
  vpaddq 32(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 32(%rbx)
  vpbroadcastq 16(%rcx), %ymm0
  vpblendmq 0(%rsi), %ymm0, %ymm0{%k1}
  vpbroadcastq 0(%rsi), %ymm1
  vpaddq Lu_constants+304(%rip){1to4}, %ymm1, %ymm1
  vpsubq 8(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 0(%rdi)
  vpbroadcastq 8(%r9), %ymm0
  vpblendmq 0(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 0(%r8), %ymm1
  vpaddq 0(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 0(%rbx)
  ret
  .p2align 4
Lu_ifma384lanes22:
  movl $0x66, %eax
  kmovw %eax, %k1
  movl $0x11, %eax
  kmovw %eax, %k3
  movl $0x22, %eax
  kmovw %eax, %k4
  vpbroadcastq 224(%rdx), %ymm0
  vpbroadcastq 240(%rdx), %ymm1
  vpbroadcastq 224(%rcx), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 232(%rsi), %ymm3
  vpaddq 232(%rdx){1to4}, %ymm3, %ymm3
  vpbroadcastq Lu_constants+328(%rip), %ymm4
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 248(%rdx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm2{%k3}
  vmovdqu64 %ymm2, 224(%rdi)
  vmovdqu 224(%rsi), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k4}
  vpaddq %ymm6, %ymm3, %ymm2{%k3}
  vmovdqu64 %ymm2, 224(%rbx)
  vpbroadcastq 192(%rdx), %ymm0
  vpbroadcastq 208(%rdx), %ymm1
  vpbroadcastq 192(%rcx), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 200(%rsi), %ymm3
  vpaddq 200(%rdx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 216(%rdx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm2{%k3}
  vmovdqu64 %ymm2, 192(%rdi)
  vmovdqu 192(%rsi), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k4}
  vpaddq %ymm6, %ymm3, %ymm2{%k3}
  vmovdqu64 %ymm2, 192(%rbx)
  vpbroadcastq 160(%rdx), %ymm0
  vpbroadcastq 176(%rdx), %ymm1
  vpbroadcastq 160(%rcx), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 168(%rsi), %ymm3
  vpaddq 168(%rdx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 184(%rdx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm2{%k3}
  vmovdqu64 %ymm2, 160(%rdi)
  vmovdqu 160(%rsi), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k4}
  vpaddq %ymm6, %ymm3, %ymm2{%k3}
  vmovdqu64 %ymm2, 160(%rbx)
  vpbroadcastq 128(%rdx), %ymm0
  vpbroadcastq 144(%rdx), %ymm1
  vpbroadcastq 128(%rcx), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 136(%rsi), %ymm3
  vpaddq 136(%rdx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 152(%rdx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm2{%k3}
  vmovdqu64 %ymm2, 128(%rdi)
  vmovdqu 128(%rsi), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k4}
  vpaddq %ymm6, %ymm3, %ymm2{%k3}
  vmovdqu64 %ymm2, 128(%rbx)
  vpbroadcastq 96(%rdx), %ymm0
  vpbroadcastq 112(%rdx), %ymm1
  vpbroadcastq 96(%rcx), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 104(%rsi), %ymm3
  vpaddq 104(%rdx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm4
  vpbroadcastq 120(%rdx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm2{%k3}
  vmovdqu64 %ymm2, 96(%rdi)
  vmovdqu 96(%rsi), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k4}
  vpaddq %ymm5, %ymm3, %ymm2{%k3}
  vmovdqu64 %ymm2, 96(%rbx)
  vpbroadcastq 64(%rdx), %ymm0
  vpbroadcastq 80(%rdx), %ymm1
  vpbroadcastq 64(%rcx), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 72(%rsi), %ymm3
  vpaddq 72(%rdx){1to4}, %ymm3, %ymm3
  vpaddq Lu_constants+320(%rip){1to4}, %ymm3, %ymm4
  vpbroadcastq 88(%rdx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm2{%k3}
  vmovdqu64 %ymm2, 64(%rdi)
  vmovdqu 64(%rsi), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k4}
  vpaddq %ymm5, %ymm3, %ymm2{%k3}
  vmovdqu64 %ymm2, 64(%rbx)
  vpbroadcastq 32(%rdx), %ymm0
  vpbroadcastq 48(%rdx), %ymm1
  vpbroadcastq 32(%rcx), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 40(%rsi), %ymm3
  vpaddq 40(%rdx){1to4}, %ymm3, %ymm3
  vpaddq Lu_constants+312(%rip){1to4}, %ymm3, %ymm4
  vpbroadcastq 56(%rdx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm2{%k3}
  vmovdqu64 %ymm2, 32(%rdi)
  vmovdqu 32(%rsi), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k4}
  vpaddq %ymm5, %ymm3, %ymm2{%k3}
  vmovdqu64 %ymm2, 32(%rbx)
  vpbroadcastq 0(%rdx), %ymm0
  vpbroadcastq 16(%rdx), %ymm1
  vpbroadcastq 0(%rcx), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 8(%rsi), %ymm3
  vpaddq 8(%rdx){1to4}, %ymm3, %ymm3
  vpaddq Lu_constants+304(%rip){1to4}, %ymm3, %ymm4
  vpbroadcastq 24(%rdx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm2{%k3}
  vmovdqu64 %ymm2, 0(%rdi)
  vmovdqu 0(%rsi), %ymm2
  vpaddq %ymm1, %ymm0, %ymm2{%k4}
  vpaddq %ymm5, %ymm3, %ymm2{%k3}
  vmovdqu64 %ymm2, 0(%rbx)
  nop
  nop
  ret
  .p2align 4
Lu_ifma384lanes23:
  movl $0x22, %eax
  kmovw %eax, %k1
  movl $0x88, %eax
  kmovw %eax, %k3
  movl $0x44, %eax
  kmovw %eax, %k4
  movl $0x11, %eax
  kmovw %eax, %k5
  vmovdqu 224(%rsi), %ymm0
  vmovdqu 224(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 240(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 232(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 224(%rcx){1to4}, %ymm3, %ymm3
  vpbroadcastq Lu_constants+328(%rip), %ymm4
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 248(%rcx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 224(%rdi)
  vpblendmq 224(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 224(%rbx)
  vmovdqu 192(%rsi), %ymm0
  vmovdqu 192(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 208(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 200(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 192(%rcx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 216(%rcx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 192(%rdi)
  vpblendmq 192(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 192(%rbx)
  vmovdqu 160(%rsi), %ymm0
  vmovdqu 160(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 176(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 168(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 160(%rcx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 184(%rcx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 160(%rdi)
  vpblendmq 160(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 160(%rbx)
  vmovdqu 128(%rsi), %ymm0
  vmovdqu 128(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 144(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 136(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 128(%rcx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm5
  vpbroadcastq 152(%rcx), %ymm6
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 128(%rdi)
  vpblendmq 128(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm6, %ymm5, %ymm0{%k4}
  vmovdqu64 %ymm0, 128(%rbx)
  vmovdqu 96(%rsi), %ymm0
  vmovdqu 96(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 112(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 104(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 96(%rcx){1to4}, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm4
  vpbroadcastq 120(%rcx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 96(%rdi)
  vpblendmq 96(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 96(%rbx)
  vmovdqu 64(%rsi), %ymm0
  vmovdqu 64(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 80(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 72(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 64(%rcx){1to4}, %ymm3, %ymm3
  vpaddq Lu_constants+320(%rip){1to4}, %ymm3, %ymm4
  vpbroadcastq 88(%rcx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 64(%rdi)
  vpblendmq 64(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 64(%rbx)
  vmovdqu 32(%rsi), %ymm0
  vmovdqu 32(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 48(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 40(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 32(%rcx){1to4}, %ymm3, %ymm3
  vpaddq Lu_constants+312(%rip){1to4}, %ymm3, %ymm4
  vpbroadcastq 56(%rcx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 32(%rdi)
  vpblendmq 32(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 32(%rbx)
  vmovdqu 0(%rsi), %ymm0
  vmovdqu 0(%rdx), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm0{%k1}
  vpblendmq 16(%rcx){1to4}, %ymm0, %ymm0{%k3}
  vpbroadcastq 8(%rcx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpaddq 0(%rcx){1to4}, %ymm3, %ymm3
  vpaddq Lu_constants+304(%rip){1to4}, %ymm3, %ymm4
  vpbroadcastq 24(%rcx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 0(%rdi)
  vpblendmq 0(%r8){1to4}, %ymm1, %ymm0{%k3}
  vpaddq %ymm2, %ymm3, %ymm0{%k5}
  vpsubq %ymm5, %ymm4, %ymm0{%k4}
  vmovdqu64 %ymm0, 0(%rbx)
  ret
  .p2align 4
Lu_ifma384lanes24:
  movl $0x44, %eax
  kmovw %eax, %k1
  movl $0x11, %eax
  kmovw %eax, %k3
  movl $0x88, %eax
  kmovw %eax, %k4
  vmovdqu 224(%rdx), %ymm0
  vpblendmq 224(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 224(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 232(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 248(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 232(%r8){1to4}, %ymm3
  vpbroadcastq 224(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 248(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 224(%rdi)
  vpbroadcastq 240(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq 248(%r9), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 224(%rbx)
  vmovdqu 192(%rdx), %ymm0
  vpblendmq 192(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 192(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 200(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 216(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 200(%r8){1to4}, %ymm3
  vpbroadcastq 192(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 216(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq 208(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq 216(%r9), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 192(%rbx)
  vmovdqu 160(%rdx), %ymm0
  vpblendmq 160(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 160(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 168(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 184(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 168(%r8){1to4}, %ymm3
  vpbroadcastq 160(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 184(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq 176(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq 184(%r9), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 160(%rbx)
  vmovdqu 128(%rdx), %ymm0
  vpblendmq 128(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 128(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 136(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 152(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 136(%r8){1to4}, %ymm3
  vpbroadcastq 128(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 152(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 128(%rdi)
  vpbroadcastq 144(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq 152(%r9), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 128(%rbx)
  vmovdqu 96(%rdx), %ymm0
  vpblendmq 96(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 96(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 104(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 120(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 104(%r8){1to4}, %ymm3
  vpbroadcastq 96(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 120(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 96(%rdi)
  vpbroadcastq 112(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq 120(%r9), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 96(%rbx)
  vmovdqu 64(%rdx), %ymm0
  vpblendmq 64(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 64(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 72(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 88(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 72(%r8){1to4}, %ymm3
  vpbroadcastq 64(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 88(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq 80(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq 88(%r9), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 64(%rbx)
  vmovdqu 32(%rdx), %ymm0
  vpblendmq 32(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 32(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 40(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 56(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 40(%r8){1to4}, %ymm3
  vpbroadcastq 32(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 56(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 32(%rdi)
  vpbroadcastq 48(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq 56(%r9), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 32(%rbx)
  vmovdqu 0(%rdx), %ymm0
  vpblendmq 0(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 0(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq 8(%rsi){1to4}, %ymm1, %ymm1
  vpbroadcastq 24(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpsllq $2, 8(%r8){1to4}, %ymm3
  vpbroadcastq 0(%r8), %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 24(%r8){1to4}, %ymm3, %ymm0{%k4}
  vmovdqu64 %ymm0, 0(%rdi)
  vpbroadcastq 16(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq 24(%r9), %ymm3
  vpaddq %ymm0, %ymm0, %ymm3{%k4}
  vpaddq %ymm1, %ymm1, %ymm3{%k1}
  vpaddq %ymm2, %ymm1, %ymm3{%k3}
  vmovdqu64 %ymm3, 0(%rbx)
  ret
  .p2align 4
Lu_ifma384lanes25:
  movl $0xcc, %eax
  kmovw %eax, %k1
  movl $0x11, %eax
  kmovw %eax, %k3
  movl $0x88, %eax
  kmovw %eax, %k4
  movl $0x33, %eax
  kmovw %eax, %k5
  vpbroadcastq 240(%rcx), %ymm0
  vpblendmq 240(%rsi){1to4}, %ymm0, %ymm0{%k1}
  vpbroadcastq 224(%rsi), %ymm1
  vpbroadcastq Lu_constants+328(%rip), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpsubq 232(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 224(%rdi)
  vpbroadcastq 224(%r9), %ymm0
  vpblendmq 224(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 224(%r8), %ymm1
  vpaddq 224(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 224(%rbx)
  vpbroadcastq 208(%rcx), %ymm0
  vpblendmq 208(%rsi){1to4}, %ymm0, %ymm0{%k1}
  vpaddq 192(%rsi){1to4}, %ymm2, %ymm1
  vpsubq 200(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq 192(%r9), %ymm0
  vpblendmq 192(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 192(%r8), %ymm1
  vpaddq 192(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 192(%rbx)
  vpbroadcastq 176(%rcx), %ymm0
  vpblendmq 176(%rsi){1to4}, %ymm0, %ymm0{%k1}
  vpaddq 160(%rsi){1to4}, %ymm2, %ymm1
  vpsubq 168(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq 160(%r9), %ymm0
  vpblendmq 160(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 160(%r8), %ymm1
  vpaddq 160(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 160(%rbx)
  vpbroadcastq 144(%rcx), %ymm0
  vpblendmq 144(%rsi){1to4}, %ymm0, %ymm0{%k1}
  vpaddq 128(%rsi){1to4}, %ymm2, %ymm1
  vpsubq 136(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 128(%rdi)
  vpbroadcastq 128(%r9), %ymm0
  vpblendmq 128(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 128(%r8), %ymm1
  vpaddq 128(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 128(%rbx)
  vpbroadcastq 112(%rcx), %ymm0
  vpblendmq 112(%rsi){1to4}, %ymm0, %ymm0{%k1}
  vpaddq 96(%rsi){1to4}, %ymm2, %ymm1
  vpsubq 104(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 96(%rdi)
  vpbroadcastq 96(%r9), %ymm0
  vpblendmq 96(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 96(%r8), %ymm1
  vpaddq 96(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 96(%rbx)
  vpbroadcastq 80(%rcx), %ymm0
  vpblendmq 80(%rsi){1to4}, %ymm0, %ymm0{%k1}
  vpbroadcastq 64(%rsi), %ymm1
  vpaddq Lu_constants+320(%rip){1to4}, %ymm1, %ymm1
  vpsubq 72(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq 64(%r9), %ymm0
  vpblendmq 64(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 64(%r8), %ymm1
  vpaddq 64(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 64(%rbx)
  vpbroadcastq 48(%rcx), %ymm0
  vpblendmq 48(%rsi){1to4}, %ymm0, %ymm0{%k1}
  vpbroadcastq 32(%rsi), %ymm1
  vpaddq Lu_constants+312(%rip){1to4}, %ymm1, %ymm1
  vpsubq 40(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 32(%rdi)
  vpbroadcastq 32(%r9), %ymm0
  vpblendmq 32(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 32(%r8), %ymm1
  vpaddq 32(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 32(%rbx)
  vpbroadcastq 16(%rcx), %ymm0
  vpblendmq 16(%rsi){1to4}, %ymm0, %ymm0{%k1}
  vpbroadcastq 0(%rsi), %ymm1
  vpaddq Lu_constants+304(%rip){1to4}, %ymm1, %ymm1
  vpsubq 8(%rdx){1to4}, %ymm1, %ymm0{%k3}
  vmovdqu64 %ymm0, 0(%rdi)
  vpbroadcastq 0(%r9), %ymm0
  vpblendmq 0(%r11), %ymm0, %ymm0{%k4}
  vpbroadcastq 0(%r8), %ymm1
  vpaddq 0(%rdx){1to4}, %ymm1, %ymm0{%k5}
  vmovdqu64 %ymm0, 0(%rbx)
  ret
  .p2align 4
Lu_ifma384lanes26:
  movl $0x44, %eax
  kmovw %eax, %k1
  movl $0x11, %eax
  kmovw %eax, %k3
  movl $0x22, %eax
  kmovw %eax, %k4
  movl $0x55, %eax
  kmovw %eax, %k5
  vpbroadcastq Lu_constants+336(%rip), %ymm0
  vpbroadcastq 248(%rsi), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 232(%rsi), %ymm3
  vpaddq 232(%rdx){1to4}, %ymm3, %ymm2{%k3}
  vpbroadcastq 224(%rdx), %ymm3
  vpaddq 240(%rdx){1to4}, %ymm3, %ymm2{%k4}
  vmovdqu64 %ymm2, 224(%rdi)
  vpbroadcastq 248(%rdx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm2
  vpaddq %ymm2, %ymm2, %ymm0{%k5}
  vpblendmq %ymm1, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 224(%rbx)
  vpbroadcastq Lu_constants+336(%rip), %ymm0
  vpbroadcastq 216(%rsi), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 200(%rsi), %ymm3
  vpaddq 200(%rdx){1to4}, %ymm3, %ymm2{%k3}
  vpbroadcastq 192(%rdx), %ymm3
  vpaddq 208(%rdx){1to4}, %ymm3, %ymm2{%k4}
  vmovdqu64 %ymm2, 192(%rdi)
  vpbroadcastq 216(%rdx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm2
  vpaddq %ymm2, %ymm2, %ymm0{%k5}
  vpblendmq %ymm1, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 192(%rbx)
  vpbroadcastq Lu_constants+336(%rip), %ymm0
  vpbroadcastq 184(%rsi), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 168(%rsi), %ymm3
  vpaddq 168(%rdx){1to4}, %ymm3, %ymm2{%k3}
  vpbroadcastq 160(%rdx), %ymm3
  vpaddq 176(%rdx){1to4}, %ymm3, %ymm2{%k4}
  vmovdqu64 %ymm2, 160(%rdi)
  vpbroadcastq 184(%rdx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm2
  vpaddq %ymm2, %ymm2, %ymm0{%k5}
  vpblendmq %ymm1, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 160(%rbx)
  vpbroadcastq Lu_constants+336(%rip), %ymm0
  vpbroadcastq 152(%rsi), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 136(%rsi), %ymm3
  vpaddq 136(%rdx){1to4}, %ymm3, %ymm2{%k3}
  vpbroadcastq 128(%rdx), %ymm3
  vpaddq 144(%rdx){1to4}, %ymm3, %ymm2{%k4}
  vmovdqu64 %ymm2, 128(%rdi)
  vpbroadcastq 152(%rdx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm2
  vpaddq %ymm2, %ymm2, %ymm0{%k5}
  vpblendmq %ymm1, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 128(%rbx)
  vpbroadcastq Lu_constants+336(%rip), %ymm0
  vpbroadcastq 120(%rsi), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 104(%rsi), %ymm3
  vpaddq 104(%rdx){1to4}, %ymm3, %ymm2{%k3}
  vpbroadcastq 96(%rdx), %ymm3
  vpaddq 112(%rdx){1to4}, %ymm3, %ymm2{%k4}
  vmovdqu64 %ymm2, 96(%rdi)
  vpbroadcastq 120(%rdx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm2
  vpaddq %ymm2, %ymm2, %ymm0{%k5}
  vpblendmq %ymm1, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 96(%rbx)
  vpbroadcastq Lu_constants+336(%rip), %ymm0
  vpbroadcastq 88(%rsi), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 72(%rsi), %ymm3
  vpaddq 72(%rdx){1to4}, %ymm3, %ymm2{%k3}
  vpbroadcastq 64(%rdx), %ymm3
  vpaddq 80(%rdx){1to4}, %ymm3, %ymm2{%k4}
  vmovdqu64 %ymm2, 64(%rdi)
  vpbroadcastq 88(%rdx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm2
  vpaddq %ymm2, %ymm2, %ymm0{%k5}
  vpblendmq %ymm1, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 64(%rbx)
  vpbroadcastq Lu_constants+336(%rip), %ymm0
  vpbroadcastq 56(%rsi), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 40(%rsi), %ymm3
  vpaddq 40(%rdx){1to4}, %ymm3, %ymm2{%k3}
  vpbroadcastq 32(%rdx), %ymm3
  vpaddq 48(%rdx){1to4}, %ymm3, %ymm2{%k4}
  vmovdqu64 %ymm2, 32(%rdi)
  vpbroadcastq 56(%rdx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm2
  vpaddq %ymm2, %ymm2, %ymm0{%k5}
  vpblendmq %ymm1, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 32(%rbx)
  vpbroadcastq Lu_constants+336(%rip), %ymm0
  vpbroadcastq 24(%rsi), %ymm1
  vpblendmq %ymm1, %ymm0, %ymm2{%k1}
  vpbroadcastq 8(%rsi), %ymm3
  vpaddq 8(%rdx){1to4}, %ymm3, %ymm2{%k3}
  vpbroadcastq 0(%rdx), %ymm3
  vpaddq 16(%rdx){1to4}, %ymm3, %ymm2{%k4}
  vmovdqu64 %ymm2, 0(%rdi)
  vpbroadcastq 24(%rdx), %ymm2
  vpaddq %ymm2, %ymm2, %ymm2
  vpaddq %ymm2, %ymm2, %ymm0{%k5}
  vpblendmq %ymm1, %ymm0, %ymm0{%k4}
  vmovdqu64 %ymm0, 0(%rbx)
  ret
FASTP_RODATA small_data0
  .p2align 6, 0x0
Lu_ifma384lanes0_comb:
  .long 0xd3db9cbd, 0xbc63e5d3, 0x54cedc5d, 0xe76a3fbb, 0xeaa8b981, 0x8d1871a9, 0xd4d59f7b, 0xd956f342
  .long 0x8e4c56ad, 0x3f85572d, 0xe2fb8283, 0xb5f97328, 0x7395e05b, 0x8bec4c5b, 0x2447524b, 0x158feef5
  .long 0x52ae376a, 0xc5197c6a, 0xbeca0cc3, 0x6bb9377, 0xa0f52a4f, 0x11b4d947, 0x442a5696, 0x50469961
  .long 0x501b8786, 0xdc2bcb5d, 0x4035d4ab, 0xd3c93389, 0x18ca4c19, 0x5944169e, 0xbf63324f, 0xea2e8cf4
  .long 0xface09e3, 0x9d38b0d6, 0xcec09c45, 0x7a9bc6cb, 0xf6ecf540, 0xb7c88ca8, 0xbbb2638b, 0x7e503aea
  .long 0xc3d06ef5, 0x23bc55dd, 0xf997d1d3, 0x1c2c815a, 0x302766f2, 0xa6e2a451, 0xa4074f, 0xa2acfbbf
  .long 0x703ac45b, 0xcf113b91, 0xb6f68cf4, 0x34487a4a, 0xa36c81e, 0xd784e86c, 0x431560a9, 0x493dd7db
  .long 0x788b97f9, 0x41ca4660, 0x6e26e26e, 0xdb46c0a2, 0x900f9560, 0xa0264330, 0xbfc119a4, 0xa56de65a
  .long 0xbef47d4b, 0x8323667a, 0x7b4b8d0e, 0x72448442, 0x4bb3bca3, 0xcfddabf2, 0x1565102a, 0x9f1a4284
  .long 0xcfc1167e, 0x25edc873, 0x4ff9384b, 0xc2b381bb, 0xa5f37d50, 0x67fcab2f, 0x48a8e7d8, 0x85dc2268
  .long 0xca72a509, 0x5a9f18b8, 0xd689a148, 0xc12772db, 0x4b922264, 0x4da19c4b, 0x842e6466, 0x74bf39d6
  .long 0x2f085051, 0x73912e97, 0x4052a89d, 0x85cabfa7, 0x4498d526, 0xf57b74f0, 0x6943a084, 0xd5968c72
  .long 0xff6d1dae, 0x22c7e6bb, 0x6b37c19a, 0xc3b88a3b, 0x1e1b235b, 0x7276c7dd, 0xa0c23f74, 0xae1e6c6d
  .long 0xdc642a5a, 0x48ab17bb, 0x3b0f0e91, 0x70233ca, 0xe85a7c7a, 0x48d39092, 0xb9b1efba, 0x250ca9b3
  .long 0xe431f727, 0x343f9dd, 0x95c76420, 0x31d3f5a7, 0xa30a9232, 0x2acb8d67, 0x884c221e, 0xfbf33394
  .long 0xa499d6a9, 0xc0b9db81, 0xbded563d, 0xf11169ad, 0x740d6b15, 0x9f330f19, 0x4108594d, 0x248fd2c
  .long 0xc16ad2de, 0x36998b82, 0x83a73715, 0xb2a66e24, 0x37258c9a, 0x9d2a5bdd, 0xf43cd48e, 0xfc4188aa
  .long 0xdf7508d8, 0xabf3822f, 0x42303d20, 0x37e702ca, 0xacf92351, 0x352958f4, 0xba1a269d, 0x4199f05c
  .long 0xde9155d4, 0xa5d0a131, 0xff36f245, 0xcc4f9c1e, 0x8df09b3, 0xc4714fdf, 0x5d0e5c6b, 0xb031969
  .long 0xcb31b4b3, 0x442eb406, 0xadf853a4, 0xb3b4692, 0xf28d611f, 0x9d8086c3, 0x47d17dcb, 0x1c5a38a6
  .long 0xe15b8481, 0x66f9db56, 0x1278c2e0, 0x8e6284f, 0x1ef2894f, 0x587f30b3, 0xdb16b7f1, 0x60cc7175
  .long 0x994c3c35, 0x69401f6f, 0xe3142a83, 0xb1ce9f12, 0x830f8ba, 0x87f1fbf2, 0xcfa8d657, 0x6f17a522
  .long 0x3e9d7d65, 0x41d14181, 0x5efd1934, 0x5cf18f45, 0x12dc557c, 0xb4ead685, 0xc945a8ea, 0x5dab653e
  .long 0x97e6ad6a, 0x4bf907a9, 0x396c5de5, 0x59abe6e9, 0xce60626e, 0xdf649b5a, 0xbcc57945, 0xc39a4948
  .long 0xa27ad47f, 0x5c001e21, 0x4595fa56, 0x703c5f2a, 0xafdf1490, 0xdd944bcf, 0xb634cba9, 0xaf8b04c
  .long 0xf8acd3e3, 0xa6b6da85, 0x82a5d44b, 0x2beae2e7, 0xc5093ba5, 0x7051cbb3, 0x15f6206d, 0xb179bf31
  .long 0xe7ef7840, 0x33b333cd, 0x957b0545, 0x63e7159d, 0xe186e2ed, 0x2fccc296, 0x286f8b0f, 0xfb71aaf
  .long 0x2cfd55a, 0x7728968a, 0x147eab2, 0x70850a9b, 0xe38e7a2c, 0xaba595b4, 0xb524114d, 0xbd9a151c
  .long 0x86c6b8b5, 0x7d6d5d59, 0x63185245, 0x7f29d863, 0xd1291970, 0x730d2001, 0x8e6a7331, 0x5e03819a
  .long 0x789e821f, 0xb33d9630, 0xfea4bc8c, 0xa2b4f3f1, 0xcb0dcdb5, 0x2139541a, 0xce1afd, 0x1e1f1ce9
  .long 0xd7517e5d, 0xef0ed6ea, 0xfe43a451, 0xe005aeb5, 0x4f03074, 0xb39ce4c5, 0x509cbd88, 0xb16d2063
  .long 0x6d77a0e8, 0xe22fdca, 0xd0b67ce, 0xde0ea634, 0x4faa3855, 0x382c49c3, 0x81214722, 0x8f551cae
  .long 0x56f3a61c, 0x8972a269, 0x7315d73c, 0xac0751e2, 0xe1c7695f, 0x51ffdad5, 0x65de2e72, 0x8c844c25
  .long 0x281460eb, 0x36e0d498, 0x3007350, 0xbd27e1ca, 0xa16b95ea, 0x5064f1f7, 0x99fc80db, 0xff6b039e
  .long 0x9a73a696, 0xebbe9687, 0x2ee2095e, 0x14f141fa, 0xe1e7c7b, 0xd54d739d, 0x290ed6b0, 0xa6afbc05
  .long 0x17c8b480, 0xb4a6025, 0x7c6ed770, 0x91cb9fe1, 0x21282fda, 0x96c18d05, 0x86bbd2bb, 0xdf260b5e
  .long 0x777b8679, 0x3f72ab7e, 0xd6737929, 0x877cfab, 0xd0c9b213, 0x2246c190, 0x1d487834, 0x5e7b1bb1
  .long 0x94da3b04, 0x7515230e, 0xcf7a3956, 0x9940dbc9, 0xbb9e2d29, 0x475bc737, 0xe527b8f3, 0x5279be1f
  .long 0xe9795b0d, 0x8bb6080f, 0xa3adc153, 0x7999c811, 0xcfb92a3b, 0x7253e635, 0x167f9c73, 0x59f56992
  .long 0xef8dc77c, 0xa99d5f28, 0x7f4f47ec, 0xb1a7d5b5, 0x317e1bb4, 0x27a6c17c, 0x1c887e39, 0x50989a49
  .long 0x977db522, 0x2a4cde09, 0xcec752ba, 0x1b3f14c5, 0xa7622db0, 0xa7a96c3e, 0x55f010b6, 0x178f8712
  .long 0x3763b261, 0x81134a71, 0xc7e6e194, 0xd2e815bc, 0x5d1f94ea, 0x2b7d8ec7, 0x3719feb8, 0xd1238bed
  .long 0x2ff9417b, 0x3eb0beb0, 0x7f60f7c0, 0x530f2096, 0xabdb5754, 0x9bfc7136, 0x1b2f224c, 0xecb180eb
  .long 0x2f20c090, 0x993715f, 0x87d31428, 0x28ca33af, 0x9759badc, 0x8e9bb5b0, 0x706a15a8, 0x38eae1fe
  .long 0xb71682d9, 0x4d8a6eba, 0x6cbbc99d, 0x2396a289, 0x5047dedc, 0x16ff090f, 0x530d1ae5, 0x2c9531fb
  .long 0x733b0067, 0x9b79b692, 0xbe90a0d1, 0x6f1a3e1d, 0x9a6459fb, 0xf1db4c04, 0xcd4bc874, 0xe2780aaa
  .long 0x61e376e7, 0x3e8ca77b, 0x549c46bd, 0x893d5c08, 0xe256be8f, 0x915c1884, 0xdaa9b22, 0x6bf1b271
  .long 0xa1b90253, 0x542e9961, 0x3abd6eef, 0x1739d3a7, 0x1610780b, 0x5f536eb1, 0xd9037809, 0x5397c40f
  .long 0x2cc60d1a, 0xe348db61, 0x58bca01f, 0x6567b0c6, 0xd38d05ae, 0xc67df775, 0x41ac7b96, 0x32fe7e68
  .long 0x8d6695a5, 0xcce2f712, 0x8270cbfa, 0x3fbfaf78, 0xb8823aca, 0x4c2bb0d6, 0x998b29db, 0xec6185ef
  .long 0xdc0a20b, 0xebb94ede, 0x875b5fad, 0x6c522852, 0xb65e5f83, 0xf132d295, 0x1a9fae0c, 0x6ff95542
  .long 0x62d2af67, 0x5e9d132e, 0x36936e00, 0x19307115, 0x7c2f677d, 0x41fdf497, 0x362dba03, 0xcb905210
  .long 0x7903598, 0x4090d813, 0x98542e8, 0x6dc5963b, 0xda85ff14, 0x8ed483f, 0xcd932f60, 0xee8fa2ca
  .long 0xf8580413, 0xbdd210a5, 0x7a94d5fe, 0xfd412fda, 0x4ee44687, 0xbcbc55df, 0x9d55ead0, 0xba99aad4
  .long 0xa49deef1, 0xfa83fa79, 0x75e16bad, 0xb46e6f9c, 0x5b5809ce, 0x7d270e83, 0x76fab5db, 0xd5f6682f
  .long 0xae0eff9e, 0x5543dddd, 0x91871687, 0xccd68c21, 0x7fe48827, 0x85de92b4, 0x72557663, 0xe58511f7
  .long 0x1a9c9dbf, 0x5e353904, 0x3ce9277a, 0x3cd4c6e3, 0x5657a81f, 0xe26afb28, 0x418561a4, 0xe11084dc
  .long 0xfe4d37c4, 0xd35fac5, 0x27e8a57a, 0x46a12fa1, 0xc1bb9a76, 0xb8f83b67, 0x8e50b9b, 0xb1bfd16
  .long 0xf7ff71ab, 0x71371e60, 0x9688efdb, 0x2209e3be, 0xb3c55aac, 0x110074b2, 0xc70a6370, 0x6e849dac
  .long 0x709ca340, 0xdaef6fa9, 0x3c73a557, 0x7f91e2e8, 0x963739e1, 0xd805d33, 0x3e933599, 0x8f662e69
  .long 0xa658a3c4, 0x7cd06d72, 0x69fe7171, 0xfda76188, 0x2c2a5919, 0x632c5b13, 0xd72a6ac9, 0x76dc706b
  .long 0xed745dbf, 0x3a5cc6c3, 0x42fbd07e, 0x1af3a21e, 0xe739bcc4, 0xa201149, 0xd35f164c, 0xa0bd86c0
  .long 0xf90ee05a, 0x75d035b2, 0x858d21a2, 0x770101c1, 0x1603bcbb, 0x151be1d3, 0x7d4a5aef, 0x3e9cf5a0
  .long 0x64a831f1, 0xc77c4af0, 0xbbf0342e, 0xf9cef68a, 0x197eed8c, 0x7f3b5a7f, 0x8f013100, 0xf4ffc2df
  .long 0x68fd165f, 0xf2be4875, 0x6914c7a1, 0x6eea708c, 0xf5880387, 0x8beae9e3, 0x78c1a084, 0x3d6fa358
  .long 0xf53dfbba, 0xabc2037e, 0xe8467f21, 0x428ce0d8, 0xf6bb23c2, 0xf9361795, 0x634e8d61, 0x4e39b91c
  .long 0xb047fa5a, 0x5c1b34c6, 0x2f957740, 0x1b6a56bc, 0x34bbd4d7, 0xc70fcf9b, 0x48b2edca, 0x2e46e621
  .long 0xb751132f, 0x56cf150d, 0x36732e69, 0x9a92b9e3, 0xda581f3d, 0x7d8e8cdc, 0x16d29821, 0xf5fc24c7
  .long 0xcdf44f55, 0x299bbfdf, 0xcba0829a, 0x39f2688d, 0x2ba25b23, 0x5d130c3f, 0x25e09035, 0x9572683
  .long 0xb6cf5226, 0x3839e2fd, 0xc0b54eaa, 0x42f5572a, 0xf5891636, 0x244e4adf, 0x81309ba, 0x563adc27
  .long 0x1441c7b4, 0xf5ef88ed, 0xdce46bb2, 0xaf48f23d, 0xbe3b0ec8, 0x8aa35963, 0x606bf569, 0xa4915e50
  .long 0xe647a77e, 0xb3fe4a9a, 0x6e542197, 0x9e36466, 0x3fd0d8c3, 0x1840ae10, 0x6e285749, 0x99bee869
  .long 0x44b6bd12, 0xa49be379, 0x6f4d7393, 0xe5e6a78b, 0xcb28582e, 0x3de3f8fe, 0xd5ffb8e, 0x5e89b4a2
  .long 0xbc48912, 0xf71630bb, 0xf1d15283, 0x358f4c64, 0xa0ea4541, 0xdd2c2077, 0x913ba7a5, 0x544c7f50
  .long 0x37109395, 0xbee7a6ff, 0xda347273, 0x2cc11032, 0xa35fd380, 0xb81976cb, 0x68b1762a, 0x5a97eb3b
  .long 0x7a28ee4e, 0xdc007535, 0x44432bca, 0xb60ad78e, 0xe256e67b, 0xc99bfae4, 0x4fc12979, 0xef46f089
  .long 0xf83d5b9f, 0x9bc0f5f7, 0x6a8a2778, 0xb1a118b7, 0x9102ab0c, 0x2c1d1c8b, 0x682b2361, 0x996499c6
  .long 0xbbb998fb, 0x7189a951, 0xe99ba570, 0x45c5fc2, 0xdfe8ca, 0x3a3cc52f, 0x5739d6ae, 0xa09021ce
  .long 0x25000f41, 0x6fa157b9, 0x90aa996, 0x5df1e92b, 0xc47afee9, 0x9cdd3e6f, 0xeda7dc86, 0xde30f6d
  .long 0xdafbb9b2, 0x196436e4, 0x54c7c803, 0x3e143215, 0xc309d8e4, 0xa1fc663a, 0x733d74ef, 0x2227c347
  .long 0x1936f114, 0x972967cc, 0xaaecbc15, 0xf5132190, 0x7e9ad324, 0x89274fb0, 0x262c6a2d, 0x5881cae3
  .long 0x91c96bb7, 0xf6de8421, 0x81992f33, 0xfcbfb58c, 0x1d45a1f0, 0x86023c97, 0x35bcb425, 0xa3cc2831
  .long 0x678a1cdd, 0xef4bf7d0, 0xb0b8353, 0x9cd56193, 0x1df0d3b4, 0x47ca5459, 0x6549f52d, 0xbf39fef4
  .long 0x35456cbb, 0x22a2d846, 0xc67b26b5, 0x4bcd6daa, 0xee503bd3, 0x23fd290b, 0x7a25c21c, 0xe4d39893
  .long 0x6217c6d2, 0xed2800b3, 0x917416e0, 0xef3c1a38, 0xd60762db, 0x66fe9310, 0xd6eb126c, 0x5ea9c46c
  .long 0xdaca00a, 0x4e0a98e8, 0x8dfe1998, 0x130fcbc7, 0xa020a159, 0x88f29be0, 0x8724313c, 0xcca246df
  .long 0x55020be1, 0x7e4c91ad, 0x792fb6c, 0x1d45c41b, 0xf20fe4b8, 0x7c1892c0, 0x1705f143, 0xfe38ffe6
  .long 0x4ebfcbb, 0x151bd00c, 0x8e276e32, 0xf8df13f9, 0x7c70287e, 0x6f2603e4, 0xb7b999e7, 0x8044dd73
  .long 0xfacfb2b8, 0xd9ffbd25, 0xc63d2903, 0x6a5addd4, 0x19a50ec7, 0x8c608ca0, 0xd2b83fc5, 0x449376
  .long 0x2ff9c450, 0x9612fcb4, 0x1de96749, 0xc2c42dc5, 0xa192fc28, 0x5fe55577, 0xde1ba252, 0xc479eeb3
  .long 0xcca62770, 0x28c109d9, 0x271dfecd, 0x915c57c5, 0xdfb5bde4, 0xeacd6acf, 0x364e713a, 0xebc131a0
  .long 0x1a9c97ca, 0xb7c8aa3b, 0x2f927511, 0x614dcfdb, 0x47f16129, 0x3bc86b3d, 0x68a1f51a, 0x8bf159b8
  .long 0xf88eeeb0, 0x87bc6f4, 0x5e422514, 0xd7fae3a5, 0x264757b7, 0x25d47318, 0x78fd270b, 0x2805dce8
  .long 0x1ab6ff8a, 0xf4ad09a, 0xf9ed26d9, 0x7b80dd12, 0x2a3656d4, 0x3f4c0517, 0x51753f4b, 0x2fcfc6de
  .long 0x60c324dd, 0xd4a62470, 0x2366344e, 0xb5011231, 0xeb30fcd2, 0x7de6f379, 0x4eb6b573, 0xae4134ea
  .long 0xbf2ee4f3, 0xbee550cd, 0xe0e9391b, 0xa418371e, 0x1f253241, 0x128fc9b2, 0x8a7f02d1, 0xd9379ffe
  .long 0x682bd1dd, 0xa966ce5, 0x70b5e1b8, 0xefcaffb1, 0x9264a23e, 0x51346550, 0x91c8ff00, 0xae32a5ad
  .long 0xe1a66c3d, 0xc62c2765, 0x37f2c66c, 0x4a6e5696, 0x5cc2b4f0, 0x1b83876b, 0x8dfb3e0a, 0x91ff76a8
  .long 0x11abf237, 0x4389e733, 0xbbeba824, 0x334111e8, 0xc251f84f, 0xd18317f6, 0xd935f991, 0x16ed1c80
  .long 0xf712451d, 0x1f694d6e, 0x9c53eacc, 0x8340d765, 0x77888bf3, 0x5a7ef9f5, 0xbba793f4, 0xe03e5cee
  .long 0xf9666ce4, 0xcdddfd3a, 0x5d443230, 0xbc581c31, 0x8e54fe87, 0x237c7b06, 0xb2b0c06b, 0x48d3412b
  .long 0x7bce5e0d, 0xf8bf120a, 0xc150466b, 0x43db7aa9, 0xb69c1509, 0xddf7bee0, 0xc0f98bff, 0x48d0c086
  .long 0x7e50a0ba, 0xb1a8e651, 0x63f91ee4, 0xd905a262, 0x59d16b27, 0xa6e3fac3, 0xb6821e98, 0xbd29a527
  .long 0x937d423f, 0xdb61cd87, 0xecf9185e, 0xf2af029, 0xb78d7a0c, 0x4a542994, 0xe84eb214, 0x73a4c1e6
  .long 0xa7c92c71, 0x3b25b6db, 0x79feace7, 0xa597ec84, 0x330ab94f, 0xf2111107, 0x3527def1, 0xba4fc94
  .long 0xa2c52c25, 0xe6509eb4, 0xed8bece3, 0xe1ce3680, 0x11cc8d65, 0x1b15abf7, 0x81ea9789, 0x3091eaf8
  .long 0xa0e0618a, 0xf647d969, 0x9fae6900, 0x9b4f52df, 0x2d768991, 0x282ae853, 0xfc0d585c, 0x9a2cd226
  .long 0x492c92cc, 0x6723c3c6, 0x8e779ecf, 0x3123f504, 0x88145a8c, 0x2f966b2b, 0xf5bcb0d7, 0xb34634a9
  .long 0x62a29214, 0x4554fb7d, 0xc612a81b, 0xe443707d, 0xf2f8ab3e, 0xcbd37db4, 0x75c2df76, 0xaf5a8695
  .long 0x34c6a575, 0x7d343e12, 0xea068769, 0x26edfdde, 0x28a438ba, 0x74cca59, 0x5fa804d9, 0xee5566b4
  .long 0xd7d0cf92, 0xb5f5c110, 0xe0441f5d, 0xf8b47607, 0xbb094e1f, 0x3ad3ad68, 0x4dfde8d6, 0x3ae48815
  .long 0x92c2c88c, 0xac7dea71, 0xda6b9c81, 0x5bd03e57, 0xb2d2b5e0, 0x68476b0, 0xf5980733, 0xa290827e
  .long 0xe1766b42, 0x2cb77f95, 0xec52858, 0x2c00a9d, 0x2fdfe601, 0xb62ff331, 0x736bdde6, 0x713bfe91
  .long 0x801bb0e, 0xce9d0524, 0x361caabe, 0xb9916ce7, 0x3fb851a4, 0xad45bb33, 0xa8b36a7a, 0x6f485587
  .long 0xc6272be0, 0x1f86dbef, 0x6c6f1529, 0x18a2932d, 0x5148209e, 0xce7f319d, 0xb3ba5b4e, 0xda4c3400
  .long 0xaa63162c, 0x824e9ec, 0x9aea628d, 0xd73b1ecf, 0x74507bcf, 0x65467d41, 0x6ffe6698, 0x39fe88a2
  .long 0xa3cef885, 0xe6aa4d75, 0x36b5cba0, 0xa3255c76, 0xe44bc46c, 0x51c49ef0, 0x9decfaee, 0xed370c59
  .long 0x3d184e1a, 0x82d82fec, 0x49b2aff8, 0x294e29b7, 0x5a315609, 0x624a24a2, 0x72126488, 0x91e5fb2a
  .long 0xba883f0d, 0x4ebeef42, 0xbbc382a1, 0xa3db68c0, 0xf19312c3, 0x81ef9174, 0x96338f1f, 0xb9931bc
  .long 0xb421350b, 0xe9207e6b, 0x39821648, 0x9a4a5967, 0x8163b8a9, 0x4ae26c9a, 0x136b7295, 0xb26ec89f
  .long 0xe44a91d0, 0x645df6a2, 0x3876a63c, 0xe7043270, 0xc76ff98f, 0xffaf5184, 0xa03d7999, 0xc273f195
  .long 0xb3ee3465, 0xf233abc9, 0x14d287aa, 0xa49b738d, 0x34d7779b, 0x7bdaec8f, 0x9388b239, 0x1b4c8188
  .long 0x4aa72221, 0x71a9ba61, 0x833521fd, 0x1d7f2200, 0xee04d39b, 0x96a7dd0d, 0xfe56ef52, 0xc0a5880d
  .long 0x1a15206, 0xdb1628f9, 0xcd0011f6, 0xc4fc4439, 0xe2c2696f, 0x57b9d33c, 0xedfd3d0e, 0x5a287d53
  .long 0x616c4b23, 0xd6cc23a2, 0x817e9ab8, 0x75186eb0, 0x8cb86b6, 0xcce709c3, 0x3fa4d8f7, 0xc7bd3f88
  .long 0xdc6ea333, 0x4a96912, 0x2e4d2897, 0x83305fd3, 0x543f26ca, 0x83e204ef, 0xe2659440, 0xb45e071f
  .long 0x3f3622be, 0x80ecf17f, 0x6538c48d, 0x70914251, 0xd1e17bcb, 0x49e3b345, 0x68e1a69, 0x20d24947
  .long 0x96fae94f, 0xa6c088ba, 0x660ac227, 0x3c8f1b32, 0x266905c9, 0x1c83afa3, 0xe465414d, 0x8dac2696
  .long 0xc0c856be, 0xf8501bc7, 0x41c18b7b, 0xcf9fd871, 0x31f64a03, 0x8530c8e9, 0x591835c1, 0x44a77b6
  .long 0x131538c1, 0x2ab5678a, 0xd1726a31, 0xc6c03cd8, 0xdb290f60, 0xb9fdd118, 0x275558b1, 0xc827cb02
  .long 0x67cab8ee, 0x66494a96, 0x9247fe8f, 0x6219ab86, 0xc4add79f, 0x7c64a64, 0x6e5c588a, 0x55b6f7f0
  .long 0x8dd9dfd, 0x96c83ceb, 0xa88fe33a, 0x4d97427d, 0x44dfce2a, 0x6c14e76f, 0xf808fc7d, 0x149c4fc6
  .long 0xee9adefa, 0x78ca9f69, 0xa3d037b2, 0x98f58fe4, 0x5ff6ab6d, 0x92e882fb, 0x47c1a1d2, 0xa77d7664
  .long 0xe04250cc, 0x4cff2105, 0x8a377dc5, 0x48bcf420, 0x63d49e06, 0x11ee940, 0xb9f2662d, 0xe7081a38
  .long 0x489306c0, 0xf1a5b2d2, 0xf4300d87, 0xfc9e47ff, 0x55b2147d, 0xb127790a, 0x9e7b4793, 0xfa6a2c63
  .long 0xc411cd00, 0xe6e12b03, 0xda4d9fa7, 0xa290a435, 0xab8ebaad, 0x15f6af1, 0xca66b249, 0x2b627b5d
  .long 0xda49880d, 0x8c22953d, 0x41ed0e86, 0x5a417727, 0x67ad4534, 0x71327d84, 0xb40fcdfe, 0x5ea0dfc4
  .long 0xd320ea4c, 0x34a7891c, 0x8ce78dc9, 0x9d06b524, 0x2487799b, 0x71f18d5, 0x82770865, 0x9f2adfa4
  .long 0xb5e09230, 0x3f12b3b2, 0xe826af36, 0x8477fb48, 0x5eb43991, 0xf0340d33, 0x825fc4e5, 0xf8f014e
  .long 0x568c4d39, 0xd0a5aaf, 0x69e3cff3, 0xb50ed4f8, 0xcf2f7f5b, 0x2388f9ff, 0x4147118e, 0xf0dd168d
  .long 0xcafe7865, 0xf954bded, 0x2d4c8282, 0xc14ebb1, 0xdfbe22bc, 0xc6f93c07, 0x295a63b3, 0xb446e93
  .long 0x1ec0a1ea, 0xcdfc15f5, 0x1a6a2c45, 0x2e14762c, 0xb9abbb59, 0x89ff889d, 0x7c89121, 0xa9320d85
  .long 0xa97b6feb, 0xfc73389c, 0xead0bf99, 0x89b64ec7, 0xfaa9891e, 0x3ea06cb1, 0xfdba3fbe, 0x45762aa
  .long 0xacbca8f8, 0xc04f36e4, 0x533414ef, 0xd1f20475, 0x7ba64519, 0xa2ae78f3, 0xcc5aed44, 0x63b4a7ff
  .long 0x8944252e, 0xbda7bd64, 0x8d890126, 0xef1e02cd, 0xa70545ad, 0x66508245, 0xb86f9518, 0xb8915822
  .long 0x92798432, 0x6428e05b, 0x34e77f41, 0xbb9e98ad, 0xd5d194df, 0x48dee520, 0xe8709e6b, 0x3901c06c
  .long 0xf29c862a, 0x6503d62f, 0xa7760b4c, 0xda2f10fe, 0x594991e, 0x3a479c9c, 0x19f13964, 0x8f03271e
  .long 0xcc700c24, 0x9a3a7fa1, 0x75c474b4, 0xed9dba80, 0x424b5198, 0x847d4ca4, 0x21d45137, 0x498a9018
  .long 0xa061fea2, 0x2cf856df, 0x48ac05cf, 0x84dd65a9, 0xde73e77d, 0xb5ea4171, 0x5745cce, 0x9711dbfe
  .long 0x5863d043, 0xfc229572, 0x15676e5, 0x14c6e3b5, 0x35955a0, 0xd2e43f8f, 0x22b7739f, 0xbf718e7f
  .long 0x14c98525, 0x7f9966aa, 0x50665c9c, 0x3d3d0f7f, 0xe7cfe379, 0xc23dc49e, 0xe17e69e9, 0xe5843f2
  .long 0xbbca434d, 0x3ba56a7b, 0xd67e7a2d, 0x269fde16, 0x761a0a2c, 0xa505e077, 0xa8e944c7, 0x6cb85f89
  .long 0x8b1246da, 0x461d9acd, 0xf5accbe4, 0x2b8c01e6, 0x86a6df6c, 0x5051ac38, 0xda08afb6, 0x6abe420b
  .long 0xd95f5f8f, 0xd85840e8, 0x5d3c74e0, 0xe99eb69c, 0x633fff60, 0x56f46375, 0x8da5002e, 0x11b8d494
  .long 0x7ab1228a, 0x7d2781c8, 0xa65085a9, 0x56997032, 0xe7c6c2ea, 0x7e93623e, 0xe74a264c, 0x85337b94
  .long 0x2f207156, 0xa33dc0df, 0xc1aa3635, 0x416308da, 0x58130957, 0xa4d94037, 0x19402b33, 0xca2f0df8
  .long 0x15471eb0, 0x15213da8, 0xb6872de8, 0x6688922b, 0x192b8a30, 0x65c39616, 0xbcccc6e0, 0xa029e8a
  .long 0x227bb1c, 0x1ebf9590, 0x5b1110ac, 0x99ceaf0a, 0x3e4e88ae, 0x5090f260, 0x43b7f281, 0xe2f2fd74
  .long 0x5a7b20a, 0xe32197c9, 0x5c964543, 0x9b76521f, 0xc2551bae, 0x94a703bb, 0xc8097fcc, 0x7a115d0e
  .long 0xa419ced0, 0xde0fc80f, 0xaf832b84, 0xfb5ba70d, 0xcf8542ec, 0x3d631ed1, 0xc0028c12, 0x19274e20
  .long 0x1b8445d5, 0xec37084e, 0xb96e7e75, 0x4f267f2a, 0x3c2334ba, 0x3d52f0b6, 0xce248988, 0x61bc0b4f
  .long 0xf097e069, 0xcd424b6b, 0x1971df94, 0x49eff78a, 0x53a0c3f2, 0x3b44b59, 0x46cbdcd0, 0x30248d57
  .long 0x63bee3e6, 0xa4ac94f8, 0x6a87e778, 0x67e2ff89, 0xe6b966de, 0x624eb641, 0xc5802cd2, 0x30279c71
  .long 0xcce0cc54, 0xdc17cf01, 0x547c9c68, 0x8591454a, 0x81fb5512, 0x2e161568, 0x27952459, 0x7084a853
  .long 0xaf29e674, 0xfd8eb92d, 0x9bbf0e6f, 0xd2690891, 0x8526d2d2, 0xc1e599e4, 0xbc11f3fa, 0x6b7bbd64
  .long 0x2ff994a1, 0xa156b7d1, 0x20b4161f, 0x28df8ff, 0x74567ffa, 0x952aae93, 0x2094d00f, 0x9cf1a335
  .long 0xa2c01ba9, 0xb3ff0598, 0xa9965a6c, 0x6ec52562, 0xaaac1274, 0xfef4517a, 0xa418966, 0x692c0a8c
  .long 0x221fb7e9, 0xd7ca5f3c, 0xa911e3e2, 0xfb792d2a, 0xde1dbf42, 0x7a5b0935, 0x5dbed155, 0xd24b9e8
  .long 0xa717a080, 0xe8f2366b, 0x7fc307bd, 0x2cfb3078, 0x19f7d13, 0x9cd4d104, 0xa12f6334, 0xb29affa
  .long 0x6cf87b13, 0x498fdf07, 0x3c03b954, 0x902e4d3a, 0x15c39a4e, 0xd8170a59, 0xca3276b9, 0x6628a78a
  .long 0x474ccd54, 0x91640b84, 0x27066bae, 0xb31ad976, 0x1946064b, 0x2993637b, 0xb8679182, 0xee741120
  .long 0x187c18c3, 0xef10c1c0, 0x7fc10977, 0xb1615db4, 0x15f2d893, 0x55770260, 0x83e03bbb, 0x6403da9a
  .long 0x6a875039, 0x71f3e5ae, 0x4793be85, 0xafc629b6, 0x7d3946af, 0x215a428d, 0xcb6f1adb, 0xb377a137
  .long 0xa4b34ee0, 0x7f34aec1, 0xad19658, 0xe6111e13, 0xed899bb9, 0xae182d92, 0x53339555, 0x215d11d4
  .long 0x7f9b2fa5, 0xb227b331, 0x7374370a, 0x8e837050, 0x727042e9, 0x89953107, 0xb7f5c831, 0x148ac42a
  .long 0xa034cac1, 0xb23ceb52, 0x72eb908e, 0xa060b355, 0x918c366a, 0x3c08a930, 0xc0561509, 0x7a1eaf2c
  .long 0xe174dd27, 0x66f256c2, 0x4ee2941d, 0xb29fd86d, 0x2ddee107, 0x6ded1c30, 0x51c74098, 0x6507aca7
  .long 0xee13496d, 0xf2e33191, 0x697b8571, 0xe6d0c3f8, 0xb33e3798, 0x47a0295d, 0xe1a71424, 0x5535d4d9
  .long 0x88b85f30, 0x9321d91, 0xb4ef83f0, 0x47afb6a4, 0x23b25976, 0xa2535a2e, 0x1a5f577a, 0x91902441
  .long 0xc7c7c42a, 0xae874755, 0xecea2fd6, 0x40e242fd, 0x1a38facf, 0xfe64f385, 0x5a591ff9, 0x1bd5a4c7
  .long 0x340cc7ec, 0xfb448f45, 0x9ca1a281, 0x1c8cd19f, 0xad7e33b3, 0xaa10b299, 0x10c23917, 0x175e2dff
  .long 0x50e7591, 0xe5569550, 0x49051abc, 0x3c9c929a, 0x2917f3ae, 0xf0bb9c31, 0x10ab6b91, 0xd9d95a1
  .long 0x7cc52417, 0x881e01a, 0xe7f70be6, 0x6af17424, 0xd4aed887, 0xc5f78c82, 0x6008b488, 0x40d7d512
  .long 0x2c0ff846, 0xdc871b07, 0x72710b37, 0x2eb9e0eb, 0xcb771820, 0x6744e80d, 0x87f7ecab, 0x449f6610
  .long 0x4685f0e8, 0xd6f84f3a, 0x8cfd20b, 0xb13c3a00, 0xa9e72c7b, 0x867d2251, 0xd2a74d9b, 0x627ffe65
  .long 0x7c36ec9e, 0xef0a86ae, 0xc5844bdb, 0xdbcd2e80, 0x944dab59, 0x4798dee8, 0xa62db837, 0x9c92e20b
  .long 0xf64d45f2, 0xeb717d0c, 0x28295f83, 0x7210a634, 0xbaa8c09b, 0xda0b0fa9, 0x52fd2d2e, 0x1d035d7e
  .long 0x91e0e7ef, 0xe21d4ab3, 0x36df9efa, 0x11524d2f, 0x5d560bea, 0x82c62570, 0x959f7fff, 0x3e5cc6de
  .long 0x3377b94c, 0x7fa8f8dd, 0x8a8320da, 0xf5e28fc2, 0x825734f0, 0x4fb97671, 0x11d9f864, 0x41752253
  .long 0xcc92a921, 0x4efbf96d, 0xfce4788, 0xfff94568, 0xe8529d4, 0xd7853b51, 0x722b6c98, 0x9b94e7fc
  .long 0xaffa44df, 0xc344f21a, 0xdf493fc8, 0x28b74830, 0x2c821b68, 0xee8c5c56, 0x20e0438b, 0x2cc42691
  .long 0xb6fa98c9, 0xb182dfd4, 0x11e11c01, 0xf7c30b85, 0x2c9ecce8, 0x3591314, 0xf33ad6a9, 0x38d2b3c4
  .long 0xea18a6f6, 0x547d59b0, 0x92badc8, 0x945d13ce, 0xfa80bc13, 0xc74a31f3, 0xbb227a3f, 0xbe5dbc09
  .long 0x52c031df, 0x295f5092, 0x101107cf, 0x90949226, 0xce011bcb, 0x370e7f32, 0x754a7a96, 0xb2b8354e
  .long 0xca9b2fd5, 0x135d1cc9, 0x3786fb1e, 0x6af6bb9f, 0xd3d1fcfa, 0x20b4512c, 0x11ca4552, 0xde1f83d8
  .long 0x7c949935, 0x34df0168, 0xc005e9bf, 0x71bf7d03, 0x246ee069, 0x4b3b6d47, 0x316b0697, 0x46c40eb2
  .long 0x817cbf92, 0x6b05bac7, 0xd7acc18f, 0xbec20a9f, 0x308e0198, 0xa3cce5f0, 0xda3624c2, 0x865cabee
  .long 0x31467ac3, 0xe3a1594c, 0xd00d77a3, 0x1e535c2b, 0xf06fc2fa, 0x10406c50, 0xd51bc364, 0x2f54e712
  .long 0x7b8a0f63, 0x346134df, 0x355d74bb, 0xcf7b6690, 0x3deb0f3b, 0x45ab323b, 0x22985208, 0x141b43af
  .long 0xe15e042e, 0x2a0c1d59, 0x147d505c, 0x90c16079, 0xbd6e609e, 0xa3c7229d, 0x27f7d879, 0xff89c730
  .long 0xda2d464, 0x232540c5, 0xe86357c6, 0xe9c1710c, 0x1ca352ef, 0xd1a1e9f9, 0x3cb7c332, 0x6c64fc8b
  .long 0x7a616f5d, 0x9449b4de, 0x446bf9f7, 0x6b470e04, 0x3069f9b0, 0x48feec0b, 0x933ceabd, 0xbe1ed9c1
  .long 0xaaacd1a6, 0x4cfcf039, 0x8ad8396c, 0x8300df98, 0x348d68f9, 0x1d6540f2, 0xfe121a80, 0xd5f75502
  .long 0x2ed2c5a1, 0x14191912, 0xaf4085de, 0x729a442e, 0xb54d7e2c, 0xa243dc22, 0x8cbf69ac, 0xdacab25c
  .long 0xc163dccd, 0x41156d38, 0xec82cd73, 0x5760bba6, 0xcc3d507c, 0x2d86901, 0x9067598f, 0xdf54919e
  .long 0x38827f2d, 0xe3a1ecdc, 0xc5f76ff1, 0xb24ba392, 0xbcf78333, 0x7058ae8b, 0xae5db4ef, 0x9aabc140
  .long 0xabde0142, 0x729b80ac, 0x6a62b427, 0x27d6cecd, 0xa5f5e45c, 0xb9ad008d, 0xbfeaefeb, 0x1e076151
  .long 0x44777d2d, 0x7caa7461, 0x3dc1e337, 0x51790444, 0xd0e493e1, 0x8c1ffccc, 0x61a63fe3, 0x9993d8b1
  .long 0xca295972, 0x752d322c, 0xa451ba52, 0xbe382227, 0xc0ff82b3, 0xc1876d88, 0x64a7ebb, 0xd0bb5442
  .long 0x46e79027, 0xa21776bb, 0x29cdf3dd, 0xfcd8e88e, 0x6e9f0331, 0x7e884496, 0xc4e58777, 0x1d742a62
  .long 0xfa91499b, 0xdb6a9662, 0xc594ce1e, 0x445599e7, 0x7b223c4f, 0x7b7a38bb, 0x92f90781, 0x742f4715
  .long 0x90ea7115, 0x29510068, 0xfb39c78b, 0x15c24310, 0x8f3241d5, 0x558f5143, 0x29b34d5e, 0x1161f9ca
  .long 0xa0b92364, 0x1217c843, 0xd8bc9b1c, 0x42fe1ed6, 0xe69aa8f1, 0x5498bd2d, 0xb7b82930, 0x582522a0
  .long 0x7d602e96, 0xb411604d, 0xec518f02, 0xbee2ce43, 0xee1618b, 0x5367f6eb, 0x75732dff, 0x3b25044
  .long 0xe937bd78, 0xd7dbc37b, 0x71aaca1d, 0x8e4a2cc5, 0xd07b2f73, 0x71256fc0, 0x986231cc, 0x7fad707d
  .long 0x2dd5707b, 0x7ac9199f, 0xc1510895, 0x6631eec9, 0x5bc4a99a, 0xdc9cb3d4, 0xce2aeed0, 0x6bb904f4
  .long 0x4a49f646, 0x5ed27e8f, 0xab7c6174, 0xb807ad6d, 0x23fdff77, 0x7d004e7e, 0x1ff812d5, 0x42673d28
  .long 0x222f3f6d, 0xd2104614, 0xda243e2, 0x412c9065, 0xcd3f20ed, 0x4e922f26, 0xba07e7ed, 0x84859d04
  .long 0x55f57ee7, 0x1f70b9a7, 0x1d3f9bef, 0xf5c58cba, 0xdc425e10, 0x53c35866, 0x9e7ed008, 0x5d91481c
  .long 0x487a2124, 0xc35dbb1e, 0x876c6ff4, 0x14d1ba64, 0x192ed6cc, 0x4c3907b8, 0xe9afdab8, 0x47531511
  .long 0x6387bad5, 0x280b81e5, 0xc945e730, 0x6e509d31, 0xd5efdaab, 0x7f961dd0, 0xad6ddb88, 0x156597f4
  .long 0xf59b3185, 0xbe18f67e, 0x7b912602, 0xa9e07c57, 0x7f22479d, 0x248e96bb, 0xde804238, 0x9b0ec8d2
  .long 0x4d53eb5a, 0xdb6091b, 0xdf392793, 0xb46abf76, 0xab23c5c7, 0xbf0aae91, 0x2c87f8b1, 0x92dcd2f5
  .long 0x7a342c26, 0xddf1309e, 0x2bf793c9, 0x27c24f2, 0x41567ccc, 0x6abf3739, 0x74fd30dd, 0x456f31c3
  .long 0x34d811ac, 0xd3d3f3ff, 0x8885ba4, 0xa257ec56, 0xcc77b3fa, 0x33e48672, 0x5c4ad3c, 0x2f9b5edf
  .long 0xdde95214, 0xfe34c91d, 0x6e1a7ee4, 0xd7e94878, 0x4f11f05b, 0xe9cffe26, 0x1ab50b6f, 0x6b60ed41
  .long 0xeb590019, 0xefd2fbcd, 0xc10b8627, 0x95728b59, 0xd05e934b, 0xe7aa3939, 0x4a0c5dc9, 0xe3ce8285
  .long 0xe5715852, 0x52264cc4, 0x2a25a4d3, 0xa365bef, 0x329a0605, 0x2a4043c9, 0xfe3c5f0d, 0xa1c99d2e
  .long 0x804e78c4, 0xb80342ae, 0xccdc0c9e, 0x11396db, 0x49a2709f, 0x1ca6f978, 0xa2917033, 0x91d67da8
  .long 0x34cae6b2, 0xa0a31464, 0x4447d053, 0x1f84b64c, 0x314fd317, 0x1a364185, 0x76196801, 0x7d715e01
  .long 0x77ecfb, 0x5ce804ec, 0x6f01621e, 0xa717da8e, 0x8fe09cd7, 0x67c0814d, 0x4b4c5166, 0x9e6b5d96
  .long 0x9638b068, 0xfb8e16e, 0xc8b8c7f9, 0x464c1ca2, 0x34a1cff0, 0xbdb5db6a, 0x283b6bfb, 0xb315fbe7
  .long 0xe20a4a05, 0xe7979649, 0xa95077f0, 0x3233b47b, 0x1c7a1b26, 0x8cb1d06f, 0xf5a9998c, 0x300ab5a
  .long 0x1009c03d, 0xc22cfe7b, 0x33b2475d, 0xc61fa53e, 0xf910db5c, 0xb355b208, 0xfb5d855e, 0x157f719
  .long 0x7315c9da, 0xeefb3284, 0x54958628, 0xd349caa8, 0x595e85c0, 0x1eb22a02, 0xc365ca28, 0x7bcc8184
  .long 0x6f71bba1, 0x7beb6644, 0xdde6a9c4, 0x8c248f9a, 0x5965cfb5, 0x85f3741, 0x972a5b88, 0x57bf1d70
  .long 0x9238f979, 0xe0d79396, 0xda28dfac, 0x153769ba, 0xa76253c1, 0xb2599f51, 0x4a2ef1c, 0x433c499f
  .long 0xf23a8951, 0xcc2fcf8e, 0x7ddfce39, 0xebef2e8f, 0x2c727e57, 0x2a9d1c00, 0xfabee221, 0x9aefde04
  .long 0xe96ea487, 0xc53969fd, 0x60059739, 0xb56be318, 0xf1243e0d, 0xe53509cf, 0x666e11f5, 0x8698d27f
  .long 0x1923941d, 0xe19a2fb5, 0x7ae53c1a, 0xd7ee9ff5, 0xece1597a, 0x724debc8, 0xa7aebc47, 0x39c83b6b
  .long 0xe0fcc4d7, 0x4beee8ca, 0x1c3880e5, 0x55a46ae7, 0x398a6c09, 0xb65cc26e, 0x6c7c1e13, 0x92f39ff7
  .long 0xc810c115, 0x3d1d8a50, 0x60c45d8b, 0x1dc333c8, 0x33a439c, 0x110b1d03, 0xba02a442, 0x7b1d3b6d
  .long 0x56a4fdd3, 0x2e195008, 0x1c1be6b0, 0xd2747a9e, 0x954b4668, 0xac1d7009, 0x513a6099, 0x784c4e5a
  .long 0xc9f78604, 0x9551b9dd, 0x1106a147, 0x98e298dc, 0x441cdb9e, 0x69cf5486, 0x28d4a0ec, 0x552e22c2
  .long 0xe8d0d8b3, 0xabc4cd22, 0x14e0b6dd, 0x2cc0d30b, 0x47b5f907, 0x9aa527b7, 0x20d1f2fc, 0x1f014656
  .long 0x661b8dd0, 0xb89a7ff2, 0x4ff27fb7, 0xfae8fd23, 0xdd4471b4, 0xf60f6a8c, 0x2694400f, 0xda00bee0
  .long 0x9c0f173, 0xcefa5358, 0xea59eefa, 0x38c77190, 0x5630e8a7, 0x28c88b16, 0xe0d1734d, 0x415a7333
  .long 0x6cf191b1, 0xd80eddff, 0xac6fe12c, 0x19e4ed9b, 0x43fb37e3, 0xa4dc1611, 0xd603ea4d, 0x48549680
  .long 0xa6af87cc, 0x8d7d0c0f, 0x1fed9138, 0x19fdf497, 0x99f316cf, 0xf8dfdcd7, 0xb9b71d77, 0x240d0c6d
  .long 0x6dd7635f, 0x277d943a, 0x7feaa7ed, 0x34539b6d, 0x660b622d, 0x1d7c9638, 0xcbbd8f3a, 0x41f5a0f9
  .long 0x427dc775, 0xb61f1845, 0x242fbd93, 0xbb4f76d5, 0x7e8ad1bc, 0xd40390d6, 0x7b658ae6, 0xd47164ab
  .long 0x68b3d652, 0xb32bb4de, 0x922ae5dd, 0x42f68a40, 0x4fe375df, 0xcf52c838, 0x8c6bfa3a, 0xff971e2c
  .long 0x4032ba15, 0xff07e15c, 0x22d3ae6f, 0x3239da02, 0x46f81ecb, 0x81f51642, 0x35e4ad06, 0xb8a98f75
  .long 0x45087394, 0xe61a17ce, 0x4cbb46e, 0xc1b80861, 0x98cbaba0, 0xe6303a9b, 0x4209296f, 0x3f1cf880
  .long 0x198c72d0, 0x95d84cfb, 0x4fc02edb, 0xde210168, 0x8e3bd6d, 0x1603a0e5, 0x40705b8d, 0xa9a5e07b
  .long 0x21f94f87, 0x236e9a40, 0xbc007a51, 0xac3afbb1, 0x89b7da0b, 0x9a42556, 0xfc72117a, 0xcd8fca20
  .long 0x54587f0b, 0x4b24640c, 0x5ef36749, 0xcfdbbcae, 0xd899ca24, 0x2044f619, 0xa94b4475, 0x9ffb9420
  .long 0x51e792e6, 0xdeb1bf33, 0x36c22d52, 0x67d69e6, 0xf5b260eb, 0x19aad769, 0x82984906, 0x531abe88
  .long 0x18ab87e4, 0x2b69931, 0x42a7fe12, 0x97cef840, 0xce3bc961, 0xa8679030, 0xfb207e99, 0x127b0144
  .long 0x5d0e02e8, 0x62005de, 0xf102b3a6, 0xedde7ef, 0x7c290b9b, 0x30d435a5, 0x1ad1e4c7, 0x7945bad6
  .long 0xeff2e893, 0x621c50f0, 0x8bb33d27, 0x7563ad86, 0xeb20a873, 0x75178a52, 0xe246a1e2, 0xf660dbbe
  .long 0xdcfd9488, 0x463e3fbf, 0xe678e883, 0xb08a99d4, 0x3b597406, 0xac4782dc, 0x5aa29e28, 0xf3631bf
  .long 0x1b95b20, 0xd7a40bec, 0x612753af, 0x1bea596e, 0x8ccc9e90, 0x11696309, 0x3049c1d7, 0xd3ca8da1
  .long 0x8c61a347, 0xf13cd7f6, 0x9ec06083, 0x9c82d172, 0x723cfe35, 0x602e1d15, 0x30f731d1, 0xebe0a00e
  .long 0xb32d34c5, 0x24cdc8af, 0x9319ff6b, 0x326df8cf, 0xbd6b0566, 0x280ffddd, 0x78219764, 0x92794b79
  .long 0xbf104007, 0xcc81456f, 0x56b45245, 0xe1159205, 0x84503d49, 0xee009705, 0x6f5ad83b, 0xd2e4893d
  .long 0x19680661, 0x69067f26, 0x81508e90, 0x1a15e335, 0xc04e6b1d, 0x2017a5, 0x5d3b3b18, 0x1ccc326c
  .long 0x4e68834d, 0xe7e4e555, 0x8b46ddc1, 0xd5aa4403, 0xa57970e2, 0xbfd56138, 0x95cbf37f, 0x3bbe1d7f
  .long 0xee9fa121, 0xa5663c9d, 0x8037fe94, 0x47a0bfac, 0x87f4a025, 0x7815797b, 0x3cd51f3, 0x7f18d6b1
  .long 0x5aa9539a, 0xfb72af30, 0xade1328b, 0x9b491c3c, 0x87b90c36, 0xfc962350, 0xa72998c9, 0x85283b8d
  .long 0xa6b0f7e9, 0x5f26773f, 0xa769fdf0, 0x88ac9de3, 0xdbb22bd5, 0x121309d8, 0x9d954f28, 0x80c72b08
  .long 0x47c4005, 0x348ad0d6, 0x8d6be1ea, 0x7e7e8ae, 0xc598926b, 0x870f511f, 0x1708696d, 0xbb76c6
  .long 0xebf51d91, 0xfa3c3e4e, 0x954fa730, 0x1bfb8fe2, 0x8b8e10b6, 0x2db6396d, 0xc5f9c0f2, 0xd19ef17e
  .long 0x653ffa5b, 0x7b09a3ae, 0x7661abcb, 0x6d19fc46, 0xd28ca09d, 0x637954bf, 0xd5b52c4f, 0xc521fe07
  .long 0xb5e876cf, 0x280942c, 0x15ecde07, 0xa12e2a4b, 0xe8b0cf59, 0x624b08f0, 0xcf96fc5d, 0xd8ba6502
  .long 0xf1e98269, 0x600f729f, 0xd38e6e97, 0xfe06bd26, 0x730f3911, 0x12242d74, 0x69ae1e44, 0xbd4ce9f0
  .long 0x5a82ed5d, 0xeb557593, 0xedcbc0e7, 0xb0f84452, 0x23a27f69, 0x15c893a6, 0xe7b09f9f, 0x2c992d29
  .long 0xc503c625, 0xa1702040, 0x3eae236b, 0xb949245a, 0x15cd0c58, 0x3e0a0f1e, 0x164e9bca, 0x538279be
  .long 0xf8121a81, 0x34c25148, 0xc5207671, 0x320b9a83, 0x7eae18c2, 0x9d0943b7, 0x24e98c93, 0x97c3ee75
  .long 0xcce3401c, 0x4ae9e534, 0xc67bd55b, 0x100ceded, 0x8160088e, 0xdf50866d, 0xf3fc7a0a, 0x4837f563
  .long 0x9f9f916e, 0x472d8ad, 0x9ced6e49, 0x6e5f8dc2, 0xfd4190f1, 0xda17a94c, 0xd68dd428, 0x923b42e3
  .long 0xfee05a0a, 0x4514b11a, 0xb968aae4, 0xdd3fa5b, 0x752b3423, 0xcdf2943d, 0x3b4cac90, 0x6d33a76e
  .long 0xe799291c, 0xe7d8a48a, 0x3d4bc575, 0x4dcdf994, 0xc0529568, 0xb031856, 0x97e52399, 0x92e7b4d2
  .long 0xa7c00ff, 0x59fe50d7, 0x46e47b3, 0x747b5998, 0x34109725, 0xa39b0a64, 0x9f918aa5, 0xb1d6fc5a
  .long 0x5d58a4e3, 0x6715ddbe, 0x778a487f, 0xdda97dfb, 0x715bc510, 0xb52c2449, 0xbc959e7c, 0xea404c8
  .long 0x2b5b71cc, 0x76c6e892, 0x753a991b, 0xe35fd99a, 0x4f80c4b2, 0xe71bc012, 0x2157bed3, 0x17df7c90
  .long 0x5a9696c9, 0xb9d0df68, 0xcf836b35, 0x18e9d024, 0x211bad22, 0x2b3ebc32, 0x532f9d7c, 0xd2ce3902
  .long 0x144c05b0, 0x84cf3c4a, 0x53bb1a99, 0xf072c0d9, 0xe4782298, 0x440262c8, 0x49b1b74, 0x56728e5b
  .long 0xc8e2b010, 0x9a1d293a, 0x803c5342, 0x1de1e398, 0x4443134a, 0x81d38bfe, 0x92c418c2, 0xdcd02070
  .long 0x4dd9125f, 0x707ebba3, 0x593e7e87, 0x3201d166, 0xefb0e213, 0x517fd832, 0x2ad1c265, 0x6b73aa89
  .long 0x7b4d5935, 0xf669006c, 0x9e416c83, 0x5d7be3e, 0xb2a4fba7, 0xcd0d220b, 0x5916e2da, 0x8b72e3f9
  .long 0xdb2ef486, 0xb1430d92, 0x677e9ca9, 0x68131232, 0x8798b9a1, 0xb4046cdb, 0x441b4931, 0xb8bebc64
  .long 0xea39764e, 0xc84c878a, 0xdadb28a1, 0xd2c19e98, 0xa6773b28, 0xed446b3c, 0x6238d546, 0x25d06bb7
  .long 0x6035bfd, 0x937e4e36, 0x5d6bc98a, 0x4c9b3561, 0x4e1ccb16, 0x2bf4dd1, 0x96c94ac7, 0xe805eaf9
  .long 0xe4e7b42c, 0x1c9020b2, 0x4dcf8e5e, 0xd7f72d20, 0x5dcd7a70, 0x3e96c18f, 0x2bfc0a29, 0x4d506ca0
  .long 0x6d2565f1, 0x51866e0d, 0x5cbd1cb0, 0xc92cb8c2, 0x4f869717, 0xd3787684, 0xba86f80, 0xe982dd83
  .long 0x7f53405f, 0x221fb2, 0x6e7353df, 0x4e6b21a, 0xb812309a, 0x725bd558, 0x5cc11c42, 0x8e9afa60
  .long 0x6a8911cf, 0xc5337f18, 0x53e4edf1, 0xb7a6a656, 0x7bd13da0, 0xd8b407fa, 0xd21748b7, 0x816ecf7b
  .long 0xbea549b8, 0xce91d3bc, 0x1d77c805, 0xc3cba44d, 0x72e7035a, 0xef15b250, 0x91d2d5c, 0x6cbabbbf
  .long 0x420a54e0, 0x3fa4cb2a, 0x4250c00e, 0x103d9bfb, 0x41991e1b, 0x60813b80, 0xcda99688, 0x74584622
  .long 0xda10175e, 0xa95d8940, 0xacfa5146, 0xb73609e1, 0x568c53c7, 0xeaca7a4d, 0xd52d6983, 0xe73fc465
  .long 0xa2ddba47, 0x77ea95ed, 0x4e43aac0, 0x3be1aa91, 0xad5c460a, 0x7f312829, 0x33a8fb6c, 0xedf276c5
  .long 0x6baeae62, 0x242eae15, 0x9d3a8f87, 0xd44457ce, 0xe99494bb, 0x254296b7, 0xb11097ef, 0xe403de55
  .long 0xecb291e7, 0xaec465b8, 0x90e624e7, 0xf3589b76, 0x84246757, 0xdd483169, 0x501c6e9e, 0x573f44e9
  .long 0xc23782b3, 0xf16e68f1, 0x1e732907, 0xd3345db, 0x9b6e08fa, 0x1016fabe, 0xf04ac4c0, 0xf7a103b
  .long 0xb693bb1c, 0xcf0febe8, 0x67a0f54a, 0x2c859c86, 0xc18909e9, 0x4d2d437e, 0x24d44194, 0xa26009b7
  .long 0x4b431ddb, 0x78ce2105, 0x318459c0, 0xb83a345a, 0xbb143f5f, 0x9dcbb1fb, 0x4531e6da, 0x515bde5e
  .long 0xf3a37bec, 0x5588ba26, 0x55adfe14, 0xf33e80e9, 0x20df8979, 0x38bd35c3, 0x5dc1adbc, 0x5532a734
  .long 0x96cc7184, 0xc6e34d6e, 0xc96a69d1, 0x987480b7, 0x4577fe3b, 0xb7ce6827, 0x308511d9, 0x9dfe65c5
  .long 0x88defc6c, 0xfa80d9e5, 0x8295efc5, 0x97ba3d38, 0x284155f6, 0xc9837e19, 0xa3e1536c, 0xd0ab245b
  .long 0x4e93bc74, 0xed3807be, 0x67e71068, 0x9a7d6bc2, 0x3e659e56, 0x37b89cb4, 0x8505c551, 0x8b81cd4e
  .long 0x5c35c88a, 0x45ebface, 0x6107bd36, 0x15ee8b9f, 0xae833501, 0x655320dc, 0xb4c8c1b0, 0x2f74f20a
  .long 0x1e41dabb, 0x645f2e8f, 0xaceafdc4, 0x206570d7, 0x7afcc4c3, 0x6ffb22fd, 0x7e6bd979, 0xfb50f62d
  .long 0x72a3be16, 0x50203ea2, 0xac5c4564, 0x6a613a41, 0xfa446d1f, 0x1bec9147, 0x52877807, 0x99ef2975
  .long 0xf6255d63, 0xed57745e, 0x16b04a53, 0xf01c6c84, 0xc0eaf94e, 0xc7225840, 0x1c838f75, 0xe1b448db
  .long 0x683e158, 0x23e1d328, 0x7ff91f9b, 0x6d60685c, 0x6dfa4cba, 0x4036ec50, 0x3d01dd27, 0x9e6484f3
  .long 0xf54b992c, 0xb3e56fc3, 0xea250cb0, 0xb102d48f, 0xaeda89c5, 0x78fbbf21, 0xabd21a0d, 0x798c63b2
  .long 0xdd9d11d0, 0xd5132bb, 0x79e49ec9, 0x77e4adc7, 0x98727ff4, 0xc8a0b070, 0x9008720a, 0xb4972774
  .long 0x3cb5f040, 0xf1711d98, 0x950cb0cc, 0xfa66dbf0, 0xfa6915f6, 0x82fe452, 0x13f84204, 0x9d8223aa
  .long 0x46de1679, 0xc91d7476, 0x82536e8b, 0xfaddc974, 0xf38e76fb, 0x6ec244fe, 0x1cd0a97a, 0x88c95e15
  .long 0xa67957b5, 0x42e39d90, 0x325a21e2, 0xa7237564, 0xac37c017, 0x7097621e, 0xbfc143bf, 0x2e4d3ebb
  .long 0x747f9ea9, 0xfea058a2, 0x5082fda2, 0x497766fe, 0xb71526ce, 0xb65bcd68, 0xe707788e, 0x3496985e
  .long 0xfa3550f3, 0xd708101, 0x428dde6d, 0xc6e3f4b3, 0x6049f919, 0x8ce81b90, 0x1af6537e, 0xa1fc0661
  .long 0x7bf1c0bf, 0xf18422bc, 0xd1a74b58, 0x9402d5d2, 0xc133fc42, 0xad4158b7, 0x56c7e18b, 0xe1ccb4d5
  .long 0xd202d14d, 0x1a7af22d, 0x3e39889a, 0x8a02a0c1, 0x961170ce, 0x405d21b4, 0xe182b328, 0xb195679e
  .long 0xfdb2c452, 0xedb5eb47, 0xe42e9202, 0xff2feea2, 0x9afda69b, 0x33c6ab3e, 0xbde0249b, 0xc5a1343b
  .long 0x9c669b48, 0x2e4b804e, 0x26ad6d56, 0xfb53f37b, 0xc90885ae, 0x9800d7f1, 0x6da097fd, 0x7f3d3ccb
  .long 0xf044375e, 0x6844cd1, 0xc1c5a70b, 0x714eab7d, 0xa6cf5b39, 0xd5d577dc, 0x8288c59d, 0x3be1c79b
  .long 0x62b8eb50, 0x1cbda9da, 0xcb2b3cca, 0x58025a47, 0x974c3eae, 0x61b4045f, 0xdf4a3786, 0x7326925
  .long 0xd15a295a, 0x2b31533, 0x6f6c3f08, 0x619601cc, 0x7c69fac3, 0xc5c2065b, 0xd2656f76, 0xae3047ca
  .long 0x6d5c7d33, 0xb5ddb5ac, 0x59d87ca0, 0x1edc1f73, 0x77bf028e, 0x130fafc4, 0x81e1add2, 0xb5c7cc08
  .long 0x46a8b96e, 0xb8e35a6a, 0xc263cf19, 0xada26b71, 0x55de10ab, 0xdc7b98cf, 0x97a3d54c, 0x4896ab41
  .long 0xe0f8aea, 0x4c5800ca, 0x5a691d77, 0x74ded6f4, 0xb17d4310, 0x2694f1ad, 0x95ba7a21, 0xb92db6d1
  .long 0x9336651, 0x22d3bca7, 0xfba4e9b1, 0x1c4e9034, 0xe6d8528b, 0xfc133d8e, 0x1a4671d9, 0x7b0e889
  .long 0x979a9e7b, 0x2249fec4, 0x88166c73, 0xe821ead8, 0x616ff6a4, 0xd45dd0f6, 0xc71619c0, 0x31599df7
  .long 0x1b9465ac, 0x92168ffb, 0x75ac1b1c, 0x566307eb, 0xfa766eeb, 0xb25a4457, 0x6b6e101b, 0x982c58bc
  .long 0x8c905980, 0xd90142d6, 0xb6dbe24c, 0xc816e5c5, 0xe288608a, 0xdbacadc5, 0xb5e8f5a1, 0x6de72370
  .long 0xed662272, 0xb9f15186, 0x17111cbe, 0x751f4f90, 0x40c79d39, 0x6f0982ef, 0xa7d65e2b, 0x8558ea5a
  .long 0x473da313, 0xfd72d8e3, 0x6880da85, 0x82823609, 0x1e325129, 0xbe045367, 0xc5cb192, 0x7b5a0c4b
  .long 0x44e439f6, 0xc24d3980, 0x9f93c01c, 0x4a82eab3, 0x65f23e39, 0x5bf36ae2, 0x4e1a2d23, 0x89a382e2
  .long 0xc3944fff, 0x71c13294, 0xc8f90ae8, 0xb59667a, 0xf71a6c9a, 0x7ccdff6e, 0x32e79ff3, 0x91755da6
  .long 0x5d5d0582, 0x72ca73de, 0xbba68dc1, 0x91b28ee3, 0xdad7bddb, 0x2d062c1f, 0x4d0a4869, 0x4fb0e201
  .long 0xd272b15a, 0xff68d50, 0x3e298c2a, 0xe1b3c02f, 0x18f06398, 0x87c3b0ec, 0xad512f5b, 0xa1b3dab5
  .long 0x19141def, 0xfb739278, 0xf0bf950, 0x2c273023, 0x6e964b47, 0xb78fa5e1, 0xa95a1508, 0x17e66faf
  .long 0xef3e1801, 0xe889aa52, 0xdc02e194, 0x7f4d3a2a, 0xdb7f67a5, 0x7fad7c32, 0x167bb2b9, 0x202e696e
  .long 0x9509a74e, 0x232dfe39, 0x27c75aab, 0xebd51c62, 0x59322c3b, 0xf4540577, 0xa2785f59, 0xcf7d0bcb
  .long 0xff545313, 0xf40d27a2, 0x6d91c775, 0x77df891f, 0x33defec5, 0xf7913372, 0x3337e2f8, 0x458b2771
  .long 0x83040d66, 0xfecd62a6, 0x482f3a2b, 0xc4143ddc, 0x977e0eaa, 0xaf61623d, 0xe88d6096, 0x1ae27b52
  .long 0x5271fb9e, 0xac11844c, 0x1e5481e0, 0x8d9e6ee2, 0x16d2fca6, 0xdee67c82, 0x92c6e0bb, 0x5834d793
  .long 0x1bad7850, 0x501fa03b, 0xe6a5d278, 0x2d02e4c6, 0x4b703093, 0x249a5ee5, 0xfc5fb7bb, 0x3a86579b
  .long 0xce9c880a, 0xe1a7e9f3, 0xe29a0157, 0x8d6bfe3f, 0xc7d9c860, 0x7c5eaeae, 0xb6ac7c70, 0x99f9eb78
  .long 0x79851a07, 0x948d1b88, 0xaf2b31b3, 0xe6120d4, 0xd50f0e89, 0xcc49e8c6, 0x6c09ae21, 0x912f46f
  .long 0xdd2f3cb5, 0xf5ef4cc1, 0x661be81, 0x975ffb25, 0x2367da15, 0xd754498f, 0xb67126fe, 0x24098208
  .long 0x370a99de, 0x718bc973, 0x19040434, 0x3286b559, 0xad9b0374, 0xe3cb0aa2, 0x4e14bf4, 0x870014a0
  .long 0x2d4a5876, 0x4fc961f8, 0xd6e4c374, 0x519060ce, 0xd748e87b, 0xd09767a5, 0x9914713e, 0x3b08f41c
  .long 0x2340e7c7, 0x2277aa61, 0x5e52d91b, 0xe0cb3600, 0x57a13ef, 0x21b3ae5f, 0x5fb7fc56, 0x71e6210
  .long 0x4f6c93f3, 0x1054e960, 0xb41957c0, 0xcbf5c8dc, 0x1ada8aa2, 0xcedd86c7, 0x4ab58829, 0x7713c135
  .long 0x9a6793bf, 0x861e70a8, 0x4cb85cf0, 0x826a046c, 0xae2462a3, 0x6e487e90, 0xc2ab4372, 0x92b13d41
  .long 0xf2100227, 0xca7b8504, 0xf7a75ef8, 0x2f37b10a, 0xfc125d01, 0x16e7f9d7, 0xae17badf, 0x30f05c5f
  .long 0x239e04bd, 0xa5c6f45e, 0x19161fa0, 0x9eac0dcf, 0x63aa9be1, 0xabe95d06, 0x1b666da4, 0xc9c5bd08
  .long 0x5654c742, 0xd52b8956, 0x923321c8, 0x8c649ea, 0xafca18d3, 0xfb07deda, 0x34b2fbdb, 0x3b9b8ce
  .long 0x4c7eaa97, 0x7e6f2e96, 0xb3718ff0, 0xa1a1ee28, 0x7ddbb058, 0xfcc075b5, 0x8dd4a4a1, 0xacede336
  .long 0x625e68ef, 0xa7d1b970, 0x746ab5e7, 0xe03c1246, 0x1f3e0d44, 0xfc2aedd5, 0xfcde65a6, 0x5c91ca25
  .long 0xba16c379, 0xa74e483b, 0x7df3c413, 0x3f60ddb2, 0x59c36c94, 0xad7d96c8, 0xa382337, 0x9506e7df
  .long 0x740317d5, 0x6aa5e23f, 0xfc19aa3, 0x4ec84027, 0xd0110d4e, 0xe4495948, 0xbd677589, 0x8dd61706
  .long 0x2d0b2e80, 0x29954d7b, 0xaabec110, 0x4e8231d1, 0xbee79c71, 0x576537a4, 0xc593228a, 0x55c72bc7
  .long 0x6cd6006a, 0x922fd591, 0x82b30ffa, 0xd363ef5c, 0xcc72fa6f, 0x5d92a33e, 0xc638b1ed, 0x9e6d79c3
  .long 0xf594576f, 0xea648a8d, 0xa0350c38, 0x4d8fc62d, 0x44fd95f6, 0xaa9bb280, 0x859e9d5e, 0x14470709
  .long 0x8367a7ce, 0xc4607d54, 0x7f004cf1, 0xc44b8894, 0xfd637d9b, 0xaea954a3, 0x3bb6c361, 0x5edc7505
  .long 0x3cd8f9e3, 0xe7fe50ac, 0x7f6d5faa, 0xbcefba1b, 0x8971651d, 0x6ce0b15a, 0x5be4bb9c, 0x7422a622
  .long 0x57762255, 0x708755ab, 0x1255fab9, 0xf23989e5, 0xec485cf2, 0x925cba45, 0x628a4b90, 0x7d56ede2
  .long 0x7406ab35, 0x73ceee99, 0x40c406de, 0x4dee2096, 0x40adbd5, 0xed1d1c98, 0xe416fd0b, 0x810417cc
  .long 0xeafb9364, 0x5d3908b6, 0xbae29178, 0x8886d1b4, 0x8565caa6, 0xd5423078, 0x6a69e401, 0x3b8333d4
  .long 0x89cf6d8e, 0xa37cbba7, 0xce2310da, 0x42452f3f, 0xbe5cd5e1, 0xe7c8a5cc, 0x3387b922, 0x939a0dc9
  .long 0x9cf59bc9, 0x497994e3, 0xe9bca5f8, 0x1fecc80e, 0x1c8e2984, 0x770c262b, 0xf1c822b6, 0x9390104c
  .long 0x4d839d4a, 0xd08ca6a7, 0x25dba1c2, 0x7cef7916, 0x792b2d30, 0x59de8a3e, 0x2e283c04, 0x20888246
  .long 0xe96d5caa, 0x40647efa, 0x877b05c1, 0xe2ffaaf4, 0xde4a3be6, 0xae148cb6, 0xf2fc2618, 0x6c16eb90
  .long 0x3b20de78, 0x875009c6, 0xc77bb915, 0xa7bd20c4, 0xcf62da6e, 0x24d0862f, 0x2a30588a, 0x10ac9428
  .long 0x5821572e, 0x5392db51, 0x87f41a1f, 0x85a5a945, 0x2831a61a, 0xc2452633, 0xf9253bba, 0x72ffa1e2
  .long 0xab4f9da, 0x979ac7fa, 0x3ac23fa9, 0xd9f559ab, 0x9fa88b8c, 0x2c1f1601, 0xf773b58a, 0x29efb33b
  .long 0x13fadb44, 0xbe19e24a, 0x7e3fa718, 0x11c5a1d6, 0xb00ff85c, 0x7d3d2139, 0x6895d7e5, 0x7b7ae832
  .long 0xc58920cb, 0x7bf5bec9, 0xc140976f, 0xaa328b4a, 0xae69f561, 0x8a34ecf9, 0x306dbee9, 0x75cc152c
  .long 0xe8dedebc, 0xc7ede7e4, 0xd7e05122, 0xfaed24d0, 0x32c2e200, 0x62af5569, 0x493e8a7c, 0xec5f0e8a
  .long 0xa135ffd6, 0x49fd32d6, 0x65bcaafc, 0x6a15e306, 0x39eb4a49, 0x491d170a, 0xf32324c0, 0xc65b24fd
  .long 0xe11a4708, 0x3cabc7bc, 0x1a5e68da, 0xf55ee239, 0x78efde24, 0x545f8ff1, 0xca84b9c5, 0x8e3189d5
  .long 0xa833872a, 0xa23ae593, 0xcc9162e7, 0xf261bafb, 0xc442c8b0, 0x2d879b49, 0x97cea5d2, 0xb0154061
  .long 0x30bfec02, 0x88019a08, 0xfbaaaf73, 0x21416f22, 0xe2b488b0, 0x2ad472d0, 0xc59c81be, 0xb9bfe8f
  .long 0xf00df579, 0x48df2a49, 0xc0ef9211, 0x8ae6544f, 0xaef0868, 0xfba80248, 0xf07ca542, 0x43de2063
  .long 0x9c481aa1, 0x40a9a65c, 0x62cd799f, 0x7904651, 0xc8f3ec56, 0x3cd4e03f, 0x9c3abd25, 0x862e069
  .long 0xe1c9c1cb, 0xed68e45b, 0x5f222338, 0xdc407609, 0x1c39c2b0, 0xdadc9d5c, 0xaf469dfe, 0x3b00acff
  .long 0x2d49e2c5, 0x7a89355f, 0xb862b33a, 0xaeb483e0, 0x7cc48284, 0x393b17b7, 0x2f8ecd93, 0x4a6cc329
  .long 0x4f52741f, 0x47f74c7e, 0xd4ff9b43, 0x563a9943, 0xc8f7bd6, 0x17c3a0ee, 0xa5f2b36e, 0x277db281
  .long 0x51eec321, 0xe33ae938, 0xa727d1f6, 0x16358aa1, 0xa5962ae3, 0xbcf723bc, 0x26d01090, 0xcb8a7945
  .long 0x38ea832b, 0x1b5e01e2, 0xf0b3dc5f, 0xd1bf9d9d, 0x850cc2dd, 0xe64c9be, 0x40205379, 0xefc8d16
  .long 0xdc547013, 0x87aed514, 0x361883fb, 0xb0d36b65, 0xce877514, 0x684b089f, 0x29ca14d, 0xfbaa1556
  .long 0xb18c058c, 0x551fe71, 0x774708c8, 0x73d27c85, 0x64771023, 0x6f5d25e3, 0x230b15f3, 0x484d008
  .long 0x53183b1d, 0x6ea1e5cd, 0x61158a30, 0x3d287a46, 0xcfcc7188, 0xbce3e30c, 0xca23a0f1, 0xa516b681
  .long 0x4cd58e0f, 0xba5a5a19, 0x3a524dba, 0x1dba6b50, 0x3f5561da, 0xa93a5a33, 0xe0c44253, 0xee2503ec
  .long 0x4853bb40, 0x949a966e, 0x2587c3e5, 0x51d8c6c3, 0x9a1fbb06, 0x38d3d2cd, 0xaaaf9855, 0xbb18003a
  .long 0xfa4155a9, 0x8c12d8c, 0xb54700b, 0x855212e7, 0x2b6115ba, 0x6513eba7, 0x8bff27f4, 0x544d470c
  .long 0x10c22be1, 0xe0f566a5, 0xd380bc6c, 0x755da5ac, 0xeaf168d2, 0xbf391069, 0xbb9591a5, 0xfc0d3c4b
  .long 0x667b3b9b, 0x61743118, 0x3d4c71b0, 0xba87ba7a, 0x7d76fcd7, 0x35394366, 0x85f5d3bd, 0xdae2fb08
  .long 0x3fff6b43, 0xa1cb616e, 0xcd4d1ff3, 0x3fe17d8f, 0xa3e27f2e, 0x7d876749, 0x9bd66f92, 0xa8ca6ce8
  .long 0xccd3750, 0x5f6c9cad, 0xb5927ca3, 0x6557c769, 0x475d411c, 0xa5e821b2, 0x89a644e9, 0x436379ac
  .long 0x7a332db8, 0x9a903d08, 0x219acd28, 0x5ff101a9, 0xfe1a1e5d, 0x13247ea7, 0xae6eaaf9, 0xf3edfae
  .long 0xc1d4dbdd, 0xe412373, 0x566b541f, 0x1c73ed47, 0x692f6b8f, 0x310cece8, 0x8c3bf827, 0x6b9a6df7
  .long 0xa7419756, 0x116dba8e, 0xcc16814d, 0xe2928730, 0xdfaf00c5, 0x8c117816, 0x59d2f5df, 0xfd58a3e2
  .long 0xfbd3025c, 0x3908954d, 0xb879b9ee, 0x2ae1820f, 0x216fcdf4, 0x1f7882b6, 0x16083ee8, 0x52143e25
  .long 0x77a5250d, 0x1b139066, 0x2c75fd9d, 0x800f455a, 0x55e4cc8f, 0x36ebaf19, 0xdf862cda, 0xe11fe20a
  .long 0xf9b35ee2, 0xdad215f4, 0x36184cf0, 0x63a83c1e, 0x2b0efc10, 0xf50d461a, 0x38f2cf70, 0xbe68959b
  .long 0x5e4f2b5a, 0x16c1e052, 0x1dd6ea55, 0x127eaa84, 0xe5fc5fdc, 0x925c4739, 0xfe2828c7, 0xb4debf81
  .long 0x4f632597, 0x9d6d03f5, 0xbb671239, 0x5ddafd4a, 0xfe0a671c, 0x51567b67, 0x2a0d8aea, 0x2bfefd08
  .long 0x3c291b0, 0xb91a63ea, 0x551ad89a, 0x857696fd, 0xba2b57e7, 0x14cf709a, 0xebc2caf1, 0x81f84c24
  .long 0xc7565da8, 0x28ad6dcf, 0xc4192e24, 0x5e9e708a, 0xb623c5f9, 0x706fad34, 0x6379c3d1, 0x921bf808
  .long 0x4dd9439, 0xf1466992, 0xe2d64fba, 0x6e3588ae, 0xc224e1a0, 0x624c28f, 0x25c3f31b, 0x39aa9bab
  .long 0x85a4bf79, 0xdcc729b4, 0x9b4cd947, 0xbeaddd4f, 0x863aba9f, 0x49717403, 0xbbd717b6, 0xa523a936
  .long 0xbfa946bb, 0x6a62964d, 0xa691f1c8, 0x420b0907, 0x9125811c, 0x567d717d, 0x4afaba8, 0x405a66fd
  .long 0x37fb25ac, 0x13b4e0f8, 0x46f72faf, 0x2a0bf56b, 0x32e7b8c5, 0x9115a3b3, 0xd71b024b, 0x82f17479
  .long 0xfe4d3070, 0x90d1e3a4, 0xfe7bf998, 0xb246dd4, 0x306c107c, 0xbee35735, 0xcc4cf826, 0x1bd0f233
  .long 0x201b3545, 0x9f6cb4da, 0x4cd4adf, 0x260165c9, 0xb95213b3, 0xcb45c137, 0x18ed66ae, 0xf8ee559b
  .long 0x643db860, 0x19021e00, 0x85612680, 0x27ad81a9, 0x8ca9d59f, 0x351b25b7, 0x5d7873fa, 0x695a97ff
  .long 0xa195cd4, 0x43abef85, 0xa16b094b, 0xbdee7ff2, 0x885fa937, 0xf7a7f09c, 0x675306b5, 0x985778dc
  .long 0xe4ba996b, 0x650ffb30, 0xd627b5d9, 0x4633224b, 0x4f3d59f5, 0x3fd9e2d4, 0xc6301fee, 0x3f0d573c
  .long 0x8d7d2f3e, 0x891830b3, 0xae94ee4a, 0xd20dfa0b, 0xee6a9dd6, 0x2c65872b, 0x3ba9ae0, 0xc343aac9
  .long 0x5cd60292, 0x6b639b08, 0xbdb53780, 0xacbc34b7, 0xa1a7cf89, 0x27d569b8, 0xc3766a0f, 0xc67cbd19
  .long 0x36e76224, 0x32ec44d7, 0x93d39fd2, 0x1edbe758, 0xc3174f6c, 0xa303999b, 0x78ef278a, 0xb9ab8816
  .long 0xb76d80af, 0x393532e2, 0xea42cbc4, 0x29c366ad, 0x44aa64ee, 0x3d3aaf69, 0x1b1d39bd, 0x6baa8e8c
  .long 0xf43f84ee, 0x501ec0b5, 0x372e1dc1, 0xd9a22463, 0x16b0c025, 0x2bb04430, 0xb7d67fa1, 0x6ed86c6
  .long 0x113414c0, 0x5abc13d4, 0x1cc635b3, 0x1197dbe8, 0xb5aba6fe, 0xbc723054, 0xd99764ca, 0xdd6f9c0d
  .long 0x118a8f88, 0x71a7e29c, 0x9247550c, 0x606f9523, 0xad790418, 0xaeb87dab, 0x2aba3c2, 0x2547428
  .long 0x1b67d5a1, 0x85bd9d67, 0x369a0c89, 0xa9c78167, 0xa62c2c8c, 0x649c14d, 0x4b01cd61, 0xc1adb718
  .long 0x9aa64e6e, 0x77e8d621, 0x303e6b77, 0x3f06cd84, 0x18b19904, 0x8a30f15d, 0x499ac86, 0x8f0d946d
  .long 0x4f33a8d8, 0xb18bb2d, 0xe8f5328, 0xa2f6e432, 0xb0256828, 0x11662129, 0xcf27d61a, 0x3cd987c8
  .long 0x3bbf3101, 0x1c3c8537, 0x7f68f5bd, 0x536d1905, 0xf35c9d2b, 0xfb3534ac, 0xb94d654c, 0x3931a6c2
  .long 0xe800759c, 0x6bbf5e17, 0xb9cefe51, 0x1e46e39b, 0xa8cca42f, 0x9f517fbb, 0x3b5101a1, 0xaed6c19b
  .long 0xd6a81dae, 0xa7079e89, 0x65f1f763, 0x9b0b0828, 0xecc27ff2, 0x2b20fc72, 0x15cca492, 0xca5120d3
  .long 0xf8cb4d6, 0x9b77f9e6, 0x6c946093, 0x4f4dc76b, 0x3d8fb92a, 0x392e42f3, 0xf22fe173, 0x4275be90
  .long 0xd6070734, 0xadbc9cb5, 0xafc854e6, 0x873215fb, 0xc2f094a, 0xbf858f3e, 0xedad0a40, 0x937b9414
  .long 0xfbe3b819, 0x293cbeb6, 0x44147274, 0xa97529b0, 0x19a76226, 0x66b3bd1a, 0x59a5eeda, 0xcea3221f
  .long 0x1a1a83c7, 0xcf95edd8, 0x97593f8f, 0xe3111d0b, 0x37c9da8a, 0x98acd377, 0xad336e16, 0x8408b000
  .long 0x16932475, 0x993ed826, 0x5a2664e8, 0x950e7a93, 0xdd02defa, 0x7175bde3, 0x4e0c83e, 0xc2310f22
  .long 0x49952557, 0x9244fa47, 0x223bcccc, 0x9ecb8b89, 0xbbeff594, 0x8ff9bbea, 0xad114b70, 0x683531c3
  .long 0x1cfb618f, 0x74c82512, 0x8bd91573, 0xebf0725a, 0x45b1c1d0, 0xfb77684b, 0x959d25d6, 0x477a993b
  .long 0x4055f8bc, 0xf9c98366, 0xfc7b06f5, 0x7293b731, 0x4320b669, 0xa519f781, 0x8db81d42, 0xe9cd6659
  .long 0x451aabf0, 0x919431e4, 0x34875d6c, 0x95b2829b, 0xeb95b4e4, 0xfc9c8162, 0x6903266a, 0x431dffed
  .long 0xde2d488f, 0xfe5422b4, 0xb61d6ac3, 0x9a6d6790, 0xb6d4cad3, 0x9bc2b8ca, 0x4834a4c6, 0xc6f4cce2
  .long 0xdeb0d08c, 0x856a8fa1, 0x8428d2de, 0x80edbfe1, 0x4fcdeb9a, 0xf90dfb75, 0xeecbd0a, 0xcf478f23
  .long 0x8a3c30e4, 0xb083000, 0x7919f1f0, 0x908644e4, 0x1c36805e, 0xd3bc990a, 0xad9db893, 0xe911213c
  .long 0xd44a52c3, 0x4a16a84b, 0x313f027, 0xbef8b432, 0x308fb912, 0x360132f2, 0x67ee2482, 0xb160327a
  .long 0x4874f6d6, 0xcd4224a0, 0x9e171fbd, 0x68cedd8, 0xab08f247, 0xb03532a6, 0xacf3be53, 0x207442d4
  .long 0x1df074dd, 0x315275c9, 0xaff1caad, 0x189056ce, 0x9d97e0af, 0xf0740049, 0xfc314258, 0x900983ce
  .long 0xf2914b6d, 0xdfe12f50, 0x3ff83165, 0x6a05af91, 0xdd52f343, 0x3d45b907, 0xafc9e7a, 0x8b3233a7
  .long 0xa87f2280, 0x1aad5732, 0xfb622174, 0x6bc5c9b, 0x3f9bdc94, 0xd0211079, 0x1f408826, 0xc1cc2e6c
  .long 0xabd9d8ad, 0x6ac57e01, 0xb68df3d, 0xbdc95ed7, 0x2a78a389, 0x9f42fdb2, 0xb4741a8e, 0x89b398a8
  .long 0x2288ab4d, 0xfbe6e1d0, 0xe5389ae8, 0xeac99a07, 0x3c8c6c98, 0x76efb630, 0x1caa2bd5, 0x97f6495b
  .long 0x1f26a57a, 0x753cab99, 0xd1365fa4, 0xd6d5bd63, 0xcd9f6f96, 0x98417fce, 0xcf1c1bd3, 0xd373d7e2
  .long 0x632cd25a, 0x881047e, 0x59aa7b1c, 0x256eade0, 0xafc205ab, 0x169097d1, 0x3bdf97dd, 0xdd157590
  .long 0x82c4f682, 0x847658cf, 0xdff8e612, 0x85bb0e8d, 0x7cb456f6, 0x61bc469e, 0x363203fa, 0x212de475
  .long 0x7bd62b54, 0x700e81d1, 0x318b8bce, 0xb29fcfda, 0x22e6ac0a, 0xf1e04c1c, 0x72e8c1d2, 0x37bbab5e
  .long 0xe9a3df99, 0x80921819, 0xd8fb0594, 0x5a3440d7, 0xa7ebb248, 0x85f35669, 0x3de47b2d, 0x9f71e44b
  .long 0xe0621e7d, 0x936ef473, 0x8a5e9be3, 0xa8333e1a, 0x2835ed2a, 0x7f6ee0c1, 0x79308f28, 0x7e6cec86
  .long 0xb850d915, 0x3faaa28, 0xe3466c4c, 0x5c825544, 0xecdea39, 0x5282bc4f, 0xed3a42a8, 0xee9af00b
  .long 0xd12a4337, 0x27e83b77, 0x7b44ab39, 0xc766ebd6, 0x57bfe4da, 0x8adbda26, 0x65251435, 0x80a2544f
  .long 0xb48190d6, 0x6bbaf436, 0x20d73ee5, 0xd3c7ec16, 0x3ed31e27, 0x29e15ef6, 0x946c0a1d, 0x810ab39e
  .long 0xdfc609ed, 0xe888c9ef, 0x55003cf1, 0xe3aa07c7, 0xbac86e56, 0xa24d171f, 0x1c5f650e, 0x52f3e015
  .long 0x7bf65dae, 0xbd72c1d9, 0x43979692, 0x64834f4c, 0x21d29cb7, 0xd8c10e8b, 0x7d52c013, 0xc0d2995
  .long 0x657ea90d, 0x79020fbb, 0x3d367cd8, 0x6f1f3550, 0xe78ee889, 0x534fbf39, 0xbcd82a52, 0x812f49e9
  .long 0xec484fbb, 0xe0956585, 0x2beb9f27, 0x1842c32a, 0xbe613b19, 0x9cb9e5b9, 0x20cda8dd, 0x14c45de5
  .long 0xa7456b35, 0xe47f2013, 0xff8d3fbb, 0x7f849685, 0xfbabab29, 0x857ed065, 0x92e046bd, 0x1c6247b1
  .long 0xc5cf86fc, 0x4e32cdc, 0xcc64d589, 0xc4642b2d, 0x1095fe70, 0x2774d261, 0x27a5ee8d, 0xc6795b6a
  .long 0x33f616dc, 0x18c5a339, 0x8b007f71, 0xde223a41, 0x528c8c48, 0x309fdb5a, 0xde3113bb, 0xad59387e
  .long 0x53bc8b7d, 0x41ce0587, 0x5d2f9835, 0xe4ea14bc, 0x46dc914d, 0x151c7b84, 0x2919d352, 0x6437df16
  .long 0x2868bbd4, 0x7c1f9fbc, 0x9d9aa19a, 0x4715bd00, 0x6914002b, 0xb6852ede, 0xf4cdd448, 0x3f1bad56
  .long 0xa3bb5a45, 0x55db862c, 0x449f491, 0x42acb6fc, 0x9aec269a, 0xe65f4150, 0xce8f3de6, 0xd2b618a2
  .long 0x9e4fd0c, 0x76de10b5, 0x2592ef10, 0x7fb95da7, 0xa55818bf, 0xa4844fde, 0x41228a69, 0x385c1643
  .long 0x868bee29, 0xf3b8df7e, 0x2bee7bca, 0x20b64be1, 0x500378bb, 0x4011818a, 0xc84b0fb6, 0x13a7b0aa
  .long 0x1d968829, 0x4236dfd0, 0x831f78e7, 0x91a3d96a, 0x2328bf1b, 0x65238f2b, 0xef05865d, 0xe7e724a9
  .long 0x527e7298, 0x983b483a, 0x7c143ae, 0xd45c96c4, 0xb8c1fd52, 0xb3ae9e94, 0x433edda5, 0x71ab9fd0
  .long 0x8cc6ff26, 0xf163c25d, 0x8e64f5b0, 0x2c6bd13b, 0x64f7ce15, 0x2d32cdc0, 0xb0f3802c, 0xd51ca133
  .long 0x92b7b13e, 0x56a3e748, 0xaae50fad, 0xf2194698, 0x9c6dd9be, 0x76a0f838, 0xf2e62c99, 0x1d19b943
  .long 0xa2c9747c, 0xc54ce1fb, 0xbd6feff1, 0x438dc3b8, 0x5b35504c, 0xad2bca53, 0xb7e13e56, 0xe6bf36cf
  .long 0x48d14f55, 0xbeb971d2, 0x8c61292f, 0x4ac5923a, 0x9ea048e6, 0x15cf509d, 0xda1552af, 0xdf0b908a
  .long 0xf33f0434, 0xfaf815ec, 0xc9ef694a, 0x5983fbe7, 0x76a7012a, 0xe53a14eb, 0x160227da, 0xa03bdfe7
  .long 0x37b4fd2b, 0x18c320f5, 0x789d1684, 0x1221f1e5, 0x3cbb32fc, 0xb83f3d04, 0x4f5814b4, 0x48b5b070
  .long 0xa662d184, 0x13e24d93, 0x5c07f75b, 0x7f4d9ecb, 0x7a8fae2a, 0x81baca77, 0x82f318c5, 0x801609ad
  .long 0x74453124, 0xa9b4be2a, 0xb65cc49, 0xc6fd961c, 0x4ab75e25, 0x24d9d043, 0xb72e362, 0x3311b162
  .long 0x55053a18, 0x22c14fbd, 0x22b98223, 0x902babcf, 0x6e9a4fb1, 0x813accd, 0x867d96c0, 0x833927b0
  .long 0xb9304d60, 0x3105b20a, 0xf00244e7, 0xfbe0b9ea, 0xdfaa5802, 0x1e1e4300, 0xe2f332c6, 0xf7254ada
  .long 0x3a4c42e1, 0xd33a93a4, 0x6a9002c1, 0xae68cffc, 0xf3af6bc2, 0x7cc95877, 0xd4dc7ac6, 0x6e43d959
  .long 0xbf7b652a, 0xe18a5927, 0x7ebadb46, 0x110115be, 0xbef4a2a7, 0xea181651, 0xf092ce37, 0x8e1bde20
  .long 0xadf2617f, 0xbdab4e1e, 0xfa897511, 0xbcb1543d, 0x94cad884, 0xeec155a6, 0x88f4d937, 0x95ee9b60
  .long 0x41145902, 0xf8344799, 0x74094fb1, 0x6027e65b, 0x3693be50, 0x594f7791, 0xe799b464, 0x9e31231f
  .long 0x5fbe5d62, 0x4e44cfbf, 0x403fedb8, 0x5d249c47, 0x63f066e3, 0x94cdbe59, 0x35fca0cb, 0x3d21338e
  .long 0x80e7f24f, 0xfafbb76c, 0xd96031a2, 0x37d69c5b, 0x826cd68c, 0xd8989aa3, 0xfd758b8c, 0xbd002920
  .long 0x24e3318f, 0x6223d99, 0xff92b7f9, 0xcfa74bb3, 0x30d090c9, 0x1180f6d0, 0xcfeacdd0, 0xa2f3fcbd
  .long 0x3ab65901, 0xa236f05d, 0x48ec986e, 0x74cf1733, 0x6239dce, 0xc4543116, 0x4adaf391, 0x18105f54
  .long 0x2eae55dd, 0x1e8ee3bf, 0xbd093af7, 0xbe06210f, 0x24569e87, 0xfeac730a, 0xaa5bc537, 0xf12d98e0
  .long 0x70145cd8, 0x34beec3d, 0x7633bd02, 0xcb184e05, 0x3b79a099, 0x2e32dc0, 0xac4be727, 0xc730400c
  .long 0x3422f47b, 0x7790f744, 0x73cb70f0, 0xc98a5c7c, 0x68c77c18, 0xfd358f29, 0x205958e5, 0xb2b81b8e
  .long 0x24937795, 0xbeb63ca5, 0x881ac7c3, 0xc79f7486, 0xd20c740f, 0xef7669b, 0x7435c262, 0xaac96b30
  .long 0x368959de, 0x3410f89d, 0xe226e30a, 0x8ee5ee61, 0x551ab3b3, 0xbcc7531f, 0x107be3e2, 0xed9c5801
  .long 0xadae5b64, 0x61f20bd0, 0x2f72e03e, 0xc1860b6f, 0xdda043d8, 0xd147e26d, 0xf402a654, 0x98725dcb
  .long 0x45f718b0, 0xccfb39b0, 0xfe176e93, 0xb9e0a900, 0xcf23946f, 0x4fa6ed02, 0x855b3427, 0x1bea3870
  .long 0xf2d509d4, 0xbe7ff98a, 0xed8d6465, 0x268c57f7, 0xfe3d1ac5, 0xf27759f0, 0xbf1953bf, 0x6c8066ad
  .long 0x6e238337, 0xd22f248, 0x3ff6a04e, 0xd461ee79, 0xcadace52, 0x8894dadf, 0x3f4fb4ea, 0x2bf7e838
  .long 0x6e220c0b, 0x286950f2, 0x6597c873, 0x65254670, 0x1313e, 0x91ed849d, 0x956382f, 0xe6d1cdf9
  .long 0x1a22587c, 0x59e9020f, 0xee12b320, 0x7afdbd26, 0x39230fb5, 0xdde90110, 0x5eeb254a, 0x8695038
  .long 0xb1deeb55, 0xe4c50849, 0x708af47c, 0x26417fd3, 0xa9e0729e, 0xeace8740, 0x7beee679, 0x9d28c709
  .long 0xd089c5e, 0x39e500ba, 0x5c08a34e, 0x9c14f92d, 0x86829d2, 0xc8bb7e25, 0xab2669fc, 0xea8e06d1
  .long 0xdd09ca98, 0xdbeb95f, 0xa7956b01, 0x1207336a, 0x516983fc, 0x38014fdf, 0x6b2d58e3, 0xe5c241e3
  .long 0xa4d99f4c, 0xfa816b77, 0x24017613, 0x334a48e6, 0x6ced4e1e, 0x2e7921c2, 0xf162dd23, 0xad506177
  .long 0xa3509973, 0x2ec8c08f, 0x801d7812, 0x8ecad101, 0x742d278c, 0xf4a01c14, 0x9237e6f0, 0x9100abc1
  .long 0x69e0bb59, 0x3e77948e, 0x10a7a3e7, 0xe272347d, 0x9bc20627, 0xd2465aa, 0x24724aab, 0x68c6e8a0
  .long 0x51553a4c, 0xe0037e0d, 0x277ed58f, 0xaa0ebf39, 0xf806fca2, 0xe608da33, 0xdf85fd18, 0xa69a7349
  .long 0xf24c7d, 0xaecc56a1, 0x47d9c12c, 0xbcd15ea5, 0xbe445a57, 0x266fccd0, 0xec63ab8d, 0x14638feb
  .long 0x77bbd3e1, 0x8de9ef7f, 0xd6bc55c8, 0x43dbdbe7, 0x73f97dd5, 0xff7b92a5, 0xde85d9e7, 0x768e75d
  .long 0x264de3cb, 0xa2c7651f, 0xb24665f6, 0xf400ec14, 0xcc3de624, 0xf5764d3b, 0xbcdf0c74, 0xa78a8c78
  .long 0x4958e9d6, 0x1746ce1f, 0x2e251fd1, 0x2f1dea0, 0x1f14996d, 0x8ea6503d, 0x2d31f65c, 0xd3c3a671
  .long 0xbd0e69cf, 0x20e6bced, 0xd9c3fcbc, 0xe148931f, 0x975ea9bb, 0x2af902f2, 0x66446e17, 0xee5cba3d
  .long 0x27320917, 0xc4b54eb9, 0xa09fdff8, 0x6edfc7de, 0xc0cedc93, 0x80910877, 0x5fef8016, 0xe386493e
  .long 0xe22dbbf0, 0x5433da38, 0x9078331d, 0x95a2df34, 0x8d2266b0, 0x2ebec00b, 0x53bef9d0, 0x2953de2a
  .long 0xd1032c8f, 0x1bac522c, 0xd6570f2d, 0x28532435, 0xd2cbe2ac, 0xdd2fbc32, 0x850b2197, 0x177bed30
  .long 0x18ced09b, 0xc48bd494, 0x6031ebf8, 0xe5243a73, 0x6322db18, 0x19b0e5d4, 0x39356a98, 0x66d649b2
  .long 0x108ab039, 0xe71dca51, 0x63015240, 0xad6aaf51, 0x4b44089e, 0xc9827fb0, 0x364160bd, 0x4043d7e0
  .long 0x32d19f57, 0x2d492b1a, 0x4539147a, 0xbf69023c, 0xabb0a564, 0x11f5749c, 0xe6e10daa, 0xf359d621
  .long 0xc510274a, 0x2642b368, 0xab8ae232, 0xf4000066, 0x87fa54f9, 0x81e94dae, 0xd6e4aa75, 0xbb4c9d83
  .long 0x4fc54c50, 0xadf3f0a2, 0x1f2f4060, 0xc4f55e38, 0x9ad69849, 0x6fc329a5, 0x5884582, 0xf09faff3
  .long 0xcd41f685, 0x86386852, 0xa19d9285, 0x60c4751f, 0x1bc3646e, 0xe02b8d67, 0x8bdce783, 0x654b9b73
  .long 0xceb68928, 0xc4c48b38, 0x9fa584d2, 0x35c7e08, 0xe48f3794, 0x8d52a0b3, 0x3b328a38, 0xf52a66d2
  .long 0x1f067585, 0xd0749b9e, 0xfdf709d5, 0x306ae8e, 0x1bb72d53, 0xf29e9a64, 0x4d89b910, 0xd19d885
  .long 0x1ec97e96, 0xc9d69ec0, 0x4f50cdd6, 0x9892a74b, 0xcacf9518, 0x485a5e91, 0x8dd91559, 0xfe48bde7
  .long 0xa8ff11e9, 0x46fc308e, 0x1fc6d697, 0xa7f769d4, 0x56f8ea11, 0x759b0856, 0xdfeb36bf, 0x3d369f65
  .long 0xd277131, 0x26a49e82, 0x73bcf37a, 0xf60d717f, 0xc9cf14d5, 0x442381be, 0xc61465ec, 0x25375802
  .long 0x523930c1, 0x174250bc, 0xcbfd101, 0x5273f2d2, 0xc9c7998e, 0xf01452f5, 0xacd69292, 0xa1948f39
  .long 0x17b7038f, 0xd89cd68d, 0xd2cd224e, 0xc7e27147, 0xaf74ff37, 0x8221ea3d, 0x7feec33f, 0x5898f570
  .long 0xc0b3ecdd, 0x6298ce6a, 0x407ff5b3, 0x72d5a16a, 0x22f4908f, 0xbcbf3d8, 0xedbd20eb, 0x4d70c63
  .long 0x4c26bb9f, 0xc325eb12, 0x6eb7b834, 0xf32142c9, 0x2043a674, 0x4b247599, 0x21d37863, 0xed3194b1
  .long 0x551d092a, 0xca8b25c9, 0x6d82209c, 0x48dd7189, 0x3886a29, 0x390cd67d, 0x1dd2b3a6, 0x7b3b7b50
  .long 0xee48c757, 0x2467a48c, 0x312f0b01, 0x6b542d8c, 0xdad84f9f, 0xb781a9a4, 0xec1e7aa8, 0x15ab414d
  .long 0x8dd846a0, 0x262a37ae, 0x3c27fb5d, 0x1a89eca5, 0xcc483bd, 0xc8f4357a, 0x98817b50, 0x3ce7f86f
  .long 0x655fa548, 0x45f9fac6, 0x1556e698, 0xb3846b34, 0x971668f8, 0xc203238, 0x176293b3, 0xc722371d
  .long 0x571a7d12, 0xe4b4307, 0xc6bd40d6, 0xe3ffa518, 0xc1a3eb28, 0x203f9dcc, 0x2c3340c8, 0x7b540b31
  .long 0x3ae679fb, 0x41ece593, 0x2da5966b, 0x69bf77d2, 0xf0d01e90, 0xb86da6bb, 0xcf3c8110, 0x740ec9fc
  .long 0xce5bf4ee, 0x19f7f818, 0xb292d9b0, 0xf51309df, 0xe91d0c87, 0x9a6f0a06, 0xb178b07e, 0x1dc659b0
  .long 0x4e9ca8d8, 0x5003769f, 0x27de349a, 0x2ce63d67, 0x822346f9, 0xedc26722, 0xae3cb479, 0x8aa6f9c7
  .long 0xeb9dad4, 0x9a56b1af, 0x6e37fa68, 0xbcb66650, 0x60fe9b11, 0xcd6b8a3c, 0x3978f56b, 0x9a464d6
  .long 0x82e36852, 0xe113704, 0x352b5d4c, 0x685cc5a2, 0x96658a35, 0x15a53ab5, 0xbca2ec54, 0x6c14c014
  .long 0x70f84db9, 0xa19c11ef, 0x499042f1, 0x37198bf5, 0x8d5f6559, 0x23ab9393, 0x7c3ee096, 0xe11ab830
  .long 0x59972182, 0x9e7d68c0, 0x360e1469, 0x5b34c711, 0x7b4e053f, 0x5dfcbb3, 0x4c5c4d14, 0x671030d5
  .long 0xbf507c48, 0x16efc5ee, 0xa7a990f0, 0xb402d3f6, 0xe088640b, 0x82209f20, 0x8aa72bda, 0x3b454005
  .long 0xfe2c8bac, 0xbc76193b, 0xa54b6d7f, 0x77a5e193, 0x7c96fa4b, 0x6bbdf271, 0x48d4638c, 0x9cd7b5d9
  .long 0x42fb9661, 0x4376b548, 0x196d9aa4, 0x86f1ceff, 0xd7ddd10d, 0xf06e5b33, 0x5e36103e, 0xf9b8917
  .long 0x2ea1896b, 0x94559aac, 0xe6c33059, 0xa1190e89, 0xaa726e9, 0x5c1aa95a, 0x1b719bbc, 0x5b0528d4
  .long 0xd6021b5b, 0xda7a7b32, 0x4b6b2306, 0xa5702153, 0xb20b3499, 0x7cc748d7, 0xa8a3fbf6, 0xc1cbdb29
  .long 0x6d552199, 0xdb6e67a6, 0x83b12680, 0xf7734452, 0x8eca4b84, 0x4f7a8345, 0x9fa74aaf, 0xca90ce7f
  .long 0xdd2f3ff8, 0x9a9118a8, 0xc3b53b77, 0xd4dedac2, 0x7c6ccdff, 0x79a82a01, 0xcd822ac8, 0x14d38347
  .long 0xfa77c05a, 0x79eefbec, 0x853082c2, 0x6d942379, 0x36e74ca9, 0x95b67542, 0xddf311e5, 0xc6d2dabb
  .long 0xf2caa87b, 0x399a40f7, 0x941fd6b1, 0x1c3a0735, 0xe02e2715, 0x93c0ca12, 0x737adbbd, 0xafc657b7
  .long 0x4eb04f65, 0x715a749b, 0xfb195776, 0x4f7456cd, 0xd6e88166, 0xe6de1c6, 0x2fdbc00e, 0xf80d1202
  .long 0xf7d167b2, 0x21131be0, 0xbb4212fb, 0xb4879072, 0x21d4817d, 0xd79e13d1, 0xfc3d438d, 0xef15fa2f
  .long 0x917a3b4e, 0xfdb41385, 0xb1a82e1, 0x5daf474f, 0x8d153569, 0x8623c2fd, 0x5c08ba5e, 0xcfa31a98
  .long 0x477a359c, 0xa0ec48e3, 0x54840646, 0xf47d2a6b, 0xc55d5eef, 0x98945505, 0xd0fd2df5, 0x60d2439a
  .long 0xd873a346, 0x4cb024e9, 0xdd691835, 0xfc4f523e, 0x883d12cf, 0xdaf2c08c, 0xb5b84fe1, 0x6dfba6
  .long 0x67d086e2, 0x19d002a7, 0xafe99b8b, 0x30eb737, 0x7c4963be, 0xf0272ef, 0x79c18728, 0x289c7362
  .long 0x1a0b0560, 0x8fcf7140, 0x6ca3ab0b, 0x53a2aff4, 0xeada4e1e, 0xc75cdaff, 0xbdc966aa, 0x15f08d10
  .long 0xa4347633, 0xc9d72d78, 0xa841d48c, 0x594e9382, 0x6d60007b, 0x2e48eae8, 0xc4dda4f6, 0x2f810b99
  .long 0xdcda6ce5, 0x5c14fb41, 0x2c6bb0f, 0xbb62f849, 0xd83d7ef4, 0xf0ff1a64, 0xb825410a, 0x629c20d3
  .long 0xeaf4438d, 0x8c4a2436, 0x48a473cf, 0x69bc3726, 0xbc719501, 0xe5c2f175, 0x5d681d23, 0x45cae9d5
  .long 0x3c5f0fce, 0xe9170398, 0xc32b93eb, 0x734e1957, 0xf211d0d9, 0x8be6035, 0x14b940ab, 0x45d2bd40
  .long 0x3a596a23, 0x31e1a6a2, 0xc9a0fc41, 0xdbdcd2ba, 0x59219642, 0x68b9122d, 0xc64e7c5b, 0x4436bba5
  .long 0x11d36136, 0xf5b0ba50, 0xf3ef118d, 0x54f0f42a, 0x484e7def, 0xbfc3db82, 0xf2a4cff3, 0x9876095a
  .long 0x50ffe809, 0xec615427, 0xb5b84164, 0x97da7a47, 0x26c91fd6, 0x2dd7e479, 0xed9b641, 0xf22cbeca
  .long 0xe5fdf29a, 0x2efe8316, 0xdd15a697, 0x682146de, 0xfb3ea0bf, 0x72c50453, 0xa3a0f1a8, 0xd14df8e6
  .long 0x354fd5cd, 0x19598fe8, 0x9fbc8628, 0xbef8aa16, 0x2a87b3ad, 0x43cadc24, 0xb54ef34e, 0x5bcb4b
  .long 0x308e3544, 0xd8835cb4, 0x3cc8cdbd, 0x13d5cde7, 0xa666a216, 0x4d3246be, 0xf96579a6, 0x521c9738
  .long 0xc17258d0, 0x56d92e59, 0x7a0b4f1b, 0x9185e5c8, 0x2c74b3e8, 0xa08979c9, 0x41b6e680, 0x1a55bf45
  .long 0xaddfa005, 0x607847fa, 0x19e2d33a, 0xa6a82c7e, 0x18a6c6a3, 0x3404c67f, 0x567640e0, 0x527bf293
  .long 0xa85149a2, 0x33361a6c, 0x4575bf6b, 0xb92193e7, 0xa5395bc2, 0x8c695cf7, 0x12046f6, 0x8222e3ab
  .long 0x10380e47, 0x9db8104c, 0x5cb16287, 0x42d6eefc, 0xd3f1463e, 0x300d5f6, 0xcd03f9db, 0xeda9d7e
  .long 0xd8d3a2f3, 0x101c2f6a, 0xfc6de66a, 0xf3a9c278, 0x52257be8, 0x631ea725, 0x9adfe6cf, 0xde1ac452
  .long 0x63c24ab5, 0x5cf9a1ac, 0x6ed0baa7, 0x749c96ab, 0xafd0c6e0, 0x1ba64498, 0x787e3a63, 0x383f072b
  .long 0x3423206a, 0x99867567, 0x73feca7d, 0x1f4f62ee, 0x5909e169, 0x65ef5152, 0xf319468d, 0x594d8526
  .long 0xfbc2ed14, 0x89496e9e, 0x364aaf66, 0xa5ff400d, 0xdfdbbb8, 0x1fef013f, 0xbc18246b, 0x36bf3fd0
  .long 0xa7a3e539, 0xeb95bc8, 0xbf625636, 0xddd4256e, 0x7ab39e4, 0x16525741, 0xbc9bb84a, 0xd4c816a5
  .long 0x3b58350a, 0x482dafbf, 0x7e761c96, 0x6351347, 0x6fe96305, 0x9304d138, 0x7226d64e, 0xa0a2277d
  .long 0x104f0c18, 0xc6c876ad, 0xdc99bd96, 0xb57b55a3, 0x9b76b842, 0x5c49ebf, 0xc7a254cf, 0xdc7cb607
  .long 0x3b5a8165, 0x67d3ef39, 0x1a47af7c, 0x9e7f1af7, 0xce2884cb, 0x9d82a04e, 0x484bc96, 0xdb9b8a4
  .long 0x1b374c25, 0x9c91b913, 0x6537e486, 0xf267cda8, 0x1750fa38, 0xe60e8f22, 0x3c7f0496, 0xcf334619
  .long 0x1937567e, 0x482ca295, 0xac2fbe6c, 0x9d799c1a, 0x2aa5307f, 0x7b172e02, 0x16fd57c1, 0xed86e8f4
  .long 0xe61f8e86, 0x2e9443c8, 0xaa0e8670, 0x157c1450, 0xb39936a0, 0xa9b20ec9, 0x73d7e999, 0x9138c0d2
  .long 0xdd7e88cc, 0x681c5222, 0x192eba3c, 0xd893e610, 0xc8686ffc, 0x7b87e62d, 0x42783363, 0x2ce708cf
  .long 0xf5476baa, 0x9196bc11, 0x8ef2adae, 0x26a99b49, 0x3de4b484, 0x6a4c60cc, 0xccc7c774, 0x659ae5dc
  .long 0x5b13f85a, 0xf12c03bc, 0xd115d8cb, 0x175c379e, 0x4755acb5, 0xeee80a10, 0xea2d2806, 0x86425630
  .long 0x82d0bcc, 0xba31cb23, 0xcf85b8f8, 0x9f2b1a38, 0x46561545, 0xad989ca4, 0xf8a5a79a, 0xa4b43940
  .long 0x63469f2b, 0xeba4ca28, 0x68445704, 0x1fe29806, 0x46870810, 0x62968df9, 0x3007f545, 0xb5abd761
  .long 0xb5e249cc, 0x6b150a52, 0xec4138cc, 0xad19a9e, 0x307e9da0, 0x4be0699b, 0xf7423e6b, 0x257dd615
  .long 0x307d88dc, 0xb5b98156, 0x37131944, 0x70657a7f, 0xa54053c4, 0xad77311d, 0xb23760bc, 0x4689fdf2
  .long 0xcd449efd, 0x98ad180c, 0x71cbf41f, 0xfad481eb, 0x5767b18f, 0x106924a6, 0xf259e94c, 0x3e336c0c
  .long 0xf120cbbb, 0xd65fad03, 0x3c7b63ee, 0x77f80b00, 0x5c7bac6d, 0x8178c1e8, 0x952329ba, 0x9a351870
  .long 0xe0c2a989, 0x7ab146ef, 0x38296cb7, 0xae4342c7, 0x3a2b0797, 0x96650f2a, 0x9791442, 0xb86c6ef1
  .long 0x865e70c, 0x518c952f, 0x77e04b65, 0xc34a425c, 0x502c182f, 0x87a8b6d2, 0xfcb29ec1, 0xf3276288
  .long 0x56b76f77, 0x3b33957b, 0xc7a3cc00, 0x130dba74, 0x7ae14688, 0x8b328fde, 0x9703d02d, 0xdc8b9967
  .long 0xc5cbfaf9, 0xca11cec0, 0x497a5025, 0xc90992d1, 0x3645b2ad, 0xd9708549, 0xd84606a, 0x6c542d58
  .long 0x64644b67, 0xf3dace4f, 0x4dcdb9, 0x7ac4e9f3, 0xe30ec973, 0x6c80f74f, 0x68666be9, 0x6636f04
  .long 0xc2a7662c, 0x2bc2e8d6, 0xf77a783d, 0xaf9c8db6, 0x5d5cc85c, 0xbf546f65, 0xe1b2313f, 0x8cde7270
  .long 0xd1496597, 0xde0cc9af, 0xb048649f, 0xf1bd813a, 0xcd71bb6e, 0x4ec809fa, 0x487e0c9a, 0x9a46a875
  .long 0x5c62587b, 0xb4b32737, 0xe5126e06, 0xc6c34d9b, 0x7d068b05, 0xd77f3723, 0x5e98ea0, 0xe0d955a8
  .long 0xd50e95c1, 0xcab3a1f8, 0x21836bea, 0xd8acc1ae, 0x42ccff9b, 0xf92686ca, 0xa7c79eec, 0x32c2e249
  .long 0x8208dffc, 0x584d8d36, 0xca95a705, 0x9d93dbd0, 0x314dce8b, 0xd12aec39, 0xf0aee2df, 0xfdd6dc8a
  .long 0xa18c9501, 0xcf8bf6e1, 0x1c3df4ba, 0x77c6ceb6, 0x845a8665, 0xed39753b, 0xa97de80a, 0xb6e09a9
  .long 0x8cebfeba, 0x8a510ee1, 0x574f6adf, 0x5c184630, 0xb4039de0, 0x9e2fc8ce, 0x80e307cb, 0xf2536ce8
  .long 0x4a9db40, 0x1e5820a7, 0x44f1e2eb, 0x22355903, 0xdb7766f2, 0xe77f52b8, 0x943b6fde, 0x7a7a613a
  .long 0x548272ce, 0x53cd9e9c, 0x3d4f57f5, 0x39436107, 0x8491bf95, 0x7747715e, 0xd87f7ac5, 0x87bf76a1
  .long 0xa7518024, 0xbe65ce9b, 0x6d19c617, 0x19e9d828, 0xd0f69a2c, 0xea224431, 0x3ab4044c, 0x2897d759
  .long 0xcf84e9da, 0x66f31f2c, 0xaf62eb4a, 0xa983a61d, 0x73eeb077, 0x901423f1, 0x57dddfc6, 0x376c5080
  .long 0x550137be, 0xd2617214, 0xd2559e4f, 0x885afd01, 0xdd57b8ea, 0xd49d9b8e, 0x216555e2, 0xcfad31
  .long 0x7ad2286e, 0xa09bb49, 0x211fd08, 0x67a3e40, 0xeabf779f, 0x1adfb4e9, 0x78cb612, 0x14c70784
  .long 0xed3a4d4e, 0xc4e682a4, 0x9b7f031b, 0xc24816d9, 0xc09e6ba8, 0xa6752cc4, 0x3f59b50c, 0x996271c5
  .long 0x5c1ef6e0, 0x3ff487c8, 0x4e25cc07, 0x9f0654b, 0x87cbe773, 0x19da4839, 0xb2c8447d, 0x564c48f3
  .long 0x660c3ba3, 0x8da2823c, 0x636409fe, 0xe72954d4, 0x2c22f7, 0xf8a6e44a, 0xb6cfe0c9, 0x58545539
  .long 0xb9afafb, 0xcc0b7a23, 0xd1558fac, 0xdac2bbee, 0xc94b1a3c, 0x15fb8a09, 0xcb243f3e, 0x29ddbdef
  .long 0x222d602e, 0xd30a88ee, 0x434e294d, 0xf2505e98, 0xf915b3e6, 0x442e4154, 0x9b183d90, 0x7d961b51
  .long 0xc9bea268, 0x382467d4, 0x5c489cb8, 0x5578ca24, 0x40749b2b, 0x223d9a56, 0xd4ba0128, 0x1429fe99
  .long 0x1d24a60d, 0x782ec08d, 0x2703eba2, 0xe28617a, 0x12b87763, 0xd5a0517f, 0x88958edd, 0xc48582b5
  .long 0xa22ce37f, 0x82b7599e, 0x81346197, 0x5840e84e, 0x87980567, 0x360d0fa2, 0x6c73abbd, 0xcd6d9b94
  .long 0xce084720, 0x38b1cdf9, 0xbbb52212, 0x3b026037, 0x8b8c96ab, 0xdf007769, 0xb33dd99b, 0x7d2052f
  .long 0x646e8b34, 0xfe8a837d, 0xfe408ce2, 0x740bbac4, 0x214e10a6, 0x3ce1c76, 0xcc62bed9, 0x790c7a29
  .long 0xc1a1d541, 0xcefc65ce, 0xcfe61e89, 0x478a5c3, 0x5679ad42, 0x788920f4, 0xa73a0fd1, 0x854ebb0c
  .long 0xf043617b, 0xef7e8785, 0xd939842e, 0xe41d6e73, 0xde995be6, 0xb2aab8d5, 0xeb9166b0, 0x188af322
  .long 0xbd494a7c, 0x77c18e3a, 0xe4b42b50, 0x6c26b0e7, 0x11180a69, 0xbac25c4, 0x1e5d03f4, 0x5b032668
  .long 0x215cd66e, 0x6864074d, 0x4fea39b3, 0xbdec29ce, 0x8b5cd12a, 0xd4567da7, 0xab1798b0, 0x95144c04
  .long 0x9fc84dd0, 0x210d45ad, 0x74747b07, 0x689838a2, 0x6371f684, 0xb8dfd6d, 0x9efb4595, 0x2691e070
  .long 0x9138e769, 0xbd7b6a5c, 0xe14156f9, 0x36ff62b3, 0x36f01840, 0x4e88e723, 0x926779a4, 0xab31b36b
  .long 0x9f583cac, 0xcdebe574, 0xcb9e5b28, 0x8e2cdce9, 0x9df614fd, 0x343846cf, 0x54a6f52, 0xbe17d72b
  .long 0xe3420910, 0x6167da02, 0x66d9aec6, 0x72f77a1d, 0xafcdd0dd, 0x5e9ec9ca, 0x64f683f5, 0x19915d5d
  .long 0x636b514, 0x2d14335, 0x673fabe8, 0x46bceb90, 0x5ed52b4f, 0x6c4a885c, 0x3dc7bb5, 0xa83688a5
  .long 0x79787f99, 0x3fbf2510, 0x19236059, 0x18223922, 0xd58e45a6, 0xf62396dc, 0xeed51492, 0xf25ad111
  .long 0xe0b6b01e, 0x966e5c87, 0x4276c656, 0x7423e4e0, 0xf8bdaaa9, 0x7dfdda36, 0xb07fef5b, 0x579240f2
  .long 0x3ea7ece5, 0xe666b9d4, 0x37f083bc, 0x788b4242, 0xba5a6371, 0xaa2b742c, 0xdd31e7bf, 0x404aff98
  .long 0x63ce6c8a, 0xbbdd9506, 0xdb765694, 0x8c6d04eb, 0x520ed8b9, 0x8309ef42, 0xc985ae1f, 0xf2fa6881
  .long 0xe40dfbc9, 0x9cb44a17, 0x77dd8c1f, 0x3ed9876, 0x11b0bc39, 0xbed510f7, 0x419a8960, 0x60352c0d
  .long 0xa912fab8, 0x1cbcb3cb, 0x318b2b5c, 0x792dc847, 0xb2e9eaac, 0xcac5fd13, 0x8324d340, 0xabdd58fe
  .long 0x2ae353e9, 0x222b84e2, 0x7ef4a9a6, 0x31f13bed, 0x9c580962, 0x800029f8, 0x33cb9124, 0x6f643506
  .long 0xcc9c372, 0x66699495, 0x1ffb7a55, 0x971ee68a, 0x3592f198, 0x737b545f, 0xd5292652, 0x9b63ad04
  .long 0x53ffa113, 0x9689ff1b, 0x77546297, 0x9f8f4342, 0x215731f7, 0xfce43059, 0xd5679ed2, 0xd94cf2ac
  .long 0x8302d250, 0x1d20611d, 0x659d48b5, 0x37a0359f, 0x65e7806f, 0xa53b2784, 0x3275a78b, 0xac33d8f2
  .long 0x7a4cba09, 0x7af0daf9, 0xfeb40c07, 0x5635a40f, 0x4baf3365, 0x173b14b8, 0xad49a9, 0x3851e353
  .long 0x1f532d82, 0xf4047924, 0x6ed57d7, 0xbd70872c, 0xc91bec02, 0x6f74af77, 0xdc8de0ea, 0xea9a814c
  .long 0x905937b5, 0x8e66b28d, 0xb6f74e86, 0x3a8f90de, 0x9650b8e0, 0x999deed0, 0xb55abfe7, 0xaacdeebe
  .long 0x959b1d5b, 0xb748cdf6, 0x2364109, 0x45363775, 0x7a4a4411, 0xbe9e3b1b, 0x2851ef7f, 0xdb3be070
  .long 0xf37ce849, 0xbafac34d, 0xd5895e04, 0x18fb0eb0, 0xcc2a71eb, 0x1f857231, 0xd8c27d0, 0x28deb676
  .long 0x58467611, 0xeb6f34f4, 0x72b75b07, 0xd7b079e1, 0x4cdb6cbb, 0x39d0ffe9, 0x408321f7, 0x9e3cbcb5
  .long 0xa2d7da25, 0xed7a8911, 0x2d50e163, 0xc76850a6, 0xaa8f8e2b, 0x8ff6ddc4, 0xb7809d6a, 0x5b081300
  .long 0xd11e6d87, 0x992eec90, 0xad757835, 0x3617d9c8, 0x2db59a2f, 0x9ca0f80b, 0xf7384ca2, 0x94a6bf5e
  .long 0x6d7e3919, 0x51fbcb4d, 0xe433b565, 0x31e464aa, 0x93ee7144, 0x88bc4dea, 0x1ec8a56c, 0x43b35dc2
  .long 0x2c5b7a8, 0x5af4e342, 0xd22633b0, 0x57fff882, 0x33930aeb, 0xa9a756b0, 0x6b3ae555, 0x26cc449d
  .long 0xc171b82a, 0xab7d6eb7, 0x67dfca0c, 0xde92d3bb, 0xa5bafaac, 0xd39af966, 0xdca9c69c, 0xbcc3460
  .long 0xb1ab9f30, 0x1e3c3290, 0xd1874911, 0xbf6e0b8c, 0xaa7a8001, 0x9d17816d, 0x6a649ee3, 0x69d5d92c
  .long 0x6fce7d75, 0xde440406, 0xa1726cd, 0xfcfdcbb5, 0xd7c6e901, 0xa49dc227, 0x4711d164, 0x59c03426
  .long 0x7e19f511, 0x2b28758d, 0x5752f4b0, 0xf96a4be6, 0x6d6eac81, 0x192a1e86, 0xa8c7c147, 0xe08b8868
  .long 0xdfefd70b, 0x5e3ce2ab, 0xf4a01d5, 0x445fb63e, 0x48796d6b, 0x94041e5b, 0x8dadfd09, 0xbf23d978
  .long 0xc50d0128, 0x92ebf3fa, 0x832286b7, 0x3e01c0d8, 0xa51c2a81, 0x2d61301b, 0xbf967421, 0xd44bf097
  .long 0x1bdba0de, 0xab4d44a3, 0xc9ece767, 0x4a11deb, 0x72f94aff, 0x4bc8605, 0x8912f87d, 0xbdb3f67d
  .long 0x35c29907, 0x89863f89, 0x6bf44618, 0xc548b174, 0x86559ca, 0x357bd940, 0x5bb9f445, 0xb0a5bdb
  .long 0x66000435, 0x4ec15c49, 0xc5d5a781, 0x77f36563, 0xdf4a02ca, 0x31de3e75, 0x1e1b496b, 0xa24d6368
  .long 0x9f425a92, 0x44e4eff, 0x5274110a, 0xf2572402, 0x5efd629e, 0xac927d3, 0x8d18b669, 0x82595dde
  .long 0x838c6b4, 0xf2470f80, 0x9b30dd86, 0x3ba31bd0, 0x506f7a5d, 0xcaf29ce9, 0xbbe375af, 0x3cd6ce04
  .long 0xdcf51f70, 0x58d3a76d, 0x464e9519, 0x1185cac0, 0x3b933f50, 0x8dd11201, 0xab361f91, 0x84c49f41
  .long 0x3ef19ea3, 0xb519069b, 0x7f61cb7, 0x50bf943b, 0x4996697e, 0x5267e8ab, 0x85f678ab, 0x20b360d0
  .long 0x30c69c4f, 0xae67f74b, 0x4e42b45d, 0x87f54bba, 0x285a2546, 0xbbf02e87, 0xd04346cc, 0xd83a8c4e
  .long 0xf25a79f, 0x44ee0590, 0x55086755, 0xe74545a3, 0x3c0ac97f, 0x6db4f834, 0xed7007f6, 0x2ad17c64
  .long 0x638d8445, 0x14e83cb3, 0x6295a579, 0x69d84cfc, 0x56d8b4ae, 0x924aaed0, 0xd8c792ab, 0xbab563d9
  .long 0x87d53f5f, 0x214d32e4, 0x3f20401e, 0x10def160, 0xeb694cdc, 0xa6965643, 0xab72289c, 0x699c466d
  .long 0xdf2d2c02, 0x7a24d2c2, 0x70c2a25d, 0x161db7af, 0xf389bab8, 0xd1d75b01, 0x6aa545b4, 0xba2b4eab
  .long 0x6faad198, 0xf4ce96e7, 0x4d96a5f3, 0xe6a67cc8, 0x16d69412, 0x98301104, 0x658c9a63, 0x67a4902d
  .long 0xed1f23a0, 0x1acff3b2, 0x9f3518f1, 0xe99c7d78, 0xf29fd7a3, 0x73f05243, 0xefc82466, 0x1ba3492f
  .long 0xff2ce39c, 0x3592b32a, 0x121a9cf9, 0xb5994c90, 0x849a76b4, 0x66d6af5b, 0xe282a185, 0x869b65ee
  .long 0x266aeadc, 0x73dbba26, 0x98b1f573, 0xc645630c, 0x1b5cee84, 0x243455db, 0xc0414b, 0xfabfaa4f
  .long 0xc9bbd293, 0x451d3eae, 0x2cc99b93, 0xbf4b553f, 0x4cb6762d, 0xe4c33ebe, 0x24926cdd, 0x453e3897
  .long 0x20402c37, 0xd39b9feb, 0xa1a07cfb, 0x137f3ef8, 0x1d5fc943, 0xde5c2e77, 0x36648d91, 0x2ede5cfd
  .long 0x1d59d96f, 0xf87c5462, 0x76b2a209, 0xbf20b595, 0xc8ba410f, 0x662eb24, 0xa2053d44, 0x9fd58ae
  .long 0xdd5ec966, 0x92d3adae, 0x39bb6c5c, 0xf416afab, 0xb18678a2, 0x81dc7dc3, 0xdb41507c, 0x15055112
  .long 0x6e55f334, 0x63d81f05, 0x5a7f10cc, 0x1bd6a13, 0x6279b47, 0x5b416e22, 0xe948ff23, 0xa3e4546e
  .long 0xfa3505aa, 0xdec7cf4e, 0x341b29a2, 0x91a9afe8, 0x8321b446, 0x7759d90b, 0xb5239e25, 0x1fb046dc
  .long 0xe075b64a, 0x197d03ac, 0x7d1a0156, 0xcd472bec, 0x2814b4a8, 0xc39378b8, 0x7b11523e, 0xf0f8b955
  .long 0xf75a3ab3, 0xb94647c7, 0x3be81e52, 0x8f4fd03f, 0x9245200e, 0x7f7f5dfe, 0x17d19097, 0xff8cb067
  .long 0xd4ffa15e, 0x254c9170, 0x92faf3bc, 0xd8f3cc73, 0xadef63de, 0x9a4f1b14, 0xe85d4e2b, 0xc2a300da
  .long 0xa223d25b, 0x8057c4d8, 0xe1841c15, 0x57f88313, 0x5e67ee21, 0xc51e9d04, 0xd43dc973, 0xa04bf04d
  .long 0xb83ed0f1, 0xf603a972, 0x73dbbc4e, 0x7285c172, 0x636eb15e, 0x93cce668, 0x885ea48b, 0x2acc5282
  .long 0x1c1383be, 0xf0062c0e, 0x8ca92440, 0xa5ef3b82, 0xdaf965a7, 0x4a81e143, 0x801e252a, 0x1fcabcbf
  .long 0x1714ca28, 0xda65cc09, 0x56f2a790, 0x8f7b96fe, 0x55e62ad2, 0x92d4a662, 0x48f0b1b6, 0x2b3ada7c
  .long 0x29e86c3d, 0xe66d69fa, 0xbe97cc18, 0x749c5a3c, 0xd7d46861, 0x4261ced0, 0x67d2a2cf, 0x88e53884
  .long 0xe2f9549f, 0x1c2d2b4d, 0x66966a5a, 0x5698cf6, 0xee4bdf5c, 0x68b4dc26, 0xc0e9fe27, 0xa2eebf61
  .long 0xc8f0d040, 0x52ff1945, 0xd2fb2a14, 0xd1fd0f51, 0xd7569c87, 0x749de238, 0x94c28d45, 0x99eed82f
  .long 0xd9221d2d, 0x4484b3db, 0x7167ca2d, 0x1eee1d0c, 0x336fac66, 0x66694448, 0xe9c10fdf, 0x3db31963
  .long 0xaab873ac, 0x68150abf, 0xa758c6e, 0x6aee0cf2, 0x4f4ed9f6, 0x96354101, 0xe6f4c51b, 0x1fe4c49a
  .long 0xa30d1f16, 0x62376266, 0x3215afd, 0x516cc718, 0x4c4b4247, 0x1699fe65, 0x6780a13b, 0xb34ada7
  .long 0x717850c8, 0x459478fe, 0x69820a58, 0xbb7d881, 0x89d419e, 0x2f4144f8, 0x8013a361, 0x32abdeb8
  .long 0x476b42e9, 0xa11b7fe6, 0xb7e90566, 0xb9b557fa, 0xde874948, 0x93219f34, 0xa70fef6e, 0xf2e9608b
  .long 0xfc467785, 0xb8ef5727, 0xa5d9e812, 0x4042125c, 0x69927b49, 0x8485de8d, 0x437b91f4, 0xc444708e
  .long 0xe78846d6, 0xe694004e, 0x1fd14cec, 0xecaf9e13, 0x63b1ea65, 0x54f572fc, 0xedbf7cd5, 0xe25de905
  .long 0x3af6a4bc, 0x61f47a8c, 0x3359b5f6, 0xeb1bbd79, 0xa2e6a5c, 0xb5584ac9, 0x95461112, 0xdac1632b
  .long 0x43e51716, 0x118f5a26, 0x216f76cd, 0x49868198, 0xe87b7088, 0x884366e4, 0xf11880d2, 0x8d605f65
  .long 0x35a1d731, 0x1d6df5fa, 0x315ccfd9, 0x76971ecf, 0x3a2c972a, 0x3173f3a0, 0xcdb1f32e, 0x403cf5b8
  .long 0xa2fd438c, 0x61b4d00a, 0x427406ce, 0x2b873532, 0x5c8bcd4b, 0xf7857322, 0x9d3d6980, 0x1dcc759c
  .long 0x955ac2a6, 0x6309f705, 0xd2e2fac9, 0x88d7f817, 0x33424b9f, 0xa7f69ee4, 0x111206b1, 0x4c7b8448
  .long 0x38d93f99, 0xbd1807f0, 0x2af248cb, 0xf11628d4, 0x5f730e8e, 0xdfa84978, 0x98ade780, 0x8568d912
  .long 0x7105321, 0x114d377f, 0x47dde3d4, 0x38b44e3e, 0xb4af60de, 0xd1056b37, 0x352fdd4b, 0x36d283f7
  .long 0x875f957d, 0x8d048bf1, 0xa530fb51, 0xfe4546f5, 0xd892aff, 0x97a9e8f6, 0xb4ff6ad7, 0x8e44207c
  .long 0xbaaeca0d, 0x417a9272, 0x62d1dc56, 0xce26ea3, 0x46ac6694, 0x1aa88914, 0x2f267ed8, 0x7f86fe20
  .long 0x38e76070, 0xc30d1443, 0xb0288fbe, 0x877bc75b, 0xda791792, 0xaeb71269, 0x4b0ca031, 0x85006fb1
  .long 0x93286375, 0x2dfcb7b8, 0x71bad4fc, 0x299e346, 0xe9755cbd, 0xed6c8fd7, 0x6536d585, 0xd14c80c3
  .long 0xefb16e44, 0x87f4bb51, 0x2a2ffa0f, 0xe40545c8, 0x8e9adf6a, 0xae6464b5, 0xb4d7f549, 0x78943b3a
  .long 0xd184f72e, 0xcf4b9636, 0x3c9c3c57, 0xd4e33107, 0xdeefabbb, 0x64cf028a, 0xb8cb0719, 0xc0910c54
  .long 0x7a2e81d4, 0xf855911e, 0x51e1f5a, 0x38078ff0, 0xd7296b69, 0x7acd1b29, 0xfa34aa12, 0x481aecee
  .long 0x1bb62b5f, 0xf17e6ad5, 0x3b96ace5, 0x7cfcf273, 0xa67a2903, 0xbec46a23, 0x1cd29c4, 0xa0f45e3
  .long 0xe9d552a9, 0x2873debc, 0x8f2c2115, 0x99a7431e, 0x3e723b6b, 0x54708c9d, 0x7f4f5394, 0xfa28c5e6
  .long 0x9fc4797c, 0x2c2cb50f, 0x387e7ae6, 0x672d705c, 0xa450a7f2, 0x8103557a, 0x28a3fbc8, 0xb2270ed7
  .long 0x8a871787, 0x118b2b09, 0xd4ce8c6b, 0xe1eb4974, 0x1e96ec23, 0x75551f47, 0x25b4de7, 0x2542daa6
  .long 0x2df3ce2f, 0x99f10ffa, 0x2bc72d5d, 0x77f2a246, 0x7fa34786, 0x29601c75, 0x1e9b2fe8, 0x9955e5c3
  .long 0xb497a10c, 0xf1e8ddcc, 0x230b9735, 0xb84a9bf2, 0x9d27193, 0x190b11ba, 0xac51dacb, 0xfaa60f42
  .long 0x190e2a28, 0x7c42f322, 0xc0320d7e, 0x3d5f5a4d, 0xd3521af9, 0x629aedef, 0x7962baba, 0xf0f48e39
  .long 0xcba36e86, 0x8f32c246, 0xf19875e9, 0x9cdba7b6, 0xc0e24b35, 0xa78bbf47, 0xac2e464b, 0x9bfdd30c
  .long 0x867ace92, 0xc9c21b6f, 0x56bb2285, 0xcc3185eb, 0xb85cffa, 0xbaa07850, 0xdcbfdbb, 0x5d353b6b
  .long 0x29c1b53f, 0x1c021247, 0xc658d0c1, 0x9829f191, 0xb4e43345, 0xe7b5ed45, 0x4ffb3f04, 0x47b0ad7f
  .long 0x3d974763, 0xfa127852, 0x73d92f12, 0xaac816af, 0x6c1ce25e, 0xe4449aeb, 0x567a37a, 0x824f5f01
  .long 0x2bf7eb31, 0x216f1ad6, 0xbd6cc90c, 0x69b8e7b1, 0x9ea6dbe8, 0xa70c115c, 0x27b390d6, 0x3ae22236
  .long 0xa1bd9df4, 0x3e102954, 0x71ae3cf3, 0xdcc6534, 0xa1620ae, 0x56675c8d, 0x7e1cef1e, 0xafb5f8ce
  .long 0x25fb98ac, 0xaccc1660, 0x1bb6a5a, 0x5583b2ec, 0x7088c9f6, 0xa760be0f, 0xa758f3a0, 0x9c64d92e
  .long 0xc9d9c1b4, 0xc3727f0f, 0x9c6b3461, 0x8a7addc6, 0xe5d31f07, 0x9552ac92, 0x8872a305, 0x4e40d184
  .long 0x74aaa441, 0xddff7112, 0x2d56cab4, 0xf3ebee59, 0xee0cd02a, 0x5caf7cf0, 0x80d611dd, 0x358576ea
  .long 0x1d9f7d97, 0xf16a2aba, 0x356a8384, 0x3dc9e6f9, 0x43e3853e, 0xe2106362, 0xcfa34483, 0x55953677
  .long 0x77fd1da4, 0x70c1f047, 0x2fd16feb, 0x181ba813, 0x39c68c6c, 0xace38c11, 0x99bf72ba, 0x85161d51
  .long 0x2134ad1e, 0x54dda1c7, 0xf0b3d09b, 0x868a2b59, 0x6c503470, 0x4fbd6698, 0xcbb51bd, 0xcecb8611
  .long 0xf6b3e509, 0xf6111d85, 0xe1478357, 0x4a340937, 0xcce80a28, 0xd5891c62, 0x2dbe6d91, 0x5a7de965
  .long 0xcbf9dcc4, 0x3de51aac, 0xc1beab10, 0x7bdb0e6f, 0x34e5f7ba, 0xb0dbd7c1, 0xb195014f, 0x5189b52b
  .long 0xec773349, 0x8e5b2541, 0x1c1817e0, 0xbc5b68e9, 0x8f83d39a, 0x24d9cce7, 0xe312a7f0, 0x16cfe010
  .long 0xeaf1059b, 0x510de257, 0x3f5b9ed5, 0xb49ab174, 0xb20d70bc, 0x174427ae, 0xd58c582f, 0x35e4ec50
  .long 0x55e763d2, 0xfc56ef2f, 0x200ee8ac, 0x99895273, 0x7d1bb37d, 0x66917eef, 0x7d7827c8, 0x3c006c51
  .long 0xe2b4c9f4, 0x41ecb68b, 0x8e8df81b, 0xfe29322e, 0xa1d7d447, 0x819bb831, 0xc0fc16d5, 0x7feac945
  .long 0xa243dc7e, 0x3d78e08d, 0x6f455f0a, 0xbec7e928, 0xa975c00e, 0x2b5de96e, 0xc7765765, 0x14b2567c
  .long 0x69109ca0, 0xc5f2671b, 0x3e16d680, 0x48897242, 0x13b00d44, 0x565edf4b, 0x9d96515c, 0x6c26e15f
  .long 0x6e1596c3, 0x2842e4ec, 0x107394fd, 0xc802349f, 0x7bd6641d, 0xc1b5f15a, 0xd19d0b61, 0x7c4431da
  .long 0x2c187739, 0x91f70ba6, 0x43d1201f, 0x1e010f6d, 0x92957075, 0xda517e04, 0x8bd74605, 0xc2f7f89f
  .long 0x597eac6b, 0x9c2d969a, 0x12f69ca7, 0xd5813a80, 0x5d974318, 0x947f9615, 0x7a5204a2, 0xb1a2bcdf
  .long 0xedf60e89, 0x9b98b051, 0x4824af16, 0x7312b70e, 0xa0623ae8, 0xecacfde2, 0x6df2fa4e, 0x234ad84f
  .long 0x7ad2e93c, 0x9e8f3896, 0xc5742516, 0x92d31c6a, 0xfd0cc105, 0x7370a06f, 0xb64b82c4, 0xe60645bc
  .long 0xed994a1a, 0xb426054d, 0x1c845f05, 0xab264256, 0x89477e2d, 0xb320b4b6, 0xae451ab2, 0x7d4a4d78
  .long 0xed2ffe78, 0x23cc003, 0x649337f4, 0xf8288e41, 0x941d5534, 0x6e7fae59, 0xe2ca173, 0x879fd04e
  .long 0xcdad9254, 0xcb0a36dd, 0x617e5de, 0x383e15fa, 0x54e37c58, 0x2fb66702, 0x880643cd, 0x7bb28686
  .long 0xb7f1eb83, 0x33e6e3e6, 0xef8726fd, 0xd52dcd47, 0xe9dcc392, 0x40ca6034, 0xfaf77868, 0x8fee4ace
  .long 0x8a1e4d87, 0xf8bdeab7, 0xbb6e0bbf, 0x92093599, 0x40212a8c, 0x64dbca77, 0x62ef5eb8, 0x3aa57b13
  .long 0xa410745b, 0x507eca89, 0x587e490a, 0xa5e0a135, 0x3d1fed26, 0x7af2db9c, 0xcf33d8eb, 0x88693c58
  .long 0x5589465c, 0x4bdf3312, 0xab12db1b, 0x48f52825, 0xe72ab42e, 0x68f6ea79, 0xd0d2ba34, 0xc459dfc0
  .long 0x99c2859f, 0xc627362c, 0x77a1eb2a, 0x6242c957, 0xb0c19b2b, 0x4e34570f, 0xd27443e2, 0xba8b9088
  .long 0x9c0cbe08, 0x8ad6f558, 0x2e991be6, 0x5398aa9d, 0x66dc95b7, 0x79eb5b66, 0xf1567c90, 0xd14d0285
  .long 0xfcaadbbe, 0xfcd6ad56, 0x6f6a988, 0x311c632f, 0x1bd385c5, 0x865fe469, 0xe69ca16d, 0xdf2a0d50
  .long 0xc2359e6, 0x1c25c979, 0x81401c9, 0xcf885de2, 0xa0fd6767, 0xe153af53, 0xd5fe1941, 0xa0378c4d
  .long 0x93a5a34b, 0x33852cf0, 0x517b09e6, 0x3f26352a, 0x6973b35e, 0x1cdba313, 0xa65adfd2, 0x7b4515d4
  .long 0x2f6201de, 0x52eb9778, 0x313030ca, 0xe473f791, 0xb8a046ae, 0x61f4cb27, 0x93e915a7, 0xd5f29d72
  .long 0x4b2f8b03, 0x7b20862e, 0x679c3f8a, 0xb5dfcb2b, 0x1569389f, 0xcfab0ffd, 0xb79432ba, 0xc23789d9
  .long 0x42ffc9a3, 0xd7c195d8, 0x474c74de, 0xf949cf6e, 0x672a0af4, 0x8064337c, 0xc6f510ed, 0xc5231560
  .long 0x5d056d25, 0xed9bd650, 0xbb424022, 0x9732c359, 0x8d4fd6d5, 0x6eb5ca5c, 0x649933b0, 0x20214fb7
  .long 0x8771a8b, 0x2d4214fa, 0xb33f06bf, 0x37afad37, 0x1cf41c4b, 0xebd94bfc, 0xe21cc3e6, 0x39f89a2d
  .long 0x2aa77228, 0xfbf02c8f, 0x89c710fd, 0x2da012ec, 0x5e30abc5, 0x2264dd6b, 0xa8e191b2, 0xc825341e
  .long 0x3ab5bbfa, 0xbb93fb3c, 0x9584cfe8, 0x7c10ae9b, 0xfd772453, 0x86dd1600, 0x8fc7e1c8, 0x9041c080
  .long 0xdbc3ca25, 0x4a31ae72, 0xe7cc317, 0x84b57c20, 0xd22e3a2a, 0xf93e79f4, 0x709ca129, 0xcaefd37e
  .long 0x7623b92c, 0x12ab9797, 0xf720da38, 0x5e3aa6e7, 0xd1f21b8b, 0xedf17cf, 0xb5487ba, 0x36a7d84b
FASTP_RODATA small_data5883
  .p2align 3, 0x0
Lu_constants:
  .quad 0xffffff
  .quad 0x2fffffe
  .quad 0x20001fd
  .quad 0x1fffffe
  .quad 0x2fffffc
  .quad 0x2fffdfd
  .quad 0x2fffffd
  .quad 0x1fffffd
  .quad 0x20000000000000
  .quad 0xffffff00ffffff
  .quad 0xc0000000005f1fff
  .quad 0xc000000000ff3fff
  .quad 0xc000000000df1fff
  .quad 0xc000000000bf40ff
  .quad 0xc000000000bf2000
  .quad 0xc000000000df3fff
  .quad 0xc0000000001f2000
  .quad 0xc0000000001e5fff
  .quad 0xc0000000005e5f00
  .quad 0x4000300020001
  .quad 0x302010003020100
  .quad 0x1010101010101010
  .quad 0x7070707070707070
  .quad 0x703060205010400
  .quad 0x1fffffff1fffffff
  .quad 0x1000000010000000
  .quad 0x1
  .quad 0x1ffffffe
  .quad 0x1fffffff
  .quad 0x7ffffffc10000000
  .quad 0x400000000
  .quad 0x100000000
  .quad 0x40004fffffffb
  .quad 0x3fffffffffffc
  .quad 0x4fffafffffff7
  .quad 0x4fffffffffffb
  .quad 0xffffffffffff
  .quad 0x4
  .quad 0x20002fffffffd
  .quad 0x1fffffffffffe
  .quad 0x2fffcfffffffb
  .quad 0x2fffffffffffd
  .quad 0x0
  .quad 0x3fffbfffffff9
  .quad 0x30003fffffffc
  .quad 0x5fffffffffffa
  .quad 0x5fff9fffffff5
  .quad 0x50005fffffffa
  .quad 0x7fffffffffff
  .quad 0x7ffffffffffb
  .quad 0x17fffffffffff
  .quad 0x5fffffffffffd
  .quad 0x1fffffffffffa
  .quad 0x1fffffffffffc
  .quad 0x7ffffffffffe
  .quad 0x7ffffffffffd
  .quad 0x4ffffffffffff
  .quad 0x17ffffffffffd
  .quad 0xfffffffffffe
  .quad 0x1fafffffffffe00
  .quad 0x1fbfffffffffe00
  .quad 0x1fcfffffffffe00
  .quad 0x1fdfffffffffe00
  .quad 0xfe7ffffffffe00
  .quad 0xff7ffffffffe00
  .quad 0x800000000000
  .quad 0x1800000000000
  .quad 0x5000000000000
  .quad 0x2000000000000
  .quad 0x3000000000000
  .quad 0x4000000000000
  .quad 0x1fffffffffffe00
  .quad 0xfffffffffffe00
  .quad 0x7ffffffffffc
  .quad 0x4fffffffffffd
  .quad 0x17ffffffffffb
  .quad 0x1fffffffffffd
  .quad 0x3ffffffffffff
  .quad 0xfffffffffffffffc
  .quad 0x1000000000000
  .quad 0x3fffffffffffe
  .quad 0xfffffffffffc
  .quad 0xffffffffffffffff
  .quad 0xfffffffffffffffe
  .quad 0x7ffffffffffa
  .quad 0x1ffffffffffff
  .quad 0x6fffffffffffc
  .quad 0x1fffffffffff9
  .quad 0x5ffffffffffff
  .quad 0x7ffffffffff7
  .quad 0x27fffffffffff
  .quad 0xafffffffffffb
  .quad 0x2fffffffffff5
  .quad 0x2fffffffffffa
  .quad 0x8ffffffffffff
  .quad 0xfffffffffff7
  .quad 0x2fffffffffffe
  .quad 0xafffffffffffa
  .quad 0x3fffffffffffa
  .quad 0xfffffffffffa
  .quad 0x8fffffffffffe
  .quad 0x8
  .quad 0x10
  .quad 0x1000000010
  .quad 0xffffffff00000001
  .quad 0xffffffff
  .quad 0xfffffffffffffff
  .quad 0x7ffffffffff8
  .quad 0x9fffffffffffb
  .quad 0x27ffffffffff6
  .quad 0x2fffffffffffb
  .quad 0x7ffffffffffff
  .quad 0xfffffffffffffffa
  .quad 0x6fffffffffffd
  .quad 0x17ffffffffff9
  .quad 0xfffffffffffffffd
  .quad 0x6000000000000
  .quad 0x10007fffffffdfff
  .quad 0x2000ffffffffdfff
  .quad 0x3fffffffffffc000
  .quad 0x1fffffffffffc000
  .quad 0x2fffffffffffa000
  .quad 0x5fffffffffffa000
  .quad 0x1fffffffffffe000
  .quad 0xfffffffffffe000
  .quad 0xffffffff00000000
  .quad 0x302010003020100
  .quad 0x302010003020100
  .quad 0x7070707070707070
  .quad 0x7070707070707070
  .quad 0x1010101010101010
  .quad 0x1010101010101010
  .quad 0x3ffffffffffffff
  .quad 0x3ffffffffffffff
  .quad 0x3ffffffffffffff
  .quad 0x0
  .quad 0x1
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x1ffffffffffffff0
  .quad 0x1ffffffffffffff8
  .quad 0x1ffffffffffffff8
  .quad 0x0
  .quad 0x1ffffffffffffff
  .quad 0x8090a0b0c0d0e0f
  .quad 0x1020304050607
  .quad 0x3fffffff00000000
  .quad 0x3fffffff
  .quad 0x20000000
  .quad 0x8000000000000
  .quad 0x800000000000000
  .quad 0xfffffffffffff
  .quad 0x1
  .quad 0x1
  .quad 0x4000000
  .quad 0x0
  .quad 0x0
  .quad 0x4000000
  .quad 0x2000000
  .quad 0x400000000000000
  .quad 0x0
  .quad 0x8000000
  .quad 0x0
  .quad 0x8000000
  .quad 0x0
  .quad 0x8000000
  .quad 0x0
  .quad 0x8000000
  .quad 0xf800000000000000
  .quad 0x200000000
  .quad 0x25ffdffbbffdffe2
  .quad 0xffffffffffffffb
  .quad 0xbfffffffffffffc
  .quad 0x3fffffffffffffe
  .quad 0x5ffdffbbffdffea
  .quad 0x17fffffffffffff9
  .quad 0xbb6fb71e91386409
  .quad 0x3bb5c9b8899c47ae
  .quad 0x7fcc0148f709a5d0
  .quad 0x51868783bf2f966b
  .quad 0x1ff
  .quad 0x80
  .quad 0x10001fffffffe
  .quad 0x1fffdfffffffd
  .quad 0x101010101
  .quad 0x10204081
  .quad 0x1f
  .quad 0x7
  .quad 0x20001fffffffe
  .quad 0x1fffdfffffffc
  .quad 0xfe80000000000000
  .quad 0xfdffffffffffffff
  .quad 0x4000000000
  .quad 0xfdfffffffffffffd
  .quad 0xfe00000000000000
  .quad 0xfdfffffffffffffa
  .quad 0xfe312a7dad000044
  .quad 0xfd692afb5a45ffd7
  .quad 0xfe3196fdbe000044
  .quad 0xfd69d1fb7c43ffd8
  .quad 0xfd9746fdbe000048
  .quad 0xfc6259fb7c43ff06
  .quad 0xfe245207b9575104
  .quad 0xfd556be72b6b9629
  .quad 0xfe32e8e353f063c4
  .quad 0xfd6bde827c107ff5
  .quad 0xfdd8c9ea8c1f1f28
  .quad 0xfcc3b0b403119623
  .quad 0xfe30bdfd9c000044
  .quad 0xfd6883fb3847ffd7
  .quad 0xfe31589aad6a7664
  .quad 0xfd69755c4429e615
  .quad 0xfe0bc2ab21c47cb4
  .quad 0xfd2fa64dc3d7916c
  .quad 0xfe32f0a845bbaa34
  .quad 0xfd6be98f65c79ae7
  .quad 0xfe32efbd40f90b54
  .quad 0xfe28ce0055a645d4
  .quad 0xfd6be8237e2d2589
  .quad 0xfd5c25ac23506fed
  .quad 0xfe32f0bdd7163304
  .quad 0xfd6be9af98e66f24
  .quad 0xfe245204e64da6a4
  .quad 0xfdcaaf417c051fc8
  .quad 0xfd556be32db19cd9
  .quad 0xfcadf86aa8581523
  .quad 0x27ffffffffff9
  .quad 0xfffffffffffd
  .quad 0x5fffffffffffe
  .quad 0xfffffffffff9
  .quad 0x27ffffffffffe
  .quad 0x7fffffffffffb
  .quad 0x27ffffffffff8
  .quad 0xfffffffffffb
  .quad 0x6fffffffffffe
  .quad 0x3ff
  .quad 0x1fffff
  .quad 0x7fffffff
  .quad 0x3ffffffffff
  .quad 0xffff
  .quad 0x7ffffff
  .quad 0x1fffffffff
  .quad 0xffff800000000004
  .quad 0xfffe800000000001
  .quad 0xfffb000000000003
  .quad 0xfffe800000000005
  .quad 0xfffe000000000003
  .quad 0xffff800000000002
  .quad 0xfffd000000000003
  .quad 0xffff800000000003
  .quad 0xffff800000000001
  .quad 0xfffc000000000001
  .quad 0x4fffffffffffe
  .quad 0x1001001001001
  .quad 0x100200400801
  .quad 0xfffffffffffffffb
  .quad 0x17ffffffffffa
  .quad 0xf
  .quad 0x1fffffffffffff
  .quad 0x0
  .quad 0xff0000000000
  .quad 0xb0b0b0b0a0a0a0a
  .quad 0xc0c0c0c0b0b0b0b
  .quad 0x804020180402010
  .quad 0x804020180402010
  .quad 0x3f3f3f3f3f3f3f3f
  .quad 0x3f3f3f3f3f3f3f3f
  .quad 0x0
  .quad 0x101010101010101
  .quad 0x8040201008040201
  .quad 0x8040201008040201
  .quad 0x101010101010101
  .quad 0x101010101010101
  .quad 0x202020202020101
  .quad 0x303030303030202
  .quad 0x2010080402018040
  .quad 0x2010080402018040
  .quad 0x202020202020202
  .quad 0x202020202020202
  .quad 0x404040403030303
  .quad 0x505050504040404
  .quad 0x404040404040404
  .quad 0x404040404040404
  .quad 0x606050505050505
  .quad 0x707060606060606
  .quad 0x201804020100804
  .quad 0x201804020100804
  .quad 0x808080808080808
  .quad 0x808080808080808
  .quad 0x707070707070707
  .quad 0x808080808080808
  .quad 0x909090909090808
  .quad 0xa0a0a0a0a0a0909
  .quad 0x2020202020202020
  .quad 0x2020202020202020
  .quad 0x202020202020202
  .quad 0x303030303030303
  .quad 0x404040404040404
  .quad 0x505050505050505
  .quad 0x606060606060606
  .quad 0x707070707070707
  .quad 0x808080808080808
  .quad 0x909090909090909
  .quad 0xa0a0a0a0a0a0a0a
  .quad 0xb0b0b0b0b0b0b0b
  .quad 0xc0c0c0c0c0c0c0c
  .quad 0xd0d0d0d0d0d0d0d
  .quad 0xc0c0c0c0c0b0b0b
  .quad 0xd0d0d0d0d0c0c0c
  .quad 0x1008040201804020
  .quad 0x1008040201804020
  .quad 0x7f7f7f7f7f7f7f7f
  .quad 0x7f7f7f7f7f7f7f7f
  .quad 0x101000000000000
  .quad 0x202010101010101
  .quad 0x202020202020201
  .quad 0x303030303030302
  .quad 0x4020100804020180
  .quad 0x4020100804020180
  .quad 0x605050505050505
  .quad 0x706060606060606
  .quad 0x180402010080402
  .quad 0x180402010080402
  .quad 0x707070707070606
  .quad 0x808080808080707
  .quad 0x909090808080808
  .quad 0xa0a0a0909090909
  .quad 0x402018040201008
  .quad 0x402018040201008
  .quad 0x4040404040404040
  .quad 0x4040404040404040
  .quad 0xb0b0b0a0a0a0a0a
  .quad 0xc0c0c0b0b0b0b0b
  .quad 0x101010101000000
  .quad 0x202020202010101
  .quad 0x303020202020202
  .quad 0x404030303030303
  .quad 0x404040404040403
  .quad 0x505050505050504
  .quad 0x606060605050505
  .quad 0x707070706060606
  .quad 0x807070707070707
  .quad 0x908080808080808
  .quad 0x3030303030303030
  .quad 0x3030303030303030
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x5050505050505050
  .quad 0x5050505050505050
  .quad 0x6060606060606060
  .quad 0x6060606060606060
  .quad 0xff00ff00ff00ff
  .quad 0xff00ff00ff00ff
  .quad 0xff00ff00ff00ff
  .quad 0xff00ff00ff00ff
  .quad 0xff00ff00ff00ff
  .quad 0xff00ff00ff00ff
  .quad 0xff00ff00ff00ff
  .quad 0xffff00ff00ff00ff
  .quad 0x8605040383020100
  .quad 0x8c0b0a0989080706
  .quad 0x3f0000003f
  .quad 0x3f0000003f
  .quad 0x3f0000003f00
  .quad 0x3f0000003f00
  .quad 0x3f0000003f0000
  .quad 0x3f0000003f0000
  .quad 0x3f0000003f000000
  .quad 0x3f0000003f000000
  .quad 0x1f1f1f1f1f1f1f1f
  .quad 0x1f1f1f1f1f1f1f1f
  .quad 0xffffffffffffffff
  .quad 0xffffffffffffffff
  .quad 0xe0e0e0e0e0e0e0e
  .quad 0xf0f0f0f0f0f0f0f
  .quad 0x1
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x0
  .quad 0x60
  .quad 0x0
  .quad 0xc0
  .quad 0x0
  .quad 0x120
  .quad 0xc0
  .quad 0x0
  .quad 0xc0
  .quad 0x60
  .quad 0xc0
  .quad 0xc0
  .quad 0xc0
  .quad 0x120
  .quad 0x180
  .quad 0x0
  .quad 0x180
  .quad 0x60
  .quad 0x240
  .quad 0x0
  .quad 0x240
  .quad 0x60
  .quad 0x300
  .quad 0x0
  .quad 0x300
  .quad 0x60
  .p2align 6, 0x0
Lu_wide:
  .quad 0x8080010080808080, 0x8080090880808080, 0x8080010080808080, 0x8080090880808080
  .quad 0xffdc6ffde0000000, 0xffdc6ffde0000000, 0xffdc6ffde0000000, 0xffdc6ffde0000000
  .quad 0xffcc1ffc30000000, 0xffcc1ffc30000000, 0xffcc1ffc30000000, 0xffcc1ffc30000000
  .quad 0xffdefffde0000019, 0xffdefffde0000019, 0xffdefffde0000019, 0xffdefffde0000019
  .quad 0xffd03ffc30000001, 0xffd03ffc30000001, 0xffd03ffc30000001, 0xffd03ffc30000001
  .quad 0xffc1dfdddffc3077, 0xffc1dfdddffc3077, 0xffc1dfdddffc3077, 0xffc1dfdddffc3077
  .quad 0x9fe21ffc3063, 0x9fe21ffc3063, 0x9fe21ffc3063, 0x9fe21ffc3063
  .quad 0xffafffc3019, 0xffafffc3019, 0xffafffc3019, 0xffafffc3019
  .quad 0xdff1bffde042, 0xdff1bffde042, 0xdff1bffde042, 0xdff1bffde042
  .quad 0xfa7c00db000003d0, 0xfa7c00db000003d0, 0xfa7c00db000003d0, 0xfa7c00db000003d0
  .quad 0x3ff0effde012, 0x3ff0effde012, 0x3ff0effde012, 0x3ff0effde012
  .quad 0xb4fce3ffc2fdd, 0xb4fce3ffc2fdd, 0xb4fce3ffc2fdd, 0xb4fce3ffc2fdd
  .quad 0xdffa20000008, 0xdffa20000008, 0xdffa20000008, 0xdffa20000008
  .quad 0xc02aa003d0530, 0xc02aa003d0530, 0xc02aa003d0530, 0xc02aa003d0530
  .quad 0xfff21ffdc0000072, 0xfff21ffdc0000072, 0xfff21ffdc0000072, 0xfff21ffdc0000072
  .quad 0x5000002d, 0x5000002d, 0x5000002d, 0x5000002d
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffd66ffde0000000, 0xffd66ffde0000000, 0xffd66ffde0000000, 0xffd66ffde0000000
  .quad 0xffc81ffb30000000, 0xffc81ffb30000000, 0xffc81ffb30000000, 0xffc81ffb30000000
  .quad 0xffd8fffde000001d, 0xffd8fffde000001d, 0xffd8fffde000001d, 0xffd8fffde000001d
  .quad 0xffcc3ffb30000006, 0xffcc3ffb30000006, 0xffcc3ffb30000006, 0xffcc3ffb30000006
  .quad 0xffb6dfd9dffb307e, 0xffb6dfd9dffb307e, 0xffb6dfd9dffb307e, 0xffb6dfd9dffb307e
  .quad 0x9fde1ffb3067, 0x9fde1ffb3067, 0x9fde1ffb3067, 0x9fde1ffb3067
  .quad 0xffafffb3019, 0xffafffb3019, 0xffafffb3019, 0xffafffb3019
  .quad 0xdfeebffde047, 0xdfeebffde047, 0xdfeebffde047, 0xdfeebffde047
  .quad 0xfa0c00eb00000430, 0xfa0c00eb00000430, 0xfa0c00eb00000430, 0xfa0c00eb00000430
  .quad 0x3ff1effde012, 0x3ff1effde012, 0x3ff1effde012, 0x3ff1effde012
  .quad 0xc4fca3ffb2fd9, 0xc4fca3ffb2fd9, 0xc4fca3ffb2fd9, 0xc4fca3ffb2fd9
  .quad 0xdffa20000008, 0xdffa20000008, 0xdffa20000008, 0xdffa20000008
  .quad 0xc02ea004d0570, 0xc02ea004d0570, 0xc02ea004d0570, 0xc02ea004d0570
  .quad 0xfff21fffc0000083, 0xfff21fffc0000083, 0xfff21fffc0000083, 0xfff21fffc0000083
  .quad 0x25000002d, 0x25000002d, 0x25000002d, 0x25000002d
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x30003fffffffc, 0x0, 0x30003fffffffc
  .quad 0x0, 0x2fffffffffffd, 0x0, 0x2fffffffffffd
  .quad 0x0, 0x3fffbfffffff9, 0x0, 0x3fffbfffffff9
  .quad 0x0, 0x3fffffffffffc, 0x0, 0x3fffffffffffc
  .quad 0xffb626fb8e000000, 0xffec63bed7800000, 0xffb626fb8e000000, 0xffec63bed7800000
  .quad 0xff96c1f662ff0000, 0xffe25c7e9abf0000, 0xff96c1f662ff0000, 0xffe25c7e9abf0000
  .quad 0xffb9dffb8e000005, 0xffee77fed7800005, 0xffb9dffb8e000005, 0xffee77fed7800005
  .quad 0xff9d33f662ffffc6, 0xffe584fe9abffff9, 0xff9d33f662ffffc6, 0xffe584fe9abffff9
  .quad 0xff7d3dd76df6643a, 0xffdea3714f7e9b0c, 0xff7d3dd76df6643a, 0xffdea3714f7e9b0c
  .quad 0x199e051f66436, 0x6273a07e9b08, 0x199e051f66436, 0x6273a07e9b08
  .quad 0xa0e2dff66370, 0x3e3977fe9ad6, 0xa0e2dff66370, 0x3e3977fe9ad6
  .quad 0xdf11bfc8efa, 0xf777aeffd7b1, 0xdf11bfc8efa, 0xf777aeffd7b1
  .quad 0xf47cc27bb0000be0, 0xfcf7b0880c000280, 0xf47cc27bb0000be0, 0xfcf7b0880c000280
  .quad 0x3af7efb8e5a, 0xd8f149bed790, 0x3af7efb8e5a, 0xd8f149bed790
  .quad 0x1a649b33f662f8, 0x5072384fe9ab8, 0x1a649b33f662f8, 0x5072384fe9ab8
  .quad 0x1ddf72000025, 0x1b7a28800007, 0x1ddf72000025, 0x1b7a28800007
  .quad 0x5c3a5a099dd50, 0xbf13528165740, 0x5c3a5a099dd50, 0xbf13528165740
  .quad 0xffe041f51c010123, 0xfffa7c7baf010043, 0xffe041f51c010123, 0xfffa7c7baf010043
  .quad 0xcff8d50000ce, 0x53fdc3400025, 0xcff8d50000ce, 0x53fdc3400025
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffdcd17e43000000, 0xffe1bfbe8f7e0000, 0xffdcd17e43000000, 0xffe1bfbe8f7e0000
  .quad 0xffd104fc277f0000, 0xffd7e47ce6be0000, 0xffd104fc277f0000, 0xffd7e47ce6be0000
  .quad 0xffdf2ffe43000005, 0xffe3f7fe8f7ee004, 0xffdf2ffe43000005, 0xffe3f7fe8f7ee004
  .quad 0xffd4c1fc277fffeb, 0xffdb54fce6be73f0, 0xffd4c1fc277fffeb, 0xffdb54fce6be73f0
  .quad 0xffc2bae992fc2801, 0xffcbc66c877e852c, 0xffc2bae992fc2801, 0xffcbc66c877e852c
  .quad 0xe0ed0cfc27fd, 0xf56f68817829, 0xe0ed0cfc27fd, 0xf56f68817829
  .quad 0x2724ffc27a9, 0x8d33f7fe57e1, 0x2724ffc27a9, 0x8d33f7fe57e1
  .quad 0x62f785ff4369, 0xf7781f035fd6, 0x62f785ff4369, 0xf7781f035fd6
  .quad 0xfb01e13038000520, 0xfbcf3102cc18c460, 0xfb01e13038000520, 0xfbcf3102cc18c460
  .quad 0x49e0ad7e4323, 0xa4e705bfd39b, 0x49e0ad7e4323, 0xa4e705bfd39b
  .quad 0x9cc52c1fc2778, 0x7db1954fc84b9, 0x9cc52c1fc2778, 0x7db1954fc84b9
  .quad 0xaf59d00000c, 0x957770807e0a, 0xaf59d00000c, 0x957770807e0a
  .quad 0xe61d6103d8d70, 0x84193a860c8a0, 0xe61d6103d8d70, 0x84193a860c8a0
  .quad 0xfff604f886010081, 0xfff8bc791f03446b, 0xfff604f886010081, 0xfff8bc791f03446b
  .quad 0x67fae4800053, 0x4bfb5742d042, 0x67fae4800053, 0x4bfb5742d042
  .quad 0x2000000000000, 0x0, 0x2000000000000, 0x0
  .quad 0x2, 0x0, 0x2, 0x0
  .quad 0x2, 0x0, 0x2, 0x0
  .quad 0x2, 0x0, 0x2, 0x0
  .quad 0x2, 0x0, 0x2, 0x0
  .quad 0x2, 0x0, 0x2, 0x0
  .quad 0x2, 0x0, 0x2, 0x0
  .quad 0x2, 0x0, 0x2, 0x0
  .quad 0xffb626fb8e000000, 0xffdc6330b8e50000, 0xffb626fb8e000000, 0xffdc6330b8e50000
  .quad 0xff96c1f662ff0000, 0xffcc0f631ac90000, 0xff96c1f662ff0000, 0xffcc0f631ac90000
  .quad 0xffb9dffb8e000005, 0xffdef356054f171c, 0xffb9dffb8e000005, 0xffdef356054f171c
  .quad 0xff9d33f662ffffc6, 0xffd02fc700e3a0ba, 0xff9d33f662ffffc6, 0xffd02fc700e3a0ba
  .quad 0xff7d3dd76df6643a, 0xffc232b9a69ba6c5, 0xff7d3dd76df6643a, 0xffc232b9a69ba6c5
  .quad 0x199e051f66436, 0x10a83ddccb35f, 0x199e051f66436, 0x10a83ddccb35f
  .quad 0xa0e2dff66370, 0x782abc64b032, 0xa0e2dff66370, 0x782abc64b032
  .quad 0xdf11bfc8efa, 0x8817ee0a208b, 0xdf11bfc8efa, 0x8817ee0a208b
  .quad 0xf47cc27bb0000be0, 0xfa74a43e4b1825b0, 0xf47cc27bb0000be0, 0xfa74a43e4b1825b0
  .quad 0x3af7efb8e5a, 0x6801db65cbaf, 0x3af7efb8e5a, 0x6801db65cbaf
  .quad 0x1a649b33f662f8, 0xb5531dca267ff, 0x1a649b33f662f8, 0xb5531dca267ff
  .quad 0x1ddf72000025, 0x812719a96464, 0x1ddf72000025, 0x812719a96464
  .quad 0x5c3a5a099dd50, 0x9745a4efb40c0, 0x5c3a5a099dd50, 0x9745a4efb40c0
  .quad 0xffe041f51c010123, 0xfff2c3ecc092c2e1, 0xffe041f51c010123, 0xfff2c3ecc092c2e1
  .quad 0xcff8d50000ce, 0xa38b6a9d6e4d, 0xcff8d50000ce, 0xa38b6a9d6e4d
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffe2bd2d47500000, 0xffe2c9c49a0c0000, 0xffe2bd2d47500000, 0xffe2c9c49a0c0000
  .quad 0xffd947a7d31d0000, 0xffd95814cd090000, 0xffd947a7d31d0000, 0xffd95814cd090000
  .quad 0xffe4ed6388308571, 0xffe4f9db3facb1f4, 0xffe4ed6388308571, 0xffe4f9db3facb1f4
  .quad 0xffdca8379735c332, 0xffdcb847bd6b25e2, 0xffdca8379735c332, 0xffdcb847bd6b25e2
  .quad 0xffcd8e7873a2907b, 0xffcdc5f0027c4268, 0xffcd8e7873a2907b, 0xffcdc5f0027c4268
  .quad 0xf1720f28d38e, 0x111786b807070, 0xf1720f28d38e, 0x111786b807070
  .quad 0x21773f391ccd, 0xb70fa56c127c, 0x21773f391ccd, 0xb70fa56c127c
  .quad 0x35a2bdbf62e2, 0x66c05ae4dda4, 0x35a2bdbf62e2, 0x66c05ae4dda4
  .quad 0xfbea9ce10fc30bb0, 0xfbef897e54b4a4b0, 0xfbea9ce10fc30bb0, 0xfbef897e54b4a4b0
  .quad 0xe8b91a87bae4, 0xcd03d630c0a0, 0xe8b91a87bae4, 0xcd03d630c0a0
  .quad 0x777ce36c3e9f4, 0x7726feb2a7842, 0x777ce36c3e9f4, 0x7726feb2a7842
  .quad 0xbd82ffc9c53, 0x157508b65d38, 0xbd82ffc9c53, 0x157508b65d38
  .quad 0x8f48cfafca270, 0x6e6a5f9197900, 0x8f48cfafca270, 0x6e6a5f9197900
  .quad 0xfff939ec4763f774, 0xfff92d66091e89a9, 0xfff939ec4763f774, 0xfff92d66091e89a9
  .quad 0xd95eb38174eb, 0xfd3548d30930, 0xd95eb38174eb, 0xfd3548d30930
  .quad 0x0, 0x3000000000000, 0x0, 0x3000000000000
  .quad 0x0, 0x3, 0x0, 0x3
  .quad 0x0, 0x3, 0x0, 0x3
  .quad 0x0, 0x3, 0x0, 0x3
  .quad 0x0, 0x3, 0x0, 0x3
  .quad 0x0, 0x3, 0x0, 0x3
  .quad 0x0, 0x3, 0x0, 0x3
  .quad 0x0, 0x3, 0x0, 0x3
  .quad 0xffe1bfbe8f7e0000, 0xffe1bfbe8f7e0000, 0xffe1bfbe8f7e0000, 0xffe1bfbe8f7e0000
  .quad 0xffd7e47ce6be0000, 0xffd7e47ce6be0000, 0xffd7e47ce6be0000, 0xffd7e47ce6be0000
  .quad 0xffe3f7fe8f7ee004, 0xffe3f7fe8f7ee004, 0xffe3f7fe8f7ee004, 0xffe3f7fe8f7ee004
  .quad 0xffdb54fce6be73f0, 0xffdb54fce6be73f0, 0xffdb54fce6be73f0, 0xffdb54fce6be73f0
  .quad 0xffcbc66c877e852c, 0xffcbc66c877e852c, 0xffcbc66c877e852c, 0xffcbc66c877e852c
  .quad 0xf56f68817829, 0xf56f68817829, 0xf56f68817829, 0xf56f68817829
  .quad 0x8d33f7fe57e1, 0x8d33f7fe57e1, 0x8d33f7fe57e1, 0x8d33f7fe57e1
  .quad 0xf7781f035fd6, 0xf7781f035fd6, 0xf7781f035fd6, 0xf7781f035fd6
  .quad 0xfbcf3102cc18c460, 0xfbcf3102cc18c460, 0xfbcf3102cc18c460, 0xfbcf3102cc18c460
  .quad 0xa4e705bfd39b, 0xa4e705bfd39b, 0xa4e705bfd39b, 0xa4e705bfd39b
  .quad 0x7db1954fc84b9, 0x7db1954fc84b9, 0x7db1954fc84b9, 0x7db1954fc84b9
  .quad 0x957770807e0a, 0x957770807e0a, 0x957770807e0a, 0x957770807e0a
  .quad 0x84193a860c8a0, 0x84193a860c8a0, 0x84193a860c8a0, 0x84193a860c8a0
  .quad 0xfff8bc791f03446b, 0xfff8bc791f03446b, 0xfff8bc791f03446b, 0xfff8bc791f03446b
  .quad 0x4bfb5742d042, 0x4bfb5742d042, 0x4bfb5742d042, 0x4bfb5742d042
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffe209fe94000000, 0xffdd9bff5a000000, 0xffe209fe94000000, 0xffdd9bff5a000000
  .quad 0xffd84bfcf2000000, 0xffd23ffd4c000000, 0xffd84bfcf2000000, 0xffd23ffd4c000000
  .quad 0xffe43ffe94000019, 0xffdff5ff5a00001d, 0xffe43ffe94000019, 0xffdff5ff5a00001d
  .quad 0xffdbb7fcf200000b, 0xffd5f3fd4c00000d, 0xffdbb7fcf200000b, 0xffd5f3fd4c00000d
  .quad 0xffcc53e203fcf252, 0xffc3d1dbb5fcf25f, 0xffcc53e203fcf252, 0xffc3d1dbb5fcf25f
  .quad 0xfbe4dbfcf23f, 0x7ddd01fcf248, 0xfbe4dbfcf23f, 0x7ddd01fcf248
  .quad 0x75fe6ffcf20c, 0xffc69fcf20d, 0x75fe6ffcf20c, 0xffc69fcf20d
  .quad 0x63f027fe9428, 0x7ecebff002c, 0x63f027fe9428, 0x7ecebff002c
  .quad 0xfbd1808020000290, 0xfb20c098dffa62f0, 0xfbd1808020000290, 0xfb20c098dffa62f0
  .quad 0x97fa19fe9408, 0x3bfa45ff0008, 0x97fa19fe9408, 0x3bfa45ff0008
  .quad 0x7bdd9b7fcf1e0, 0x96dd33ffd4bd9, 0x7bdd9b7fcf1e0, 0x96dd33ffd4bd9
  .quad 0xc3fd3c000004, 0xc7fd00000004, 0xc3fd3c000004, 0xc7fd00000004
  .quad 0x4823ac030e370, 0xac273c030e410, 0x4823ac030e370, 0xac273c030e410
  .quad 0xfff8ec0128000058, 0xfff5fbfee8005a65, 0xfff8ec0128000058, 0xfff5fbfee8005a65
  .quad 0xb0035e000014, 0x480142005a16, 0xb0035e000014, 0x480142005a16
  .quad 0x3000000000000, 0x0, 0x3000000000000, 0x0
  .quad 0x3, 0x0, 0x3, 0x0
  .quad 0x3, 0x0, 0x3, 0x0
  .quad 0x3, 0x0, 0x3, 0x0
  .quad 0x3, 0x0, 0x3, 0x0
  .quad 0x3, 0x0, 0x3, 0x0
  .quad 0x3, 0x0, 0x3, 0x0
  .quad 0x3, 0x0, 0x3, 0x0
  .quad 0xffcdf215e1d10000, 0xffbabfc3677e0000, 0xffcdf215e1d10000, 0xffbabfc3677e0000
  .quad 0xffb7edf9cb6f0000, 0xff9e547d7ac00000, 0xffb7edf9cb6f0000, 0xff9e547d7ac00000
  .quad 0xffd0f240038ca869, 0xffbe6403677e0063, 0xffd0f240038ca869, 0xffbe6403677e0063
  .quad 0xffbcee68310c86ee, 0xffa49cfd7ac0004e, 0xffbcee68310c86ee, 0xffa49cfd7ac0004e
  .quad 0xffa776cc6c7e695b, 0xff854f14377deb59, 0xffa776cc6c7e695b, 0xff854f14377deb59
  .quad 0x909f6ac586a0, 0xf60d6881eb06, 0x909f6ac586a0, 0xf60d6881eb06
  .quad 0x1d635091941b, 0x1a3d7ffdeaac, 0x1d635091941b, 0x1a3d7ffdeaac
  .quad 0x1448adfb74e1, 0x4f473700d77a, 0x1448adfb74e1, 0x4f473700d77a
  .quad 0xf82f3fad503fc4b0, 0xf566304dcbd702e0, 0xf82f3fad503fc4b0, 0xf566304dcbd702e0
  .quad 0x77a0ac4e17e5, 0x411b61c0d768, 0x77a0ac4e17e5, 0x411b61c0d768
  .quad 0x1105904b314bde, 0x180edd7cfe7a32, 0x1105904b314bde, 0x180edd7cfe7a32
  .quad 0xdd107ef328f2, 0xb3882880fff7, 0xdd107ef328f2, 0xb3882880fff7
  .quad 0xb6c90d2f35c50, 0xa760ba8915b20, 0xb6c90d2f35c50, 0xa760ba8915b20
  .quad 0xffeb3e1ce0d11480, 0xffe4ec85430290a5, 0xffeb3e1ce0d11480, 0xffe4ec85430290a5
  .quad 0x3db17b5daeed, 0xa408e7428fd1, 0x3db17b5daeed, 0xa408e7428fd1
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffa47810b1ca0000, 0xffbcc84af7db0000, 0xffa47810b1ca0000, 0xffbcc84af7db0000
  .quad 0xff831bcb5e500000, 0xffa4db0c62d40000, 0xff831bcb5e500000, 0xffa4db0c62d40000
  .quad 0xffa893e3b1ca1858, 0xffc0251e16db9950, 0xffa893e3b1ca1858, 0xffc0251e16db9950
  .quad 0xff8a53715e50d324, 0xffaa94dcbfd4fa05, 0xff8a53715e50d324, 0xffaa94dcbfd4fa05
  .quad 0xff5c9dd748279aeb, 0xff886f0087e959a0, 0xff5c9dd748279aeb, 0xff886f0087e959a0
  .quad 0x106da1663c371, 0xafe913fefa53, 0x106da1663c371, 0xafe913fefa53
  .quad 0x2b2db19ddad7, 0x36a7dc85eff4, 0x2b2db19ddad7, 0x36a7dc85eff4
  .quad 0x34b9d64ab66c, 0xa0cf692a3dc8, 0x34b9d64ab66c, 0xa0cf692a3dc8
  .quad 0xf2582d1cd0aade00, 0xf61fa5d153bcf0d0, 0xf2582d1cd0aade00, 0xf61fa5d153bcf0d0
  .quad 0x77291df4573f, 0xac85d819ca2, 0x77291df4573f, 0xac85d819ca2
  .quad 0x1fb53b1b71e73f, 0x1633c7966306da, 0x1fb53b1b71e73f, 0x1633c7966306da
  .quad 0x3017ffa6a173, 0x5380da573d75, 0x3017ffa6a173, 0x5380da573d75
  .quad 0x8d2d3f119050, 0x3dbfc7a7ece30, 0x8d2d3f119050, 0x3dbfc7a7ece30
  .quad 0xffdbdc0065d3d781, 0xffe7177bb692af17, 0xffdbdc0065d3d781, 0xffe7177bb692af17
  .quad 0xa45e81a603ab, 0x5daeb664d390, 0xa45e81a603ab, 0x5daeb664d390
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x2
  .quad 0xffd8533ed4890000, 0xffe0982859c60000, 0xffd8533ed4890000, 0xffe0982859c60000
  .quad 0xffcac5f526f70000, 0xffd64c5e4b220000, 0xffcac5f526f70000, 0xffd64c5e4b220000
  .quad 0xffdad3c00984a780, 0xffe2d89cadb54837, 0xffdad3c00984a780, 0xffe2d89cadb54837
  .quad 0xffcec750cd93c74d, 0xffd9cd97634e0e66, 0xffcec750cd93c74d, 0xffd9cd97634e0e66
  .quad 0xffba97643631b756, 0xffc9d338f44b5762, 0xffba97643631b756, 0xffc9d338f44b5762
  .quad 0xea88353b3049, 0x11d326764f088, 0xea88353b3049, 0x11d326764f088
  .quad 0xb90b14a47e00, 0xd631f019509b, 0xb90b14a47e00, 0xd631f019509b
  .quad 0xefd4e5a59081, 0xc1bbbfd45f05, 0xefd4e5a59081, 0xc1bbbfd45f05
  .quad 0xfa5874445e9d1c70, 0xfb9e4c02e0dc5ed0, 0xfa5874445e9d1c70, 0xfb9e4c02e0dc5ed0
  .quad 0x446e600d7a7f, 0xea1cb385f2a9, 0x446e600d7a7f, 0xea1cb385f2a9
  .quad 0xb92b000b8f7c1, 0x8509c4521fef8, 0xb92b000b8f7c1, 0x8509c4521fef8
  .quad 0x9b0b6fbf785b, 0x95214cb2fc19, 0x9b0b6fbf785b, 0x95214cb2fc19
  .quad 0xfb662f12936c0, 0x2f5e1dcbf6610, 0xfb662f12936c0, 0x2f5e1dcbf6610
  .quad 0xfff31a2338ff51db, 0xfff82ac368426b94, 0xfff31a2338ff51db, 0xfff82ac368426b94
  .quad 0x18ca12e3bf3d, 0xa98c908ab0e1, 0x18ca12e3bf3d, 0xa98c908ab0e1
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffe6968946200000, 0xffe6968946200000, 0xffe6968946200000, 0xffe6968946200000
  .quad 0xffda4a46db390000, 0xffda4a46db390000, 0xffda4a46db390000, 0xffda4a46db390000
  .quad 0xffe8d7002053d31c, 0xffe8d7002053d31c, 0xffe8d7002053d31c, 0xffe8d7002053d31c
  .quad 0xffddcb8784074282, 0xffddcb8784074282, 0xffddcb8784074282, 0xffddcb8784074282
  .quad 0xffd511ba99b4d621, 0xffd511ba99b4d621, 0xffd511ba99b4d621, 0xffd511ba99b4d621
  .quad 0x15ec2fee772c1, 0x15ec2fee772c1, 0x15ec2fee772c1, 0x15ec2fee772c1
  .quad 0x9f6be69bee63, 0x9f6be69bee63, 0x9f6be69bee63, 0x9f6be69bee63
  .quad 0x993e47f50f, 0x993e47f50f, 0x993e47f50f, 0x993e47f50f
  .quad 0xfc01fc40e06dcb10, 0xfc01fc40e06dcb10, 0xfc01fc40e06dcb10, 0xfc01fc40e06dcb10
  .quad 0x58ede2f66bc8, 0x58ede2f66bc8, 0x58ede2f66bc8, 0x58ede2f66bc8
  .quad 0x7515dd691ceab, 0x7515dd691ceab, 0x7515dd691ceab, 0x7515dd691ceab
  .quad 0xcb60667ec69a, 0xcb60667ec69a, 0xcb60667ec69a, 0xcb60667ec69a
  .quad 0xf64811a8baa70, 0xf64811a8baa70, 0xf64811a8baa70, 0xf64811a8baa70
  .quad 0xfff7f5a307a9b382, 0xfff7f5a307a9b382, 0xfff7f5a307a9b382, 0xfff7f5a307a9b382
  .quad 0x74649f524b04, 0x74649f524b04, 0x74649f524b04, 0x74649f524b04
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffd75a2368a70000, 0xffe6abf762f40000, 0xffd75a2368a70000, 0xffe6abf762f40000
  .quad 0xffc9693df4490000, 0xffdec16af7480000, 0xffc9693df4490000, 0xffdec16af7480000
  .quad 0xffd9e28a394a336e, 0xffe8bdfeb9212b65, 0xffd9e28a394a336e, 0xffe8bdfeb9212b65
  .quad 0xffcd7a408aa9cf5e, 0xffe1e57b5e836c49, 0xffcd7a408aa9cf5e, 0xffe1e57b5e836c49
  .quad 0xffb88f81e2fea01d, 0xffd48b63918781a9, 0xffb88f81e2fea01d, 0xffd48b63918781a9
  .quad 0xa6d7cd310ff4, 0xc727319519bb, 0xa6d7cd310ff4, 0xc727319519bb
  .quad 0x16f78024d959, 0x5c8571baac1c, 0x16f78024d959, 0x5c8571baac1c
  .quad 0x13398762c997, 0xd874f2dc089, 0x13398762c997, 0xd874f2dc089
  .quad 0xfa23d9ff24ee81b0, 0xfc844f89e5ef4450, 0xfa23d9ff24ee81b0, 0xfc844f89e5ef4450
  .quad 0xc61cb2520c97, 0x20baff3f708b, 0xc61cb2520c97, 0x20baff3f708b
  .quad 0xbf44a04e6595f, 0x5eab76409dbed, 0xbf44a04e6595f, 0x5eab76409dbed
  .quad 0xe4526c4b9895, 0xecccf8cc1013, 0xe4526c4b9895, 0xecccf8cc1013
  .quad 0x22313a3535dc0, 0xef414e30fbaa0, 0x22313a3535dc0, 0xef414e30fbaa0
  .quad 0xfff31de1bdf7c220, 0xfffa9e3407f50938, 0xfff31de1bdf7c220, 0xfffa9e3407f50938
  .quad 0xce1affdc317, 0x7a25b2c0f2ec, 0xce1affdc317, 0x7a25b2c0f2ec
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffe2b9f38ef90000, 0xffe4d20a41230000, 0xffe2b9f38ef90000, 0xffe4d20a41230000
  .quad 0xffd94356bd190000, 0xffdc2e01432e0000, 0xffd94356bd190000, 0xffdc2e01432e0000
  .quad 0xffe4ea37c1cca8f2, 0xffe6f235010227fd, 0xffe4ea37c1cca8f2, 0xffe6f235010227fd
  .quad 0xffdca40b6e745bf1, 0xffdf6e6e8b7d28ca, 0xffdca40b6e745bf1, 0xffdf6e6e8b7d28ca
  .quad 0xffcdf9c5cf035ddd, 0xffd1520bedc2c358, 0xffcdf9c5cf035ddd, 0xffd1520bedc2c358
  .quad 0x162b120646892, 0xebf4cc2cc8ab, 0x162b120646892, 0xebf4cc2cc8ab
  .quad 0xafd1d1dec295, 0xd8344ebf38b3, 0xafd1d1dec295, 0xd8344ebf38b3
  .quad 0x9b8d6e6e75f5, 0x5e1641cea565, 0x9b8d6e6e75f5, 0x5e1641cea565
  .quad 0xfbf08053b22eeef0, 0xfc3fdbb3a96f9280, 0xfbf08053b22eeef0, 0xfc3fdbb3a96f9280
  .quad 0xdee58ce52f95, 0x2354b251ad79, 0xdee58ce52f95, 0x2354b251ad79
  .quad 0x77920d9040253, 0x6a5bb2bcbc6ca, 0x77920d9040253, 0x6a5bb2bcbc6ca
  .quad 0xbb54c880ee37, 0x1a66bda9aba3, 0xbb54c880ee37, 0x1a66bda9aba3
  .quad 0x2e798911f2ca0, 0x1bb1ad4ec6400, 0x2e798911f2ca0, 0x1bb1ad4ec6400
  .quad 0xfff8e794cfc0adb7, 0xfff9f44c6f1949a8, 0xfff8e794cfc0adb7, 0xfff9f44c6f1949a8
  .quad 0x86e24ea98462, 0xb3e146f4e089, 0x86e24ea98462, 0xb3e146f4e089
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffe6abfe09b60000, 0xffdc82fd320b0000, 0xffe6abfe09b60000, 0xffdc82fd320b0000
  .quad 0xffdec165478b0000, 0xffd09a82becc0000, 0xffdec165478b0000, 0xffd09a82becc0000
  .quad 0xffe8be05a3c8d169, 0xffdee35f9a745068, 0xffe8be05a3c8d169, 0xffdee35f9a745068
  .quad 0xffe1e577975e0cc0, 0xffd45b77259048c5, 0xffe1e577975e0cc0, 0xffd45b77259048c5
  .quad 0xffd4f7e5add77929, 0xffc19dc30b9222c2, 0xffd4f7e5add77929, 0xffc19dc30b9222c2
  .quad 0x1339ca423a2fc, 0x5387020d3bbf, 0x1339ca423a2fc, 0x5387020d3bbf
  .quad 0x6f0c75b4c3f9, 0xa4f8f80f290, 0x6f0c75b4c3f9, 0xa4f8f80f290
  .quad 0x729ce446fb3e, 0xa548aff32f5f, 0x729ce446fb3e, 0xa548aff32f5f
  .quad 0xfc8aa0765808dba0, 0xfafa1e8270d43670, 0xfc8aa0765808dba0, 0xfafa1e8270d43670
  .quad 0x263e1d75640f, 0xe40d782eb4f7, 0x263e1d75640f, 0xe40d782eb4f7
  .quad 0x5eab527192a7c, 0x9ebf4371b0c7d, 0x5eab527192a7c, 0x9ebf4371b0c7d
  .quad 0x487affc6b463, 0xae5f05019e27, 0x487affc6b463, 0xae5f05019e27
  .quad 0x82a9a47294370, 0x8127557644d10, 0x82a9a47294370, 0x8127557644d10
  .quad 0xfffa392fd5e9c9ca, 0xfff60624b94b2e6b, 0xfffa392fd5e9c9ca, 0xfff60624b94b2e6b
  .quad 0x151f981e56ed, 0x4532b2e94dcb, 0x151f981e56ed, 0x4532b2e94dcb
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffe6ac26692f0000, 0xffe6ac26692f0000, 0xffe6ac26692f0000, 0xffe6ac26692f0000
  .quad 0xffdec199f85e0000, 0xffdec199f85e0000, 0xffdec199f85e0000, 0xffdec199f85e0000
  .quad 0xffe8be2da2fb5cbd, 0xffe8be2da2fb5cbd, 0xffe8be2da2fb5cbd, 0xffe8be2da2fb5cbd
  .quad 0xffe1e5ab26017081, 0xffe1e5ab26017081, 0xffe1e5ab26017081, 0xffe1e5ab26017081
  .quad 0xffd4e70a17419750, 0xffd4e70a17419750, 0xffd4e70a17419750, 0xffd4e70a17419750
  .quad 0x12275dbbb466c, 0x12275dbbb466c, 0x12275dbbb466c, 0x12275dbbb466c
  .quad 0xe98a0bf6d08d, 0xe98a0bf6d08d, 0xe98a0bf6d08d, 0xe98a0bf6d08d
  .quad 0xfb31d975a7b, 0xfb31d975a7b, 0xfb31d975a7b, 0xfb31d975a7b
  .quad 0xfc8477cd6cb8ee80, 0xfc8477cd6cb8ee80, 0xfc8477cd6cb8ee80, 0xfc8477cd6cb8ee80
  .quad 0x277d9636fa34, 0x277d9636fa34, 0x277d9636fa34, 0x277d9636fa34
  .quad 0x5eaa3f0054ff6, 0x5eaa3f0054ff6, 0x5eaa3f0054ff6, 0x5eaa3f0054ff6
  .quad 0x486e6837b45e, 0x486e6837b45e, 0x486e6837b45e, 0x486e6837b45e
  .quad 0x9300727470000, 0x9300727470000, 0x9300727470000, 0x9300727470000
  .quad 0xfffa9b279dd86371, 0xfffa9b279dd86371, 0xfffa9b279dd86371, 0xfffa9b279dd86371
  .quad 0x7718823c2c8c, 0x7718823c2c8c, 0x7718823c2c8c, 0x7718823c2c8c
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffe3c77eaf000000, 0xffe3c77eaf000000, 0xffe3c77eaf000000, 0xffe3c77eaf000000
  .quad 0xffdab8fd357f0000, 0xffdab8fd357f0000, 0xffdab8fd357f0000, 0xffdab8fd357f0000
  .quad 0xffe5effeaf000005, 0xffe5effeaf000005, 0xffe5effeaf000005, 0xffe5effeaf000005
  .quad 0xffde09fd357ffff2, 0xffde09fd357ffff2, 0xffde09fd357ffff2, 0xffde09fd357ffff2
  .quad 0xffcf46ec9efd35e2, 0xffcf46ec9efd35e2, 0xffcf46ec9efd35e2, 0xffcf46ec9efd35e2
  .quad 0xc4ef40fd35de, 0xc4ef40fd35de, 0xc4ef40fd35de, 0xc4ef40fd35de
  .quad 0x7c74effd359d, 0x7c74effd359d, 0x7c74effd359d, 0x7c74effd359d
  .quad 0xeef85dffaf4f, 0xeef85dffaf4f, 0xeef85dffaf4f, 0xeef85dffaf4f
  .quad 0xfc1f60f0180003f0, 0xfc1f60f0180003f0, 0xfc1f60f0180003f0, 0xfc1f60f0180003f0
  .quad 0xb1e9937eaf19, 0xb1e9937eaf19, 0xb1e9937eaf19, 0xb1e9937eaf19
  .quad 0x70e5c09fd3578, 0x70e5c09fd3578, 0x70e5c09fd3578, 0x70e5c09fd3578
  .quad 0x36f951000008, 0x36f951000008, 0x36f951000008, 0x36f951000008
  .quad 0x7e18a502cac20, 0x7e18a502cac20, 0x7e18a502cac20, 0x7e18a502cac20
  .quad 0xfff9f8f95e010064, 0xfff9f8f95e010064, 0xfff9f8f95e010064, 0xfff9f8f95e010064
  .quad 0xa7fb8680003c, 0xa7fb8680003c, 0xa7fb8680003c, 0xa7fb8680003c
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffec63bed7800000, 0xffec63bed7800000, 0xffec63bed7800000, 0xffec63bed7800000
  .quad 0xffe25c7e9abf0000, 0xffe25c7e9abf0000, 0xffe25c7e9abf0000, 0xffe25c7e9abf0000
  .quad 0xffee77fed7800005, 0xffee77fed7800005, 0xffee77fed7800005, 0xffee77fed7800005
  .quad 0xffe584fe9abffff9, 0xffe584fe9abffff9, 0xffe584fe9abffff9, 0xffe584fe9abffff9
  .quad 0xffde63716f7e9b0c, 0xffde63716f7e9b0c, 0xffde63716f7e9b0c, 0xffde63716f7e9b0c
  .quad 0x2273c07e9b08, 0x2273c07e9b08, 0x2273c07e9b08, 0x2273c07e9b08
  .quad 0x1e3997fe9ad6, 0x1e3997fe9ad6, 0x1e3997fe9ad6, 0x1e3997fe9ad6
  .quad 0xd777aeffd7b1, 0xd777aeffd7b1, 0xd777aeffd7b1, 0xd777aeffd7b1
  .quad 0xfcf5b0880c000280, 0xfcf5b0880c000280, 0xfcf5b0880c000280, 0xfcf5b0880c000280
  .quad 0xd8f149bed78f, 0xd8f149bed78f, 0xd8f149bed78f, 0xd8f149bed78f
  .quad 0x5072384fe9ab8, 0x5072384fe9ab8, 0x5072384fe9ab8, 0x5072384fe9ab8
  .quad 0xfb7a08800007, 0xfb7a08800007, 0xfb7a08800007, 0xfb7a08800007
  .quad 0x7f13328165740, 0x7f13328165740, 0x7f13328165740, 0x7f13328165740
  .quad 0xfffa3c7baf010043, 0xfffa3c7baf010043, 0xfffa3c7baf010043, 0xfffa3c7baf010043
  .quad 0x33fdc3400025, 0x33fdc3400025, 0x33fdc3400025, 0x33fdc3400025
  .quad 0x2000000000000, 0x2000000000000, 0x2000000000000, 0x2000000000000
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0xffdb13fe28000000, 0xffdb13fe28000000, 0xffdb13fe28000000, 0xffdb13fe28000000
  .quad 0xffce97fbe4000000, 0xffce97fbe4000000, 0xffce97fbe4000000, 0xffce97fbe4000000
  .quad 0xffdd7ffe28000019, 0xffdd7ffe28000019, 0xffdd7ffe28000019, 0xffdd7ffe28000019
  .quad 0xffd26ffbe4000005, 0xffd26ffbe4000005, 0xffd26ffbe4000005, 0xffd26ffbe4000005
  .quad 0xffbf67dea7fbe471, 0xffbf67dea7fbe471, 0xffbf67dea7fbe471, 0xffbf67dea7fbe471
  .quad 0xb7e257fbe45e, 0xb7e257fbe45e, 0xb7e257fbe45e, 0xb7e257fbe45e
  .quad 0x4bfb7ffbe418, 0x4bfb7ffbe418, 0x4bfb7ffbe418, 0x4bfb7ffbe418
  .quad 0x27ef4ffe2841, 0x27ef4ffe2841, 0x27ef4ffe2841, 0x27ef4ffe2841
  .quad 0xfab900c0400003c0, 0xfab900c0400003c0, 0xfab900c0400003c0, 0xfab900c0400003c0
  .quad 0x2ff233fe2811, 0x2ff233fe2811, 0x2ff233fe2811, 0x2ff233fe2811
  .quad 0xa7bd06ffbe3e0, 0xa7bd06ffbe3e0, 0xa7bd06ffbe3e0, 0xa7bd06ffbe3e0
  .quad 0xe7f9d8000008, 0xe7f9d8000008, 0xe7f9d8000008, 0xe7f9d8000008
  .quad 0x5028b8041c4c0, 0x5028b8041c4c0, 0x5028b8041c4c0, 0x5028b8041c4c0
  .quad 0xfff5980050000075, 0xfff5980050000075, 0xfff5980050000075, 0xfff5980050000075
  .quad 0xc002bc000029, 0xc002bc000029, 0xc002bc000029, 0xc002bc000029
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffdd077ee5000000, 0xffdd077ee5000000, 0xffdd077ee5000000, 0xffdd077ee5000000
  .quad 0xffd170fcc9800000, 0xffd170fcc9800000, 0xffd170fcc9800000, 0xffd170fcc9800000
  .quad 0xffdf65fee500001a, 0xffdf65fee500001a, 0xffdf65fee500001a, 0xffdf65fee500001a
  .quad 0xffd52dfcc9800008, 0xffd52dfcc9800008, 0xffd52dfcc9800008, 0xffd52dfcc9800008
  .quad 0xffc360ddf0fc93e6, 0xffc360ddf0fc93e6, 0xffc360ddf0fc93e6, 0xffc360ddf0fc93e6
  .quad 0x11ae026fc93d2, 0x11ae026fc93d2, 0x11ae026fc93d2, 0x11ae026fc93d2
  .quad 0xa87badfc9392, 0xa87badfc9392, 0xa87badfc9392, 0xa87badfc9392
  .quad 0x1eedf9feaf37, 0x1eedf9feaf37, 0x1eedf9feaf37, 0x1eedf9feaf37
  .quad 0xfb0b20a4f7fca350, 0xfb0b20a4f7fca350, 0xfb0b20a4f7fca350, 0xfb0b20a4f7fca350
  .quad 0xddf5657eaf0d, 0xddf5657eaf0d, 0xddf5657eaf0d, 0xddf5657eaf0d
  .quad 0x9a852c1fcc95e, 0x9a852c1fcc95e, 0x9a852c1fcc95e, 0x9a852c1fcc95e
  .quad 0xe6fb31000006, 0xe6fb31000006, 0xe6fb31000006, 0xe6fb31000006
  .quad 0x7a26b1036cc50, 0x7a26b1036cc50, 0x7a26b1036cc50, 0x7a26b1036cc50
  .quad 0xfff62cff8a00366b, 0xfff62cff8a00366b, 0xfff62cff8a00366b, 0xfff62cff8a00366b
  .quad 0x9001e8803620, 0x9001e8803620, 0x9001e8803620, 0x9001e8803620
  .quad 0x2000000000000, 0x2000000000000, 0x2000000000000, 0x2000000000000
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00
  .quad 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00
  .quad 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00, 0xfffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0
  .quad 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0
  .quad 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00
  .quad 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0
  .quad 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00
  .quad 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0
  .quad 0x1fafffffffffe00, 0x3ff8ffffffffc000, 0x1fafffffffffe00, 0x3ff8ffffffffc000
  .quad 0x1fbfffffffffe00, 0x3ff9ffffffffc000, 0x1fbfffffffffe00, 0x3ff9ffffffffc000
  .quad 0x1fcfffffffffe00, 0x3ffaffffffffc000, 0x1fcfffffffffe00, 0x3ffaffffffffc000
  .quad 0x1fdfffffffffe00, 0x3ffbffffffffc000, 0x1fdfffffffffe00, 0x3ffbffffffffc000
  .quad 0xfe7ffffffffe00, 0x1ffd7fffffffc000, 0xfe7ffffffffe00, 0x1ffd7fffffffc000
  .quad 0xff7ffffffffe00, 0x1ffe7fffffffc000, 0xff7ffffffffe00, 0x1ffe7fffffffc000
  .quad 0x800000000000, 0x1800000000000, 0x800000000000, 0x1800000000000
  .quad 0x1800000000000, 0x2800000000000, 0x1800000000000, 0x2800000000000
  .quad 0x5000000000000, 0x7000000000000, 0x5000000000000, 0x7000000000000
  .quad 0x2000000000000, 0x4000000000000, 0x2000000000000, 0x4000000000000
  .quad 0x3000000000000, 0x5000000000000, 0x3000000000000, 0x5000000000000
  .quad 0x4000000000000, 0x6000000000000, 0x4000000000000, 0x6000000000000
  .quad 0xfffffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00, 0xff7ffffffffe00
  .quad 0x1fffffffffffe00, 0x1fbfffffffffe00, 0x1fffffffffffe00, 0x1fbfffffffffe00
  .quad 0xfffffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00, 0xff7ffffffffe00
  .quad 0xfffffffffffe00, 0xfe7ffffffffe00, 0xfffffffffffe00, 0xfe7ffffffffe00
  .quad 0x1fffffffffffe00, 0x1fafffffffffe00, 0x1fffffffffffe00, 0x1fafffffffffe00
  .quad 0xfffffffffffe00, 0xfe7ffffffffe00, 0xfffffffffffe00, 0xfe7ffffffffe00
  .quad 0x1fffffffffffe00, 0x1fdfffffffffe00, 0x1fffffffffffe00, 0x1fdfffffffffe00
  .quad 0xfffffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00, 0xff7ffffffffe00
  .quad 0xfffffffffffe00, 0xfe7ffffffffe00, 0xfffffffffffe00, 0xfe7ffffffffe00
  .quad 0x1fffffffffffe00, 0x1fcfffffffffe00, 0x1fffffffffffe00, 0x1fcfffffffffe00
  .quad 0xfffffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00, 0xff7ffffffffe00
  .quad 0x1ffeffffffffe000, 0x1fafffffffffe00, 0x1ffeffffffffe000, 0x1fafffffffffe00
  .quad 0x1ffeffffffffe000, 0x1fbfffffffffe00, 0x1ffeffffffffe000, 0x1fbfffffffffe00
  .quad 0x1ffeffffffffe000, 0x1fcfffffffffe00, 0x1ffeffffffffe000, 0x1fcfffffffffe00
  .quad 0x2ffe7fffffffc000, 0x2f97ffffffffc00, 0x2ffe7fffffffc000, 0x2f97ffffffffc00
  .quad 0x2ffe7fffffffc000, 0x2fa7ffffffffc00, 0x2ffe7fffffffc000, 0x2fa7ffffffffc00
  .quad 0xfff7ffffffff00, 0xfeffffffffff0, 0xfff7ffffffff00, 0xfeffffffffff0
  .quad 0x2ffe7fffffffc000, 0x2fc7ffffffffc00, 0x2ffe7fffffffc000, 0x2fc7ffffffffc00
  .quad 0x7ffbffffffff00, 0x7f3fffffffff0, 0x7ffbffffffff00, 0x7f3fffffffff0
  .quad 0x3ffdffffffffa000, 0x3f8fffffffffa00, 0x3ffdffffffffa000, 0x3f8fffffffffa00
  .quad 0x7ffbffffffff00, 0x7fbfffffffff0, 0x7ffbffffffff00, 0x7fbfffffffff0
  .quad 0x3ffdffffffffa000, 0x3f9fffffffffa00, 0x3ffdffffffffa000, 0x3f9fffffffffa00
  .quad 0xfff7ffffffff00, 0xfeffffffffff0, 0xfff7ffffffff00, 0xfeffffffffff0
  .quad 0x0, 0x800000000000, 0x0, 0x800000000000
  .quad 0x0, 0x1800000000000, 0x0, 0x1800000000000
  .quad 0x0, 0x5000000000000, 0x0, 0x5000000000000
  .quad 0x0, 0x2000000000000, 0x0, 0x2000000000000
  .quad 0x0, 0x4000000000000, 0x0, 0x4000000000000
  .quad 0xff7ffffffffe00, 0xfffffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00
  .quad 0x1fbfffffffffe00, 0x1fffffffffffe00, 0x1fbfffffffffe00, 0x1fffffffffffe00
  .quad 0xff7ffffffffe00, 0xfffffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00
  .quad 0xfe7ffffffffe00, 0xfffffffffffe00, 0xfe7ffffffffe00, 0xfffffffffffe00
  .quad 0x1fafffffffffe00, 0x1fffffffffffe00, 0x1fafffffffffe00, 0x1fffffffffffe00
  .quad 0xfe7ffffffffe00, 0xfffffffffffe00, 0xfe7ffffffffe00, 0xfffffffffffe00
  .quad 0x1fdfffffffffe00, 0x1fffffffffffe00, 0x1fdfffffffffe00, 0x1fffffffffffe00
  .quad 0xff7ffffffffe00, 0xfffffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00
  .quad 0xfe7ffffffffe00, 0xfffffffffffe00, 0xfe7ffffffffe00, 0xfffffffffffe00
  .quad 0x1fcfffffffffe00, 0x1fffffffffffe00, 0x1fcfffffffffe00, 0x1fffffffffffe00
  .quad 0xff7ffffffffe00, 0xfffffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00
  .quad 0x1000000000000, 0x5000000000000, 0x1000000000000, 0x5000000000000
  .quad 0x1000000000000, 0x2000000000000, 0x1000000000000, 0x2000000000000
  .quad 0x1000000000000, 0x3000000000000, 0x1000000000000, 0x3000000000000
  .quad 0x1000000000000, 0x4000000000000, 0x1000000000000, 0x4000000000000
  .quad 0x1fafffffffffe00, 0x3ff8ffffffffc000, 0x1fafffffffffe00, 0x3ff8ffffffffc000
  .quad 0x1fbfffffffffe00, 0x3ff9ffffffffc000, 0x1fbfffffffffe00, 0x3ff9ffffffffc000
  .quad 0x1fcfffffffffe00, 0x3ffaffffffffc000, 0x1fcfffffffffe00, 0x3ffaffffffffc000
  .quad 0x2f97ffffffffc00, 0x5ff67fffffff8000, 0x2f97ffffffffc00, 0x5ff67fffffff8000
  .quad 0x2fa7ffffffffc00, 0x5ff77fffffff8000, 0x2fa7ffffffffc00, 0x5ff77fffffff8000
  .quad 0xfeffffffffff0, 0x1ffdffffffffe00, 0xfeffffffffff0, 0x1ffdffffffffe00
  .quad 0x2fc7ffffffffc00, 0x5ff97fffffff8000, 0x2fc7ffffffffc00, 0x5ff97fffffff8000
  .quad 0x7f3fffffffff0, 0xffebfffffffe00, 0x7f3fffffffff0, 0xffebfffffffe00
  .quad 0x3f8fffffffffa00, 0x7ff4ffffffff4000, 0x3f8fffffffffa00, 0x7ff4ffffffff4000
  .quad 0x7fbfffffffff0, 0xfff3fffffffe00, 0x7fbfffffffff0, 0xfff3fffffffe00
  .quad 0x3f9fffffffffa00, 0x7ff5ffffffff4000, 0x3f9fffffffffa00, 0x7ff5ffffffff4000
  .quad 0xfeffffffffff0, 0x1ffdffffffffe00, 0xfeffffffffff0, 0x1ffdffffffffe00
  .quad 0x800000000000, 0x0, 0x800000000000, 0x0
  .quad 0x1800000000000, 0x0, 0x1800000000000, 0x0
  .quad 0x5000000000000, 0x0, 0x5000000000000, 0x0
  .quad 0x4000000000000, 0x0, 0x4000000000000, 0x0
  .quad 0x1fafffffffffe00, 0x1fafffffffffe00, 0x1fafffffffffe00, 0x1fafffffffffe00
  .quad 0x1fbfffffffffe00, 0x1fbfffffffffe00, 0x1fbfffffffffe00, 0x1fbfffffffffe00
  .quad 0x1fcfffffffffe00, 0x1fcfffffffffe00, 0x1fcfffffffffe00, 0x1fcfffffffffe00
  .quad 0x2f97ffffffffc00, 0x2f97ffffffffc00, 0x2f97ffffffffc00, 0x2f97ffffffffc00
  .quad 0x2fa7ffffffffc00, 0x2fa7ffffffffc00, 0x2fa7ffffffffc00, 0x2fa7ffffffffc00
  .quad 0xfeffffffffff0, 0xfeffffffffff0, 0xfeffffffffff0, 0xfeffffffffff0
  .quad 0x2fc7ffffffffc00, 0x2fc7ffffffffc00, 0x2fc7ffffffffc00, 0x2fc7ffffffffc00
  .quad 0x7f3fffffffff0, 0x7f3fffffffff0, 0x7f3fffffffff0, 0x7f3fffffffff0
  .quad 0x3f8fffffffffa00, 0x3f8fffffffffa00, 0x3f8fffffffffa00, 0x3f8fffffffffa00
  .quad 0x7fbfffffffff0, 0x7fbfffffffff0, 0x7fbfffffffff0, 0x7fbfffffffff0
  .quad 0x3f9fffffffffa00, 0x3f9fffffffffa00, 0x3f9fffffffffa00, 0x3f9fffffffffa00
  .quad 0xfeffffffffff0, 0xfeffffffffff0, 0xfeffffffffff0, 0xfeffffffffff0
  .quad 0xffffffffffff000, 0x1fffffffffffe00, 0xffffffffffff000, 0x1fffffffffffe00
  .quad 0xffffffffffff000, 0x1fffffffffffe00, 0xffffffffffff000, 0x1fffffffffffe00
  .quad 0xffffffffffff000, 0x1fffffffffffe00, 0xffffffffffff000, 0x1fffffffffffe00
  .quad 0x17ffffffffffe000, 0x2fffffffffffc00, 0x17ffffffffffe000, 0x2fffffffffffc00
  .quad 0x17ffffffffffe000, 0x2fffffffffffc00, 0x17ffffffffffe000, 0x2fffffffffffc00
  .quad 0x7fffffffffff80, 0xffffffffffff0, 0x7fffffffffff80, 0xffffffffffff0
  .quad 0x17ffffffffffe000, 0x2fffffffffffc00, 0x17ffffffffffe000, 0x2fffffffffffc00
  .quad 0x3fffffffffff80, 0x7fffffffffff0, 0x3fffffffffff80, 0x7fffffffffff0
  .quad 0x1fffffffffffd000, 0x3fffffffffffa00, 0x1fffffffffffd000, 0x3fffffffffffa00
  .quad 0x3fffffffffff80, 0x7fffffffffff0, 0x3fffffffffff80, 0x7fffffffffff0
  .quad 0x1fffffffffffd000, 0x3fffffffffffa00, 0x1fffffffffffd000, 0x3fffffffffffa00
  .quad 0x7fffffffffff80, 0xffffffffffff0, 0x7fffffffffff80, 0xffffffffffff0
  .quad 0x7ffffffffff8, 0xfffffffffffffffb, 0x7ffffffffff8, 0xfffffffffffffffb
  .quad 0x27fffffffffff, 0x1800000000000, 0x27fffffffffff, 0x1800000000000
  .quad 0x9fffffffffffb, 0x5fffffffffffd, 0x9fffffffffffb, 0x5fffffffffffd
  .quad 0x27ffffffffff6, 0x17ffffffffffa, 0x27ffffffffff6, 0x17ffffffffffa
  .quad 0x2fffffffffffb, 0xfffffffffffd, 0x2fffffffffffb, 0xfffffffffffd
  .quad 0x7ffffffffffd, 0xffffffffffffffff, 0x7ffffffffffd, 0xffffffffffffffff
  .quad 0x4fffffffffffb, 0x2fffffffffffd, 0x4fffffffffffb, 0x2fffffffffffd
  .quad 0x7ffffffffffb, 0xfffffffffffffffd, 0x7ffffffffffb, 0xfffffffffffffffd
  .quad 0x7fffffffffff, 0x0, 0x7fffffffffff, 0x0
  .quad 0x7ffffffffffff, 0x5000000000000, 0x7ffffffffffff, 0x5000000000000
  .quad 0xfffffffffffffffc, 0xfffffffffffffffa, 0xfffffffffffffffc, 0xfffffffffffffffa
  .quad 0x1000000000000, 0x1800000000000, 0x1000000000000, 0x1800000000000
  .quad 0x3fffffffffffe, 0x6fffffffffffd, 0x3fffffffffffe, 0x6fffffffffffd
  .quad 0xfffffffffffc, 0x17ffffffffff9, 0xfffffffffffc, 0x17ffffffffff9
  .quad 0xfffffffffffe, 0x1fffffffffffd, 0xfffffffffffe, 0x1fffffffffffd
  .quad 0xffffffffffffffff, 0xfffffffffffffffe, 0xffffffffffffffff, 0xfffffffffffffffe
  .quad 0x1fffffffffffe, 0x2fffffffffffd, 0x1fffffffffffe, 0x2fffffffffffd
  .quad 0xfffffffffffffffe, 0xfffffffffffffffd, 0xfffffffffffffffe, 0xfffffffffffffffd
  .quad 0xffe209fe94000000, 0xffb4bfc3677e0000, 0xffdd9bff5a000000, 0xffe209fe94000000
  .quad 0xffd84bfcf2000000, 0xff9a547c7ac00000, 0xffd23ffd4c000000, 0xffd84bfcf2000000
  .quad 0xffe43ffe94000019, 0xffb86403677e0063, 0xffdff5ff5a00001d, 0xffe43ffe94000019
  .quad 0xffdbb7fcf200000b, 0xffa09cfc7ac0004b, 0xffd5f3fd4c00000d, 0xffdbb7fcf200000b
  .quad 0xffcc53e203fcf252, 0xff7a4f11377ceb64, 0xffc3d1dbb5fcf25f, 0xffccb3e1d3fcf252
  .quad 0xfbe4dbfcf23f, 0xf60a6880eb11, 0x7ddd01fcf248, 0x15be4abfcf23f
  .quad 0x75fe6ffcf20c, 0x1a3a7ffceaaf, 0xffc69fcf20d, 0xa5fe3ffcf20c
  .quad 0x63f027fe9428, 0x4f483700d78b, 0x7ecebff002c, 0x93f027fe9428
  .quad 0xfbd1808020000290, 0xf4f6309dcbd703c0, 0xfb20c098dffa62f0, 0xfbd4808020000290
  .quad 0x97fa19fe9408, 0x411861c0d76c, 0x3bfa45ff0008, 0x97fa19fe9408
  .quad 0x7bdd9b7fcf1e0, 0x190ed97cfd7a32, 0x96dd33ffd4bd9, 0x7bdd9b7fcf1e0
  .quad 0xc3fd3c000004, 0xb3882880fff7, 0xc7fd00000004, 0xf3fd6c000004
  .quad 0x4823ac030e370, 0xa763ba8a15b90, 0xac273c030e410, 0xa823dc030e370
  .quad 0xfff8ec0128000058, 0xffe4ec83430290ba, 0xfff5fbfee8005a65, 0xfff94c0128000058
  .quad 0xb0035e000014, 0xa406e7428fdd, 0x480142005a16, 0xe0035e000014
  .quad 0x3000000000000, 0x0, 0x0, 0x0
  .quad 0x3, 0x0, 0x0, 0x0
  .quad 0x3, 0x0, 0x0, 0x0
  .quad 0x3, 0x0, 0x0, 0x0
  .quad 0x3, 0x0, 0x0, 0x0
  .quad 0x3, 0x0, 0x0, 0x0
  .quad 0x3, 0x0, 0x0, 0x0
  .quad 0x3, 0x0, 0x0, 0x0
  .quad 0x0, 0x3fffffffffffc, 0x4fffffffffffb, 0x0
  .quad 0x0, 0x3fffbfffffff9, 0x4fffafffffff7, 0x0
  .quad 0x0, 0x2fffffffffffd, 0x3fffffffffffc, 0x0
  .quad 0x0, 0x30003fffffffc, 0x40004fffffffb, 0x0
  .quad 0x0, 0x3fffffffffffc, 0x0, 0x0
  .quad 0x0, 0x3fffbfffffff9, 0x0, 0x0
  .quad 0x0, 0x2fffffffffffd, 0x0, 0x0
  .quad 0x0, 0x30003fffffffc, 0x0, 0x0
  .quad 0xffc7f215e1d10000, 0xffba1e66183d0000, 0xffbcc84af7db0000, 0xffe6ebfe01df0000
  .quad 0xffb3edf8cb6f0000, 0xffa0b196c8d00000, 0xffa4db0c62d40000, 0xffdf1ace75630000
  .quad 0xffcaf240038ca86c, 0xffbd87cab5fde9fd, 0xffc0251e16db9950, 0xffe8fc0c8d2ba780
  .quad 0xffb8ee67310c86ee, 0xffa6856aa20fff0b, 0xffaa94dcbfd4fa05, 0xffe23af216f3e6b1
  .quad 0xff9d36c78c7d6961, 0xff8407f128a70df7, 0xff886f0087e959a0, 0xffd5a2f8c432342c
  .quad 0x1509a8ac486a4, 0x149b0637e1331, 0xafe913fefa53, 0x16a63b805e154
  .quad 0xfd617090941b, 0xd9e4058cd5b5, 0x36a7dc85eff4, 0xf9f167342a26
  .quad 0xf446adfb74ef, 0xc03362fb61a5, 0xa0cf692a3dc8, 0x6d00d6898159
  .quad 0xf7cd3fcd503fc560, 0xf5a52fe42ea20bc0, 0xf61fa5d153bcf0d0, 0xfc943c2cac9e4d30
  .quad 0x779dac4e17e9, 0xf64ae5eb573c, 0xac85d819ca2, 0xa976b36ae507
  .quad 0x12058c4b304bdb, 0x177acbe5607962, 0x1633c7966306da, 0x5d18a4528dfe7
  .quad 0xbd115ef328f1, 0x49dfd18a9ab0, 0x5380da573d75, 0xcfacb5a7120d
  .quad 0x76cded3035c90, 0x96932dbca9b60, 0x3dbfc7a7ece30, 0xa1f581ce41a0
  .quad 0xffebfe1de0d11494, 0xffe595121cb10a3b, 0xffe7177bb692af17, 0xfffaaaa23e03cf98
  .quad 0x1db27b5daef5, 0xc141acd5a869, 0x5daeb664d390, 0x8a80ac817404
  .quad 0x2000000000000, 0x0, 0x0, 0x0
  .quad 0x2, 0x0, 0x0, 0x0
  .quad 0x2, 0x0, 0x0, 0x0
  .quad 0x2, 0x0, 0x0, 0x0
  .quad 0x2, 0x0, 0x0, 0x0
  .quad 0x2, 0x0, 0x0, 0x0
  .quad 0x2, 0x0, 0x0, 0x0
  .quad 0x2, 0x0, 0x0, 0x0
  .quad 0x0, 0x2, 0x1, 0x0
  .quad 0x0, 0x0, 0x3fffffffffffc, 0x0
  .quad 0x0, 0x0, 0x3fffbfffffff9, 0x0
  .quad 0x0, 0x0, 0x2fffffffffffd, 0x0
  .quad 0x0, 0x0, 0x30003fffffffc, 0x0
  .quad 0xffd02bebaed70000, 0xffd659b200da0000, 0xffe096f1742b0000, 0xffe2bdd4cc670000
  .quad 0xffbf65e9a7860000, 0xffc802ff38550000, 0xffd64a969cf00000, 0xffd9485bfe190000
  .quad 0xffd2ec2385936c6e, 0xffd8e9ee124606e6, 0xffe2d769cba606de, 0xffe4ee0962198cf1
  .quad 0xffc3e68332b84c42, 0xffcc23a778c4c176, 0xffd9cbdfc5d6eec7, 0xffdca8ebcb651cac
  .quad 0xffac3fcb30d5e5d1, 0xffb76d196833e78b, 0xffc969d62320a44d, 0xffcdd689a60978b2
  .quad 0x1651cfbcf57ef, 0x1569361224a52, 0xb61100f8f9b4, 0x1384969af6a82
  .quad 0xe99eb0d34f13, 0xa11d94ea913c, 0x2b4dc2132929, 0x711bf8bfc475
  .quad 0xbf447fa02467, 0x66873b346106, 0x22e6fe4896d5, 0xcfc865468f30
  .quad 0xf91105f5607b89e0, 0xfa0125470f3578a0, 0xfb942c0cc0a20020, 0xfbf4543dc83cd960
  .quad 0x57fb1c7d7102, 0x4eaabf341633, 0x2829a67967c6, 0xddc12126b98c
  .quad 0xec83cdb2ebcfc, 0xc593be411088e, 0x851218e07a1e8, 0x77784ee5a0caf
  .quad 0x6bc4c0181f9, 0x127ef27dd731, 0x85e19aec0be2, 0xc4e3bb09b92
  .quad 0x82186091a3030, 0x7c2270f24c880, 0x9cbe89fdb6da0, 0x450cf733886c0
  .quad 0xffefb83274ecb8f9, 0xfff31e6086d6f06a, 0xfff7d1a5096bf474, 0xfff89c7223050b7b
  .quad 0x379ba9f24317, 0xfdbad6a34010, 0x505e20fd5cec, 0x3be485ed844a
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x4, 0x0, 0x5, 0x0
  .quad 0xffe2b8b118630000, 0xffe2c3a2768e0000, 0xffd7577b44b00000, 0xffe6aac2b66f0000
  .quad 0xffd941b3dfc40000, 0xffd94feec02e0000, 0xffc965c8f8660000, 0xffdebfc9c0780000
  .quad 0xffe4e8f84784c91d, 0xffe4f3c8a71783b1, 0xffd9dfe869dfcf4e, 0xffe8bccd45bc4243
  .quad 0xffdca27182fa57be, 0xffdcb0535c3f0c7d, 0xffcd76de82a51c81, 0xffe1e3e4f0f1e9de
  .quad 0xffcd9b8e9cf11a4f, 0xffce0cd05e1b7fdc, 0xffb91bb19d0dbac2, 0xffd45d18aa423c82
  .quad 0x106d1ed9fe9a1, 0x163c477f84fe0, 0x137f919273592, 0x9b1afef6e24a
  .quad 0x719bae4555aa, 0x9ee3f6026f58, 0x3eaed8cc8eb6, 0x44f11f3d54c8
  .quad 0x60f6ecd676ef, 0x16755c6ca25d, 0x89140ea9741b, 0x77aa4c7a4dd1
  .quad 0xfbeca7a272a23270, 0xfbe999c4921822d0, 0xfa2ad3bfb7d6ff30, 0xfc8ac2d0c7611450
  .quad 0x9cdf42a81ded, 0x23396a7a772e, 0x8243360965b9, 0x53b5851e6aa
  .quad 0x779a930138999, 0x7750f51e1eb82, 0xbf5699a65f0dd, 0x5eb3bcff682cf
  .quad 0x371a1d8172fd, 0xf64c327caf10, 0xb63759ccc7d6, 0xf8c49f7a04a3
  .quad 0x90d389ba5f900, 0xfbb747267c340, 0x9ebacef8b9900, 0x218404302c390
  .quad 0xfff929ae62d6c10a, 0xfff93306aa481b81, 0xfff3b7e63d8e33c7, 0xfffa3b8497d98b71
  .quad 0xc8f2efe79836, 0xd2a43e5d3f56, 0xa6d33bbc3c28, 0x176b796a30b0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x6, 0x4, 0x1, 0x1
  .quad 0xffe6abd0bffe0000, 0xffe6ac264d140000, 0xffdc7d3eeae10000, 0xffe6ac264d140000
  .quad 0xffdec12a52d80000, 0xffdec199d3f90000, 0xffd092e1a5380000, 0xffdec199d3f90000
  .quad 0xffe8bdd8c5e0957c, 0xffe8be2d87143ebe, 0xffdeddafe807e189, 0xffe8be2d87143ebe
  .quad 0xffe1e53de5d03bdb, 0xffe1e5ab024dba29, 0xffd45404c181a4b1, 0xffe1e5ab024dba29
  .quad 0xffd4a2251b8c7ad8, 0xffd50f433e8a87a5, 0xffc2f88d1955993b, 0xffd50f433e8a87a5
  .quad 0xde30563ac744, 0x14aaf370a1cad, 0x1b901c22f2468, 0x14aaf370a1cad
  .quad 0xdd59002cef79, 0xf3c42f438981, 0xf57d563b21df, 0xf3c42f438981
  .quad 0x600012323d0d, 0xcf8182cdf7ff, 0x14c9c322745c, 0xcf8182cdf7ff
  .quad 0xfc897001722351b0, 0xfc9074afa7f51fd0, 0xfaf03a98d9b85c90, 0xfc9074afa7f51fd0
  .quad 0x4247a525b837, 0x30f3b354e55c, 0xa0670e789d18, 0x30f3b354e55c
  .quad 0x5eac84b0c0261, 0x5eaa3fb3339b6, 0x9ee66fc60b7b2, 0x5eaa3fb3339b6
  .quad 0xb7e38fc4450e, 0x58487399a484, 0x5af666a5f411, 0x58487399a484
  .quad 0xd8fee90581b90, 0x6ac7a67a73bb0, 0x393f0e2205510, 0x6ac7a67a73bb0
  .quad 0xfffa4cdb524cd774, 0xfffadb59df5b4d3e, 0xfff6b995692ad9e1, 0xfffadb59df5b4d3e
  .quad 0x28c9d15ca14b, 0xb74ac30dcce5, 0xf874ad523213, 0xb74ac30dcce5
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x4, 0x1, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x30003fffffffc
  .quad 0x0, 0x0, 0x0, 0x2fffffffffffd
  .quad 0x0, 0x0, 0x0, 0x3fffbfffffff9
  .quad 0x0, 0x0, 0x0, 0x3fffffffffffc
  .quad 0xffb026fb8e000000, 0xffdcd17e43000000, 0xffb026fb8e000000, 0xffe663bed7800000
  .quad 0xff92c1f562ff0000, 0xffd104fc277f0000, 0xff92c1f562ff0000, 0xffde5c7d9abf0000
  .quad 0xffb3dffb8e000005, 0xffdf2ffe43000005, 0xffb3dffb8e000005, 0xffe877fed7800005
  .quad 0xff9933f562ffffc2, 0xffd4c1fc277fffeb, 0xff9933f562ffffc2, 0xffe184fd9abffff4
  .quad 0xff723dd46df56445, 0xffc2bae992fc2801, 0xff723dd46df56445, 0xffd3a36e4f7d9b17
  .quad 0x199dd51f56441, 0xe0ed0cfc27fd, 0x199dd51f56441, 0x6270a07d9b13
  .quad 0xa0dfdff56373, 0x2724ffc27a9, 0xa0dfdff56373, 0x3e3677fd9ad9
  .quad 0xdf21bfc8f0d, 0x62f785ff4369, 0xdf21bfc8f0d, 0xf778aeffd7c6
  .quad 0xf40cc2cbb0000cd0, 0xfb01e13038000520, 0xf40cc2cbb0000cd0, 0xfc87b0d80c000380
  .quad 0x3ab7efb8e5f, 0x49e0ad7e4323, 0x3ab7efb8e5f, 0xd8ec49bed796
  .quad 0x1b649733f562f8, 0x9cc52c1fc2778, 0x1b649733f562f8, 0x6071f84fd9ab8
  .quad 0x1ddf72000025, 0xaf59d00000c, 0x1ddf72000025, 0x1b7a28800007
  .quad 0x5c3d5a0a9ddc0, 0xe61d6103d8d70, 0x5c3d5a0a9ddc0, 0xbf165282657b0
  .quad 0xffe041f31c010139, 0xfff604f886010081, 0xffe041f31c010139, 0xfffa7c79af01005a
  .quad 0xcff6d50000dc, 0x67fae4800053, 0xcff6d50000dc, 0x53fbc3400035
  .quad 0x0, 0x2000000000000, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0xffe2bc45eb700000, 0xffe2079891a90000, 0xffd66330b8f70000, 0xffe2c8dd47cf0000
  .quad 0xffd946545d6e0000, 0xffd848e0b48e0000, 0xffc80f621adb0000, 0xffd956c1649e0000
  .quad 0xffe4ec7f2cd37ac3, 0xffe43d9f8f895cbf, 0xffd8f356056118cf, 0xffe4f8f6edd36d63
  .quad 0xffdca6f023d84ce3, 0xffdbb4f36e2e0816, 0xffcc2fc600f59c87, 0xffdcb70056d15364
  .quad 0xffcda73bf72b5cf2, 0xffcbd43b533adb6b, 0xffb7322fa688a7c4, 0xffcd7b80784152e7
  .quad 0x10be33e51b542, 0x80b271084ede, 0x109f9dd9bb5cd, 0xc8b67b0032c4
  .quad 0x2f6eb730f625, 0x22acfe4d64f1, 0x7953bc57b44b, 0x27f110e19211
  .quad 0xa5050434aee4, 0xb6d3d5a62b7a, 0x879dedda297d, 0x74327d304975
  .quad 0xfbf16d484bcce0d0, 0xfbd654f86ddbc1b0, 0xfa049cde49f868d0, 0xfbf03ae4c483faa0
  .quad 0xdf31780e9c33, 0xbcc306b2f466, 0x6353db59d05e, 0x55d2995644e
  .quad 0x778315e2da0fb, 0x7bedc345a44e5, 0xc552ddca168f9, 0x772d30e7375f2
  .quad 0xea36593cbe5b, 0x7e9e959ed21, 0x7e8c19a966ff, 0xf4512db67ec2
  .quad 0x797d7c643fa30, 0x8fa72463291b0, 0x97cfa4d2b5760, 0xbbd1fa609f010
  .quad 0xfff8d0891a9cdb01, 0xfff9375f52241a13, 0xfff2c465c074c7ad, 0xfff925f2c4f12f77
  .quad 0x6fef846bcf4a, 0xcb4ece8b0fa4, 0xa4046a7f7740, 0xf5b602d781e0
  .quad 0x0, 0x0, 0x0, 0x3000000000000
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0xffe663bed7800000, 0xffe663bed7800000, 0xffe663bed7800000, 0xffe663bed7800000
  .quad 0xffde5c7d9abf0000, 0xffde5c7d9abf0000, 0xffde5c7d9abf0000, 0xffde5c7d9abf0000
  .quad 0xffe877fed7800005, 0xffe877fed7800005, 0xffe877fed7800005, 0xffe877fed7800005
  .quad 0xffe184fd9abffff4, 0xffe184fd9abffff4, 0xffe184fd9abffff4, 0xffe184fd9abffff4
  .quad 0xffd3636e6f7d9b17, 0xffd3636e6f7d9b17, 0xffd3636e6f7d9b17, 0xffd3636e6f7d9b17
  .quad 0x2270c07d9b13, 0x2270c07d9b13, 0x2270c07d9b13, 0x2270c07d9b13
  .quad 0x1e3697fd9ad9, 0x1e3697fd9ad9, 0x1e3697fd9ad9, 0x1e3697fd9ad9
  .quad 0xd778aeffd7c6, 0xd778aeffd7c6, 0xd778aeffd7c6, 0xd778aeffd7c6
  .quad 0xfc85b0d80c000380, 0xfc85b0d80c000380, 0xfc85b0d80c000380, 0xfc85b0d80c000380
  .quad 0xd8ec49bed795, 0xd8ec49bed795, 0xd8ec49bed795, 0xd8ec49bed795
  .quad 0x6071f84fd9ab8, 0x6071f84fd9ab8, 0x6071f84fd9ab8, 0x6071f84fd9ab8
  .quad 0xfb7a08800007, 0xfb7a08800007, 0xfb7a08800007, 0xfb7a08800007
  .quad 0x7f163282657b0, 0x7f163282657b0, 0x7f163282657b0, 0x7f163282657b0
  .quad 0xfffa3c79af01005a, 0xfffa3c79af01005a, 0xfffa3c79af01005a, 0xfffa3c79af01005a
  .quad 0x33fbc3400035, 0x33fbc3400035, 0x33fbc3400035, 0x33fbc3400035
  .quad 0x2000000000000, 0x2000000000000, 0x2000000000000, 0x2000000000000
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x8080010080808080, 0x8080090880808080, 0x8080010080808080, 0x8080090880808080
  .quad 0x8080010080808080, 0x8080090880808080, 0x8080010080808080, 0x8080090880808080
  .quad 0xffe663bed7800000, 0xffe663bed7800000, 0xffe663bed7800000, 0xffe663bed7800000
  .quad 0xffde5c7d9abf0000, 0xffde5c7d9abf0000, 0xffde5c7d9abf0000, 0xffde5c7d9abf0000
  .quad 0xffe877fed7800005, 0xffe877fed7800005, 0xffe877fed7800005, 0xffe877fed7800005
  .quad 0xffe184fd9abffff4, 0xffe184fd9abffff4, 0xffe184fd9abffff4, 0xffe184fd9abffff4
  .quad 0xffd3636e6f7d9b17, 0xffd3636e6f7d9b17, 0xffd3636e6f7d9b17, 0xffd3636e6f7d9b17
  .quad 0x2270c07d9b13, 0x2270c07d9b13, 0x2270c07d9b13, 0x2270c07d9b13
  .quad 0x1e3697fd9ad9, 0x1e3697fd9ad9, 0x1e3697fd9ad9, 0x1e3697fd9ad9
  .quad 0xd778aeffd7c6, 0xd778aeffd7c6, 0xd778aeffd7c6, 0xd778aeffd7c6
  .quad 0xfc85b0d80c000380, 0xfc85b0d80c000380, 0xfc85b0d80c000380, 0xfc85b0d80c000380
  .quad 0xd8ec49bed795, 0xd8ec49bed795, 0xd8ec49bed795, 0xd8ec49bed795
  .quad 0x6071f84fd9ab8, 0x6071f84fd9ab8, 0x6071f84fd9ab8, 0x6071f84fd9ab8
  .quad 0xfb7a08800007, 0xfb7a08800007, 0xfb7a08800007, 0xfb7a08800007
  .quad 0x7f163282657b0, 0x7f163282657b0, 0x7f163282657b0, 0x7f163282657b0
  .quad 0xfffa3c79af01005a, 0xfffa3c79af01005a, 0xfffa3c79af01005a, 0xfffa3c79af01005a
  .quad 0x33fbc3400035, 0x33fbc3400035, 0x33fbc3400035, 0x33fbc3400035
  .quad 0x2000000000000, 0x2000000000000, 0x2000000000000, 0x2000000000000
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0xffdd077ee5000000, 0xffdd077ee5000000, 0xffdd077ee5000000, 0xffdd077ee5000000
  .quad 0xffd170fcc9800000, 0xffd170fcc9800000, 0xffd170fcc9800000, 0xffd170fcc9800000
  .quad 0xffdf65fee500001a, 0xffdf65fee500001a, 0xffdf65fee500001a, 0xffdf65fee500001a
  .quad 0xffd52dfcc9800008, 0xffd52dfcc9800008, 0xffd52dfcc9800008, 0xffd52dfcc9800008
  .quad 0xffc360ddf0fc93e6, 0xffc360ddf0fc93e6, 0xffc360ddf0fc93e6, 0xffc360ddf0fc93e6
  .quad 0x11ae026fc93d2, 0x11ae026fc93d2, 0x11ae026fc93d2, 0x11ae026fc93d2
  .quad 0xa87badfc9392, 0xa87badfc9392, 0xa87badfc9392, 0xa87badfc9392
  .quad 0x1eedf9feaf37, 0x1eedf9feaf37, 0x1eedf9feaf37, 0x1eedf9feaf37
  .quad 0xfb0b20a4f7fca350, 0xfb0b20a4f7fca350, 0xfb0b20a4f7fca350, 0xfb0b20a4f7fca350
  .quad 0xddf5657eaf0d, 0xddf5657eaf0d, 0xddf5657eaf0d, 0xddf5657eaf0d
  .quad 0x9a852c1fcc95e, 0x9a852c1fcc95e, 0x9a852c1fcc95e, 0x9a852c1fcc95e
  .quad 0xe6fb31000006, 0xe6fb31000006, 0xe6fb31000006, 0xe6fb31000006
  .quad 0x7a26b1036cc50, 0x7a26b1036cc50, 0x7a26b1036cc50, 0x7a26b1036cc50
  .quad 0xfff62cff8a00366b, 0xfff62cff8a00366b, 0xfff62cff8a00366b, 0xfff62cff8a00366b
  .quad 0x9001e8803620, 0x9001e8803620, 0x9001e8803620, 0x9001e8803620
  .quad 0x2000000000000, 0x2000000000000, 0x2000000000000, 0x2000000000000
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x800ffffdffef7ff, 0x800fffffffff7ff, 0x800ffffdffef7ff, 0x800fffffffff7ff
  .quad 0x800ffffdffef7ff, 0x800fffffffff7ff, 0x800ffffdff8f7ff, 0x800fffffffcf7ff
  .quad 0x800ffffffffe001, 0x800fffffffff7ff, 0x800ffffffffe001, 0x800fffffffff7ff
  .quad 0x800ffffffffe001, 0x800fffffffff7ff, 0x800fffffffce004, 0x800fffffffcf7ff
  .quad 0x800fffffffff7ff, 0x2000f7ff, 0x800fffffffff7ff, 0x2000f7ff
  .quad 0x800fffffffff7ff, 0x2000f7ff, 0x800fffffffcf7ff, 0x2000f7ff
  .quad 0x0, 0x4, 0x1, 0x5
  .quad 0x2, 0x6, 0x3, 0x7
  .quad 0x800ffffffffd7fe, 0x800fffffffff7ff, 0x800ffffffffd7fe, 0x800fffffffff7ff
  .quad 0x800ffffffffd7fe, 0x800fffffffff7ff, 0x800fffffffcd7fb, 0x800fffffffcf7ff
  .quad 0x400000000000, 0x0, 0x400000000000, 0x0
  .quad 0x400000000000, 0x0, 0x3400000000000, 0x3000000000000
  .quad 0xb0a, 0x70605040302, 0xb0a, 0x70605040302
  .quad 0xb0a, 0x70605040302, 0xb0a, 0x70605040302
  .quad 0x2001, 0x0, 0x2001, 0x0
  .quad 0x2001, 0x0, 0x2004, 0x0
  .quad 0x80800b0a80808080, 0x8080808080808080, 0x80800b0a80808080, 0x8080808080808080
  .quad 0x80800b0a80808080, 0x8080808080808080, 0x80800b0a80808080, 0x8080808080808080
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x3, 0x3
  .quad 0x80800b0a80800b0a, 0x8080808080808080, 0x80800b0a80800b0a, 0x8080808080808080
  .quad 0x80800b0a80800b0a, 0x8080808080808080, 0x80800b0a80800b0a, 0x8080808080808080
  .quad 0x2fffffffffffd, 0x3fffffffffffc, 0x2fffffffffffd, 0x3fffffffffffc
  .quad 0x2fffffffffffd, 0x3fffffffffffc, 0x2fffffffffffd, 0x3fffffffffffc
  .quad 0x30003fffffffc, 0x3fffffffffffc, 0x30003fffffffc, 0x3fffffffffffc
  .quad 0x30003fffffffc, 0x3fffffffffffc, 0x30003fffffffc, 0x3fffffffffffc
  .quad 0x4fffafffffff7, 0x4fffffffffffb, 0x4fffafffffff7, 0x4fffffffffffb
  .quad 0x4fffafffffff7, 0x4fffffffffffb, 0x4fffafffffff7, 0x4fffffffffffb
  .quad 0x3fffbfffffff9, 0x3fffffffffffc, 0x3fffbfffffff9, 0x3fffffffffffc
  .quad 0x3fffbfffffff9, 0x3fffffffffffc, 0x3fffbfffffff9, 0x3fffffffffffc
  .quad 0x3fffffffffffc, 0x4fffffffffffb, 0x3fffffffffffc, 0x4fffffffffffb
  .quad 0x3fffffffffffc, 0x4fffffffffffb, 0x3fffffffffffc, 0x4fffffffffffb
  .quad 0xff80000000000000, 0xff00000000000000, 0xff80000000000000, 0xff00000000000000
  .quad 0xff80000000000000, 0xff00000000000000, 0xff80000000000000, 0xff00000000000000
  .quad 0xffc0000000000000, 0xff40000000000000, 0xffc0000000000000, 0xff40000000000000
  .quad 0xffc0000000000000, 0xff40000000000000, 0xffc0000000000000, 0xff40000000000000
  .quad 0xc0000000000000, 0xff40000000000000, 0xc0000000000000, 0xff40000000000000
  .quad 0xc0000000000000, 0xff40000000000000, 0xc0000000000000, 0xff40000000000000
  .quad 0x40004fffffffb, 0x4fffffffffffb, 0x40004fffffffb, 0x4fffffffffffb
  .quad 0x40004fffffffb, 0x4fffffffffffb, 0x40004fffffffb, 0x4fffffffffffb
  .quad 0xff80000000000000, 0x0, 0xff80000000000000, 0x0
  .quad 0xff80000000000000, 0x0, 0xff80000000000000, 0x0
  .quad 0xc000c000bf, 0xfc0000001bf, 0xc000c000bf, 0xfc0000001bf
  .quad 0xc000c000bf, 0xfc0000001bf, 0xc000c000bf, 0xfc0000001bf
  .quad 0xff3feefffeff, 0xffc00000013f, 0xff3feefffeff, 0xffc00000013f
  .quad 0xff3feefffeff, 0xffc00000013f, 0xff3feefffeff, 0xffc00000013f
  .quad 0xf0bfff40003f, 0xffc00000013f, 0xf0bfff40003f, 0xffc00000013f
  .quad 0xf0bfff40003f, 0xffc00000013f, 0xf0bfff40003f, 0xffc00000013f
  .quad 0x0, 0x100000000, 0x0, 0x100000000
  .quad 0x0, 0x100000000, 0x0, 0x100000000
  .quad 0xfe000ffffebff, 0xffc0010000c00, 0xfe000ffffebff, 0xffc0010000c00
  .quad 0xfe000ffffebff, 0xffc0010000c00, 0xfe000ffffebff, 0xffc0010000c00
  .quad 0x0, 0x20000000, 0x0, 0x20000000
  .quad 0x0, 0x20000000, 0x0, 0x20000000
  .quad 0x400000000000, 0x0, 0x400000000000, 0x0
  .quad 0x400000000000, 0x0, 0x400000000000, 0x0
  .quad 0x0, 0x0, 0x2, 0x2
  .quad 0x1, 0x1, 0x0, 0x0
  .quad 0xe0c000c000bf, 0xfc0000001bf, 0xc000c000bf, 0xfc0000001bf
  .quad 0xc000c000bf, 0xfc0000001bf, 0xc000c000bf, 0xfc0000001bf
  .quad 0xdf3fcefffeff, 0xdfc00000013f, 0xff3feefffeff, 0xffc00000013f
  .quad 0xff3feefffeff, 0xffc00000013f, 0xff3feefffeff, 0xffc00000013f
  .quad 0xb0bfff40003f, 0xdfc00000013f, 0xf0bfff40003f, 0xffc00000013f
  .quad 0xf0bfff40003f, 0xffc00000013f, 0xf0bfff40003f, 0xffc00000013f
  .quad 0xde002ffffebfd, 0xdfc0010000bf0, 0xfe000ffffebff, 0xffc0010000c00
  .quad 0xfe000ffffebff, 0xffc0010000c00, 0xfe000ffffebff, 0xffc0010000c00
  .quad 0x2, 0x2, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x2400000000000, 0x2000000000000, 0x400000000000, 0x0
  .quad 0x400000000000, 0x0, 0x400000000000, 0x0
  .quad 0xc000c000bf, 0xfc0000001bf, 0xc000c000bf, 0xfc0000001bf
  .quad 0xc000c000bf, 0xfc0000001bf, 0xd0c000c000bf, 0xfc0000001bf
  .quad 0xff3feefffeff, 0xffc00000013f, 0xff3feefffeff, 0xffc00000013f
  .quad 0xff3feefffeff, 0xffc00000013f, 0xcf3fbefffeff, 0xcfc00000013f
  .quad 0xf0bfff40003f, 0xffc00000013f, 0xf0bfff40003f, 0xffc00000013f
  .quad 0xf0bfff40003f, 0xffc00000013f, 0x90bfff40003f, 0xcfc00000013f
  .quad 0xfe000ffffebff, 0xffc0010000c00, 0xfe000ffffebff, 0xffc0010000c00
  .quad 0xfe000ffffebff, 0xffc0010000c00, 0xce003ffffebfc, 0xcfc0010000bf0
  .quad 0x0, 0x2, 0x4, 0x6
  .quad 0x1, 0x3, 0x5, 0x7
  .quad 0x800ffffdffef7ff, 0x800fffffffff7ff, 0x800ffffdffaf7ff, 0x800fffffffdf7ff
  .quad 0x800ffffdff6f7ff, 0x800fffffffbf7ff, 0x800ffffdffef7ff, 0x800fffffffff7ff
  .quad 0x800ffffffffe001, 0x800fffffffff7ff, 0x800fffffffde003, 0x800fffffffdf7ff
  .quad 0x800fffffffbe005, 0x800fffffffbf7ff, 0x800ffffffffe001, 0x800fffffffff7ff
  .quad 0x800fffffffff7ff, 0x2000f7ff, 0x800fffffffdf7ff, 0x2000f7ff
  .quad 0x800fffffffbf7ff, 0x2000f7ff, 0x800fffffffff7ff, 0x2000f7ff
  .quad 0x800ffffffffd7fe, 0x800fffffffff7ff, 0x800fffffffdd7fc, 0x800fffffffdf7ff
  .quad 0x800fffffffbd7fa, 0x800fffffffbf7ff, 0x800ffffffffd7fe, 0x800fffffffff7ff
  .quad 0x400000000000, 0x0, 0x2400000000000, 0x2000000000000
  .quad 0x4400000000000, 0x4000000000000, 0x400000000000, 0x0
  .quad 0x2001, 0x0, 0x2003, 0x0
  .quad 0x2005, 0x0, 0x2001, 0x0
  .quad 0x0, 0x0, 0x2, 0x2
  .quad 0x4, 0x4, 0x0, 0x0
  .quad 0xe0c000c000bf, 0xfc0000001bf, 0xc000c000bf, 0xfc0000001bf
  .quad 0xc000c000bf, 0xfc0000001bf, 0xc0c000c000bf, 0xfc0000001bf
  .quad 0xdf3fcefffeff, 0xdfc00000013f, 0xff3feefffeff, 0xffc00000013f
  .quad 0xff3feefffeff, 0xffc00000013f, 0xbf3faefffeff, 0xbfc00000013f
  .quad 0xb0bfff40003f, 0xdfc00000013f, 0xf0bfff40003f, 0xffc00000013f
  .quad 0xf0bfff40003f, 0xffc00000013f, 0x70bfff40003f, 0xbfc00000013f
  .quad 0xde002ffffebfd, 0xdfc0010000bf0, 0xfe000ffffebff, 0xffc0010000c00
  .quad 0xfe000ffffebff, 0xffc0010000c00, 0xbe004ffffebfb, 0xbfc0010000bf0
  .quad 0x2, 0x2, 0x0, 0x0
  .quad 0x0, 0x0, 0x4, 0x4
  .quad 0x2400000000000, 0x2000000000000, 0x400000000000, 0x0
  .quad 0x400000000000, 0x0, 0x4400000000000, 0x4000000000000
  .quad 0xc000c000bf, 0xfc0000001bf, 0xe0c000c000bf, 0xfc0000001bf
  .quad 0xc0c000c000bf, 0xfc0000001bf, 0xc000c000bf, 0xfc0000001bf
  .quad 0xff3feefffeff, 0xffc00000013f, 0xdf3fcefffeff, 0xdfc00000013f
  .quad 0xbf3faefffeff, 0xbfc00000013f, 0xff3feefffeff, 0xffc00000013f
  .quad 0xf0bfff40003f, 0xffc00000013f, 0xb0bfff40003f, 0xdfc00000013f
  .quad 0x70bfff40003f, 0xbfc00000013f, 0xf0bfff40003f, 0xffc00000013f
  .quad 0xfe000ffffebff, 0xffc0010000c00, 0xde002ffffebfd, 0xdfc0010000bf0
  .quad 0xbe004ffffebfb, 0xbfc0010000bf0, 0xfe000ffffebff, 0xffc0010000c00
  .quad 0xffffffffffff000, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0xffffffffffff000, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0xffffffffffff000, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0x17ffffffffffe000, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0x17ffffffffffe000, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0x7fffffffffff80, 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0
  .quad 0x17ffffffffffe000, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0x3fffffffffff80, 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0
  .quad 0x1fffffffffffd000, 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00
  .quad 0x3fffffffffff80, 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0
  .quad 0x1fffffffffffd000, 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00
  .quad 0x7fffffffffff80, 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0
  .quad 0x0, 0xfffffffffffe, 0xfffffffffffe, 0x0
  .quad 0x0, 0x1fffffffffffe, 0x1fffffffffffe, 0x0
  .quad 0x7ffffffffffc, 0xfffffffffff9, 0x7ffffffffffc, 0x7ffffffffffc
  .quad 0x17fffffffffff, 0x27ffffffffffe, 0x17fffffffffff, 0x17fffffffffff
  .quad 0x4fffffffffffd, 0x7fffffffffffb, 0x4fffffffffffd, 0x4fffffffffffd
  .quad 0x17ffffffffffb, 0x27ffffffffff8, 0x17ffffffffffb, 0x17ffffffffffb
  .quad 0x1fffffffffffd, 0x2fffffffffffb, 0x1fffffffffffd, 0x1fffffffffffd
  .quad 0x7ffffffffffe, 0xfffffffffffd, 0x7ffffffffffe, 0x7ffffffffffe
  .quad 0x2fffffffffffd, 0x4fffffffffffb, 0x2fffffffffffd, 0x2fffffffffffd
  .quad 0x7ffffffffffd, 0xfffffffffffb, 0x7ffffffffffd, 0x7ffffffffffd
  .quad 0x7fffffffffff, 0xfffffffffffe, 0x7fffffffffff, 0x7fffffffffff
  .quad 0x3ffffffffffff, 0x6fffffffffffe, 0x3ffffffffffff, 0x3ffffffffffff
  .quad 0xfffffffffffffffc, 0x7ffffffffff8, 0xfffffffffff9, 0xfffffffffffffffc
  .quad 0x1000000000000, 0x27fffffffffff, 0x27ffffffffffe, 0x1000000000000
  .quad 0x3fffffffffffe, 0x9fffffffffffb, 0x7fffffffffffb, 0x3fffffffffffe
  .quad 0xfffffffffffc, 0x27ffffffffff6, 0x27ffffffffff8, 0xfffffffffffc
  .quad 0xfffffffffffe, 0x2fffffffffffb, 0x2fffffffffffb, 0xfffffffffffe
  .quad 0xffffffffffffffff, 0x7ffffffffffd, 0xfffffffffffd, 0xffffffffffffffff
  .quad 0x1fffffffffffe, 0x4fffffffffffb, 0x4fffffffffffb, 0x1fffffffffffe
  .quad 0xfffffffffffffffe, 0x7ffffffffffb, 0xfffffffffffb, 0xfffffffffffffffe
  .quad 0x0, 0x7fffffffffff, 0xfffffffffffe, 0x0
  .quad 0x4000000000000, 0x7ffffffffffff, 0x6fffffffffffe, 0x4000000000000
  .quad 0xfffffffffffffffc, 0xfffffffffffffffc, 0xfffffffffffffffa, 0xfffffffffffffffc
  .quad 0x1000000000000, 0x1000000000000, 0x1800000000000, 0x1000000000000
  .quad 0x3fffffffffffe, 0x3fffffffffffe, 0x6fffffffffffd, 0x3fffffffffffe
  .quad 0xfffffffffffc, 0xfffffffffffc, 0x17ffffffffff9, 0xfffffffffffc
  .quad 0xfffffffffffe, 0xfffffffffffe, 0x1fffffffffffd, 0xfffffffffffe
  .quad 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffe, 0xffffffffffffffff
  .quad 0x1fffffffffffe, 0x1fffffffffffe, 0x2fffffffffffd, 0x1fffffffffffe
  .quad 0xfffffffffffffffe, 0xfffffffffffffffe, 0xfffffffffffffffd, 0xfffffffffffffffe
  .quad 0x4000000000000, 0x4000000000000, 0x6000000000000, 0x4000000000000
  .quad 0x1fafffffffffe00, 0x1fafffffffffe00, 0x1fffffffffffe00, 0x3ff8ffffffffc000
  .quad 0x1fbfffffffffe00, 0x1fbfffffffffe00, 0x1fffffffffffe00, 0x3ff9ffffffffc000
  .quad 0x1fcfffffffffe00, 0x1fcfffffffffe00, 0x1fffffffffffe00, 0x3ffaffffffffc000
  .quad 0x1fdfffffffffe00, 0x1fdfffffffffe00, 0x1fffffffffffe00, 0x3ffbffffffffc000
  .quad 0xfe7ffffffffe00, 0xfe7ffffffffe00, 0xfffffffffffe00, 0x1ffd7fffffffc000
  .quad 0xff7ffffffffe00, 0xff7ffffffffe00, 0xfffffffffffe00, 0x1ffe7fffffffc000
  .quad 0x800000000000, 0x800000000000, 0x0, 0x1800000000000
  .quad 0x1800000000000, 0x1800000000000, 0x0, 0x2800000000000
  .quad 0x5000000000000, 0x5000000000000, 0x0, 0x7000000000000
  .quad 0x2000000000000, 0x2000000000000, 0x0, 0x4000000000000
  .quad 0x3000000000000, 0x3000000000000, 0x0, 0x5000000000000
  .quad 0x4000000000000, 0x4000000000000, 0x0, 0x6000000000000
  .quad 0x1fafffffffffe00, 0x1ffeffffffffe000, 0x1fffffffffffe00, 0x1fafffffffffe00
  .quad 0x1fbfffffffffe00, 0x1ffeffffffffe000, 0x1fffffffffffe00, 0x1fbfffffffffe00
  .quad 0x1fcfffffffffe00, 0x1ffeffffffffe000, 0x1fffffffffffe00, 0x1fcfffffffffe00
  .quad 0x2f97ffffffffc00, 0x2ffe7fffffffc000, 0x2fffffffffffc00, 0x2f97ffffffffc00
  .quad 0x2fa7ffffffffc00, 0x2ffe7fffffffc000, 0x2fffffffffffc00, 0x2fa7ffffffffc00
  .quad 0xfeffffffffff0, 0xfff7ffffffff00, 0xffffffffffff0, 0xfeffffffffff0
  .quad 0x2fc7ffffffffc00, 0x2ffe7fffffffc000, 0x2fffffffffffc00, 0x2fc7ffffffffc00
  .quad 0x7f3fffffffff0, 0x7ffbffffffff00, 0x7fffffffffff0, 0x7f3fffffffff0
  .quad 0x3f8fffffffffa00, 0x3ffdffffffffa000, 0x3fffffffffffa00, 0x3f8fffffffffa00
  .quad 0x7fbfffffffff0, 0x7ffbffffffff00, 0x7fffffffffff0, 0x7fbfffffffff0
  .quad 0x3f9fffffffffa00, 0x3ffdffffffffa000, 0x3fffffffffffa00, 0x3f9fffffffffa00
  .quad 0xfeffffffffff0, 0xfff7ffffffff00, 0xffffffffffff0, 0xfeffffffffff0
  .quad 0x1fafffffffffe00, 0x1fafffffffffe00, 0x1fffffffffffe00, 0x3ff8ffffffffc000
  .quad 0x1fbfffffffffe00, 0x1fbfffffffffe00, 0x1fffffffffffe00, 0x3ff9ffffffffc000
  .quad 0x1fcfffffffffe00, 0x1fcfffffffffe00, 0x1fffffffffffe00, 0x3ffaffffffffc000
  .quad 0x2f97ffffffffc00, 0x2f97ffffffffc00, 0x2fffffffffffc00, 0x5ff67fffffff8000
  .quad 0x2fa7ffffffffc00, 0x2fa7ffffffffc00, 0x2fffffffffffc00, 0x5ff77fffffff8000
  .quad 0xfeffffffffff0, 0xfeffffffffff0, 0xffffffffffff0, 0x1ffdffffffffe00
  .quad 0x2fc7ffffffffc00, 0x2fc7ffffffffc00, 0x2fffffffffffc00, 0x5ff97fffffff8000
  .quad 0x7f3fffffffff0, 0x7f3fffffffff0, 0x7fffffffffff0, 0xffebfffffffe00
  .quad 0x3f8fffffffffa00, 0x3f8fffffffffa00, 0x3fffffffffffa00, 0x7ff4ffffffff4000
  .quad 0x7fbfffffffff0, 0x7fbfffffffff0, 0x7fffffffffff0, 0xfff3fffffffe00
  .quad 0x3f9fffffffffa00, 0x3f9fffffffffa00, 0x3fffffffffffa00, 0x7ff5ffffffff4000
  .quad 0xfeffffffffff0, 0xfeffffffffff0, 0xffffffffffff0, 0x1ffdffffffffe00
  .quad 0x800000000000, 0x800000000000, 0x0, 0x800000000000
  .quad 0x1800000000000, 0x800000000000, 0x0, 0x1800000000000
  .quad 0x5000000000000, 0x1000000000000, 0x0, 0x5000000000000
  .quad 0x2000000000000, 0x1000000000000, 0x0, 0x2000000000000
  .quad 0x3000000000000, 0x1000000000000, 0x0, 0x3000000000000
  .quad 0x4000000000000, 0x1000000000000, 0x0, 0x4000000000000
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00, 0x1fffffffffffe00
  .quad 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0
  .quad 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00, 0x2fffffffffffc00
  .quad 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0
  .quad 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00
  .quad 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0, 0x7fffffffffff0
  .quad 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00, 0x3fffffffffffa00
  .quad 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0, 0xffffffffffff0
  .quad 0x17ffffffffffd, 0x0, 0x17ffffffffffd, 0x0
  .quad 0x17ffffffffffd, 0x0, 0x17ffffffffffd, 0x0
  .quad 0x17ffffffffffd, 0x0, 0x17ffffffffffd, 0x0
  .quad 0x17ffffffffffd, 0x0, 0x2fffffffffffd, 0x0
  .quad 0x2fffffffffffd, 0x0, 0x2fffffffffffd, 0x0
  .quad 0x2fffffffffffd, 0x0, 0x2fffffffffffd, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x1, 0x1, 0x1, 0x1
  .quad 0x7ffffffffffd, 0x0, 0x7ffffffffffd, 0x0
  .quad 0x7ffffffffffd, 0x0, 0x7ffffffffffd, 0x0
  .quad 0x7ffffffffffd, 0x0, 0x7ffffffffffd, 0x0
  .quad 0x7ffffffffffd, 0x0, 0xfffffffffffd, 0x0
  .quad 0xfffffffffffd, 0x0, 0xfffffffffffd, 0x0
  .quad 0xfffffffffffd, 0x0, 0xfffffffffffd, 0x0
  .quad 0x0, 0xfffffffffffe, 0x0, 0xfffffffffffe
  .quad 0x0, 0xfffffffffffe, 0x0, 0x1fffffffffffe
  .quad 0x0, 0x1fffffffffffe, 0x0, 0x1fffffffffffe
  .quad 0x0, 0x1fffffffffffe, 0x0, 0x1fffffffffffe
  .quad 0x0, 0xfffffffffffe, 0x0, 0xfffffffffffe
  .quad 0x0, 0xfffffffffffe, 0x0, 0xfffffffffffe
  .quad 0x1000000000000, 0x0, 0x1000000000000, 0x0
  .quad 0x1000000000000, 0x0, 0x1000000000000, 0x0
  .quad 0x2000000000000, 0x0, 0x2000000000000, 0x0
  .quad 0x2000000000000, 0x0, 0x2000000000000, 0x0
  .quad 0x2f, 0x2f, 0x2f, 0x2f
  .quad 0x2f, 0x2f, 0x30, 0x30
  .quad 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff
  .quad 0x7fffffffffff, 0x7fffffffffff, 0xffffffffffff, 0xffffffffffff
  .quad 0x1000000000000, 0x0, 0x1000000000000, 0x0
  .quad 0x1000000000000, 0x0, 0x2000000000000, 0x0
  .quad 0x2, 0x1, 0x2, 0x1
  .quad 0x2, 0x1, 0x2, 0x1
  .quad 0x0, 0x7ffffffffffd, 0x0, 0x7ffffffffffd
  .quad 0x0, 0x7ffffffffffd, 0x0, 0xfffffffffffd
  .quad 0x0, 0xfffffffffffd, 0x0, 0xfffffffffffd
  .quad 0x0, 0xfffffffffffd, 0x0, 0xfffffffffffd
  .quad 0x0, 0x7ffffffffffd, 0x0, 0x7ffffffffffd
  .quad 0x0, 0x7ffffffffffd, 0x0, 0x7ffffffffffd
  .quad 0x0, 0x1000000000000, 0x0, 0x1000000000000
  .quad 0x0, 0x1000000000000, 0x0, 0x1000000000000
  .quad 0x0, 0x2000000000000, 0x0, 0x2000000000000
  .quad 0x0, 0x2000000000000, 0x0, 0x2000000000000
  .quad 0x0, 0x1000000000000, 0x0, 0x1000000000000
  .quad 0x0, 0x1000000000000, 0x0, 0x2000000000000
  .quad 0x0, 0x7ffffffffffb, 0x0, 0x7ffffffffffb
  .quad 0x0, 0x7ffffffffffb, 0x0, 0x7ffffffffffb
  .quad 0x0, 0xfffffffffffb, 0x0, 0xfffffffffffb
  .quad 0x0, 0xfffffffffff6, 0x0, 0xfffffffffff6
  .quad 0x0, 0x7ffffffffffb, 0x0, 0xfffffffffffb
  .quad 0x0, 0xfffffffffffb, 0x0, 0xfffffffffff6
  .quad 0x5, 0x5, 0x4, 0x4
  .quad 0x4, 0x4, 0x4, 0x4
  .quad 0x1, 0x0, 0xd, 0xc
  .quad 0x3, 0x2, 0xf, 0xe
  .quad 0x1, 0x0, 0xd, 0xc
  .quad 0x3, 0x2, 0x0, 0x0
  .quad 0x3, 0x2, 0x9, 0x8
  .quad 0x5, 0x4, 0xb, 0xa
  .quad 0x5, 0x4, 0x9, 0x8
  .quad 0x7, 0x6, 0xb, 0xa
  .quad 0x5, 0x4, 0x9, 0x8
  .quad 0x7, 0x6, 0x0, 0x0
  .quad 0x2000000000000, 0x0, 0x2000000000000, 0x0
  .quad 0x2000000000000, 0x0, 0x4000000000000, 0x0
  .quad 0x4000000000000, 0x0, 0x4000000000000, 0x0
  .quad 0x4000000000000, 0x0, 0x4000000000000, 0x0
  .quad 0x10007fffffffdfff, 0x10007fffffffdfff, 0x10007fffffffdfff, 0x2000ffffffffdfff
  .quad 0x0, 0x6, 0x1, 0x7
  .quad 0x2, 0x4, 0x3, 0x5
  .quad 0x5, 0x4, 0x5, 0x4
  .quad 0x2, 0x5, 0x3, 0x0
  .quad 0x5, 0x6, 0x5, 0x6
  .quad 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0xffffffffffff
  .quad 0x1fffffffffffc000, 0x1fffffffffffc000, 0x1fffffffffffc000, 0x3fffffffffffc000
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0x1fffffffffffe
  .quad 0x17ffffffffffd, 0x17ffffffffffd, 0x17ffffffffffd, 0x2fffffffffffd
  .quad 0x2fffffffffffa000, 0x2fffffffffffa000, 0x2fffffffffffa000, 0x5fffffffffffa000
  .quad 0xfffffffffffe000, 0xfffffffffffe000, 0xfffffffffffe000, 0x1fffffffffffe000
  .quad 0x5ffffffd5ffffffa, 0x5ffffffd5ffffffa, 0x5ffffffd5ffffffa, 0x5ffffffd5ffffffa
  .quad 0x5ffffffd5ffffffd, 0x5ffffffd5ffffffd, 0x5ffffffd5ffffffd, 0x5ffffffd5ffffffd
  .quad 0x39, 0x0, 0x0, 0x0
  .quad 0x3ffffffffffffff, 0x3ffffffffffffff, 0x3ffffffffffffff, 0x3ffffffffffffff
  .quad 0x1fffffff, 0x1fffffff, 0x1fffffff, 0x1fffffff
  .quad 0xafffffffffffffcb, 0x5fffdffbbffdffd6, 0x57ffdffbbffdffda, 0x4fffdffbbffdffde
  .quad 0xa7fffffbbffdffd4, 0x97fffffbbffdffd7, 0x87fffffbbffdffd9, 0x77fffffbbffdffdb
  .quad 0x4400200000000000, 0x4400200000000000, 0x4400200000000000, 0x4400200000000000
  .quad 0x13fffffffffffff8, 0x13fffffffffffffb, 0x13fffffffffffffb, 0x13fffffffffffffb
  .quad 0x13fffffffffffffb, 0x13fffffffffffffb, 0x13fffffffffffffb, 0x13fffffffffffffb
  .quad 0xffffffffffffffb, 0x0, 0x0, 0x0
  .quad 0x2, 0x2, 0x2, 0x2
  .quad 0xffffffffffffffa, 0xffffffffffffffc, 0xffffffffffffffc, 0xffffffffffffffc
  .quad 0xffffffffffffffc, 0xffffffffffffffc, 0xffffffffffffffc, 0xffffffffffffffc
  .quad 0x7fffffffffffffe, 0x7fffffffffffffe, 0x7fffffffffffffe, 0x7fffffffffffffe
  .quad 0x7fffffffffffffe, 0x7fffffffffffffe, 0x7fffffffffffffe, 0x7fffffffffffffe
  .quad 0x7fffffffffffffe, 0x7fffffffffffffe, 0x7fffffffffffffe, 0x7fffffffffffffe
  .quad 0x3fffffffffffffe, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x8fffffffffffffdb, 0x3fffdffbbffdffde, 0x37ffdffbbffdffe2, 0x2fffdffbbffdffe6
  .quad 0x87fffffbbffdffdc, 0x77fffffbbffdffdf, 0x67fffffbbffdffe1, 0x57fffffbbffdffe3
  .quad 0x1bfffffffffffff4, 0x1bfffffffffffff9, 0x1bfffffffffffff9, 0x1bfffffffffffff9
  .quad 0x1bfffffffffffff9, 0x1bfffffffffffff9, 0x1bfffffffffffff9, 0x1bfffffffffffff9
  .quad 0x8081848505040100, 0x8283868707060302, 0x8081848505040100, 0x8283868707060302
  .quad 0x80090807800a0908, 0x8004030280050403, 0x8007060580080706, 0x8002010080030201
  .quad 0x400000006, 0x400000006, 0x2, 0x2
  .quad 0x1f0000001f, 0x1f0000001f, 0x1f0000001f, 0x1f0000001f
  .quad 0xf0000000f, 0xf0000000f, 0xf0000000f, 0xf0000000f
  .quad 0x8000000180000001, 0x8000000180000001, 0x8000000180000001, 0x8000000180000001
  .quad 0x3ffffffffffffff, 0x3ffffffffffffff, 0x3ffffffffffffff, 0x3ffffffffffffff
  .quad 0x3ffffbfffffffff, 0x3ffffbfffffffff, 0x3ffffbfffffffff, 0x3ffffbfffffffff
  .quad 0x1ffffffffffffff, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x4000000000, 0x4000000000, 0x4000000000, 0x4000000000
  .quad 0x3ffffffffffffff, 0x3ffffffffffffff, 0x3ffffffffffffff, 0x3ffffffffffffff
  .quad 0x3ffffdfffffffff, 0x3ffffdfffffffff, 0x3ffffdfffffffff, 0x3ffffdfffffffff
  .quad 0x1ffffffffffffff, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x2000000000, 0x2000000000, 0x2000000000, 0x2000000000
  .quad 0x1000000010, 0x1000000010, 0x1000000010, 0x1000000010
  .quad 0xff64fff700000000, 0xff64fff700000000, 0xff64fff700000000, 0xff64fff700000000
  .quad 0xff29ffe9ffff0000, 0xff29ffe9ffff0000, 0xff29ffe9ffff0000, 0xff29ffe9ffff0000
  .quad 0xff6afff700000025, 0xff6afff700000025, 0xff6afff700000025, 0xff6afff700000025
  .quad 0xff34ffe9ffffffa8, 0xff34ffe9ffffffa8, 0xff34ffe9ffffffa8, 0xff34ffe9ffffffa8
  .quad 0xfee9ff9cffea025e, 0xfee9ff9cffea025e, 0xfee9ff9cffea025e, 0xfee9ff9cffea025e
  .quad 0x1ffaeffea023f, 0x1ffaeffea023f, 0x1ffaeffea023f, 0x1ffaeffea023f
  .quad 0xffccffea00c4, 0xffccffea00c4, 0xffccffea00c4, 0xffccffea00c4
  .quad 0xffe0fff801d2, 0xffe0fff801d2, 0xffe0fff801d2, 0xffe0fff801d2
  .quad 0xe870050000001700, 0xe870050000001700, 0xe870050000001700, 0xe870050000001700
  .quad 0xff74fff700a0, 0xff74fff700a0, 0xff74fff700a0, 0xff74fff700a0
  .quad 0x38ff32ffe9ffca, 0x38ff32ffe9ffca, 0x38ff32ffe9ffca, 0x38ff32ffe9ffca
  .quad 0xffc900000040, 0xffc900000040, 0xffc900000040, 0xffc900000040
  .quad 0x87001601a00, 0x87001601a00, 0x87001601a00, 0x87001601a00
  .quad 0xffbbfff20001024c, 0xffbbfff20001024c, 0xffbbfff20001024c, 0xffbbfff20001024c
  .quad 0xfff800000175, 0xfff800000175, 0xfff800000175, 0xfff800000175
  .quad 0xffc7fffd00000000, 0xffc7fffd00000000, 0xffc7fffd00000000, 0xffc7fffd00000000
  .quad 0xffb3fff8ffff0000, 0xffb3fff8ffff0000, 0xffb3fff8ffff0000, 0xffb3fff8ffff0000
  .quad 0xffcafffd0000001d, 0xffcafffd0000001d, 0xffcafffd0000001d, 0xffcafffd0000001d
  .quad 0xffb8fff8fffffff9, 0xffb8fff8fffffff9, 0xffb8fff8fffffff9, 0xffb8fff8fffffff9
  .quad 0xff9dffd2fff900bc, 0xff9dffd2fff900bc, 0xff9dffd2fff900bc, 0xff9dffd2fff900bc
  .quad 0x1ffd8fff900a5, 0x1ffd8fff900a5, 0x1ffd8fff900a5, 0x1ffd8fff900a5
  .quad 0xfff4fff90030, 0xfff4fff90030, 0xfff4fff90030, 0xfff4fff90030
  .quad 0xffecfffe007c, 0xffecfffe007c, 0xffecfffe007c, 0xffecfffe007c
  .quad 0xf7d00170000006b0, 0xf7d00170000006b0, 0xf7d00170000006b0, 0xf7d00170000006b0
  .quad 0xffe0fffd0025, 0xffe0fffd0025, 0xffe0fffd0025, 0xffe0fffd0025
  .quad 0x11ffb6fff8ffd8, 0x11ffb6fff8ffd8, 0x11ffb6fff8ffd8, 0x11ffb6fff8ffd8
  .quad 0xfff300000010, 0xfff300000010, 0xfff300000010, 0xfff300000010
  .quad 0x39000700830, 0x39000700830, 0x39000700830, 0x39000700830
  .quad 0xffeafffe000100bd, 0xffeafffe000100bd, 0xffeafffe000100bd, 0xffeafffe000100bd
  .quad 0x100000058, 0x100000058, 0x100000058, 0x100000058
  .quad 0xfed2ffee00000000, 0xfed2ffee00000000, 0xfed2ffee00000000, 0xfed2ffee00000000
  .quad 0xfe5cffd3ffff0000, 0xfe5cffd3ffff0000, 0xfe5cffd3ffff0000, 0xfe5cffd3ffff0000
  .quad 0xfedcffee00000045, 0xfedcffee00000045, 0xfedcffee00000045, 0xfedcffee00000045
  .quad 0xfe70ffd3ffffff4a, 0xfe70ffd3ffffff4a, 0xfe70ffd3ffffff4a, 0xfe70ffd3ffffff4a
  .quad 0xfddfff40ffd404ad, 0xfddfff40ffd404ad, 0xfddfff40ffd404ad, 0xfddfff40ffd404ad
  .quad 0x1ff64ffd40473, 0x1ff64ffd40473, 0x1ff64ffd40473, 0x1ff64ffd40473
  .quad 0xff99ffd40187, 0xff99ffd40187, 0xff99ffd40187, 0xff99ffd40187
  .quad 0xffc8ffef03a0, 0xffc8ffef03a0, 0xffc8ffef03a0, 0xffc8ffef03a0
  .quad 0xd1b009e000002d80, 0xd1b009e000002d80, 0xd1b009e000002d80, 0xd1b009e000002d80
  .quad 0xfee8ffee0142, 0xfee8ffee0142, 0xfee8ffee0142, 0xfee8ffee0142
  .quad 0x70fe6effd3ff9c, 0x70fe6effd3ff9c, 0x70fe6effd3ff9c, 0x70fe6effd3ff9c
  .quad 0xff930000007f, 0xff930000007f, 0xff930000007f, 0xff930000007f
  .quad 0x107002c03350, 0x107002c03350, 0x107002c03350, 0x107002c03350
  .quad 0xff77ffe600010486, 0xff77ffe600010486, 0xff77ffe600010486, 0xff77ffe600010486
  .quad 0xfff0000002ed, 0xfff0000002ed, 0xfff0000002ed, 0xfff0000002ed
  .quad 0x0, 0x0, 0x1, 0x1
  .quad 0x0, 0x1, 0x0, 0x0
  .quad 0x28, 0x2a, 0x2c, 0x2e
  .quad 0xffffffffffffffff, 0x0, 0xffffffffffffffff, 0xffffffffffffffff
  .quad 0x29, 0x2b, 0x2d, 0x2f
  .quad 0x0, 0xffffffffffffffff, 0x0, 0x0
  .quad 0x0, 0x4, 0x2, 0x6
  .quad 0x0, 0x1, 0x4, 0x5
  .quad 0x1, 0x5, 0x3, 0x7
  .quad 0x2, 0x3, 0x6, 0x7
  .quad 0x0, 0x1, 0x0, 0x1
  .quad 0xecec196accc52974, 0x581a0db248b0a77a, 0xc7634d81f4372ddf, 0xffffffffffffffff
  .quad 0xc7634d81f4372ddf, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff
  .quad 0xecec196accc5296d, 0x581a0dac48b0a77a, 0xc7634d81f4372ddf, 0xffffffffffffffe1
  .quad 0xc7634d81f4372ddf, 0xffffffffffffffe1, 0xffffffe1ffffffff, 0xffffffffffffffff
  .quad 0x1, 0x5, 0x9, 0xd
  .quad 0x0, 0xffffffffffffffff, 0x0, 0xffffffffffffffff
  .quad 0xfe00ffbffffffffe, 0xfe80ff7efffffffe, 0xff00ff7fffffffff, 0xff80ff7fffffffff
  .quad 0xfe80ff7fffffffff, 0xff00ff7fffffffff, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xff00000000000000, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe80000000000000, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfe00ffc0fffffffb, 0xfe80ff7bfffffffb, 0xff00ff7fffffffff, 0xff80ff7fffffffff
  .quad 0xfe80ff7fffffffff, 0xff00ff7fffffffff, 0xff80ff7fffffffff, 0x1ff7fffffffff
  .quad 0xfe7ffffffffffffe, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0x1, 0x0, 0x0, 0x0
  .quad 0xfe00ffc0ffffffff, 0xfe80ff7efffffffe, 0xff00ff7fffffffff, 0xff80ff7fffffffff
  .quad 0xfe00ffbafffffff9, 0xfe80ff7efffffffe, 0xff00ff7fffffffff, 0xff80ff7fffffffff
  .quad 0xfd6a2a715a45ffd6, 0xfe5a29546bfdad20, 0xff00ff7c94ffffff, 0xff80ff7fffffffff
  .quad 0xfe3229c1adfc8409, 0xfefd946929fed68f, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfefc950000000010, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe5929fed6800022, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0x2, 0x2, 0x1, 0x1
  .quad 0xffb026fb8e000000, 0xffdcd17e43000000, 0xffb026fb8e000000, 0xffe663bed7800000
  .quad 0xff92c1f562ff0000, 0xffd104fc277f0000, 0xff92c1f562ff0000, 0xffde5c7d9abf0000
  .quad 0xffb3dffb8e000005, 0xffdf2ffe43000005, 0xffb3dffb8e000005, 0xffe877fed7800005
  .quad 0xff9933f562ffffc2, 0xffd4c1fc277fffeb, 0xff9933f562ffffc2, 0xffe184fd9abffff4
  .quad 0xff723dd46df56445, 0xffc2bae992fc2801, 0xff723dd46df56445, 0xffd3a36e4f7d9b17
  .quad 0x199dd51f56441, 0xe0ed0cfc27fd, 0x199dd51f56441, 0x6270a07d9b13
  .quad 0xa0dfdff56373, 0x2724ffc27a9, 0xa0dfdff56373, 0x3e3677fd9ad9
  .quad 0xdf21bfc8f0d, 0x62f785ff4369, 0xdf21bfc8f0d, 0xf778aeffd7c6
  .quad 0xf40cc2cbb0000cd0, 0xfb01e13038000520, 0xf40cc2cbb0000cd0, 0xfc87b0d80c000380
  .quad 0x3ab7efb8e5f, 0x49e0ad7e4323, 0x3ab7efb8e5f, 0xd8ec49bed796
  .quad 0x1b649733f562f8, 0x9cc52c1fc2778, 0x1b649733f562f8, 0x6071f84fd9ab8
  .quad 0x1ddf72000025, 0xaf59d00000c, 0x1ddf72000025, 0x1b7a28800007
  .quad 0x5c3d5a0a9ddc0, 0xe61d6103d8d70, 0x5c3d5a0a9ddc0, 0xbf165282657b0
  .quad 0xffe041f31c010139, 0xfff604f886010081, 0xffe041f31c010139, 0xfffa7c79af01005a
  .quad 0xcff6d50000dc, 0x67fae4800053, 0xcff6d50000dc, 0x53fbc3400035
  .quad 0x0, 0x2000000000000, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0x0, 0x2, 0x0, 0x0
  .quad 0xffe2bc45eb700000, 0xffe2079891a90000, 0xffd66330b8f70000, 0xffe2c8dd47cf0000
  .quad 0xffd946545d6e0000, 0xffd848e0b48e0000, 0xffc80f621adb0000, 0xffd956c1649e0000
  .quad 0xffe4ec7f2cd37b54, 0xffe43d9f8f895d05, 0xffd8f35605611a3f, 0xffe4f8f6edd36dd1
  .quad 0xffdca6f023d84d91, 0xffdbb4f36e2e0869, 0xffcc2fc600f59e45, 0xffdcb70056d153e4
  .quad 0xffcda6e4f72b5c27, 0xffcbd411533adb09, 0xffb73152a688a5c1, 0xffcd7b3e7841524d
  .quad 0x10b8c3e51b403, 0x808871084e44, 0x1091cdd9bb2a4, 0xc8747b0031d2
  .quad 0x2fa8b730f577, 0x22c8fe4d649d, 0x79e6bc57b292, 0x281d10e1918d
  .quad 0xa4de0434adaf, 0xb6c1d5a62ae6, 0x8739edda2665, 0x74167d304891
  .quad 0xfbf16ad84bccd5f0, 0xfbd653d86ddbbc80, 0xfa04969e49f84cf0, 0xfbf03924c483f2a0
  .quad 0xdfb8780e9bac, 0xbd0406b2f425, 0x64addb59cf04, 0x5c1299563ea
  .quad 0x778315e2da030, 0x7bedc345a4483, 0xc552ddca166f6, 0x772d30e737558
  .quad 0xea70593cbe21, 0x805e959ed05, 0x7f1f19a9666c, 0xf47d2db67e96
  .quad 0x79d47c643f2f0, 0x8fd1246328e30, 0x98aca4d2b4500, 0xbc13fa609ea90
  .quad 0xfff8d0b01a9cda7a, 0xfff93771522419d2, 0xfff2c4c9c074c653, 0xfff9260ec4f12f13
  .quad 0x7016846bce15, 0xcb60ce8b0f10, 0xa4686a7f7428, 0xf5d202d780fc
  .quad 0x0, 0x0, 0x0, 0x3000000000000
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0x0, 0x0, 0x0, 0x3
  .quad 0xfe32964233fc9d87, 0xfefdad695bfedf0f, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfd6ad1727c43ffd7, 0xfe5a5b54c7fdbe20, 0xff00ff7cadffffff, 0xff80ff7fffffffff
  .quad 0xfd98458be3fc9d8b, 0xfee7191c33fedf0f, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfc63589e7c43ff05, 0xfe0d32d30bfdbe22, 0xff00ff6619ffffff, 0xff80ff7fffffffff
  .quad 0xfefcae0000000010, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe595bfedf000022, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfee61a0000000010, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe253d3deb665e6d, 0xfefa00c4180e82d1, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfe0c33fedf000024, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfd566b8f2b6b9628, 0xfe53cf43d3687161, 0xff00ff799ca0de36, 0xff80ff7fffffffff
  .quad 0xfef99ca0de3664d0, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe5339d81e019642, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfe3361093c9e5ef3, 0xfefde44c8c256b91, 0xff80ff7fffffffff, 0x3ff7fffffffff
  .quad 0xfd6bf46d7c107ff1, 0xfe5a5ed46f822769, 0xff00ff7cfa429650, 0xff80ff7fffffffff
  .quad 0xfefcfa429650eab0, 0xff80000000000000, 0x0, 0x0
  .quad 0xfdd9967854ad185b, 0xfef74349b5235b0e, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfe59f5d480e169ce, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfcc3b59403119622, 0xfe2e780ae0dd5024, 0xff00ff76f2ebccfd, 0xff80ff7fffffffff
  .quad 0xfef6f2ebccfd5130, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe2de82609de9104, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfe31bd4127fc6a8b, 0xfefd7b68f7fece0f, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfe31e3eee6090505, 0xfefd87b048f89fa8, 0xff80ff7fffffffff, 0x2ff7fffffffff
  .quad 0xfd6983713847ffd6, 0xfe59f7540ffd9c20, 0xff00ff7c7bffffff, 0xff80ff7fffffffff
  .quad 0xfefc7c0000000010, 0xff80000000000000, 0x0, 0x0
  .quad 0xfd69fc854429e612, 0xfe599a9e6febffdb, 0xff00ff7c9e370c3a, 0xff80ff7fffffffff
  .quad 0xfe58f7fece000022, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfefc9e370c3aea20, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe593cbdb5885eaf, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfe33ed9e361cd3bb, 0xfefda7fb384fe890, 0xff80ff7fffffffff, 0x1ff7fffffffff
  .quad 0xfe0cba96e35500aa, 0xfef4743f3574c391, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfd2fbd18c3d7916b, 0xfe485e3611454b6d, 0xff00ff73f14750b7, 0xff80ff7fffffffff
  .quad 0xfef3f14750b783b0, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe47e4bd3fe17a62, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfd6c36a865c79ae5, 0xfe5a45f230975427, 0xff00ff7cfc513f21, 0xff80ff7fffffffff
  .quad 0xfefcfc513f21ac50, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe59f92e3c404d90, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfe24ea0b1859ffb8, 0xfef9a993533ae23c, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfe33217330558106, 0xfefdd421e0fee12a, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfe28d7ab035259dc, 0xfefaf62ab9654a78, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfd564cab2db19cd8, 0xfe53f4d28a0188ba, 0xff00ff799ca01964, 0xff80ff7fffffffff
  .quad 0xfd6c7fbb7e2d2588, 0xfe5a85adfc1fe672, 0xff00ff7cfc17e837, 0xff80ff7fffffffff
  .quad 0xfd5c659823506fec, 0xfe55a6ef21a34402, 0xff00ff7abba54165, 0xff80ff7fffffffff
  .quad 0xfefcfc17e837d8b0, 0xff80000000000000, 0x0, 0x0
  .quad 0xfefabba541653b30, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe59f8c7087a8db2, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfe5578000f482fc2, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfe33cb63c78e00cc, 0xfefd5320b840228d, 0xff80ff7fffffffff, 0x4ff7fffffffff
  .quad 0xfd6c9a6b98e66f1f, 0xfe5ab695bf84d635, 0xff00ff7cfc56bf08, 0xff80ff7fffffffff
  .quad 0xfefcfc56bf085770, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe59f937cb1dbe2d, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfdcb30900a26cf9b, 0xfef4507a35e59584, 0xff80ff7fffffffff, 0xff7fffffffff
  .quad 0xfcae6c7aa8581522, 0xfe2809f2f373513b, 0xff00ff73b452cb9c, 0xff80ff7fffffffff
  .quad 0xfef99ca019640da0, 0xff80000000000000, 0x0, 0x0
  .quad 0xfef3b452cb9c9d00, 0xff80000000000000, 0x0, 0x0
  .quad 0xfe5339d6d49cbbd2, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0xfe276a48f884a0d4, 0xff00000000000000, 0xff80000000000000, 0x0
  .quad 0x20001fffffffe, 0x1fffdfffffffc, 0x1fffffffffffe, 0x1fffffffffffe
  .quad 0x3fafffffffffc00, 0x3fafffffffffc00, 0x3fafffffffffc00, 0x3fafffffffffc00
  .quad 0x3fbfffffffffc00, 0x3fbfffffffffc00, 0x3fbfffffffffc00, 0x3fbfffffffffc00
  .quad 0x3fcfffffffffc00, 0x3fcfffffffffc00, 0x3fcfffffffffc00, 0x3fcfffffffffc00
  .quad 0x5f97ffffffff800, 0x5f97ffffffff800, 0x5f97ffffffff800, 0x5f97ffffffff800
  .quad 0x5fa7ffffffff800, 0x5fa7ffffffff800, 0x5fa7ffffffff800, 0x5fa7ffffffff800
  .quad 0x1fefffffffffe0, 0x1fefffffffffe0, 0x1fefffffffffe0, 0x1fefffffffffe0
  .quad 0x5fc7ffffffff800, 0x5fc7ffffffff800, 0x5fc7ffffffff800, 0x5fc7ffffffff800
  .quad 0xff3ffffffffe0, 0xff3ffffffffe0, 0xff3ffffffffe0, 0xff3ffffffffe0
  .quad 0x7f8fffffffff400, 0x7f8fffffffff400, 0x7f8fffffffff400, 0x7f8fffffffff400
  .quad 0xffbffffffffe0, 0xffbffffffffe0, 0xffbffffffffe0, 0xffbffffffffe0
  .quad 0x7f9fffffffff400, 0x7f9fffffffff400, 0x7f9fffffffff400, 0x7f9fffffffff400
  .quad 0x1fefffffffffe0, 0x1fefffffffffe0, 0x1fefffffffffe0, 0x1fefffffffffe0
  .quad 0x800000000000, 0x800000000000, 0x800000000000, 0x800000000000
  .quad 0x1800000000000, 0x1800000000000, 0x1800000000000, 0x1800000000000
  .quad 0x5000000000000, 0x5000000000000, 0x5000000000000, 0x5000000000000
  .quad 0x1800000000000, 0x1800000000000, 0x1800000000000, 0x1800000000000
  .quad 0x2000000000000, 0x2000000000000, 0x2000000000000, 0x2000000000000
  .quad 0x800000000000, 0x800000000000, 0x800000000000, 0x800000000000
  .quad 0x1800000000000, 0x1800000000000, 0x1800000000000, 0x1800000000000
  .quad 0x3000000000000, 0x3000000000000, 0x3000000000000, 0x3000000000000
  .quad 0x800000000000, 0x800000000000, 0x800000000000, 0x800000000000
  .quad 0x800000000000, 0x800000000000, 0x800000000000, 0x800000000000
  .quad 0x4000000000000, 0x4000000000000, 0x4000000000000, 0x4000000000000
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00
  .quad 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00
  .quad 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00
  .quad 0x5fffffffffff800, 0x5fffffffffff800, 0x5fffffffffff800, 0x5fffffffffff800
  .quad 0x5fffffffffff800, 0x5fffffffffff800, 0x5fffffffffff800, 0x5fffffffffff800
  .quad 0x1fffffffffffe0, 0x1fffffffffffe0, 0x1fffffffffffe0, 0x1fffffffffffe0
  .quad 0x5fffffffffff800, 0x5fffffffffff800, 0x5fffffffffff800, 0x5fffffffffff800
  .quad 0xfffffffffffe0, 0xfffffffffffe0, 0xfffffffffffe0, 0xfffffffffffe0
  .quad 0x7fffffffffff400, 0x7fffffffffff400, 0x7fffffffffff400, 0x7fffffffffff400
  .quad 0xfffffffffffe0, 0xfffffffffffe0, 0xfffffffffffe0, 0xfffffffffffe0
  .quad 0x7fffffffffff400, 0x7fffffffffff400, 0x7fffffffffff400, 0x7fffffffffff400
  .quad 0x1fffffffffffe0, 0x1fffffffffffe0, 0x1fffffffffffe0, 0x1fffffffffffe0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x1ff7ffffffffc00, 0x1ff7ffffffffc00, 0x1ff7ffffffffc00, 0x1ff7ffffffffc00
  .quad 0x3fbfffffffffc00, 0x3fbfffffffffc00, 0x3fbfffffffffc00, 0x3fbfffffffffc00
  .quad 0x1ff7ffffffffc00, 0x1ff7ffffffffc00, 0x1ff7ffffffffc00, 0x1ff7ffffffffc00
  .quad 0x1fe7ffffffffc00, 0x1fe7ffffffffc00, 0x1fe7ffffffffc00, 0x1fe7ffffffffc00
  .quad 0x3fafffffffffc00, 0x3fafffffffffc00, 0x3fafffffffffc00, 0x3fafffffffffc00
  .quad 0x1fe7ffffffffc00, 0x1fe7ffffffffc00, 0x1fe7ffffffffc00, 0x1fe7ffffffffc00
  .quad 0x3fdfffffffffc00, 0x3fdfffffffffc00, 0x3fdfffffffffc00, 0x3fdfffffffffc00
  .quad 0x1ff7ffffffffc00, 0x1ff7ffffffffc00, 0x1ff7ffffffffc00, 0x1ff7ffffffffc00
  .quad 0x1fe7ffffffffc00, 0x1fe7ffffffffc00, 0x1fe7ffffffffc00, 0x1fe7ffffffffc00
  .quad 0x3fcfffffffffc00, 0x3fcfffffffffc00, 0x3fcfffffffffc00, 0x3fcfffffffffc00
  .quad 0x1ff7ffffffffc00, 0x1ff7ffffffffc00, 0x1ff7ffffffffc00, 0x1ff7ffffffffc00
  .quad 0x800000000000, 0x800000000000, 0x800000000000, 0x800000000000
  .quad 0x1800000000000, 0x1800000000000, 0x1800000000000, 0x1800000000000
  .quad 0x5000000000000, 0x5000000000000, 0x5000000000000, 0x5000000000000
  .quad 0x1800000000000, 0x1800000000000, 0x1800000000000, 0x1800000000000
  .quad 0x2000000000000, 0x2000000000000, 0x2000000000000, 0x2000000000000
  .quad 0x800000000000, 0x800000000000, 0x800000000000, 0x800000000000
  .quad 0x1800000000000, 0x1800000000000, 0x1800000000000, 0x1800000000000
  .quad 0x3000000000000, 0x3000000000000, 0x3000000000000, 0x3000000000000
  .quad 0x800000000000, 0x800000000000, 0x800000000000, 0x800000000000
  .quad 0x800000000000, 0x800000000000, 0x800000000000, 0x800000000000
  .quad 0x4000000000000, 0x4000000000000, 0x4000000000000, 0x4000000000000
  .quad 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00
  .quad 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00
  .quad 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00
  .quad 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00
  .quad 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00
  .quad 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00
  .quad 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00
  .quad 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00
  .quad 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00
  .quad 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00, 0x3fffffffffffc00
  .quad 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00, 0x1fffffffffffc00
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x1, 0x2, 0x3
  .quad 0x4, 0x5, 0x6, 0x7
  .quad 0x28, 0x29, 0x2a, 0x2b
  .quad 0x2c, 0x2d, 0x2e, 0x2f
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x7, 0xf, 0x6
  .quad 0x8, 0x8, 0x8, 0x9
  .quad 0x9, 0x5, 0x6, 0x7
  .quad 0x0, 0x1, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x0, 0x1, 0x2, 0x3
  .quad 0x4, 0x5, 0x6, 0x8
  .quad 0x2, 0x5, 0x8, 0xb
  .quad 0x36, 0x39, 0x3c, 0x3f
  .quad 0xffffffffffffffff, 0x0, 0xffffffffffffffff, 0x0
  .quad 0x9, 0x0, 0x3, 0x6
  .quad 0x49, 0x407, 0x407, 0x407
  .quad 0xa8, 0x81, 0x81, 0x81
  .quad 0x12, 0xb, 0xe, 0x11
  .quad 0x7, 0xf, 0xf, 0xf
  .quad 0x10, 0x0, 0x0, 0x0
  .quad 0x1, 0x4, 0x7, 0xa
  .quad 0x35, 0x38, 0x3b, 0x3e
  .quad 0x0, 0x3, 0x6, 0x9
  .quad 0x34, 0x37, 0x3a, 0x3d
  .quad 0x0, 0x0, 0x1, 0x0
  .quad 0x8, 0x8, 0x8, 0x8
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe
  .quad 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe
  .quad 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe
  .quad 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe
  .quad 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe, 0x1fffffffffffe
  .quad 0xfffffffffff9, 0xfffffffffff9, 0xfffffffffff9, 0xfffffffffff9
  .quad 0x27ffffffffffe, 0x27ffffffffffe, 0x27ffffffffffe, 0x27ffffffffffe
  .quad 0x7fffffffffffb, 0x7fffffffffffb, 0x7fffffffffffb, 0x7fffffffffffb
  .quad 0x27ffffffffff8, 0x27ffffffffff8, 0x27ffffffffff8, 0x27ffffffffff8
  .quad 0x2fffffffffffb, 0x2fffffffffffb, 0x2fffffffffffb, 0x2fffffffffffb
  .quad 0xfffffffffffd, 0xfffffffffffd, 0xfffffffffffd, 0xfffffffffffd
  .quad 0x27ffffffffffe, 0x27ffffffffffe, 0x27ffffffffffe, 0x27ffffffffffe
  .quad 0x4fffffffffffb, 0x4fffffffffffb, 0x4fffffffffffb, 0x4fffffffffffb
  .quad 0xfffffffffffb, 0xfffffffffffb, 0xfffffffffffb, 0xfffffffffffb
  .quad 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe, 0xfffffffffffe
  .quad 0x6fffffffffffe, 0x6fffffffffffe, 0x6fffffffffffe, 0x6fffffffffffe
  .quad 0x7, 0x11, 0x1b, 0x25
  .quad 0x2, 0xc, 0x16, 0x20
  .quad 0x1, 0xd, 0x19, 0x25
  .quad 0x7, 0x13, 0x1f, 0x2b
  .quad 0x17fffffffffffffa, 0x17fffffffffffffa, 0xbfffffffffffffa, 0x0
  .quad 0x17fffffffffffffa, 0x17fffffffffffffa, 0xbfffffffffffffd, 0x0
  .quad 0x7fffffffffffffc, 0x7fffffffffffffe, 0x7fffffffffffffe, 0x0
  .quad 0x7fffffffffffffe, 0x7fffffffffffffe, 0x7fffffffffffffe, 0x0
  .quad 0xffffffffffffff8, 0xffffffffffffffc, 0xffffffffffffffc, 0x0
  .quad 0xffffffffffffffc, 0xffffffffffffffc, 0xffffffffffffffc, 0x0
  .quad 0x13fffffffffffff6, 0x13fffffffffffffb, 0x13fffffffffffffb, 0x0
  .quad 0x13fffffffffffffb, 0x13fffffffffffffb, 0x13fffffffffffffb, 0x0
  .quad 0x67ffffffffffffcc, 0x67ffffffffffffe6, 0x67ffffffffffffe6, 0x0
  .quad 0x67ffffffffffffe6, 0x67ffffffffffffe6, 0x67ffffffffffffe6, 0x0
  .quad 0x3fffffffffffffe, 0x3ffffffffffffff, 0x3ffffffffffffff, 0x0
  .quad 0x3ffffffffffffff, 0x3ffffffffffffff, 0x3ffffffffffffff, 0x0
  .quad 0x6fffffffffffffc8, 0x6fffffffffffffe4, 0x6fffffffffffffe4, 0x0
  .quad 0x6fffffffffffffe4, 0x6fffffffffffffe4, 0x6fffffffffffffe4, 0x0
  .quad 0xbfffffffffffffa, 0xbfffffffffffffd, 0xbfffffffffffffd, 0x0
  .quad 0xbfffffffffffffd, 0xbfffffffffffffd, 0xbfffffffffffffd, 0x0
