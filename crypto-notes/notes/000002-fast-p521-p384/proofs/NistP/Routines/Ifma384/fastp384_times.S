#include "fastp_asm.h"
FASTP_TEXT cut_text
  .p2align 4
Lfastp384_times:
#@ stack 25200
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %r14
  movq %rdi, %r12
  movq %rsp, %r13
  subq $25024, %rsp
  andq $-32, %rsp
  leaq 20992(%rsp), %r14
  kmovw %k0, %ebp
  andl $1, %ebp
  movq $0xf0f0f0f0f0f0f0f0, %rax
  kmovq %rax, %k2
  leaq Lfastp384_times(%rip), %rax
  movl $13, %r10d
Lfastp384_times_calls:
  prefetcht1 (%rax)
  prefetcht1 64(%rax)
  subq $-128, %rax
  decl %r10d
  jne Lfastp384_times_calls
  leaq Lu_ifma384lanes27(%rip), %rax
  movl $36, %r10d
Lfastp384_times_texts:
  prefetcht1 (%rax)
  prefetcht1 64(%rax)
  subq $-128, %rax
  decl %r10d
  jne Lfastp384_times_texts
  movl $0x11, %eax
  kmovw %eax, %k1
  movl $0x44, %eax
  kmovw %eax, %k3
  vpbroadcastq 48(%rdx), %ymm0
  vpblendmq 96(%rdx){1to4}, %ymm0, %ymm0{%k3}
  vpblendmq 0(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpbroadcastq Lu_constants+288(%rip), %ymm1
  vpandq %ymm1, %ymm0, %ymm0
  vmovdqu Lu_wide+39712(%rip), %ymm2
  vpsllvq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 1664(%rsp)
  vpbroadcastq 54(%rdx), %ymm0
  vpblendmq 102(%rdx){1to4}, %ymm0, %ymm0{%k3}
  vpblendmq 6(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpandq %ymm1, %ymm0, %ymm0
  vpsllvq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 1696(%rsp)
  vpbroadcastq 60(%rdx), %ymm0
  vpblendmq 108(%rdx){1to4}, %ymm0, %ymm0{%k3}
  vpblendmq 12(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpandq %ymm1, %ymm0, %ymm0
  vpsllvq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 1728(%rsp)
  vpbroadcastq 66(%rdx), %ymm0
  vpblendmq 114(%rdx){1to4}, %ymm0, %ymm0{%k3}
  vpblendmq 18(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpandq %ymm1, %ymm0, %ymm0
  vpsllvq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 1760(%rsp)
  vpbroadcastq 72(%rdx), %ymm0
  vpblendmq 120(%rdx){1to4}, %ymm0, %ymm0{%k3}
  vpblendmq 24(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpandq %ymm1, %ymm0, %ymm0
  vpsllvq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 1792(%rsp)
  vpbroadcastq 78(%rdx), %ymm0
  vpblendmq 126(%rdx){1to4}, %ymm0, %ymm0{%k3}
  vpblendmq 30(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpandq %ymm1, %ymm0, %ymm0
  vpsllvq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 1824(%rsp)
  vpbroadcastq 84(%rdx), %ymm0
  vpblendmq 132(%rdx){1to4}, %ymm0, %ymm0{%k3}
  vpblendmq 36(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpandq %ymm1, %ymm0, %ymm0
  vpsllvq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 1856(%rsp)
  vpbroadcastq 88(%rdx), %ymm0
  vpblendmq 136(%rdx){1to4}, %ymm0, %ymm0{%k3}
  vpblendmq 40(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpsrlq $16, %ymm0, %ymm0
  vpsllvq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 1888(%rsp)
  vpbroadcastq (%rsi), %ymm0
  vpbroadcastq Lu_constants+208(%rip), %ymm1
  vpandq %ymm1, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rsp)
  vmovdqu 0(%rsi), %ymm1
  vpternlogq $60, %ymm0, %ymm0, %ymm1
  vmovdqu64 %ymm1, 0(%rsp)
  vmovdqu Lu_wide+39744(%rip), %ymm1
  vmovdqa64 %ymm0, %ymm2
  vpternlogq $192, %ymm0, %ymm1, %ymm2
  vmovdqu64 %ymm2, 128(%rsp)
  vmovdqu 16(%rsi), %ymm1
  vpternlogq $60, %ymm0, %ymm0, %ymm1
  vmovdqu64 %ymm1, 16(%rsp)
  vmovdqu Lu_wide+39776(%rip), %ymm1
  vpternlogq $192, %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 144(%rsp)
  xorl %eax, %eax
  vmovq 0(%rsp), %xmm0
  vmovq %xmm0, %rax
  vmovq 128(%rsp), %xmm0
  vmovq %xmm0, %rcx
  adcq %rcx, %rax
  movq %rax, 0(%rsp)
  vmovq 8(%rsp), %xmm0
  vmovq %xmm0, %rax
  vmovq 136(%rsp), %xmm0
  vmovq %xmm0, %rcx
  adcq %rcx, %rax
  movq %rax, 8(%rsp)
  vmovq 16(%rsp), %xmm0
  vmovq %xmm0, %rax
  vmovq 144(%rsp), %xmm0
  vmovq %xmm0, %rcx
  adcq %rcx, %rax
  movq %rax, 16(%rsp)
  vmovq 24(%rsp), %xmm0
  vmovq %xmm0, %rax
  vmovq 152(%rsp), %xmm0
  vmovq %xmm0, %rcx
  adcq %rcx, %rax
  movq %rax, 24(%rsp)
  vmovq 32(%rsp), %xmm0
  vmovq %xmm0, %rax
  vmovq 160(%rsp), %xmm0
  vmovq %xmm0, %rcx
  adcq %rcx, %rax
  movq %rax, 32(%rsp)
  vmovq 40(%rsp), %xmm0
  vmovq %xmm0, %rax
  vmovq 168(%rsp), %xmm0
  vmovq %xmm0, %rcx
  adcq %rcx, %rax
  movq %rax, 40(%rsp)
  movq $1, 48(%rsp)
  xorl %eax, %eax
  xorl %ecx, %ecx
  vmovdqu Lu_wide+39808(%rip), %ymm0
  vmovdqu 0(%rsp), %ymm1
  vpternlogq $60, %ymm0, %ymm0, %ymm1
  vmovdqu Lu_wide+39840(%rip), %ymm0
  vmovdqu 16(%rsp), %ymm2
  vpternlogq $190, %ymm1, %ymm0, %ymm2
  vpermq $177, %ymm2, %ymm0
  vpternlogq $252, %ymm2, %ymm0, %ymm2
  vpermq $78, %ymm2, %ymm0
  vpternlogq $252, %ymm2, %ymm0, %ymm2
  vpxorq %xmm0, %xmm0, %xmm0
  vpsubq %ymm2, %ymm0, %ymm0
  vpternlogq $252, %ymm2, %ymm0, %ymm2
  vpsraq $63, %ymm2, %ymm0
  vmovdqu64 %ymm0, 96(%rsp)
  leaq Lu_times384plane(%rip), %r10
  leaq 8832(%rsp), %rdi
  leaq 1664(%rsp), %rsi
  call Lu_ifma384lanes27
  leaq 9088(%rsp), %rdi
  leaq 1664(%rsp), %rsi
  leaq 8832(%rsp), %rdx
Lu_calls94:
  prefetcht1 Lu_calls94+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 8832(%rsp), %rdi
  leaq 9344(%rsp), %rbx
  leaq 1664(%rsp), %rsi
  leaq 9088(%rsp), %rdx
  call Lu_ifma384lanes28
  leaq 9600(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  leaq 8832(%rsp), %rdx
Lu_calls95:
  prefetcht1 Lu_calls95+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 8832(%rsp), %rdi
  leaq 9600(%rsp), %rsi
  leaq 1664(%rsp), %rdx
  call Lu_ifma384lanes29
  leaq 9344(%rsp), %rdi
  leaq 9600(%rsp), %rsi
Lu_calls96:
  prefetcht1 Lu_calls96+512(%rip)
  call Lu_ifma384lanes30
  leaq 9856(%rsp), %rdi
  leaq 8832(%rsp), %rsi
  leaq 9344(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 8832(%rsp), %rdi
  leaq 9856(%rsp), %rsi
Lu_calls97:
  prefetcht1 Lu_calls97+512(%rip)
  call Lu_ifma384lanes31
  leaq 9344(%rsp), %rdi
  leaq 9600(%rsp), %rsi
  leaq 8832(%rsp), %rdx
  call Lu_ifma384lanes32
  leaq 9600(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  leaq 8832(%rsp), %rdx
Lu_calls98:
  prefetcht1 Lu_calls98+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9344(%rsp), %rdi
  leaq 9600(%rsp), %rsi
  leaq 9856(%rsp), %rdx
  leaq 9088(%rsp), %rcx
  call Lu_ifma384lanes33
  leaq 9088(%rsp), %rdi
  leaq 9600(%rsp), %rsi
  leaq 9856(%rsp), %rdx
  leaq 8832(%rsp), %rcx
Lu_calls99:
  prefetcht1 Lu_calls99+512(%rip)
  call Lu_ifma384lanes34
  leaq 8832(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  leaq 9088(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9088(%rsp), %rdi
  leaq 8832(%rsp), %rsi
Lu_calls100:
  prefetcht1 Lu_calls100+512(%rip)
  call Lu_ifma384lanes35
  leaq 128(%rsp), %r9
  vmovdqu 9088(%rsp), %ymm0
  vpaddq Lu_wide+23456(%rip), %ymm0, %ymm0
  vmovdqu 9120(%rsp), %ymm1
  vpaddq Lu_wide+23488(%rip), %ymm1, %ymm1
  vmovdqu 9152(%rsp), %ymm2
  vpaddq Lu_wide+23520(%rip), %ymm2, %ymm2
  vmovdqu 9184(%rsp), %ymm3
  vmovdqu Lu_wide+23552(%rip), %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 9216(%rsp), %ymm4, %ymm5
  vpaddq 9248(%rsp), %ymm4, %ymm6
  vpaddq 9280(%rsp), %ymm4, %ymm7
  vpaddq 9312(%rsp), %ymm4, %ymm4
  vmovdqu64 %ymm0, 0(%r9)
  vmovdqu64 %ymm1, 32(%r9)
  vmovdqu64 %ymm2, 64(%r9)
  vmovdqu64 %ymm3, 96(%r9)
  vmovdqu64 %ymm5, 128(%r9)
  vmovdqu64 %ymm6, 160(%r9)
  vmovdqu64 %ymm7, 192(%r9)
  vmovdqu64 %ymm4, 224(%r9)
  leaq 1664(%rsp), %rdi
Lfastp384_times_planes:
  leaq Lfastp384_times_planes(%rip), %r10
  leaq Lu_wide+37920(%rip), %r8
  movl $1, %ecx
  call Lu_times384plane
  movl $1, %ecx
  call Lu_times384plane
  movl $94, %ecx
  call Lu_times384plane
  movl $1, %ecx
  call Lu_times384plane
  movl $1, %ecx
  call Lu_times384plane
  movl $94, %ecx
  call Lu_times384plane
  movl $1, %ecx
  call Lu_times384plane
  movl $1, %ecx
  call Lu_times384plane
  movl $94, %ecx
  call Lu_times384plane
  movl $1, %ecx
  call Lu_times384plane
  movl $1, %ecx
  call Lu_times384plane
  movl $0, %ecx
  call Lu_times384plane
  vmovdqu Lu_wide+39584(%rip), %ymm0
  vmovdqu 2432(%rsp), %ymm1
  vmovdqu 1664(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 3968(%rsp), %ymm3
  vmovdqu 3200(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqu Lu_wide+39616(%rip), %ymm5
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu Lu_wide+39648(%rip), %ymm7
  vmovdqu 1664(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3200(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vmovdqu Lu_wide+39680(%rip), %ymm9
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 4736(%rsp)
  vmovdqu64 %ymm3, 4992(%rsp)
  vmovdqu64 %ymm2, 5248(%rsp)
  vmovdqu64 %ymm8, 5504(%rsp)
  vmovdqu 2464(%rsp), %ymm1
  vmovdqu 1696(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4000(%rsp), %ymm3
  vmovdqu 3232(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 1696(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3232(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 4768(%rsp)
  vmovdqu64 %ymm3, 5024(%rsp)
  vmovdqu64 %ymm2, 5280(%rsp)
  vmovdqu64 %ymm8, 5536(%rsp)
  vmovdqu 2496(%rsp), %ymm1
  vmovdqu 1728(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4032(%rsp), %ymm3
  vmovdqu 3264(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 1728(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3264(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 4800(%rsp)
  vmovdqu64 %ymm3, 5056(%rsp)
  vmovdqu64 %ymm2, 5312(%rsp)
  vmovdqu64 %ymm8, 5568(%rsp)
  vmovdqu 2528(%rsp), %ymm1
  vmovdqu 1760(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4064(%rsp), %ymm3
  vmovdqu 3296(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 1760(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3296(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 4832(%rsp)
  vmovdqu64 %ymm3, 5088(%rsp)
  vmovdqu64 %ymm2, 5344(%rsp)
  vmovdqu64 %ymm8, 5600(%rsp)
  vmovdqu 2560(%rsp), %ymm1
  vmovdqu 1792(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4096(%rsp), %ymm3
  vmovdqu 3328(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 1792(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3328(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 4864(%rsp)
  vmovdqu64 %ymm3, 5120(%rsp)
  vmovdqu64 %ymm2, 5376(%rsp)
  vmovdqu64 %ymm8, 5632(%rsp)
  vmovdqu 2592(%rsp), %ymm1
  vmovdqu 1824(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4128(%rsp), %ymm3
  vmovdqu 3360(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 1824(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3360(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 4896(%rsp)
  vmovdqu64 %ymm3, 5152(%rsp)
  vmovdqu64 %ymm2, 5408(%rsp)
  vmovdqu64 %ymm8, 5664(%rsp)
  vmovdqu 2624(%rsp), %ymm1
  vmovdqu 1856(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4160(%rsp), %ymm3
  vmovdqu 3392(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 1856(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3392(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 4928(%rsp)
  vmovdqu64 %ymm3, 5184(%rsp)
  vmovdqu64 %ymm2, 5440(%rsp)
  vmovdqu64 %ymm8, 5696(%rsp)
  vmovdqu 2656(%rsp), %ymm1
  vmovdqu 1888(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4192(%rsp), %ymm3
  vmovdqu 3424(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 1888(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3424(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 4960(%rsp)
  vmovdqu64 %ymm3, 5216(%rsp)
  vmovdqu64 %ymm2, 5472(%rsp)
  vmovdqu64 %ymm8, 5728(%rsp)
  vmovdqu 2688(%rsp), %ymm1
  vmovdqu 1920(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4224(%rsp), %ymm3
  vmovdqu 3456(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 1920(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3456(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 5760(%rsp)
  vmovdqu64 %ymm2, 6272(%rsp)
  vmovdqu64 %ymm8, 6528(%rsp)
  vmovdqu 2720(%rsp), %ymm1
  vmovdqu 1952(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4256(%rsp), %ymm3
  vmovdqu 3488(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 1952(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3488(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 5792(%rsp)
  vmovdqu64 %ymm2, 6304(%rsp)
  vmovdqu64 %ymm8, 6560(%rsp)
  vmovdqu 2752(%rsp), %ymm1
  vmovdqu 1984(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4288(%rsp), %ymm3
  vmovdqu 3520(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 1984(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3520(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 5824(%rsp)
  vmovdqu64 %ymm2, 6336(%rsp)
  vmovdqu64 %ymm8, 6592(%rsp)
  vmovdqu 2784(%rsp), %ymm1
  vmovdqu 2016(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4320(%rsp), %ymm3
  vmovdqu 3552(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 2016(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3552(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 5856(%rsp)
  vmovdqu64 %ymm2, 6368(%rsp)
  vmovdqu64 %ymm8, 6624(%rsp)
  vmovdqu 2816(%rsp), %ymm1
  vmovdqu 2048(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4352(%rsp), %ymm3
  vmovdqu 3584(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 2048(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3584(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 5888(%rsp)
  vmovdqu64 %ymm2, 6400(%rsp)
  vmovdqu64 %ymm8, 6656(%rsp)
  vmovdqu 2848(%rsp), %ymm1
  vmovdqu 2080(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4384(%rsp), %ymm3
  vmovdqu 3616(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 2080(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3616(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 5920(%rsp)
  vmovdqu64 %ymm2, 6432(%rsp)
  vmovdqu64 %ymm8, 6688(%rsp)
  vmovdqu 2880(%rsp), %ymm1
  vmovdqu 2112(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4416(%rsp), %ymm3
  vmovdqu 3648(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 2112(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3648(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 5952(%rsp)
  vmovdqu64 %ymm2, 6464(%rsp)
  vmovdqu64 %ymm8, 6720(%rsp)
  vmovdqu 2912(%rsp), %ymm1
  vmovdqu 2144(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4448(%rsp), %ymm3
  vmovdqu 3680(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 2144(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3680(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 5984(%rsp)
  vmovdqu64 %ymm2, 6496(%rsp)
  vmovdqu64 %ymm8, 6752(%rsp)
  vmovdqu 2944(%rsp), %ymm1
  vmovdqu 2176(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4480(%rsp), %ymm3
  vmovdqu 3712(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 2176(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3712(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 6784(%rsp)
  vmovdqu64 %ymm3, 7040(%rsp)
  vmovdqu64 %ymm2, 7296(%rsp)
  vmovdqu64 %ymm8, 7552(%rsp)
  vmovdqu 2976(%rsp), %ymm1
  vmovdqu 2208(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4512(%rsp), %ymm3
  vmovdqu 3744(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 2208(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3744(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 6816(%rsp)
  vmovdqu64 %ymm3, 7072(%rsp)
  vmovdqu64 %ymm2, 7328(%rsp)
  vmovdqu64 %ymm8, 7584(%rsp)
  vmovdqu 3008(%rsp), %ymm1
  vmovdqu 2240(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4544(%rsp), %ymm3
  vmovdqu 3776(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 2240(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3776(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 6848(%rsp)
  vmovdqu64 %ymm3, 7104(%rsp)
  vmovdqu64 %ymm2, 7360(%rsp)
  vmovdqu64 %ymm8, 7616(%rsp)
  vmovdqu 3040(%rsp), %ymm1
  vmovdqu 2272(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4576(%rsp), %ymm3
  vmovdqu 3808(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 2272(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3808(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 6880(%rsp)
  vmovdqu64 %ymm3, 7136(%rsp)
  vmovdqu64 %ymm2, 7392(%rsp)
  vmovdqu64 %ymm8, 7648(%rsp)
  vmovdqu 3072(%rsp), %ymm1
  vmovdqu 2304(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4608(%rsp), %ymm3
  vmovdqu 3840(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 2304(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3840(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 6912(%rsp)
  vmovdqu64 %ymm3, 7168(%rsp)
  vmovdqu64 %ymm2, 7424(%rsp)
  vmovdqu64 %ymm8, 7680(%rsp)
  vmovdqu 3104(%rsp), %ymm1
  vmovdqu 2336(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4640(%rsp), %ymm3
  vmovdqu 3872(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 2336(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3872(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 6944(%rsp)
  vmovdqu64 %ymm3, 7200(%rsp)
  vmovdqu64 %ymm2, 7456(%rsp)
  vmovdqu64 %ymm8, 7712(%rsp)
  vmovdqu 3136(%rsp), %ymm1
  vmovdqu 2368(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4672(%rsp), %ymm3
  vmovdqu 3904(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 2368(%rsp), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 3904(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 6976(%rsp)
  vmovdqu64 %ymm3, 7232(%rsp)
  vmovdqu64 %ymm2, 7488(%rsp)
  vmovdqu64 %ymm8, 7744(%rsp)
  vmovdqu 3168(%rsp), %ymm1
  vmovdqu 2400(%rsp), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 4704(%rsp), %ymm3
  vmovdqu 3936(%rsp), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm0
  vpermt2q %ymm4, %ymm5, %ymm0
  vmovdqu 2400(%rsp), %ymm6
  vpermt2q %ymm1, %ymm7, %ymm6
  vmovdqu 3936(%rsp), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm6, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm6
  vmovdqu64 %ymm0, 7008(%rsp)
  vmovdqu64 %ymm3, 7264(%rsp)
  vmovdqu64 %ymm2, 7520(%rsp)
  vmovdqu64 %ymm6, 7776(%rsp)
  vpbroadcastq 0(%rsp), %ymm0
  vmovdqu Lu_wide+39872(%rip), %ymm1
  vpsrlvq %ymm1, %ymm0, %ymm0
  vpsllq $60, %ymm0, %ymm2
  vpsraq $63, %ymm2, %ymm2
  vpbroadcastq Lu_constants+1504(%rip), %ymm3
  vpternlogq $130, %ymm3, %ymm2, %ymm0
  vmovdqu64 %ymm0, 128(%rsp)
  vmovdqu Lu_wide+39904(%rip), %ymm0
  vpbroadcastq 64(%rsp), %ymm4
  vpternlogq $150, %ymm4, %ymm0, %ymm2
  vmovdqu64 %ymm2, 160(%rsp)
  vpbroadcastq 12(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 192(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 224(%rsp)
  vpbroadcastq 24(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 256(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 288(%rsp)
  vpbroadcastq 36(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 320(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 352(%rsp)
  vpbroadcastq 2(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 384(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 416(%rsp)
  vpbroadcastq 14(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 448(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 480(%rsp)
  vpbroadcastq 26(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 512(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 544(%rsp)
  vpbroadcastq 38(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 576(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 608(%rsp)
  vpbroadcastq 4(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 640(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 672(%rsp)
  vpbroadcastq 16(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 704(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 736(%rsp)
  vpbroadcastq 28(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 768(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 800(%rsp)
  vpbroadcastq 40(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 832(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 864(%rsp)
  vpbroadcastq 6(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 896(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 928(%rsp)
  vpbroadcastq 18(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 960(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 992(%rsp)
  vpbroadcastq 30(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 1024(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 1056(%rsp)
  vpbroadcastq 42(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 1088(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 1120(%rsp)
  vpbroadcastq 8(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 1152(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 1184(%rsp)
  vpbroadcastq 20(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 1216(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 1248(%rsp)
  vpbroadcastq 32(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 1280(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 1312(%rsp)
  vpbroadcastq 44(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 1344(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 1376(%rsp)
  vpbroadcastq 10(%rsp), %ymm0
  vpsrlvq %ymm1, %ymm0, %ymm0
  vpsllq $60, %ymm0, %ymm2
  vpsraq $63, %ymm2, %ymm2
  vpternlogq $130, %ymm3, %ymm2, %ymm0
  vmovdqu64 %ymm0, 1408(%rsp)
  vmovdqu Lu_wide+39552(%rip), %ymm0
  vpternlogq $150, %ymm4, %ymm0, %ymm2
  vmovdqu64 %ymm2, 1440(%rsp)
  vpbroadcastq 22(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 1472(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 1504(%rsp)
  vpbroadcastq 34(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm2
  vpsllq $60, %ymm2, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $130, %ymm3, %ymm5, %ymm2
  vmovdqu64 %ymm2, 1536(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm5
  vmovdqu64 %ymm5, 1568(%rsp)
  vpbroadcastq 46(%rsp), %ymm2
  vpsrlvq %ymm1, %ymm2, %ymm1
  vpsllq $60, %ymm1, %ymm2
  vpsraq $63, %ymm2, %ymm2
  vpternlogq $130, %ymm3, %ymm2, %ymm1
  vmovdqu64 %ymm1, 1600(%rsp)
  vpternlogq $150, %ymm4, %ymm0, %ymm2
  vmovdqu64 %ymm2, 1632(%rsp)
  leaq Lu_ifma384lanes0(%rip), %r10
  xorl %ebp, %ebp
  leaq 8832(%rsp), %rdi
  leaq 5504(%rsp), %rsi
  leaq 4736(%rsp), %rdx
  leaq 5248(%rsp), %rcx
  call Lu_ifma384lanes36
  leaq 9088(%rsp), %rdi
  leaq 6528(%rsp), %rsi
  leaq 5760(%rsp), %rdx
  leaq 6272(%rsp), %rcx
Lu_calls101:
  prefetcht1 Lu_calls101+512(%rip)
  call Lu_ifma384lanes36
  leaq 9344(%rsp), %rdi
  leaq 8832(%rsp), %rsi
  leaq 9088(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step2
  lfence
Lfastp384_times_step2:
  leaq 8832(%rsp), %rdi
  leaq 5504(%rsp), %rsi
  leaq 4736(%rsp), %rdx
Lu_calls102:
  prefetcht1 Lu_calls102+512(%rip)
  call Lu_ifma384lanes37
  leaq 9088(%rsp), %rdi
  leaq 7552(%rsp), %rsi
  leaq 6784(%rsp), %rdx
  call Lu_ifma384lanes37
  leaq 9600(%rsp), %rdi
  leaq 9088(%rsp), %rsi
  leaq 4992(%rsp), %rdx
Lu_calls103:
  prefetcht1 Lu_calls103+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step5
  lfence
Lfastp384_times_step5:
  leaq 9088(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  leaq 7040(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9344(%rsp), %rdi
  leaq 6784(%rsp), %rsi
  leaq 4992(%rsp), %rdx
Lu_calls104:
  prefetcht1 Lu_calls104+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9856(%rsp), %rdi
  leaq 5248(%rsp), %rsi
  leaq 9088(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step8
  lfence
Lfastp384_times_step8:
  leaq 10112(%rsp), %rdi
  leaq 8832(%rsp), %rsi
  leaq 9088(%rsp), %rdx
Lu_calls105:
  prefetcht1 Lu_calls105+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 8832(%rsp), %rdi
  leaq 4736(%rsp), %rsi
  leaq 9088(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9088(%rsp), %rdi
  leaq 7296(%rsp), %rsi
  leaq 4992(%rsp), %rdx
Lu_calls106:
  prefetcht1 Lu_calls106+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step11
  lfence
Lfastp384_times_step11:
  leaq 10368(%rsp), %rdi
  leaq 9856(%rsp), %rsi
  call Lu_ifma384lanes38
  leaq 10624(%rsp), %rdi
  leaq 10112(%rsp), %rsi
  leaq 8832(%rsp), %rdx
Lu_calls107:
  prefetcht1 Lu_calls107+512(%rip)
  call Lu_ifma384lanes39
  leaq 10880(%rsp), %rdi
  leaq 9600(%rsp), %rsi
  leaq 9344(%rsp), %rdx
  call Lu_ifma384lanes39
  kortestb %k0, %k0
  je Lfastp384_times_step14
  lfence
Lfastp384_times_step14:
  leaq 11136(%rsp), %rdi
  leaq 10368(%rsp), %rsi
  leaq 10624(%rsp), %rdx
Lu_calls108:
  prefetcht1 Lu_calls108+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 10624(%rsp), %rdi
  leaq 9088(%rsp), %rsi
  call Lu_ifma384lanes38
  leaq 11392(%rsp), %rdi
  leaq 10368(%rsp), %rsi
  leaq 10112(%rsp), %rdx
Lu_calls109:
  prefetcht1 Lu_calls109+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step17
  lfence
Lfastp384_times_step17:
  leaq 10368(%rsp), %rdi
  leaq 10624(%rsp), %rsi
  leaq 10880(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 10880(%rsp), %rdi
  leaq 10624(%rsp), %rsi
  leaq 9600(%rsp), %rdx
Lu_calls110:
  prefetcht1 Lu_calls110+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 10624(%rsp), %rdi
  leaq 10112(%rsp), %rsi
  leaq 8832(%rsp), %rdx
  leaq 9856(%rsp), %rcx
  call Lu_ifma384lanes40
  kortestb %k0, %k0
  je Lfastp384_times_step20
  lfence
Lfastp384_times_step20:
  leaq 11648(%rsp), %rdi
  leaq 11136(%rsp), %rsi
  leaq 11392(%rsp), %rdx
Lu_calls111:
  prefetcht1 Lu_calls111+512(%rip)
  call Lu_ifma384lanes41
  leaq 11392(%rsp), %rdi
  leaq 9600(%rsp), %rsi
  leaq 9344(%rsp), %rdx
  leaq 9088(%rsp), %rcx
  call Lu_ifma384lanes40
  leaq 11904(%rsp), %rdi
  leaq 10624(%rsp), %rsi
  leaq 11648(%rsp), %rdx
Lu_calls112:
  prefetcht1 Lu_calls112+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes42
  kortestb %k0, %k0
  je Lfastp384_times_step23
  lfence
Lfastp384_times_step23:
  leaq 10624(%rsp), %rdi
  leaq 10368(%rsp), %rsi
  leaq 10880(%rsp), %rdx
  call Lu_ifma384lanes41
  leaq 10880(%rsp), %rdi
  leaq 10368(%rsp), %rsi
Lu_calls113:
  prefetcht1 Lu_calls113+512(%rip)
  call Lu_ifma384lanes43
  leaq 11648(%rsp), %rdi
  leaq 11392(%rsp), %rsi
  leaq 10624(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes42
  kortestb %k0, %k0
  je Lfastp384_times_step26
  lfence
Lfastp384_times_step26:
  leaq 10624(%rsp), %rdi
  leaq 10880(%rsp), %rsi
  leaq 9344(%rsp), %rdx
Lu_calls114:
  prefetcht1 Lu_calls114+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9344(%rsp), %rdi
  leaq 11904(%rsp), %rsi
  leaq 11136(%rsp), %rdx
  call Lu_ifma384lanes44
  leaq 12160(%rsp), %rdi
  leaq 11648(%rsp), %rsi
  leaq 10368(%rsp), %rdx
Lu_calls115:
  prefetcht1 Lu_calls115+512(%rip)
  call Lu_ifma384lanes44
  kortestb %k0, %k0
  je Lfastp384_times_step29
  lfence
Lfastp384_times_step29:
  leaq 10368(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  leaq 11648(%rsp), %rdx
  call Lu_ifma384lanes45
  leaq 12416(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  leaq 12160(%rsp), %rdx
Lu_calls116:
  prefetcht1 Lu_calls116+512(%rip)
  call Lu_ifma384lanes45
  leaq 12672(%rsp), %rdi
  leaq 11392(%rsp), %rsi
  leaq 10624(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step32
  lfence
Lfastp384_times_step32:
  leaq 11392(%rsp), %rdi
  leaq 12160(%rsp), %rsi
  leaq 11904(%rsp), %rdx
Lu_calls117:
  prefetcht1 Lu_calls117+512(%rip)
  call Lu_ifma384lanes45
  leaq 12928(%rsp), %rdi
  leaq 11904(%rsp), %rsi
  leaq 11648(%rsp), %rdx
  call Lu_ifma384lanes45
  leaq 13184(%rsp), %rdi
  leaq 12416(%rsp), %rsi
  leaq 11392(%rsp), %rdx
Lu_calls118:
  prefetcht1 Lu_calls118+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step35
  lfence
Lfastp384_times_step35:
  leaq 13440(%rsp), %rdi
  leaq 10368(%rsp), %rsi
  leaq 12928(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 13696(%rsp), %rdi
  leaq 12672(%rsp), %rsi
Lu_calls119:
  prefetcht1 Lu_calls119+512(%rip)
  call Lu_ifma384lanes7
  leaq 12672(%rsp), %rdi
  leaq 12160(%rsp), %rsi
  leaq 13696(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes42
  kortestb %k0, %k0
  je Lfastp384_times_step38
  lfence
Lfastp384_times_step38:
  leaq 13696(%rsp), %rdi
  leaq 13184(%rsp), %rsi
  leaq 13440(%rsp), %rdx
Lu_calls120:
  prefetcht1 Lu_calls120+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 13952(%rsp), %rdi
  leaq 7040(%rsp), %rsi
  leaq 4992(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 14208(%rsp), %rdi
  leaq 13696(%rsp), %rsi
  leaq 12672(%rsp), %rdx
Lu_calls121:
  prefetcht1 Lu_calls121+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step41
  lfence
Lfastp384_times_step41:
  leaq 12672(%rsp), %rdi
  leaq 13952(%rsp), %rsi
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes3
  leaq 14464(%rsp), %rdi
  leaq 14208(%rsp), %rsi
Lu_calls122:
  prefetcht1 Lu_calls122+512(%rip)
  call Lu_ifma384lanes8
  leaq 14720(%rsp), %rdi
  leaq 13952(%rsp), %rsi
  call Lu_ifma384lanes46
  kortestb %k0, %k0
  je Lfastp384_times_step44
  lfence
Lfastp384_times_step44:
  leaq 13952(%rsp), %rdi
  leaq 14208(%rsp), %rsi
  leaq 14464(%rsp), %rdx
Lu_calls123:
  prefetcht1 Lu_calls123+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 14208(%rsp), %rdi
  leaq 14720(%rsp), %rsi
  leaq 12672(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 12672(%rsp), %rdi
  leaq 6784(%rsp), %rsi
Lu_calls124:
  prefetcht1 Lu_calls124+512(%rip)
  call Lu_ifma384lanes38
  kortestb %k0, %k0
  je Lfastp384_times_step47
  lfence
Lfastp384_times_step47:
  leaq 14720(%rsp), %rdi
  leaq 13952(%rsp), %rsi
  call Lu_ifma384lanes9
  leaq 14976(%rsp), %rdi
  leaq 14464(%rsp), %rsi
  leaq 14720(%rsp), %rdx
Lu_calls125:
  prefetcht1 Lu_calls125+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 14464(%rsp), %rdi
  leaq 12672(%rsp), %rsi
  leaq 14208(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step50
  lfence
Lfastp384_times_step50:
  leaq 12672(%rsp), %rdi
  leaq 11136(%rsp), %rsi
Lu_calls126:
  prefetcht1 Lu_calls126+512(%rip)
  call Lu_ifma384lanes43
  leaq 11136(%rsp), %rdi
  leaq 10112(%rsp), %rsi
  leaq 9856(%rsp), %rdx
  call Lu_ifma384lanes45
  leaq 9856(%rsp), %rdi
  leaq 9600(%rsp), %rsi
  leaq 9088(%rsp), %rdx
Lu_calls127:
  prefetcht1 Lu_calls127+512(%rip)
  call Lu_ifma384lanes45
  kortestb %k0, %k0
  je Lfastp384_times_step53
  lfence
Lfastp384_times_step53:
  leaq 9088(%rsp), %rdi
  leaq 12672(%rsp), %rsi
  leaq 8832(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 8832(%rsp), %rdi
  leaq 14464(%rsp), %rsi
  leaq 14976(%rsp), %rdx
Lu_calls128:
  prefetcht1 Lu_calls128+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9600(%rsp), %rdi
  leaq 12672(%rsp), %rsi
  leaq 11136(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step56
  lfence
Lfastp384_times_step56:
  leaq 10112(%rsp), %rdi
  leaq 8832(%rsp), %rsi
  leaq 13696(%rsp), %rdx
Lu_calls129:
  prefetcht1 Lu_calls129+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 11136(%rsp), %rdi
  leaq 8832(%rsp), %rsi
  call Lu_ifma384lanes43
  leaq 8832(%rsp), %rdi
  leaq 11136(%rsp), %rsi
  leaq 13440(%rsp), %rdx
Lu_calls130:
  prefetcht1 Lu_calls130+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step59
  lfence
Lfastp384_times_step59:
  leaq 12672(%rsp), %rdi
  leaq 10112(%rsp), %rsi
  call Lu_ifma384lanes43
  leaq 13440(%rsp), %rdi
  leaq 11136(%rsp), %rsi
  leaq 13184(%rsp), %rdx
Lu_calls131:
  prefetcht1 Lu_calls131+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 11136(%rsp), %rdi
  leaq 12672(%rsp), %rsi
  leaq 10112(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step62
  lfence
Lfastp384_times_step62:
  leaq 10112(%rsp), %rdi
  leaq 10880(%rsp), %rsi
  leaq 9856(%rsp), %rdx
Lu_calls132:
  prefetcht1 Lu_calls132+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9856(%rsp), %rdi
  leaq 8832(%rsp), %rsi
  leaq 11392(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 10880(%rsp), %rdi
  leaq 8832(%rsp), %rsi
  leaq 12416(%rsp), %rdx
Lu_calls133:
  prefetcht1 Lu_calls133+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step65
  lfence
Lfastp384_times_step65:
  leaq 8832(%rsp), %rdi
  leaq 13440(%rsp), %rsi
  leaq 10368(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 10368(%rsp), %rdi
  leaq 13440(%rsp), %rsi
  leaq 12928(%rsp), %rdx
Lu_calls134:
  prefetcht1 Lu_calls134+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 11392(%rsp), %rdi
  leaq 10624(%rsp), %rsi
  leaq 9088(%rsp), %rdx
  call Lu_ifma384lanes45
  kortestb %k0, %k0
  je Lfastp384_times_step68
  lfence
Lfastp384_times_step68:
  leaq 12416(%rsp), %rdi
  leaq 12160(%rsp), %rsi
  leaq 11136(%rsp), %rdx
Lu_calls135:
  prefetcht1 Lu_calls135+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 12160(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  leaq 11136(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9344(%rsp), %rdi
  leaq 10624(%rsp), %rsi
  leaq 9600(%rsp), %rdx
Lu_calls136:
  prefetcht1 Lu_calls136+512(%rip)
  call Lu_ifma384lanes47
  kortestb %k0, %k0
  je Lfastp384_times_step71
  lfence
Lfastp384_times_step71:
  leaq 10624(%rsp), %rdi
  leaq 11904(%rsp), %rsi
  leaq 11136(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 11904(%rsp), %rdi
  leaq 12928(%rsp), %rbx
  leaq 10112(%rsp), %rsi
  leaq 9600(%rsp), %rdx
Lu_calls137:
  prefetcht1 Lu_calls137+512(%rip)
  call Lu_ifma384lanes48
  leaq 13184(%rsp), %rdi
  leaq 11648(%rsp), %rsi
  leaq 11136(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step74
  lfence
Lfastp384_times_step74:
  leaq 11648(%rsp), %rdi
  leaq 13440(%rsp), %rbx
  leaq 10112(%rsp), %rsi
  leaq 9088(%rsp), %rdx
Lu_calls138:
  prefetcht1 Lu_calls138+512(%rip)
  call Lu_ifma384lanes48
  leaq 10112(%rsp), %rdi
  leaq 11392(%rsp), %rsi
  leaq 9856(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9856(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  leaq 10880(%rsp), %rdx
Lu_calls139:
  prefetcht1 Lu_calls139+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step77
  lfence
Lfastp384_times_step77:
  leaq 9344(%rsp), %rdi
  leaq 12928(%rsp), %rsi
  leaq 8832(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 10880(%rsp), %rdi
  leaq 13440(%rsp), %rsi
  leaq 10368(%rsp), %rdx
Lu_calls140:
  prefetcht1 Lu_calls140+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 11392(%rsp), %rdi
  leaq 11648(%rsp), %rsi
  leaq 10368(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step80
  lfence
Lfastp384_times_step80:
  leaq 10368(%rsp), %rdi
  leaq 11904(%rsp), %rsi
  leaq 8832(%rsp), %rdx
Lu_calls141:
  prefetcht1 Lu_calls141+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 8832(%rsp), %rdi
  leaq 12416(%rsp), %rsi
  leaq 12160(%rsp), %rdx
  call Lu_ifma384lanes39
  leaq 11648(%rsp), %rdi
  leaq 12416(%rsp), %rsi
  leaq 10624(%rsp), %rdx
Lu_calls142:
  prefetcht1 Lu_calls142+512(%rip)
  call Lu_ifma384lanes39
  kortestb %k0, %k0
  je Lfastp384_times_step83
  lfence
Lfastp384_times_step83:
  leaq 11904(%rsp), %rdi
  leaq 13184(%rsp), %rsi
  leaq 10624(%rsp), %rdx
  call Lu_ifma384lanes39
  leaq 12416(%rsp), %rdi
  leaq 13184(%rsp), %rsi
  leaq 12160(%rsp), %rdx
Lu_calls143:
  prefetcht1 Lu_calls143+512(%rip)
  call Lu_ifma384lanes39
  leaq 12928(%rsp), %rdi
  leaq 10112(%rsp), %rsi
  leaq 8832(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes42
  kortestb %k0, %k0
  je Lfastp384_times_step86
  lfence
Lfastp384_times_step86:
  leaq 8832(%rsp), %rdi
  leaq 9856(%rsp), %rsi
  leaq 11648(%rsp), %rdx
Lu_calls144:
  prefetcht1 Lu_calls144+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes42
  leaq 11648(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  leaq 11904(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes42
  leaq 13184(%rsp), %rdi
  leaq 10880(%rsp), %rsi
  leaq 12416(%rsp), %rdx
Lu_calls145:
  prefetcht1 Lu_calls145+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes42
  kortestb %k0, %k0
  je Lfastp384_times_step89
  lfence
Lfastp384_times_step89:
  leaq 13440(%rsp), %rdi
  leaq 11392(%rsp), %rsi
  leaq 12416(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes42
  leaq 12416(%rsp), %rdi
  leaq 10368(%rsp), %rsi
  leaq 11904(%rsp), %rdx
Lu_calls146:
  prefetcht1 Lu_calls146+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes42
  leaq 4736(%rsp), %rdi
  leaq 12160(%rsp), %rsi
  leaq 10624(%rsp), %rdx
  leaq 12928(%rsp), %rcx
  leaq 8832(%rsp), %r8
  call Lu_ifma384lanes49
  kortestb %k0, %k0
  je Lfastp384_times_step92
  lfence
Lfastp384_times_step92:
  leaq 4768(%rsp), %rdi
  leaq 11648(%rsp), %rsi
  leaq 13184(%rsp), %rdx
  leaq 13440(%rsp), %rcx
  leaq 12416(%rsp), %r8
Lu_calls147:
  prefetcht1 Lu_calls147+512(%rip)
  call Lu_ifma384lanes49
  leaq 11904(%rsp), %rdi
  leaq 12672(%rsp), %rsi
  leaq 11136(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 11136(%rsp), %rdi
  leaq 12672(%rsp), %rbx
  leaq 4736(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq 4736(%rsp), %rcx
  leaq 1152(%rsp), %r8
Lu_calls148:
  prefetcht1 Lu_calls148+512(%rip)
  call Lu_ifma384lanes50
  kortestb %k0, %k0
  je Lfastp384_times_step95
  lfence
Lfastp384_times_step95:
  leaq 13696(%rsp), %rdi
  leaq 14208(%rsp), %rbx
  leaq 4736(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq 6784(%rsp), %rcx
  leaq 1280(%rsp), %r8
  call Lu_ifma384lanes50
  leaq 14464(%rsp), %rdi
  leaq 14720(%rsp), %rbx
  leaq 4736(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq 4736(%rsp), %rcx
  leaq 1408(%rsp), %r8
Lu_calls149:
  prefetcht1 Lu_calls149+512(%rip)
  call Lu_ifma384lanes50
  leaq 14976(%rsp), %rdi
  leaq 15232(%rsp), %rbx
  leaq 4736(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq 6784(%rsp), %rcx
  leaq 1536(%rsp), %r8
  call Lu_ifma384lanes50
  kortestb %k0, %k0
  je Lfastp384_times_step98
  lfence
Lfastp384_times_step98:
  leaq 15488(%rsp), %rdi
  leaq 15744(%rsp), %rbx
  leaq 4736(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq 4736(%rsp), %rcx
  leaq 640(%rsp), %r8
Lu_calls150:
  prefetcht1 Lu_calls150+512(%rip)
  call Lu_ifma384lanes50
  leaq 16000(%rsp), %rdi
  leaq 16256(%rsp), %rbx
  leaq 4736(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq 6784(%rsp), %rcx
  leaq 768(%rsp), %r8
  call Lu_ifma384lanes50
  leaq 16512(%rsp), %rdi
  leaq 16768(%rsp), %rbx
  leaq 4736(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq 4736(%rsp), %rcx
  leaq 896(%rsp), %r8
Lu_calls151:
  prefetcht1 Lu_calls151+512(%rip)
  call Lu_ifma384lanes50
  kortestb %k0, %k0
  je Lfastp384_times_step101
  lfence
Lfastp384_times_step101:
  leaq 17024(%rsp), %rdi
  leaq 17280(%rsp), %rbx
  leaq 4736(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq 6784(%rsp), %rcx
  leaq 1024(%rsp), %r8
  call Lu_ifma384lanes50
  leaq 17536(%rsp), %rdi
  leaq 17792(%rsp), %rbx
  leaq 4736(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq 4736(%rsp), %rcx
  leaq 384(%rsp), %r8
Lu_calls152:
  prefetcht1 Lu_calls152+512(%rip)
  call Lu_ifma384lanes50
  leaq 18048(%rsp), %rdi
  leaq 18304(%rsp), %rbx
  leaq 4736(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq 6784(%rsp), %rcx
  leaq 512(%rsp), %r8
  call Lu_ifma384lanes50
  kortestb %k0, %k0
  je Lfastp384_times_step104
  lfence
Lfastp384_times_step104:
  leaq 18560(%rsp), %rdi
  leaq 18816(%rsp), %rbx
  leaq 4736(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq 4736(%rsp), %rcx
  leaq 128(%rsp), %r8
Lu_calls153:
  prefetcht1 Lu_calls153+512(%rip)
  call Lu_ifma384lanes50
  leaq 19072(%rsp), %rdi
  leaq 19328(%rsp), %rbx
  leaq 4736(%rsp), %rsi
  leaq 4768(%rsp), %rdx
  leaq 6784(%rsp), %rcx
  leaq 256(%rsp), %r8
  call Lu_ifma384lanes50
  leaq 19584(%rsp), %rdi
  leaq 11136(%rsp), %rsi
  leaq 13696(%rsp), %rdx
Lu_calls154:
  prefetcht1 Lu_calls154+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step107
  lfence
Lfastp384_times_step107:
  leaq 19840(%rsp), %rdi
  leaq 14464(%rsp), %rsi
  leaq 14976(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 20096(%rsp), %rdi
  leaq 15488(%rsp), %rsi
  leaq 16000(%rsp), %rdx
Lu_calls155:
  prefetcht1 Lu_calls155+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 20352(%rsp), %rdi
  leaq 16512(%rsp), %rsi
  leaq 17024(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step110
  lfence
Lfastp384_times_step110:
  leaq 20608(%rsp), %rdi
  leaq 17536(%rsp), %rsi
  leaq 18048(%rsp), %rdx
Lu_calls156:
  prefetcht1 Lu_calls156+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 20864(%rsp), %rdi
  leaq 18560(%rsp), %rsi
  leaq 19072(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 21120(%rsp), %rdi
  leaq 9088(%rsp), %rsi
  leaq 11904(%rsp), %rdx
Lu_calls157:
  prefetcht1 Lu_calls157+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step113
  lfence
Lfastp384_times_step113:
  leaq 9088(%rsp), %rdi
  leaq 9600(%rsp), %rsi
  leaq 11904(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9600(%rsp), %rdi
  leaq 19584(%rsp), %rsi
  leaq 19840(%rsp), %rdx
Lu_calls158:
  prefetcht1 Lu_calls158+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 11904(%rsp), %rdi
  leaq 20096(%rsp), %rsi
  leaq 20352(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step116
  lfence
Lfastp384_times_step116:
  leaq 21376(%rsp), %rdi
  leaq 20864(%rsp), %rsi
  leaq 20608(%rsp), %rdx
Lu_calls159:
  prefetcht1 Lu_calls159+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 21632(%rsp), %rdi
  leaq 12928(%rsp), %rsi
  leaq 12160(%rsp), %rdx
  call Lu_ifma384lanes45
  leaq 12928(%rsp), %rdi
  leaq 8832(%rsp), %rsi
  leaq 10624(%rsp), %rdx
Lu_calls160:
  prefetcht1 Lu_calls160+512(%rip)
  call Lu_ifma384lanes45
  kortestb %k0, %k0
  je Lfastp384_times_step119
  lfence
Lfastp384_times_step119:
  leaq 8832(%rsp), %rdi
  leaq 9088(%rsp), %rsi
  call Lu_ifma384lanes51
  leaq 21888(%rsp), %rdi
  leaq 11648(%rsp), %rsi
  leaq 10624(%rsp), %rdx
Lu_calls161:
  prefetcht1 Lu_calls161+512(%rip)
  call Lu_ifma384lanes45
  leaq 11648(%rsp), %rdi
  leaq 21120(%rsp), %rsi
  call Lu_ifma384lanes51
  kortestb %k0, %k0
  je Lfastp384_times_step122
  lfence
Lfastp384_times_step122:
  leaq 22144(%rsp), %rdi
  leaq 13184(%rsp), %rsi
  leaq 12160(%rsp), %rdx
Lu_calls162:
  prefetcht1 Lu_calls162+512(%rip)
  call Lu_ifma384lanes45
  leaq 13184(%rsp), %rdi
  leaq 13440(%rsp), %rsi
  leaq 12160(%rsp), %rdx
  call Lu_ifma384lanes45
  leaq 12160(%rsp), %rdi
  leaq 12416(%rsp), %rsi
  leaq 10624(%rsp), %rdx
Lu_calls163:
  prefetcht1 Lu_calls163+512(%rip)
  call Lu_ifma384lanes45
  kortestb %k0, %k0
  je Lfastp384_times_step125
  lfence
Lfastp384_times_step125:
  leaq 10624(%rsp), %rdi
  leaq 21632(%rsp), %rsi
  leaq 10112(%rsp), %rdx
  leaq 21120(%rsp), %rcx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes52
  leaq 10112(%rsp), %rdi
  leaq 12928(%rsp), %rsi
  leaq 9856(%rsp), %rdx
  leaq 9088(%rsp), %rcx
Lu_calls164:
  prefetcht1 Lu_calls164+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes52
  leaq 9856(%rsp), %rdi
  leaq 21888(%rsp), %rsi
  leaq 9344(%rsp), %rdx
  leaq 8832(%rsp), %rcx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes52
  kortestb %k0, %k0
  je Lfastp384_times_step128
  lfence
Lfastp384_times_step128:
  leaq 8832(%rsp), %rdi
  leaq 22144(%rsp), %rsi
  leaq 10880(%rsp), %rdx
  leaq 11648(%rsp), %rcx
Lu_calls165:
  prefetcht1 Lu_calls165+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes52
  leaq 9344(%rsp), %rdi
  leaq 13184(%rsp), %rsi
  leaq 11392(%rsp), %rdx
  leaq 21120(%rsp), %rcx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes52
  leaq 10880(%rsp), %rdi
  leaq 12160(%rsp), %rsi
  leaq 10368(%rsp), %rdx
  leaq 9088(%rsp), %rcx
Lu_calls166:
  prefetcht1 Lu_calls166+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes52
  kortestb %k0, %k0
  je Lfastp384_times_step131
  lfence
Lfastp384_times_step131:
  leaq 10368(%rsp), %rdi
  leaq 9600(%rsp), %rsi
  leaq 11904(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 11392(%rsp), %rdi
  leaq 21376(%rsp), %rsi
  leaq 11904(%rsp), %rdx
Lu_calls167:
  prefetcht1 Lu_calls167+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 11648(%rsp), %rdi
  leaq 9600(%rsp), %rsi
  leaq 21376(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step134
  lfence
Lfastp384_times_step134:
  leaq 5248(%rsp), %rdi
  leaq 21120(%rsp), %rsi
  leaq 9088(%rsp), %rdx
  leaq 10624(%rsp), %rcx
  leaq 10112(%rsp), %r8
Lu_calls168:
  prefetcht1 Lu_calls168+512(%rip)
  call Lu_ifma384lanes49
  leaq 5280(%rsp), %rdi
  leaq 9856(%rsp), %rsi
  leaq 8832(%rsp), %rdx
  leaq 9344(%rsp), %rcx
  leaq 10880(%rsp), %r8
  call Lu_ifma384lanes49
  leaq 8832(%rsp), %rdi
  leaq 10368(%rsp), %rsi
  leaq 20608(%rsp), %rdx
Lu_calls169:
  prefetcht1 Lu_calls169+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step137
  lfence
Lfastp384_times_step137:
  leaq 9088(%rsp), %rdi
  leaq 11392(%rsp), %rsi
  leaq 9600(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9344(%rsp), %rdi
  leaq 10368(%rsp), %rsi
  leaq 20864(%rsp), %rdx
Lu_calls170:
  prefetcht1 Lu_calls170+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9600(%rsp), %rdi
  leaq 11648(%rsp), %rsi
  leaq 20352(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step140
  lfence
Lfastp384_times_step140:
  leaq 9856(%rsp), %rdi
  leaq 11648(%rsp), %rsi
  leaq 20096(%rsp), %rdx
Lu_calls171:
  prefetcht1 Lu_calls171+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 10112(%rsp), %rdi
  leaq 10368(%rsp), %rbx
  leaq 5248(%rsp), %rsi
  leaq 5280(%rsp), %rdx
  leaq 7296(%rsp), %rcx
  leaq 256(%rsp), %r8
  call Lu_ifma384lanes53
  leaq 10624(%rsp), %rdi
  leaq 8832(%rsp), %rsi
  leaq 18560(%rsp), %rdx
Lu_calls172:
  prefetcht1 Lu_calls172+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step143
  lfence
Lfastp384_times_step143:
  leaq 10880(%rsp), %rdi
  leaq 11648(%rsp), %rbx
  leaq 5248(%rsp), %rsi
  leaq 5280(%rsp), %rdx
  leaq 5248(%rsp), %rcx
  leaq 128(%rsp), %r8
  call Lu_ifma384lanes53
  leaq 11904(%rsp), %rdi
  leaq 8832(%rsp), %rsi
  leaq 19072(%rsp), %rdx
Lu_calls173:
  prefetcht1 Lu_calls173+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 8832(%rsp), %rdi
  leaq 9088(%rsp), %rsi
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes3
  kortestb %k0, %k0
  je Lfastp384_times_step146
  lfence
Lfastp384_times_step146:
  leaq 12160(%rsp), %rdi
  leaq 12416(%rsp), %rbx
  leaq 5248(%rsp), %rsi
  leaq 5280(%rsp), %rdx
  leaq 7296(%rsp), %rcx
  leaq 512(%rsp), %r8
Lu_calls174:
  prefetcht1 Lu_calls174+512(%rip)
  call Lu_ifma384lanes53
  leaq 12928(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  leaq 17536(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 13184(%rsp), %rdi
  leaq 13440(%rsp), %rbx
  leaq 5248(%rsp), %rsi
  leaq 5280(%rsp), %rdx
  leaq 5248(%rsp), %rcx
  leaq 384(%rsp), %r8
Lu_calls175:
  prefetcht1 Lu_calls175+512(%rip)
  call Lu_ifma384lanes53
  kortestb %k0, %k0
  je Lfastp384_times_step149
  lfence
Lfastp384_times_step149:
  leaq 17536(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  leaq 18048(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9344(%rsp), %rdi
  leaq 18048(%rsp), %rbx
  leaq 5248(%rsp), %rsi
  leaq 5280(%rsp), %rdx
  leaq 7296(%rsp), %rcx
  leaq 768(%rsp), %r8
Lu_calls176:
  prefetcht1 Lu_calls176+512(%rip)
  call Lu_ifma384lanes53
  leaq 18560(%rsp), %rdi
  leaq 9600(%rsp), %rsi
  leaq 15488(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step152
  lfence
Lfastp384_times_step152:
  leaq 15488(%rsp), %rdi
  leaq 19072(%rsp), %rbx
  leaq 5248(%rsp), %rsi
  leaq 5280(%rsp), %rdx
  leaq 5248(%rsp), %rcx
  leaq 640(%rsp), %r8
Lu_calls177:
  prefetcht1 Lu_calls177+512(%rip)
  call Lu_ifma384lanes53
  leaq 20096(%rsp), %rdi
  leaq 9600(%rsp), %rsi
  leaq 16000(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9600(%rsp), %rdi
  leaq 16000(%rsp), %rbx
  leaq 5248(%rsp), %rsi
  leaq 5280(%rsp), %rdx
  leaq 7296(%rsp), %rcx
  leaq 1024(%rsp), %r8
Lu_calls178:
  prefetcht1 Lu_calls178+512(%rip)
  call Lu_ifma384lanes53
  kortestb %k0, %k0
  je Lfastp384_times_step155
  lfence
Lfastp384_times_step155:
  leaq 20352(%rsp), %rdi
  leaq 9856(%rsp), %rsi
  leaq 16512(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 16512(%rsp), %rdi
  leaq 20608(%rsp), %rbx
  leaq 5248(%rsp), %rsi
  leaq 5280(%rsp), %rdx
  leaq 5248(%rsp), %rcx
  leaq 896(%rsp), %r8
Lu_calls179:
  prefetcht1 Lu_calls179+512(%rip)
  call Lu_ifma384lanes53
  leaq 20864(%rsp), %rdi
  leaq 9856(%rsp), %rsi
  leaq 17024(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step158
  lfence
Lfastp384_times_step158:
  leaq 9856(%rsp), %rdi
  leaq 11392(%rsp), %rsi
  leaq 19840(%rsp), %rdx
Lu_calls180:
  prefetcht1 Lu_calls180+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 17024(%rsp), %rdi
  leaq 11392(%rsp), %rsi
  leaq 19584(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 11392(%rsp), %rdi
  leaq 10112(%rsp), %rsi
  leaq 10624(%rsp), %rdx
Lu_calls181:
  prefetcht1 Lu_calls181+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step161
  lfence
Lfastp384_times_step161:
  leaq 10112(%rsp), %rdi
  leaq 10880(%rsp), %rsi
  leaq 11904(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 10624(%rsp), %rdi
  leaq 19328(%rsp), %rsi
  leaq 8832(%rsp), %rdx
Lu_calls182:
  prefetcht1 Lu_calls182+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 10880(%rsp), %rdi
  leaq 18816(%rsp), %rsi
  leaq 8832(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step164
  lfence
Lfastp384_times_step164:
  leaq 11904(%rsp), %rdi
  leaq 18304(%rsp), %rsi
  leaq 8832(%rsp), %rdx
Lu_calls183:
  prefetcht1 Lu_calls183+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 18304(%rsp), %rdi
  leaq 12160(%rsp), %rsi
  leaq 12928(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 12160(%rsp), %rdi
  leaq 17792(%rsp), %rsi
  leaq 8832(%rsp), %rdx
Lu_calls184:
  prefetcht1 Lu_calls184+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step167
  lfence
Lfastp384_times_step167:
  leaq 12928(%rsp), %rdi
  leaq 13184(%rsp), %rsi
  leaq 17536(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 13184(%rsp), %rdi
  leaq 16256(%rsp), %rsi
  leaq 8832(%rsp), %rdx
Lu_calls185:
  prefetcht1 Lu_calls185+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 16256(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  leaq 18560(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step170
  lfence
Lfastp384_times_step170:
  leaq 9344(%rsp), %rdi
  leaq 15744(%rsp), %rsi
  leaq 8832(%rsp), %rdx
Lu_calls186:
  prefetcht1 Lu_calls186+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 15744(%rsp), %rdi
  leaq 15488(%rsp), %rsi
  leaq 20096(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 15488(%rsp), %rdi
  leaq 17280(%rsp), %rsi
  leaq 8832(%rsp), %rdx
Lu_calls187:
  prefetcht1 Lu_calls187+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step173
  lfence
Lfastp384_times_step173:
  leaq 17280(%rsp), %rdi
  leaq 9600(%rsp), %rsi
  leaq 20352(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9600(%rsp), %rdi
  leaq 16768(%rsp), %rsi
  leaq 8832(%rsp), %rdx
Lu_calls188:
  prefetcht1 Lu_calls188+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 16768(%rsp), %rdi
  leaq 16512(%rsp), %rsi
  leaq 20864(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step176
  lfence
Lfastp384_times_step176:
  leaq 16512(%rsp), %rdi
  leaq 17536(%rsp), %rbx
  leaq 5248(%rsp), %rsi
  leaq 5280(%rsp), %rdx
  leaq 7296(%rsp), %rcx
  leaq 1280(%rsp), %r8
Lu_calls189:
  prefetcht1 Lu_calls189+512(%rip)
  call Lu_ifma384lanes53
  leaq 17792(%rsp), %rdi
  leaq 9856(%rsp), %rsi
  leaq 11136(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 11136(%rsp), %rdi
  leaq 18560(%rsp), %rbx
  leaq 5248(%rsp), %rsi
  leaq 5280(%rsp), %rdx
  leaq 5248(%rsp), %rcx
  leaq 1152(%rsp), %r8
Lu_calls190:
  prefetcht1 Lu_calls190+512(%rip)
  call Lu_ifma384lanes53
  kortestb %k0, %k0
  je Lfastp384_times_step179
  lfence
Lfastp384_times_step179:
  leaq 18816(%rsp), %rdi
  leaq 9856(%rsp), %rsi
  leaq 13696(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9856(%rsp), %rdi
  leaq 13696(%rsp), %rbx
  leaq 5248(%rsp), %rsi
  leaq 5280(%rsp), %rdx
  leaq 7296(%rsp), %rcx
  leaq 1536(%rsp), %r8
Lu_calls191:
  prefetcht1 Lu_calls191+512(%rip)
  call Lu_ifma384lanes53
  leaq 19328(%rsp), %rdi
  leaq 17024(%rsp), %rsi
  leaq 14464(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step182
  lfence
Lfastp384_times_step182:
  leaq 14464(%rsp), %rdi
  leaq 19584(%rsp), %rbx
  leaq 5248(%rsp), %rsi
  leaq 5280(%rsp), %rdx
  leaq 5248(%rsp), %rcx
  leaq 1408(%rsp), %r8
Lu_calls192:
  prefetcht1 Lu_calls192+512(%rip)
  call Lu_ifma384lanes53
  leaq 19840(%rsp), %rdi
  leaq 17024(%rsp), %rsi
  leaq 14976(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 14976(%rsp), %rdi
  leaq 17024(%rsp), %rbx
  leaq 11392(%rsp), %rsi
  leaq 10624(%rsp), %rdx
Lu_calls193:
  prefetcht1 Lu_calls193+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  kortestb %k0, %k0
  je Lfastp384_times_step185
  lfence
Lfastp384_times_step185:
  leaq 10624(%rsp), %rdi
  leaq 20096(%rsp), %rbx
  leaq 10112(%rsp), %rsi
  leaq 10880(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 10880(%rsp), %rdi
  leaq 20352(%rsp), %rbx
  leaq 18304(%rsp), %rsi
  leaq 11904(%rsp), %rdx
Lu_calls194:
  prefetcht1 Lu_calls194+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 11904(%rsp), %rdi
  leaq 20864(%rsp), %rbx
  leaq 12928(%rsp), %rsi
  leaq 12160(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  kortestb %k0, %k0
  je Lfastp384_times_step188
  lfence
Lfastp384_times_step188:
  leaq 12160(%rsp), %rdi
  leaq 21120(%rsp), %rbx
  leaq 16256(%rsp), %rsi
  leaq 13184(%rsp), %rdx
Lu_calls195:
  prefetcht1 Lu_calls195+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 13184(%rsp), %rdi
  leaq 21376(%rsp), %rbx
  leaq 15744(%rsp), %rsi
  leaq 9344(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 9344(%rsp), %rdi
  leaq 21632(%rsp), %rbx
  leaq 17280(%rsp), %rsi
  leaq 15488(%rsp), %rdx
Lu_calls196:
  prefetcht1 Lu_calls196+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  kortestb %k0, %k0
  je Lfastp384_times_step191
  lfence
Lfastp384_times_step191:
  leaq 15488(%rsp), %rdi
  leaq 21888(%rsp), %rbx
  leaq 16768(%rsp), %rsi
  leaq 9600(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 9600(%rsp), %rdi
  leaq 16512(%rsp), %rsi
  leaq 17792(%rsp), %rdx
Lu_calls197:
  prefetcht1 Lu_calls197+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 16512(%rsp), %rdi
  leaq 14208(%rsp), %rsi
  leaq 8832(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step194
  lfence
Lfastp384_times_step194:
  leaq 14208(%rsp), %rdi
  leaq 12672(%rsp), %rsi
  leaq 8832(%rsp), %rdx
Lu_calls198:
  prefetcht1 Lu_calls198+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 12672(%rsp), %rdi
  leaq 11136(%rsp), %rsi
  leaq 18816(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 11136(%rsp), %rdi
  leaq 15232(%rsp), %rsi
  leaq 8832(%rsp), %rdx
Lu_calls199:
  prefetcht1 Lu_calls199+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step197
  lfence
Lfastp384_times_step197:
  leaq 15232(%rsp), %rdi
  leaq 9856(%rsp), %rsi
  leaq 19328(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9856(%rsp), %rdi
  leaq 14720(%rsp), %rsi
  leaq 8832(%rsp), %rdx
Lu_calls200:
  prefetcht1 Lu_calls200+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 14720(%rsp), %rdi
  leaq 14464(%rsp), %rsi
  leaq 19840(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step200
  lfence
Lfastp384_times_step200:
  leaq 14464(%rsp), %rdi
  leaq 17792(%rsp), %rbx
  leaq 14976(%rsp), %rsi
  leaq 10624(%rsp), %rdx
Lu_calls201:
  prefetcht1 Lu_calls201+512(%rip)
  call Lu_ifma384lanes5
  leaq 10624(%rsp), %rdi
  leaq 14976(%rsp), %rbx
  leaq 10880(%rsp), %rsi
  leaq 11904(%rsp), %rdx
  call Lu_ifma384lanes5
  leaq 10880(%rsp), %rdi
  leaq 11904(%rsp), %rbx
  leaq 12160(%rsp), %rsi
  leaq 13184(%rsp), %rdx
Lu_calls202:
  prefetcht1 Lu_calls202+512(%rip)
  call Lu_ifma384lanes5
  kortestb %k0, %k0
  je Lfastp384_times_step203
  lfence
Lfastp384_times_step203:
  leaq 12160(%rsp), %rdi
  leaq 13184(%rsp), %rbx
  leaq 9344(%rsp), %rsi
  leaq 15488(%rsp), %rdx
  call Lu_ifma384lanes5
  leaq 9344(%rsp), %rdi
  leaq 15488(%rsp), %rbx
  leaq 9600(%rsp), %rsi
  leaq 16512(%rsp), %rdx
Lu_calls203:
  prefetcht1 Lu_calls203+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 16512(%rsp), %rdi
  leaq 18816(%rsp), %rbx
  leaq 12672(%rsp), %rsi
  leaq 14208(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  kortestb %k0, %k0
  je Lfastp384_times_step206
  lfence
Lfastp384_times_step206:
  leaq 14208(%rsp), %rdi
  leaq 19328(%rsp), %rbx
  leaq 15232(%rsp), %rsi
  leaq 11136(%rsp), %rdx
Lu_calls204:
  prefetcht1 Lu_calls204+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 11136(%rsp), %rdi
  leaq 19840(%rsp), %rbx
  leaq 14720(%rsp), %rsi
  leaq 9856(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 9856(%rsp), %rdi
  leaq 14464(%rsp), %rsi
  leaq 10624(%rsp), %rdx
Lu_calls205:
  prefetcht1 Lu_calls205+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step209
  lfence
Lfastp384_times_step209:
  leaq 22144(%rsp), %rdi
  leaq 10880(%rsp), %rsi
  leaq 12160(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 22400(%rsp), %rdi
  leaq 22656(%rsp), %rbx
  leaq 9344(%rsp), %rsi
  leaq 16512(%rsp), %rdx
Lu_calls206:
  prefetcht1 Lu_calls206+512(%rip)
  call Lu_ifma384lanes5
  leaq 9344(%rsp), %rdi
  leaq 16512(%rsp), %rbx
  leaq 14208(%rsp), %rsi
  leaq 11136(%rsp), %rdx
  call Lu_ifma384lanes5
  kortestb %k0, %k0
  je Lfastp384_times_step212
  lfence
Lfastp384_times_step212:
  leaq 11136(%rsp), %rdi
  leaq 22400(%rsp), %rsi
  leaq 9344(%rsp), %rdx
Lu_calls207:
  prefetcht1 Lu_calls207+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 14208(%rsp), %rdi
  leaq 9856(%rsp), %rsi
  leaq 22144(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 22912(%rsp), %rdi
  leaq 8832(%rsp), %rsi
  leaq 9088(%rsp), %rdx
Lu_calls208:
  prefetcht1 Lu_calls208+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step215
  lfence
Lfastp384_times_step215:
  leaq 8832(%rsp), %rdi
  leaq 14208(%rsp), %rsi
  leaq 11136(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 23168(%rsp), %rdi
  leaq 11392(%rsp), %rsi
  leaq 17024(%rsp), %rdx
  leaq 10368(%rsp), %rcx
  leaq 22912(%rsp), %r8
Lu_calls209:
  prefetcht1 Lu_calls209+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 10368(%rsp), %rdi
  leaq 8832(%rsp), %rsi
  leaq 9088(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step218
  lfence
Lfastp384_times_step218:
  leaq 9088(%rsp), %rdi
  leaq 10112(%rsp), %rsi
  leaq 20096(%rsp), %rdx
  leaq 11648(%rsp), %rcx
  leaq 22912(%rsp), %r8
Lu_calls210:
  prefetcht1 Lu_calls210+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 10112(%rsp), %rdi
  leaq 10368(%rsp), %rsi
  call Lu_ifma384lanes8
  leaq 11392(%rsp), %rdi
  leaq 10368(%rsp), %rsi
  leaq 10112(%rsp), %rdx
Lu_calls211:
  prefetcht1 Lu_calls211+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step221
  lfence
Lfastp384_times_step221:
  leaq 10368(%rsp), %rdi
  leaq 18304(%rsp), %rsi
  leaq 20352(%rsp), %rdx
  leaq 12416(%rsp), %rcx
  leaq 22912(%rsp), %r8
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 11648(%rsp), %rdi
  leaq 11392(%rsp), %rsi
Lu_calls212:
  prefetcht1 Lu_calls212+512(%rip)
  call Lu_ifma384lanes9
  leaq 12416(%rsp), %rdi
  leaq 10112(%rsp), %rsi
  leaq 11648(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step224
  lfence
Lfastp384_times_step224:
  leaq 10112(%rsp), %rdi
  leaq 12928(%rsp), %rsi
  leaq 20864(%rsp), %rdx
  leaq 13440(%rsp), %rcx
  leaq 22912(%rsp), %r8
Lu_calls213:
  prefetcht1 Lu_calls213+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 11648(%rsp), %rdi
  leaq 12416(%rsp), %rsi
  leaq 11136(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 11136(%rsp), %rdi
  leaq 8832(%rsp), %rsi
  leaq 12416(%rsp), %rdx
Lu_calls214:
  prefetcht1 Lu_calls214+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step227
  lfence
Lfastp384_times_step227:
  leaq 8832(%rsp), %rdi
  leaq 11648(%rsp), %rsi
  leaq 22144(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 12928(%rsp), %rdi
  leaq 11648(%rsp), %rsi
  leaq 9856(%rsp), %rdx
Lu_calls215:
  prefetcht1 Lu_calls215+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9856(%rsp), %rdi
  leaq 12416(%rsp), %rsi
  leaq 14208(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step230
  lfence
Lfastp384_times_step230:
  leaq 11648(%rsp), %rdi
  leaq 16256(%rsp), %rsi
  leaq 21120(%rsp), %rdx
  leaq 18048(%rsp), %rcx
  leaq 22912(%rsp), %r8
Lu_calls216:
  prefetcht1 Lu_calls216+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 12416(%rsp), %rdi
  leaq 15744(%rsp), %rsi
  leaq 21376(%rsp), %rdx
  leaq 19072(%rsp), %rcx
  leaq 22912(%rsp), %r8
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 13440(%rsp), %rdi
  leaq 17280(%rsp), %rsi
  leaq 21632(%rsp), %rdx
  leaq 16000(%rsp), %rcx
  leaq 22912(%rsp), %r8
Lu_calls217:
  prefetcht1 Lu_calls217+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  kortestb %k0, %k0
  je Lfastp384_times_step233
  lfence
Lfastp384_times_step233:
  leaq 14208(%rsp), %rdi
  leaq 16768(%rsp), %rsi
  leaq 21888(%rsp), %rdx
  leaq 20608(%rsp), %rcx
  leaq 22912(%rsp), %r8
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 15744(%rsp), %rdi
  leaq 9600(%rsp), %rsi
  leaq 15488(%rsp), %rdx
  leaq 17536(%rsp), %rcx
  leaq 22912(%rsp), %r8
Lu_calls218:
  prefetcht1 Lu_calls218+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 9600(%rsp), %rdi
  leaq 12672(%rsp), %rsi
  leaq 18816(%rsp), %rdx
  leaq 18560(%rsp), %rcx
  leaq 22912(%rsp), %r8
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  kortestb %k0, %k0
  je Lfastp384_times_step236
  lfence
Lfastp384_times_step236:
  leaq 12672(%rsp), %rdi
  leaq 15232(%rsp), %rsi
  leaq 19328(%rsp), %rdx
  leaq 13696(%rsp), %rcx
  leaq 22912(%rsp), %r8
Lu_calls219:
  prefetcht1 Lu_calls219+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 13696(%rsp), %rdi
  leaq 14720(%rsp), %rsi
  leaq 19840(%rsp), %rdx
  leaq 19584(%rsp), %rcx
  leaq 22912(%rsp), %r8
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 14720(%rsp), %rdi
  leaq 11136(%rsp), %rsi
Lu_calls220:
  prefetcht1 Lu_calls220+512(%rip)
  call Lu_ifma384lanes7
  kortestb %k0, %k0
  je Lfastp384_times_step239
  lfence
Lfastp384_times_step239:
  leaq 15232(%rsp), %rdi
  leaq 8832(%rsp), %rsi
  leaq 10624(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 10624(%rsp), %rdi
  leaq 14720(%rsp), %rsi
Lu_calls221:
  prefetcht1 Lu_calls221+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes3
  leaq 14720(%rsp), %rdi
  leaq 8832(%rsp), %rsi
  leaq 14464(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step242
  lfence
Lfastp384_times_step242:
  leaq 8832(%rsp), %rdi
  leaq 12928(%rsp), %rsi
  leaq 12160(%rsp), %rdx
Lu_calls222:
  prefetcht1 Lu_calls222+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 12160(%rsp), %rdi
  leaq 12928(%rsp), %rsi
  leaq 10880(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 10880(%rsp), %rdi
  leaq 9856(%rsp), %rsi
  leaq 9344(%rsp), %rdx
Lu_calls223:
  prefetcht1 Lu_calls223+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step245
  lfence
Lfastp384_times_step245:
  leaq 9344(%rsp), %rdi
  leaq 9856(%rsp), %rsi
  leaq 22400(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9856(%rsp), %rdi
  leaq 12928(%rsp), %rbx
  leaq 23168(%rsp), %rsi
  leaq 9088(%rsp), %rdx
Lu_calls224:
  prefetcht1 Lu_calls224+512(%rip)
  call Lu_ifma384lanes5
  leaq 9088(%rsp), %rdi
  leaq 14464(%rsp), %rbx
  leaq 10368(%rsp), %rsi
  leaq 10112(%rsp), %rdx
  call Lu_ifma384lanes5
  kortestb %k0, %k0
  je Lfastp384_times_step248
  lfence
Lfastp384_times_step248:
  leaq 10112(%rsp), %rdi
  leaq 10368(%rsp), %rbx
  leaq 11648(%rsp), %rsi
  leaq 12416(%rsp), %rdx
Lu_calls225:
  prefetcht1 Lu_calls225+512(%rip)
  call Lu_ifma384lanes5
  leaq 11648(%rsp), %rdi
  leaq 12416(%rsp), %rbx
  leaq 13440(%rsp), %rsi
  leaq 14208(%rsp), %rdx
  call Lu_ifma384lanes5
  leaq 13440(%rsp), %rdi
  leaq 14208(%rsp), %rbx
  leaq 15744(%rsp), %rsi
  leaq 9600(%rsp), %rdx
Lu_calls226:
  prefetcht1 Lu_calls226+512(%rip)
  call Lu_ifma384lanes5
  kortestb %k0, %k0
  je Lfastp384_times_step251
  lfence
Lfastp384_times_step251:
  leaq 9600(%rsp), %rdi
  leaq 15488(%rsp), %rbx
  leaq 12672(%rsp), %rsi
  leaq 13696(%rsp), %rdx
  call Lu_ifma384lanes5
  leaq 12672(%rsp), %rdi
  leaq 9856(%rsp), %rsi
  leaq 15232(%rsp), %rdx
Lu_calls227:
  prefetcht1 Lu_calls227+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9856(%rsp), %rdi
  leaq 17792(%rsp), %rsi
  leaq 10624(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step254
  lfence
Lfastp384_times_step254:
  leaq 13696(%rsp), %rdi
  leaq 14976(%rsp), %rsi
  leaq 10624(%rsp), %rdx
Lu_calls228:
  prefetcht1 Lu_calls228+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 14976(%rsp), %rdi
  leaq 9088(%rsp), %rsi
  leaq 14720(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9088(%rsp), %rdi
  leaq 11904(%rsp), %rsi
  leaq 10624(%rsp), %rdx
Lu_calls229:
  prefetcht1 Lu_calls229+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step257
  lfence
Lfastp384_times_step257:
  leaq 11904(%rsp), %rdi
  leaq 10112(%rsp), %rsi
  leaq 8832(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 8832(%rsp), %rdi
  leaq 11648(%rsp), %rsi
  leaq 12160(%rsp), %rdx
Lu_calls230:
  prefetcht1 Lu_calls230+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 10112(%rsp), %rdi
  leaq 13184(%rsp), %rsi
  leaq 10624(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step260
  lfence
Lfastp384_times_step260:
  leaq 11648(%rsp), %rdi
  leaq 22656(%rsp), %rsi
  leaq 10624(%rsp), %rdx
Lu_calls231:
  prefetcht1 Lu_calls231+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 12160(%rsp), %rdi
  leaq 13440(%rsp), %rsi
  leaq 10880(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 10880(%rsp), %rdi
  leaq 9600(%rsp), %rsi
  leaq 9344(%rsp), %rdx
Lu_calls232:
  prefetcht1 Lu_calls232+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step263
  lfence
Lfastp384_times_step263:
  leaq 9344(%rsp), %rdi
  leaq 16512(%rsp), %rsi
  leaq 10624(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 9600(%rsp), %rdi
  leaq 13952(%rsp), %rsi
  leaq 11392(%rsp), %rdx
Lu_calls233:
  prefetcht1 Lu_calls233+512(%rip)
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 11392(%rsp), %rdi
  leaq 10624(%rsp), %rsi
  leaq 11136(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  kortestb %k0, %k0
  je Lfastp384_times_step266
  lfence
Lfastp384_times_step266:
  leaq 10624(%rsp), %rdi
  leaq 11136(%rsp), %rbx
  leaq 12672(%rsp), %rsi
  leaq 9856(%rsp), %rdx
Lu_calls234:
  prefetcht1 Lu_calls234+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 9856(%rsp), %rdi
  leaq 13184(%rsp), %rbx
  leaq 14976(%rsp), %rsi
  leaq 13696(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 13440(%rsp), %rdi
  leaq 13696(%rsp), %rbx
  leaq 11904(%rsp), %rsi
  leaq 9088(%rsp), %rdx
Lu_calls235:
  prefetcht1 Lu_calls235+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  kortestb %k0, %k0
  je Lfastp384_times_step269
  lfence
Lfastp384_times_step269:
  leaq 9088(%rsp), %rdi
  leaq 13952(%rsp), %rbx
  leaq 8832(%rsp), %rsi
  leaq 10112(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 10112(%rsp), %rdi
  leaq 14720(%rsp), %rbx
  leaq 12160(%rsp), %rsi
  leaq 11648(%rsp), %rdx
Lu_calls236:
  prefetcht1 Lu_calls236+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  leaq 11648(%rsp), %rdi
  leaq 15232(%rsp), %rbx
  leaq 10880(%rsp), %rsi
  leaq 9344(%rsp), %rdx
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes4
  kortestb %k0, %k0
  je Lfastp384_times_step272
  lfence
Lfastp384_times_step272:
  leaq 9344(%rsp), %rdi
  leaq 15744(%rsp), %rbx
  leaq 9600(%rsp), %rsi
Lu_calls237:
  prefetcht1 Lu_calls237+512(%rip)
  call Lu_ifma384lanes54
  leaq 9600(%rsp), %rdi
  leaq 12672(%rsp), %rsi
  leaq 11136(%rsp), %rdx
  leaq 12928(%rsp), %rcx
  leaq 11392(%rsp), %r8
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 11136(%rsp), %rdi
  leaq 14976(%rsp), %rsi
  leaq 13184(%rsp), %rdx
  leaq 14464(%rsp), %rcx
  leaq 11392(%rsp), %r8
Lu_calls238:
  prefetcht1 Lu_calls238+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  kortestb %k0, %k0
  je Lfastp384_times_step275
  lfence
Lfastp384_times_step275:
  leaq 12672(%rsp), %rdi
  leaq 11904(%rsp), %rsi
  leaq 13696(%rsp), %rdx
  leaq 10368(%rsp), %rcx
  leaq 11392(%rsp), %r8
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 10368(%rsp), %rdi
  leaq 8832(%rsp), %rsi
  leaq 13952(%rsp), %rdx
  leaq 12416(%rsp), %rcx
  leaq 11392(%rsp), %r8
Lu_calls239:
  prefetcht1 Lu_calls239+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 8832(%rsp), %rdi
  leaq 12160(%rsp), %rsi
  leaq 14720(%rsp), %rdx
  leaq 14208(%rsp), %rcx
  leaq 11392(%rsp), %r8
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  kortestb %k0, %k0
  je Lfastp384_times_step278
  lfence
Lfastp384_times_step278:
  leaq 11904(%rsp), %rdi
  leaq 10880(%rsp), %rsi
  leaq 15232(%rsp), %rdx
  leaq 15488(%rsp), %rcx
  leaq 11392(%rsp), %r8
Lu_calls240:
  prefetcht1 Lu_calls240+512(%rip)
  leaq Lu_wide+38912(%rip), %rax
  call Lu_ifma384lanes6
  leaq 10880(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  leaq 15744(%rsp), %rdx
  leaq Lu_wide+37952(%rip), %rax
  call Lu_ifma384lanes1
  leaq 4224(%rsp), %rdi
  leaq 10624(%rsp), %rsi
  leaq 9600(%rsp), %rdx
Lu_calls241:
  prefetcht1 Lu_calls241+512(%rip)
  call Lu_ifma384lanes55
  kortestb %k0, %k0
  je Lfastp384_times_step281
  lfence
Lfastp384_times_step281:
  leaq 3712(%rsp), %rdi
  leaq 9856(%rsp), %rsi
  leaq 11136(%rsp), %rdx
  call Lu_ifma384lanes55
  leaq 3200(%rsp), %rdi
  leaq 13440(%rsp), %rsi
  leaq 12672(%rsp), %rdx
Lu_calls242:
  prefetcht1 Lu_calls242+512(%rip)
  call Lu_ifma384lanes55
  leaq 2688(%rsp), %rdi
  leaq 9088(%rsp), %rsi
  leaq 10368(%rsp), %rdx
  call Lu_ifma384lanes55
  kortestb %k0, %k0
  je Lfastp384_times_step284
  lfence
Lfastp384_times_step284:
  leaq 2176(%rsp), %rdi
  leaq 10112(%rsp), %rsi
  leaq 8832(%rsp), %rdx
Lu_calls243:
  prefetcht1 Lu_calls243+512(%rip)
  call Lu_ifma384lanes55
  leaq 1664(%rsp), %rdi
  leaq 11648(%rsp), %rsi
  leaq 11904(%rsp), %rdx
  call Lu_ifma384lanes55
  leaq 8832(%rsp), %rdi
  leaq 10880(%rsp), %rsi
Lu_calls244:
  prefetcht1 Lu_calls244+512(%rip)
  leaq Lu_wide+38432(%rip), %rax
  call Lu_ifma384lanes3
  kortestb %k0, %k0
  je Lfastp384_times_step287
  lfence
Lfastp384_times_step287:
Lfastp384_times_chain:
  movl $0x11, %eax
  kmovw %eax, %k3
  movl $0x33, %eax
  kmovw %eax, %k4
  movl $0x66, %eax
  kmovw %eax, %k5
  kmovw %k0, %ebp
  andl $1, %ebp
  leaq 128(%rsp), %r9
  leaq 1664(%rsp), %r10
  vmovdqu Lu_wide+39584(%rip), %ymm6
  vmovdqu 8832(%rsp), %ymm7
  vpermt2q 8896(%rsp), %ymm6, %ymm7
  vmovdqu 8960(%rsp), %ymm8
  vpermt2q 9024(%rsp), %ymm6, %ymm8
  vmovdqu Lu_wide+39616(%rip), %ymm9
  vpermt2q %ymm8, %ymm9, %ymm7
  vmovdqu 8864(%rsp), %ymm8
  vpermt2q 8928(%rsp), %ymm6, %ymm8
  vmovdqu 8992(%rsp), %ymm10
  vpermt2q 9056(%rsp), %ymm6, %ymm10
  vpermt2q %ymm10, %ymm9, %ymm8
  vmovdqu 64(%r10), %ymm6
  vmovdqu Lu_wide+39936(%rip), %ymm9
  vpaddq %ymm9, %ymm6, %ymm6
  vmovdqu 96(%r10), %ymm10
  vmovdqu Lu_wide+39968(%rip), %ymm11
  vpaddq %ymm11, %ymm10, %ymm10
  vpbroadcastq Lu_constants+336(%rip), %ymm12
  vpermq $147, %ymm12, %ymm13
  vpermq $78, %ymm12, %ymm14
  vpaddq %ymm14, %ymm10, %ymm10
  vpaddq %ymm13, %ymm10, %ymm10
  vmovdqu Lu_wide+40000(%rip), %ymm15
  vpsubq %ymm14, %ymm15, %ymm15{%k4}
  vpsubq %ymm13, %ymm15, %ymm15{%k3}
  valignq $3, Lu_constants+1528(%rip){1to4}, %ymm15, %ymm16
  vpsubq %ymm16, %ymm15, %ymm15
  vpsubq %ymm16, %ymm10, %ymm17
  vpsraq $32, %ymm17, %ymm18
  vpaddq %ymm15, %ymm18, %ymm18
  vmovdqu64 Lu_wide+0(%rip), %ymm19
  vpshufb %ymm19, %ymm18, %ymm17{%k2}
  vpsrlq $16, %ymm18, %ymm18
  vpsraq $48, %ymm10, %ymm10
  vpermq $147, %ymm10, %ymm10
  vmovdqa64 %ymm13, %ymm20
  vpaddq %ymm10, %ymm13, %ymm20{%k3}
  vpaddq %ymm14, %ymm6, %ymm6
  vpaddq %ymm20, %ymm6, %ymm6
  vmovdqu Lu_wide+40032(%rip), %ymm10
  vpsubq %ymm14, %ymm10, %ymm10{%k4}
  vmovdqa64 %ymm10, %ymm21
  vpsubq %ymm20, %ymm10, %ymm21{%k3}
  vpbroadcastq Lu_constants+1536(%rip), %ymm20
  valignq $3, %ymm20, %ymm21, %ymm22
  vpsubq %ymm22, %ymm21, %ymm21
  vpsubq %ymm22, %ymm6, %ymm6
  vpsraq $32, %ymm6, %ymm22
  vpaddq %ymm21, %ymm22, %ymm21
  vpshufb %ymm19, %ymm21, %ymm6{%k2}
  vpsrlq $16, %ymm21, %ymm21
  vpbroadcastq Lu_constants+1544(%rip), %ymm22
  valignq $3, %ymm22, %ymm18, %ymm0
  vpaddq %ymm0, %ymm6, %ymm0
  vpaddq %ymm21, %ymm17, %ymm1
  vmovdqu 0(%r10), %ymm6
  vpsubq %ymm7, %ymm6, %ymm17
  vmovdqu64 32(%r10), %ymm18
  vpsubq %ymm8, %ymm18, %ymm21
  vpaddq Lu_wide+40064(%rip), %ymm17, %ymm17
  vpaddq Lu_wide+40096(%rip), %ymm21, %ymm21
  vpaddq %ymm14, %ymm21, %ymm21
  vpaddq %ymm13, %ymm21, %ymm21
  vpsubq %ymm16, %ymm21, %ymm23
  vpsraq $32, %ymm23, %ymm24
  vpaddq %ymm15, %ymm24, %ymm24
  vpshufb %ymm19, %ymm24, %ymm23{%k2}
  vpsrlq $16, %ymm24, %ymm24
  vpsraq $48, %ymm21, %ymm21
  vpermq $147, %ymm21, %ymm21
  vmovdqa64 %ymm13, %ymm25
  vpaddq %ymm21, %ymm13, %ymm25{%k3}
  vpaddq %ymm14, %ymm17, %ymm17
  vpaddq %ymm25, %ymm17, %ymm17
  vmovdqu64 Lu_wide+40128(%rip), %ymm21
  vpsubq %ymm14, %ymm21, %ymm21{%k4}
  vpsubq %ymm25, %ymm21, %ymm21{%k3}
  valignq $3, Lu_constants+1552(%rip){1to4}, %ymm21, %ymm25
  vpsubq %ymm25, %ymm21, %ymm21
  vpsubq %ymm25, %ymm17, %ymm17
  vpsraq $32, %ymm17, %ymm25
  vpaddq %ymm21, %ymm25, %ymm21
  vpshufb %ymm19, %ymm21, %ymm17{%k2}
  vpsrlq $16, %ymm21, %ymm21
  valignq $3, %ymm22, %ymm24, %ymm2
  vpaddq %ymm2, %ymm17, %ymm2
  vpaddq %ymm21, %ymm23, %ymm3
  vpaddq %ymm7, %ymm6, %ymm7
  vpaddq %ymm8, %ymm18, %ymm8
  vpaddq %ymm9, %ymm6, %ymm6
  vpaddq %ymm11, %ymm18, %ymm9
  vpaddq %ymm14, %ymm9, %ymm9
  vpaddq %ymm13, %ymm9, %ymm9
  vpsubq %ymm16, %ymm9, %ymm17
  vpsraq $32, %ymm17, %ymm18
  vpaddq %ymm15, %ymm18, %ymm18
  vpshufb %ymm19, %ymm18, %ymm17{%k2}
  vpsrlq $16, %ymm18, %ymm18
  vpsraq $48, %ymm9, %ymm9
  vpermq $147, %ymm9, %ymm9
  vmovdqa64 %ymm13, %ymm21
  vpaddq %ymm9, %ymm13, %ymm21{%k3}
  vpaddq %ymm14, %ymm6, %ymm6
  vpaddq %ymm21, %ymm6, %ymm6
  vmovdqa64 %ymm10, %ymm9
  vpsubq %ymm21, %ymm10, %ymm9{%k3}
  valignq $3, %ymm20, %ymm9, %ymm20
  vpsubq %ymm20, %ymm9, %ymm9
  vpsubq %ymm20, %ymm6, %ymm6
  vpsraq $32, %ymm6, %ymm20
  vpaddq %ymm9, %ymm20, %ymm9
  vpshufb %ymm19, %ymm9, %ymm6{%k2}
  vpsrlq $16, %ymm9, %ymm9
  valignq $3, %ymm22, %ymm18, %ymm18
  vpaddq %ymm18, %ymm6, %ymm6
  vpaddq %ymm9, %ymm17, %ymm9
  vmovdqu64 %ymm6, 0(%r9)
  vmovdqu64 %ymm9, 32(%r9)
  vmovdqu64 %ymm0, 64(%r9)
  vmovdqu64 %ymm1, 96(%r9)
  vmovdqu Lu_wide+40160(%rip), %ymm6
  vpaddq Lu_wide+40192(%rip), %ymm6, %ymm6
  vpaddq %ymm11, %ymm12, %ymm9
  vpaddq %ymm14, %ymm9, %ymm9
  vpaddq %ymm13, %ymm9, %ymm9
  vpsubq %ymm16, %ymm9, %ymm12
  vpsraq $32, %ymm12, %ymm17
  vpaddq %ymm15, %ymm17, %ymm17
  vpshufb %ymm19, %ymm17, %ymm12{%k2}
  vpsrlq $16, %ymm17, %ymm17
  vpsraq $48, %ymm9, %ymm9
  vpermq $147, %ymm9, %ymm9
  vmovdqa64 %ymm13, %ymm18
  vpaddq %ymm9, %ymm13, %ymm18{%k3}
  vpaddq %ymm14, %ymm6, %ymm6
  vpaddq %ymm18, %ymm6, %ymm6
  vmovdqa64 %ymm10, %ymm9
  vpsubq %ymm18, %ymm10, %ymm9{%k3}
  valignq $3, Lu_constants+1560(%rip){1to4}, %ymm9, %ymm18
  vpsubq %ymm18, %ymm9, %ymm9
  vpsubq %ymm18, %ymm6, %ymm6
  vpsraq $32, %ymm6, %ymm18
  vpaddq %ymm9, %ymm18, %ymm9
  vpshufb %ymm19, %ymm9, %ymm6{%k2}
  vpsrlq $16, %ymm9, %ymm9
  valignq $3, %ymm22, %ymm17, %ymm17
  vpaddq %ymm17, %ymm6, %ymm6
  vpaddq %ymm9, %ymm12, %ymm9
  vmovdqu64 %ymm6, 128(%r9)
  vmovdqu64 %ymm9, 160(%r9)
  vpaddq %ymm7, %ymm7, %ymm6
  vpaddq %ymm8, %ymm8, %ymm9
  vpaddq %ymm6, %ymm7, %ymm6
  vpaddq %ymm9, %ymm8, %ymm7
  vpaddq Lu_wide+40224(%rip), %ymm6, %ymm6
  vpaddq %ymm11, %ymm7, %ymm7
  vpaddq %ymm14, %ymm7, %ymm7
  vpaddq %ymm13, %ymm7, %ymm7
  vpsubq %ymm16, %ymm7, %ymm8
  vpsraq $32, %ymm8, %ymm9
  vpaddq %ymm15, %ymm9, %ymm9
  vpshufb %ymm19, %ymm9, %ymm8{%k2}
  vpsrlq $16, %ymm9, %ymm9
  vpsraq $48, %ymm7, %ymm7
  vpermq $147, %ymm7, %ymm7
  vpaddq %ymm7, %ymm13, %ymm13{%k3}
  vpaddq %ymm14, %ymm6, %ymm6
  vpaddq %ymm13, %ymm6, %ymm6
  vpsubq %ymm13, %ymm10, %ymm10{%k3}
  valignq $3, Lu_constants+1568(%rip){1to4}, %ymm10, %ymm7
  vpsubq %ymm7, %ymm10, %ymm10
  vpsubq %ymm7, %ymm6, %ymm6
  vpsraq $32, %ymm6, %ymm7
  vpaddq %ymm10, %ymm7, %ymm7
  vpshufb %ymm19, %ymm7, %ymm6{%k2}
  vpsrlq $16, %ymm7, %ymm7
  valignq $3, %ymm22, %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm6
  vpaddq %ymm7, %ymm8, %ymm7
  vmovdqu64 %ymm6, 192(%r9)
  vmovdqu64 %ymm7, 224(%r9)
  vpxorq %xmm6, %xmm6, %xmm6
  vpxorq %xmm7, %xmm7, %xmm7
  vmovdqu64 %ymm6, 256(%r9)
  vmovdqu64 %ymm7, 288(%r9)
  vpermq $78, %ymm2, %ymm6
  vpxorq %xmm7, %xmm7, %xmm7
  vpermq $56, %ymm2, %ymm7{%k5}
  vmovdqa64 %ymm7, %ymm8
  vpsubq %ymm6, %ymm7, %ymm8{%k4}
  vpaddq %ymm7, %ymm6, %ymm6
  vpshufb %ymm19, %ymm8, %ymm7
  vpaddq %ymm7, %ymm6, %ymm6
  vpsraq $16, %ymm8, %ymm7
  vpermq $78, %ymm3, %ymm8
  vpxorq %xmm9, %xmm9, %xmm9
  vpermq $56, %ymm3, %ymm9{%k5}
  vmovdqa64 %ymm9, %ymm10
  vpsubq %ymm8, %ymm9, %ymm10{%k4}
  vpaddq %ymm9, %ymm8, %ymm8
  vpshufb %ymm19, %ymm10, %ymm9
  vpaddq %ymm9, %ymm8, %ymm8
  vpsraq $16, %ymm10, %ymm9
  vpxorq %xmm10, %xmm10, %xmm10
  valignq $3, %ymm10, %ymm9, %ymm4
  vpaddq %ymm4, %ymm6, %ymm4
  vpaddq %ymm7, %ymm8, %ymm5
  movl $22, %ecx
  movl $4, %ebx
  call Lu_times384double
Lfastp384_times_column:
  call Lu_times384add
  movl $4, %ebx
  call Lu_times384double
  decl %ecx
  jne Lfastp384_times_column
  vmovdqu 0(%r9), %ymm6
  vmovdqu %ymm6, 768(%r9)
  vmovdqu 32(%r9), %ymm6
  vmovdqu %ymm6, 800(%r9)
  vmovdqu 64(%r9), %ymm6
  vmovdqu %ymm6, 832(%r9)
  vmovdqu 96(%r9), %ymm6
  vmovdqu %ymm6, 864(%r9)
  vmovdqu 128(%r9), %ymm6
  vmovdqu %ymm6, 896(%r9)
  vmovdqu 160(%r9), %ymm6
  vmovdqu %ymm6, 928(%r9)
  vmovdqu 192(%r9), %ymm6
  vmovdqu %ymm6, 960(%r9)
  vmovdqu 224(%r9), %ymm6
  vmovdqu %ymm6, 992(%r9)
  vmovdqu 256(%r9), %ymm6
  vmovdqu %ymm6, 1024(%r9)
  vmovdqu 288(%r9), %ymm6
  vmovdqu %ymm6, 1056(%r9)
  vmovdqu %ymm0, 1984(%rsp)
  vmovdqu %ymm1, 2016(%rsp)
  vmovdqu %ymm2, 2048(%rsp)
  vmovdqu %ymm3, 2080(%rsp)
  vmovdqu %ymm4, 2112(%rsp)
  vmovdqu %ymm5, 2144(%rsp)
  call Lu_times384add
  vmovdqu 1984(%rsp), %ymm0
  vmovdqu 2016(%rsp), %ymm1
  vmovdqu 2048(%rsp), %ymm2
  vmovdqu 2080(%rsp), %ymm3
  vmovdqu 2112(%rsp), %ymm4
  vmovdqu 2144(%rsp), %ymm5
  addq $768, %r9
  movl $1, %ebx
  call Lu_times384double
  vmovdqu -640(%r9), %ymm0
  vpbroadcastq 96(%rsp), %ymm1
  vpternlogq $202, 128(%r9), %ymm0, %ymm1
  vmovdqu -608(%r9), %ymm0
  vpbroadcastq 96(%rsp), %ymm2
  vpternlogq $202, 160(%r9), %ymm0, %ymm2
  vpermq $78, %ymm1, %ymm0
  vpxorq %xmm3, %xmm3, %xmm3
  vpermq $56, %ymm1, %ymm3{%k5}
  vmovdqa64 %ymm3, %ymm4
  vpsubq %ymm0, %ymm3, %ymm4{%k4}
  vpaddq %ymm3, %ymm0, %ymm0
  vmovdqu Lu_wide+0(%rip), %ymm3
  vpshufb %ymm3, %ymm4, %ymm5
  vpaddq %ymm5, %ymm0, %ymm0
  vpsraq $16, %ymm4, %ymm4
  vpermq $78, %ymm2, %ymm5
  vpxorq %xmm6, %xmm6, %xmm6
  vpermq $56, %ymm2, %ymm6{%k5}
  vmovdqa64 %ymm6, %ymm7
  vpsubq %ymm5, %ymm6, %ymm7{%k4}
  vpaddq %ymm6, %ymm5, %ymm5
  vpshufb %ymm3, %ymm7, %ymm6
  vpaddq %ymm6, %ymm5, %ymm5
  vpsraq $16, %ymm7, %ymm6
  vpxorq %xmm7, %xmm7, %xmm7
  valignq $3, %ymm7, %ymm6, %ymm6
  vpaddq %ymm6, %ymm0, %ymm0
  vpaddq %ymm4, %ymm5, %ymm4
  vpxorq %xmm5, %xmm5, %xmm5
  vpbroadcastq 10880(%rsp), %ymm6
  vpmadd52huq %ymm6, %ymm1, %ymm5
  vmovdqu Lu_wide+40256(%rip), %ymm7
  vpmadd52luq %ymm6, %ymm1, %ymm7
  vpxorq %xmm8, %xmm8, %xmm8
  vpmadd52huq %ymm6, %ymm2, %ymm8
  vmovdqu Lu_wide+40288(%rip), %ymm9
  vpmadd52luq %ymm6, %ymm2, %ymm9
  vpbroadcastq 10912(%rsp), %ymm6
  vpmadd52huq %ymm6, %ymm1, %ymm8
  vpmadd52luq %ymm6, %ymm1, %ymm9
  vpxorq %xmm10, %xmm10, %xmm10
  vpmadd52huq %ymm6, %ymm2, %ymm10
  vpxorq %xmm11, %xmm11, %xmm11
  vpmadd52luq %ymm6, %ymm2, %ymm11
  vpbroadcastq 10944(%rsp), %ymm6
  vpmadd52huq %ymm6, %ymm1, %ymm10
  vpmadd52luq %ymm6, %ymm1, %ymm11
  vpxorq %xmm12, %xmm12, %xmm12
  vpmadd52huq %ymm6, %ymm2, %ymm12
  vpxorq %xmm13, %xmm13, %xmm13
  vpmadd52luq %ymm6, %ymm2, %ymm13
  vpbroadcastq 10976(%rsp), %ymm6
  vpmadd52huq %ymm6, %ymm1, %ymm12
  vpmadd52luq %ymm6, %ymm1, %ymm13
  vpxorq %xmm1, %xmm1, %xmm1
  vpmadd52huq %ymm6, %ymm2, %ymm1
  vpxorq %xmm14, %xmm14, %xmm14
  vpmadd52luq %ymm6, %ymm2, %ymm14
  vpbroadcastq 11008(%rsp), %ymm2
  vpmadd52huq %ymm2, %ymm0, %ymm5
  vpmadd52luq %ymm2, %ymm0, %ymm7
  vpmadd52huq %ymm2, %ymm4, %ymm8
  vpmadd52luq %ymm2, %ymm4, %ymm9
  vpbroadcastq 11040(%rsp), %ymm2
  vpmadd52huq %ymm2, %ymm0, %ymm8
  vpmadd52luq %ymm2, %ymm0, %ymm9
  vpmadd52huq %ymm2, %ymm4, %ymm10
  vpmadd52luq %ymm2, %ymm4, %ymm11
  vpbroadcastq 11072(%rsp), %ymm2
  vpmadd52huq %ymm2, %ymm0, %ymm10
  vpmadd52luq %ymm2, %ymm0, %ymm11
  vpmadd52huq %ymm2, %ymm4, %ymm12
  vpmadd52luq %ymm2, %ymm4, %ymm13
  vpbroadcastq 11104(%rsp), %ymm2
  vpmadd52huq %ymm2, %ymm0, %ymm12
  vpmadd52luq %ymm2, %ymm0, %ymm13
  vpmadd52huq %ymm2, %ymm4, %ymm1
  vpmadd52luq %ymm2, %ymm4, %ymm14
  vpsllq $4, %ymm5, %ymm0
  vpaddq %ymm0, %ymm9, %ymm0
  vpsllq $4, %ymm8, %ymm2
  vpaddq %ymm2, %ymm11, %ymm2
  vpsllq $4, %ymm10, %ymm4
  vpaddq %ymm4, %ymm13, %ymm4
  vpsllq $4, %ymm12, %ymm5
  vpaddq %ymm5, %ymm14, %ymm5
  vpsllq $4, %ymm1, %ymm1
  vpermq $147, %ymm4, %ymm4
  vpermq $78, %ymm1, %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm4, %ymm0, %ymm0
  vmovdqu Lu_wide+40320(%rip), %ymm6
  vpsubq %ymm1, %ymm6, %ymm6{%k4}
  vpsubq %ymm4, %ymm6, %ymm6{%k3}
  valignq $3, Lu_constants+1576(%rip){1to4}, %ymm6, %ymm1
  vpsubq %ymm1, %ymm6, %ymm4
  vpsubq %ymm1, %ymm0, %ymm1
  vpsraq $32, %ymm1, %ymm6
  vpaddq %ymm4, %ymm6, %ymm4
  vpshufb %ymm3, %ymm4, %ymm1{%k2}
  vpsrlq $16, %ymm4, %ymm4
  vpermq $147, %ymm2, %ymm2
  vpermq $78, %ymm5, %ymm5
  vpsraq $48, %ymm0, %ymm0
  vpermq $147, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm2{%k3}
  vpaddq %ymm5, %ymm7, %ymm0
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqu Lu_wide+40352(%rip), %ymm6
  vpsubq %ymm5, %ymm6, %ymm6{%k4}
  vpsubq %ymm2, %ymm6, %ymm6{%k3}
  valignq $3, Lu_constants+1584(%rip){1to4}, %ymm6, %ymm2
  vpsubq %ymm2, %ymm6, %ymm5
  vpsubq %ymm2, %ymm0, %ymm0
  vpsraq $32, %ymm0, %ymm2
  vpaddq %ymm5, %ymm2, %ymm2
  vpshufb %ymm3, %ymm2, %ymm0{%k2}
  vpsrlq $16, %ymm2, %ymm2
  valignq $3, Lu_constants+1544(%rip){1to4}, %ymm4, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu -768(%r9), %ymm2
  vpbroadcastq 96(%rsp), %ymm3
  vpternlogq $202, 0(%r9), %ymm2, %ymm3
  vmovdqu -736(%r9), %ymm2
  vpbroadcastq 96(%rsp), %ymm4
  vpternlogq $202, 32(%r9), %ymm2, %ymm4
  vmovdqu -704(%r9), %ymm2
  vpbroadcastq 96(%rsp), %ymm5
  vpternlogq $202, 64(%r9), %ymm2, %ymm5
  vmovdqu -672(%r9), %ymm2
  vpbroadcastq 96(%rsp), %ymm6
  vpternlogq $202, 96(%r9), %ymm2, %ymm6
  vmovdqu Lu_wide+39648(%rip), %ymm2
  vmovdqa64 %ymm4, %ymm7
  vpermt2q %ymm6, %ymm2, %ymm7
  vmovdqa64 %ymm1, %ymm8
  vpermt2q %ymm1, %ymm2, %ymm8
  vmovdqu Lu_wide+39680(%rip), %ymm9
  vmovdqa64 %ymm7, %ymm10
  vpermt2q %ymm8, %ymm9, %ymm10
  vmovdqu Lu_wide+40384(%rip), %ymm11
  vpsllvq %ymm11, %ymm10, %ymm10
  vmovdqa64 %ymm3, %ymm12
  vpermt2q %ymm5, %ymm2, %ymm12
  vmovdqa64 %ymm0, %ymm13
  vpermt2q %ymm0, %ymm2, %ymm13
  vmovdqa64 %ymm12, %ymm14
  vpermt2q %ymm13, %ymm9, %ymm14
  vpsllvq %ymm11, %ymm14, %ymm14
  vmovdqu Lu_wide+39584(%rip), %ymm15
  vpermt2q %ymm6, %ymm15, %ymm4
  vpermt2q %ymm1, %ymm15, %ymm1
  vmovdqa64 %ymm4, %ymm6
  vpermt2q %ymm1, %ymm9, %ymm6
  vpsllvq %ymm11, %ymm6, %ymm6
  vpermt2q %ymm5, %ymm15, %ymm3
  vpermt2q %ymm0, %ymm15, %ymm0
  vmovdqa64 %ymm3, %ymm5
  vpermt2q %ymm0, %ymm9, %ymm5
  vpsllvq %ymm11, %ymm5, %ymm5
  vmovdqu64 Lu_wide+39616(%rip), %ymm16
  vpermt2q %ymm8, %ymm16, %ymm7
  vpsllvq %ymm11, %ymm7, %ymm7
  vpermt2q %ymm13, %ymm16, %ymm12
  vpsllvq %ymm11, %ymm12, %ymm8
  vpermt2q %ymm1, %ymm16, %ymm4
  vpsllvq %ymm11, %ymm4, %ymm1
  vpermt2q %ymm0, %ymm16, %ymm3
  vpsllvq %ymm11, %ymm3, %ymm0
  vpbroadcastq Lu_constants+288(%rip), %ymm3
  vpandq %ymm3, %ymm0, %ymm4
  vpsraq $48, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vpandq %ymm3, %ymm0, %ymm1
  vpsraq $48, %ymm0, %ymm0
  vpaddq %ymm0, %ymm8, %ymm0
  vpandq %ymm3, %ymm0, %ymm8
  vpsraq $48, %ymm0, %ymm0
  vpaddq %ymm0, %ymm7, %ymm0
  vpandq %ymm3, %ymm0, %ymm7
  vpsraq $48, %ymm0, %ymm0
  vpaddq %ymm0, %ymm5, %ymm0
  vpandq %ymm3, %ymm0, %ymm5
  vpsraq $48, %ymm0, %ymm0
  vpaddq %ymm0, %ymm6, %ymm0
  vpandq %ymm3, %ymm0, %ymm6
  vpsraq $48, %ymm0, %ymm0
  vpaddq %ymm0, %ymm14, %ymm0
  vpandq %ymm3, %ymm0, %ymm11
  vpsraq $48, %ymm0, %ymm0
  vpaddq %ymm0, %ymm10, %ymm0
  vpsraq $48, %ymm0, %ymm10
  vpaddq %ymm10, %ymm4, %ymm4
  vpsllq $32, %ymm10, %ymm12
  vpsubq %ymm12, %ymm4, %ymm4
  vpaddq %ymm10, %ymm8, %ymm8
  vpaddq %ymm12, %ymm8, %ymm8
  vpandq %ymm3, %ymm0, %ymm0
  vpandq %ymm3, %ymm4, %ymm10
  vpsraq $48, %ymm4, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vpandq %ymm3, %ymm1, %ymm4
  vpsraq $48, %ymm1, %ymm1
  vpaddq %ymm1, %ymm8, %ymm1
  vpandq %ymm3, %ymm1, %ymm8
  vpsraq $48, %ymm1, %ymm1
  vpaddq %ymm1, %ymm7, %ymm1
  vpandq %ymm3, %ymm1, %ymm7
  vpsraq $48, %ymm1, %ymm1
  vpaddq %ymm1, %ymm5, %ymm1
  vpandq %ymm3, %ymm1, %ymm5
  vpsraq $48, %ymm1, %ymm1
  vpaddq %ymm1, %ymm6, %ymm1
  vpandq %ymm3, %ymm1, %ymm6
  vpsraq $48, %ymm1, %ymm1
  vpaddq %ymm1, %ymm11, %ymm1
  vpandq %ymm3, %ymm1, %ymm11
  vpsraq $48, %ymm1, %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpsraq $48, %ymm0, %ymm1
  vpaddq %ymm1, %ymm10, %ymm10
  vpsllq $32, %ymm1, %ymm12
  vpsubq %ymm12, %ymm10, %ymm10
  vpaddq %ymm1, %ymm8, %ymm1
  vpaddq %ymm12, %ymm1, %ymm1
  vpandq %ymm3, %ymm0, %ymm0
  vpandq %ymm3, %ymm10, %ymm8
  vpsraq $48, %ymm10, %ymm10
  vpaddq %ymm10, %ymm4, %ymm4
  vpandq %ymm3, %ymm4, %ymm10
  vpsraq $48, %ymm4, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vpandq %ymm3, %ymm1, %ymm4
  vpsraq $48, %ymm1, %ymm1
  vpaddq %ymm1, %ymm7, %ymm1
  vpandq %ymm3, %ymm1, %ymm7
  vpsraq $48, %ymm1, %ymm1
  vpaddq %ymm1, %ymm5, %ymm1
  vpandq %ymm3, %ymm1, %ymm5
  vpsraq $48, %ymm1, %ymm1
  vpaddq %ymm1, %ymm6, %ymm1
  vpandq %ymm3, %ymm1, %ymm6
  vpsraq $48, %ymm1, %ymm1
  vpaddq %ymm1, %ymm11, %ymm1
  vpandq %ymm3, %ymm1, %ymm3
  vpsraq $48, %ymm1, %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpsrlq $0, %ymm8, %ymm1
  vpsllq $48, %ymm10, %ymm8
  vpaddq %ymm8, %ymm1, %ymm1
  vpsrlq $16, %ymm10, %ymm8
  vpsllq $32, %ymm4, %ymm10
  vpaddq %ymm10, %ymm8, %ymm8
  vpsrlq $32, %ymm4, %ymm4
  vpsllq $16, %ymm7, %ymm7
  vpaddq %ymm7, %ymm4, %ymm4
  vpsrlq $0, %ymm5, %ymm5
  vpsllq $48, %ymm6, %ymm7
  vpaddq %ymm7, %ymm5, %ymm5
  vpsrlq $16, %ymm6, %ymm6
  vpsllq $32, %ymm3, %ymm7
  vpaddq %ymm7, %ymm6, %ymm6
  vpsrlq $32, %ymm3, %ymm3
  vpsllq $16, %ymm0, %ymm0
  vpaddq %ymm0, %ymm3, %ymm0
  vmovdqa64 %ymm1, %ymm3
  vpermt2q %ymm8, %ymm15, %ymm3
  vmovdqa64 %ymm4, %ymm7
  vpermt2q %ymm5, %ymm15, %ymm7
  vmovdqa64 %ymm3, %ymm10
  vpermt2q %ymm7, %ymm16, %ymm10
  vmovdqu64 %ymm10, 0(%r12)
  vmovdqa64 %ymm6, %ymm10
  vpermt2q %ymm0, %ymm15, %ymm10
  vmovdqa64 %ymm7, %ymm11
  vpermt2q %ymm10, %ymm16, %ymm11
  vmovdqu64 %ymm11, 16(%r12)
  vpermt2q %ymm8, %ymm2, %ymm1
  vpermt2q %ymm5, %ymm2, %ymm4
  vpermt2q %ymm4, %ymm16, %ymm1
  vmovdqu64 %ymm1, 48(%r12)
  vpermt2q %ymm0, %ymm2, %ymm6
  vpermt2q %ymm6, %ymm16, %ymm4
  vmovdqu64 %ymm4, 64(%r12)
  vpermt2q %ymm7, %ymm9, %ymm3
  vmovdqu64 %ymm3, 96(%r12)
  vpermt2q %ymm10, %ymm9, %ymm7
  vmovdqu64 %ymm7, 112(%r12)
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
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  .p2align 4
Lu_times384plane:
  vmovdqu 0(%r9), %ymm0
  vmovdqu %ymm0, 0(%rdi)
  vmovdqu 32(%r9), %ymm1
  vmovdqu %ymm1, 32(%rdi)
  vmovdqu 64(%r9), %ymm2
  vmovdqu %ymm2, 64(%rdi)
  vmovdqu 96(%r9), %ymm3
  vmovdqu %ymm3, 96(%rdi)
  vmovdqu 128(%r9), %ymm4
  vmovdqu %ymm4, 128(%rdi)
  vmovdqu 160(%r9), %ymm5
  vmovdqu %ymm5, 160(%rdi)
  vmovdqu 192(%r9), %ymm6
  vmovdqu %ymm6, 192(%rdi)
  vmovdqu 224(%r9), %ymm7
  vmovdqu %ymm7, 224(%rdi)
  addq $256, %rdi
  testl %ecx, %ecx
  je Lu_times384plane_done
  movl $0x44, %eax
  kmovw %eax, %k1
  movl $0x77, %eax
  kmovw %eax, %k3
  movl $0x33, %eax
  kmovw %eax, %k4
  movl $0xdd, %eax
  kmovw %eax, %k5
  movl $0xee, %eax
  kmovw %eax, %k6
  movl $0x22, %eax
  kmovw %eax, %k7
  leaq Lu_wide+40416(%rip), %rax
  jmp Lu_times384plane_loop
  .p2align 6, 0xcc
Lu_times384plane_loop:
  prefetcht1 0(%r10)
  prefetcht1 64(%r10)
  prefetcht1 128(%r10)
  prefetcht1 192(%r10)
  prefetcht1 (%r8)
  addq $256, %r10
  addq $64, %r8
  testl %ebp, %ebp
  je Lu_times384plane_free0
  lfence
Lu_times384plane_free0:
  vpbroadcastq 240(%r9), %ymm16
  vpbroadcastq 224(%r9), %ymm17
  vpbroadcastq 248(%r9), %ymm0
  vpsubq %ymm17, %ymm0, %ymm16{%k3}
  vpbroadcastq 184(%r9), %ymm0
  vpbroadcastq 152(%r9), %ymm1
  vpbroadcastq 176(%r9), %ymm18
  vpxorq %xmm19, %xmm19, %xmm19
  vpsubq 240(%r9){1to4}, %ymm16, %ymm16{%k4}
  vpbroadcastq 216(%r9), %ymm20
  vpbroadcastq 144(%r9), %ymm21
  vpbroadcastq 160(%r9), %ymm22
  vpsubq %ymm22, %ymm0, %ymm18{%k3}
  vpbroadcastq 208(%r9), %ymm23
  vpbroadcastq 192(%r9), %ymm24
  vpsubq %ymm24, %ymm20, %ymm23{%k3}
  vpbroadcastq 128(%r9), %ymm25
  vpsubq %ymm25, %ymm1, %ymm21{%k3}
  vpsubq 144(%r9){1to4}, %ymm21, %ymm21{%k4}
  vpblendmq %ymm21, %ymm25, %ymm20{%k5}
  vpsubq 176(%r9){1to4}, %ymm18, %ymm18{%k4}
  vpblendmq %ymm18, %ymm22, %ymm22{%k5}
  vpsubq 208(%r9){1to4}, %ymm23, %ymm23{%k4}
  vpmadd52huq %ymm20, %ymm21, %ymm19
  vpbroadcastq 96(%r9), %ymm25
  vpbroadcastq 120(%r9), %ymm0
  vpbroadcastq 112(%r9), %ymm26
  vpsubq %ymm25, %ymm0, %ymm26{%k3}
  vpsubq 112(%r9){1to4}, %ymm26, %ymm26{%k4}
  vpblendmq %ymm26, %ymm25, %ymm25{%k5}
  vpxorq %xmm27, %xmm27, %xmm27
  vpxorq %xmm28, %xmm28, %xmm28
  vpblendmq %ymm23, %ymm24, %ymm24{%k5}
  vpxorq %xmm29, %xmm29, %xmm29
  vpxorq %xmm30, %xmm30, %xmm30
  vpxorq %xmm31, %xmm31, %xmm31
  vpmadd52luq %ymm20, %ymm21, %ymm27
  vpbroadcastq 32(%r9), %ymm0
  vpmadd52luq %ymm22, %ymm21, %ymm31
  vpblendmq %ymm16, %ymm17, %ymm17{%k5}
  vpmadd52luq %ymm24, %ymm21, %ymm30
  vpbroadcastq 56(%r9), %ymm1
  vpbroadcastq 48(%r9), %ymm2
  vpsubq %ymm0, %ymm1, %ymm2{%k3}
  vpsubq 48(%r9){1to4}, %ymm2, %ymm2{%k4}
  vpxorq %xmm1, %xmm1, %xmm1
  vpmadd52luq %ymm17, %ymm21, %ymm28
  vpxorq %xmm3, %xmm3, %xmm3
  vpmadd52huq %ymm24, %ymm21, %ymm1
  vpmadd52luq %ymm17, %ymm18, %ymm3
  vpmadd52huq %ymm22, %ymm21, %ymm29
  vpmadd52luq %ymm22, %ymm18, %ymm30
  vpaddq %ymm18, %ymm2, %ymm4
  vmovdqu 64(%rax), %ymm5
  vmovdqu 32(%rax), %ymm6
  vpxorq %xmm7, %xmm7, %xmm7
  vpmadd52huq %ymm17, %ymm23, %ymm6
  vpmadd52luq %ymm17, %ymm23, %ymm7
  vpxorq %xmm8, %xmm8, %xmm8
  vpmadd52huq %ymm17, %ymm18, %ymm5
  vpmadd52luq %ymm24, %ymm18, %ymm28
  vpbroadcastq 88(%r9), %ymm9
  vpmadd52huq %ymm20, %ymm18, %ymm29
  vpaddq %ymm17, %ymm25, %ymm10
  vpmadd52luq %ymm20, %ymm18, %ymm31
  vpbroadcastq 16(%r9), %ymm11
  vpmadd52luq %ymm10, %ymm4, %ymm8
  vmovdqu 96(%rax), %ymm12
  vpbroadcastq 0(%r9), %ymm13
  vpmadd52huq %ymm17, %ymm21, %ymm12
  vpmadd52huq %ymm22, %ymm18, %ymm1
  vpmadd52luq %ymm24, %ymm23, %ymm3
  vpbroadcastq 24(%r9), %ymm14
  vpsubq %ymm13, %ymm14, %ymm11{%k3}
  vpmadd52huq %ymm24, %ymm18, %ymm12
  vpbroadcastq 80(%r9), %ymm18
  vpmadd52huq %ymm24, %ymm23, %ymm5
  vpbroadcastq 64(%r9), %ymm13
  vpmadd52luq %ymm20, %ymm23, %ymm30
  vpsubq %ymm13, %ymm9, %ymm18{%k3}
  vpsubq 80(%r9){1to4}, %ymm18, %ymm18{%k4}
  vpmadd52luq %ymm22, %ymm23, %ymm28
  vpmadd52huq %ymm22, %ymm23, %ymm12
  vmovdqu64 %ymm19, 2464(%r14)
  vmovdqu64 %ymm27, 2432(%r14)
  vpaddq %ymm23, %ymm18, %ymm19
  vpsubq 16(%r9){1to4}, %ymm11, %ymm11{%k4}
  vmovdqu64 416(%rax), %ymm27
  vpmadd52huq %ymm20, %ymm23, %ymm1
  vmovdqu 256(%rax), %ymm9
  vpmadd52luq %ymm24, %ymm16, %ymm7
  vpaddq %ymm16, %ymm26, %ymm23
  vpaddq %ymm21, %ymm11, %ymm21
  vpmadd52luq %ymm10, %ymm23, %ymm9
  vpblendmq %ymm18, %ymm13, %ymm13{%k5}
  vpxorq %xmm14, %xmm14, %xmm14
  vmovdqu %ymm12, 2560(%r14)
  vpmadd52huq %ymm10, %ymm4, %ymm14
  vpmadd52huq %ymm10, %ymm21, %ymm27
  vpxorq %xmm12, %xmm12, %xmm12
  vmovdqu %ymm7, 2496(%r14)
  vpxorq %xmm7, %xmm7, %xmm7
  vpmadd52huq %ymm24, %ymm16, %ymm6
  vpaddq %ymm24, %ymm13, %ymm24
  vpmadd52luq %ymm10, %ymm19, %ymm7
  vpxorq %xmm15, %xmm15, %xmm15
  vpmadd52huq %ymm10, %ymm19, %ymm12
  vmovdqu %ymm11, 2528(%r14)
  vpmadd52luq %ymm24, %ymm23, %ymm7
  vmovdqa64 %ymm15, %ymm11
  vpmadd52luq %ymm10, %ymm21, %ymm11
  vmovdqu %ymm15, 2592(%r14)
  vmovdqu 128(%rax), %ymm15
  vpmadd52huq %ymm24, %ymm19, %ymm14
  vpmadd52luq %ymm22, %ymm16, %ymm3
  vpmadd52luq %ymm24, %ymm19, %ymm8
  vpmadd52huq %ymm10, %ymm23, %ymm15
  vmovdqu %ymm3, 2624(%r14)
  vpmadd52huq %ymm24, %ymm23, %ymm12
  vpmadd52luq %ymm24, %ymm4, %ymm11
  vpmadd52huq %ymm22, %ymm16, %ymm5
  vmovdqa64 %ymm9, %ymm3
  vpmadd52luq %ymm24, %ymm21, %ymm3
  vpaddq %ymm7, %ymm31, %ymm10
  vpmadd52huq %ymm24, %ymm4, %ymm27
  vmovdqa64 %ymm15, %ymm31
  vpmadd52huq %ymm24, %ymm21, %ymm31
  vpmadd52luq %ymm20, %ymm16, %ymm28
  vpblendmq %ymm2, %ymm0, %ymm0{%k5}
  vpaddq %ymm12, %ymm29, %ymm24
  vpaddq %ymm22, %ymm0, %ymm22
  vpmadd52huq %ymm22, %ymm21, %ymm12
  vpmadd52huq %ymm22, %ymm4, %ymm31
  vpmadd52huq %ymm22, %ymm19, %ymm27
  vpmadd52luq %ymm22, %ymm19, %ymm11
  vpsllq $4, %ymm6, %ymm6
  vpmadd52luq %ymm22, %ymm23, %ymm8
  vpmadd52huq %ymm22, %ymm23, %ymm14
  vpmadd52luq %ymm22, %ymm21, %ymm7
  vpmadd52luq %ymm22, %ymm4, %ymm3
  vmovdqu64 224(%rax), %ymm22
  vpaddq %ymm9, %ymm30, %ymm9
  vpmadd52huq %ymm13, %ymm26, %ymm22
  vpbroadcastq 0(%r9), %ymm29
  vpaddq %ymm15, %ymm1, %ymm1
  vpxorq %xmm30, %xmm30, %xmm30
  vpmadd52luq %ymm17, %ymm16, %ymm30
  vpaddq %ymm6, %ymm30, %ymm30
  vmovdqu 2560(%r14), %ymm6
  vmovdqu 0(%rax), %ymm15
  vpmadd52huq %ymm17, %ymm16, %ymm15
  vmovdqu64 192(%rax), %ymm17
  vpmadd52huq %ymm20, %ymm16, %ymm6
  vmovdqu64 2528(%r14), %ymm16
  vpmadd52huq %ymm13, %ymm16, %ymm17
  vpmadd52huq %ymm25, %ymm18, %ymm22
  vpsubq %ymm22, %ymm24, %ymm22
  vpblendmq %ymm16, %ymm29, %ymm29{%k5}
  vpaddq %ymm20, %ymm29, %ymm20
  vpmadd52luq %ymm20, %ymm4, %ymm7
  vpmadd52huq %ymm20, %ymm23, %ymm27
  vpmadd52luq %ymm20, %ymm23, %ymm11
  vpmadd52huq %ymm20, %ymm4, %ymm12
  vpsllq $4, %ymm5, %ymm4
  vpmadd52huq %ymm20, %ymm19, %ymm31
  vpmadd52luq %ymm20, %ymm19, %ymm3
  vmovdqu 288(%rax), %ymm5
  vmovdqu64 160(%rax), %ymm19
  vmovdqu64 320(%rax), %ymm23
  vpmadd52huq %ymm0, %ymm2, %ymm17
  vpmadd52huq %ymm25, %ymm26, %ymm19
  vpmadd52huq %ymm25, %ymm2, %ymm23
  vpsllq $4, %ymm6, %ymm6
  vpsubq %ymm19, %ymm1, %ymm1
  vpaddq 2624(%r14), %ymm6, %ymm6
  vpaddq 2496(%r14), %ymm4, %ymm4
  vmovdqu64 448(%rax), %ymm19
  vpmadd52huq %ymm0, %ymm16, %ymm5
  vpmadd52huq %ymm29, %ymm2, %ymm5
  vpsllq $4, %ymm5, %ymm24
  vmovdqu 352(%rax), %ymm5
  vpmadd52huq %ymm29, %ymm16, %ymm5
  vpmadd52luq %ymm13, %ymm16, %ymm24
  vpsllq $4, %ymm5, %ymm5
  vpmadd52luq %ymm0, %ymm16, %ymm5
  vpmadd52huq %ymm13, %ymm18, %ymm23
  vpmadd52huq %ymm29, %ymm18, %ymm17
  vpsllq $4, %ymm17, %ymm17
  vpmadd52huq %ymm0, %ymm26, %ymm23
  vpmadd52huq %ymm25, %ymm16, %ymm19
  vpmadd52huq %ymm13, %ymm2, %ymm19
  vpmadd52luq %ymm25, %ymm16, %ymm17
  vpmadd52luq %ymm29, %ymm2, %ymm5
  vpmadd52luq %ymm0, %ymm2, %ymm24
  vpaddq 2464(%r14), %ymm14, %ymm16
  vpsubq %ymm23, %ymm16, %ymm16
  vmovdqa64 %ymm4, %ymm23
  vpmadd52luq %ymm25, %ymm18, %ymm23
  vpmadd52huq %ymm0, %ymm18, %ymm19
  vpmadd52huq %ymm20, %ymm21, %ymm14
  vpsllq $4, %ymm14, %ymm14
  vpmadd52luq %ymm0, %ymm18, %ymm17
  vpmadd52luq %ymm13, %ymm26, %ymm23
  vmovdqu %ymm5, 2464(%r14)
  vpmadd52luq %ymm29, %ymm18, %ymm24
  vpmadd52luq %ymm13, %ymm2, %ymm17
  vmovdqa64 %ymm6, %ymm5
  vpmadd52luq %ymm13, %ymm18, %ymm5
  vmovdqa64 %ymm30, %ymm18
  vpmadd52luq %ymm0, %ymm26, %ymm5
  vpmadd52luq %ymm25, %ymm2, %ymm5
  vpmadd52huq %ymm29, %ymm26, %ymm19
  vpsllq $4, %ymm15, %ymm0
  vpmadd52luq %ymm25, %ymm26, %ymm18
  vpmadd52luq %ymm29, %ymm26, %ymm17
  vpsllq $4, %ymm31, %ymm2
  vpsllq $4, %ymm12, %ymm12
  vpsraq $20, %ymm30, %ymm13
  vpsllq $4, %ymm13, %ymm13
  vpsraq $20, %ymm0, %ymm15
  vpbroadcastq Lu_constants+248(%rip), %ymm25
  vpsllq $4, %ymm1, %ymm1
  vpsubq %ymm18, %ymm9, %ymm9
  vmovdqa64 %ymm0, %ymm18
  vpsubq %ymm23, %ymm10, %ymm10
  vpaddq %ymm2, %ymm11, %ymm2
  vpaddq %ymm12, %ymm3, %ymm3
  vpsllq $4, %ymm22, %ymm11
  vpaddq %ymm11, %ymm9, %ymm9
  vpmadd52luq %ymm25, %ymm0, %ymm18
  vpaddq 2592(%r14), %ymm28, %ymm11
  vpsllq $4, %ymm15, %ymm12
  vpsubq %ymm0, %ymm11, %ymm11
  vpaddq %ymm14, %ymm7, %ymm7
  vpaddq 384(%rax), %ymm7, %ymm7
  vpsllq $4, %ymm16, %ymm14
  vmovdqa64 %ymm30, %ymm16
  vpmadd52luq %ymm25, %ymm30, %ymm16
  vpaddq %ymm1, %ymm11, %ymm1
  vpaddq %ymm24, %ymm9, %ymm11
  vpaddq 2432(%r14), %ymm8, %ymm15
  vpaddq %ymm17, %ymm1, %ymm17
  vpaddq %ymm14, %ymm10, %ymm10
  vpsubq %ymm19, %ymm27, %ymm14
  vpsllq $4, %ymm14, %ymm14
  vpaddq %ymm4, %ymm2, %ymm2
  vpaddq %ymm18, %ymm13, %ymm13
  vpaddq 2464(%r14), %ymm10, %ymm18
  vpsubq %ymm5, %ymm15, %ymm5
  vpaddq %ymm14, %ymm5, %ymm5
  vpaddq %ymm6, %ymm3, %ymm3
  vpsubq %ymm11, %ymm3, %ymm3
  vpsubq %ymm30, %ymm6, %ymm14
  vpmadd52luq %ymm20, %ymm21, %ymm8
  vpsubq %ymm17, %ymm2, %ymm2
  vpaddq %ymm1, %ymm7, %ymm7
  vpsraq $32, %ymm2, %ymm15
  vmovdqa64 %ymm5, %ymm19
  vpmadd52luq 2528(%r14), %ymm29, %ymm19
  vpsubq %ymm0, %ymm4, %ymm0
  vpsraq $32, %ymm3, %ymm20
  vpsubq %ymm18, %ymm7, %ymm7
  vpsubq %ymm4, %ymm1, %ymm4
  vpaddq %ymm12, %ymm9, %ymm9
  vpsraq $32, %ymm7, %ymm21
  vpaddq %ymm0, %ymm15, %ymm0
  vpaddq %ymm4, %ymm21, %ymm21
  vpaddq %ymm14, %ymm20, %ymm20
  vpsllq $4, %ymm27, %ymm4
  vpshrdq $16, 672(%rax), %ymm21, %ymm14
  vpshrdq $16, 704(%rax), %ymm20, %ymm15
  vpaddq %ymm4, %ymm8, %ymm4
  vpaddq %ymm9, %ymm4, %ymm4
  vpsubq %ymm6, %ymm9, %ymm6
  vpsubq %ymm19, %ymm4, %ymm4
  vpsraq $32, %ymm4, %ymm8
  vpaddq %ymm6, %ymm8, %ymm22
  vmovdqu64 Lu_wide+0(%rip), %ymm23
  vpsrlq $16, %ymm0, %ymm6
  vpaddq %ymm13, %ymm10, %ymm8
  vpaddq %ymm8, %ymm17, %ymm17
  vpsubq %ymm1, %ymm8, %ymm1
  vpshufb %ymm23, %ymm20, %ymm3{%k2}
  vpaddq %ymm14, %ymm3, %ymm20
  vpaddq %ymm6, %ymm16, %ymm3
  vpshufb %ymm23, %ymm22, %ymm4{%k2}
  vpshufb %ymm23, %ymm0, %ymm2{%k2}
  vpaddq %ymm3, %ymm5, %ymm0
  vpsubq %ymm9, %ymm0, %ymm5
  vpaddq %ymm15, %ymm2, %ymm2
  vpsraq $32, %ymm17, %ymm6
  vpaddq %ymm13, %ymm18, %ymm9
  vpshrdq $16, 640(%rax), %ymm22, %ymm10
  vpaddq %ymm3, %ymm19, %ymm3
  vpaddq %ymm1, %ymm6, %ymm16
  vpshufb %ymm23, %ymm21, %ymm7{%k2}
  vpaddq %ymm10, %ymm7, %ymm18
  vpshrdq $16, 608(%rax), %ymm16, %ymm1
  vmovdqu64 %ymm20, 448(%r9)
  vmovdqu %ymm2, 480(%r9)
  vpaddq %ymm12, %ymm11, %ymm6
  vpxorq %xmm19, %xmm19, %xmm19
  vpshufb %ymm23, %ymm16, %ymm17{%k2}
  vpsraq $32, %ymm9, %ymm7
  vpsubq %ymm8, %ymm7, %ymm16
  vpaddq %ymm0, %ymm6, %ymm6
  vpsraq $32, %ymm6, %ymm7
  vpaddq %ymm1, %ymm4, %ymm21
  vmovdqu64 %ymm21, 384(%r9)
  vmovdqu64 %ymm18, 416(%r9)
  vpsraq $32, %ymm3, %ymm1
  vpaddq %ymm5, %ymm7, %ymm22
  vpbroadcastq 456(%r9), %ymm24
  vpbroadcastq 424(%r9), %ymm25
  vpshrdq $16, 576(%rax), %ymm22, %ymm4
  vpsubq 464(%r9){1to4}, %ymm24, %ymm24{%k6}
  vpbroadcastq 488(%r9), %ymm26
  testl %ebp, %ebp
  je Lu_times384plane_free318
  lfence
Lu_times384plane_free318:
  vpsubq %ymm0, %ymm1, %ymm27
  vpaddq %ymm4, %ymm17, %ymm28
  vmovdqu64 %ymm28, 352(%r9)
  vpshrdq $16, 512(%rax), %ymm27, %ymm0
  vpsubq 496(%r9){1to4}, %ymm26, %ymm26{%k6}
  vpblendmq 224(%r9), %ymm2, %ymm17{%k7}
  vpblendmq %ymm26, %ymm17, %ymm17{%k1}
  vpblendmq 192(%r9), %ymm20, %ymm20{%k7}
  vpshufb %ymm23, %ymm16, %ymm9{%k2}
  vpaddq %ymm0, %ymm9, %ymm29
  vpsubq 432(%r9){1to4}, %ymm25, %ymm25{%k6}
  vpblendmq 160(%r9), %ymm18, %ymm18{%k7}
  vpshufb %ymm23, %ymm22, %ymm6{%k2}
  vpshrdq $16, 544(%rax), %ymm16, %ymm0
  vmovdqu64 %ymm29, 288(%r9)
  vmovdqu64 832(%rax), %ymm16
  vpxorq %xmm22, %xmm22, %xmm22
  vpaddq %ymm0, %ymm6, %ymm30
  vpxorq %xmm31, %xmm31, %xmm31
  vmovdqu 768(%rax), %ymm0
  vpblendmq %ymm25, %ymm18, %ymm18{%k1}
  vpblendmq %ymm24, %ymm20, %ymm20{%k1}
  vpbroadcastq 296(%r9), %ymm1
  vpbroadcastq 392(%r9), %ymm2
  vpxorq %xmm4, %xmm4, %xmm4
  vpmadd52huq %ymm20, %ymm25, %ymm16
  vpxorq %xmm5, %xmm5, %xmm5
  vpsubq 400(%r9){1to4}, %ymm2, %ymm2{%k6}
  vpmadd52luq %ymm20, %ymm26, %ymm31
  vpmadd52huq %ymm18, %ymm2, %ymm5
  vpmadd52huq %ymm17, %ymm24, %ymm0
  vpshufb %ymm23, %ymm27, %ymm3{%k2}
  vpxorq %xmm23, %xmm23, %xmm23
  vmovdqu64 %ymm30, 320(%r9)
  vpmadd52luq %ymm17, %ymm26, %ymm19
  vpmadd52luq %ymm17, %ymm24, %ymm31
  vpaddq 480(%rax), %ymm3, %ymm27
  vpmadd52huq %ymm20, %ymm2, %ymm22
  vpmadd52luq %ymm17, %ymm2, %ymm23
  vpblendmq 128(%r9), %ymm21, %ymm21{%k7}
  vpxorq %xmm3, %xmm3, %xmm3
  vpmadd52luq %ymm20, %ymm2, %ymm4
  vpbroadcastq 360(%r9), %ymm6
  vpsubq 368(%r9){1to4}, %ymm6, %ymm6{%k6}
  vmovdqu 800(%rax), %ymm7
  vpblendmq %ymm2, %ymm21, %ymm21{%k1}
  vpblendmq 96(%r9), %ymm28, %ymm28{%k7}
  vpsubq 304(%r9){1to4}, %ymm1, %ymm1{%k6}
  vpmadd52huq %ymm20, %ymm24, %ymm7
  vpmadd52huq %ymm20, %ymm26, %ymm0
  vpsllq $4, %ymm0, %ymm0
  vmovdqu64 %ymm27, 256(%r9)
  vpmadd52huq %ymm17, %ymm2, %ymm16
  vpxorq %xmm8, %xmm8, %xmm8
  vpbroadcastq 328(%r9), %ymm9
  vpxorq %xmm10, %xmm10, %xmm10
  vpxorq %xmm11, %xmm11, %xmm11
  vpmadd52luq %ymm18, %ymm2, %ymm8
  vmovdqu64 %ymm17, 2464(%r14)
  vpmadd52huq %ymm18, %ymm24, %ymm16
  vpmadd52luq %ymm17, %ymm25, %ymm10
  vmovdqu64 %ymm16, 2592(%r14)
  vpmadd52luq %ymm18, %ymm24, %ymm23
  vpxorq %xmm16, %xmm16, %xmm16
  vpmadd52huq %ymm21, %ymm25, %ymm5
  vpblendmq %ymm6, %ymm28, %ymm28{%k1}
  vmovdqu 1152(%rax), %ymm12
  vpmadd52luq %ymm20, %ymm25, %ymm23
  vpmadd52luq %ymm21, %ymm2, %ymm16
  vpmadd52huq %ymm17, %ymm25, %ymm7
  vpbroadcastq 264(%r9), %ymm13
  vpmadd52huq %ymm21, %ymm2, %ymm3
  vpmadd52luq %ymm21, %ymm24, %ymm4
  vpmadd52luq %ymm18, %ymm25, %ymm4
  vpsubq 336(%r9){1to4}, %ymm9, %ymm9{%k6}
  vpblendmq 64(%r9), %ymm30, %ymm30{%k7}
  vpblendmq %ymm9, %ymm30, %ymm30{%k1}
  vpmadd52luq %ymm20, %ymm24, %ymm10
  vpaddq %ymm0, %ymm19, %ymm19
  vpaddq %ymm17, %ymm28, %ymm17
  vpsubq 272(%r9){1to4}, %ymm13, %ymm13{%k6}
  vpxorq %xmm0, %xmm0, %xmm0
  vpmadd52luq %ymm21, %ymm25, %ymm8
  vmovdqu64 %ymm16, 2528(%r14)
  vpaddq %ymm2, %ymm13, %ymm16
  vpblendmq 32(%r9), %ymm29, %ymm29{%k7}
  vpaddq %ymm25, %ymm1, %ymm2
  vpaddq %ymm24, %ymm9, %ymm14
  vpmadd52luq %ymm17, %ymm2, %ymm0
  vmovdqu64 %ymm23, 2496(%r14)
  vpxorq %xmm23, %xmm23, %xmm23
  vpmadd52huq %ymm21, %ymm24, %ymm22
  vpaddq %ymm20, %ymm30, %ymm20
  vpaddq %ymm26, %ymm6, %ymm24
  vpmadd52huq %ymm18, %ymm25, %ymm22
  vpxorq %xmm25, %xmm25, %xmm25
  vpmadd52luq %ymm18, %ymm26, %ymm10
  vpmadd52huq %ymm17, %ymm14, %ymm25
  vpmadd52luq %ymm17, %ymm14, %ymm11
  vpmadd52huq %ymm17, %ymm2, %ymm23
  vpmadd52huq %ymm20, %ymm24, %ymm25
  vmovdqu %ymm3, 2432(%r14)
  vmovdqu64 %ymm21, 2624(%r14)
  vpxorq %xmm21, %xmm21, %xmm21
  vpmadd52huq %ymm20, %ymm2, %ymm12
  vmovdqu 992(%rax), %ymm3
  vpmadd52luq %ymm17, %ymm24, %ymm3
  vpmadd52huq %ymm20, %ymm14, %ymm23
  vpmadd52huq %ymm17, %ymm16, %ymm12
  vpmadd52luq %ymm20, %ymm14, %ymm0
  vmovdqu %ymm10, 2656(%r14)
  vmovdqu 864(%rax), %ymm10
  vpblendmq %ymm1, %ymm29, %ymm29{%k1}
  vpmadd52huq %ymm17, %ymm24, %ymm10
  vmovdqa64 %ymm21, %ymm15
  vpmadd52luq %ymm20, %ymm24, %ymm11
  vpmadd52luq %ymm17, %ymm16, %ymm15
  vmovdqu64 %ymm21, 2560(%r14)
  vpaddq %ymm25, %ymm5, %ymm5
  vpaddq %ymm3, %ymm4, %ymm4
  vpaddq %ymm18, %ymm29, %ymm17
  vmovdqa64 %ymm3, %ymm21
  vpblendmq 0(%r9), %ymm27, %ymm27{%k7}
  vpmadd52luq %ymm17, %ymm2, %ymm21
  vpmadd52luq %ymm20, %ymm2, %ymm15
  vmovdqa64 %ymm10, %ymm3
  vpmadd52luq %ymm17, %ymm24, %ymm0
  vpmadd52huq %ymm18, %ymm26, %ymm7
  vmovdqu64 960(%rax), %ymm18
  vpmadd52huq %ymm28, %ymm9, %ymm18
  vpmadd52huq %ymm20, %ymm16, %ymm3
  vpmadd52luq %ymm20, %ymm16, %ymm21
  vpmadd52huq %ymm30, %ymm6, %ymm18
  vmovdqa64 %ymm19, %ymm20
  vpaddq %ymm11, %ymm8, %ymm8
  vpaddq %ymm10, %ymm22, %ymm10
  vmovdqu64 896(%rax), %ymm22
  vpmadd52huq %ymm17, %ymm14, %ymm12
  vpmadd52huq %ymm17, %ymm16, %ymm25
  vpmadd52huq %ymm28, %ymm6, %ymm22
  vpmadd52huq %ymm17, %ymm24, %ymm23
  vpmadd52huq %ymm17, %ymm2, %ymm3
  vpsubq %ymm18, %ymm5, %ymm5
  vpmadd52luq %ymm28, %ymm6, %ymm20
  vpsubq %ymm20, %ymm4, %ymm4
  vpmadd52luq %ymm17, %ymm16, %ymm11
  vmovdqu64 2496(%r14), %ymm18
  vmovdqu64 2624(%r14), %ymm20
  vpblendmq %ymm13, %ymm27, %ymm27{%k1}
  vpsubq %ymm22, %ymm10, %ymm10
  vpmadd52luq %ymm17, %ymm14, %ymm15
  vmovdqu64 928(%rax), %ymm17
  vpmadd52huq %ymm30, %ymm13, %ymm17
  vpsllq $4, %ymm7, %ymm7
  vpmadd52luq %ymm20, %ymm26, %ymm18
  vpaddq %ymm20, %ymm27, %ymm22
  vpmadd52huq %ymm22, %ymm14, %ymm3
  vpmadd52huq %ymm29, %ymm1, %ymm17
  vpmadd52huq %ymm27, %ymm9, %ymm17
  vpsllq $4, %ymm17, %ymm17
  vpmadd52luq %ymm27, %ymm6, %ymm17
  vpaddq %ymm7, %ymm31, %ymm7
  vmovdqu64 2592(%r14), %ymm31
  vpmadd52huq %ymm20, %ymm26, %ymm31
  vmovdqu64 1056(%rax), %ymm20
  vpmadd52luq %ymm22, %ymm24, %ymm15
  vpmadd52huq %ymm22, %ymm2, %ymm25
  vpmadd52huq %ymm28, %ymm1, %ymm20
  vpmadd52luq %ymm22, %ymm2, %ymm11
  vpaddq 2432(%r14), %ymm23, %ymm2
  vpmadd52huq %ymm22, %ymm16, %ymm23
  vpmadd52huq %ymm29, %ymm6, %ymm20
  vpmadd52luq %ymm22, %ymm14, %ymm21
  vpmadd52huq %ymm30, %ymm9, %ymm20
  vpsllq $4, %ymm31, %ymm14
  vpaddq 2656(%r14), %ymm14, %ymm14
  vmovdqu64 736(%rax), %ymm31
  vpmadd52huq 2464(%r14), %ymm26, %ymm31
  vmovdqu64 1024(%rax), %ymm26
  vpmadd52huq %ymm29, %ymm13, %ymm26
  vpsubq %ymm20, %ymm2, %ymm2
  vpmadd52huq %ymm27, %ymm1, %ymm26
  vpaddq 2560(%r14), %ymm18, %ymm18
  vpsllq $4, %ymm26, %ymm20
  vmovdqu64 1088(%rax), %ymm26
  vpmadd52luq %ymm30, %ymm1, %ymm17
  vpsllq $4, %ymm31, %ymm31
  vpmadd52huq %ymm22, %ymm24, %ymm12
  vmovdqu64 1184(%rax), %ymm24
  vpmadd52huq %ymm28, %ymm13, %ymm24
  vpsllq $4, %ymm23, %ymm23
  vpmadd52luq %ymm28, %ymm13, %ymm17
  vmovdqu %ymm13, 2656(%r14)
  vpmadd52luq %ymm29, %ymm1, %ymm20
  vpmadd52huq %ymm30, %ymm1, %ymm24
  vpmadd52huq %ymm27, %ymm13, %ymm26
  vpmadd52luq %ymm30, %ymm13, %ymm20
  vpsllq $4, %ymm26, %ymm26
  vpmadd52luq %ymm27, %ymm1, %ymm26
  vpsubq %ymm31, %ymm18, %ymm18
  vpmadd52luq %ymm29, %ymm13, %ymm26
  vmovdqa64 %ymm14, %ymm13
  vpmadd52luq %ymm28, %ymm1, %ymm13
  vmovdqa64 %ymm7, %ymm1
  vpsllq $4, %ymm10, %ymm10
  vpmadd52luq %ymm29, %ymm6, %ymm13
  vpmadd52luq %ymm28, %ymm9, %ymm1
  vpmadd52luq %ymm30, %ymm9, %ymm13
  vpmadd52luq %ymm30, %ymm6, %ymm1
  vpsllq $4, %ymm3, %ymm3
  vpaddq %ymm3, %ymm15, %ymm3
  vpsraq $20, %ymm31, %ymm15
  vpsllq $4, %ymm15, %ymm15
  vpaddq %ymm10, %ymm18, %ymm10
  vmovdqa64 %ymm31, %ymm18
  vpsllq $4, %ymm25, %ymm25
  vpmadd52luq %ymm29, %ymm9, %ymm17
  vpsllq $4, %ymm5, %ymm5
  vpmadd52huq %ymm29, %ymm9, %ymm24
  vpsraq $20, %ymm19, %ymm28
  vpmadd52huq %ymm27, %ymm6, %ymm24
  vmovdqa64 %ymm19, %ymm29
  vpaddq 2528(%r14), %ymm0, %ymm6
  vpaddq %ymm17, %ymm10, %ymm17
  vpsubq %ymm13, %ymm6, %ymm6
  vpsubq %ymm1, %ymm8, %ymm1
  vpsllq $4, %ymm2, %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq %ymm23, %ymm11, %ymm2
  vpaddq %ymm5, %ymm4, %ymm4
  vpaddq %ymm26, %ymm1, %ymm5
  vpsllq $4, %ymm28, %ymm8
  vpsubq %ymm24, %ymm12, %ymm11
  vpmadd52luq %ymm22, %ymm16, %ymm0
  vpaddq %ymm7, %ymm3, %ymm3
  vpaddq 1120(%rax), %ymm2, %ymm2
  vpsllq $4, %ymm11, %ymm11
  vpsllq $4, %ymm12, %ymm12
  vpaddq %ymm11, %ymm6, %ymm6
  vpbroadcastq Lu_constants+248(%rip), %ymm16
  vmovdqa64 %ymm6, %ymm11
  vpaddq %ymm10, %ymm2, %ymm2
  vpmadd52luq %ymm27, %ymm9, %ymm20
  vpaddq %ymm20, %ymm4, %ymm9
  vpsubq %ymm19, %ymm14, %ymm13
  vpaddq %ymm25, %ymm21, %ymm20
  vpaddq %ymm14, %ymm20, %ymm20
  vpsubq %ymm31, %ymm7, %ymm21
  vpsubq %ymm9, %ymm20, %ymm20
  vpsraq $32, %ymm20, %ymm22
  vpsubq %ymm17, %ymm3, %ymm3
  vpmadd52luq %ymm16, %ymm31, %ymm18
  vpsraq $32, %ymm3, %ymm23
  vpmadd52luq %ymm16, %ymm19, %ymm29
  vpmadd52luq 2656(%r14), %ymm27, %ymm11
  vpaddq %ymm15, %ymm4, %ymm4
  vpsubq %ymm5, %ymm2, %ymm2
  vpsraq $32, %ymm2, %ymm16
  vpaddq %ymm21, %ymm23, %ymm19
  vpaddq %ymm18, %ymm8, %ymm8
  vpsrlq $16, %ymm19, %ymm18
  vpaddq %ymm12, %ymm0, %ymm0
  vpaddq %ymm8, %ymm5, %ymm5
  vpaddq %ymm8, %ymm1, %ymm1
  vpsubq %ymm14, %ymm4, %ymm8
  vpaddq %ymm13, %ymm22, %ymm21
  vpaddq %ymm15, %ymm9, %ymm9
  vpaddq %ymm18, %ymm29, %ymm12
  vpaddq %ymm12, %ymm6, %ymm6
  vpsubq %ymm4, %ymm6, %ymm13
  vpaddq %ymm6, %ymm9, %ymm9
  vpshrdq $16, 1440(%rax), %ymm21, %ymm14
  vpsraq $32, %ymm9, %ymm15
  vpaddq %ymm13, %ymm15, %ymm18
  vpshrdq $16, 1312(%rax), %ymm18, %ymm13
  vpsubq %ymm7, %ymm10, %ymm7
  vpaddq %ymm7, %ymm16, %ymm16
  vpaddq %ymm4, %ymm0, %ymm0
  vpsraq $32, %ymm5, %ymm4
  vpsubq %ymm1, %ymm4, %ymm22
  vpaddq %ymm1, %ymm17, %ymm4
  vpsubq %ymm10, %ymm1, %ymm1
  vpsraq $32, %ymm4, %ymm7
  vpaddq %ymm1, %ymm7, %ymm17
  vmovdqu64 Lu_wide+0(%rip), %ymm23
  vpshrdq $16, 1408(%rax), %ymm16, %ymm1
  vpaddq %ymm12, %ymm11, %ymm7
  vpsraq $32, %ymm7, %ymm10
  vpsubq %ymm6, %ymm10, %ymm24
  vpsubq %ymm11, %ymm0, %ymm0
  vpsraq $32, %ymm0, %ymm6
  vpshrdq $16, 1344(%rax), %ymm17, %ymm10
  vpshrdq $16, 1280(%rax), %ymm22, %ymm11
  vpshufb %ymm23, %ymm21, %ymm20{%k2}
  vpshufb %ymm23, %ymm17, %ymm4{%k2}
  vpaddq %ymm8, %ymm6, %ymm17
  vpshrdq $16, 1248(%rax), %ymm24, %ymm6
  vpshrdq $16, 1376(%rax), %ymm17, %ymm8
  vpshufb %ymm23, %ymm19, %ymm3{%k2}
  vpaddq %ymm1, %ymm20, %ymm1
  vpshufb %ymm23, %ymm16, %ymm2{%k2}
  vpshufb %ymm23, %ymm24, %ymm7{%k2}
  vpshufb %ymm23, %ymm22, %ymm5{%k2}
  vpshufb %ymm23, %ymm18, %ymm9{%k2}
  vpaddq %ymm6, %ymm5, %ymm5
  vpshufb %ymm23, %ymm17, %ymm0{%k2}
  vmovdqu %ymm5, 32(%r9)
  vpaddq %ymm14, %ymm3, %ymm3
  vpaddq %ymm13, %ymm4, %ymm4
  vpaddq %ymm8, %ymm2, %ymm2
  vmovdqu %ymm2, 160(%r9)
  vmovdqu %ymm4, 96(%r9)
  vpaddq %ymm10, %ymm0, %ymm0
  vpaddq %ymm11, %ymm9, %ymm2
  vpaddq 1216(%rax), %ymm7, %ymm4
  vmovdqu %ymm1, 192(%r9)
  vmovdqu %ymm3, 224(%r9)
  vmovdqu %ymm0, 128(%r9)
  vmovdqu %ymm2, 64(%r9)
  vmovdqu %ymm4, 0(%r9)
  decl %ecx
  jne Lu_times384plane_loop
Lu_times384plane_done:
  nop
  nop
  nop
  ret
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  int3
  .p2align 4
Lu_times384double:
  jmp Lu_times384double_loop
  .p2align 6, 0xcc
Lu_times384double_loop:
  testl %ebp, %ebp
  je Lu_times384double_free0
  lfence
Lu_times384double_free0:
  vpbroadcastq 168(%r9), %ymm16
  vpbroadcastq 104(%r9), %ymm17
  vpxorq %xmm18, %xmm18, %xmm18
  vmovdqu64 Lu_wide+41888(%rip), %ymm19
  vpbroadcastq 136(%r9), %ymm20
  vpxorq %xmm21, %xmm21, %xmm21
  vpxorq %xmm22, %xmm22, %xmm22
  vpxorq %xmm23, %xmm23, %xmm23
  vpmadd52luq %ymm20, %ymm1, %ymm22
  vpxorq %xmm24, %xmm24, %xmm24
  vpxorq %xmm25, %xmm25, %xmm25
  vpmadd52huq %ymm16, %ymm1, %ymm21
  vpbroadcastq 96(%r9), %ymm26
  vpxorq %xmm27, %xmm27, %xmm27
  vpxorq %xmm28, %xmm28, %xmm28
  vpbroadcastq 64(%r9), %ymm29
  vpmadd52luq %ymm16, %ymm1, %ymm28
  vpmadd52huq %ymm20, %ymm1, %ymm27
  vpxorq %xmm20, %xmm20, %xmm20
  vpmadd52luq %ymm17, %ymm1, %ymm18
  vpxorq %xmm30, %xmm30, %xmm30
  vpmadd52huq %ymm17, %ymm1, %ymm30
  vpxorq %xmm31, %xmm31, %xmm31
  vpbroadcastq 232(%r9), %ymm6
  vpmadd52huq %ymm29, %ymm1, %ymm20
  vpxorq %xmm7, %xmm7, %xmm7
  vpmadd52huq %ymm26, %ymm1, %ymm7
  vmovdqu Lu_wide+41920(%rip), %ymm8
  vpmadd52luq %ymm29, %ymm1, %ymm19
  vpbroadcastq 200(%r9), %ymm9
  vpxorq %xmm10, %xmm10, %xmm10
  vpmadd52huq %ymm9, %ymm3, %ymm24
  vpmadd52luq %ymm29, %ymm0, %ymm8
  vpxorq %xmm11, %xmm11, %xmm11
  vpxorq %xmm12, %xmm12, %xmm12
  vpmadd52luq %ymm26, %ymm0, %ymm19
  vpbroadcastq 224(%r9), %ymm13
  vpmadd52huq %ymm29, %ymm0, %ymm11
  vpxorq %xmm29, %xmm29, %xmm29
  vpbroadcastq 72(%r9), %ymm14
  vpmadd52luq %ymm26, %ymm1, %ymm31
  vpmadd52huq %ymm6, %ymm3, %ymm29
  vpmadd52luq %ymm14, %ymm1, %ymm25
  vpmadd52luq %ymm6, %ymm3, %ymm12
  vmovdqu64 %ymm27, 2496(%r14)
  vmovdqu64 %ymm28, 2464(%r14)
  vmovdqu64 %ymm21, 2432(%r14)
  vpmadd52luq %ymm9, %ymm3, %ymm10
  vpxorq %xmm21, %xmm21, %xmm21
  vpmadd52huq %ymm13, %ymm3, %ymm21
  vmovdqu64 Lu_wide+41952(%rip), %ymm27
  vmovdqu %ymm11, 2528(%r14)
  vpxorq %xmm28, %xmm28, %xmm28
  vpbroadcastq 192(%r9), %ymm11
  vpmadd52luq %ymm11, %ymm3, %ymm27
  vpmadd52luq %ymm13, %ymm3, %ymm28
  vpxorq %xmm15, %xmm15, %xmm15
  vpmadd52huq %ymm11, %ymm3, %ymm15
  vmovdqu %ymm8, 2560(%r14)
  vmovdqu Lu_wide+41984(%rip), %ymm3
  vpmadd52luq %ymm11, %ymm2, %ymm3
  vpmadd52huq %ymm6, %ymm2, %ymm24
  vpxorq %xmm8, %xmm8, %xmm8
  vpmadd52huq %ymm11, %ymm2, %ymm8
  vpxorq %xmm11, %xmm11, %xmm11
  vpmadd52luq %ymm16, %ymm0, %ymm22
  vpbroadcastq 248(%r9), %ymm16
  vpmadd52huq %ymm26, %ymm0, %ymm20
  vpmadd52luq %ymm14, %ymm0, %ymm31
  vpmadd52huq %ymm16, %ymm5, %ymm29
  vpmadd52huq %ymm17, %ymm0, %ymm23
  vpermq $56, %ymm1, %ymm11{%k5}
  vpmadd52luq %ymm17, %ymm0, %ymm25
  vmovdqu64 %ymm22, 2592(%r14)
  vpmadd52huq %ymm14, %ymm1, %ymm23
  vpxorq %xmm17, %xmm17, %xmm17
  vpmadd52luq %ymm16, %ymm5, %ymm12
  vpmadd52luq %ymm13, %ymm2, %ymm27
  vpermq $78, %ymm0, %ymm22
  vpmadd52huq %ymm9, %ymm2, %ymm21
  vpmadd52huq %ymm14, %ymm0, %ymm7
  vpmadd52luq %ymm6, %ymm2, %ymm10
  vpmadd52luq %ymm9, %ymm2, %ymm28
  vmovdqa64 %ymm11, %ymm26
  vmovdqu Lu_wide+0(%rip), %ymm6
  vpermq $78, %ymm1, %ymm9
  vpsubq %ymm9, %ymm11, %ymm26{%k4}
  vpshufb %ymm6, %ymm26, %ymm14
  vpaddq %ymm11, %ymm9, %ymm9
  vpaddq %ymm14, %ymm9, %ymm9
  vpmadd52huq %ymm13, %ymm2, %ymm15
  vpermq $56, %ymm0, %ymm17{%k5}
  vpbroadcastq 208(%r9), %ymm2
  vmovdqa64 %ymm17, %ymm11
  vpsubq %ymm22, %ymm17, %ymm11{%k4}
  vpsraq $16, %ymm11, %ymm13
  vpbroadcastq 120(%r9), %ymm14
  vpaddq %ymm13, %ymm9, %ymm9
  vpsraq $16, %ymm26, %ymm26
  vpmadd52luq %ymm14, %ymm9, %ymm18
  vpmadd52huq %ymm2, %ymm5, %ymm15
  vpmadd52luq %ymm2, %ymm4, %ymm3
  vpmadd52huq %ymm14, %ymm9, %ymm30
  vpmadd52huq %ymm2, %ymm4, %ymm8
  vpbroadcastq 88(%r9), %ymm13
  vpmadd52luq %ymm13, %ymm9, %ymm25
  vpmadd52luq %ymm2, %ymm5, %ymm27
  vpbroadcastq 112(%r9), %ymm2
  vpmadd52huq %ymm13, %ymm9, %ymm23
  vpaddq %ymm17, %ymm22, %ymm17
  vpxorq %xmm22, %xmm22, %xmm22
  valignq $3, %ymm22, %ymm26, %ymm22
  vpbroadcastq 80(%r9), %ymm26
  vpmadd52huq %ymm2, %ymm9, %ymm7
  vpmadd52luq %ymm2, %ymm9, %ymm31
  vpshufb %ymm6, %ymm11, %ymm6
  vpbroadcastq 216(%r9), %ymm11
  vpmadd52huq %ymm11, %ymm5, %ymm24
  vpmadd52luq %ymm11, %ymm5, %ymm10
  vpaddq %ymm6, %ymm17, %ymm6
  vpbroadcastq 240(%r9), %ymm17
  vpmadd52huq %ymm17, %ymm5, %ymm21
  vpmadd52luq %ymm17, %ymm5, %ymm28
  vpmadd52luq %ymm26, %ymm9, %ymm19
  vpmadd52huq %ymm26, %ymm9, %ymm20
  vpaddq %ymm22, %ymm6, %ymm22
  vpbroadcastq 296(%r9), %ymm5
  vpmadd52huq %ymm5, %ymm1, %ymm29
  vmovdqu 2560(%r14), %ymm6
  vpmadd52luq %ymm5, %ymm1, %ymm12
  vpmadd52luq %ymm26, %ymm22, %ymm6
  vmovdqu %ymm6, 2560(%r14)
  vmovdqu 2528(%r14), %ymm6
  vpmadd52huq %ymm26, %ymm22, %ymm6
  vpmadd52luq %ymm14, %ymm22, %ymm25
  vpbroadcastq 256(%r9), %ymm26
  vpsllq $4, %ymm30, %ymm30
  vpmadd52huq %ymm13, %ymm22, %ymm7
  vpmadd52huq %ymm14, %ymm22, %ymm23
  vpmadd52luq %ymm2, %ymm22, %ymm19
  vpmadd52luq %ymm13, %ymm22, %ymm31
  vpmadd52huq %ymm2, %ymm22, %ymm20
  vpsllq $4, %ymm6, %ymm2
  vpmadd52huq %ymm26, %ymm0, %ymm8
  vpmadd52luq %ymm17, %ymm4, %ymm27
  vpmadd52luq %ymm26, %ymm0, %ymm3
  vpmadd52luq %ymm16, %ymm4, %ymm10
  vpermq $78, %ymm30, %ymm6
  vpsllq $4, %ymm7, %ymm7
  vpaddq %ymm2, %ymm19, %ymm2
  vpmadd52luq %ymm11, %ymm4, %ymm28
  vpbroadcastq 264(%r9), %ymm19
  vpmadd52luq %ymm19, %ymm1, %ymm10
  vpmadd52huq %ymm16, %ymm4, %ymm24
  vpmadd52huq %ymm17, %ymm4, %ymm15
  vpmadd52huq %ymm11, %ymm4, %ymm21
  vpbroadcastq 288(%r9), %ymm16
  vpmadd52huq %ymm26, %ymm1, %ymm15
  vpaddq %ymm6, %ymm2, %ymm2
  vpmadd52huq %ymm19, %ymm1, %ymm24
  vpmadd52luq %ymm26, %ymm1, %ymm27
  vpmadd52huq %ymm16, %ymm1, %ymm21
  vpsllq $4, %ymm20, %ymm4
  vmovdqu64 Lu_wide+42016(%rip), %ymm17
  vpsubq %ymm6, %ymm17, %ymm17{%k4}
  vpaddq %ymm7, %ymm25, %ymm6
  vpermq $147, %ymm6, %ymm6
  vpsllq $4, %ymm23, %ymm7
  vpaddq %ymm6, %ymm2, %ymm2
  vpsraq $48, %ymm2, %ymm11
  vpmadd52luq %ymm16, %ymm1, %ymm28
  vpaddq %ymm7, %ymm18, %ymm7
  vpaddq %ymm4, %ymm31, %ymm4
  vpmadd52huq %ymm5, %ymm0, %ymm24
  vpmadd52huq %ymm16, %ymm0, %ymm15
  vpermq $147, %ymm4, %ymm18
  vpmadd52luq %ymm5, %ymm0, %ymm10
  vpmadd52luq %ymm16, %ymm0, %ymm27
  vpermq $78, %ymm7, %ymm4
  vpmadd52luq %ymm19, %ymm0, %ymm28
  vpmadd52huq %ymm19, %ymm0, %ymm21
  vpbroadcastq 272(%r9), %ymm16
  vpsubq %ymm6, %ymm17, %ymm17{%k3}
  vpbroadcastq 304(%r9), %ymm19
  vpmadd52luq %ymm19, %ymm9, %ymm28
  vpmadd52huq %ymm16, %ymm9, %ymm15
  vpmadd52huq %ymm19, %ymm9, %ymm21
  vpmadd52huq %ymm16, %ymm22, %ymm8
  vpbroadcastq Lu_constants+1592(%rip), %ymm5
  vpmadd52luq %ymm16, %ymm9, %ymm27
  vpermq $147, %ymm11, %ymm6
  vpaddq %ymm6, %ymm18, %ymm18{%k3}
  vmovdqu64 Lu_wide+42048(%rip), %ymm20
  valignq $3, %ymm5, %ymm17, %ymm5
  vpbroadcastq 312(%r9), %ymm23
  vpmadd52luq %ymm23, %ymm9, %ymm12
  vpsubq %ymm4, %ymm20, %ymm20{%k4}
  vpbroadcastq Lu_constants+1600(%rip), %ymm6
  vpmadd52huq %ymm23, %ymm9, %ymm29
  vpsubq %ymm5, %ymm2, %ymm2
  vpsubq %ymm18, %ymm20, %ymm20{%k3}
  vpsllq $4, %ymm29, %ymm7
  vpmadd52huq %ymm23, %ymm22, %ymm24
  vpaddq 2560(%r14), %ymm4, %ymm4
  vpsraq $32, %ymm2, %ymm11
  valignq $3, %ymm6, %ymm20, %ymm6
  vpsubq %ymm6, %ymm20, %ymm13
  vpaddq %ymm18, %ymm4, %ymm4
  vpsubq %ymm5, %ymm17, %ymm5
  vpbroadcastq 280(%r9), %ymm17
  vpmadd52huq %ymm17, %ymm22, %ymm21
  vpmadd52huq %ymm19, %ymm22, %ymm15
  vpmadd52huq %ymm17, %ymm9, %ymm24
  vpermq $78, %ymm7, %ymm7
  vpbroadcastq Lu_constants+1544(%rip), %ymm18
  vpmadd52luq %ymm17, %ymm9, %ymm10
  vpsubq %ymm6, %ymm4, %ymm4
  vpaddq %ymm5, %ymm11, %ymm5
  vpsraq $32, %ymm4, %ymm6
  vpaddq %ymm13, %ymm6, %ymm6
  vpsrlq $16, %ymm5, %ymm11
  vpsllq $4, %ymm24, %ymm13
  vpmadd52luq %ymm17, %ymm22, %ymm28
  vmovdqu64 2496(%r14), %ymm17
  valignq $3, %ymm18, %ymm11, %ymm11
  vpmadd52luq %ymm19, %ymm22, %ymm27
  vpmadd52huq 168(%r9){1to4}, %ymm0, %ymm17
  vpmadd52luq %ymm23, %ymm22, %ymm10
  vmovdqu64 Lu_wide+0(%rip), %ymm19
  vpsllq $4, %ymm8, %ymm8
  vpshufb %ymm19, %ymm5, %ymm2{%k2}
  vpaddq %ymm13, %ymm12, %ymm5
  vpshufb %ymm19, %ymm6, %ymm4{%k2}
  vpsllq $4, %ymm21, %ymm12
  vpsllq $4, %ymm15, %ymm13
  vpsrlq $16, %ymm6, %ymm6
  vpaddq %ymm8, %ymm27, %ymm8
  vpaddq %ymm12, %ymm10, %ymm10
  vpermq $78, %ymm5, %ymm5
  vmovdqu64 Lu_wide+42080(%rip), %ymm20
  vpmadd52luq %ymm16, %ymm22, %ymm3
  vpaddq %ymm13, %ymm28, %ymm12
  vpsubq %ymm7, %ymm20, %ymm20{%k4}
  vpxorq %xmm16, %xmm16, %xmm16
  vpaddq %ymm6, %ymm2, %ymm21
  vpermq $147, %ymm12, %ymm23
  vpxorq %xmm24, %xmm24, %xmm24
  vpermq $147, %ymm10, %ymm2
  vmovdqu64 Lu_wide+42144(%rip), %ymm25
  vpaddq %ymm7, %ymm8, %ymm6
  vpaddq %ymm11, %ymm4, %ymm26
  vpbroadcastq 8(%r9), %ymm27
  vpxorq %xmm28, %xmm28, %xmm28
  vpmadd52luq %ymm27, %ymm21, %ymm16
  vpxorq %xmm29, %xmm29, %xmm29
  vpbroadcastq 40(%r9), %ymm30
  vmovdqu64 Lu_wide+42112(%rip), %ymm31
  vpxorq %xmm4, %xmm4, %xmm4
  vpxorq %xmm7, %xmm7, %xmm7
  vpaddq %ymm2, %ymm6, %ymm6
  vpermq $78, %ymm21, %ymm8
  vpermq $56, %ymm21, %ymm28{%k5}
  vpbroadcastq 32(%r9), %ymm10
  vpmadd52huq %ymm10, %ymm21, %ymm7
  vpbroadcastq 0(%r9), %ymm11
  vpxorq %xmm12, %xmm12, %xmm12
  vpxorq %xmm13, %xmm13, %xmm13
  vpmadd52luq %ymm10, %ymm21, %ymm24
  vpermq $78, %ymm26, %ymm14
  vpermq $56, %ymm26, %ymm29{%k5}
  vpmadd52luq %ymm30, %ymm21, %ymm12
  vpmadd52luq %ymm11, %ymm21, %ymm31
  vpmadd52huq %ymm30, %ymm21, %ymm4
  vpmadd52huq %ymm11, %ymm21, %ymm13
  vpaddq %ymm5, %ymm3, %ymm3
  vpsubq %ymm2, %ymm20, %ymm20{%k3}
  vpsraq $48, %ymm6, %ymm2
  vpermq $147, %ymm2, %ymm2
  vmovdqa64 %ymm28, %ymm15
  vpsubq %ymm8, %ymm28, %ymm15{%k4}
  vpsubq %ymm5, %ymm25, %ymm25{%k4}
  vpmadd52luq %ymm27, %ymm26, %ymm24
  vpaddq %ymm29, %ymm14, %ymm5
  vpsubq %ymm14, %ymm29, %ymm29{%k4}
  vpmadd52huq %ymm27, %ymm26, %ymm7
  valignq $3, Lu_constants+1608(%rip){1to4}, %ymm20, %ymm14
  vpmadd52huq %ymm10, %ymm26, %ymm13
  vpaddq %ymm28, %ymm8, %ymm8
  vpmadd52luq %ymm10, %ymm26, %ymm31
  vpxorq %xmm28, %xmm28, %xmm28
  vpmadd52huq %ymm30, %ymm26, %ymm28
  vpshufb %ymm19, %ymm15, %ymm10
  vpaddq %ymm10, %ymm8, %ymm8
  vpmadd52luq %ymm30, %ymm26, %ymm16
  vpsraq $16, %ymm15, %ymm30
  vpmadd52huq %ymm27, %ymm21, %ymm28
  vpbroadcastq 160(%r9), %ymm27
  vpsraq $16, %ymm29, %ymm10
  vpaddq %ymm10, %ymm8, %ymm8
  vpxorq %xmm10, %xmm10, %xmm10
  vpmadd52luq %ymm27, %ymm1, %ymm10
  vpxorq %xmm15, %xmm15, %xmm15
  vpsubq %ymm14, %ymm6, %ymm6
  vpaddq %ymm2, %ymm23, %ymm23{%k3}
  vpsubq %ymm23, %ymm25, %ymm25{%k3}
  vpshufb %ymm19, %ymm29, %ymm2
  vpaddq %ymm2, %ymm5, %ymm2
  valignq $3, %ymm15, %ymm30, %ymm5
  vpbroadcastq 24(%r9), %ymm29
  vpsraq $32, %ymm6, %ymm15
  vpsubq %ymm14, %ymm20, %ymm14
  vpbroadcastq 56(%r9), %ymm20
  vpmadd52huq %ymm29, %ymm8, %ymm28
  vpmadd52luq %ymm20, %ymm8, %ymm12
  vpmadd52luq %ymm29, %ymm8, %ymm16
  valignq $3, Lu_constants+1616(%rip){1to4}, %ymm25, %ymm30
  vpaddq %ymm23, %ymm3, %ymm3
  vpaddq %ymm5, %ymm2, %ymm23
  vpmadd52huq %ymm20, %ymm8, %ymm4
  vpsubq %ymm30, %ymm25, %ymm2
  vpbroadcastq 48(%r9), %ymm25
  vpmadd52huq %ymm25, %ymm8, %ymm7
  vpxorq %xmm5, %xmm5, %xmm5
  vpsubq %ymm30, %ymm3, %ymm3
  vpaddq %ymm14, %ymm15, %ymm14
  vpbroadcastq 16(%r9), %ymm30
  vpsraq $32, %ymm3, %ymm15
  vpaddq %ymm2, %ymm15, %ymm2
  vpsrlq $16, %ymm2, %ymm15
  vpshufb %ymm19, %ymm14, %ymm6{%k2}
  vpaddq %ymm15, %ymm6, %ymm6
  vmovdqu %ymm6, 288(%r9)
  vpmadd52luq %ymm30, %ymm8, %ymm31
  vpmadd52huq %ymm27, %ymm1, %ymm5
  vpmadd52huq %ymm20, %ymm23, %ymm28
  vmovdqu Lu_wide+41888(%rip), %ymm15
  vpmadd52luq %ymm20, %ymm23, %ymm16
  vpbroadcastq 128(%r9), %ymm20
  vmovdqu64 %ymm21, 2496(%r14)
  vpxorq %xmm21, %xmm21, %xmm21
  vpmadd52luq %ymm20, %ymm1, %ymm15
  vpmadd52huq %ymm20, %ymm1, %ymm21
  vpmadd52huq %ymm29, %ymm23, %ymm7
  vpsllq $4, %ymm7, %ymm1
  vpmadd52luq %ymm25, %ymm23, %ymm31
  vpshufb %ymm19, %ymm2, %ymm3{%k2}
  vpsrlq $16, %ymm14, %ymm2
  vpmadd52huq %ymm25, %ymm23, %ymm13
  vpxorq %xmm20, %xmm20, %xmm20
  vpmadd52luq %ymm25, %ymm8, %ymm24
  vpbroadcastq 136(%r9), %ymm25
  vpmadd52huq %ymm11, %ymm26, %ymm20
  vpmadd52huq %ymm30, %ymm23, %ymm20
  vpaddq %ymm1, %ymm16, %ymm1
  vpmadd52luq %ymm29, %ymm23, %ymm24
  vpermq $147, %ymm1, %ymm1
  vmovdqu Lu_wide+42176(%rip), %ymm7
  vpmadd52luq %ymm25, %ymm0, %ymm10
  vpermq $78, %ymm6, %ymm14
  valignq $3, %ymm18, %ymm2, %ymm2
  vpsllq $4, %ymm20, %ymm16
  vpaddq %ymm16, %ymm31, %ymm16
  vpaddq %ymm2, %ymm3, %ymm20
  vpsllq $4, %ymm4, %ymm2
  vpsllq $4, %ymm28, %ymm3
  vpmadd52luq %ymm11, %ymm26, %ymm7
  vpmadd52huq %ymm27, %ymm0, %ymm21
  vpxorq %xmm28, %xmm28, %xmm28
  vpermq $78, %ymm2, %ymm2
  vpaddq %ymm2, %ymm16, %ymm4
  vpermq $56, %ymm6, %ymm28{%k5}
  vpbroadcastq 152(%r9), %ymm16
  vpaddq %ymm1, %ymm4, %ymm4
  vpsraq $48, %ymm4, %ymm11
  vpmadd52luq %ymm27, %ymm0, %ymm15
  vpbroadcastq 184(%r9), %ymm27
  vpaddq %ymm3, %ymm12, %ymm3
  vpmadd52huq %ymm25, %ymm0, %ymm5
  vpermq $78, %ymm3, %ymm3
  vpmadd52huq %ymm16, %ymm9, %ymm17
  vmovdqu64 Lu_wide+42208(%rip), %ymm25
  vpsubq %ymm2, %ymm25, %ymm25{%k4}
  vmovdqu 2464(%r14), %ymm2
  vmovdqu64 %ymm20, 256(%r9)
  vpsubq %ymm1, %ymm25, %ymm25{%k3}
  valignq $3, Lu_constants+1624(%rip){1to4}, %ymm25, %ymm1
  vpmadd52luq %ymm27, %ymm9, %ymm2
  vpmadd52huq %ymm30, %ymm8, %ymm13
  vpxorq %xmm29, %xmm29, %xmm29
  vmovdqu 2592(%r14), %ymm12
  vpermq $147, %ymm11, %ymm11
  vmovdqu64 2432(%r14), %ymm31
  vpsllq $4, %ymm13, %ymm13
  vpmadd52luq %ymm16, %ymm9, %ymm12
  vpmadd52luq %ymm30, %ymm23, %ymm7
  vpaddq %ymm13, %ymm24, %ymm13
  vpermq $56, %ymm20, %ymm29{%k5}
  vpmadd52huq %ymm27, %ymm9, %ymm31
  vpbroadcastq 144(%r9), %ymm24
  vmovdqu %ymm2, 2592(%r14)
  vpmadd52huq %ymm24, %ymm9, %ymm21
  vpermq $147, %ymm13, %ymm30
  vpmadd52luq %ymm27, %ymm22, %ymm12
  vpbroadcastq 176(%r9), %ymm2
  vpmadd52huq %ymm2, %ymm9, %ymm5
  vmovdqu Lu_wide+42240(%rip), %ymm13
  vpmadd52luq %ymm2, %ymm9, %ymm10
  vpmadd52luq %ymm24, %ymm9, %ymm15
  vmovdqu %ymm12, 2432(%r14)
  vpermq $78, %ymm20, %ymm9
  vpaddq %ymm11, %ymm30, %ymm30{%k3}
  vmovdqu64 %ymm31, 2464(%r14)
  vpbroadcastq 264(%r9), %ymm31
  vpxorq %xmm11, %xmm11, %xmm11
  vpxorq %xmm12, %xmm12, %xmm12
  vpmadd52huq %ymm27, %ymm22, %ymm17
  vpaddq %ymm3, %ymm7, %ymm7
  vpaddq %ymm30, %ymm7, %ymm7
  vmovdqa64 %ymm28, %ymm27
  vpmadd52huq %ymm31, %ymm6, %ymm12
  vpmadd52luq %ymm31, %ymm6, %ymm11
  vpmadd52luq %ymm16, %ymm22, %ymm10
  vpsubq %ymm3, %ymm13, %ymm13{%k4}
  vpsubq %ymm30, %ymm13, %ymm13{%k3}
  valignq $3, Lu_constants+1632(%rip){1to4}, %ymm13, %ymm3
  vpaddq %ymm28, %ymm14, %ymm30
  vpsubq %ymm14, %ymm28, %ymm27{%k4}
  vmovdqa64 %ymm29, %ymm28
  vpmadd52huq %ymm16, %ymm22, %ymm5
  vpxorq %xmm16, %xmm16, %xmm16
  vpsubq %ymm9, %ymm29, %ymm28{%k4}
  vpshufb %ymm19, %ymm27, %ymm14
  vpaddq %ymm29, %ymm9, %ymm9
  vpsraq $16, %ymm28, %ymm29
  vpaddq %ymm14, %ymm30, %ymm14
  vpbroadcastq 296(%r9), %ymm30
  vpsubq %ymm1, %ymm4, %ymm4
  vpsubq %ymm1, %ymm25, %ymm1
  vpmadd52luq %ymm30, %ymm6, %ymm16
  vpsubq %ymm3, %ymm13, %ymm13
  vpsubq %ymm3, %ymm7, %ymm3
  vpaddq %ymm29, %ymm14, %ymm25
  vpxorq %xmm29, %xmm29, %xmm29
  vpsraq $32, %ymm4, %ymm7
  vpmadd52huq %ymm30, %ymm20, %ymm12
  vpsraq $32, %ymm3, %ymm14
  vpaddq %ymm13, %ymm14, %ymm13
  vpmadd52luq %ymm30, %ymm20, %ymm11
  vpxorq %xmm14, %xmm14, %xmm14
  vpmadd52huq %ymm30, %ymm6, %ymm14
  vpaddq %ymm1, %ymm7, %ymm1
  vpshufb %ymm19, %ymm1, %ymm4{%k2}
  vpshufb %ymm19, %ymm13, %ymm3{%k2}
  vpbroadcastq 288(%r9), %ymm30
  vpmadd52luq %ymm30, %ymm6, %ymm29
  vpsrlq $16, %ymm13, %ymm7
  vpxorq %xmm13, %xmm13, %xmm13
  vpsrlq $16, %ymm1, %ymm1
  vpaddq %ymm7, %ymm4, %ymm4
  valignq $3, %ymm18, %ymm1, %ymm1
  vpshufb %ymm19, %ymm28, %ymm7
  vpsraq $16, %ymm27, %ymm27
  vpbroadcastq 280(%r9), %ymm28
  valignq $3, %ymm13, %ymm27, %ymm13
  vpmadd52luq %ymm28, %ymm25, %ymm11
  vpbroadcastq Lu_constants+336(%rip), %ymm27
  vpaddq %ymm7, %ymm9, %ymm7
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52huq %ymm30, %ymm6, %ymm9
  vpmadd52luq %ymm31, %ymm20, %ymm29
  vpmadd52huq %ymm28, %ymm25, %ymm12
  vpaddq %ymm13, %ymm7, %ymm7
  vpmadd52huq %ymm31, %ymm20, %ymm9
  vpaddq %ymm4, %ymm4, %ymm13
  vpsubq %ymm4, %ymm27, %ymm31
  vmovdqu %ymm4, 2560(%r14)
  vpaddq %ymm1, %ymm3, %ymm1
  vpsubq %ymm13, %ymm31, %ymm3
  vpbroadcastq 312(%r9), %ymm31
  vpmadd52luq %ymm31, %ymm7, %ymm11
  vpmadd52huq %ymm31, %ymm25, %ymm14
  vmovdqu64 %ymm26, 320(%r9)
  vpmadd52luq %ymm31, %ymm25, %ymm16
  vpbroadcastq 256(%r9), %ymm4
  vpaddq Lu_wide+42272(%rip), %ymm3, %ymm3
  vpxorq %xmm13, %xmm13, %xmm13
  vpmadd52huq %ymm4, %ymm6, %ymm13
  vmovdqu %ymm10, 2528(%r14)
  vpmadd52luq %ymm28, %ymm7, %ymm29
  vpmadd52huq %ymm31, %ymm7, %ymm12
  vpmadd52luq %ymm4, %ymm6, %ymm3
  vpbroadcastq 304(%r9), %ymm31
  vpmadd52huq %ymm30, %ymm20, %ymm13
  vpbroadcastq 272(%r9), %ymm10
  vpmadd52huq %ymm28, %ymm7, %ymm9
  vpmadd52huq %ymm31, %ymm25, %ymm9
  vpxorq %xmm28, %xmm28, %xmm28
  vpmadd52luq %ymm31, %ymm25, %ymm29
  vpmadd52luq %ymm31, %ymm7, %ymm3
  vpmadd52luq %ymm30, %ymm20, %ymm3
  vpmadd52huq %ymm4, %ymm20, %ymm28
  vmovdqu64 2496(%r14), %ymm30
  vpmadd52huq %ymm2, %ymm22, %ymm21
  vpmadd52luq %ymm10, %ymm25, %ymm3
  vpmadd52huq %ymm10, %ymm7, %ymm28
  vpmadd52huq %ymm31, %ymm7, %ymm13
  vpmadd52huq %ymm10, %ymm25, %ymm13
  vpsllq $4, %ymm14, %ymm14
  vpsubq %ymm1, %ymm27, %ymm25
  vpmadd52luq %ymm2, %ymm22, %ymm15
  vmovdqu64 %ymm30, 352(%r9)
  vpsllq $4, %ymm28, %ymm2
  vpaddq %ymm1, %ymm1, %ymm27
  vpxorq %xmm28, %xmm28, %xmm28
  vpermq $78, %ymm14, %ymm14
  vpsubq %ymm27, %ymm25, %ymm25
  vpbroadcastq 328(%r9), %ymm27
  vpmadd52huq %ymm27, %ymm30, %ymm28
  vpaddq Lu_wide+42304(%rip), %ymm25, %ymm25
  vpmadd52luq %ymm4, %ymm20, %ymm25
  vpxorq %xmm31, %xmm31, %xmm31
  vpsllq $4, %ymm9, %ymm4
  vpaddq %ymm2, %ymm3, %ymm2
  vpxorq %xmm3, %xmm3, %xmm3
  vpaddq %ymm4, %ymm11, %ymm4
  vpsllq $4, %ymm12, %ymm9
  vpsllq $4, %ymm13, %ymm11
  vpxorq %xmm12, %xmm12, %xmm12
  vpmadd52luq %ymm27, %ymm30, %ymm12
  vpbroadcastq 360(%r9), %ymm13
  vpmadd52luq %ymm13, %ymm30, %ymm3
  vpaddq %ymm14, %ymm2, %ymm2
  vpmadd52huq %ymm13, %ymm30, %ymm31
  vpmadd52huq %ymm13, %ymm26, %ymm28
  vpermq $147, %ymm4, %ymm4
  vpmadd52luq %ymm10, %ymm7, %ymm25
  vmovdqu Lu_wide+42336(%rip), %ymm7
  vpaddq %ymm11, %ymm29, %ymm10
  vpmadd52luq %ymm13, %ymm26, %ymm12
  vpermq $147, %ymm10, %ymm29
  vpaddq %ymm9, %ymm16, %ymm9
  vpermq $78, %ymm9, %ymm9
  vpsubq %ymm14, %ymm7, %ymm7{%k4}
  vpsubq %ymm4, %ymm7, %ymm7{%k3}
  vpbroadcastq 320(%r9), %ymm16
  vpxorq %xmm10, %xmm10, %xmm10
  vpaddq %ymm4, %ymm2, %ymm2
  vpsraq $48, %ymm2, %ymm4
  vmovdqu Lu_wide+42400(%rip), %ymm11
  vpermq $147, %ymm4, %ymm4
  vpxorq %xmm13, %xmm13, %xmm13
  vmovdqu Lu_wide+42368(%rip), %ymm14
  vpmadd52huq %ymm16, %ymm30, %ymm10
  vmovdqu %ymm1, 2624(%r14)
  vpsubq %ymm9, %ymm11, %ymm11{%k4}
  vpxorq %xmm1, %xmm1, %xmm1
  vpaddq %ymm4, %ymm29, %ymm29{%k3}
  vpaddq %ymm20, %ymm20, %ymm4
  vpsubq %ymm29, %ymm11, %ymm11{%k3}
  valignq $3, Lu_constants+1640(%rip){1to4}, %ymm7, %ymm20
  vpmadd52luq %ymm16, %ymm30, %ymm14
  vpaddq %ymm9, %ymm25, %ymm9
  vpaddq %ymm29, %ymm9, %ymm9
  vmovdqu %ymm4, 384(%r9)
  vpsubq %ymm20, %ymm2, %ymm2
  vpmadd52luq %ymm27, %ymm26, %ymm1
  vpsubq %ymm20, %ymm7, %ymm4
  vpsraq $32, %ymm2, %ymm7
  vpaddq %ymm4, %ymm7, %ymm4
  vpmadd52huq %ymm27, %ymm26, %ymm13
  vpbroadcastq 344(%r9), %ymm20
  valignq $3, Lu_constants+1648(%rip){1to4}, %ymm11, %ymm7
  vpbroadcastq 336(%r9), %ymm25
  vpmadd52luq %ymm20, %ymm8, %ymm12
  vpsrlq $16, %ymm4, %ymm27
  vpsubq %ymm7, %ymm9, %ymm9
  vpsraq $32, %ymm9, %ymm29
  vpsubq %ymm7, %ymm11, %ymm7
  vpaddq %ymm7, %ymm29, %ymm7
  vpaddq %ymm6, %ymm6, %ymm6
  vmovdqu %ymm6, 416(%r9)
  vpshufb %ymm19, %ymm4, %ymm2{%k2}
  vpmadd52luq %ymm25, %ymm8, %ymm14
  vpbroadcastq 376(%r9), %ymm29
  vpmadd52luq %ymm29, %ymm8, %ymm3
  vpmadd52huq %ymm20, %ymm8, %ymm28
  vpmadd52luq %ymm29, %ymm23, %ymm12
  vpsrlq $16, %ymm7, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpxorq %xmm4, %xmm4, %xmm4
  vpmadd52huq %ymm25, %ymm8, %ymm10
  valignq $3, %ymm18, %ymm27, %ymm6
  vpshufb %ymm19, %ymm7, %ymm9{%k2}
  vpbroadcastq 352(%r9), %ymm27
  vpmadd52huq %ymm27, %ymm30, %ymm13
  vpermq $56, %ymm2, %ymm4{%k5}
  vpermq $78, %ymm2, %ymm7
  vpbroadcastq 368(%r9), %ymm11
  vpmadd52luq %ymm11, %ymm8, %ymm1
  vpmadd52huq %ymm29, %ymm23, %ymm28
  vpaddq %ymm6, %ymm9, %ymm6
  vpmadd52luq %ymm27, %ymm26, %ymm14
  vpmadd52huq %ymm27, %ymm26, %ymm10
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52huq %ymm11, %ymm8, %ymm13
  vpmadd52luq %ymm11, %ymm23, %ymm14
  vpmadd52huq %ymm29, %ymm8, %ymm31
  vpxorq %xmm29, %xmm29, %xmm29
  vpmadd52luq %ymm27, %ymm30, %ymm1
  vpmadd52huq %ymm11, %ymm23, %ymm10
  vpbroadcastq 392(%r9), %ymm27
  vpxorq %xmm30, %xmm30, %xmm30
  vpermq $56, %ymm6, %ymm30{%k5}
  vpmadd52huq %ymm16, %ymm26, %ymm29
  vmovdqu Lu_wide+42432(%rip), %ymm8
  vpmadd52luq %ymm27, %ymm2, %ymm12
  vpmadd52luq %ymm20, %ymm23, %ymm1
  vpmadd52luq %ymm16, %ymm26, %ymm8
  vpmadd52huq %ymm20, %ymm23, %ymm13
  vpbroadcastq 384(%r9), %ymm16
  vpermq $78, %ymm6, %ymm11
  vpaddq %ymm30, %ymm11, %ymm20
  vpsubq %ymm11, %ymm30, %ymm30{%k4}
  vpmadd52luq %ymm16, %ymm2, %ymm14
  vpsraq $16, %ymm30, %ymm11
  vpaddq %ymm4, %ymm7, %ymm26
  vpsubq %ymm7, %ymm4, %ymm4{%k4}
  vpshufb %ymm19, %ymm4, %ymm7
  vpaddq %ymm7, %ymm26, %ymm7
  vpsraq $16, %ymm4, %ymm26
  valignq $3, %ymm9, %ymm26, %ymm4
  vpbroadcastq 424(%r9), %ymm26
  vpaddq %ymm11, %ymm7, %ymm7
  vpbroadcastq 416(%r9), %ymm9
  vpmadd52huq %ymm9, %ymm2, %ymm13
  vpmadd52huq %ymm26, %ymm2, %ymm31
  vpmadd52huq %ymm16, %ymm2, %ymm10
  vpmadd52luq %ymm9, %ymm6, %ymm14
  vpmadd52huq %ymm27, %ymm6, %ymm13
  vpmadd52huq %ymm27, %ymm2, %ymm28
  vpmadd52huq %ymm26, %ymm6, %ymm28
  vpmadd52luq %ymm9, %ymm2, %ymm1
  vpmadd52luq %ymm26, %ymm6, %ymm12
  vpxorq %xmm11, %xmm11, %xmm11
  vpsllq $4, %ymm21, %ymm21
  vpmadd52luq %ymm26, %ymm2, %ymm3
  vpbroadcastq 128(%r9), %ymm26
  vpmadd52huq %ymm9, %ymm6, %ymm10
  vpmadd52huq %ymm26, %ymm0, %ymm11
  vpsllq $4, 2464(%r14), %ymm9
  vpmadd52huq %ymm24, %ymm22, %ymm11
  vpmadd52huq %ymm25, %ymm23, %ymm29
  vpsllq $4, %ymm5, %ymm5
  vpermq $78, %ymm9, %ymm9
  vpshufb %ymm19, %ymm30, %ymm30
  vpmadd52luq %ymm27, %ymm6, %ymm1
  vpsllq $4, %ymm11, %ymm11
  vpbroadcastq 432(%r9), %ymm27
  vpmadd52huq %ymm27, %ymm7, %ymm13
  vpaddq %ymm30, %ymm20, %ymm20
  vpsllq $4, %ymm17, %ymm17
  vpbroadcastq 408(%r9), %ymm30
  vpmadd52luq %ymm30, %ymm7, %ymm12
  vpmadd52huq %ymm16, %ymm6, %ymm29
  vpaddq %ymm4, %ymm20, %ymm20
  vpbroadcastq 440(%r9), %ymm4
  vpmadd52huq %ymm4, %ymm7, %ymm31
  vpmadd52huq %ymm30, %ymm20, %ymm13
  vpsllq $4, %ymm13, %ymm13
  vpmadd52luq %ymm4, %ymm20, %ymm12
  vpaddq %ymm13, %ymm12, %ymm12
  vpermq $147, %ymm12, %ymm12
  vpaddq %ymm11, %ymm15, %ymm11
  vpmadd52huq %ymm30, %ymm7, %ymm28
  vpmadd52luq %ymm4, %ymm7, %ymm3
  vpbroadcastq 400(%r9), %ymm13
  vpmadd52huq %ymm13, %ymm7, %ymm10
  vpmadd52luq %ymm13, %ymm7, %ymm14
  vpmadd52luq %ymm27, %ymm7, %ymm1
  vpmadd52huq %ymm13, %ymm20, %ymm29
  vpmadd52luq %ymm27, %ymm20, %ymm14
  vpmadd52huq %ymm4, %ymm20, %ymm28
  vpaddq 2432(%r14), %ymm5, %ymm4
  vpmadd52luq %ymm30, %ymm20, %ymm1
  vpermq $147, %ymm4, %ymm4
  vpmadd52huq %ymm27, %ymm20, %ymm10
  vpaddq %ymm9, %ymm11, %ymm5
  vpaddq %ymm4, %ymm5, %ymm5
  vpaddq 2592(%r14), %ymm17, %ymm11
  vpermq $78, %ymm11, %ymm11
  vpmadd52luq %ymm25, %ymm23, %ymm8
  vpaddq 2528(%r14), %ymm21, %ymm15
  vmovdqu64 Lu_wide+41920(%rip), %ymm17
  vpsllq $4, %ymm31, %ymm21
  vpsraq $48, %ymm5, %ymm23
  vpsllq $4, %ymm29, %ymm25
  vpaddq %ymm25, %ymm14, %ymm14
  vpmadd52luq %ymm24, %ymm22, %ymm17
  vpsllq $4, %ymm10, %ymm10
  vpsllq $4, %ymm28, %ymm22
  vpaddq 2560(%r14), %ymm2, %ymm24
  vpaddq %ymm10, %ymm1, %ymm1
  vpermq $147, %ymm15, %ymm25
  vpaddq %ymm22, %ymm3, %ymm3
  vpmadd52luq %ymm26, %ymm0, %ymm17
  vmovdqu64 Lu_wide+42464(%rip), %ymm22
  vpermq $78, %ymm21, %ymm0
  vmovdqu64 %ymm24, 32(%r9)
  vpermq $78, %ymm3, %ymm3
  vmovdqu64 Lu_wide+42016(%rip), %ymm21
  vpsubq %ymm9, %ymm21, %ymm21{%k4}
  vpermq $147, %ymm23, %ymm9
  vpsubq %ymm0, %ymm22, %ymm22{%k4}
  vpaddq %ymm0, %ymm14, %ymm0
  vpaddq %ymm12, %ymm0, %ymm0
  vpsraq $48, %ymm0, %ymm10
  vmovdqu64 Lu_wide+42496(%rip), %ymm23
  vpermq $147, %ymm10, %ymm10
  vpsubq %ymm12, %ymm22, %ymm22{%k3}
  valignq $3, Lu_constants+1656(%rip){1to4}, %ymm22, %ymm12
  vpmadd52luq %ymm16, %ymm6, %ymm8
  vpermq $147, %ymm1, %ymm16
  vpmadd52luq %ymm13, %ymm20, %ymm8
  vpsubq %ymm4, %ymm21, %ymm21{%k3}
  valignq $3, Lu_constants+1592(%rip){1to4}, %ymm21, %ymm1
  vpsubq %ymm1, %ymm5, %ymm5
  vpsubq %ymm3, %ymm23, %ymm23{%k4}
  vpaddq %ymm9, %ymm25, %ymm25{%k3}
  vpaddq %ymm10, %ymm16, %ymm16{%k3}
  vpaddq %ymm3, %ymm8, %ymm3
  vpsraq $32, %ymm5, %ymm4
  vmovdqu64 Lu_wide+42048(%rip), %ymm24
  vpsubq %ymm11, %ymm24, %ymm24{%k4}
  vpsubq %ymm16, %ymm23, %ymm23{%k3}
  vpaddq %ymm11, %ymm17, %ymm8
  vpsubq %ymm25, %ymm24, %ymm24{%k3}
  valignq $3, Lu_constants+1600(%rip){1to4}, %ymm24, %ymm9
  vpsubq %ymm12, %ymm22, %ymm10
  vpsubq %ymm12, %ymm0, %ymm0
  vpsraq $32, %ymm0, %ymm11
  vpaddq %ymm10, %ymm11, %ymm10
  vpsrlq $16, %ymm10, %ymm11
  vpsubq %ymm9, %ymm24, %ymm12
  valignq $3, Lu_constants+1664(%rip){1to4}, %ymm23, %ymm13
  vpaddq %ymm25, %ymm8, %ymm8
  vpsubq %ymm13, %ymm23, %ymm14
  vpaddq %ymm16, %ymm3, %ymm3
  valignq $3, %ymm18, %ymm11, %ymm11
  vpsubq %ymm13, %ymm3, %ymm13
  vpsubq %ymm1, %ymm21, %ymm1
  vpaddq %ymm1, %ymm4, %ymm1
  vpshufb %ymm19, %ymm1, %ymm5{%k2}
  vpsubq %ymm9, %ymm8, %ymm8
  vpsraq $32, %ymm8, %ymm3
  vpsraq $32, %ymm13, %ymm4
  vpaddq %ymm12, %ymm3, %ymm9
  vpsrlq $16, %ymm9, %ymm12
  vmovdqa64 %ymm2, %ymm3
  vpshufb %ymm19, %ymm10, %ymm0{%k2}
  vpshufb %ymm19, %ymm9, %ymm8{%k2}
  vpaddq %ymm14, %ymm4, %ymm9
  vpsrlq $16, %ymm9, %ymm10
  vmovdqa64 %ymm20, %ymm4
  vpaddq 2624(%r14), %ymm6, %ymm14
  vmovdqu %ymm14, 0(%r9)
  vpaddq %ymm12, %ymm5, %ymm12
  vpshufb %ymm19, %ymm9, %ymm13{%k2}
  vmovdqa64 %ymm7, %ymm5
  vmovdqu %ymm12, 160(%r9)
  vmovdqu %ymm6, 192(%r9)
  vmovdqu %ymm2, 224(%r9)
  vpaddq %ymm10, %ymm0, %ymm16
  vpsrlq $16, %ymm1, %ymm0
  vmovdqa64 %ymm16, %ymm2
  vpaddq %ymm11, %ymm13, %ymm1
  valignq $3, %ymm18, %ymm0, %ymm0
  vmovdqa64 %ymm1, %ymm17
  vmovdqa64 %ymm16, %ymm1
  vmovdqa64 %ymm17, %ymm16
  vpaddq %ymm0, %ymm8, %ymm7
  vmovdqa64 %ymm16, %ymm16
  vmovdqu64 %ymm16, 64(%r9)
  vmovdqa64 %ymm16, %ymm0
  vmovdqu %ymm2, 96(%r9)
  vmovdqa64 %ymm6, %ymm2
  vmovdqu %ymm7, 128(%r9)
  decl %ebx
  jne Lu_times384double_loop
  ret
  .p2align 4
Lu_times384add:
  subq $-128, %r10
  vmovdqu 0(%r10), %ymm6
  vmovdqu %ymm6, 640(%r9)
  vmovdqu 32(%r10), %ymm6
  vmovdqu %ymm6, 672(%r9)
  vmovdqu 64(%r10), %ymm6
  vmovdqu %ymm6, 704(%r9)
  vmovdqu 96(%r10), %ymm6
  vmovdqu %ymm6, 736(%r9)
  testl %ebp, %ebp
  je Lu_times384add_free0
  lfence
Lu_times384add_free0:
  vmovdqu64 160(%r9), %ymm16
  vpxorq %xmm17, %xmm17, %xmm17
  vpermq $78, %ymm16, %ymm2
  vpxorq %xmm18, %xmm18, %xmm18
  vpxorq %xmm19, %xmm19, %xmm19
  vpbroadcastq 160(%r9), %ymm20
  vpxorq %xmm21, %xmm21, %xmm21
  vpxorq %xmm22, %xmm22, %xmm22
  vpbroadcastq 168(%r9), %ymm23
  vpxorq %xmm24, %xmm24, %xmm24
  vpbroadcastq 128(%r9), %ymm25
  vpmadd52luq %ymm20, %ymm16, %ymm21
  vpxorq %xmm26, %xmm26, %xmm26
  vmovdqu64 128(%r9), %ymm27
  vpbroadcastq 136(%r9), %ymm28
  vpxorq %xmm29, %xmm29, %xmm29
  vpmadd52huq %ymm25, %ymm27, %ymm17
  vpxorq %xmm30, %xmm30, %xmm30
  vpxorq %xmm31, %xmm31, %xmm31
  vpermq $56, %ymm27, %ymm18{%k5}
  vpermq $56, %ymm16, %ymm26{%k5}
  vpmadd52huq %ymm25, %ymm16, %ymm31
  vpmadd52luq %ymm28, %ymm16, %ymm24
  vmovdqa64 %ymm26, %ymm3
  vpxorq %xmm4, %xmm4, %xmm4
  vmovdqu Lu_wide+0(%rip), %ymm5
  vpmadd52luq %ymm23, %ymm16, %ymm29
  vpsubq %ymm2, %ymm26, %ymm3{%k4}
  vpshufb %ymm5, %ymm3, %ymm6
  vpmadd52huq %ymm23, %ymm16, %ymm22
  vpmadd52huq %ymm28, %ymm16, %ymm30
  vpsraq $16, %ymm3, %ymm3
  vpermq $78, %ymm27, %ymm7
  vpxorq %xmm8, %xmm8, %xmm8
  vmovdqu Lu_wide+41888(%rip), %ymm9
  vpmadd52luq %ymm25, %ymm16, %ymm9
  vpmadd52huq %ymm20, %ymm16, %ymm19
  vpmadd52luq %ymm20, %ymm27, %ymm9
  vmovdqa64 %ymm18, %ymm10
  vpsubq %ymm7, %ymm18, %ymm10{%k4}
  vpbroadcastq 736(%r9), %ymm11
  vpmadd52huq %ymm28, %ymm27, %ymm19
  vpaddq %ymm18, %ymm7, %ymm7
  vpshufb %ymm5, %ymm10, %ymm12
  vpmadd52huq %ymm11, %ymm16, %ymm4
  vpsraq $16, %ymm10, %ymm10
  vpbroadcastq 176(%r9), %ymm18
  vpmadd52luq %ymm23, %ymm27, %ymm24
  vpmadd52huq %ymm23, %ymm27, %ymm30
  vpaddq %ymm12, %ymm7, %ymm7
  vpbroadcastq 184(%r9), %ymm23
  valignq $3, %ymm8, %ymm3, %ymm3
  vpaddq %ymm3, %ymm7, %ymm3
  vpmadd52huq %ymm20, %ymm27, %ymm31
  vpxorq %xmm20, %xmm20, %xmm20
  vpmadd52luq %ymm28, %ymm27, %ymm21
  vpaddq %ymm26, %ymm2, %ymm2
  vpaddq %ymm6, %ymm2, %ymm2
  vpaddq %ymm10, %ymm2, %ymm26
  vpbroadcastq 152(%r9), %ymm28
  vpmadd52huq %ymm28, %ymm3, %ymm19
  vpbroadcastq 744(%r9), %ymm2
  vpbroadcastq 144(%r9), %ymm6
  vpmadd52luq %ymm18, %ymm3, %ymm9
  vpxorq %xmm7, %xmm7, %xmm7
  vpmadd52luq %ymm28, %ymm26, %ymm24
  vpmadd52huq %ymm18, %ymm26, %ymm19
  vpsllq $4, %ymm19, %ymm8
  vpmadd52luq %ymm23, %ymm26, %ymm29
  vpmadd52huq %ymm23, %ymm26, %ymm22
  vpsllq $4, %ymm22, %ymm10
  vpmadd52luq %ymm6, %ymm26, %ymm9
  vpbroadcastq 704(%r9), %ymm19
  vpmadd52huq %ymm6, %ymm3, %ymm17
  vpsllq $4, %ymm17, %ymm12
  vpmadd52luq %ymm23, %ymm3, %ymm24
  vpmadd52huq %ymm28, %ymm26, %ymm30
  vpaddq %ymm8, %ymm24, %ymm8
  vpbroadcastq Lu_constants+1544(%rip), %ymm13
  vpmadd52huq %ymm6, %ymm26, %ymm31
  vpxorq %xmm17, %xmm17, %xmm17
  vpmadd52huq %ymm23, %ymm3, %ymm30
  vpxorq %xmm22, %xmm22, %xmm22
  vpmadd52luq %ymm11, %ymm16, %ymm22
  vpmadd52luq %ymm2, %ymm16, %ymm20
  vpmadd52luq %ymm28, %ymm3, %ymm21
  vpsllq $4, %ymm30, %ymm14
  vpaddq %ymm14, %ymm29, %ymm14
  vpmadd52luq %ymm18, %ymm26, %ymm21
  vpermq $78, %ymm14, %ymm14
  vmovdqu64 Lu_wide+42048(%rip), %ymm23
  vpsubq %ymm14, %ymm23, %ymm23{%k4}
  vpmadd52huq %ymm19, %ymm27, %ymm7
  vpxorq %xmm24, %xmm24, %xmm24
  vpermq $147, %ymm8, %ymm8
  vpaddq %ymm12, %ymm9, %ymm9
  vpermq $78, %ymm10, %ymm10
  vmovdqu64 Lu_wide+42016(%rip), %ymm28
  vpmadd52huq %ymm18, %ymm3, %ymm31
  vpsllq $4, %ymm31, %ymm12
  vpaddq %ymm12, %ymm21, %ymm12
  vpaddq %ymm10, %ymm9, %ymm9
  vpaddq %ymm8, %ymm9, %ymm9
  vpermq $147, %ymm12, %ymm18
  vpxorq %xmm21, %xmm21, %xmm21
  vpbroadcastq 728(%r9), %ymm29
  vpxorq %xmm30, %xmm30, %xmm30
  vpbroadcastq 712(%r9), %ymm31
  vpsubq %ymm10, %ymm28, %ymm28{%k4}
  vpmadd52huq %ymm2, %ymm16, %ymm24
  vmovdqu Lu_wide+41920(%rip), %ymm10
  vpmadd52luq %ymm2, %ymm27, %ymm17
  vpsubq %ymm8, %ymm28, %ymm28{%k3}
  vpmadd52huq %ymm19, %ymm16, %ymm21
  vpmadd52luq %ymm31, %ymm27, %ymm22
  vpmadd52luq %ymm6, %ymm3, %ymm10
  vpmadd52luq %ymm25, %ymm27, %ymm10
  vpbroadcastq 760(%r9), %ymm25
  vpaddq %ymm14, %ymm10, %ymm6
  vpsraq $48, %ymm9, %ymm8
  vpermq $147, %ymm8, %ymm8
  vpaddq %ymm8, %ymm18, %ymm18{%k3}
  vpsubq %ymm18, %ymm23, %ymm23{%k3}
  valignq $3, Lu_constants+1600(%rip){1to4}, %ymm23, %ymm8
  vpsubq %ymm8, %ymm23, %ymm10
  vpaddq %ymm18, %ymm6, %ymm6
  vpmadd52luq %ymm31, %ymm16, %ymm17
  vpmadd52huq %ymm25, %ymm26, %ymm24
  valignq $3, Lu_constants+1592(%rip){1to4}, %ymm28, %ymm12
  vpxorq %xmm18, %xmm18, %xmm18
  vpxorq %xmm23, %xmm23, %xmm23
  vpbroadcastq 752(%r9), %ymm14
  vpsubq %ymm8, %ymm6, %ymm6
  vpsraq $32, %ymm6, %ymm8
  vpxorq %xmm15, %xmm15, %xmm15
  vpaddq %ymm10, %ymm8, %ymm8
  vpsrlq $16, %ymm8, %ymm10
  vpshufb %ymm5, %ymm8, %ymm6{%k2}
  vpsubq %ymm12, %ymm28, %ymm8
  vpsubq %ymm12, %ymm9, %ymm9
  vpsllq $4, %ymm24, %ymm12
  vpsraq $32, %ymm9, %ymm24
  vpaddq %ymm8, %ymm24, %ymm8
  vpshufb %ymm5, %ymm8, %ymm9{%k2}
  vpmadd52huq %ymm14, %ymm26, %ymm4
  vpsrlq $16, %ymm8, %ymm8
  vpbroadcastq 680(%r9), %ymm24
  vpmadd52huq %ymm11, %ymm27, %ymm21
  vmovdqu64 Lu_wide+42528(%rip), %ymm28
  valignq $3, %ymm13, %ymm8, %ymm8
  vpaddq %ymm8, %ymm6, %ymm6
  vpmadd52luq %ymm29, %ymm26, %ymm17
  vpxorq %xmm8, %xmm8, %xmm8
  vpmadd52huq %ymm29, %ymm26, %ymm8
  vpmadd52huq %ymm31, %ymm27, %ymm4
  vpbroadcastq 720(%r9), %ymm13
  vpmadd52huq %ymm31, %ymm16, %ymm8
  vpmadd52luq %ymm11, %ymm27, %ymm28
  vpaddq %ymm10, %ymm9, %ymm31
  vmovdqu %ymm0, 2432(%r14)
  vpmadd52huq %ymm29, %ymm3, %ymm4
  vpbroadcastq 648(%r9), %ymm0
  vpmadd52luq %ymm19, %ymm16, %ymm28
  vpermq $56, %ymm31, %ymm18{%k5}
  vmovdqa64 %ymm18, %ymm16
  vpmadd52luq %ymm14, %ymm26, %ymm22
  vpmadd52luq %ymm13, %ymm26, %ymm28
  vpermq $78, %ymm31, %ymm9
  vpsubq %ymm9, %ymm18, %ymm16{%k4}
  vpmadd52luq %ymm24, %ymm31, %ymm30
  vpmadd52luq %ymm29, %ymm3, %ymm22
  vpmadd52huq %ymm2, %ymm27, %ymm8
  vpmadd52luq %ymm24, %ymm6, %ymm23
  vpxorq %xmm29, %xmm29, %xmm29
  vpxorq %xmm2, %xmm2, %xmm2
  vpmadd52huq %ymm13, %ymm3, %ymm7
  vpermq $56, %ymm6, %ymm15{%k5}
  vpmadd52huq %ymm14, %ymm3, %ymm21
  vpmadd52luq %ymm14, %ymm3, %ymm28
  vpsllq $4, %ymm7, %ymm7
  vpermq $78, %ymm6, %ymm10
  vpmadd52luq %ymm0, %ymm6, %ymm2
  vpaddq %ymm15, %ymm10, %ymm11
  vpaddq %ymm7, %ymm28, %ymm7
  vpmadd52luq %ymm25, %ymm3, %ymm17
  vpmadd52luq %ymm25, %ymm26, %ymm20
  vpxorq %xmm28, %xmm28, %xmm28
  vpmadd52huq %ymm25, %ymm3, %ymm8
  vpsllq $4, %ymm8, %ymm8
  vpmadd52huq %ymm0, %ymm6, %ymm29
  vpaddq %ymm8, %ymm20, %ymm8
  vpbroadcastq Lu_constants+336(%rip), %ymm14
  vpermq $78, %ymm8, %ymm8
  vpbroadcastq 672(%r9), %ymm20
  vpsllq $4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm17, %ymm4
  vpxorq %xmm17, %xmm17, %xmm17
  vpsraq $16, %ymm16, %ymm25
  valignq $3, %ymm28, %ymm25, %ymm25
  vmovdqu64 32(%r9), %ymm28
  vmovdqu %ymm3, 2496(%r14)
  vmovdqu %ymm1, 2464(%r14)
  vpxorq %xmm1, %xmm1, %xmm1
  vpmadd52luq %ymm0, %ymm31, %ymm23
  vpaddq %ymm18, %ymm9, %ymm3
  vpshufb %ymm5, %ymm16, %ymm9
  vpmadd52huq %ymm20, %ymm31, %ymm29
  vpmadd52huq %ymm24, %ymm31, %ymm17
  vpsubq %ymm10, %ymm15, %ymm15{%k4}
  vpaddq %ymm9, %ymm3, %ymm3
  vpxorq %xmm16, %xmm16, %xmm16
  vpsraq $16, %ymm15, %ymm9
  vpaddq %ymm9, %ymm3, %ymm18
  vpbroadcastq 656(%r9), %ymm3
  vpmadd52huq %ymm24, %ymm6, %ymm1
  vpxorq %xmm24, %xmm24, %xmm24
  vpmadd52huq %ymm3, %ymm18, %ymm24
  vpbroadcastq 696(%r9), %ymm9
  vpermq $78, %ymm12, %ymm10
  vpaddq %ymm10, %ymm7, %ymm7
  vpmadd52huq %ymm9, %ymm18, %ymm17
  vpshufb %ymm5, %ymm15, %ymm12
  vpaddq %ymm12, %ymm11, %ymm11
  vpaddq %ymm25, %ymm11, %ymm25
  vmovdqu Lu_wide+42624(%rip), %ymm11
  vpsubq %ymm10, %ymm11, %ymm11{%k4}
  vpmadd52huq %ymm0, %ymm31, %ymm1
  vpermq $147, %ymm4, %ymm0
  vpmadd52huq %ymm13, %ymm26, %ymm21
  vpbroadcastq 664(%r9), %ymm26
  vpmadd52huq %ymm26, %ymm18, %ymm1
  vpbroadcastq 640(%r9), %ymm4
  vpsllq $4, %ymm21, %ymm10
  vpaddq %ymm10, %ymm22, %ymm10
  vpermq $147, %ymm10, %ymm21
  vpmadd52luq %ymm26, %ymm25, %ymm2
  vpmadd52huq %ymm3, %ymm25, %ymm16
  vpaddq %ymm0, %ymm7, %ymm7
  vpsraq $48, %ymm7, %ymm10
  vpmadd52huq %ymm4, %ymm6, %ymm16
  vpbroadcastq 688(%r9), %ymm22
  vpmadd52luq %ymm20, %ymm31, %ymm2
  vmovdqu Lu_wide+42592(%rip), %ymm12
  vmovdqu 0(%r9), %ymm15
  vpmadd52huq %ymm22, %ymm25, %ymm24
  vpsubq %ymm28, %ymm14, %ymm28
  vpaddq Lu_wide+42560(%rip), %ymm28, %ymm28
  vpmadd52huq %ymm22, %ymm18, %ymm29
  vpmadd52luq %ymm19, %ymm27, %ymm12
  vpmadd52luq %ymm9, %ymm18, %ymm30
  vpermq $147, %ymm10, %ymm10
  vpmadd52huq %ymm4, %ymm31, %ymm24
  vpmadd52huq %ymm9, %ymm25, %ymm1
  vpsubq %ymm0, %ymm11, %ymm11{%k3}
  valignq $3, Lu_constants+1672(%rip){1to4}, %ymm11, %ymm0
  vpsubq %ymm0, %ymm11, %ymm11
  vpmadd52luq 2496(%r14), %ymm13, %ymm12
  vpmadd52huq %ymm26, %ymm25, %ymm29
  vpsllq $4, %ymm29, %ymm13
  vpsubq %ymm0, %ymm7, %ymm0
  vpsllq $4, %ymm17, %ymm7
  vpsubq %ymm15, %ymm14, %ymm15
  vmovdqu64 2464(%r14), %ymm17
  vpaddq %ymm10, %ymm21, %ymm21{%k3}
  vpmadd52luq %ymm20, %ymm6, %ymm28
  vmovdqu64 Lu_wide+42688(%rip), %ymm19
  vpsraq $32, %ymm0, %ymm10
  vpsllq $4, %ymm16, %ymm16
  vpmadd52luq %ymm4, %ymm31, %ymm28
  vpmadd52luq %ymm3, %ymm18, %ymm28
  vpsubq %ymm8, %ymm19, %ymm19{%k4}
  vpsubq %ymm21, %ymm19, %ymm19{%k3}
  vpaddq Lu_wide+42656(%rip), %ymm15, %ymm15
  vpsubq %ymm17, %ymm14, %ymm17
  valignq $3, Lu_constants+1680(%rip){1to4}, %ymm19, %ymm27
  vpaddq %ymm8, %ymm12, %ymm8
  vpaddq %ymm21, %ymm8, %ymm8
  vpsubq %ymm27, %ymm8, %ymm8
  vpaddq %ymm11, %ymm10, %ymm10
  vpshufb %ymm5, %ymm10, %ymm0{%k2}
  vpsrlq $16, %ymm10, %ymm10
  vpmadd52luq %ymm26, %ymm18, %ymm23
  vpsubq %ymm27, %ymm19, %ymm11
  vpsraq $32, %ymm8, %ymm12
  vpbroadcastq Lu_constants+1544(%rip), %ymm19
  vpsllq $4, %ymm1, %ymm1
  vpmadd52luq %ymm9, %ymm25, %ymm23
  vpmadd52luq %ymm22, %ymm25, %ymm28
  vpaddq %ymm11, %ymm12, %ymm9
  vpaddq %ymm1, %ymm30, %ymm1
  vpsrlq $16, %ymm9, %ymm11
  vpaddq %ymm11, %ymm0, %ymm0
  vmovdqu %ymm0, 416(%r9)
  vpxorq %xmm21, %xmm21, %xmm21
  vpaddq %ymm16, %ymm28, %ymm0
  vpmadd52luq %ymm4, %ymm6, %ymm15
  vmovdqu64 Lu_wide+42720(%rip), %ymm16
  vpermq $78, %ymm7, %ymm4
  vpaddq %ymm13, %ymm23, %ymm7
  vpxorq %xmm23, %xmm23, %xmm23
  vpxorq %xmm26, %xmm26, %xmm26
  vpmadd52luq %ymm22, %ymm18, %ymm2
  vpmadd52huq %ymm20, %ymm6, %ymm24
  vpaddq %ymm4, %ymm0, %ymm0
  vpermq $147, %ymm7, %ymm7
  vpaddq Lu_wide+42784(%rip), %ymm17, %ymm17
  vpshufb %ymm5, %ymm9, %ymm8{%k2}
  vpxorq %xmm20, %xmm20, %xmm20
  vpxorq %xmm22, %xmm22, %xmm22
  vpsubq %ymm4, %ymm16, %ymm16{%k4}
  valignq $3, %ymm19, %ymm10, %ymm4
  vpsllq $4, %ymm24, %ymm9
  vpaddq %ymm4, %ymm8, %ymm4
  vpaddq %ymm7, %ymm0, %ymm0
  vmovdqu %ymm4, 384(%r9)
  vpmadd52luq %ymm3, %ymm25, %ymm15
  vpsubq %ymm7, %ymm16, %ymm16{%k3}
  vpbroadcastq 416(%r9), %ymm24
  vmovdqu64 Lu_wide+42752(%rip), %ymm27
  vpermq $78, %ymm1, %ymm1
  vpaddq %ymm9, %ymm2, %ymm2
  vpermq $147, %ymm2, %ymm28
  vpsubq %ymm1, %ymm27, %ymm27{%k4}
  vpsraq $48, %ymm0, %ymm2
  vpermq $147, %ymm2, %ymm2
  vpaddq %ymm2, %ymm28, %ymm28{%k3}
  vpsubq %ymm28, %ymm27, %ymm27{%k3}
  valignq $3, Lu_constants+1696(%rip){1to4}, %ymm27, %ymm2
  vpsubq %ymm2, %ymm27, %ymm3
  vpbroadcastq 392(%r9), %ymm27
  vpmadd52luq %ymm24, %ymm6, %ymm17
  vpaddq %ymm1, %ymm15, %ymm1
  valignq $3, Lu_constants+1688(%rip){1to4}, %ymm16, %ymm4
  vpsubq %ymm4, %ymm0, %ymm0
  vpsubq %ymm4, %ymm16, %ymm4
  vpsraq $32, %ymm0, %ymm7
  vpaddq %ymm4, %ymm7, %ymm4
  vpshufb %ymm5, %ymm4, %ymm0{%k2}
  vpaddq %ymm28, %ymm1, %ymm1
  vpsubq %ymm2, %ymm1, %ymm1
  vpsraq $32, %ymm1, %ymm2
  vpaddq %ymm3, %ymm2, %ymm2
  vpsrlq $16, %ymm2, %ymm3
  vpaddq %ymm3, %ymm0, %ymm16
  vpsrlq $16, %ymm4, %ymm0
  valignq $3, %ymm19, %ymm0, %ymm0
  vpxorq %xmm19, %xmm19, %xmm19
  vpshufb %ymm5, %ymm2, %ymm1{%k2}
  vpaddq %ymm16, %ymm16, %ymm2
  vpaddq %ymm2, %ymm2, %ymm2
  vmovdqu %ymm2, 480(%r9)
  vpaddq %ymm0, %ymm1, %ymm28
  vpermq $78, %ymm16, %ymm0
  vpxorq %xmm29, %xmm29, %xmm29
  vpermq $56, %ymm16, %ymm29{%k5}
  vpbroadcastq 384(%r9), %ymm30
  vpmadd52luq %ymm30, %ymm31, %ymm17
  vpbroadcastq 488(%r9), %ymm1
  vpmadd52luq %ymm24, %ymm31, %ymm21
  vpermq $78, %ymm28, %ymm2
  vpxorq %xmm3, %xmm3, %xmm3
  vpxorq %xmm4, %xmm4, %xmm4
  vmovdqa64 %ymm29, %ymm7
  vpxorq %xmm8, %xmm8, %xmm8
  vpmadd52luq %ymm27, %ymm31, %ymm23
  vpaddq %ymm28, %ymm28, %ymm9
  vpaddq %ymm9, %ymm9, %ymm9
  vpxorq %xmm10, %xmm10, %xmm10
  vpsubq %ymm0, %ymm29, %ymm7{%k4}
  vpshufb %ymm5, %ymm7, %ymm11
  vpsraq $16, %ymm7, %ymm7
  vpbroadcastq 424(%r9), %ymm12
  vpermq $56, %ymm28, %ymm3{%k5}
  vpmadd52huq %ymm27, %ymm31, %ymm10
  vpaddq %ymm29, %ymm0, %ymm0
  vpmadd52huq %ymm27, %ymm6, %ymm4
  vpmadd52huq %ymm12, %ymm31, %ymm26
  vpaddq %ymm11, %ymm0, %ymm0
  vpmadd52luq %ymm12, %ymm6, %ymm23
  vpxorq %xmm29, %xmm29, %xmm29
  vmovdqa64 %ymm3, %ymm11
  vpxorq %xmm13, %xmm13, %xmm13
  valignq $3, %ymm13, %ymm7, %ymm7
  vpmadd52luq %ymm27, %ymm6, %ymm21
  vpxorq %xmm27, %xmm27, %xmm27
  vpmadd52huq %ymm12, %ymm6, %ymm10
  vpmadd52huq %ymm24, %ymm31, %ymm4
  vpxorq %xmm13, %xmm13, %xmm13
  vpaddq %ymm3, %ymm2, %ymm15
  vpsubq %ymm2, %ymm3, %ymm11{%k4}
  vpbroadcastq 480(%r9), %ymm2
  vpshufb %ymm5, %ymm11, %ymm3
  vpaddq %ymm3, %ymm15, %ymm3
  vmovdqu Lu_wide+42816(%rip), %ymm15
  vpmadd52huq %ymm30, %ymm31, %ymm8
  vpmadd52huq %ymm1, %ymm28, %ymm29
  vmovdqu %ymm9, 448(%r9)
  vpmadd52luq %ymm2, %ymm28, %ymm15
  vpmadd52luq %ymm2, %ymm16, %ymm19
  vpmadd52huq %ymm2, %ymm16, %ymm27
  vpbroadcastq 456(%r9), %ymm9
  vpmadd52luq %ymm9, %ymm16, %ymm22
  vpmadd52luq %ymm1, %ymm16, %ymm13
  vpmadd52luq %ymm12, %ymm31, %ymm20
  vpsraq $16, %ymm11, %ymm11
  vpmadd52huq %ymm9, %ymm16, %ymm29
  vpbroadcastq 504(%r9), %ymm31
  vpxorq %xmm12, %xmm12, %xmm12
  vpmadd52huq %ymm1, %ymm16, %ymm12
  vpaddq %ymm11, %ymm0, %ymm0
  vpmadd52huq %ymm9, %ymm28, %ymm27
  vpmadd52luq %ymm9, %ymm28, %ymm19
  vpmadd52huq %ymm31, %ymm0, %ymm12
  vpsllq $4, %ymm12, %ymm9
  vpbroadcastq 464(%r9), %ymm11
  vpxorq %xmm12, %xmm12, %xmm12
  vpaddq %ymm7, %ymm3, %ymm3
  vpmadd52luq %ymm1, %ymm28, %ymm22
  vpmadd52huq %ymm11, %ymm0, %ymm12
  vpermq $78, %ymm9, %ymm1
  vpbroadcastq 472(%r9), %ymm7
  vpmadd52huq %ymm2, %ymm28, %ymm12
  vpmadd52huq %ymm7, %ymm3, %ymm27
  vpbroadcastq 496(%r9), %ymm2
  vpmadd52huq %ymm2, %ymm3, %ymm12
  vpbroadcastq 448(%r9), %ymm9
  vpmadd52huq %ymm9, %ymm16, %ymm12
  vpsllq $4, %ymm12, %ymm12
  vpmadd52huq %ymm31, %ymm3, %ymm29
  vpmadd52huq %ymm7, %ymm0, %ymm29
  vpmadd52luq %ymm31, %ymm0, %ymm13
  vpmadd52huq %ymm2, %ymm0, %ymm27
  vpmadd52luq %ymm7, %ymm0, %ymm22
  vpmadd52luq %ymm7, %ymm3, %ymm19
  vpmadd52luq %ymm2, %ymm0, %ymm19
  vpsllq $4, %ymm29, %ymm7
  vpxorq %xmm29, %xmm29, %xmm29
  vpmadd52luq %ymm31, %ymm3, %ymm22
  vpmadd52luq %ymm9, %ymm16, %ymm15
  vpsllq $4, %ymm27, %ymm27
  vpmadd52huq %ymm11, %ymm3, %ymm29
  vmovdqu %ymm0, 2496(%r14)
  vpmadd52luq %ymm2, %ymm3, %ymm15
  vpmadd52huq %ymm9, %ymm28, %ymm29
  vpaddq %ymm27, %ymm22, %ymm2
  vpermq $147, %ymm2, %ymm2
  vpbroadcastq 440(%r9), %ymm22
  vpmadd52luq %ymm22, %ymm18, %ymm20
  vpmadd52huq %ymm22, %ymm25, %ymm10
  vpbroadcastq 408(%r9), %ymm27
  vpmadd52huq %ymm27, %ymm18, %ymm10
  vpsllq $4, %ymm10, %ymm10
  vpaddq %ymm10, %ymm20, %ymm10
  vpmadd52luq %ymm11, %ymm0, %ymm15
  vpsllq $4, %ymm29, %ymm0
  vpaddq %ymm12, %ymm19, %ymm12
  vpxorq %xmm19, %xmm19, %xmm19
  vpermq $147, %ymm12, %ymm20
  vpmadd52huq %ymm22, %ymm18, %ymm26
  vpmadd52huq %ymm30, %ymm6, %ymm19
  vpbroadcastq 432(%r9), %ymm29
  vmovdqu64 Lu_wide+42880(%rip), %ymm31
  vpaddq %ymm0, %ymm15, %ymm0
  vmovdqu 128(%r9), %ymm12
  vpmadd52huq %ymm24, %ymm6, %ymm8
  vpbroadcastq 400(%r9), %ymm24
  vpaddq %ymm7, %ymm13, %ymm7
  vpmadd52luq %ymm22, %ymm25, %ymm23
  vpmadd52luq %ymm27, %ymm18, %ymm23
  vpmadd52huq %ymm29, %ymm18, %ymm4
  vpsllq $4, %ymm26, %ymm13
  vmovdqu Lu_wide+42848(%rip), %ymm15
  vmovdqu64 160(%r9), %ymm22
  vpsubq %ymm1, %ymm31, %ymm31{%k4}
  vpaddq %ymm1, %ymm0, %ymm0
  vpmadd52huq %ymm24, %ymm18, %ymm8
  vpmadd52huq %ymm29, %ymm25, %ymm8
  vpermq $78, %ymm13, %ymm1
  vpmadd52huq %ymm27, %ymm25, %ymm4
  vpmadd52luq %ymm24, %ymm18, %ymm17
  vmovdqu64 32(%r9), %ymm26
  vpxorq %xmm13, %xmm13, %xmm13
  vpaddq %ymm12, %ymm12, %ymm12
  vmovdqu %ymm12, 320(%r9)
  vpaddq %ymm22, %ymm22, %ymm12
  vpermq $56, %ymm26, %ymm13{%k5}
  vmovdqu %ymm3, 2528(%r14)
  vpsubq %ymm2, %ymm31, %ymm31{%k3}
  valignq $3, Lu_constants+1704(%rip){1to4}, %ymm31, %ymm22
  vpsubq %ymm22, %ymm31, %ymm31
  vpsllq $4, %ymm4, %ymm4
  vpaddq %ymm4, %ymm23, %ymm4
  vpaddq %ymm2, %ymm0, %ymm0
  vpsraq $48, %ymm0, %ymm2
  vmovdqu %ymm12, 352(%r9)
  vpmadd52luq %ymm29, %ymm25, %ymm17
  vpmadd52huq %ymm24, %ymm25, %ymm19
  vpmadd52luq %ymm9, %ymm28, %ymm15
  vpermq $78, %ymm7, %ymm7
  vpermq $147, %ymm2, %ymm2
  vmovdqu64 Lu_wide+42912(%rip), %ymm23
  vpmadd52luq %ymm29, %ymm18, %ymm21
  vpsllq $4, %ymm19, %ymm9
  vpmadd52luq %ymm11, %ymm3, %ymm15
  vpermq $78, %ymm26, %ymm3
  vpermq $147, %ymm4, %ymm4
  vpaddq %ymm9, %ymm17, %ymm9
  vmovdqu 2432(%r14), %ymm11
  vpermq $78, %ymm10, %ymm10
  vpsubq %ymm11, %ymm14, %ymm11
  vpsubq %ymm22, %ymm0, %ymm0
  vpxorq %xmm17, %xmm17, %xmm17
  vpsubq %ymm7, %ymm23, %ymm23{%k4}
  vpaddq Lu_wide+42944(%rip), %ymm11, %ymm11
  vpsllq $4, %ymm8, %ymm8
  vmovdqa64 %ymm13, %ymm18
  vmovdqu Lu_wide+43040(%rip), %ymm12
  vpmadd52luq %ymm27, %ymm25, %ymm21
  vpaddq %ymm1, %ymm9, %ymm9
  vpaddq %ymm2, %ymm20, %ymm20{%k3}
  vpsubq %ymm20, %ymm23, %ymm23{%k3}
  vpsraq $32, %ymm0, %ymm2
  vmovdqu64 Lu_wide+42976(%rip), %ymm19
  valignq $3, Lu_constants+1712(%rip){1to4}, %ymm23, %ymm14
  vpxorq %xmm22, %xmm22, %xmm22
  vpaddq %ymm4, %ymm9, %ymm9
  vpaddq %ymm31, %ymm2, %ymm2
  vpaddq %ymm7, %ymm15, %ymm7
  vpsrlq $16, %ymm2, %ymm15
  vpsubq %ymm14, %ymm23, %ymm23
  vpaddq %ymm20, %ymm7, %ymm7
  vpsubq %ymm14, %ymm7, %ymm7
  vpsraq $32, %ymm7, %ymm14
  vpxorq %xmm20, %xmm20, %xmm20
  vpsubq %ymm1, %ymm19, %ymm19{%k4}
  vpshufb %ymm5, %ymm2, %ymm0{%k2}
  vpsubq %ymm4, %ymm19, %ymm19{%k3}
  vpaddq %ymm23, %ymm14, %ymm1
  valignq $3, Lu_constants+1720(%rip){1to4}, %ymm19, %ymm2
  vmovdqu64 0(%r9), %ymm23
  vpbroadcastq 320(%r9), %ymm27
  vpsubq %ymm2, %ymm9, %ymm4
  vpaddq %ymm8, %ymm21, %ymm8
  vpsrlq $16, %ymm1, %ymm14
  vpaddq %ymm14, %ymm0, %ymm0
  vpsraq $48, %ymm9, %ymm9
  vpermq $56, %ymm23, %ymm17{%k5}
  vpermq $147, %ymm8, %ymm21
  vmovdqu64 Lu_wide+43008(%rip), %ymm29
  vpermq $147, %ymm9, %ymm8
  vpaddq %ymm8, %ymm21, %ymm21{%k3}
  vpxorq %xmm31, %xmm31, %xmm31
  vpxorq %xmm8, %xmm8, %xmm8
  vpsubq %ymm3, %ymm13, %ymm18{%k4}
  vpshufb %ymm5, %ymm1, %ymm7{%k2}
  vpmadd52luq %ymm24, %ymm25, %ymm11
  vpmadd52luq %ymm30, %ymm6, %ymm11
  vpaddq %ymm10, %ymm11, %ymm1
  vpermq $78, %ymm23, %ymm6
  vpbroadcastq 360(%r9), %ymm24
  vpmadd52huq %ymm24, %ymm28, %ymm8
  vpsraq $16, %ymm18, %ymm25
  vpxorq %xmm30, %xmm30, %xmm30
  vpshufb %ymm5, %ymm18, %ymm9
  vpxorq %xmm18, %xmm18, %xmm18
  vpaddq %ymm13, %ymm3, %ymm3
  vpbroadcastq 352(%r9), %ymm11
  vpaddq %ymm21, %ymm1, %ymm1
  vpbroadcastq Lu_constants+1544(%rip), %ymm13
  vpmadd52luq %ymm27, %ymm16, %ymm12
  vpsubq %ymm10, %ymm29, %ymm29{%k4}
  vmovdqa64 %ymm17, %ymm10
  vpsubq %ymm6, %ymm17, %ymm10{%k4}
  vpsubq %ymm21, %ymm29, %ymm29{%k3}
  vpshufb %ymm5, %ymm10, %ymm14
  vpaddq %ymm17, %ymm6, %ymm6
  valignq $3, %ymm13, %ymm15, %ymm15
  vpmadd52luq %ymm11, %ymm28, %ymm12
  vpxorq %xmm17, %xmm17, %xmm17
  vpxorq %xmm21, %xmm21, %xmm21
  valignq $3, %ymm21, %ymm25, %ymm21
  vpsubq %ymm2, %ymm19, %ymm2
  valignq $3, Lu_constants+1728(%rip){1to4}, %ymm29, %ymm19
  vpsubq %ymm19, %ymm1, %ymm1
  vpmadd52luq %ymm11, %ymm16, %ymm30
  vpbroadcastq 328(%r9), %ymm25
  vpmadd52huq %ymm25, %ymm28, %ymm17
  vpmadd52huq %ymm27, %ymm16, %ymm31
  vpaddq %ymm15, %ymm7, %ymm7
  vpsraq $32, %ymm4, %ymm15
  vpmadd52huq %ymm11, %ymm28, %ymm31
  vmovdqu64 %ymm31, 2592(%r14)
  vpmadd52luq %ymm25, %ymm28, %ymm30
  vmovdqu64 %ymm30, 2688(%r14)
  vpmadd52huq %ymm11, %ymm16, %ymm17
  vmovdqu Lu_wide+43136(%rip), %ymm11
  vmovdqu %ymm12, 2624(%r14)
  vpxorq %xmm30, %xmm30, %xmm30
  vpmadd52huq %ymm24, %ymm16, %ymm30
  vpsraq $16, %ymm10, %ymm10
  vmovdqu %ymm7, 576(%r9)
  vpmadd52luq %ymm24, %ymm16, %ymm18
  vpbroadcastq 584(%r9), %ymm31
  vpaddq %ymm2, %ymm15, %ymm2
  vpxorq %xmm7, %xmm7, %xmm7
  vpmadd52huq %ymm25, %ymm16, %ymm8
  vpaddq %ymm14, %ymm6, %ymm6
  vpmadd52luq %ymm25, %ymm16, %ymm22
  vpxorq %xmm25, %xmm25, %xmm25
  vmovdqu %ymm0, 608(%r9)
  vmovdqu64 %ymm18, 2560(%r14)
  vpxorq %xmm18, %xmm18, %xmm18
  vpxorq %xmm0, %xmm0, %xmm0
  vpaddq %ymm9, %ymm3, %ymm3
  vpbroadcastq 616(%r9), %ymm9
  vpmadd52luq %ymm24, %ymm28, %ymm22
  vmovdqu64 %ymm22, 2816(%r14)
  vpmadd52huq %ymm9, %ymm26, %ymm25
  vpaddq %ymm21, %ymm6, %ymm21
  vpxorq %xmm22, %xmm22, %xmm22
  vpxorq %xmm24, %xmm24, %xmm24
  vpxorq %xmm6, %xmm6, %xmm6
  vpsraq $32, %ymm1, %ymm12
  vpxorq %xmm14, %xmm14, %xmm14
  vpaddq %ymm10, %ymm3, %ymm3
  vpxorq %xmm10, %xmm10, %xmm10
  vpmadd52huq %ymm9, %ymm23, %ymm24
  vpmadd52huq %ymm31, %ymm26, %ymm24
  vpmadd52luq %ymm31, %ymm16, %ymm22
  vpsubq %ymm19, %ymm29, %ymm15
  vmovdqu64 %ymm17, 2656(%r14)
  vpaddq %ymm15, %ymm12, %ymm12
  vpbroadcastq 608(%r9), %ymm17
  vpmadd52luq %ymm17, %ymm26, %ymm10
  vpmadd52huq %ymm31, %ymm28, %ymm20
  vpxorq %xmm19, %xmm19, %xmm19
  vpmadd52luq %ymm31, %ymm28, %ymm6
  vmovdqu %ymm8, 2720(%r14)
  vpmadd52huq %ymm27, %ymm28, %ymm14
  vpmadd52luq %ymm9, %ymm28, %ymm22
  vpbroadcastq 576(%r9), %ymm29
  vpxorq %xmm8, %xmm8, %xmm8
  vpmadd52huq %ymm31, %ymm16, %ymm8
  vpmadd52huq %ymm31, %ymm23, %ymm18
  vpmadd52huq %ymm9, %ymm28, %ymm8
  vpmadd52huq %ymm17, %ymm26, %ymm18
  vpmadd52luq %ymm27, %ymm28, %ymm11
  vpshufb %ymm5, %ymm2, %ymm4{%k2}
  vpmadd52luq %ymm31, %ymm23, %ymm10
  vpmadd52luq %ymm17, %ymm16, %ymm6
  vpshufb %ymm5, %ymm12, %ymm1{%k2}
  vmovdqu64 Lu_wide+43072(%rip), %ymm27
  vpmadd52huq %ymm9, %ymm16, %ymm19
  vpbroadcastq 600(%r9), %ymm5
  vpmadd52luq %ymm9, %ymm16, %ymm0
  vpmadd52luq %ymm31, %ymm26, %ymm7
  vpmadd52luq %ymm9, %ymm23, %ymm7
  vpsrlq $16, %ymm12, %ymm12
  vpmadd52huq %ymm17, %ymm16, %ymm20
  vpmadd52huq %ymm5, %ymm21, %ymm18
  vpxorq %xmm31, %xmm31, %xmm31
  vpmadd52luq %ymm17, %ymm28, %ymm27
  vmovdqu %ymm14, 2752(%r14)
  vpmadd52luq %ymm9, %ymm26, %ymm31
  vmovdqu Lu_wide+43104(%rip), %ymm9
  vpxorq %xmm14, %xmm14, %xmm14
  vpxorq %xmm15, %xmm15, %xmm15
  vpmadd52luq %ymm29, %ymm26, %ymm9
  vpmadd52luq %ymm5, %ymm3, %ymm7
  vpmadd52huq %ymm29, %ymm26, %ymm15
  vpmadd52huq %ymm17, %ymm28, %ymm14
  vpmadd52luq %ymm29, %ymm16, %ymm27
  vpmadd52huq %ymm29, %ymm16, %ymm14
  vpxorq %xmm16, %xmm16, %xmm16
  vmovdqu %ymm11, 2784(%r14)
  vpsrlq $16, %ymm2, %ymm2
  vpmadd52huq %ymm29, %ymm28, %ymm16
  vmovdqu Lu_wide+43168(%rip), %ymm11
  vpmadd52luq %ymm29, %ymm28, %ymm11
  vpmadd52huq %ymm5, %ymm3, %ymm24
  vpbroadcastq 592(%r9), %ymm26
  vmovdqu64 Lu_wide+43200(%rip), %ymm28
  valignq $3, %ymm13, %ymm2, %ymm2
  vpmadd52luq %ymm17, %ymm23, %ymm9
  vpmadd52huq %ymm17, %ymm23, %ymm15
  vpxorq %xmm17, %xmm17, %xmm17
  vpaddq %ymm12, %ymm4, %ymm4
  vpmadd52huq %ymm26, %ymm3, %ymm15
  vpaddq %ymm2, %ymm1, %ymm1
  vpmadd52luq %ymm29, %ymm23, %ymm28
  vpbroadcastq 632(%r9), %ymm2
  vpmadd52luq %ymm2, %ymm3, %ymm31
  vpmadd52huq %ymm26, %ymm21, %ymm17
  vpmadd52huq %ymm2, %ymm21, %ymm24
  vmovdqu 2496(%r14), %ymm12
  vpmadd52huq %ymm29, %ymm23, %ymm17
  vmovdqu64 2528(%r14), %ymm23
  vpsllq $4, %ymm24, %ymm24
  vpbroadcastq 624(%r9), %ymm29
  vpmadd52huq %ymm29, %ymm3, %ymm18
  vpsllq $4, %ymm18, %ymm18
  vpmadd52luq %ymm26, %ymm3, %ymm9
  vpmadd52luq %ymm2, %ymm21, %ymm7
  vpaddq %ymm18, %ymm7, %ymm7
  vpaddq %ymm24, %ymm31, %ymm18
  vpmadd52huq %ymm2, %ymm3, %ymm25
  vpmadd52huq %ymm2, %ymm12, %ymm19
  vpmadd52luq %ymm29, %ymm21, %ymm9
  vpsllq $4, %ymm25, %ymm24
  vmovdqu64 Lu_wide+43264(%rip), %ymm25
  vpmadd52luq %ymm29, %ymm12, %ymm6
  vpmadd52luq %ymm29, %ymm3, %ymm10
  vpmadd52luq %ymm2, %ymm12, %ymm0
  vpmadd52luq %ymm5, %ymm23, %ymm6
  vpmadd52huq %ymm29, %ymm23, %ymm14
  vpmadd52huq %ymm26, %ymm23, %ymm16
  vpmadd52huq %ymm29, %ymm21, %ymm15
  vpmadd52huq %ymm26, %ymm12, %ymm14
  vpmadd52luq %ymm5, %ymm21, %ymm10
  vpmadd52luq %ymm12, %ymm5, %ymm22
  vpmadd52luq %ymm23, %ymm2, %ymm22
  vpsllq $4, %ymm17, %ymm3
  vpsllq $4, %ymm19, %ymm17
  vmovdqu %ymm1, 256(%r9)
  vpermq $78, %ymm17, %ymm17
  vpmadd52huq %ymm5, %ymm12, %ymm8
  vpmadd52huq %ymm2, %ymm23, %ymm8
  vmovdqu64 Lu_wide+43232(%rip), %ymm19
  vpmadd52huq %ymm29, %ymm12, %ymm20
  vpsllq $4, %ymm15, %ymm2
  vpmadd52luq %ymm26, %ymm12, %ymm27
  vpbroadcastq 376(%r9), %ymm31
  vpmadd52luq %ymm29, %ymm23, %ymm27
  vpaddq %ymm2, %ymm10, %ymm2
  vpermq $78, %ymm24, %ymm10
  vpmadd52huq %ymm5, %ymm23, %ymm20
  vmovdqu 2560(%r14), %ymm5
  vpsllq $4, %ymm20, %ymm15
  vpmadd52luq %ymm31, %ymm12, %ymm5
  vpxorq %xmm20, %xmm20, %xmm20
  vmovdqu64 2816(%r14), %ymm24
  vpaddq %ymm3, %ymm9, %ymm3
  vpbroadcastq 336(%r9), %ymm29
  vpsllq $4, %ymm16, %ymm9
  vpaddq %ymm9, %ymm27, %ymm9
  vpaddq %ymm15, %ymm22, %ymm15
  vpermq $56, %ymm4, %ymm20{%k5}
  vpsllq $4, %ymm14, %ymm14
  vpaddq %ymm14, %ymm6, %ymm6
  vmovdqu %ymm5, 2496(%r14)
  vpmadd52luq %ymm26, %ymm21, %ymm28
  vpxorq %xmm16, %xmm16, %xmm16
  vmovdqu 2784(%r14), %ymm5
  vpermq $78, %ymm4, %ymm14
  vpmadd52luq %ymm26, %ymm23, %ymm11
  vpmadd52luq %ymm29, %ymm23, %ymm5
  vmovdqu64 2624(%r14), %ymm21
  vpsllq $4, %ymm8, %ymm8
  vpaddq %ymm8, %ymm0, %ymm0
  vpermq $78, %ymm0, %ymm0
  vpaddq %ymm0, %ymm11, %ymm8
  vpaddq %ymm17, %ymm9, %ymm9
  vmovdqu %ymm5, 2784(%r14)
  vpbroadcastq 368(%r9), %ymm22
  vmovdqu %ymm4, 288(%r9)
  vpsubq %ymm10, %ymm25, %ymm25{%k4}
  vmovdqu 2688(%r14), %ymm5
  vpermq $147, %ymm7, %ymm7
  vpermq $147, %ymm2, %ymm26
  vpsubq %ymm17, %ymm19, %ymm19{%k4}
  vpmadd52luq %ymm31, %ymm23, %ymm24
  vmovdqu 2720(%r14), %ymm2
  vmovdqu64 Lu_wide+43296(%rip), %ymm17
  vpermq $147, %ymm15, %ymm11
  vpaddq %ymm11, %ymm9, %ymm9
  vpsubq %ymm11, %ymm19, %ymm19{%k3}
  valignq $3, Lu_constants+1736(%rip){1to4}, %ymm19, %ymm11
  vpmadd52luq %ymm22, %ymm12, %ymm5
  vpmadd52luq %ymm22, %ymm23, %ymm21
  vmovdqu 2592(%r14), %ymm15
  vpaddq %ymm10, %ymm3, %ymm3
  vpermq $147, %ymm6, %ymm27
  vpsraq $48, %ymm9, %ymm6
  vpermq $147, %ymm6, %ymm6
  vpaddq %ymm6, %ymm27, %ymm27{%k3}
  vpmadd52huq %ymm22, %ymm23, %ymm15
  vpermq $78, %ymm18, %ymm6
  vpaddq %ymm27, %ymm8, %ymm8
  vpbroadcastq 344(%r9), %ymm18
  vpmadd52huq %ymm18, %ymm12, %ymm2
  vpmadd52huq %ymm31, %ymm12, %ymm30
  vpmadd52luq %ymm18, %ymm12, %ymm24
  vpsubq %ymm11, %ymm9, %ymm9
  vmovdqa64 %ymm20, %ymm10
  vpmadd52luq %ymm29, %ymm12, %ymm21
  vpsubq %ymm14, %ymm20, %ymm10{%k4}
  vpaddq %ymm7, %ymm3, %ymm3
  vpsubq %ymm7, %ymm25, %ymm25{%k3}
  vpsubq %ymm0, %ymm17, %ymm17{%k4}
  vpermq $78, %ymm1, %ymm0
  vmovdqu Lu_wide+0(%rip), %ymm7
  vpaddq %ymm20, %ymm14, %ymm14
  vpmadd52huq %ymm31, %ymm23, %ymm2
  vpshufb %ymm7, %ymm10, %ymm20
  vpsraq $48, %ymm3, %ymm31
  vpaddq %ymm20, %ymm14, %ymm14
  vpermq $56, %ymm1, %ymm16{%k5}
  vpmadd52huq %ymm29, %ymm12, %ymm15
  vmovdqu64 2656(%r14), %ymm20
  vpmadd52huq %ymm22, %ymm12, %ymm20
  vpmadd52luq %ymm18, %ymm23, %ymm5
  vpermq $147, %ymm31, %ymm12
  vmovdqu64 Lu_wide+43328(%rip), %ymm22
  vpaddq %ymm12, %ymm26, %ymm26{%k3}
  vpmadd52huq %ymm18, %ymm23, %ymm20
  valignq $3, Lu_constants+1744(%rip){1to4}, %ymm25, %ymm12
  vpsubq %ymm6, %ymm22, %ymm22{%k4}
  vmovdqa64 %ymm16, %ymm18
  vpsraq $32, %ymm9, %ymm31
  vpaddq %ymm6, %ymm28, %ymm6
  vpsubq %ymm26, %ymm22, %ymm22{%k3}
  vmovdqu64 2752(%r14), %ymm28
  vpmadd52huq %ymm29, %ymm23, %ymm28
  vpsubq %ymm0, %ymm16, %ymm18{%k4}
  valignq $3, Lu_constants+1760(%rip){1to4}, %ymm22, %ymm23
  vpaddq %ymm26, %ymm6, %ymm6
  vpsubq %ymm23, %ymm6, %ymm6
  vmovdqu %ymm5, 2528(%r14)
  vpsraq $16, %ymm18, %ymm5
  vpsubq %ymm11, %ymm19, %ymm11
  vpsraq $16, %ymm10, %ymm19
  vpxorq %xmm26, %xmm26, %xmm26
  vpxorq %xmm29, %xmm29, %xmm29
  vpsubq %ymm23, %ymm22, %ymm10
  vpsraq $32, %ymm6, %ymm22
  vpaddq %ymm10, %ymm22, %ymm10
  vpxorq %xmm22, %xmm22, %xmm22
  vpsubq %ymm27, %ymm17, %ymm17{%k3}
  vpaddq %ymm16, %ymm0, %ymm0
  vpsubq %ymm12, %ymm25, %ymm16
  vpshufb %ymm7, %ymm18, %ymm18
  vpsubq %ymm12, %ymm3, %ymm3
  vpsraq $32, %ymm3, %ymm12
  vpxorq %xmm23, %xmm23, %xmm23
  vmovdqu64 %ymm24, 2752(%r14)
  vpbroadcastq 264(%r9), %ymm24
  vpaddq %ymm11, %ymm31, %ymm11
  valignq $3, Lu_constants+1752(%rip){1to4}, %ymm17, %ymm25
  vpaddq %ymm16, %ymm12, %ymm12
  vpshufb %ymm7, %ymm12, %ymm3{%k2}
  vpsubq %ymm25, %ymm17, %ymm16
  vpaddq %ymm5, %ymm14, %ymm17
  vpsubq %ymm25, %ymm8, %ymm5
  vpsraq $32, %ymm5, %ymm8
  vpaddq %ymm16, %ymm8, %ymm8
  vpshufb %ymm7, %ymm11, %ymm9{%k2}
  vpsrlq $16, %ymm8, %ymm14
  vpaddq %ymm14, %ymm9, %ymm9
  vpbroadcastq Lu_constants+336(%rip), %ymm14
  vpsubq %ymm9, %ymm14, %ymm16
  vpsrlq $16, %ymm10, %ymm25
  vpaddq %ymm25, %ymm3, %ymm3
  vpsubq %ymm3, %ymm16, %ymm16
  vpsrlq $16, %ymm11, %ymm11
  valignq $3, %ymm13, %ymm11, %ymm11
  vpbroadcastq 256(%r9), %ymm25
  vpxorq %xmm27, %xmm27, %xmm27
  vpbroadcastq 312(%r9), %ymm31
  valignq $3, %ymm29, %ymm19, %ymm19
  vpshufb %ymm7, %ymm8, %ymm5{%k2}
  vpaddq %ymm11, %ymm5, %ymm5
  vpbroadcastq 296(%r9), %ymm29
  vpmadd52luq %ymm29, %ymm1, %ymm27
  vpbroadcastq 304(%r9), %ymm8
  vpshufb %ymm7, %ymm10, %ymm6{%k2}
  vmovdqu %ymm3, 2592(%r14)
  vpaddq %ymm3, %ymm3, %ymm3
  vpaddq %ymm18, %ymm0, %ymm0
  vpbroadcastq 288(%r9), %ymm18
  vpmadd52huq %ymm18, %ymm4, %ymm26
  vpmadd52luq %ymm24, %ymm4, %ymm27
  vpsubq %ymm3, %ymm16, %ymm3
  vpmadd52luq %ymm29, %ymm4, %ymm22
  vpaddq Lu_wide+43360(%rip), %ymm3, %ymm16
  vpmadd52luq %ymm18, %ymm1, %ymm16
  vpaddq %ymm19, %ymm0, %ymm19
  vpbroadcastq 280(%r9), %ymm0
  vpmadd52luq %ymm0, %ymm17, %ymm27
  vpmadd52huq %ymm0, %ymm19, %ymm26
  vpmadd52huq %ymm8, %ymm17, %ymm26
  vmovdqu 2464(%r14), %ymm3
  vpmadd52huq %ymm31, %ymm17, %ymm23
  vpaddq %ymm5, %ymm5, %ymm10
  vpmadd52huq %ymm24, %ymm1, %ymm26
  vpsllq $4, %ymm26, %ymm11
  vmovdqu %ymm10, 320(%r9)
  vpmadd52luq %ymm31, %ymm19, %ymm27
  vpmadd52luq %ymm8, %ymm19, %ymm16
  vpbroadcastq 272(%r9), %ymm26
  vpxorq %xmm10, %xmm10, %xmm10
  vpmadd52huq %ymm26, %ymm19, %ymm10
  vpaddq %ymm11, %ymm27, %ymm11
  vpmadd52luq %ymm26, %ymm17, %ymm16
  vmovdqu %ymm5, 2624(%r14)
  vpaddq %ymm9, %ymm9, %ymm27
  vpmadd52luq %ymm31, %ymm17, %ymm22
  vpsubq %ymm5, %ymm14, %ymm5
  vpxorq %xmm14, %xmm14, %xmm14
  vpmadd52huq %ymm29, %ymm1, %ymm14
  vpmadd52huq %ymm24, %ymm4, %ymm14
  vpmadd52huq %ymm0, %ymm17, %ymm14
  vpmadd52huq %ymm31, %ymm19, %ymm14
  vpsllq $4, %ymm14, %ymm14
  vpaddq %ymm14, %ymm22, %ymm14
  vpmadd52huq %ymm25, %ymm1, %ymm10
  vpermq $147, %ymm11, %ymm11
  vmovdqu64 %ymm27, 352(%r9)
  vpmadd52huq %ymm29, %ymm4, %ymm23
  vpsllq $4, %ymm10, %ymm10
  vpmadd52luq %ymm25, %ymm4, %ymm16
  vpxorq %xmm22, %xmm22, %xmm22
  vpmadd52luq %ymm8, %ymm17, %ymm22
  vpxorq %xmm27, %xmm27, %xmm27
  vpxorq %xmm29, %xmm29, %xmm29
  vpsrlq $16, %ymm12, %ymm12
  vpmadd52luq %ymm24, %ymm1, %ymm22
  vpsllq $4, %ymm23, %ymm23
  vpermq $78, %ymm23, %ymm23
  vpermq $78, %ymm14, %ymm14
  vpbroadcastq 360(%r9), %ymm24
  vpxorq %xmm31, %xmm31, %xmm31
  vpmadd52huq %ymm18, %ymm1, %ymm27
  valignq $3, %ymm13, %ymm12, %ymm12
  vpaddq %ymm12, %ymm6, %ymm6
  vpaddq %ymm6, %ymm6, %ymm12
  vpmadd52huq %ymm8, %ymm19, %ymm27
  vpsubq %ymm6, %ymm5, %ymm5
  vpsubq %ymm12, %ymm5, %ymm5
  vpermq $78, %ymm3, %ymm8
  vpmadd52huq %ymm26, %ymm17, %ymm27
  vpmadd52huq %ymm25, %ymm4, %ymm27
  vpxorq %xmm17, %xmm17, %xmm17
  vpaddq %ymm10, %ymm16, %ymm10
  vpmadd52luq %ymm0, %ymm19, %ymm22
  vpxorq %xmm16, %xmm16, %xmm16
  vpsllq $4, %ymm27, %ymm0
  vpmadd52luq %ymm18, %ymm4, %ymm22
  vmovdqu64 2432(%r14), %ymm18
  vpaddq Lu_wide+43392(%rip), %ymm5, %ymm5
  vpmadd52luq %ymm26, %ymm19, %ymm5
  vpaddq %ymm23, %ymm10, %ymm10
  vpaddq %ymm0, %ymm22, %ymm0
  vpxorq %xmm19, %xmm19, %xmm19
  vpmadd52luq %ymm25, %ymm1, %ymm5
  vpaddq %ymm4, %ymm4, %ymm4
  vmovdqu64 Lu_wide+43456(%rip), %ymm22
  vpermq $56, %ymm3, %ymm16{%k5}
  vpaddq %ymm16, %ymm8, %ymm12
  vmovdqa64 %ymm16, %ymm25
  vpermq $147, %ymm0, %ymm26
  vpxorq %xmm27, %xmm27, %xmm27
  vpsubq %ymm8, %ymm16, %ymm25{%k4}
  vpxorq %xmm16, %xmm16, %xmm16
  vpmadd52luq %ymm24, %ymm18, %ymm17
  vmovdqu Lu_wide+43424(%rip), %ymm0
  vpsubq %ymm14, %ymm22, %ymm22{%k4}
  vpsraq $16, %ymm25, %ymm8
  valignq $3, %ymm27, %ymm8, %ymm8
  vpaddq %ymm14, %ymm5, %ymm5
  vmovdqu %ymm9, 2656(%r14)
  vpxorq %xmm27, %xmm27, %xmm27
  vpaddq %ymm11, %ymm10, %ymm9
  vpshufb %ymm7, %ymm25, %ymm10
  vpsraq $48, %ymm9, %ymm14
  vpermq $147, %ymm14, %ymm14
  vpxorq %xmm25, %xmm25, %xmm25
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq %ymm14, %ymm26, %ymm26{%k3}
  vmovdqu %ymm1, 512(%r9)
  vpsubq %ymm26, %ymm22, %ymm22{%k3}
  vpsubq %ymm23, %ymm0, %ymm0{%k4}
  valignq $3, Lu_constants+1776(%rip){1to4}, %ymm22, %ymm1
  vpsllq $4, %ymm2, %ymm2
  vpbroadcastq 352(%r9), %ymm23
  vpermq $56, %ymm18, %ymm19{%k5}
  vpermq $78, %ymm18, %ymm14
  vpsubq %ymm1, %ymm22, %ymm22
  vpsubq %ymm11, %ymm0, %ymm0{%k3}
  vpaddq %ymm26, %ymm5, %ymm5
  vpsubq %ymm1, %ymm5, %ymm1
  vpxorq %xmm26, %xmm26, %xmm26
  vpaddq %ymm10, %ymm12, %ymm5
  vpaddq %ymm19, %ymm14, %ymm10
  vpsubq %ymm14, %ymm19, %ymm19{%k4}
  vpshufb %ymm7, %ymm19, %ymm11
  vpaddq %ymm11, %ymm10, %ymm10
  vpaddq %ymm8, %ymm10, %ymm8
  vpsraq $32, %ymm1, %ymm10
  vpaddq %ymm22, %ymm10, %ymm10
  vpmadd52huq %ymm24, %ymm18, %ymm25
  vmovdqu %ymm4, 544(%r9)
  valignq $3, Lu_constants+1768(%rip){1to4}, %ymm0, %ymm4
  vpsubq %ymm4, %ymm9, %ymm9
  vpsubq %ymm4, %ymm0, %ymm0
  vpsraq $32, %ymm9, %ymm4
  vpaddq %ymm0, %ymm4, %ymm0
  vpshufb %ymm7, %ymm0, %ymm9{%k2}
  vpsrlq $16, %ymm10, %ymm4
  vpmadd52huq %ymm24, %ymm3, %ymm29
  vpaddq %ymm4, %ymm9, %ymm22
  vpsrlq $16, %ymm0, %ymm0
  valignq $3, %ymm13, %ymm0, %ymm0
  vpsraq $16, %ymm19, %ymm4
  vpshufb %ymm7, %ymm10, %ymm1{%k2}
  vpmadd52luq %ymm23, %ymm3, %ymm26
  vmovdqu64 Lu_wide+43488(%rip), %ymm19
  vpxorq %xmm9, %xmm9, %xmm9
  vpbroadcastq 328(%r9), %ymm10
  vpmadd52luq %ymm10, %ymm3, %ymm17
  vpbroadcastq 376(%r9), %ymm11
  vpaddq %ymm4, %ymm5, %ymm4
  vpaddq %ymm0, %ymm1, %ymm0
  vpmadd52huq %ymm10, %ymm18, %ymm27
  vpxorq %xmm1, %xmm1, %xmm1
  vpmadd52luq %ymm11, %ymm8, %ymm17
  vpmadd52huq %ymm10, %ymm3, %ymm25
  vpmadd52huq %ymm23, %ymm18, %ymm16
  vpbroadcastq 368(%r9), %ymm5
  vpmadd52luq %ymm11, %ymm4, %ymm31
  vpmadd52luq %ymm5, %ymm8, %ymm19
  vpmadd52luq %ymm10, %ymm18, %ymm26
  vpmadd52huq %ymm5, %ymm4, %ymm27
  vpxorq %xmm10, %xmm10, %xmm10
  vpbroadcastq 320(%r9), %ymm12
  vpermq $56, %ymm22, %ymm1{%k5}
  vpmadd52luq %ymm24, %ymm3, %ymm31
  vpbroadcastq 336(%r9), %ymm24
  vpmadd52huq %ymm24, %ymm4, %ymm16
  vpmadd52huq %ymm5, %ymm8, %ymm16
  vpmadd52huq %ymm11, %ymm4, %ymm29
  vpmadd52luq %ymm23, %ymm18, %ymm19
  vpmadd52luq %ymm5, %ymm4, %ymm26
  vpbroadcastq 552(%r9), %ymm5
  vpmadd52luq %ymm12, %ymm3, %ymm19
  vpbroadcastq 344(%r9), %ymm14
  vpmadd52luq %ymm14, %ymm4, %ymm17
  vpmadd52luq %ymm14, %ymm8, %ymm26
  vpmadd52huq %ymm14, %ymm4, %ymm25
  vpsllq $4, %ymm20, %ymm20
  vpmadd52huq %ymm14, %ymm8, %ymm27
  vpmadd52luq %ymm24, %ymm4, %ymm19
  vmovdqu Lu_wide+43520(%rip), %ymm4
  vpmadd52luq %ymm24, %ymm8, %ymm4
  vpmadd52huq %ymm11, %ymm8, %ymm25
  vpermq $56, %ymm0, %ymm10{%k5}
  vmovdqa64 %ymm10, %ymm11
  vpermq $78, %ymm0, %ymm14
  vpmadd52huq %ymm12, %ymm18, %ymm9
  vpmadd52luq %ymm12, %ymm18, %ymm4
  vpbroadcastq 544(%r9), %ymm18
  vpsubq %ymm14, %ymm10, %ymm11{%k4}
  vpmadd52luq %ymm18, %ymm22, %ymm26
  vpmadd52huq %ymm12, %ymm3, %ymm16
  vpmadd52huq %ymm23, %ymm3, %ymm27
  vpsllq $4, %ymm30, %ymm3
  vpmadd52luq %ymm5, %ymm0, %ymm17
  vpaddq 2496(%r14), %ymm2, %ymm2
  vpmadd52huq %ymm18, %ymm0, %ymm16
  vpmadd52luq %ymm18, %ymm0, %ymm19
  vpmadd52luq %ymm5, %ymm22, %ymm31
  vpmadd52huq %ymm24, %ymm8, %ymm9
  vpsllq $4, %ymm28, %ymm8
  vpbroadcastq 536(%r9), %ymm23
  vpbroadcastq 560(%r9), %ymm24
  vpaddq %ymm10, %ymm14, %ymm10
  vpshufb %ymm7, %ymm11, %ymm12
  vpmadd52huq %ymm5, %ymm0, %ymm25
  vpaddq %ymm12, %ymm10, %ymm10
  vpbroadcastq 512(%r9), %ymm28
  vpmadd52huq %ymm5, %ymm22, %ymm29
  vpermq $78, %ymm22, %ymm5
  vpaddq %ymm1, %ymm5, %ymm12
  vpsubq %ymm5, %ymm1, %ymm1{%k4}
  vpsraq $16, %ymm1, %ymm30
  vpshufb %ymm7, %ymm1, %ymm1
  vpxorq %xmm5, %xmm5, %xmm5
  vpbroadcastq 520(%r9), %ymm14
  vpmadd52luq %ymm14, %ymm22, %ymm17
  valignq $3, %ymm5, %ymm30, %ymm5
  vpaddq %ymm5, %ymm10, %ymm30
  vpmadd52huq %ymm14, %ymm0, %ymm27
  vpsraq $16, %ymm11, %ymm5
  vpaddq %ymm1, %ymm12, %ymm1
  vpaddq %ymm5, %ymm1, %ymm1
  vpmadd52luq %ymm23, %ymm1, %ymm17
  vpmadd52huq %ymm18, %ymm22, %ymm27
  vpbroadcastq 528(%r9), %ymm18
  vpmadd52luq %ymm24, %ymm1, %ymm26
  vpmadd52huq %ymm24, %ymm1, %ymm27
  vpbroadcastq 568(%r9), %ymm10
  vpmadd52huq %ymm14, %ymm22, %ymm25
  vpmadd52luq %ymm28, %ymm22, %ymm19
  vpmadd52huq %ymm28, %ymm0, %ymm9
  vpmadd52huq %ymm18, %ymm30, %ymm9
  vpmadd52luq %ymm24, %ymm30, %ymm19
  vpmadd52huq %ymm10, %ymm1, %ymm29
  vpmadd52huq %ymm23, %ymm30, %ymm27
  vpsllq $4, %ymm15, %ymm5
  vpaddq 2528(%r14), %ymm5, %ymm5
  vpmadd52huq %ymm28, %ymm22, %ymm16
  vpmadd52huq %ymm24, %ymm30, %ymm16
  vpmadd52luq %ymm18, %ymm1, %ymm19
  vpmadd52huq %ymm18, %ymm1, %ymm16
  vpaddq %ymm8, %ymm21, %ymm8
  vpsllq $4, %ymm16, %ymm11
  vpermq $147, %ymm5, %ymm16
  vpermq $78, %ymm3, %ymm3
  vpmadd52luq %ymm10, %ymm1, %ymm31
  vmovdqu64 Lu_wide+43552(%rip), %ymm21
  vpmadd52luq %ymm10, %ymm30, %ymm17
  vpmadd52huq %ymm23, %ymm1, %ymm25
  vpsllq $4, %ymm29, %ymm12
  vpaddq %ymm3, %ymm8, %ymm8
  vpsllq $4, %ymm27, %ymm15
  vmovdqa64 %ymm1, %ymm5
  vpsllq $4, %ymm9, %ymm1
  vpaddq %ymm1, %ymm19, %ymm1
  vpmadd52huq %ymm10, %ymm30, %ymm25
  vpaddq 2752(%r14), %ymm20, %ymm9
  vpermq $147, %ymm9, %ymm9
  vpermq $78, %ymm12, %ymm10
  vpaddq %ymm10, %ymm1, %ymm1
  vpaddq %ymm9, %ymm8, %ymm8
  vpsraq $48, %ymm8, %ymm12
  vpermq $147, %ymm12, %ymm12
  vpaddq %ymm12, %ymm16, %ymm16{%k3}
  vpsllq $4, %ymm25, %ymm12
  vpsubq %ymm3, %ymm21, %ymm21{%k4}
  vpsubq %ymm9, %ymm21, %ymm21{%k3}
  vpaddq %ymm15, %ymm17, %ymm3
  vpermq $147, %ymm3, %ymm3
  vpaddq %ymm12, %ymm31, %ymm9
  vpermq $78, %ymm2, %ymm2
  vpmadd52luq %ymm28, %ymm0, %ymm4
  vpaddq 2784(%r14), %ymm2, %ymm12
  vpermq $78, %ymm9, %ymm9
  vpmadd52luq %ymm23, %ymm30, %ymm26
  vpmadd52luq %ymm18, %ymm30, %ymm4
  vmovdqu64 Lu_wide+43584(%rip), %ymm17
  vpaddq Lu_wide+43680(%rip), %ymm0, %ymm15
  vpmadd52luq %ymm14, %ymm0, %ymm26
  vmovdqu64 Lu_wide+43616(%rip), %ymm18
  vpsubq %ymm2, %ymm18, %ymm18{%k4}
  vpsubq %ymm16, %ymm18, %ymm18{%k3}
  vpaddq %ymm3, %ymm1, %ymm1
  vpaddq %ymm9, %ymm4, %ymm2
  vpaddq 2592(%r14), %ymm22, %ymm14
  vmovdqu64 Lu_wide+43648(%rip), %ymm19
  vpsraq $48, %ymm1, %ymm4
  valignq $3, Lu_constants+1784(%rip){1to4}, %ymm21, %ymm20
  vpsubq %ymm20, %ymm21, %ymm21
  vpermq $147, %ymm4, %ymm4
  vpsubq %ymm20, %ymm8, %ymm8
  vpsraq $32, %ymm8, %ymm20
  vpsubq %ymm9, %ymm19, %ymm19{%k4}
  vpaddq %ymm11, %ymm26, %ymm9
  vpermq $147, %ymm9, %ymm23
  vpaddq %ymm4, %ymm23, %ymm23{%k3}
  vpsubq %ymm23, %ymm19, %ymm19{%k3}
  vpaddq Lu_constants+312(%rip){1to4}, %ymm22, %ymm9
  vpsubq 2624(%r14), %ymm15, %ymm4
  vmovdqu %ymm4, 192(%r9)
  vpaddq %ymm16, %ymm12, %ymm11
  vpaddq %ymm6, %ymm0, %ymm6
  vmovdqa64 %ymm30, %ymm4
  vpaddq %ymm21, %ymm20, %ymm12
  valignq $3, Lu_constants+1808(%rip){1to4}, %ymm19, %ymm15
  valignq $3, Lu_constants+1800(%rip){1to4}, %ymm18, %ymm16
  vpsubq %ymm16, %ymm11, %ymm11
  vpaddq %ymm23, %ymm2, %ymm2
  vpsubq %ymm10, %ymm17, %ymm17{%k4}
  vpsubq %ymm3, %ymm17, %ymm17{%k3}
  vpsubq %ymm15, %ymm2, %ymm10
  vmovdqu %ymm6, 0(%r9)
  vpsubq 2656(%r14), %ymm9, %ymm2
  vpsubq %ymm16, %ymm18, %ymm6
  vpsraq $32, %ymm11, %ymm9
  vmovdqu %ymm2, 224(%r9)
  valignq $3, Lu_constants+1792(%rip){1to4}, %ymm17, %ymm2
  vpsubq %ymm2, %ymm1, %ymm1
  vpsraq $32, %ymm1, %ymm3
  vpsrlq $16, %ymm12, %ymm16
  valignq $3, %ymm13, %ymm16, %ymm16
  vpsraq $32, %ymm10, %ymm18
  vpsubq %ymm15, %ymm19, %ymm15
  vpaddq %ymm15, %ymm18, %ymm15
  vpsubq %ymm2, %ymm17, %ymm2
  vpaddq %ymm2, %ymm3, %ymm17
  vmovdqa64 %ymm22, %ymm3
  vmovdqu %ymm14, 32(%r9)
  vmovdqa64 %ymm0, %ymm2
  vpshufb %ymm7, %ymm15, %ymm10{%k2}
  vpsrlq $16, %ymm17, %ymm0
  valignq $3, %ymm13, %ymm0, %ymm0
  vpshufb %ymm7, %ymm17, %ymm1{%k2}
  vpshufb %ymm7, %ymm12, %ymm8{%k2}
  vpaddq %ymm6, %ymm9, %ymm6
  vpsrlq $16, %ymm6, %ymm9
  vpshufb %ymm7, %ymm6, %ymm11{%k2}
  vpaddq %ymm9, %ymm8, %ymm6
  vmovdqu %ymm6, 160(%r9)
  vpaddq %ymm0, %ymm10, %ymm0
  vmovdqa64 %ymm0, %ymm17
  vpaddq %ymm16, %ymm11, %ymm0
  vmovdqa64 %ymm17, %ymm16
  vmovdqu64 %ymm16, 64(%r9)
  vmovdqu %ymm0, 128(%r9)
  vpsrlq $16, %ymm15, %ymm6
  vmovdqa64 %ymm16, %ymm0
  vpaddq %ymm6, %ymm1, %ymm16
  vmovdqa64 %ymm16, %ymm1
  vmovdqu %ymm1, 96(%r9)
  vmovdqa64 %ymm16, %ymm1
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
Lu_ifma384lanes27:
  vpermq $170, 224(%rsi), %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vpermq $170, 192(%rsi), %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpermq $170, 160(%rsi), %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpermq $170, 128(%rsi), %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vpermq $170, 96(%rsi), %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vpermq $170, 64(%rsi), %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpermq $170, 32(%rsi), %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vpermq $170, 0(%rsi), %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  ret
  .p2align 4
Lu_ifma384lanes28:
  movl $0x44, %eax
  kmovw %eax, %k1
  movl $0x88, %eax
  kmovw %eax, %k3
  movl $0x11, %eax
  kmovw %eax, %k4
  vpbroadcastq 232(%rsi), %ymm0
  vpbroadcastq Lu_constants+312(%rip), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq 240(%rsi){1to4}, %ymm1, %ymm0{%k1}
  vpaddq 248(%rsi){1to4}, %ymm1, %ymm0{%k3}
  vpbroadcastq 224(%rsi), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpbroadcastq 240(%rdx), %ymm4
  vpaddq %ymm4, %ymm4, %ymm5
  vpaddq %ymm4, %ymm5, %ymm5
  vpaddq %ymm3, %ymm2, %ymm3
  vpaddq %ymm5, %ymm3, %ymm3
  vpaddq %ymm1, %ymm3, %ymm0{%k4}
  vpaddq 200(%rsi){1to4}, %ymm1, %ymm3
  vpaddq 208(%rsi){1to4}, %ymm1, %ymm3{%k1}
  vpaddq 216(%rsi){1to4}, %ymm1, %ymm3{%k3}
  vpbroadcastq 192(%rsi), %ymm5
  vpaddq %ymm5, %ymm5, %ymm6
  vpbroadcastq 208(%rdx), %ymm7
  vpaddq %ymm7, %ymm7, %ymm8
  vpaddq %ymm7, %ymm8, %ymm8
  vpaddq %ymm6, %ymm5, %ymm6
  vpaddq %ymm8, %ymm6, %ymm6
  vpaddq %ymm1, %ymm6, %ymm3{%k4}
  vpaddq 168(%rsi){1to4}, %ymm1, %ymm6
  vpaddq 176(%rsi){1to4}, %ymm1, %ymm6{%k1}
  vpaddq 184(%rsi){1to4}, %ymm1, %ymm6{%k3}
  vpbroadcastq 160(%rsi), %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpbroadcastq 176(%rdx), %ymm10
  vpaddq %ymm10, %ymm10, %ymm11
  vpaddq %ymm10, %ymm11, %ymm11
  vpaddq %ymm9, %ymm8, %ymm9
  vpaddq %ymm11, %ymm9, %ymm9
  vpaddq %ymm1, %ymm9, %ymm6{%k4}
  vpaddq 136(%rsi){1to4}, %ymm1, %ymm9
  vpaddq 144(%rsi){1to4}, %ymm1, %ymm9{%k1}
  vpaddq 152(%rsi){1to4}, %ymm1, %ymm9{%k3}
  vpbroadcastq 128(%rsi), %ymm11
  vpaddq %ymm11, %ymm11, %ymm12
  vpbroadcastq 144(%rdx), %ymm13
  vpaddq %ymm13, %ymm13, %ymm14
  vpaddq %ymm13, %ymm14, %ymm14
  vpaddq %ymm12, %ymm11, %ymm12
  vpaddq %ymm14, %ymm12, %ymm12
  vpaddq %ymm1, %ymm12, %ymm9{%k4}
  vpaddq 104(%rsi){1to4}, %ymm1, %ymm12
  vpaddq 112(%rsi){1to4}, %ymm1, %ymm12{%k1}
  vpaddq 120(%rsi){1to4}, %ymm1, %ymm12{%k3}
  vpbroadcastq 96(%rsi), %ymm14
  vpaddq %ymm14, %ymm14, %ymm15
  vpbroadcastq 112(%rdx), %ymm16
  vpaddq %ymm16, %ymm16, %ymm17
  vpaddq %ymm16, %ymm17, %ymm17
  vpaddq %ymm15, %ymm14, %ymm15
  vpaddq %ymm17, %ymm15, %ymm15
  vpaddq %ymm1, %ymm15, %ymm12{%k4}
  vpbroadcastq 72(%rsi), %ymm15
  vpbroadcastq Lu_constants+1472(%rip), %ymm17
  vpaddq %ymm17, %ymm15, %ymm15
  vpaddq 80(%rsi){1to4}, %ymm17, %ymm15{%k1}
  vpaddq 88(%rsi){1to4}, %ymm17, %ymm15{%k3}
  vpbroadcastq 64(%rsi), %ymm18
  vpaddq %ymm18, %ymm18, %ymm19
  vpbroadcastq 80(%rdx), %ymm20
  vpaddq %ymm20, %ymm20, %ymm21
  vpaddq %ymm20, %ymm21, %ymm21
  vpaddq %ymm19, %ymm18, %ymm19
  vpaddq %ymm21, %ymm19, %ymm19
  vpaddq %ymm17, %ymm19, %ymm15{%k4}
  vpbroadcastq 40(%rsi), %ymm17
  vpbroadcastq Lu_constants+288(%rip), %ymm19
  vpaddq %ymm19, %ymm17, %ymm17
  vpaddq 48(%rsi){1to4}, %ymm19, %ymm17{%k1}
  vpaddq 56(%rsi){1to4}, %ymm19, %ymm17{%k3}
  vpbroadcastq 32(%rsi), %ymm21
  vpaddq %ymm21, %ymm21, %ymm22
  vpbroadcastq 48(%rdx), %ymm23
  vpaddq %ymm23, %ymm23, %ymm24
  vpaddq %ymm23, %ymm24, %ymm24
  vpaddq %ymm22, %ymm21, %ymm22
  vpaddq %ymm24, %ymm22, %ymm22
  vpaddq %ymm19, %ymm22, %ymm17{%k4}
  vpbroadcastq 8(%rsi), %ymm22
  vpbroadcastq Lu_constants+1464(%rip), %ymm24
  vpaddq %ymm24, %ymm22, %ymm22
  vpaddq 16(%rsi){1to4}, %ymm24, %ymm22{%k1}
  vpaddq 24(%rsi){1to4}, %ymm24, %ymm22{%k3}
  vpbroadcastq 0(%rsi), %ymm25
  vpaddq %ymm25, %ymm25, %ymm26
  vpbroadcastq 16(%rdx), %ymm27
  vpaddq %ymm27, %ymm27, %ymm28
  vpaddq %ymm27, %ymm28, %ymm28
  vpaddq %ymm26, %ymm25, %ymm26
  vpaddq %ymm28, %ymm26, %ymm26
  vpaddq %ymm24, %ymm26, %ymm22{%k4}
  vpsrlq $48, %ymm0, %ymm24
  vpandq %ymm19, %ymm0, %ymm0
  vpaddq %ymm24, %ymm22, %ymm22
  vpsllq $32, %ymm24, %ymm26
  vpsubq %ymm26, %ymm22, %ymm22
  vpaddq %ymm24, %ymm15, %ymm15
  vpaddq %ymm26, %ymm15, %ymm15
  vpsrlq $48, %ymm3, %ymm24
  vpaddq %ymm24, %ymm0, %ymm0
  vpandq %ymm19, %ymm3, %ymm3
  vpsrlq $48, %ymm6, %ymm24
  vpaddq %ymm24, %ymm3, %ymm3
  vpandq %ymm19, %ymm6, %ymm6
  vpsrlq $48, %ymm9, %ymm24
  vpaddq %ymm24, %ymm6, %ymm6
  vpandq %ymm19, %ymm9, %ymm9
  vpsrlq $48, %ymm12, %ymm24
  vpaddq %ymm24, %ymm9, %ymm9
  vpandq %ymm19, %ymm12, %ymm12
  vpsrlq $48, %ymm15, %ymm24
  vpaddq %ymm24, %ymm12, %ymm12
  vpandq %ymm19, %ymm15, %ymm15
  vpsrlq $48, %ymm17, %ymm24
  vpaddq %ymm24, %ymm15, %ymm15
  vpandq %ymm19, %ymm17, %ymm17
  vpsrlq $48, %ymm22, %ymm24
  vpaddq %ymm24, %ymm17, %ymm17
  vpandq %ymm19, %ymm22, %ymm19
  vpbroadcastq Lu_constants+328(%rip), %ymm22
  vpaddq %ymm22, %ymm2, %ymm2
  vmovdqu64 224(%rsi), %ymm24
  vpsubq %ymm4, %ymm2, %ymm24{%k4}
  vpaddq %ymm22, %ymm5, %ymm2
  vmovdqu 192(%rsi), %ymm4
  vpsubq %ymm7, %ymm2, %ymm4{%k4}
  vpaddq %ymm22, %ymm8, %ymm2
  vmovdqu 160(%rsi), %ymm5
  vpsubq %ymm10, %ymm2, %ymm5{%k4}
  vpaddq %ymm22, %ymm11, %ymm2
  vmovdqu 128(%rsi), %ymm7
  vpsubq %ymm13, %ymm2, %ymm7{%k4}
  vpaddq %ymm22, %ymm14, %ymm2
  vmovdqu 96(%rsi), %ymm8
  vpsubq %ymm16, %ymm2, %ymm8{%k4}
  vpaddq Lu_constants+320(%rip){1to4}, %ymm18, %ymm2
  vmovdqu 64(%rsi), %ymm10
  vpsubq %ymm20, %ymm2, %ymm10{%k4}
  vpaddq %ymm1, %ymm21, %ymm1
  vmovdqu 32(%rsi), %ymm2
  vpsubq %ymm23, %ymm1, %ymm2{%k4}
  vpaddq Lu_constants+304(%rip){1to4}, %ymm25, %ymm1
  vmovdqu 0(%rsi), %ymm11
  vpsubq %ymm27, %ymm1, %ymm11{%k4}
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu64 %ymm3, 192(%rdi)
  vmovdqu64 %ymm6, 160(%rdi)
  vmovdqu64 %ymm9, 128(%rdi)
  vmovdqu64 %ymm12, 96(%rdi)
  vmovdqu64 %ymm15, 64(%rdi)
  vmovdqu64 %ymm17, 32(%rdi)
  vmovdqu64 %ymm19, 0(%rdi)
  vmovdqu64 %ymm24, 224(%rbx)
  vmovdqu64 %ymm4, 192(%rbx)
  vmovdqu64 %ymm5, 160(%rbx)
  vmovdqu64 %ymm7, 128(%rbx)
  vmovdqu64 %ymm8, 96(%rbx)
  vmovdqu64 %ymm10, 64(%rbx)
  vmovdqu64 %ymm2, 32(%rbx)
  vmovdqu64 %ymm11, 0(%rbx)
  ret
  .p2align 4
Lu_ifma384lanes29:
  movl $0x22, %eax
  kmovw %eax, %k1
  movl $0xcc, %eax
  kmovw %eax, %k3
  vmovdqu 224(%rsi), %ymm0
  vpblendmq 224(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 232(%rsi){1to4}, %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpblendmq 192(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 200(%rsi){1to4}, %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpblendmq 160(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 168(%rsi){1to4}, %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpblendmq 128(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 136(%rsi){1to4}, %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpblendmq 96(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 104(%rsi){1to4}, %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpblendmq 64(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 72(%rsi){1to4}, %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpblendmq 32(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 40(%rsi){1to4}, %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 32(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpblendmq 0(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 8(%rsi){1to4}, %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 0(%rdi)
  nop
  ret
  .p2align 4
Lu_ifma384lanes30:
  vpermq $84, 224(%rsi), %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vpermq $84, 192(%rsi), %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpermq $84, 160(%rsi), %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpermq $84, 128(%rsi), %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vpermq $84, 96(%rsi), %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vpermq $84, 64(%rsi), %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpermq $84, 32(%rsi), %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vpermq $84, 0(%rsi), %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  ret
  .p2align 4
Lu_ifma384lanes31:
  vmovdqu 224(%rsi), %ymm0
  vpermq $85, %ymm0, %ymm1
  vpbroadcastq Lu_constants+328(%rip), %ymm2
  vpaddq %ymm2, %ymm1, %ymm3
  vpaddq %ymm1, %ymm3, %ymm3
  vpaddq %ymm1, %ymm3, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu 192(%rsi), %ymm1
  vpermq $85, %ymm1, %ymm3
  vpaddq %ymm3, %ymm2, %ymm4
  vpaddq %ymm3, %ymm4, %ymm4
  vpaddq %ymm3, %ymm4, %ymm3
  vpermq $0, %ymm1, %ymm1
  vpsubq %ymm1, %ymm3, %ymm1
  vmovdqu 160(%rsi), %ymm3
  vpermq $85, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm5
  vpaddq %ymm4, %ymm5, %ymm5
  vpaddq %ymm4, %ymm5, %ymm4
  vpermq $0, %ymm3, %ymm3
  vpsubq %ymm3, %ymm4, %ymm3
  vmovdqu 128(%rsi), %ymm4
  vpermq $85, %ymm4, %ymm5
  vpaddq %ymm5, %ymm2, %ymm6
  vpaddq %ymm5, %ymm6, %ymm6
  vpaddq %ymm5, %ymm6, %ymm5
  vpermq $0, %ymm4, %ymm4
  vpsubq %ymm4, %ymm5, %ymm4
  vmovdqu 96(%rsi), %ymm5
  vpermq $85, %ymm5, %ymm6
  vpaddq %ymm6, %ymm2, %ymm2
  vpaddq %ymm6, %ymm2, %ymm2
  vpaddq %ymm6, %ymm2, %ymm2
  vpermq $0, %ymm5, %ymm5
  vpsubq %ymm5, %ymm2, %ymm2
  vmovdqu 64(%rsi), %ymm5
  vpermq $85, %ymm5, %ymm6
  vpaddq Lu_constants+320(%rip){1to4}, %ymm6, %ymm7
  vpaddq %ymm6, %ymm7, %ymm7
  vpaddq %ymm6, %ymm7, %ymm6
  vpermq $0, %ymm5, %ymm5
  vpsubq %ymm5, %ymm6, %ymm5
  vmovdqu 32(%rsi), %ymm6
  vpermq $85, %ymm6, %ymm7
  vpaddq Lu_constants+312(%rip){1to4}, %ymm7, %ymm8
  vpaddq %ymm7, %ymm8, %ymm8
  vpaddq %ymm7, %ymm8, %ymm7
  vpermq $0, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm6
  vmovdqu 0(%rsi), %ymm7
  vpermq $85, %ymm7, %ymm8
  vpaddq Lu_constants+304(%rip){1to4}, %ymm8, %ymm9
  vpaddq %ymm8, %ymm9, %ymm9
  vpaddq %ymm8, %ymm9, %ymm8
  vpermq $0, %ymm7, %ymm7
  vpsubq %ymm7, %ymm8, %ymm7
  vpsrlq $48, %ymm0, %ymm8
  vpbroadcastq Lu_constants+288(%rip), %ymm9
  vpandq %ymm9, %ymm0, %ymm0
  vpaddq %ymm8, %ymm7, %ymm7
  vpsllq $32, %ymm8, %ymm10
  vpsubq %ymm10, %ymm7, %ymm7
  vpaddq %ymm8, %ymm5, %ymm5
  vpaddq %ymm10, %ymm5, %ymm5
  vpsrlq $48, %ymm1, %ymm8
  vpaddq %ymm8, %ymm0, %ymm0
  vpandq %ymm9, %ymm1, %ymm1
  vpsrlq $48, %ymm3, %ymm8
  vpaddq %ymm8, %ymm1, %ymm1
  vpandq %ymm9, %ymm3, %ymm3
  vpsrlq $48, %ymm4, %ymm8
  vpaddq %ymm8, %ymm3, %ymm3
  vpandq %ymm9, %ymm4, %ymm4
  vpsrlq $48, %ymm2, %ymm8
  vpaddq %ymm8, %ymm4, %ymm4
  vpandq %ymm9, %ymm2, %ymm2
  vpsrlq $48, %ymm5, %ymm8
  vpaddq %ymm8, %ymm2, %ymm2
  vpandq %ymm9, %ymm5, %ymm5
  vpsrlq $48, %ymm6, %ymm8
  vpaddq %ymm8, %ymm5, %ymm5
  vpandq %ymm9, %ymm6, %ymm6
  vpsrlq $48, %ymm7, %ymm8
  vpaddq %ymm8, %ymm6, %ymm6
  vpandq %ymm9, %ymm7, %ymm7
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu64 %ymm1, 192(%rdi)
  vmovdqu64 %ymm3, 160(%rdi)
  vmovdqu64 %ymm4, 128(%rdi)
  vmovdqu64 %ymm2, 96(%rdi)
  vmovdqu64 %ymm5, 64(%rdi)
  vmovdqu64 %ymm6, 32(%rdi)
  vmovdqu64 %ymm7, 0(%rdi)
  ret
  .p2align 4
Lu_ifma384lanes32:
  movl $0xee, %eax
  kmovw %eax, %k1
  vmovdqu 224(%rdx), %ymm0
  vpblendmq 224(%rsi){1to4}, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 192(%rdx), %ymm0
  vpblendmq 192(%rsi){1to4}, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 160(%rdx), %ymm0
  vpblendmq 160(%rsi){1to4}, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 128(%rdx), %ymm0
  vpblendmq 128(%rsi){1to4}, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 96(%rdx), %ymm0
  vpblendmq 96(%rsi){1to4}, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 64(%rdx), %ymm0
  vpblendmq 64(%rsi){1to4}, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 32(%rdx), %ymm0
  vpblendmq 32(%rsi){1to4}, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 32(%rdi)
  vmovdqu 0(%rdx), %ymm0
  vpblendmq 0(%rsi){1to4}, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 0(%rdi)
  nop
  ret
  .p2align 4
Lu_ifma384lanes33:
  movl $0x22, %eax
  kmovw %eax, %k1
  movl $0x88, %eax
  kmovw %eax, %k3
  movl $0x44, %eax
  kmovw %eax, %k4
  vmovdqu 224(%rsi), %ymm0
  vpblendmq 224(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 248(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm0{%k3}
  vpbroadcastq 240(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpbroadcastq Lu_constants+328(%rip), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpsubq 240(%rdx){1to4}, %ymm1, %ymm0{%k4}
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpblendmq 192(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 216(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm0{%k3}
  vpbroadcastq 208(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vpsubq 208(%rdx){1to4}, %ymm1, %ymm0{%k4}
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpblendmq 160(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 184(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm0{%k3}
  vpbroadcastq 176(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vpsubq 176(%rdx){1to4}, %ymm1, %ymm0{%k4}
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpblendmq 128(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 152(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm0{%k3}
  vpbroadcastq 144(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vpsubq 144(%rdx){1to4}, %ymm1, %ymm0{%k4}
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpblendmq 96(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 120(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm0{%k3}
  vpbroadcastq 112(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vpsubq 112(%rdx){1to4}, %ymm1, %ymm0{%k4}
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpblendmq 64(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 88(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm0{%k3}
  vpbroadcastq 80(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq Lu_constants+320(%rip){1to4}, %ymm1, %ymm1
  vpsubq 80(%rdx){1to4}, %ymm1, %ymm0{%k4}
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpblendmq 32(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 56(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm0{%k3}
  vpbroadcastq 48(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq Lu_constants+312(%rip){1to4}, %ymm1, %ymm1
  vpsubq 48(%rdx){1to4}, %ymm1, %ymm0{%k4}
  vmovdqu64 %ymm0, 32(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpblendmq 0(%rcx), %ymm0, %ymm0{%k1}
  vpbroadcastq 24(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm0{%k3}
  vpbroadcastq 16(%rsi), %ymm1
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq Lu_constants+304(%rip){1to4}, %ymm1, %ymm1
  vpsubq 16(%rdx){1to4}, %ymm1, %ymm0{%k4}
  vmovdqu64 %ymm0, 0(%rdi)
  ret
  .p2align 4
Lu_ifma384lanes34:
  movl $0x22, %eax
  kmovw %eax, %k1
  movl $0x44, %eax
  kmovw %eax, %k3
  movl $0x88, %eax
  kmovw %eax, %k4
  vpbroadcastq 232(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq Lu_constants+328(%rip), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpbroadcastq 240(%rdx), %ymm2
  vmovdqu 224(%rcx), %ymm3
  vpsubq %ymm2, %ymm0, %ymm3{%k1}
  vpbroadcastq 240(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm3{%k3}
  vpbroadcastq 248(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm3{%k4}
  vmovdqu64 %ymm3, 224(%rdi)
  vpbroadcastq 200(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpbroadcastq 208(%rdx), %ymm2
  vmovdqu 192(%rcx), %ymm3
  vpsubq %ymm2, %ymm0, %ymm3{%k1}
  vpbroadcastq 208(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm3{%k3}
  vpbroadcastq 216(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm3{%k4}
  vmovdqu64 %ymm3, 192(%rdi)
  vpbroadcastq 168(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpbroadcastq 176(%rdx), %ymm2
  vmovdqu 160(%rcx), %ymm3
  vpsubq %ymm2, %ymm0, %ymm3{%k1}
  vpbroadcastq 176(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm3{%k3}
  vpbroadcastq 184(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm3{%k4}
  vmovdqu64 %ymm3, 160(%rdi)
  vpbroadcastq 136(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpbroadcastq 144(%rdx), %ymm2
  vmovdqu 128(%rcx), %ymm3
  vpsubq %ymm2, %ymm0, %ymm3{%k1}
  vpbroadcastq 144(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm3{%k3}
  vpbroadcastq 152(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm3{%k4}
  vmovdqu64 %ymm3, 128(%rdi)
  vpbroadcastq 104(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpbroadcastq 112(%rdx), %ymm2
  vmovdqu 96(%rcx), %ymm3
  vpsubq %ymm2, %ymm0, %ymm3{%k1}
  vpbroadcastq 112(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm3{%k3}
  vpbroadcastq 120(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm3{%k4}
  vmovdqu64 %ymm3, 96(%rdi)
  vpbroadcastq 72(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq Lu_constants+320(%rip), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpbroadcastq 80(%rdx), %ymm2
  vmovdqu 64(%rcx), %ymm3
  vpsubq %ymm2, %ymm0, %ymm3{%k1}
  vpbroadcastq 80(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm3{%k3}
  vpbroadcastq 88(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm3{%k4}
  vmovdqu64 %ymm3, 64(%rdi)
  vpbroadcastq 40(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq Lu_constants+312(%rip), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpbroadcastq 48(%rdx), %ymm2
  vmovdqu 32(%rcx), %ymm3
  vpsubq %ymm2, %ymm0, %ymm3{%k1}
  vpbroadcastq 48(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm3{%k3}
  vpbroadcastq 56(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm3{%k4}
  vmovdqu64 %ymm3, 32(%rdi)
  vpbroadcastq 8(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpbroadcastq Lu_constants+304(%rip), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpbroadcastq 16(%rdx), %ymm2
  vmovdqu 0(%rcx), %ymm3
  vpsubq %ymm2, %ymm0, %ymm3{%k1}
  vpbroadcastq 16(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm3{%k3}
  vpbroadcastq 24(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm3{%k4}
  vmovdqu64 %ymm3, 0(%rdi)
  nop
  nop
  nop
  nop
  ret
  .p2align 4
Lu_ifma384lanes35:
  movl $0x22, %eax
  kmovw %eax, %k1
  movl $0x44, %eax
  kmovw %eax, %k3
  movl $0x88, %eax
  kmovw %eax, %k4
  vpbroadcastq 224(%rsi), %ymm0
  vpbroadcastq Lu_constants+312(%rip), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq 232(%rsi){1to4}, %ymm1, %ymm0{%k1}
  vpbroadcastq 240(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm0{%k3}
  vpbroadcastq 248(%rsi), %ymm3
  vpbroadcastq Lu_constants+328(%rip), %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpsubq %ymm2, %ymm3, %ymm0{%k4}
  vpaddq 192(%rsi){1to4}, %ymm1, %ymm2
  vpaddq 200(%rsi){1to4}, %ymm1, %ymm2{%k1}
  vpbroadcastq 208(%rsi), %ymm3
  vpaddq %ymm3, %ymm1, %ymm2{%k3}
  vpaddq 216(%rsi){1to4}, %ymm4, %ymm5
  vpsubq %ymm3, %ymm5, %ymm2{%k4}
  vpaddq 160(%rsi){1to4}, %ymm1, %ymm3
  vpaddq 168(%rsi){1to4}, %ymm1, %ymm3{%k1}
  vpbroadcastq 176(%rsi), %ymm5
  vpaddq %ymm5, %ymm1, %ymm3{%k3}
  vpaddq 184(%rsi){1to4}, %ymm4, %ymm6
  vpsubq %ymm5, %ymm6, %ymm3{%k4}
  vpaddq 128(%rsi){1to4}, %ymm1, %ymm5
  vpaddq 136(%rsi){1to4}, %ymm1, %ymm5{%k1}
  vpbroadcastq 144(%rsi), %ymm6
  vpaddq %ymm6, %ymm1, %ymm5{%k3}
  vpaddq 152(%rsi){1to4}, %ymm4, %ymm7
  vpsubq %ymm6, %ymm7, %ymm5{%k4}
  vpaddq 96(%rsi){1to4}, %ymm1, %ymm6
  vpaddq 104(%rsi){1to4}, %ymm1, %ymm6{%k1}
  vpbroadcastq 112(%rsi), %ymm7
  vpaddq %ymm7, %ymm1, %ymm6{%k3}
  vpaddq 120(%rsi){1to4}, %ymm4, %ymm4
  vpsubq %ymm7, %ymm4, %ymm6{%k4}
  vpbroadcastq 64(%rsi), %ymm4
  vpbroadcastq Lu_constants+1472(%rip), %ymm7
  vpaddq %ymm7, %ymm4, %ymm4
  vpaddq 72(%rsi){1to4}, %ymm7, %ymm4{%k1}
  vpbroadcastq 80(%rsi), %ymm8
  vpaddq %ymm8, %ymm7, %ymm4{%k3}
  vpbroadcastq 88(%rsi), %ymm7
  vpaddq Lu_constants+320(%rip){1to4}, %ymm7, %ymm7
  vpsubq %ymm8, %ymm7, %ymm4{%k4}
  vpbroadcastq 32(%rsi), %ymm7
  vpbroadcastq Lu_constants+288(%rip), %ymm8
  vpaddq %ymm8, %ymm7, %ymm7
  vpaddq 40(%rsi){1to4}, %ymm8, %ymm7{%k1}
  vpbroadcastq 48(%rsi), %ymm9
  vpaddq %ymm9, %ymm8, %ymm7{%k3}
  vpaddq 56(%rsi){1to4}, %ymm1, %ymm1
  vpsubq %ymm9, %ymm1, %ymm7{%k4}
  vpbroadcastq 0(%rsi), %ymm1
  vpbroadcastq Lu_constants+1464(%rip), %ymm9
  vpaddq %ymm9, %ymm1, %ymm1
  vpaddq 8(%rsi){1to4}, %ymm9, %ymm1{%k1}
  vpbroadcastq 16(%rsi), %ymm10
  vpaddq %ymm10, %ymm9, %ymm1{%k3}
  vpbroadcastq 24(%rsi), %ymm9
  vpaddq Lu_constants+304(%rip){1to4}, %ymm9, %ymm9
  vpsubq %ymm10, %ymm9, %ymm1{%k4}
  vpsrlq $48, %ymm0, %ymm9
  vpandq %ymm8, %ymm0, %ymm0
  vpaddq %ymm9, %ymm1, %ymm1
  vpsllq $32, %ymm9, %ymm10
  vpsubq %ymm10, %ymm1, %ymm1
  vpaddq %ymm9, %ymm4, %ymm4
  vpaddq %ymm10, %ymm4, %ymm4
  vpsrlq $48, %ymm2, %ymm9
  vpaddq %ymm9, %ymm0, %ymm0
  vpandq %ymm8, %ymm2, %ymm2
  vpsrlq $48, %ymm3, %ymm9
  vpaddq %ymm9, %ymm2, %ymm2
  vpandq %ymm8, %ymm3, %ymm3
  vpsrlq $48, %ymm5, %ymm9
  vpaddq %ymm9, %ymm3, %ymm3
  vpandq %ymm8, %ymm5, %ymm5
  vpsrlq $48, %ymm6, %ymm9
  vpaddq %ymm9, %ymm5, %ymm5
  vpandq %ymm8, %ymm6, %ymm6
  vpsrlq $48, %ymm4, %ymm9
  vpaddq %ymm9, %ymm6, %ymm6
  vpandq %ymm8, %ymm4, %ymm4
  vpsrlq $48, %ymm7, %ymm9
  vpaddq %ymm9, %ymm4, %ymm4
  vpandq %ymm8, %ymm7, %ymm7
  vpsrlq $48, %ymm1, %ymm9
  vpaddq %ymm9, %ymm7, %ymm7
  vpandq %ymm8, %ymm1, %ymm1
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu64 %ymm2, 192(%rdi)
  vmovdqu64 %ymm3, 160(%rdi)
  vmovdqu64 %ymm5, 128(%rdi)
  vmovdqu64 %ymm6, 96(%rdi)
  vmovdqu64 %ymm4, 64(%rdi)
  vmovdqu64 %ymm7, 32(%rdi)
  vmovdqu64 %ymm1, 0(%rdi)
  nop
  ret
  .p2align 4
Lu_ifma384lanes36:
  vmovdqu 224(%rsi), %ymm0
  vpsubq 224(%rdx), %ymm0, %ymm0
  vpsubq 224(%rcx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpsubq 192(%rdx), %ymm0, %ymm0
  vpsubq 192(%rcx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpsubq 160(%rdx), %ymm0, %ymm0
  vpsubq 160(%rcx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpsubq 128(%rdx), %ymm0, %ymm0
  vpsubq 128(%rcx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpsubq 96(%rdx), %ymm0, %ymm0
  vpsubq 96(%rcx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpsubq 64(%rdx), %ymm0, %ymm0
  vpsubq 64(%rcx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpsubq 32(%rdx), %ymm0, %ymm0
  vpsubq 32(%rcx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpsubq 0(%rdx), %ymm0, %ymm0
  vpsubq 0(%rcx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  ret
  .p2align 4
Lu_ifma384lanes37:
  vmovdqu 224(%rsi), %ymm0
  vpsubq 224(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpsubq 192(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpsubq 160(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpsubq 128(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpsubq 96(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpsubq 64(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpsubq 32(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpsubq 0(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  nop
  ret
  .p2align 4
Lu_ifma384lanes38:
  vmovdqu 224(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  ret
  .p2align 4
Lu_ifma384lanes39:
  vmovdqu 224(%rsi), %ymm0
  vpaddq 224(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpaddq 192(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpaddq 160(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpaddq 128(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpaddq 96(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpaddq 64(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpaddq 32(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpaddq 0(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  ret
  .p2align 4
Lu_ifma384lanes40:
  vmovdqu 224(%rsi), %ymm0
  vpaddq 224(%rdx), %ymm0, %ymm0
  vpaddq 224(%rcx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpaddq 192(%rdx), %ymm0, %ymm0
  vpaddq 192(%rcx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpaddq 160(%rdx), %ymm0, %ymm0
  vpaddq 160(%rcx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpaddq 128(%rdx), %ymm0, %ymm0
  vpaddq 128(%rcx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpaddq 96(%rdx), %ymm0, %ymm0
  vpaddq 96(%rcx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpaddq 64(%rdx), %ymm0, %ymm0
  vpaddq 64(%rcx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpaddq 32(%rdx), %ymm0, %ymm0
  vpaddq 32(%rcx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpaddq 0(%rdx), %ymm0, %ymm0
  vpaddq 0(%rcx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  nop
  ret
  .p2align 4
Lu_ifma384lanes41:
  vmovdqu 224(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 224(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 192(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 160(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 128(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 96(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 64(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 32(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 0(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  ret
  .p2align 4
Lu_ifma384lanes42:
  prefetcht1 0(%r10)
  prefetcht1 64(%r10)
  prefetcht1 128(%r10)
  prefetcht1 192(%r10)
  addq $256, %r10
  vmovdqu 224(%rsi), %ymm0
  vmovdqu 0(%rax), %ymm1
  vpmadd52huq %ymm0, %ymm0, %ymm1
  vpsllq $4, %ymm1, %ymm1
  vmovdqu 192(%rsi), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vmovdqu 32(%rax), %ymm4
  vpmadd52huq %ymm0, %ymm3, %ymm4
  vpsllq $4, %ymm4, %ymm4
  vpmadd52luq %ymm0, %ymm0, %ymm4
  vmovdqu 160(%rsi), %ymm5
  vpaddq %ymm5, %ymm5, %ymm6
  vmovdqu 64(%rax), %ymm7
  vpmadd52huq %ymm0, %ymm6, %ymm7
  vpmadd52huq %ymm2, %ymm2, %ymm7
  vpsllq $4, %ymm7, %ymm7
  vpmadd52luq %ymm0, %ymm3, %ymm7
  vmovdqu 128(%rsi), %ymm3
  vpaddq %ymm3, %ymm3, %ymm8
  vmovdqu 96(%rax), %ymm9
  vpmadd52huq %ymm0, %ymm8, %ymm9
  vpmadd52huq %ymm2, %ymm6, %ymm9
  vpsllq $4, %ymm9, %ymm9
  vpmadd52luq %ymm0, %ymm6, %ymm9
  vpmadd52luq %ymm2, %ymm2, %ymm9
  vmovdqu 96(%rsi), %ymm10
  vpaddq %ymm10, %ymm0, %ymm11
  vmovdqu 128(%rax), %ymm12
  vpmadd52huq %ymm11, %ymm11, %ymm12
  vmovdqa64 %ymm12, %ymm13
  vpmadd52huq %ymm2, %ymm8, %ymm13
  vpmadd52huq %ymm5, %ymm5, %ymm13
  vmovdqu 160(%rax), %ymm14
  vpmadd52huq %ymm10, %ymm10, %ymm14
  vpsubq %ymm14, %ymm13, %ymm13
  vpsllq $4, %ymm13, %ymm13
  vpxorq %xmm14, %xmm14, %xmm14
  vmovdqa64 %ymm14, %ymm15
  vpmadd52luq %ymm0, %ymm8, %ymm15
  vpmadd52luq %ymm2, %ymm6, %ymm15
  vpsubq %ymm1, %ymm15, %ymm0
  vpaddq %ymm13, %ymm0, %ymm0
  vmovdqu 0(%rsi), %ymm6
  vpaddq %ymm6, %ymm6, %ymm13
  vmovdqu 64(%rsi), %ymm15
  vmovdqu64 192(%rax), %ymm16
  vpmadd52huq %ymm15, %ymm13, %ymm16
  vmovdqu64 32(%rsi), %ymm17
  vpmadd52huq %ymm17, %ymm17, %ymm16
  vpsllq $4, %ymm16, %ymm16
  vpmadd52luq %ymm10, %ymm13, %ymm16
  vpaddq %ymm17, %ymm17, %ymm18
  vpmadd52luq %ymm15, %ymm18, %ymm16
  vpaddq %ymm16, %ymm0, %ymm16
  vpaddq %ymm3, %ymm6, %ymm19
  vpaddq %ymm19, %ymm19, %ymm20
  vpmadd52luq %ymm11, %ymm20, %ymm14
  vpaddq %ymm5, %ymm17, %ymm21
  vpaddq %ymm21, %ymm21, %ymm22
  vpaddq %ymm2, %ymm15, %ymm23
  vpmadd52luq %ymm23, %ymm22, %ymm14
  vpmadd52huq %ymm23, %ymm20, %ymm12
  vpmadd52huq %ymm21, %ymm21, %ymm12
  vpsllq $4, %ymm12, %ymm12
  vpaddq %ymm12, %ymm14, %ymm12
  vpaddq %ymm7, %ymm12, %ymm12
  vpsubq %ymm16, %ymm12, %ymm12
  vpsubq 96(%rdx), %ymm16, %ymm14
  vpsubq 224(%rdx), %ymm12, %ymm12
  vpsraq $20, %ymm1, %ymm16
  vpaddq %ymm23, %ymm23, %ymm24
  vpmadd52huq %ymm11, %ymm24, %ymm16
  vmovdqa64 %ymm16, %ymm25
  vpmadd52huq %ymm5, %ymm8, %ymm25
  vpaddq %ymm15, %ymm15, %ymm26
  vmovdqu64 224(%rax), %ymm27
  vpmadd52huq %ymm10, %ymm26, %ymm27
  vpsubq %ymm27, %ymm25, %ymm25
  vpsllq $4, %ymm25, %ymm25
  vmovdqu64 256(%rax), %ymm27
  vpmadd52luq %ymm11, %ymm11, %ymm27
  vmovdqa64 %ymm27, %ymm28
  vpmadd52luq %ymm2, %ymm8, %ymm28
  vpmadd52luq %ymm5, %ymm5, %ymm28
  vmovdqa64 %ymm4, %ymm2
  vpmadd52luq %ymm10, %ymm10, %ymm2
  vpsubq %ymm2, %ymm28, %ymm2
  vpaddq %ymm25, %ymm2, %ymm2
  vmovdqu64 288(%rax), %ymm25
  vpmadd52huq %ymm17, %ymm13, %ymm25
  vpsllq $4, %ymm25, %ymm25
  vpmadd52luq %ymm15, %ymm13, %ymm25
  vpmadd52luq %ymm17, %ymm17, %ymm25
  vpaddq %ymm25, %ymm2, %ymm25
  vpmadd52luq %ymm23, %ymm20, %ymm27
  vpmadd52luq %ymm21, %ymm21, %ymm27
  vpmadd52huq %ymm21, %ymm20, %ymm16
  vpsllq $4, %ymm16, %ymm16
  vpaddq %ymm16, %ymm27, %ymm16
  vpaddq %ymm9, %ymm16, %ymm16
  vpsubq %ymm25, %ymm16, %ymm16
  vpsubq 64(%rdx), %ymm25, %ymm25
  vpsubq 192(%rdx), %ymm16, %ymm16
  vpsraq $20, %ymm4, %ymm27
  vpmadd52huq %ymm11, %ymm22, %ymm27
  vpmadd52huq %ymm23, %ymm23, %ymm27
  vmovdqa64 %ymm27, %ymm28
  vpmadd52huq %ymm3, %ymm3, %ymm28
  vmovdqu64 320(%rax), %ymm29
  vpmadd52huq %ymm10, %ymm18, %ymm29
  vpmadd52huq %ymm15, %ymm15, %ymm29
  vpsubq %ymm29, %ymm28, %ymm28
  vpsllq $4, %ymm28, %ymm28
  vpbroadcastq Lu_constants+248(%rip), %ymm29
  vmovdqa64 %ymm1, %ymm30
  vpmadd52luq %ymm29, %ymm1, %ymm30
  vpmadd52luq %ymm11, %ymm24, %ymm30
  vmovdqa64 %ymm30, %ymm24
  vpmadd52luq %ymm5, %ymm8, %ymm24
  vmovdqa64 %ymm7, %ymm5
  vpmadd52luq %ymm10, %ymm26, %ymm5
  vpsubq %ymm5, %ymm24, %ymm5
  vpaddq %ymm28, %ymm5, %ymm5
  vmovdqu 352(%rax), %ymm8
  vpmadd52huq %ymm6, %ymm6, %ymm8
  vpsllq $4, %ymm8, %ymm8
  vpmadd52luq %ymm17, %ymm13, %ymm8
  vpaddq %ymm8, %ymm5, %ymm8
  vpmadd52luq %ymm21, %ymm20, %ymm30
  vpmadd52huq %ymm19, %ymm19, %ymm27
  vpsllq $4, %ymm27, %ymm17
  vpaddq %ymm17, %ymm30, %ymm17
  vpaddq 384(%rax), %ymm17, %ymm17
  vpaddq %ymm0, %ymm17, %ymm17
  vpsubq %ymm8, %ymm17, %ymm17
  vpsubq 32(%rdx), %ymm8, %ymm8
  vpsubq 160(%rdx), %ymm17, %ymm17
  vmovdqu64 416(%rax), %ymm21
  vpmadd52huq %ymm11, %ymm20, %ymm21
  vpmadd52huq %ymm23, %ymm22, %ymm21
  vmovdqu64 448(%rax), %ymm20
  vpmadd52huq %ymm10, %ymm13, %ymm20
  vpmadd52huq %ymm15, %ymm18, %ymm20
  vpsubq %ymm20, %ymm21, %ymm13
  vpsllq $4, %ymm13, %ymm13
  vmovdqa64 %ymm4, %ymm20
  vpmadd52luq %ymm29, %ymm4, %ymm20
  vpmadd52luq %ymm11, %ymm22, %ymm20
  vpmadd52luq %ymm23, %ymm23, %ymm20
  vpsraq $32, %ymm12, %ymm11
  vpsubq %ymm1, %ymm7, %ymm1
  vpaddq %ymm1, %ymm11, %ymm1
  vpsrlq $16, %ymm1, %ymm11
  vpaddq %ymm11, %ymm13, %ymm13
  vpaddq %ymm11, %ymm2, %ymm11
  vmovdqa64 %ymm20, %ymm22
  vpmadd52luq %ymm3, %ymm3, %ymm22
  vmovdqa64 %ymm9, %ymm3
  vpmadd52luq %ymm10, %ymm18, %ymm3
  vpmadd52luq %ymm15, %ymm15, %ymm3
  vpsubq %ymm3, %ymm22, %ymm3
  vpaddq %ymm13, %ymm3, %ymm3
  vmovdqa64 %ymm3, %ymm10
  vpmadd52luq %ymm6, %ymm6, %ymm10
  vpmadd52luq %ymm19, %ymm19, %ymm20
  vpsllq $4, %ymm21, %ymm6
  vpaddq %ymm6, %ymm20, %ymm6
  vpaddq %ymm11, %ymm6, %ymm6
  vpsubq %ymm10, %ymm6, %ymm6
  vpsubq 0(%rdx), %ymm10, %ymm10
  vpsubq 128(%rdx), %ymm6, %ymm6
  vpaddq %ymm3, %ymm25, %ymm11
  vpaddq %ymm5, %ymm14, %ymm13
  vpsraq $32, %ymm10, %ymm14
  vpsubq %ymm3, %ymm14, %ymm14
  vmovdqu Lu_wide+0(%rip), %ymm15
  vpshufb %ymm15, %ymm14, %ymm10{%k2}
  vpsraq $32, %ymm8, %ymm18
  vpsubq %ymm5, %ymm18, %ymm18
  vpshufb %ymm15, %ymm18, %ymm8{%k2}
  vpsrlq $16, %ymm14, %ymm14
  vpaddq %ymm14, %ymm8, %ymm8
  vpsraq $32, %ymm11, %ymm14
  vpsubq %ymm2, %ymm3, %ymm3
  vpaddq %ymm3, %ymm14, %ymm3
  vpshufb %ymm15, %ymm3, %ymm11{%k2}
  vpsrlq $16, %ymm18, %ymm14
  vpaddq %ymm14, %ymm11, %ymm11
  vpsraq $32, %ymm13, %ymm14
  vpsubq %ymm0, %ymm5, %ymm5
  vpaddq %ymm5, %ymm14, %ymm5
  vpshufb %ymm15, %ymm5, %ymm13{%k2}
  vpsrlq $16, %ymm3, %ymm3
  vpaddq %ymm3, %ymm13, %ymm3
  vpsraq $32, %ymm6, %ymm13
  vpsubq %ymm9, %ymm2, %ymm2
  vpaddq %ymm2, %ymm13, %ymm2
  vpshufb %ymm15, %ymm2, %ymm6{%k2}
  vpsrlq $16, %ymm5, %ymm5
  vpaddq %ymm5, %ymm6, %ymm5
  vpsraq $32, %ymm17, %ymm6
  vpsubq %ymm7, %ymm0, %ymm0
  vpaddq %ymm0, %ymm6, %ymm0
  vpshufb %ymm15, %ymm0, %ymm17{%k2}
  vpsrlq $16, %ymm2, %ymm2
  vpaddq %ymm2, %ymm17, %ymm2
  vpsraq $32, %ymm16, %ymm6
  vpsubq %ymm4, %ymm9, %ymm4
  vpaddq %ymm4, %ymm6, %ymm4
  vpshufb %ymm15, %ymm4, %ymm16{%k2}
  vpsrlq $16, %ymm0, %ymm0
  vpaddq %ymm0, %ymm16, %ymm0
  vpshufb %ymm15, %ymm1, %ymm12{%k2}
  vpsrlq $16, %ymm4, %ymm1
  vpaddq %ymm1, %ymm12, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu64 %ymm2, 160(%rdi)
  vmovdqu64 %ymm5, 128(%rdi)
  vmovdqu64 %ymm3, 96(%rdi)
  vmovdqu64 %ymm11, 64(%rdi)
  vmovdqu64 %ymm8, 32(%rdi)
  vmovdqu64 %ymm10, 0(%rdi)
  testl %ebp, %ebp
  je Lu_ifma384lanes42_free0
  lfence
Lu_ifma384lanes42_free0:
  ret
  .p2align 4
Lu_ifma384lanes43:
  vmovdqu 224(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  ret
  .p2align 4
Lu_ifma384lanes44:
  vpbroadcastq Lu_constants+312(%rip), %ymm0
  vpaddq 224(%rsi), %ymm0, %ymm1
  vmovdqu 224(%rdx), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq 192(%rsi), %ymm0, %ymm2
  vmovdqu 192(%rdx), %ymm3
  vpaddq %ymm3, %ymm2, %ymm2
  vpaddq %ymm3, %ymm2, %ymm2
  vpaddq %ymm3, %ymm2, %ymm2
  vpaddq 160(%rsi), %ymm0, %ymm3
  vmovdqu 160(%rdx), %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 128(%rsi), %ymm0, %ymm4
  vmovdqu 128(%rdx), %ymm5
  vpaddq %ymm5, %ymm4, %ymm4
  vpaddq %ymm5, %ymm4, %ymm4
  vpaddq %ymm5, %ymm4, %ymm4
  vpaddq 96(%rsi), %ymm0, %ymm0
  vmovdqu 96(%rdx), %ymm5
  vpaddq %ymm5, %ymm0, %ymm0
  vpaddq %ymm5, %ymm0, %ymm0
  vpaddq %ymm5, %ymm0, %ymm0
  vpbroadcastq Lu_constants+1472(%rip), %ymm5
  vpaddq 64(%rsi), %ymm5, %ymm5
  vmovdqu 64(%rdx), %ymm6
  vpaddq %ymm6, %ymm5, %ymm5
  vpaddq %ymm6, %ymm5, %ymm5
  vpaddq %ymm6, %ymm5, %ymm5
  vpbroadcastq Lu_constants+288(%rip), %ymm6
  vpaddq 32(%rsi), %ymm6, %ymm7
  vmovdqu 32(%rdx), %ymm8
  vpaddq %ymm8, %ymm7, %ymm7
  vpaddq %ymm8, %ymm7, %ymm7
  vpaddq %ymm8, %ymm7, %ymm7
  vpbroadcastq Lu_constants+1464(%rip), %ymm8
  vpaddq 0(%rsi), %ymm8, %ymm8
  vmovdqu 0(%rdx), %ymm9
  vpaddq %ymm9, %ymm8, %ymm8
  vpaddq %ymm9, %ymm8, %ymm8
  vpaddq %ymm9, %ymm8, %ymm8
  vpsrlq $48, %ymm1, %ymm9
  vpandq %ymm6, %ymm1, %ymm1
  vpaddq %ymm9, %ymm8, %ymm8
  vpsllq $32, %ymm9, %ymm10
  vpsubq %ymm10, %ymm8, %ymm8
  vpaddq %ymm9, %ymm5, %ymm5
  vpaddq %ymm10, %ymm5, %ymm5
  vpsrlq $48, %ymm2, %ymm9
  vpaddq %ymm9, %ymm1, %ymm1
  vpandq %ymm6, %ymm2, %ymm2
  vpsrlq $48, %ymm3, %ymm9
  vpaddq %ymm9, %ymm2, %ymm2
  vpandq %ymm6, %ymm3, %ymm3
  vpsrlq $48, %ymm4, %ymm9
  vpaddq %ymm9, %ymm3, %ymm3
  vpandq %ymm6, %ymm4, %ymm4
  vpsrlq $48, %ymm0, %ymm9
  vpaddq %ymm9, %ymm4, %ymm4
  vpandq %ymm6, %ymm0, %ymm0
  vpsrlq $48, %ymm5, %ymm9
  vpaddq %ymm9, %ymm0, %ymm0
  vpandq %ymm6, %ymm5, %ymm5
  vpsrlq $48, %ymm7, %ymm9
  vpaddq %ymm9, %ymm5, %ymm5
  vpandq %ymm6, %ymm7, %ymm7
  vpsrlq $48, %ymm8, %ymm9
  vpaddq %ymm9, %ymm7, %ymm7
  vpandq %ymm6, %ymm8, %ymm6
  vmovdqu64 %ymm1, 224(%rdi)
  vmovdqu64 %ymm2, 192(%rdi)
  vmovdqu64 %ymm3, 160(%rdi)
  vmovdqu64 %ymm4, 128(%rdi)
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu64 %ymm5, 64(%rdi)
  vmovdqu64 %ymm7, 32(%rdi)
  vmovdqu64 %ymm6, 0(%rdi)
  nop
  nop
  ret
  .p2align 4
Lu_ifma384lanes45:
  vpbroadcastq Lu_constants+328(%rip), %ymm0
  vpaddq 224(%rsi), %ymm0, %ymm1
  vpsubq 224(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpaddq 192(%rsi), %ymm0, %ymm1
  vpsubq 192(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 192(%rdi)
  vpaddq 160(%rsi), %ymm0, %ymm1
  vpsubq 160(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 160(%rdi)
  vpaddq 128(%rsi), %ymm0, %ymm1
  vpsubq 128(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpaddq 96(%rsi), %ymm0, %ymm0
  vpsubq 96(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vpbroadcastq Lu_constants+320(%rip), %ymm0
  vpaddq 64(%rsi), %ymm0, %ymm0
  vpsubq 64(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq Lu_constants+312(%rip), %ymm0
  vpaddq 32(%rsi), %ymm0, %ymm0
  vpsubq 32(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vpbroadcastq Lu_constants+304(%rip), %ymm0
  vpaddq 0(%rsi), %ymm0, %ymm0
  vpsubq 0(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  nop
  nop
  ret
  .p2align 4
Lu_ifma384lanes46:
  vmovdqu 224(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  ret
  .p2align 4
Lu_ifma384lanes47:
  vpbroadcastq Lu_constants+328(%rip), %ymm0
  vpsubq 224(%rsi), %ymm0, %ymm1
  vpaddq 224(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpsubq 192(%rsi), %ymm0, %ymm1
  vpaddq 192(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 192(%rdi)
  vpsubq 160(%rsi), %ymm0, %ymm1
  vpaddq 160(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 160(%rdi)
  vpsubq 128(%rsi), %ymm0, %ymm1
  vpaddq 128(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpsubq 96(%rsi), %ymm0, %ymm0
  vpaddq 96(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vpbroadcastq Lu_constants+320(%rip), %ymm0
  vpsubq 64(%rsi), %ymm0, %ymm0
  vpaddq 64(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq Lu_constants+312(%rip), %ymm0
  vpsubq 32(%rsi), %ymm0, %ymm0
  vpaddq 32(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vpbroadcastq Lu_constants+304(%rip), %ymm0
  vpsubq 0(%rsi), %ymm0, %ymm0
  vpaddq 0(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  ret
  .p2align 4
Lu_ifma384lanes48:
  vpbroadcastq Lu_constants+328(%rip), %ymm0
  vmovdqu 224(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu 224(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 224(%rdi)
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rbx)
  vmovdqu 192(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu 192(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 192(%rdi)
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 192(%rbx)
  vmovdqu 160(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu 160(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 160(%rdi)
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 160(%rbx)
  vmovdqu 128(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu 128(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 128(%rdi)
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rbx)
  vmovdqu 96(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 96(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vpaddq %ymm2, %ymm1, %ymm0
  vmovdqu64 %ymm0, 96(%rbx)
  vpbroadcastq Lu_constants+320(%rip), %ymm0
  vmovdqu 64(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 64(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpaddq %ymm2, %ymm1, %ymm0
  vmovdqu64 %ymm0, 64(%rbx)
  vpbroadcastq Lu_constants+312(%rip), %ymm0
  vmovdqu 32(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 32(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vpaddq %ymm2, %ymm1, %ymm0
  vmovdqu64 %ymm0, 32(%rbx)
  vpbroadcastq Lu_constants+304(%rip), %ymm0
  vmovdqu 0(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 0(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  vpaddq %ymm2, %ymm1, %ymm0
  vmovdqu64 %ymm0, 0(%rbx)
  nop
  nop
  ret
  .p2align 4
Lu_ifma384lanes49:
  vmovdqu Lu_wide+39584(%rip), %ymm0
  vmovdqu 0(%rdx), %ymm1
  vmovdqu 0(%rsi), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 0(%r8), %ymm3
  vmovdqu 0(%rcx), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqu Lu_wide+39616(%rip), %ymm5
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu Lu_wide+39648(%rip), %ymm7
  vmovdqu 0(%rsi), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 0(%rcx), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vmovdqu Lu_wide+39680(%rip), %ymm9
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 0(%rdi)
  vmovdqu64 %ymm3, 1024(%rdi)
  vmovdqu64 %ymm2, 2048(%rdi)
  vmovdqu64 %ymm8, 3072(%rdi)
  vmovdqu 32(%rdx), %ymm1
  vmovdqu 32(%rsi), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 32(%r8), %ymm3
  vmovdqu 32(%rcx), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 32(%rsi), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 32(%rcx), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 64(%rdi)
  vmovdqu64 %ymm3, 1088(%rdi)
  vmovdqu64 %ymm2, 2112(%rdi)
  vmovdqu64 %ymm8, 3136(%rdi)
  vmovdqu 64(%rdx), %ymm1
  vmovdqu 64(%rsi), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 64(%r8), %ymm3
  vmovdqu 64(%rcx), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 64(%rsi), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 64(%rcx), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 128(%rdi)
  vmovdqu64 %ymm3, 1152(%rdi)
  vmovdqu64 %ymm2, 2176(%rdi)
  vmovdqu64 %ymm8, 3200(%rdi)
  vmovdqu 96(%rdx), %ymm1
  vmovdqu 96(%rsi), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 96(%r8), %ymm3
  vmovdqu 96(%rcx), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 96(%rsi), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 96(%rcx), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 192(%rdi)
  vmovdqu64 %ymm3, 1216(%rdi)
  vmovdqu64 %ymm2, 2240(%rdi)
  vmovdqu64 %ymm8, 3264(%rdi)
  vmovdqu 128(%rdx), %ymm1
  vmovdqu 128(%rsi), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 128(%r8), %ymm3
  vmovdqu 128(%rcx), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 128(%rsi), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 128(%rcx), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 256(%rdi)
  vmovdqu64 %ymm3, 1280(%rdi)
  vmovdqu64 %ymm2, 2304(%rdi)
  vmovdqu64 %ymm8, 3328(%rdi)
  vmovdqu 160(%rdx), %ymm1
  vmovdqu 160(%rsi), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 160(%r8), %ymm3
  vmovdqu 160(%rcx), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 160(%rsi), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 160(%rcx), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 320(%rdi)
  vmovdqu64 %ymm3, 1344(%rdi)
  vmovdqu64 %ymm2, 2368(%rdi)
  vmovdqu64 %ymm8, 3392(%rdi)
  vmovdqu 192(%rdx), %ymm1
  vmovdqu 192(%rsi), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 192(%r8), %ymm3
  vmovdqu 192(%rcx), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 192(%rsi), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 192(%rcx), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 384(%rdi)
  vmovdqu64 %ymm3, 1408(%rdi)
  vmovdqu64 %ymm2, 2432(%rdi)
  vmovdqu64 %ymm8, 3456(%rdi)
  vmovdqu 224(%rdx), %ymm1
  vmovdqu 224(%rsi), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 224(%r8), %ymm3
  vmovdqu 224(%rcx), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm0
  vpermt2q %ymm4, %ymm5, %ymm0
  vmovdqu 224(%rsi), %ymm6
  vpermt2q %ymm1, %ymm7, %ymm6
  vmovdqu 224(%rcx), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm6, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm6
  vmovdqu64 %ymm0, 448(%rdi)
  vmovdqu64 %ymm3, 1472(%rdi)
  vmovdqu64 %ymm2, 2496(%rdi)
  vmovdqu64 %ymm6, 3520(%rdi)
  ret
  .p2align 4
Lu_ifma384lanes50:
  vmovdqu 0(%r8), %ymm0
  vmovdqu 0(%rcx), %ymm1
  vpermt2q 32(%rcx), %ymm0, %ymm1
  vmovdqu 64(%r8), %ymm2
  vmovdqu 1024(%rcx), %ymm3
  vpermt2q 1056(%rcx), %ymm2, %ymm3
  vpbroadcastq Lu_constants+1512(%rip), %ymm4
  vpsubq %ymm1, %ymm4, %ymm4
  vpaddq %ymm3, %ymm4, %ymm4
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm4, 0(%rdi)
  vmovdqu64 %ymm1, 0(%rbx)
  vmovdqu 64(%rcx), %ymm1
  vpermt2q 96(%rcx), %ymm0, %ymm1
  vmovdqu 1088(%rcx), %ymm3
  vpermt2q 1120(%rcx), %ymm2, %ymm3
  vpbroadcastq Lu_constants+312(%rip), %ymm4
  vpsubq %ymm1, %ymm4, %ymm5
  vpaddq %ymm3, %ymm5, %ymm5
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm5, 32(%rdi)
  vmovdqu64 %ymm1, 32(%rbx)
  vmovdqu 128(%rcx), %ymm1
  vpermt2q 160(%rcx), %ymm0, %ymm1
  vmovdqu 1152(%rcx), %ymm3
  vpermt2q 1184(%rcx), %ymm2, %ymm3
  vpbroadcastq Lu_constants+1520(%rip), %ymm5
  vpsubq %ymm1, %ymm5, %ymm5
  vpaddq %ymm3, %ymm5, %ymm5
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm5, 64(%rdi)
  vmovdqu64 %ymm1, 64(%rbx)
  vmovdqu 192(%rcx), %ymm1
  vpermt2q 224(%rcx), %ymm0, %ymm1
  vmovdqu 1216(%rcx), %ymm3
  vpermt2q 1248(%rcx), %ymm2, %ymm3
  vpsubq %ymm1, %ymm4, %ymm5
  vpaddq %ymm3, %ymm5, %ymm5
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm5, 96(%rdi)
  vmovdqu64 %ymm1, 96(%rbx)
  vmovdqu 256(%rcx), %ymm1
  vpermt2q 288(%rcx), %ymm0, %ymm1
  vmovdqu 1280(%rcx), %ymm3
  vpermt2q 1312(%rcx), %ymm2, %ymm3
  vpsubq %ymm1, %ymm4, %ymm5
  vpaddq %ymm3, %ymm5, %ymm5
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm5, 128(%rdi)
  vmovdqu64 %ymm1, 128(%rbx)
  vmovdqu 320(%rcx), %ymm1
  vpermt2q 352(%rcx), %ymm0, %ymm1
  vmovdqu 1344(%rcx), %ymm3
  vpermt2q 1376(%rcx), %ymm2, %ymm3
  vpsubq %ymm1, %ymm4, %ymm5
  vpaddq %ymm3, %ymm5, %ymm5
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm5, 160(%rdi)
  vmovdqu64 %ymm1, 160(%rbx)
  vmovdqu 384(%rcx), %ymm1
  vpermt2q 416(%rcx), %ymm0, %ymm1
  vmovdqu 1408(%rcx), %ymm3
  vpermt2q 1440(%rcx), %ymm2, %ymm3
  vpsubq %ymm1, %ymm4, %ymm5
  vpaddq %ymm3, %ymm5, %ymm5
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm5, 192(%rdi)
  vmovdqu64 %ymm1, 192(%rbx)
  vmovdqu 448(%rcx), %ymm1
  vpermt2q 480(%rcx), %ymm0, %ymm1
  vmovdqu 1472(%rcx), %ymm0
  vpermt2q 1504(%rcx), %ymm2, %ymm0
  vpsubq %ymm1, %ymm4, %ymm2
  vpaddq %ymm0, %ymm2, %ymm2
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm2, 224(%rdi)
  vmovdqu64 %ymm0, 224(%rbx)
  nop
  ret
  .p2align 4
Lu_ifma384lanes51:
  vpbroadcastq Lu_constants+328(%rip), %ymm0
  vpsubq 224(%rsi), %ymm0, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpsubq 192(%rsi), %ymm0, %ymm1
  vmovdqu64 %ymm1, 192(%rdi)
  vpsubq 160(%rsi), %ymm0, %ymm1
  vmovdqu64 %ymm1, 160(%rdi)
  vpsubq 128(%rsi), %ymm0, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpsubq 96(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vpbroadcastq Lu_constants+320(%rip), %ymm0
  vpsubq 64(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq Lu_constants+312(%rip), %ymm0
  vpsubq 32(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vpbroadcastq Lu_constants+304(%rip), %ymm0
  vpsubq 0(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  nop
  nop
  nop
  nop
  ret
  .p2align 4
Lu_ifma384lanes52:
  prefetcht1 0(%r10)
  prefetcht1 64(%r10)
  prefetcht1 128(%r10)
  prefetcht1 192(%r10)
  addq $256, %r10
  vmovdqu 224(%rsi), %ymm0
  vmovdqu 224(%rdx), %ymm1
  vmovdqu 0(%rax), %ymm2
  vpmadd52huq %ymm1, %ymm0, %ymm2
  vpsllq $4, %ymm2, %ymm2
  vmovdqu 192(%rsi), %ymm3
  vmovdqu 32(%rax), %ymm4
  vpmadd52huq %ymm3, %ymm1, %ymm4
  vmovdqu 192(%rdx), %ymm5
  vpmadd52huq %ymm5, %ymm0, %ymm4
  vpsllq $4, %ymm4, %ymm4
  vpmadd52luq %ymm1, %ymm0, %ymm4
  vmovdqu 160(%rsi), %ymm6
  vmovdqu 64(%rax), %ymm7
  vpmadd52huq %ymm6, %ymm1, %ymm7
  vpmadd52huq %ymm5, %ymm3, %ymm7
  vmovdqu 160(%rdx), %ymm8
  vpmadd52huq %ymm8, %ymm0, %ymm7
  vpsllq $4, %ymm7, %ymm7
  vpmadd52luq %ymm1, %ymm3, %ymm7
  vpmadd52luq %ymm5, %ymm0, %ymm7
  vmovdqu 128(%rsi), %ymm9
  vmovdqu 96(%rax), %ymm10
  vpmadd52huq %ymm9, %ymm1, %ymm10
  vpmadd52huq %ymm5, %ymm6, %ymm10
  vpmadd52huq %ymm8, %ymm3, %ymm10
  vmovdqu 128(%rdx), %ymm11
  vpmadd52huq %ymm11, %ymm0, %ymm10
  vpsllq $4, %ymm10, %ymm10
  vpmadd52luq %ymm1, %ymm6, %ymm10
  vpmadd52luq %ymm5, %ymm3, %ymm10
  vpmadd52luq %ymm8, %ymm0, %ymm10
  vmovdqu 96(%rsi), %ymm12
  vpaddq %ymm12, %ymm0, %ymm13
  vmovdqu 96(%rdx), %ymm14
  vpaddq %ymm14, %ymm1, %ymm15
  vmovdqu64 128(%rax), %ymm16
  vpmadd52huq %ymm15, %ymm13, %ymm16
  vmovdqa64 %ymm16, %ymm17
  vpmadd52huq %ymm5, %ymm9, %ymm17
  vpmadd52huq %ymm8, %ymm6, %ymm17
  vpmadd52huq %ymm11, %ymm3, %ymm17
  vmovdqu64 160(%rax), %ymm18
  vpmadd52huq %ymm14, %ymm12, %ymm18
  vpsubq %ymm18, %ymm17, %ymm17
  vpsllq $4, %ymm17, %ymm17
  vpxorq %xmm18, %xmm18, %xmm18
  vmovdqa64 %ymm18, %ymm19
  vpmadd52luq %ymm1, %ymm9, %ymm19
  vpmadd52luq %ymm5, %ymm6, %ymm19
  vpmadd52luq %ymm8, %ymm3, %ymm19
  vpmadd52luq %ymm11, %ymm0, %ymm19
  vpsubq %ymm2, %ymm19, %ymm0
  vpaddq %ymm17, %ymm0, %ymm0
  vmovdqu 0(%rsi), %ymm1
  vmovdqu64 64(%rdx), %ymm17
  vmovdqu64 192(%rax), %ymm19
  vpmadd52huq %ymm17, %ymm1, %ymm19
  vmovdqu64 32(%rsi), %ymm20
  vmovdqu64 32(%rdx), %ymm21
  vpmadd52huq %ymm21, %ymm20, %ymm19
  vmovdqu64 64(%rsi), %ymm22
  vmovdqu64 0(%rdx), %ymm23
  vpmadd52huq %ymm23, %ymm22, %ymm19
  vpsllq $4, %ymm19, %ymm19
  vpmadd52luq %ymm14, %ymm1, %ymm19
  vpmadd52luq %ymm17, %ymm20, %ymm19
  vpmadd52luq %ymm21, %ymm22, %ymm19
  vpmadd52luq %ymm23, %ymm12, %ymm19
  vpaddq %ymm19, %ymm0, %ymm19
  vpaddq %ymm9, %ymm1, %ymm24
  vpmadd52luq %ymm15, %ymm24, %ymm18
  vpaddq %ymm6, %ymm20, %ymm25
  vpaddq %ymm5, %ymm17, %ymm26
  vpmadd52luq %ymm26, %ymm25, %ymm18
  vpaddq %ymm3, %ymm22, %ymm27
  vpaddq %ymm8, %ymm21, %ymm28
  vpmadd52luq %ymm28, %ymm27, %ymm18
  vpaddq %ymm11, %ymm23, %ymm29
  vpmadd52luq %ymm29, %ymm13, %ymm18
  vpmadd52huq %ymm26, %ymm24, %ymm16
  vpmadd52huq %ymm28, %ymm25, %ymm16
  vpmadd52huq %ymm29, %ymm27, %ymm16
  vpsllq $4, %ymm16, %ymm16
  vpaddq %ymm16, %ymm18, %ymm16
  vpaddq %ymm7, %ymm16, %ymm16
  vpsubq %ymm19, %ymm16, %ymm16
  vpsubq 96(%rcx), %ymm19, %ymm18
  vpsubq 224(%rcx), %ymm16, %ymm16
  vpsraq $20, %ymm2, %ymm19
  vpmadd52huq %ymm15, %ymm27, %ymm19
  vpmadd52huq %ymm26, %ymm13, %ymm19
  vmovdqa64 %ymm19, %ymm30
  vpmadd52huq %ymm8, %ymm9, %ymm30
  vpmadd52huq %ymm11, %ymm6, %ymm30
  vmovdqu64 224(%rax), %ymm31
  vpmadd52huq %ymm14, %ymm22, %ymm31
  vpmadd52huq %ymm17, %ymm12, %ymm31
  vpsubq %ymm31, %ymm30, %ymm30
  vpsllq $4, %ymm30, %ymm30
  vmovdqu64 256(%rax), %ymm31
  vpmadd52luq %ymm15, %ymm13, %ymm31
  vmovdqu64 %ymm18, 2432(%r14)
  vmovdqa64 %ymm31, %ymm18
  vpmadd52luq %ymm5, %ymm9, %ymm18
  vpmadd52luq %ymm8, %ymm6, %ymm18
  vpmadd52luq %ymm11, %ymm3, %ymm18
  vmovdqa64 %ymm4, %ymm3
  vpmadd52luq %ymm14, %ymm12, %ymm3
  vpsubq %ymm3, %ymm18, %ymm3
  vpaddq %ymm30, %ymm3, %ymm3
  vmovdqu 288(%rax), %ymm5
  vpmadd52huq %ymm21, %ymm1, %ymm5
  vpmadd52huq %ymm23, %ymm20, %ymm5
  vpsllq $4, %ymm5, %ymm5
  vpmadd52luq %ymm17, %ymm1, %ymm5
  vpmadd52luq %ymm21, %ymm20, %ymm5
  vpmadd52luq %ymm23, %ymm22, %ymm5
  vpaddq %ymm5, %ymm3, %ymm5
  vpmadd52luq %ymm26, %ymm24, %ymm31
  vpmadd52luq %ymm28, %ymm25, %ymm31
  vpmadd52luq %ymm29, %ymm27, %ymm31
  vpmadd52huq %ymm28, %ymm24, %ymm19
  vpmadd52huq %ymm29, %ymm25, %ymm19
  vpsllq $4, %ymm19, %ymm18
  vpaddq %ymm18, %ymm31, %ymm18
  vpaddq %ymm10, %ymm18, %ymm18
  vpsubq %ymm5, %ymm18, %ymm18
  vpsubq 64(%rcx), %ymm5, %ymm5
  vpsubq 192(%rcx), %ymm18, %ymm18
  vpsraq $20, %ymm4, %ymm19
  vpmadd52huq %ymm15, %ymm25, %ymm19
  vpmadd52huq %ymm26, %ymm27, %ymm19
  vpmadd52huq %ymm28, %ymm13, %ymm19
  vmovdqa64 %ymm19, %ymm30
  vpmadd52huq %ymm11, %ymm9, %ymm30
  vmovdqu64 320(%rax), %ymm31
  vpmadd52huq %ymm14, %ymm20, %ymm31
  vpmadd52huq %ymm17, %ymm22, %ymm31
  vpmadd52huq %ymm21, %ymm12, %ymm31
  vpsubq %ymm31, %ymm30, %ymm30
  vpsllq $4, %ymm30, %ymm30
  vpbroadcastq Lu_constants+248(%rip), %ymm31
  vmovdqu64 %ymm18, 2464(%r14)
  vmovdqa64 %ymm2, %ymm18
  vpmadd52luq %ymm31, %ymm2, %ymm18
  vpmadd52luq %ymm15, %ymm27, %ymm18
  vpmadd52luq %ymm26, %ymm13, %ymm18
  vmovdqu %ymm5, 2496(%r14)
  vmovdqa64 %ymm18, %ymm5
  vpmadd52luq %ymm8, %ymm9, %ymm5
  vpmadd52luq %ymm11, %ymm6, %ymm5
  vmovdqa64 %ymm7, %ymm6
  vpmadd52luq %ymm14, %ymm22, %ymm6
  vpmadd52luq %ymm17, %ymm12, %ymm6
  vpsubq %ymm6, %ymm5, %ymm5
  vpaddq %ymm30, %ymm5, %ymm5
  vmovdqu 352(%rax), %ymm6
  vpmadd52huq %ymm23, %ymm1, %ymm6
  vpsllq $4, %ymm6, %ymm6
  vpmadd52luq %ymm21, %ymm1, %ymm6
  vpmadd52luq %ymm23, %ymm20, %ymm6
  vpaddq %ymm6, %ymm5, %ymm6
  vpmadd52luq %ymm28, %ymm24, %ymm18
  vpmadd52luq %ymm29, %ymm25, %ymm18
  vpmadd52huq %ymm29, %ymm24, %ymm19
  vpsllq $4, %ymm19, %ymm8
  vpaddq %ymm8, %ymm18, %ymm8
  vpaddq 384(%rax), %ymm8, %ymm8
  vpaddq %ymm0, %ymm8, %ymm8
  vpsubq %ymm6, %ymm8, %ymm8
  vpsubq 32(%rcx), %ymm6, %ymm6
  vpsubq 160(%rcx), %ymm8, %ymm8
  vmovdqu64 416(%rax), %ymm18
  vpmadd52huq %ymm15, %ymm24, %ymm18
  vpmadd52huq %ymm26, %ymm25, %ymm18
  vpmadd52huq %ymm28, %ymm27, %ymm18
  vpmadd52huq %ymm29, %ymm13, %ymm18
  vmovdqu64 448(%rax), %ymm19
  vpmadd52huq %ymm14, %ymm1, %ymm19
  vpmadd52huq %ymm17, %ymm20, %ymm19
  vpmadd52huq %ymm21, %ymm22, %ymm19
  vpmadd52huq %ymm23, %ymm12, %ymm19
  vpsubq %ymm19, %ymm18, %ymm19
  vpsllq $4, %ymm19, %ymm19
  vmovdqa64 %ymm4, %ymm30
  vpmadd52luq %ymm31, %ymm4, %ymm30
  vpmadd52luq %ymm15, %ymm25, %ymm30
  vpmadd52luq %ymm26, %ymm27, %ymm30
  vpmadd52luq %ymm28, %ymm13, %ymm30
  vpsraq $32, %ymm16, %ymm13
  vpsubq %ymm2, %ymm7, %ymm2
  vpaddq %ymm2, %ymm13, %ymm2
  vpsrlq $16, %ymm2, %ymm13
  vpaddq %ymm13, %ymm19, %ymm15
  vpaddq %ymm13, %ymm3, %ymm13
  vmovdqa64 %ymm30, %ymm19
  vpmadd52luq %ymm11, %ymm9, %ymm19
  vmovdqa64 %ymm10, %ymm9
  vpmadd52luq %ymm14, %ymm20, %ymm9
  vpmadd52luq %ymm17, %ymm22, %ymm9
  vpmadd52luq %ymm21, %ymm12, %ymm9
  vpsubq %ymm9, %ymm19, %ymm9
  vpaddq %ymm15, %ymm9, %ymm9
  vmovdqa64 %ymm9, %ymm11
  vpmadd52luq %ymm23, %ymm1, %ymm11
  vpmadd52luq %ymm29, %ymm24, %ymm30
  vpsllq $4, %ymm18, %ymm1
  vpaddq %ymm1, %ymm30, %ymm1
  vpaddq %ymm13, %ymm1, %ymm1
  vpsubq %ymm11, %ymm1, %ymm1
  vpsubq 0(%rcx), %ymm11, %ymm11
  vpsubq 128(%rcx), %ymm1, %ymm1
  vpaddq 2496(%r14), %ymm9, %ymm12
  vpaddq 2432(%r14), %ymm5, %ymm13
  vpsraq $32, %ymm11, %ymm14
  vpsubq %ymm9, %ymm14, %ymm14
  vmovdqu Lu_wide+0(%rip), %ymm15
  vpshufb %ymm15, %ymm14, %ymm11{%k2}
  vpsraq $32, %ymm6, %ymm17
  vpsubq %ymm5, %ymm17, %ymm17
  vpshufb %ymm15, %ymm17, %ymm6{%k2}
  vpsrlq $16, %ymm14, %ymm14
  vpaddq %ymm14, %ymm6, %ymm6
  vpsraq $32, %ymm12, %ymm14
  vpsubq %ymm3, %ymm9, %ymm9
  vpaddq %ymm9, %ymm14, %ymm9
  vpshufb %ymm15, %ymm9, %ymm12{%k2}
  vpsrlq $16, %ymm17, %ymm14
  vpaddq %ymm14, %ymm12, %ymm12
  vpsraq $32, %ymm13, %ymm14
  vpsubq %ymm0, %ymm5, %ymm5
  vpaddq %ymm5, %ymm14, %ymm5
  vpshufb %ymm15, %ymm5, %ymm13{%k2}
  vpsrlq $16, %ymm9, %ymm9
  vpaddq %ymm9, %ymm13, %ymm9
  vpsraq $32, %ymm1, %ymm13
  vpsubq %ymm10, %ymm3, %ymm3
  vpaddq %ymm3, %ymm13, %ymm3
  vpshufb %ymm15, %ymm3, %ymm1{%k2}
  vpsrlq $16, %ymm5, %ymm5
  vpaddq %ymm5, %ymm1, %ymm1
  vpsraq $32, %ymm8, %ymm5
  vpsubq %ymm7, %ymm0, %ymm0
  vpaddq %ymm0, %ymm5, %ymm0
  vpshufb %ymm15, %ymm0, %ymm8{%k2}
  vpsrlq $16, %ymm3, %ymm3
  vpaddq %ymm3, %ymm8, %ymm3
  vmovdqu 2464(%r14), %ymm5
  vpsraq $32, %ymm5, %ymm7
  vpsubq %ymm4, %ymm10, %ymm4
  vpaddq %ymm4, %ymm7, %ymm4
  vpshufb %ymm15, %ymm4, %ymm5{%k2}
  vpsrlq $16, %ymm0, %ymm0
  vpaddq %ymm0, %ymm5, %ymm0
  vpshufb %ymm15, %ymm2, %ymm16{%k2}
  vpsrlq $16, %ymm4, %ymm2
  vpaddq %ymm2, %ymm16, %ymm2
  vmovdqu64 %ymm2, 224(%rdi)
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu64 %ymm3, 160(%rdi)
  vmovdqu64 %ymm1, 128(%rdi)
  vmovdqu64 %ymm9, 96(%rdi)
  vmovdqu64 %ymm12, 64(%rdi)
  vmovdqu64 %ymm6, 32(%rdi)
  vmovdqu64 %ymm11, 0(%rdi)
  testl %ebp, %ebp
  je Lu_ifma384lanes52_free0
  lfence
Lu_ifma384lanes52_free0:
  ret
  .p2align 4
Lu_ifma384lanes53:
  vmovdqu 32(%r8), %ymm0
  vpmovq2m %ymm0, %k1
  vmovdqu 96(%r8), %ymm0
  vpmovq2m %ymm0, %k3
  vmovdqu 0(%r8), %ymm0
  vmovdqu 0(%rcx), %ymm1
  vpermt2q 32(%rcx), %ymm0, %ymm1
  vpbroadcastq Lu_constants+1512(%rip), %ymm2
  vpsubq %ymm1, %ymm2, %ymm1{%k1}
  vmovdqu 64(%r8), %ymm3
  vmovdqu 1024(%rcx), %ymm4
  vpermt2q 1056(%rcx), %ymm3, %ymm4
  vpsubq %ymm4, %ymm2, %ymm4{%k3}
  vpsubq %ymm1, %ymm2, %ymm2
  vpaddq %ymm4, %ymm2, %ymm2
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu64 %ymm2, 0(%rdi)
  vmovdqu64 %ymm1, 0(%rbx)
  vmovdqu 64(%rcx), %ymm1
  vpermt2q 96(%rcx), %ymm0, %ymm1
  vpbroadcastq Lu_constants+312(%rip), %ymm2
  vpsubq %ymm1, %ymm2, %ymm1{%k1}
  vmovdqu 1088(%rcx), %ymm4
  vpermt2q 1120(%rcx), %ymm3, %ymm4
  vpsubq %ymm4, %ymm2, %ymm4{%k3}
  vpsubq %ymm1, %ymm2, %ymm5
  vpaddq %ymm4, %ymm5, %ymm5
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu64 %ymm5, 32(%rdi)
  vmovdqu64 %ymm1, 32(%rbx)
  vmovdqu 128(%rcx), %ymm1
  vpermt2q 160(%rcx), %ymm0, %ymm1
  vpbroadcastq Lu_constants+1520(%rip), %ymm4
  vpsubq %ymm1, %ymm4, %ymm1{%k1}
  vmovdqu 1152(%rcx), %ymm5
  vpermt2q 1184(%rcx), %ymm3, %ymm5
  vpsubq %ymm5, %ymm4, %ymm5{%k3}
  vpsubq %ymm1, %ymm4, %ymm4
  vpaddq %ymm5, %ymm4, %ymm4
  vpaddq %ymm5, %ymm1, %ymm1
  vmovdqu64 %ymm4, 64(%rdi)
  vmovdqu64 %ymm1, 64(%rbx)
  vmovdqu 192(%rcx), %ymm1
  vpermt2q 224(%rcx), %ymm0, %ymm1
  vpsubq %ymm1, %ymm2, %ymm1{%k1}
  vmovdqu 1216(%rcx), %ymm4
  vpermt2q 1248(%rcx), %ymm3, %ymm4
  vpsubq %ymm4, %ymm2, %ymm4{%k3}
  vpsubq %ymm1, %ymm2, %ymm5
  vpaddq %ymm4, %ymm5, %ymm5
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu64 %ymm5, 96(%rdi)
  vmovdqu64 %ymm1, 96(%rbx)
  vmovdqu 256(%rcx), %ymm1
  vpermt2q 288(%rcx), %ymm0, %ymm1
  vpsubq %ymm1, %ymm2, %ymm1{%k1}
  vmovdqu 1280(%rcx), %ymm4
  vpermt2q 1312(%rcx), %ymm3, %ymm4
  vpsubq %ymm4, %ymm2, %ymm4{%k3}
  vpsubq %ymm1, %ymm2, %ymm5
  vpaddq %ymm4, %ymm5, %ymm5
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu64 %ymm5, 128(%rdi)
  vmovdqu64 %ymm1, 128(%rbx)
  vmovdqu 320(%rcx), %ymm1
  vpermt2q 352(%rcx), %ymm0, %ymm1
  vpsubq %ymm1, %ymm2, %ymm1{%k1}
  vmovdqu 1344(%rcx), %ymm4
  vpermt2q 1376(%rcx), %ymm3, %ymm4
  vpsubq %ymm4, %ymm2, %ymm4{%k3}
  vpsubq %ymm1, %ymm2, %ymm5
  vpaddq %ymm4, %ymm5, %ymm5
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu64 %ymm5, 160(%rdi)
  vmovdqu64 %ymm1, 160(%rbx)
  vmovdqu 384(%rcx), %ymm1
  vpermt2q 416(%rcx), %ymm0, %ymm1
  vpsubq %ymm1, %ymm2, %ymm1{%k1}
  vmovdqu 1408(%rcx), %ymm4
  vpermt2q 1440(%rcx), %ymm3, %ymm4
  vpsubq %ymm4, %ymm2, %ymm4{%k3}
  vpsubq %ymm1, %ymm2, %ymm5
  vpaddq %ymm4, %ymm5, %ymm5
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu64 %ymm5, 192(%rdi)
  vmovdqu64 %ymm1, 192(%rbx)
  vmovdqu 448(%rcx), %ymm1
  vpermt2q 480(%rcx), %ymm0, %ymm1
  vpsubq %ymm1, %ymm2, %ymm1{%k1}
  vmovdqu 1472(%rcx), %ymm0
  vpermt2q 1504(%rcx), %ymm3, %ymm0
  vpsubq %ymm0, %ymm2, %ymm0{%k3}
  vpsubq %ymm1, %ymm2, %ymm2
  vpaddq %ymm0, %ymm2, %ymm2
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm2, 224(%rdi)
  vmovdqu64 %ymm0, 224(%rbx)
  nop
  nop
  ret
  .p2align 4
Lu_ifma384lanes54:
  vmovdqu 224(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpermq $78, %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rbx)
  vmovdqu 192(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vmovdqu64 %ymm1, 192(%rdi)
  vpermq $78, %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rbx)
  vmovdqu 160(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vmovdqu64 %ymm1, 160(%rdi)
  vpermq $78, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rbx)
  vmovdqu 128(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpermq $78, %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rbx)
  vmovdqu 96(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vmovdqu64 %ymm1, 96(%rdi)
  vpermq $78, %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rbx)
  vmovdqu 64(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vmovdqu64 %ymm1, 64(%rdi)
  vpermq $78, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rbx)
  vmovdqu 32(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vmovdqu64 %ymm1, 32(%rdi)
  vpermq $78, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rbx)
  vmovdqu 0(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vmovdqu64 %ymm1, 0(%rdi)
  vpermq $78, %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rbx)
  nop
  ret
  .p2align 4
Lu_ifma384lanes55:
  vmovdqu Lu_wide+39584(%rip), %ymm0
  vmovdqu 64(%rsi), %ymm1
  vmovdqu 0(%rsi), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 192(%rsi), %ymm3
  vmovdqu 128(%rsi), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqu Lu_wide+39616(%rip), %ymm5
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu Lu_wide+39648(%rip), %ymm7
  vmovdqu 0(%rsi), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 128(%rsi), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vmovdqu Lu_wide+39680(%rip), %ymm9
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 384(%rdi)
  vmovdqu64 %ymm3, 256(%rdi)
  vmovdqu64 %ymm2, 128(%rdi)
  vmovdqu64 %ymm8, 0(%rdi)
  vmovdqu 96(%rsi), %ymm1
  vmovdqu 32(%rsi), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 224(%rsi), %ymm3
  vmovdqu 160(%rsi), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 32(%rsi), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 160(%rsi), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 416(%rdi)
  vmovdqu64 %ymm3, 288(%rdi)
  vmovdqu64 %ymm2, 160(%rdi)
  vmovdqu64 %ymm8, 32(%rdi)
  vmovdqu 64(%rdx), %ymm1
  vmovdqu 0(%rdx), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 192(%rdx), %ymm3
  vmovdqu 128(%rdx), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm4, %ymm5, %ymm6
  vmovdqu 0(%rdx), %ymm8
  vpermt2q %ymm1, %ymm7, %ymm8
  vmovdqu 128(%rdx), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm8, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm8
  vmovdqu64 %ymm6, 448(%rdi)
  vmovdqu64 %ymm3, 320(%rdi)
  vmovdqu64 %ymm2, 192(%rdi)
  vmovdqu64 %ymm8, 64(%rdi)
  vmovdqu 96(%rdx), %ymm1
  vmovdqu 32(%rdx), %ymm2
  vpermt2q %ymm1, %ymm0, %ymm2
  vmovdqu 224(%rdx), %ymm3
  vmovdqu 160(%rdx), %ymm4
  vpermt2q %ymm3, %ymm0, %ymm4
  vmovdqa64 %ymm2, %ymm0
  vpermt2q %ymm4, %ymm5, %ymm0
  vmovdqu 32(%rdx), %ymm6
  vpermt2q %ymm1, %ymm7, %ymm6
  vmovdqu 160(%rdx), %ymm1
  vpermt2q %ymm3, %ymm7, %ymm1
  vmovdqa64 %ymm6, %ymm3
  vpermt2q %ymm1, %ymm5, %ymm3
  vpermt2q %ymm4, %ymm9, %ymm2
  vpermt2q %ymm1, %ymm9, %ymm6
  vmovdqu64 %ymm0, 480(%rdi)
  vmovdqu64 %ymm3, 352(%rdi)
  vmovdqu64 %ymm2, 224(%rdi)
  vmovdqu64 %ymm6, 96(%rdi)
  nop
  nop
  nop
  nop
  ret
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
