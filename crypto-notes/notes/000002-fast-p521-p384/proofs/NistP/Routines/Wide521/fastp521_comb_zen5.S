#include "fastp_asm.h"
FASTP_TEXT cut_text
  .p2align 3, 0xcc
  .p2align 4
Lfastp521_comb_zen5:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %r14
  movq %rdi, %r12
  movq %rsp, %r13
  subq $23808, %rsp
  andq $-64, %rsp
  leaq 18176(%rsp), %r14
  kmovw %k0, %ebp
  andl $1, %ebp
  xorl %eax, %eax
  vmovq 0(%rsi), %xmm0
  vmovq %xmm0, %rcx
  movq $0xa2482470b763cdfb, %rax
  adcq %rcx, %rax
  movq %rax, 0(%rsp)
  vmovq 8(%rsi), %xmm0
  vmovq %xmm0, %rcx
  movq $0xe2251b23bb31dc28, %rax
  adcq %rcx, %rax
  movq %rax, 8(%rsp)
  vmovq 16(%rsi), %xmm0
  vmovq %xmm0, %rcx
  movq $0x4019ff5b847b2d17, %rax
  adcq %rcx, %rax
  movq %rax, 16(%rsp)
  vmovq 24(%rsi), %xmm0
  vmovq %xmm0, %rcx
  movq $0xd73cbc3e206834ca, %rax
  adcq %rcx, %rax
  movq %rax, 24(%rsp)
  vmovq 32(%rsi), %xmm0
  vmovq %xmm0, %rcx
  movq $0x02, %rax
  adcq %rcx, %rax
  movq %rax, 32(%rsp)
  vmovq 40(%rsi), %xmm0
  vmovq %xmm0, %rcx
  movq $0x00, %rax
  adcq %rcx, %rax
  movq %rax, 40(%rsp)
  vmovq 48(%rsi), %xmm0
  vmovq %xmm0, %rcx
  movq $0x00, %rax
  adcq %rcx, %rax
  movq %rax, 48(%rsp)
  vmovq 56(%rsi), %xmm0
  vmovq %xmm0, %rcx
  movq $0x00, %rax
  adcq %rcx, %rax
  movq %rax, 56(%rsp)
  vmovq 64(%rsi), %xmm0
  vmovq %xmm0, %rcx
  movq $0x7f00, %rax
  adcq %rcx, %rax
  movq %rax, 64(%rsp)
  movl $0, %eax
  movq %rax, 72(%rsp)
  xorl %ecx, %ecx
  vpbroadcastq 0(%rsp), %zmm0
  vmovdqu64 Lu_wide+46656(%rip), %zmm1
  vpsrlvq %zmm1, %zmm0, %zmm2
  vpbroadcastq Lu_constants+1480(%rip), %zmm3
  vpandq %zmm3, %zmm2, %zmm2
  vpxorq %xmm4, %xmm4, %xmm4
  vpbroadcastq Lu_constants+1488(%rip), %zmm5
  vpmadd52luq %zmm5, %zmm2, %zmm4
  vpsrlq $28, %zmm4, %zmm2
  vmovdqu64 Lu_wide+46720(%rip), %zmm4
  vpsrlvq %zmm4, %zmm0, %zmm0
  vpbroadcastq Lu_constants+208(%rip), %zmm6
  vpandq %zmm6, %zmm0, %zmm0
  vpsubq %zmm6, %zmm0, %zmm0
  vpbroadcastq Lu_constants+1496(%rip), %zmm7
  vpternlogq $40, %zmm7, %zmm0, %zmm2
  vpbroadcastq Lu_constants+336(%rip), %zmm8
  vpternlogq $60, %zmm8, %zmm8, %zmm0
  vmovdqu64 %zmm0, 832(%rsp)
  vpsllq $32, %zmm2, %zmm0
  vpaddq %zmm0, %zmm2, %zmm0
  vpshufd $216, %zmm0, %zmm0
  vmovdqu64 %zmm0, 128(%rsp)
  vpbroadcastq 6(%rsp), %zmm0
  vpsrlvq %zmm1, %zmm0, %zmm2
  vpandq %zmm3, %zmm2, %zmm2
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52luq %zmm5, %zmm2, %zmm9
  vpsrlq $28, %zmm9, %zmm2
  vpsrlvq %zmm4, %zmm0, %zmm0
  vpandq %zmm6, %zmm0, %zmm0
  vpsubq %zmm6, %zmm0, %zmm0
  vpternlogq $40, %zmm7, %zmm0, %zmm2
  vpternlogq $60, %zmm8, %zmm8, %zmm0
  vmovdqu64 %zmm0, 896(%rsp)
  vpsllq $32, %zmm2, %zmm0
  vpaddq %zmm0, %zmm2, %zmm0
  vpshufd $216, %zmm0, %zmm0
  vmovdqu64 %zmm0, 192(%rsp)
  vpbroadcastq 12(%rsp), %zmm0
  vpsrlvq %zmm1, %zmm0, %zmm2
  vpandq %zmm3, %zmm2, %zmm2
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52luq %zmm5, %zmm2, %zmm9
  vpsrlq $28, %zmm9, %zmm2
  vpsrlvq %zmm4, %zmm0, %zmm0
  vpandq %zmm6, %zmm0, %zmm0
  vpsubq %zmm6, %zmm0, %zmm0
  vpternlogq $40, %zmm7, %zmm0, %zmm2
  vpternlogq $60, %zmm8, %zmm8, %zmm0
  vmovdqu64 %zmm0, 960(%rsp)
  vpsllq $32, %zmm2, %zmm0
  vpaddq %zmm0, %zmm2, %zmm0
  vpshufd $216, %zmm0, %zmm0
  vmovdqu64 %zmm0, 256(%rsp)
  vpbroadcastq 18(%rsp), %zmm0
  vpsrlvq %zmm1, %zmm0, %zmm2
  vpandq %zmm3, %zmm2, %zmm2
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52luq %zmm5, %zmm2, %zmm9
  vpsrlq $28, %zmm9, %zmm2
  vpsrlvq %zmm4, %zmm0, %zmm0
  vpandq %zmm6, %zmm0, %zmm0
  vpsubq %zmm6, %zmm0, %zmm0
  vpternlogq $40, %zmm7, %zmm0, %zmm2
  vpternlogq $60, %zmm8, %zmm8, %zmm0
  vmovdqu64 %zmm0, 1024(%rsp)
  vpsllq $32, %zmm2, %zmm0
  vpaddq %zmm0, %zmm2, %zmm0
  vpshufd $216, %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rsp)
  vpbroadcastq 24(%rsp), %zmm0
  vpsrlvq %zmm1, %zmm0, %zmm2
  vpandq %zmm3, %zmm2, %zmm2
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52luq %zmm5, %zmm2, %zmm9
  vpsrlq $28, %zmm9, %zmm2
  vpsrlvq %zmm4, %zmm0, %zmm0
  vpandq %zmm6, %zmm0, %zmm0
  vpsubq %zmm6, %zmm0, %zmm0
  vpternlogq $40, %zmm7, %zmm0, %zmm2
  vpternlogq $60, %zmm8, %zmm8, %zmm0
  vmovdqu64 %zmm0, 1088(%rsp)
  vpsllq $32, %zmm2, %zmm0
  vpaddq %zmm0, %zmm2, %zmm0
  vpshufd $216, %zmm0, %zmm0
  vmovdqu64 %zmm0, 384(%rsp)
  vpbroadcastq 30(%rsp), %zmm0
  vpsrlvq %zmm1, %zmm0, %zmm2
  vpandq %zmm3, %zmm2, %zmm2
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52luq %zmm5, %zmm2, %zmm9
  vpsrlq $28, %zmm9, %zmm2
  vpsrlvq %zmm4, %zmm0, %zmm0
  vpandq %zmm6, %zmm0, %zmm0
  vpsubq %zmm6, %zmm0, %zmm0
  vpternlogq $40, %zmm7, %zmm0, %zmm2
  vpternlogq $60, %zmm8, %zmm8, %zmm0
  vmovdqu64 %zmm0, 1152(%rsp)
  vpsllq $32, %zmm2, %zmm0
  vpaddq %zmm0, %zmm2, %zmm0
  vpshufd $216, %zmm0, %zmm0
  vmovdqu64 %zmm0, 448(%rsp)
  vpbroadcastq 36(%rsp), %zmm0
  vpsrlvq %zmm1, %zmm0, %zmm2
  vpandq %zmm3, %zmm2, %zmm2
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52luq %zmm5, %zmm2, %zmm9
  vpsrlq $28, %zmm9, %zmm2
  vpsrlvq %zmm4, %zmm0, %zmm0
  vpandq %zmm6, %zmm0, %zmm0
  vpsubq %zmm6, %zmm0, %zmm0
  vpternlogq $40, %zmm7, %zmm0, %zmm2
  vpternlogq $60, %zmm8, %zmm8, %zmm0
  vmovdqu64 %zmm0, 1216(%rsp)
  vpsllq $32, %zmm2, %zmm0
  vpaddq %zmm0, %zmm2, %zmm0
  vpshufd $216, %zmm0, %zmm0
  vmovdqu64 %zmm0, 512(%rsp)
  vpbroadcastq 42(%rsp), %zmm0
  vpsrlvq %zmm1, %zmm0, %zmm2
  vpandq %zmm3, %zmm2, %zmm2
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52luq %zmm5, %zmm2, %zmm9
  vpsrlq $28, %zmm9, %zmm2
  vpsrlvq %zmm4, %zmm0, %zmm0
  vpandq %zmm6, %zmm0, %zmm0
  vpsubq %zmm6, %zmm0, %zmm0
  vpternlogq $40, %zmm7, %zmm0, %zmm2
  vpternlogq $60, %zmm8, %zmm8, %zmm0
  vmovdqu64 %zmm0, 1280(%rsp)
  vpsllq $32, %zmm2, %zmm0
  vpaddq %zmm0, %zmm2, %zmm0
  vpshufd $216, %zmm0, %zmm0
  vmovdqu64 %zmm0, 576(%rsp)
  vpbroadcastq 48(%rsp), %zmm0
  vpsrlvq %zmm1, %zmm0, %zmm2
  vpandq %zmm3, %zmm2, %zmm2
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52luq %zmm5, %zmm2, %zmm9
  vpsrlq $28, %zmm9, %zmm2
  vpsrlvq %zmm4, %zmm0, %zmm0
  vpandq %zmm6, %zmm0, %zmm0
  vpsubq %zmm6, %zmm0, %zmm0
  vpternlogq $40, %zmm7, %zmm0, %zmm2
  vpbroadcastq Lu_constants+656(%rip), %zmm9
  vpternlogq $60, %zmm9, %zmm9, %zmm0
  vmovdqu64 %zmm0, 1344(%rsp)
  vpsllq $32, %zmm2, %zmm0
  vpaddq %zmm0, %zmm2, %zmm0
  vpshufd $216, %zmm0, %zmm0
  vmovdqu64 %zmm0, 640(%rsp)
  vpbroadcastq 54(%rsp), %zmm0
  vpsrlvq %zmm1, %zmm0, %zmm2
  vpandq %zmm3, %zmm2, %zmm2
  vpxorq %xmm10, %xmm10, %xmm10
  vpmadd52luq %zmm5, %zmm2, %zmm10
  vpsrlq $28, %zmm10, %zmm2
  vpsrlvq %zmm4, %zmm0, %zmm0
  vpandq %zmm6, %zmm0, %zmm0
  vpsubq %zmm6, %zmm0, %zmm0
  vpternlogq $40, %zmm7, %zmm0, %zmm2
  vpternlogq $60, %zmm9, %zmm9, %zmm0
  vmovdqu64 %zmm0, 1408(%rsp)
  vpsllq $32, %zmm2, %zmm0
  vpaddq %zmm0, %zmm2, %zmm0
  vpshufd $216, %zmm0, %zmm0
  vmovdqu64 %zmm0, 704(%rsp)
  vpbroadcastq 60(%rsp), %zmm0
  vpsrlvq %zmm1, %zmm0, %zmm1
  vpandq %zmm3, %zmm1, %zmm1
  vpxorq %xmm2, %xmm2, %xmm2
  vpmadd52luq %zmm5, %zmm1, %zmm2
  vpsrlq $28, %zmm2, %zmm1
  vpsrlvq %zmm4, %zmm0, %zmm0
  vpandq %zmm6, %zmm0, %zmm0
  vpsubq %zmm6, %zmm0, %zmm0
  vpternlogq $40, %zmm7, %zmm0, %zmm1
  vpternlogq $60, %zmm8, %zmm8, %zmm0
  vmovdqu64 %zmm0, 1472(%rsp)
  vpsllq $32, %zmm1, %zmm0
  vpaddq %zmm0, %zmm1, %zmm0
  vpshufd $216, %zmm0, %zmm0
  vmovdqu64 %zmm0, 768(%rsp)
  leaq 4416(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+13056(%rip), %rsi
  leaq 320(%rsp), %rdx
  call Lu_ifma521wide0
  leaq 5120(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+8704(%rip), %rsi
  leaq 256(%rsp), %rdx
  call Lu_ifma521wide0
  leaq 5824(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+4352(%rip), %rsi
  leaq 192(%rsp), %rdx
  call Lu_ifma521wide0
  leaq 6528(%rsp), %rdi
  leaq 7232(%rsp), %rbx
  leaq 4416(%rsp), %rsi
  leaq 5120(%rsp), %rdx
  call Lu_ifma521wide1
  leaq 7936(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+0(%rip), %rsi
  leaq 128(%rsp), %rdx
  call Lu_ifma521wide0
  leaq 8640(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+21760(%rip), %rsi
  leaq 448(%rsp), %rdx
  call Lu_ifma521wide0
  leaq 9344(%rsp), %rdi
  leaq 10048(%rsp), %rbx
  leaq 5824(%rsp), %rsi
  leaq 7936(%rsp), %rdx
  call Lu_ifma521wide2
  leaq 5824(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+17408(%rip), %rsi
  leaq 384(%rsp), %rdx
  call Lu_ifma521wide0
  leaq 7936(%rsp), %rdi
  leaq 6528(%rsp), %rsi
  leaq 9344(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521wide3
  leaq 6528(%rsp), %rdi
  leaq 10752(%rsp), %rbx
  leaq 8640(%rsp), %rsi
  leaq 5824(%rsp), %rdx
  call Lu_ifma521wide1
  leaq 11456(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+30464(%rip), %rsi
  leaq 576(%rsp), %rdx
  call Lu_ifma521wide0
  leaq 12160(%rsp), %rdi
  leaq 6528(%rsp), %rsi
  leaq 7936(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521wide3
  leaq 6528(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+26112(%rip), %rsi
  leaq 512(%rsp), %rdx
  call Lu_ifma521wide0
  leaq 12864(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+39168(%rip), %rsi
  leaq 704(%rsp), %rdx
  call Lu_ifma521wide0
  leaq 13568(%rsp), %rdi
  leaq 14272(%rsp), %rbx
  leaq 11456(%rsp), %rsi
  leaq 6528(%rsp), %rdx
  call Lu_ifma521wide4
  leaq 6528(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+34816(%rip), %rsi
  leaq 640(%rsp), %rdx
  call Lu_ifma521wide0
  leaq 11456(%rsp), %rdi
  leaq 13568(%rsp), %rsi
  leaq 12160(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521wide3
  leaq 14976(%rsp), %rdi
  leaq 15680(%rsp), %rbx
  leaq 12864(%rsp), %rsi
  leaq 6528(%rsp), %rdx
  call Lu_ifma521wide4
  leaq 16384(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+41344(%rip), %rsi
  leaq 704(%rsp), %rdx
  leaq 1408(%rsp), %rcx
  call Lu_ifma521wide5
  leaq 17088(%rsp), %rdi
  leaq 14976(%rsp), %rsi
  leaq 11456(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 17792(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+36992(%rip), %rsi
  leaq 640(%rsp), %rdx
  leaq 1344(%rsp), %rcx
  call Lu_ifma521wide5
  leaq 18496(%rsp), %rdi
  leaq 17088(%rsp), %rsi
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521wide6
  leaq 19200(%rsp), %rdi
  leaq 19904(%rsp), %rbx
  leaq 16384(%rsp), %rsi
  leaq 17792(%rsp), %rdx
  call Lu_ifma521wide4
  leaq 16384(%rsp), %rdi
  leaq 17088(%rsp), %rsi
  leaq 18496(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521wide3
  leaq 17792(%rsp), %rdi
  leaq 15680(%rsp), %rsi
  leaq 18496(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 15680(%rsp), %rdi
  leaq 19200(%rsp), %rsi
  leaq 11456(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 11456(%rsp), %rdi
  leaq 14976(%rsp), %rsi
  leaq 12160(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521wide3
  leaq 12160(%rsp), %rdi
  leaq 15680(%rsp), %rsi
  leaq 17792(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521wide7
  leaq 14976(%rsp), %rdi
  leaq 12864(%rsp), %rsi
  leaq 6528(%rsp), %rdx
  call Lu_ifma521wide8
  leaq 6528(%rsp), %rdi
  leaq 12160(%rsp), %rsi
  leaq 17792(%rsp), %rdx
  call Lu_ifma521wide9
  leaq 12864(%rsp), %rdi
  leaq 13568(%rsp), %rsi
  leaq 14976(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 13568(%rsp), %rdi
  leaq 15680(%rsp), %rsi
  leaq 6528(%rsp), %rdx
  leaq 19904(%rsp), %rcx
  leaq 16384(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide10
  leaq 6528(%rsp), %rdi
  leaq 14272(%rsp), %rsi
  leaq 18496(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 14272(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+32640(%rip), %rsi
  leaq 576(%rsp), %rdx
  leaq 1280(%rsp), %rcx
  call Lu_ifma521wide5
  leaq 14976(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+28288(%rip), %rsi
  leaq 512(%rsp), %rdx
  leaq 1216(%rsp), %rcx
  call Lu_ifma521wide5
  leaq 15680(%rsp), %rdi
  leaq 12864(%rsp), %rsi
  leaq 7936(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521wide3
  leaq 7936(%rsp), %rdi
  leaq 17792(%rsp), %rbx
  leaq 14272(%rsp), %rsi
  leaq 14976(%rsp), %rdx
  call Lu_ifma521wide4
  leaq 14272(%rsp), %rdi
  leaq 12864(%rsp), %rsi
  leaq 10752(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 10752(%rsp), %rdi
  leaq 7936(%rsp), %rsi
  leaq 11456(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 7936(%rsp), %rdi
  leaq 5824(%rsp), %rsi
  leaq 8640(%rsp), %rdx
  call Lu_ifma521wide11
  leaq 5824(%rsp), %rdi
  leaq 10752(%rsp), %rsi
  leaq 6528(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521wide7
  leaq 8640(%rsp), %rdi
  leaq 7936(%rsp), %rsi
  leaq 18496(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 7936(%rsp), %rdi
  leaq 5824(%rsp), %rsi
  leaq 6528(%rsp), %rdx
  call Lu_ifma521wide9
  leaq 6528(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+23936(%rip), %rsi
  leaq 448(%rsp), %rdx
  leaq 1152(%rsp), %rcx
  call Lu_ifma521wide5
  leaq 11456(%rsp), %rdi
  leaq 10752(%rsp), %rsi
  leaq 7936(%rsp), %rdx
  leaq 17792(%rsp), %rcx
  leaq 16384(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide10
  leaq 7936(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+19584(%rip), %rsi
  leaq 384(%rsp), %rdx
  leaq 1088(%rsp), %rcx
  call Lu_ifma521wide5
  leaq 10752(%rsp), %rdi
  leaq 14272(%rsp), %rsi
  leaq 9344(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521wide3
  leaq 9344(%rsp), %rdi
  leaq 12864(%rsp), %rbx
  leaq 6528(%rsp), %rsi
  leaq 7936(%rsp), %rdx
  call Lu_ifma521wide4
  leaq 6528(%rsp), %rdi
  leaq 14272(%rsp), %rsi
  leaq 7232(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521wide3
  leaq 7232(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  leaq 15680(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 7936(%rsp), %rdi
  leaq 5120(%rsp), %rsi
  leaq 4416(%rsp), %rdx
  call Lu_ifma521wide11
  leaq 4416(%rsp), %rdi
  leaq 7232(%rsp), %rsi
  leaq 8640(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521wide7
  leaq 5120(%rsp), %rdi
  leaq 7936(%rsp), %rsi
  leaq 18496(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 7936(%rsp), %rdi
  leaq 4416(%rsp), %rsi
  leaq 8640(%rsp), %rdx
  call Lu_ifma521wide9
  leaq 8640(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+15232(%rip), %rsi
  leaq 320(%rsp), %rdx
  leaq 1024(%rsp), %rcx
  call Lu_ifma521wide5
  leaq 9344(%rsp), %rdi
  leaq 7232(%rsp), %rsi
  leaq 7936(%rsp), %rdx
  leaq 12864(%rsp), %rcx
  leaq 16384(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide10
  leaq 7232(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+10880(%rip), %rsi
  leaq 256(%rsp), %rdx
  leaq 960(%rsp), %rcx
  call Lu_ifma521wide5
  leaq 7936(%rsp), %rdi
  leaq 10048(%rsp), %rsi
  leaq 18496(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 10048(%rsp), %rdi
  leaq 12864(%rsp), %rbx
  leaq 8640(%rsp), %rsi
  leaq 7232(%rsp), %rdx
  call Lu_ifma521wide4
  leaq 7232(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+6528(%rip), %rsi
  leaq 192(%rsp), %rdx
  leaq 896(%rsp), %rcx
  call Lu_ifma521wide5
  leaq 8640(%rsp), %rdi
  leaq 10048(%rsp), %rsi
  leaq 10752(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 10048(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+2176(%rip), %rsi
  leaq 128(%rsp), %rdx
  leaq 832(%rsp), %rcx
  call Lu_ifma521wide5
  leaq 10752(%rsp), %rdi
  leaq 8640(%rsp), %rsi
  leaq 5120(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521wide7
  leaq 14272(%rsp), %rdi
  leaq 14976(%rsp), %rbx
  leaq 7232(%rsp), %rsi
  leaq 10048(%rsp), %rdx
  call Lu_ifma521wide4
  leaq 7232(%rsp), %rdi
  leaq 10752(%rsp), %rsi
  leaq 5120(%rsp), %rdx
  call Lu_ifma521wide9
  leaq 5120(%rsp), %rdi
  leaq 14272(%rsp), %rsi
  leaq 6528(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 6528(%rsp), %rdi
  leaq 8640(%rsp), %rsi
  leaq 7232(%rsp), %rdx
  leaq 12864(%rsp), %rcx
  leaq 16384(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide10
  leaq 7232(%rsp), %rdi
  leaq 5120(%rsp), %rsi
  leaq 7936(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521wide7
  leaq 8640(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+43520(%rip), %rsi
  leaq 768(%rsp), %rdx
  call Lu_ifma521wide0
  leaq 10048(%rsp), %rdi
  leaq 7232(%rsp), %rsi
  leaq 7936(%rsp), %rdx
  call Lu_ifma521wide9
  leaq 7936(%rsp), %rdi
  leaq 8640(%rsp), %rsi
  leaq 18496(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 8640(%rsp), %rdi
  leaq 5120(%rsp), %rsi
  leaq 10048(%rsp), %rdx
  leaq 14976(%rsp), %rcx
  leaq 16384(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide10
  leaq 5120(%rsp), %rdi
  leaq Lu_ifma521wide0_comb+45696(%rip), %rsi
  leaq 768(%rsp), %rdx
  leaq 1472(%rsp), %rcx
  call Lu_ifma521wide5
  leaq 10048(%rsp), %rdi
  leaq 12864(%rsp), %rbx
  leaq 5824(%rsp), %rsi
  leaq 4416(%rsp), %rdx
  call Lu_ifma521wide12
  leaq 4416(%rsp), %rdi
  leaq 5120(%rsp), %rsi
  call Lu_ifma521wide13
  leaq 5120(%rsp), %rdi
  leaq 5824(%rsp), %rbx
  leaq 10752(%rsp), %rsi
  leaq 7232(%rsp), %rdx
  call Lu_ifma521wide14
  leaq 7232(%rsp), %rdi
  leaq 4416(%rsp), %rsi
  leaq 16384(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 4416(%rsp), %rdi
  leaq 10048(%rsp), %rsi
  leaq 5120(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521wide3
  leaq 10752(%rsp), %rdi
  leaq 14272(%rsp), %rbx
  leaq 7936(%rsp), %rsi
  leaq 12160(%rsp), %rdx
  call Lu_ifma521wide12
  leaq 14976(%rsp), %rdi
  leaq 15680(%rsp), %rbx
  leaq 7232(%rsp), %rsi
  leaq 13568(%rsp), %rdx
  call Lu_ifma521wide12
  leaq 7232(%rsp), %rdi
  leaq 10752(%rsp), %rsi
  leaq 4416(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 13568(%rsp), %rdi
  leaq 14976(%rsp), %rsi
  leaq 4416(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 4416(%rsp), %rdi
  leaq 7232(%rsp), %rsi
  call Lu_ifma521wide13
  leaq 14976(%rsp), %rdi
  leaq 10752(%rsp), %rsi
  leaq 5120(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521wide3
  leaq 5120(%rsp), %rdi
  leaq 4416(%rsp), %rsi
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521wide6
  leaq 4416(%rsp), %rdi
  leaq 7936(%rsp), %rsi
  leaq 12160(%rsp), %rdx
  call Lu_ifma521wide15
  leaq 7936(%rsp), %rdi
  leaq 7232(%rsp), %rsi
  leaq 5120(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521wide3
  leaq 10752(%rsp), %rdi
  leaq 14272(%rsp), %rsi
  leaq 5120(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 12160(%rsp), %rdi
  leaq 10048(%rsp), %rsi
  leaq 4416(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521wide3
  leaq 4416(%rsp), %rdi
  leaq 13568(%rsp), %rsi
  leaq 10752(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521wide7
  leaq 10048(%rsp), %rdi
  leaq 12864(%rsp), %rsi
  leaq 5120(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 12864(%rsp), %rdi
  leaq 4416(%rsp), %rsi
  leaq 10752(%rsp), %rdx
  call Lu_ifma521wide9
  leaq 10752(%rsp), %rdi
  leaq 14272(%rsp), %rbx
  leaq 11456(%rsp), %rsi
  leaq 9344(%rsp), %rdx
  call Lu_ifma521wide12
  leaq 9344(%rsp), %rdi
  leaq 13568(%rsp), %rsi
  leaq 12864(%rsp), %rdx
  leaq 15680(%rsp), %rcx
  leaq 7936(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide10
  leaq 11456(%rsp), %rdi
  leaq 10752(%rsp), %rsi
  leaq 14976(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 10752(%rsp), %rdi
  leaq 5824(%rsp), %rsi
  leaq 5120(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 5120(%rsp), %rdi
  leaq 11456(%rsp), %rsi
  leaq 10048(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521wide7
  leaq 5824(%rsp), %rdi
  leaq 12864(%rsp), %rbx
  leaq 6528(%rsp), %rsi
  leaq 8640(%rsp), %rdx
  call Lu_ifma521wide12
  leaq 6528(%rsp), %rdi
  leaq 5120(%rsp), %rsi
  leaq 10048(%rsp), %rdx
  call Lu_ifma521wide9
  leaq 8640(%rsp), %rdi
  leaq 5824(%rsp), %rsi
  leaq 12160(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 5824(%rsp), %rdi
  leaq 11456(%rsp), %rsi
  leaq 6528(%rsp), %rdx
  leaq 14272(%rsp), %rcx
  leaq 7936(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide10
  leaq 6528(%rsp), %rdi
  leaq 8640(%rsp), %rsi
  leaq 10752(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521wide7
  leaq 10048(%rsp), %rdi
  leaq 17088(%rsp), %rsi
  call Lu_ifma521wide16
  leaq 11456(%rsp), %rdi
  leaq 6528(%rsp), %rsi
  leaq 10752(%rsp), %rdx
  call Lu_ifma521wide9
  leaq 10752(%rsp), %rdi
  leaq 7232(%rsp), %rsi
  leaq 10048(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521wide3
  leaq 7232(%rsp), %rdi
  leaq 8640(%rsp), %rsi
  leaq 11456(%rsp), %rdx
  leaq 12864(%rsp), %rcx
  leaq 7936(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide10
  leaq 7936(%rsp), %rdi
  leaq 8640(%rsp), %rbx
  leaq 5120(%rsp), %rsi
  leaq 6528(%rsp), %rdx
  call Lu_ifma521wide17
  leaq 10048(%rsp), %rdi
  leaq 11456(%rsp), %rbx
  leaq 6528(%rsp), %rsi
  leaq 5120(%rsp), %rdx
  call Lu_ifma521wide18
  leaq 5120(%rsp), %rdi
  leaq 7936(%rsp), %rsi
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521wide6
  leaq 6528(%rsp), %rdi
  leaq 7936(%rsp), %rbx
  leaq 5824(%rsp), %rsi
  leaq 7232(%rsp), %rdx
  call Lu_ifma521wide12
  leaq 5824(%rsp), %rdi
  leaq 5120(%rsp), %rsi
  leaq 8640(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521wide3
  leaq 7232(%rsp), %rdi
  leaq 5120(%rsp), %rsi
  leaq 10048(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 8640(%rsp), %rdi
  leaq 5120(%rsp), %rsi
  call Lu_ifma521wide16
  leaq 5120(%rsp), %rdi
  leaq 6528(%rsp), %rsi
  leaq 7232(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521wide7
  leaq 10048(%rsp), %rdi
  leaq 4416(%rsp), %rsi
  leaq 8640(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 4416(%rsp), %rdi
  leaq 5120(%rsp), %rsi
  leaq 7232(%rsp), %rdx
  call Lu_ifma521wide9
  leaq 7232(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  call Lu_ifma521wide13
  leaq 8640(%rsp), %rdi
  leaq 6528(%rsp), %rsi
  leaq 4416(%rsp), %rdx
  leaq 7936(%rsp), %rcx
  leaq 5824(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide10
  leaq 4416(%rsp), %rdi
  leaq 7232(%rsp), %rsi
  leaq 5824(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 5824(%rsp), %rdi
  leaq 11456(%rsp), %rsi
  leaq 10752(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521wide3
  leaq 6528(%rsp), %rdi
  leaq 7232(%rsp), %rbx
  leaq 10048(%rsp), %rsi
  leaq 5120(%rsp), %rdx
  call Lu_ifma521wide12
  leaq 5120(%rsp), %rdi
  leaq 6528(%rsp), %rsi
  leaq 5824(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 5824(%rsp), %rdi
  leaq 7936(%rsp), %rbx
  leaq 5120(%rsp), %rsi
  call Lu_ifma521wide19
  leaq 9344(%rsp), %rdi
  leaq 5120(%rsp), %rsi
  leaq 5824(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 5824(%rsp), %rdi
  leaq 10048(%rsp), %rbx
  leaq 4416(%rsp), %rsi
  leaq 8640(%rsp), %rdx
  call Lu_ifma521wide12
  leaq 4416(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  call Lu_ifma521wide20
  leaq 8640(%rsp), %rdi
  leaq 7936(%rsp), %rsi
  leaq 4416(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 7936(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  leaq 4416(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 4416(%rsp), %rdi
  leaq 7936(%rsp), %rsi
  call Lu_ifma521wide21
  leaq 7936(%rsp), %rdi
  leaq 8640(%rsp), %rsi
  leaq 4416(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521wide3
  leaq 3008(%rsp), %rdi
  leaq 5120(%rsp), %rsi
  leaq 7936(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 4416(%rsp), %rdi
  leaq 6528(%rsp), %rsi
  leaq 7936(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 5120(%rsp), %rdi
  leaq 5824(%rsp), %rsi
  leaq 7936(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 5824(%rsp), %rdi
  leaq 4416(%rsp), %rsi
  call Lu_ifma521wide13
  leaq 3712(%rsp), %rdi
  leaq 3008(%rsp), %rsi
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521wide6
  leaq 6528(%rsp), %rdi
  leaq 5824(%rsp), %rsi
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521wide6
  leaq 5824(%rsp), %rdi
  leaq 4416(%rsp), %rsi
  leaq 6528(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521wide3
  leaq 4416(%rsp), %rdi
  leaq 7232(%rsp), %rsi
  leaq 6528(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 6528(%rsp), %rdi
  leaq 5120(%rsp), %rsi
  leaq 4416(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521wide7
  leaq 7232(%rsp), %rdi
  leaq 6528(%rsp), %rsi
  leaq 4416(%rsp), %rdx
  call Lu_ifma521wide9
  leaq 1600(%rsp), %rdi
  leaq 6528(%rsp), %rsi
  call Lu_ifma521wide22
  leaq 4416(%rsp), %rdi
  leaq 5120(%rsp), %rsi
  leaq 7232(%rsp), %rdx
  leaq 10048(%rsp), %rcx
  leaq 5824(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide10
  leaq 2304(%rsp), %rdi
  leaq 4416(%rsp), %rsi
  call Lu_ifma521wide22
Lfastp521_comb_zen5_join:
  vpxorq %xmm0, %xmm0, %xmm0
  vmovdqu64 Lu_wide+46784(%rip), %zmm1
  vmovdqu64 2304(%rsp), %zmm2
  vmovdqu64 1600(%rsp), %zmm3
  vpermt2q %zmm2, %zmm1, %zmm3
  vmovdqu64 Lu_wide+46848(%rip), %zmm4
  vpermt2q Lu_wide+46912(%rip), %zmm4, %zmm3
  vmovdqu64 %zmm3, 4512(%rsp)
  vmovdqu64 %zmm0, 4608(%rsp)
  vmovdqu64 1600(%rsp), %zmm3
  vmovdqu64 %zmm3, 4672(%rsp)
  vmovdqu64 Lu_wide+46976(%rip), %zmm3
  vpermt2q %zmm0, %zmm3, %zmm2
  vmovdqu64 %zmm2, 4736(%rsp)
  vpxorq %xmm0, %xmm0, %xmm0
  vmovdqu64 2368(%rsp), %zmm2
  vmovdqu64 1664(%rsp), %zmm5
  vpermt2q %zmm2, %zmm1, %zmm5
  vpbroadcastq Lu_constants+336(%rip), %zmm6
  vpermt2q %zmm6, %zmm4, %zmm5
  vmovdqu64 %zmm5, 4896(%rsp)
  vmovdqu64 %zmm0, 4992(%rsp)
  vmovdqu64 1664(%rsp), %zmm5
  vmovdqu64 %zmm5, 5056(%rsp)
  vpermt2q %zmm0, %zmm3, %zmm2
  vmovdqu64 %zmm2, 5120(%rsp)
  vpxorq %xmm0, %xmm0, %xmm0
  vmovdqu64 2432(%rsp), %zmm2
  vmovdqu64 1728(%rsp), %zmm5
  vpermt2q %zmm2, %zmm1, %zmm5
  vpermt2q %zmm6, %zmm4, %zmm5
  vmovdqu64 %zmm5, 5280(%rsp)
  vmovdqu64 %zmm0, 5376(%rsp)
  vmovdqu64 1728(%rsp), %zmm5
  vmovdqu64 %zmm5, 5440(%rsp)
  vpermt2q %zmm0, %zmm3, %zmm2
  vmovdqu64 %zmm2, 5504(%rsp)
  vpxorq %xmm0, %xmm0, %xmm0
  vmovdqu64 2496(%rsp), %zmm2
  vmovdqu64 1792(%rsp), %zmm5
  vpermt2q %zmm2, %zmm1, %zmm5
  vpermt2q %zmm6, %zmm4, %zmm5
  vmovdqu64 %zmm5, 5664(%rsp)
  vmovdqu64 %zmm0, 5760(%rsp)
  vmovdqu64 1792(%rsp), %zmm5
  vmovdqu64 %zmm5, 5824(%rsp)
  vpermt2q %zmm0, %zmm3, %zmm2
  vmovdqu64 %zmm2, 5888(%rsp)
  vpxorq %xmm0, %xmm0, %xmm0
  vmovdqu64 2560(%rsp), %zmm2
  vmovdqu64 1856(%rsp), %zmm5
  vpermt2q %zmm2, %zmm1, %zmm5
  vpermt2q %zmm6, %zmm4, %zmm5
  vmovdqu64 %zmm5, 6048(%rsp)
  vmovdqu64 %zmm0, 6144(%rsp)
  vmovdqu64 1856(%rsp), %zmm5
  vmovdqu64 %zmm5, 6208(%rsp)
  vpermt2q %zmm0, %zmm3, %zmm2
  vmovdqu64 %zmm2, 6272(%rsp)
  vpxorq %xmm0, %xmm0, %xmm0
  vmovdqu64 2624(%rsp), %zmm2
  vmovdqu64 1920(%rsp), %zmm5
  vpermt2q %zmm2, %zmm1, %zmm5
  vpermt2q %zmm6, %zmm4, %zmm5
  vmovdqu64 %zmm5, 6432(%rsp)
  vmovdqu64 %zmm0, 6528(%rsp)
  vmovdqu64 1920(%rsp), %zmm5
  vmovdqu64 %zmm5, 6592(%rsp)
  vpermt2q %zmm0, %zmm3, %zmm2
  vmovdqu64 %zmm2, 6656(%rsp)
  vpxorq %xmm0, %xmm0, %xmm0
  vmovdqu64 2688(%rsp), %zmm2
  vmovdqu64 1984(%rsp), %zmm5
  vpermt2q %zmm2, %zmm1, %zmm5
  vpermt2q %zmm6, %zmm4, %zmm5
  vmovdqu64 %zmm5, 6816(%rsp)
  vmovdqu64 %zmm0, 6912(%rsp)
  vmovdqu64 1984(%rsp), %zmm5
  vmovdqu64 %zmm5, 6976(%rsp)
  vpermt2q %zmm0, %zmm3, %zmm2
  vmovdqu64 %zmm2, 7040(%rsp)
  vpxorq %xmm0, %xmm0, %xmm0
  vmovdqu64 2752(%rsp), %zmm2
  vmovdqu64 2048(%rsp), %zmm5
  vpermt2q %zmm2, %zmm1, %zmm5
  vpermt2q %zmm6, %zmm4, %zmm5
  vmovdqu64 %zmm5, 7200(%rsp)
  vmovdqu64 %zmm0, 7296(%rsp)
  vmovdqu64 2048(%rsp), %zmm5
  vmovdqu64 %zmm5, 7360(%rsp)
  vpermt2q %zmm0, %zmm3, %zmm2
  vmovdqu64 %zmm2, 7424(%rsp)
  vpxorq %xmm0, %xmm0, %xmm0
  vmovdqu64 2816(%rsp), %zmm2
  vmovdqu64 2112(%rsp), %zmm5
  vpermt2q %zmm2, %zmm1, %zmm5
  vpermt2q %zmm6, %zmm4, %zmm5
  vmovdqu64 %zmm5, 7584(%rsp)
  vmovdqu64 %zmm0, 7680(%rsp)
  vmovdqu64 2112(%rsp), %zmm5
  vmovdqu64 %zmm5, 7744(%rsp)
  vpermt2q %zmm0, %zmm3, %zmm2
  vmovdqu64 %zmm2, 7808(%rsp)
  vpxorq %xmm0, %xmm0, %xmm0
  vmovdqu64 2880(%rsp), %zmm2
  vmovdqu64 2176(%rsp), %zmm5
  vpermt2q %zmm2, %zmm1, %zmm5
  vpermt2q %zmm6, %zmm4, %zmm5
  vmovdqu64 %zmm5, 7968(%rsp)
  vmovdqu64 %zmm0, 8064(%rsp)
  vmovdqu64 2176(%rsp), %zmm5
  vmovdqu64 %zmm5, 8128(%rsp)
  vpermt2q %zmm0, %zmm3, %zmm2
  vmovdqu64 %zmm2, 8192(%rsp)
  vpxorq %xmm0, %xmm0, %xmm0
  vmovdqu64 2944(%rsp), %zmm2
  vmovdqu64 2240(%rsp), %zmm5
  vpermt2q %zmm2, %zmm1, %zmm5
  vpermt2q %zmm6, %zmm4, %zmm5
  vmovdqu64 %zmm5, 8352(%rsp)
  vmovdqu64 %zmm0, 8448(%rsp)
  vmovdqu64 2240(%rsp), %zmm1
  vmovdqu64 %zmm1, 8512(%rsp)
  vpermt2q %zmm0, %zmm3, %zmm2
  vmovdqu64 %zmm2, 8576(%rsp)
  movq %r13, %rbx
  leaq 4416(%rsp), %r9
  leaq 4712(%rsp), %r11
  leaq 4784(%rsp), %r13
  movl $7, %r10d
  call Lu_ifma521wide_step
Lfastp521_comb_zen5_end:
  movq %rbx, %r13
  vmovdqu 4536(%rsp), %ymm0
  vmovdqu %ymm0, 8640(%rsp)
  vmovdqu %ymm0, 8672(%rsp)
  vmovdqu 4920(%rsp), %ymm0
  vmovdqu %ymm0, 8704(%rsp)
  vmovdqu %ymm0, 8736(%rsp)
  vmovdqu 5304(%rsp), %ymm0
  vmovdqu %ymm0, 8768(%rsp)
  vmovdqu %ymm0, 8800(%rsp)
  vmovdqu 5688(%rsp), %ymm0
  vmovdqu %ymm0, 8832(%rsp)
  vmovdqu %ymm0, 8864(%rsp)
  vmovdqu 6072(%rsp), %ymm0
  vmovdqu %ymm0, 8896(%rsp)
  vmovdqu %ymm0, 8928(%rsp)
  vmovdqu 6456(%rsp), %ymm0
  vmovdqu %ymm0, 8960(%rsp)
  vmovdqu %ymm0, 8992(%rsp)
  vmovdqu 6840(%rsp), %ymm0
  vmovdqu %ymm0, 9024(%rsp)
  vmovdqu %ymm0, 9056(%rsp)
  vmovdqu 7224(%rsp), %ymm0
  vmovdqu %ymm0, 9088(%rsp)
  vmovdqu %ymm0, 9120(%rsp)
  vmovdqu 7608(%rsp), %ymm0
  vmovdqu %ymm0, 9152(%rsp)
  vmovdqu %ymm0, 9184(%rsp)
  vmovdqu 7992(%rsp), %ymm0
  vmovdqu %ymm0, 9216(%rsp)
  vmovdqu %ymm0, 9248(%rsp)
  vmovdqu 8376(%rsp), %ymm0
  vmovdqu %ymm0, 9280(%rsp)
  vmovdqu %ymm0, 9312(%rsp)
  leaq 9344(%rsp), %rdi
  leaq 8640(%rsp), %rsi
  call Lu_ifma521wide23
  leaq 10048(%rsp), %rdi
  leaq 3008(%rsp), %rsi
  leaq 3712(%rsp), %rdx
  leaq 2304(%rsp), %rcx
  call Lu_ifma521wide24
  leaq 10752(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  leaq 10048(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  leaq 9344(%rsp), %rdi
  leaq 10048(%rsp), %rbx
  leaq 8640(%rsp), %rsi
  leaq 10752(%rsp), %rdx
  call Lu_ifma521wide25
  leaq 10752(%rsp), %rdi
  leaq 9344(%rsp), %rsi
  leaq 10048(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521wide3
  vpsllq $0, 10752(%rsp), %ymm0
  vmovdqu 11200(%rsp), %ymm1
  vpandq Lu_constants+1888(%rip){1to4}, %ymm1, %ymm2
  vpsllq $48, %ymm2, %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vpsrlq $10, %ymm1, %ymm1
  vmovdqu 10944(%rsp), %ymm2
  vpandq Lu_constants+1896(%rip){1to4}, %ymm2, %ymm3
  vpsllq $37, %ymm3, %ymm3
  vpaddq %ymm3, %ymm1, %ymm1
  vpsrlq $21, %ymm2, %ymm2
  vmovdqu 11392(%rsp), %ymm3
  vpandq Lu_constants+1904(%rip){1to4}, %ymm3, %ymm4
  vpsllq $27, %ymm4, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $31, %ymm3, %ymm3
  vmovdqu 11136(%rsp), %ymm4
  vpandq Lu_constants+1912(%rip){1to4}, %ymm4, %ymm5
  vpsllq $16, %ymm5, %ymm5
  vpaddq %ymm5, %ymm3, %ymm3
  vpsrlq $42, %ymm4, %ymm4
  vpsllq $5, 10880(%rsp), %ymm5
  vpaddq %ymm5, %ymm4, %ymm4
  vmovdqu 11328(%rsp), %ymm5
  vpandq Lu_constants+1496(%rip){1to4}, %ymm5, %ymm6
  vpsllq $53, %ymm6, %ymm6
  vpaddq %ymm6, %ymm4, %ymm4
  vpsrlq $5, %ymm5, %ymm5
  vmovdqu 11072(%rsp), %ymm6
  vpandq Lu_constants+1920(%rip){1to4}, %ymm6, %ymm7
  vpsllq $42, %ymm7, %ymm7
  vpaddq %ymm7, %ymm5, %ymm5
  vpsrlq $16, %ymm6, %ymm6
  vmovdqu 10816(%rsp), %ymm7
  vpandq Lu_constants+1928(%rip){1to4}, %ymm7, %ymm8
  vpsllq $31, %ymm8, %ymm8
  vpaddq %ymm8, %ymm6, %ymm6
  vpsrlq $27, %ymm7, %ymm7
  vmovdqu 11264(%rsp), %ymm8
  vpandq Lu_constants+1936(%rip){1to4}, %ymm8, %ymm9
  vpsllq $21, %ymm9, %ymm9
  vpaddq %ymm9, %ymm7, %ymm7
  vpsrlq $37, %ymm8, %ymm8
  vpsllq $10, 11008(%rsp), %ymm9
  vpaddq %ymm9, %ymm8, %ymm8
  vmovdqu Lu_wide+39584(%rip), %ymm9
  vmovdqa64 %ymm5, %ymm10
  vpermt2q %ymm6, %ymm9, %ymm10
  vmovdqa64 %ymm7, %ymm11
  vpermt2q %ymm8, %ymm9, %ymm11
  vmovdqu Lu_wide+39616(%rip), %ymm12
  vmovdqa64 %ymm10, %ymm13
  vpermt2q %ymm11, %ymm12, %ymm13
  vmovdqu64 %ymm13, 40(%r12)
  vmovdqa64 %ymm4, %ymm13
  vpermt2q %ymm5, %ymm9, %ymm13
  vmovdqa64 %ymm6, %ymm14
  vpermt2q %ymm7, %ymm9, %ymm14
  vmovdqa64 %ymm13, %ymm15
  vpermt2q %ymm14, %ymm12, %ymm15
  vmovdqu64 %ymm15, 32(%r12)
  vmovdqa64 %ymm0, %ymm15
  vpermt2q %ymm1, %ymm9, %ymm15
  vmovdqa64 %ymm2, %ymm16
  vpermt2q %ymm3, %ymm9, %ymm16
  vmovdqa64 %ymm15, %ymm9
  vpermt2q %ymm16, %ymm12, %ymm9
  vmovdqu64 %ymm9, 0(%r12)
  vmovdqu Lu_wide+39648(%rip), %ymm9
  vmovdqa64 %ymm5, %ymm17
  vpermt2q %ymm6, %ymm9, %ymm17
  vmovdqa64 %ymm7, %ymm18
  vpermt2q %ymm8, %ymm9, %ymm18
  vpermt2q %ymm18, %ymm12, %ymm17
  vmovdqu64 %ymm17, 112(%r12)
  vpermt2q %ymm5, %ymm9, %ymm4
  vpermt2q %ymm7, %ymm9, %ymm6
  vpermt2q %ymm6, %ymm12, %ymm4
  vmovdqu64 %ymm4, 104(%r12)
  vpermt2q %ymm1, %ymm9, %ymm0
  vpermt2q %ymm3, %ymm9, %ymm2
  vpermt2q %ymm2, %ymm12, %ymm0
  vmovdqu64 %ymm0, 72(%r12)
  vmovdqu Lu_wide+39680(%rip), %ymm0
  vpermt2q %ymm11, %ymm0, %ymm10
  vmovdqu64 %ymm10, 184(%r12)
  vpermt2q %ymm14, %ymm0, %ymm13
  vmovdqu64 %ymm13, 176(%r12)
  vpermt2q %ymm16, %ymm0, %ymm15
  vmovdqu64 %ymm15, 144(%r12)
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
  ret
  .p2align 4
Lu_ifma521wide_step:
  vmovdqu 112(%r9), %xmm0
  vmovdqu %xmm0, 800(%r9)
  vmovdqu 496(%r9), %xmm0
  vmovdqu %xmm0, 784(%r9)
  vmovdqu 880(%r9), %xmm0
  vmovdqu %xmm0, 768(%r9)
  vmovdqu 1264(%r9), %xmm0
  vmovdqu %xmm0, 432(%r9)
  vmovdqu 1648(%r9), %xmm0
  vmovdqu %xmm0, 416(%r9)
  vmovdqu 2032(%r9), %xmm0
  vmovdqu %xmm0, 400(%r9)
  vmovdqu 2416(%r9), %xmm0
  vmovdqu %xmm0, 384(%r9)
  vmovdqu 2800(%r9), %xmm0
  vmovdqu %xmm0, 48(%r9)
  vmovdqu 3184(%r9), %xmm0
  vmovdqu %xmm0, 32(%r9)
  vmovdqu 3568(%r9), %xmm0
  vmovdqu %xmm0, 16(%r9)
  vmovdqu 3952(%r9), %xmm0
  vmovdqu %xmm0, 0(%r9)
  vmovdqu 128(%r9), %xmm0
  vmovdqu %xmm0, 1952(%r9)
  vmovdqu 512(%r9), %xmm0
  vmovdqu %xmm0, 1936(%r9)
  vmovdqu 896(%r9), %xmm0
  vmovdqu %xmm0, 1920(%r9)
  vmovdqu 1280(%r9), %xmm0
  vmovdqu %xmm0, 1584(%r9)
  vmovdqu 1664(%r9), %xmm0
  vmovdqu %xmm0, 1568(%r9)
  vmovdqu 2048(%r9), %xmm0
  vmovdqu %xmm0, 1552(%r9)
  vmovdqu 2432(%r9), %xmm0
  vmovdqu %xmm0, 1536(%r9)
  vmovdqu 2816(%r9), %xmm0
  vmovdqu %xmm0, 1200(%r9)
  vmovdqu 3200(%r9), %xmm0
  vmovdqu %xmm0, 1184(%r9)
  vmovdqu 3584(%r9), %xmm0
  vmovdqu %xmm0, 1168(%r9)
  vmovdqu 3968(%r9), %xmm0
  vmovdqu %xmm0, 1152(%r9)
  vmovdqu 144(%r9), %xmm0
  vmovdqu %xmm0, 3104(%r9)
  vmovdqu 528(%r9), %xmm0
  vmovdqu %xmm0, 3088(%r9)
  vmovdqu 912(%r9), %xmm0
  vmovdqu %xmm0, 3072(%r9)
  vmovdqu 1296(%r9), %xmm0
  vmovdqu %xmm0, 2736(%r9)
  vmovdqu 1680(%r9), %xmm0
  vmovdqu %xmm0, 2720(%r9)
  vmovdqu 2064(%r9), %xmm0
  vmovdqu %xmm0, 2704(%r9)
  vmovdqu 2448(%r9), %xmm0
  vmovdqu %xmm0, 2688(%r9)
  vmovdqu 2832(%r9), %xmm0
  vmovdqu %xmm0, 2352(%r9)
  vmovdqu 3216(%r9), %xmm0
  vmovdqu %xmm0, 2336(%r9)
  vmovdqu 3600(%r9), %xmm0
  vmovdqu %xmm0, 2320(%r9)
  vmovdqu 3984(%r9), %xmm0
  vmovdqu %xmm0, 2304(%r9)
  vmovdqu64 2304(%r9), %zmm9
  vmovdqu64 1152(%r9), %zmm10
  vpunpckhqdq %zmm10, %zmm9, %zmm11
  vmovdqu64 2688(%r9), %zmm12
  vmovdqu64 1536(%r9), %zmm13
  vpunpckhqdq %zmm13, %zmm12, %zmm14
  vmovdqu64 3072(%r9), %zmm15
  vmovdqu64 1920(%r9), %zmm16
  vpunpckhqdq %zmm16, %zmm15, %zmm3
  movl $0xaa, %eax
  kmovw %eax, %k1
  vpblendmq 0(%r9), %zmm10, %zmm4{%k1}
  vpblendmq 384(%r9), %zmm13, %zmm5{%k1}
  vpblendmq 768(%r9), %zmm16, %zmm6{%k1}
  vpshufd $68, %zmm9, %zmm7
  vpshufd $68, %zmm12, %zmm0
  vpaddq Lu_wide+34176(%rip), %zmm11, %zmm1
  vpaddq Lu_wide+34240(%rip), %zmm14, %zmm2
  vpaddq Lu_wide+34304(%rip), %zmm3, %zmm3
  vpshufd $68, %zmm15, %zmm8
  vmovdqa64 %zmm0, %zmm9
  vmovdqa64 %zmm1, %zmm0
  vmovdqa64 %zmm2, %zmm1
  vmovdqa64 %zmm3, %zmm2
  vmovdqa64 %zmm4, %zmm3
  vmovdqa64 %zmm5, %zmm4
  vmovdqa64 %zmm6, %zmm5
  vmovdqa64 %zmm7, %zmm6
  vmovdqa64 %zmm9, %zmm7
  vpbroadcastq Lu_constants+336(%rip), %zmm9
  vpbroadcastq Lu_constants+336(%rip), %zmm10
  vmovdqu64 Lu_wide+34368(%rip), %zmm11
  jmp Lu_ifma521wide_step_loop
  .p2align 6, 0xcc
Lu_ifma521wide_step_loop:
  vmovdqu64 Lu_wide+34496(%rip), %zmm16
  vpshufd $68, %zmm3, %zmm17
  vbroadcasti64x2 (%r13), %zmm18
  vpshufd $68, %zmm4, %zmm19
  vbroadcasti64x2 1152(%r13), %zmm20
  vmovdqu64 %zmm7, 2688(%r14)
  vpshufd $68, %zmm5, %zmm21
  vpxorq %xmm22, %xmm22, %xmm22
  vpxorq %xmm23, %xmm23, %xmm23
  vpmadd52luq %zmm18, %zmm19, %zmm16
  vpxorq %xmm24, %xmm24, %xmm24
  vbroadcasti64x2 1536(%r13), %zmm25
  vpxorq %xmm26, %xmm26, %xmm26
  vbroadcasti64x2 384(%r13), %zmm27
  vpxorq %xmm28, %xmm28, %xmm28
  vpmadd52huq %zmm18, %zmm19, %zmm28
  valignq $2, %zmm17, %zmm19, %zmm29
  vmovdqu64 %zmm3, 2432(%r14)
  vpmadd52huq %zmm18, %zmm17, %zmm26
  movl $0x55, %eax
  kmovw %eax, %k1
  vpaddq %zmm29, %zmm29, %zmm30
  valignq $6, %zmm19, %zmm21, %zmm31
  vpmadd52luq %zmm27, %zmm29, %zmm24
  vpmadd52luq %zmm20, %zmm31, %zmm22
  vmovdqu64 Lu_wide+34560(%rip), %zmm3
  vmovdqu64 %zmm6, 2624(%r14)
  vmovdqu64 Lu_wide+34432(%rip), %zmm6
  vpmadd52luq %zmm18, %zmm17, %zmm6
  vpxorq %xmm7, %xmm7, %xmm7
  vbroadcasti64x2 768(%r13), %zmm12
  valignq $6, %zmm17, %zmm19, %zmm13
  vpaddq %zmm17, %zmm17, %zmm14
  vmovdqu64 %zmm4, 2496(%r14)
  vpmadd52luq %zmm25, %zmm19, %zmm6
  vpmadd52luq %zmm25, %zmm30, %zmm3
  vpmadd52huq %zmm27, %zmm29, %zmm23
  valignq $2, %zmm31, %zmm14, %zmm29
  vpmadd52huq %zmm25, %zmm19, %zmm26
  valignq $4, %zmm17, %zmm19, %zmm17
  valignq $2, %zmm19, %zmm21, %zmm4
  valignq $4, %zmm19, %zmm21, %zmm21
  vmovdqu64 %zmm5, 2560(%r14)
  vpxorq %xmm5, %xmm5, %xmm5
  vbroadcasti64x2 2688(%r13), %zmm15
  vpmadd52huq %zmm25, %zmm14, %zmm7
  vpmadd52luq %zmm27, %zmm4, %zmm22
  vmovdqu64 %zmm8, 2752(%r14)
  vpmadd52luq %zmm18, %zmm29, %zmm3
  vpmadd52huq %zmm25, %zmm29, %zmm28
  vpmadd52huq %zmm18, %zmm31, %zmm7
  vpmadd52luq %zmm20, %zmm13, %zmm24
  valignq $4, %zmm31, %zmm14, %zmm18
  vpmadd52huq %zmm12, %zmm21, %zmm28
  vpxorq %xmm8, %xmm8, %xmm8
  vpmadd52luq %zmm20, %zmm14, %zmm8
  vpmadd52huq %zmm20, %zmm13, %zmm23
  vpmadd52huq %zmm12, %zmm18, %zmm7
  vpmadd52huq %zmm20, %zmm31, %zmm5
  vpmadd52huq %zmm27, %zmm4, %zmm5
  vpaddq %zmm13, %zmm13, %zmm13
  vpmadd52luq %zmm12, %zmm21, %zmm16
  vpmadd52huq %zmm15, %zmm14, %zmm5
  vpmadd52luq %zmm25, %zmm29, %zmm16
  vpmadd52huq %zmm15, %zmm31, %zmm23
  vpmadd52luq %zmm15, %zmm14, %zmm22
  valignq $6, %zmm31, %zmm14, %zmm25
  vpmadd52luq %zmm12, %zmm25, %zmm3
  vpmadd52luq %zmm12, %zmm17, %zmm6
  vpmadd52luq %zmm27, %zmm18, %zmm8
  vpmadd52huq %zmm12, %zmm17, %zmm26
  vpxorq %xmm12, %xmm12, %xmm12
  vbroadcasti64x2 3072(%r13), %zmm14
  vpmadd52luq %zmm15, %zmm31, %zmm24
  vpaddq %zmm19, %zmm19, %zmm19
  vpmadd52huq %zmm14, %zmm19, %zmm7
  vpmadd52huq %zmm27, %zmm29, %zmm12
  vpmadd52luq %zmm15, %zmm19, %zmm8
  vbroadcasti64x2 1920(%r13), %zmm19
  vpaddq %zmm17, %zmm17, %zmm17
  vpmadd52luq %zmm19, %zmm17, %zmm8
  vpmadd52huq %zmm20, %zmm25, %zmm12
  vpmadd52huq %zmm19, %zmm30, %zmm12
  vpmadd52luq %zmm19, %zmm18, %zmm22
  vpmadd52huq %zmm15, %zmm13, %zmm12
  vbroadcasti64x2 2304(%r13), %zmm20
  vpmadd52luq %zmm20, %zmm25, %zmm16
  vpshufd $78, %zmm2, %zmm27
  vpsubq %zmm27, %zmm2, %zmm11{%k1}
  vmovdqu64 %zmm11, 768(%r9)
  vpmadd52luq %zmm20, %zmm21, %zmm6
  vmovdqu64 2752(%r14), %zmm11
  vpmadd52huq %zmm20, %zmm17, %zmm7
  vpmadd52huq %zmm19, %zmm4, %zmm23
  vbroadcasti64x2 3456(%r13), %zmm15
  vpsubq %zmm27, %zmm2, %zmm11{%k1}
  vpmadd52luq %zmm15, %zmm17, %zmm22
  vmovdqu64 %zmm22, 3264(%r14)
  vpshufd $78, %zmm1, %zmm22
  vpmadd52huq %zmm20, %zmm21, %zmm26
  vmovdqu64 %zmm27, 2816(%r14)
  vpaddq %zmm21, %zmm21, %zmm21
  vmovdqu64 %zmm2, 2752(%r14)
  vbroadcasti64x2 3840(%r13), %zmm27
  vpmadd52luq %zmm15, %zmm21, %zmm8
  vpmadd52luq %zmm19, %zmm4, %zmm24
  vpmadd52huq %zmm14, %zmm29, %zmm26
  vmovdqu64 2688(%r14), %zmm2
  vpsubq %zmm22, %zmm1, %zmm2{%k1}
  vpmadd52huq %zmm19, %zmm18, %zmm5
  vpmadd52luq %zmm14, %zmm29, %zmm6
  vmovdqu64 %zmm22, 2880(%r14)
  vpsubq %zmm22, %zmm1, %zmm10{%k1}
  vpmadd52luq %zmm15, %zmm18, %zmm24
  vpshufd $78, %zmm0, %zmm19
  vpmadd52luq %zmm27, %zmm25, %zmm6
  vpaddq %zmm31, %zmm31, %zmm22
  vmovdqu64 2624(%r14), %zmm29
  vpmadd52huq %zmm15, %zmm17, %zmm5
  vpmadd52huq %zmm15, %zmm18, %zmm23
  vpmadd52luq %zmm27, %zmm13, %zmm16
  vpmadd52huq %zmm20, %zmm25, %zmm28
  valignq $6, %zmm2, %zmm11, %zmm17
  vpsubq %zmm19, %zmm0, %zmm29{%k1}
  vpmadd52huq %zmm27, %zmm25, %zmm26
  vpxorq %xmm18, %xmm18, %xmm18
  vpaddq %zmm4, %zmm4, %zmm25
  vpmadd52huq %zmm15, %zmm25, %zmm12
  vmovdqu64 %zmm10, 384(%r9)
  vpmadd52huq %zmm14, %zmm30, %zmm28
  vpmadd52huq %zmm27, %zmm13, %zmm28
  vmovdqu64 %zmm28, 3392(%r14)
  vpmadd52luq %zmm14, %zmm30, %zmm16
  vpmadd52luq %zmm14, %zmm25, %zmm3
  vbroadcasti64x2 416(%r9), %zmm25
  vpmadd52luq %zmm27, %zmm22, %zmm3
  vpaddq %zmm10, %zmm10, %zmm22
  vpmadd52luq %zmm20, %zmm13, %zmm3
  vbroadcasti64x2 768(%r9), %zmm20
  vmovdqu64 Lu_wide+34752(%rip), %zmm28
  vmovdqu64 Lu_wide+34688(%rip), %zmm30
  vpmadd52luq %zmm25, %zmm2, %zmm28
  vmovdqu64 %zmm22, 1536(%r9)
  vmovdqu64 Lu_wide+34624(%rip), %zmm22
  vpsubq %zmm19, %zmm0, %zmm9{%k1}
  vmovdqu64 %zmm23, 3200(%r14)
  vpxorq %xmm23, %xmm23, %xmm23
  valignq $4, %zmm2, %zmm11, %zmm31
  vpmadd52huq %zmm27, %zmm21, %zmm7
  vbroadcasti64x2 784(%r9), %zmm21
  vmovdqu64 %zmm8, 3584(%r14)
  vmovdqu64 %zmm3, 3520(%r14)
  vpxorq %xmm27, %xmm27, %xmm27
  vpxorq %xmm3, %xmm3, %xmm3
  vbroadcasti64x2 800(%r9), %zmm4
  vbroadcasti64x2 1584(%r9), %zmm8
  vpmadd52huq %zmm4, %zmm2, %zmm18
  vpaddq %zmm29, %zmm29, %zmm10
  vpmadd52luq %zmm8, %zmm29, %zmm3
  valignq $2, %zmm17, %zmm10, %zmm8
  vmovdqu64 %zmm5, 3456(%r14)
  vbroadcasti64x2 384(%r9), %zmm5
  vpmadd52luq %zmm5, %zmm31, %zmm28
  vpaddq %zmm12, %zmm7, %zmm7
  vmovdqu64 %zmm9, 0(%r9)
  vmovdqu64 %zmm19, 2944(%r14)
  vmovdqu64 %zmm10, 3136(%r14)
  valignq $6, %zmm17, %zmm10, %zmm19
  valignq $2, %zmm2, %zmm11, %zmm12
  valignq $4, %zmm17, %zmm10, %zmm10
  vpaddq %zmm9, %zmm9, %zmm9
  vmovdqu64 %zmm9, 1152(%r9)
  vbroadcasti64x2 400(%r9), %zmm9
  vpxorq %xmm13, %xmm13, %xmm13
  vpmadd52huq %zmm20, %zmm10, %zmm13
  vbroadcasti64x2 32(%r9), %zmm14
  vmovdqu64 %zmm16, 3328(%r14)
  vpmadd52huq %zmm25, %zmm8, %zmm18
  vpmadd52huq %zmm25, %zmm2, %zmm23
  vpmadd52huq %zmm5, %zmm19, %zmm18
  vmovdqu64 %zmm11, 3072(%r14)
  vpmadd52huq %zmm20, %zmm31, %zmm18
  valignq $2, %zmm29, %zmm2, %zmm16
  vbroadcasti64x2 1568(%r9), %zmm11
  vpxorq %xmm15, %xmm15, %xmm15
  vpmadd52luq %zmm20, %zmm19, %zmm30
  vmovdqu64 %zmm0, 2624(%r14)
  vpmadd52huq %zmm14, %zmm8, %zmm23
  vpmadd52luq %zmm21, %zmm12, %zmm27
  vpmadd52luq %zmm11, %zmm16, %zmm30
  vbroadcasti64x2 432(%r9), %zmm0
  vpmadd52luq %zmm25, %zmm8, %zmm22
  vpxorq %xmm25, %xmm25, %xmm25
  vpmadd52huq %zmm21, %zmm16, %zmm25
  vpmadd52huq %zmm4, %zmm29, %zmm23
  vpmadd52luq %zmm21, %zmm16, %zmm15
  valignq $6, %zmm29, %zmm2, %zmm14
  vpmadd52luq %zmm5, %zmm19, %zmm22
  vpmadd52huq %zmm0, %zmm14, %zmm25
  vpmadd52luq %zmm20, %zmm31, %zmm22
  vpmadd52luq %zmm4, %zmm8, %zmm30
  vmovdqu64 %zmm1, 2688(%r14)
  vbroadcasti64x2 48(%r9), %zmm1
  vpmadd52huq %zmm1, %zmm17, %zmm25
  vpxorq %xmm1, %xmm1, %xmm1
  vpmadd52huq %zmm11, %zmm29, %zmm13
  vpmadd52luq %zmm4, %zmm2, %zmm22
  vpmadd52huq %zmm4, %zmm17, %zmm13
  vpmadd52luq %zmm21, %zmm10, %zmm3
  vpmadd52huq %zmm21, %zmm8, %zmm1
  vmovdqu64 %zmm26, 3008(%r14)
  vpxorq %xmm26, %xmm26, %xmm26
  vbroadcasti64x2 1536(%r9), %zmm11
  movl $0xaa, %eax
  kmovw %eax, %k2
  vpmadd52huq %zmm21, %zmm12, %zmm26
  vpmadd52huq %zmm0, %zmm17, %zmm26
  vpmadd52luq %zmm0, %zmm17, %zmm27
  vpmadd52huq %zmm9, %zmm10, %zmm26
  vpmadd52luq %zmm4, %zmm29, %zmm28
  vbroadcasti64x2 1200(%r9), %zmm21
  vpsllq $4, %zmm7, %zmm4
  vpmadd52luq %zmm21, %zmm2, %zmm3
  vmovdqu64 %zmm24, 3648(%r14)
  vpmadd52huq %zmm5, %zmm31, %zmm23
  vpmadd52huq %zmm9, %zmm12, %zmm25
  valignq $4, %zmm29, %zmm2, %zmm24
  vpaddq 3648(%r14), %zmm6, %zmm5
  vpaddq %zmm4, %zmm5, %zmm4
  vmovdqu64 3392(%r14), %zmm5
  vbroadcasti64x2 16(%r9), %zmm6
  vbroadcasti64x2 0(%r9), %zmm7
  vpmadd52huq %zmm6, %zmm10, %zmm25
  vpmadd52luq %zmm11, %zmm14, %zmm30
  vpmadd52luq %zmm6, %zmm10, %zmm15
  vpmadd52huq %zmm7, %zmm19, %zmm23
  vpmadd52luq %zmm21, %zmm29, %zmm27
  vbroadcasti64x2 1552(%r9), %zmm6
  vpmadd52huq %zmm6, %zmm16, %zmm1
  vpmadd52huq %zmm21, %zmm14, %zmm1
  vpmadd52huq %zmm11, %zmm24, %zmm13
  vpmadd52luq %zmm20, %zmm24, %zmm28
  vpmadd52huq %zmm20, %zmm24, %zmm23
  vmovdqu64 Lu_wide+35072(%rip), %zmm20
  vbroadcasti64x2 1152(%r9), %zmm11
  vpmadd52huq %zmm21, %zmm29, %zmm26
  vpaddq %zmm25, %zmm23, %zmm21
  vpmadd52luq %zmm9, %zmm10, %zmm27
  vbroadcasti64x2 1184(%r9), %zmm23
  vmovdqu64 Lu_wide+35008(%rip), %zmm25
  vpmadd52luq %zmm23, %zmm12, %zmm30
  vpxorq %xmm10, %xmm10, %xmm10
  vpaddq 3456(%r14), %zmm5, %zmm5
  vpmadd52huq %zmm11, %zmm14, %zmm18
  vpmadd52luq %zmm23, %zmm16, %zmm22
  vpmadd52luq %zmm0, %zmm14, %zmm15
  vpmadd52luq %zmm6, %zmm24, %zmm3
  vpsllq $5, %zmm5, %zmm5
  vpmadd52huq %zmm0, %zmm19, %zmm1
  vmovdqu64 Lu_wide+34880(%rip), %zmm0
  vpmadd52huq %zmm23, %zmm16, %zmm18
  vbroadcasti64x2 1168(%r9), %zmm16
  vpsllq $5, %zmm21, %zmm21
  vpmadd52luq %zmm11, %zmm14, %zmm22
  vmovdqu64 2816(%r14), %zmm6
  vpmadd52luq %zmm16, %zmm31, %zmm3
  vpmadd52huq %zmm23, %zmm2, %zmm13
  vpmadd52luq %zmm16, %zmm24, %zmm27
  vpmadd52huq %zmm16, %zmm24, %zmm26
  vpaddq %zmm26, %zmm18, %zmm18
  vpsllq $5, %zmm18, %zmm18
  vpbroadcastq Lu_constants+384(%rip), %zmm23
  vpaddq %zmm27, %zmm22, %zmm22
  vmovdqu64 3328(%r14), %zmm24
  vpaddq 3264(%r14), %zmm24, %zmm24
  vmovdqu64 Lu_wide+35264(%rip), %zmm26
  vpaddq %zmm6, %zmm6, %zmm27
  vmovdqu64 Lu_wide+34944(%rip), %zmm6
  vpmadd52luq %zmm7, %zmm19, %zmm28
  vmovdqa64 %zmm4, %zmm19
  vmovdqu64 3520(%r14), %zmm7
  vpaddq 3584(%r14), %zmm7, %zmm7
  vpmadd52luq %zmm11, %zmm17, %zmm30
  vpxorq %xmm14, %xmm14, %xmm14
  vpaddq %zmm3, %zmm30, %zmm30
  vpsrlq $47, %zmm4, %zmm3
  vmovdqu64 Lu_wide+34816(%rip), %zmm4
  vpternlogq $234, %zmm4, %zmm23, %zmm19
  vpaddq %zmm18, %zmm30, %zmm18
  vpmadd52huq %zmm11, %zmm31, %zmm13
  vmovdqu64 3008(%r14), %zmm30
  vpbroadcastq Lu_constants+288(%rip), %zmm31
  vpaddq 3200(%r14), %zmm30, %zmm30
  vpsllq $5, %zmm30, %zmm30
  vmovdqu64 2880(%r14), %zmm4
  vpaddq %zmm5, %zmm7, %zmm5
  vpsrlq $48, %zmm5, %zmm7
  vpmadd52luq %zmm9, %zmm12, %zmm15
  vpternlogq $234, %zmm0, %zmm31, %zmm5
  vbroadcasti64x2 32(%r9), %zmm0
  vpmadd52huq %zmm16, %zmm12, %zmm1
  vpaddq %zmm21, %zmm22, %zmm16
  vpmadd52luq %zmm0, %zmm8, %zmm28
  vpaddq %zmm1, %zmm13, %zmm21
  vpaddq %zmm30, %zmm24, %zmm22
  vbroadcasti64x2 48(%r9), %zmm24
  vpmadd52luq %zmm24, %zmm17, %zmm15
  vmovdqu64 3136(%r14), %zmm17
  vpsrlvq %zmm6, %zmm22, %zmm24
  vpaddq %zmm24, %zmm5, %zmm30
  vpsubq %zmm30, %zmm18, %zmm18{%k2}
  vpternlogq $234, %zmm20, %zmm25, %zmm22
  valignq $6, %zmm24, %zmm7, %zmm20
  vpaddq %zmm3, %zmm22, %zmm22
  vpsubq %zmm22, %zmm16, %zmm16{%k2}
  vpandq %zmm31, %zmm18, %zmm24
  vmovdqu64 %zmm17, 832(%r9)
  vpshufd $78, %zmm22, %zmm17
  vmovdqu64 Lu_wide+35200(%rip), %zmm22
  vpsllq $4, %zmm21, %zmm21
  vpaddq %zmm4, %zmm4, %zmm31
  vmovdqu64 Lu_wide+35136(%rip), %zmm0
  vmovdqu64 Lu_wide+35328(%rip), %zmm1
  vpshufd $78, %zmm30, %zmm30
  vpxorq %xmm3, %xmm3, %xmm3
  vpaddq %zmm20, %zmm19, %zmm19
  vpsrlvq %zmm6, %zmm16, %zmm20
  vpaddq %zmm20, %zmm24, %zmm24
  vpsllvq %zmm0, %zmm24, %zmm4
  vmovdqa64 %zmm4, %zmm5
  vpsubq %zmm24, %zmm30, %zmm5{%k2}
  vmovdqa64 %zmm5, %zmm24
  vpaddq 2752(%r14), %zmm27, %zmm24{%k1}
  vmovdqu64 %zmm24, 2688(%r9)
  vpaddq %zmm15, %zmm28, %zmm24
  vpsrlq $48, %zmm18, %zmm18
  vpandq %zmm25, %zmm16, %zmm16
  vbroadcasti64x2 2720(%r9), %zmm25
  vpxorq %xmm27, %xmm27, %xmm27
  vmovdqu64 2944(%r14), %zmm28
  vpxorq %xmm30, %xmm30, %xmm30
  vpaddq %zmm28, %zmm28, %zmm28
  valignq $6, %zmm20, %zmm18, %zmm18
  vpaddq %zmm21, %zmm24, %zmm20
  vpsubq %zmm19, %zmm20, %zmm20{%k2}
  vpandq %zmm23, %zmm20, %zmm21
  vpsrlq $47, %zmm20, %zmm20
  vpaddq %zmm20, %zmm16, %zmm16
  vpsllvq %zmm0, %zmm16, %zmm20
  vpaddq %zmm18, %zmm21, %zmm18
  vpsllvq %zmm0, %zmm18, %zmm21
  vmovdqa64 %zmm20, %zmm23
  vmovdqa64 %zmm21, %zmm24
  vpsubq %zmm16, %zmm17, %zmm23{%k2}
  valignq $6, %zmm23, %zmm5, %zmm16
  vbroadcasti64x2 2704(%r9), %zmm17
  vmovdqu64 %zmm2, 64(%r9)
  vmovdqa64 %zmm23, %zmm0
  vpaddq 2688(%r14), %zmm31, %zmm0{%k1}
  vpshufd $78, %zmm19, %zmm19
  vmovdqu64 %zmm0, 2304(%r9)
  vpsubq %zmm18, %zmm19, %zmm24{%k2}
  vpaddq %zmm24, %zmm24, %zmm18
  valignq $4, %zmm16, %zmm18, %zmm19
  vpmadd52luq %zmm17, %zmm19, %zmm10
  valignq $2, %zmm24, %zmm23, %zmm31
  vmovdqa64 %zmm24, %zmm6
  vmovdqu64 %zmm24, 3136(%r14)
  valignq $2, %zmm16, %zmm18, %zmm7
  vbroadcasti64x2 2688(%r9), %zmm8
  vpmadd52huq %zmm25, %zmm23, %zmm27
  vpaddq 2624(%r14), %zmm28, %zmm6{%k1}
  vpmadd52luq %zmm25, %zmm24, %zmm1
  valignq $4, %zmm24, %zmm23, %zmm28
  vmovdqu64 %zmm5, 2624(%r14)
  vbroadcasti64x2 2304(%r9), %zmm9
  vpmadd52huq %zmm25, %zmm16, %zmm30
  vpaddq %zmm6, %zmm6, %zmm11
  vpmadd52luq %zmm25, %zmm23, %zmm22
  vpmadd52huq %zmm8, %zmm28, %zmm3
  valignq $6, %zmm24, %zmm23, %zmm12
  valignq $2, %zmm23, %zmm5, %zmm13
  vpmadd52huq %zmm17, %zmm31, %zmm14
  vpmadd52luq %zmm8, %zmm28, %zmm1
  valignq $6, %zmm16, %zmm18, %zmm18
  vpmadd52luq %zmm8, %zmm18, %zmm26
  vpmadd52huq %zmm8, %zmm19, %zmm30
  vpaddq %zmm0, %zmm0, %zmm0
  vpxorq %xmm15, %xmm15, %xmm15
  vpmadd52huq %zmm25, %zmm24, %zmm3
  vpmadd52luq %zmm9, %zmm18, %zmm22
  valignq $4, %zmm23, %zmm5, %zmm5
  vpmadd52luq %zmm8, %zmm5, %zmm22
  vpmadd52luq %zmm9, %zmm5, %zmm1
  vpmadd52huq %zmm8, %zmm5, %zmm27
  vmovdqu64 %zmm6, 1920(%r9)
  vbroadcasti64x2 2352(%r9), %zmm6
  vmovdqu64 %zmm11, 3072(%r9)
  vmovdqu64 %zmm29, 3840(%r9)
  vpxorq %xmm29, %xmm29, %xmm29
  vmovdqu64 %zmm0, 3456(%r9)
  vbroadcasti64x2 2336(%r9), %zmm0
  vpmadd52luq %zmm17, %zmm13, %zmm15
  vpmadd52luq %zmm6, %zmm16, %zmm15
  vbroadcasti64x2 3088(%r9), %zmm8
  vpxorq %xmm11, %xmm11, %xmm11
  vpmadd52huq %zmm6, %zmm12, %zmm14
  vpaddq %zmm2, %zmm2, %zmm2
  vmovdqu64 %zmm2, 1216(%r9)
  vpmadd52huq %zmm17, %zmm7, %zmm29
  vpmadd52luq %zmm25, %zmm7, %zmm26
  vpmadd52huq %zmm9, %zmm18, %zmm27
  vpmadd52huq %zmm9, %zmm5, %zmm3
  vpxorq %xmm25, %xmm25, %xmm25
  vpmadd52huq %zmm17, %zmm13, %zmm25
  vpmadd52luq %zmm17, %zmm31, %zmm11
  vpmadd52luq %zmm0, %zmm7, %zmm22
  vbroadcasti64x2 1936(%r9), %zmm17
  vbroadcasti64x2 3104(%r9), %zmm2
  vbroadcasti64x2 2320(%r9), %zmm9
  vpmadd52luq %zmm17, %zmm19, %zmm11
  vpmadd52huq %zmm9, %zmm13, %zmm14
  vpmadd52huq %zmm17, %zmm19, %zmm14
  vpmadd52huq %zmm6, %zmm16, %zmm25
  vbroadcasti64x2 3488(%r9), %zmm17
  vpmadd52luq %zmm6, %zmm12, %zmm11
  vpmadd52huq %zmm2, %zmm31, %zmm27
  vpmadd52huq %zmm0, %zmm23, %zmm3
  vpmadd52luq %zmm8, %zmm28, %zmm15
  vpmadd52luq %zmm9, %zmm19, %zmm15
  vpmadd52huq %zmm0, %zmm7, %zmm27
  vpmadd52huq %zmm17, %zmm24, %zmm30
  vpmadd52luq %zmm0, %zmm23, %zmm1
  vpmadd52huq %zmm8, %zmm28, %zmm25
  vbroadcasti64x2 3120(%r9), %zmm0
  vpmadd52huq %zmm0, %zmm24, %zmm25
  vpmadd52luq %zmm17, %zmm31, %zmm26
  vbroadcasti64x2 1968(%r9), %zmm17
  vpmadd52luq %zmm0, %zmm24, %zmm15
  vpmadd52huq %zmm6, %zmm18, %zmm29
  vpmadd52huq %zmm9, %zmm19, %zmm25
  vmovdqu64 3072(%r14), %zmm19
  vmovdqu64 %zmm19, 448(%r9)
  vbroadcasti64x2 3072(%r9), %zmm19
  vpmadd52huq %zmm17, %zmm16, %zmm14
  vpmadd52huq %zmm19, %zmm12, %zmm27
  vpxorq %xmm6, %xmm6, %xmm6
  vmovdqu64 %zmm14, 2688(%r14)
  vmovdqu64 %zmm27, 2944(%r14)
  vbroadcasti64x2 1920(%r9), %zmm27
  vpmadd52luq %zmm2, %zmm31, %zmm22
  vpmadd52huq %zmm27, %zmm18, %zmm3
  vpmadd52luq %zmm17, %zmm16, %zmm11
  vmovdqu64 %zmm15, 2880(%r14)
  vpmadd52luq %zmm8, %zmm5, %zmm10
  vmovdqu64 %zmm4, 3200(%r14)
  vbroadcasti64x2 3504(%r9), %zmm17
  vpmadd52luq %zmm19, %zmm12, %zmm22
  vmovdqu64 %zmm23, 3072(%r14)
  vbroadcasti64x2 3456(%r9), %zmm14
  vpmadd52luq %zmm17, %zmm24, %zmm10
  vpmadd52huq %zmm2, %zmm23, %zmm30
  vmovdqu64 %zmm22, 3008(%r14)
  vpbroadcastq 112(%r9), %zmm17
  vpxorq %xmm22, %xmm22, %xmm22
  vpbroadcastq 64(%r9), %zmm24
  vbroadcasti64x2 1952(%r9), %zmm15
  vpmadd52huq %zmm0, %zmm12, %zmm29
  vpmadd52luq %zmm0, %zmm23, %zmm10
  vpmadd52luq %zmm9, %zmm13, %zmm11
  vpxorq %xmm23, %xmm23, %xmm23
  vpmadd52huq %zmm15, %zmm7, %zmm3
  vmovdqu64 %zmm25, 2816(%r14)
  vpbroadcastq 80(%r9), %zmm25
  vpbroadcastq 464(%r9), %zmm0
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52luq %zmm27, %zmm18, %zmm1
  vpmadd52luq %zmm15, %zmm7, %zmm1
  vpmadd52luq %zmm2, %zmm13, %zmm26
  vbroadcasti64x2 3472(%r9), %zmm18
  vpmadd52huq %zmm18, %zmm31, %zmm29
  vpaddq %zmm11, %zmm1, %zmm27
  vpxorq %xmm31, %xmm31, %xmm31
  valignq $2, %zmm21, %zmm20, %zmm1
  vpxorq %xmm2, %xmm2, %xmm2
  vpbroadcastq 480(%r9), %zmm7
  vpmadd52huq %zmm8, %zmm13, %zmm29
  vpmadd52luq %zmm19, %zmm16, %zmm26
  vpmadd52huq %zmm19, %zmm5, %zmm30
  vpxorq %xmm16, %xmm16, %xmm16
  vpxorq %xmm19, %xmm19, %xmm19
  valignq $4, %zmm20, %zmm4, %zmm5
  vpmadd52huq %zmm14, %zmm28, %zmm30
  vpmadd52luq %zmm18, %zmm28, %zmm10
  valignq $6, %zmm21, %zmm20, %zmm18
  vpmadd52luq %zmm17, %zmm18, %zmm16
  vpxorq %xmm28, %xmm28, %xmm28
  vpxorq %xmm8, %xmm8, %xmm8
  vmovdqu64 %zmm3, 2752(%r14)
  vpmadd52luq %zmm7, %zmm21, %zmm9
  vpmadd52huq %zmm7, %zmm20, %zmm19
  vpaddq %zmm21, %zmm21, %zmm3
  valignq $6, %zmm20, %zmm4, %zmm11
  valignq $6, %zmm11, %zmm3, %zmm13
  vpmadd52luq %zmm17, %zmm11, %zmm2
  vpaddq %zmm29, %zmm30, %zmm29
  vpmadd52huq %zmm17, %zmm18, %zmm8
  valignq $2, %zmm20, %zmm4, %zmm30
  vpmadd52huq %zmm0, %zmm30, %zmm28
  vpmadd52huq %zmm25, %zmm30, %zmm8
  vpmadd52huq %zmm24, %zmm5, %zmm31
  vpmadd52huq %zmm24, %zmm13, %zmm19
  vpmadd52luq %zmm14, %zmm12, %zmm26
  vpmadd52huq %zmm0, %zmm1, %zmm8
  vpbroadcastq 832(%r9), %zmm4
  valignq $2, %zmm11, %zmm3, %zmm12
  vpbroadcastq 3872(%r9), %zmm14
  vpmadd52luq %zmm0, %zmm1, %zmm16
  vpaddq %zmm10, %zmm26, %zmm26
  valignq $4, %zmm11, %zmm3, %zmm3
  vpmadd52huq %zmm7, %zmm11, %zmm23
  vpmadd52luq %zmm4, %zmm11, %zmm6
  vpmadd52huq %zmm17, %zmm13, %zmm22
  vmovdqu64 %zmm5, 3264(%r14)
  vpmadd52huq %zmm17, %zmm11, %zmm28
  vpmadd52luq %zmm25, %zmm30, %zmm16
  vpbroadcastq 448(%r9), %zmm17
  vpmadd52huq %zmm17, %zmm5, %zmm19
  vpxorq %xmm10, %xmm10, %xmm10
  vpbroadcastq 1232(%r9), %zmm15
  vpmadd52luq %zmm7, %zmm20, %zmm10
  vpmadd52luq %zmm25, %zmm3, %zmm2
  vpmadd52huq %zmm17, %zmm3, %zmm23
  vpmadd52luq %zmm24, %zmm5, %zmm9
  vpmadd52luq %zmm17, %zmm13, %zmm6
  vpmadd52luq %zmm4, %zmm18, %zmm10
  vpmadd52luq %zmm17, %zmm5, %zmm10
  vpmadd52huq %zmm7, %zmm21, %zmm31
  vpmadd52luq %zmm24, %zmm13, %zmm10
  vpmadd52huq %zmm15, %zmm1, %zmm22
  vpmadd52huq %zmm25, %zmm3, %zmm28
  vpmadd52huq %zmm14, %zmm12, %zmm31
  vpmadd52luq %zmm14, %zmm12, %zmm9
  vpmadd52huq %zmm0, %zmm12, %zmm22
  vpmadd52luq %zmm7, %zmm12, %zmm6
  vpbroadcastq 864(%r9), %zmm24
  vmovdqu64 2944(%r14), %zmm25
  vpbroadcastq 96(%r9), %zmm5
  vpmadd52luq %zmm0, %zmm30, %zmm2
  vpxorq %xmm7, %xmm7, %xmm7
  vpmadd52huq %zmm5, %zmm12, %zmm19
  valignq $4, %zmm21, %zmm20, %zmm14
  vpmadd52luq %zmm0, %zmm3, %zmm7
  vpbroadcastq 1248(%r9), %zmm0
  vpmadd52luq %zmm0, %zmm1, %zmm6
  vpmadd52luq %zmm17, %zmm14, %zmm9
  vpmadd52luq %zmm15, %zmm14, %zmm7
  vpmadd52huq %zmm4, %zmm18, %zmm19
  vpmadd52huq %zmm17, %zmm14, %zmm31
  vpaddq 2816(%r14), %zmm25, %zmm17
  vpmadd52huq %zmm24, %zmm1, %zmm19
  vmovdqu64 3264(%r14), %zmm25
  vpmadd52luq %zmm24, %zmm1, %zmm10
  vmovdqu64 3008(%r14), %zmm1
  vpaddq 2880(%r14), %zmm1, %zmm1
  vpsllq $4, %zmm29, %zmm29
  vpbroadcastq 848(%r9), %zmm15
  vmovdqu64 %zmm19, 2944(%r14)
  vpmadd52luq %zmm24, %zmm30, %zmm6
  vpbroadcastq Lu_constants+288(%rip), %zmm19
  vpmadd52huq %zmm0, %zmm21, %zmm23
  vmovdqu64 2752(%r14), %zmm0
  vpmadd52huq %zmm4, %zmm25, %zmm23
  vpbroadcastq 3888(%r9), %zmm4
  vpaddq %zmm29, %zmm27, %zmm27
  vpmadd52luq %zmm5, %zmm12, %zmm10
  vmovdqu64 3136(%r14), %zmm29
  vpsllq $5, %zmm17, %zmm17
  vpaddq 2688(%r14), %zmm0, %zmm0
  vpmadd52huq %zmm24, %zmm20, %zmm23
  vpsllq $5, %zmm0, %zmm24
  vpaddq %zmm24, %zmm1, %zmm24
  vmovdqu64 Lu_wide+34944(%rip), %zmm0
  vpsrlvq %zmm0, %zmm24, %zmm0
  vmovdqu64 Lu_wide+35008(%rip), %zmm1
  vpbroadcastq 3856(%r9), %zmm12
  vpternlogq $234, Lu_wide+35520(%rip), %zmm1, %zmm24
  vpsrlq $47, %zmm27, %zmm1
  vpaddq %zmm1, %zmm24, %zmm24
  vpmadd52huq %zmm12, %zmm3, %zmm8
  vpmadd52luq %zmm25, %zmm15, %zmm7
  vpbroadcastq 1216(%r9), %zmm25
  vpaddq %zmm17, %zmm26, %zmm17
  vmovdqu64 3072(%r14), %zmm26
  vpbroadcastq 880(%r9), %zmm1
  vpmadd52huq %zmm5, %zmm20, %zmm31
  vpmadd52luq %zmm25, %zmm18, %zmm6
  vpmadd52huq %zmm25, %zmm14, %zmm23
  vmovdqu64 %zmm23, 3072(%r14)
  vmovdqu64 %zmm6, 3328(%r14)
  vpmadd52huq %zmm15, %zmm14, %zmm28
  vpsrlq $48, %zmm17, %zmm23
  vpmadd52huq %zmm4, %zmm11, %zmm8
  vpmadd52huq %zmm1, %zmm21, %zmm28
  valignq $6, %zmm0, %zmm23, %zmm23
  vmovdqu64 %zmm28, 2816(%r14)
  vmovdqu64 2624(%r14), %zmm25
  vpternlogq $234, Lu_wide+35456(%rip), %zmm19, %zmm17
  vpmadd52huq %zmm1, %zmm18, %zmm22
  vpaddq %zmm0, %zmm17, %zmm17
  vmovdqu64 %zmm10, 2880(%r14)
  vpxorq %xmm18, %xmm18, %xmm18
  vpmadd52huq %zmm15, %zmm30, %zmm22
  vpshufd $78, %zmm24, %zmm19
  vpshufd $78, %zmm17, %zmm28
  vpmadd52luq 1264(%r9){1to8}, %zmm21, %zmm7
  vpmadd52luq %zmm12, %zmm3, %zmm16
  vpxorq %xmm30, %xmm30, %xmm30
  vpsubq %zmm17, %zmm28, %zmm25{%k1}
  vpsubq %zmm24, %zmm19, %zmm26{%k1}
  vmovdqu64 %zmm22, 3136(%r14)
  vmovdqu64 %zmm26, 1984(%r9)
  vmovdqu64 %zmm25, 2368(%r9)
  vpbroadcastq 2400(%r9), %zmm17
  vmovdqu64 2496(%r14), %zmm19
  vmovdqu64 2432(%r14), %zmm22
  vpxorq %xmm24, %xmm24, %xmm24
  vpmadd52luq %zmm1, %zmm21, %zmm2
  vpmadd52luq %zmm1, %zmm20, %zmm7
  vpunpcklqdq %zmm19, %zmm26, %zmm19
  vpxorq %xmm28, %xmm28, %xmm28
  vpxorq %xmm0, %xmm0, %xmm0
  vpbroadcastq Lu_constants+384(%rip), %zmm1
  vmovdqu64 %zmm8, 2688(%r14)
  vpternlogq $234, Lu_wide+35392(%rip), %zmm1, %zmm27
  vpbroadcastq 2384(%r9), %zmm1
  vpaddq %zmm23, %zmm27, %zmm23
  vpmadd52luq %zmm15, %zmm14, %zmm2
  vmovdqu64 2560(%r14), %zmm27
  vpunpcklqdq %zmm27, %zmm25, %zmm27
  vpbroadcastq 3840(%r9), %zmm3
  vpaddq %zmm26, %zmm26, %zmm6
  valignq $6, %zmm19, %zmm27, %zmm8
  vmovdqu64 %zmm6, 3136(%r9)
  vpmadd52luq %zmm4, %zmm11, %zmm16
  vpmadd52luq %zmm3, %zmm13, %zmm9
  vmovdqu64 %zmm16, 2624(%r14)
  vpmadd52luq %zmm5, %zmm20, %zmm9
  vpxorq %xmm16, %xmm16, %xmm16
  vpxorq %xmm4, %xmm4, %xmm4
  vmovdqu64 %zmm2, 3008(%r14)
  vpmadd52huq %zmm3, %zmm13, %zmm31
  vpxorq %xmm2, %xmm2, %xmm2
  vpbroadcastq 2032(%r9), %zmm3
  vpxorq %xmm5, %xmm5, %xmm5
  valignq $2, %zmm19, %zmm27, %zmm6
  vpmadd52luq %zmm17, %zmm19, %zmm24
  vpshufd $78, %zmm23, %zmm10
  vpsubq %zmm23, %zmm10, %zmm29{%k1}
  vpaddq %zmm29, %zmm29, %zmm23
  vpunpcklqdq %zmm22, %zmm29, %zmm22
  valignq $6, %zmm22, %zmm19, %zmm10
  vpmadd52luq %zmm3, %zmm8, %zmm28
  vpmadd52huq %zmm17, %zmm19, %zmm2
  vpmadd52luq %zmm1, %zmm6, %zmm28
  vpmadd52huq %zmm3, %zmm8, %zmm30
  valignq $4, %zmm19, %zmm27, %zmm27
  vpmadd52luq %zmm17, %zmm22, %zmm4
  vpmadd52huq %zmm17, %zmm8, %zmm0
  vpaddq %zmm22, %zmm22, %zmm11
  valignq $2, %zmm8, %zmm11, %zmm12
  valignq $4, %zmm8, %zmm11, %zmm13
  vpbroadcastq 2000(%r9), %zmm14
  vmovdqu64 %zmm31, 2752(%r14)
  vpxorq %xmm31, %xmm31, %xmm31
  vpbroadcastq 2368(%r9), %zmm15
  vpmadd52huq %zmm17, %zmm22, %zmm16
  vpmadd52luq %zmm17, %zmm12, %zmm18
  vmovdqu64 %zmm9, 3264(%r14)
  vmovdqu64 %zmm23, 2752(%r9)
  vpmadd52luq %zmm15, %zmm27, %zmm24
  vpmadd52huq %zmm15, %zmm13, %zmm0
  vpmadd52huq %zmm15, %zmm27, %zmm2
  vmovdqu64 %zmm29, 1600(%r9)
  vpxorq %xmm17, %xmm17, %xmm17
  vpmadd52luq %zmm14, %zmm6, %zmm17
  vmovdqu64 %zmm27, 3456(%r14)
  vpbroadcastq 3168(%r9), %zmm23
  vpmadd52huq %zmm23, %zmm22, %zmm0
  vpmadd52huq %zmm14, %zmm13, %zmm30
  valignq $6, %zmm8, %zmm11, %zmm9
  vpmadd52luq %zmm14, %zmm13, %zmm28
  vpaddq 3328(%r14), %zmm7, %zmm7
  vpmadd52luq %zmm15, %zmm9, %zmm18
  vpmadd52huq %zmm14, %zmm6, %zmm31
  vpbroadcastq 1984(%r9), %zmm11
  vpmadd52luq %zmm11, %zmm27, %zmm4
  vpmadd52luq %zmm11, %zmm9, %zmm24
  valignq $2, %zmm22, %zmm19, %zmm14
  vpmadd52luq %zmm23, %zmm14, %zmm18
  vpmadd52huq %zmm11, %zmm27, %zmm16
  vpbroadcastq 2016(%r9), %zmm23
  vpmadd52huq %zmm3, %zmm9, %zmm5
  vpxorq %xmm27, %xmm27, %xmm27
  vpmadd52huq %zmm11, %zmm9, %zmm2
  vpmadd52luq %zmm23, %zmm19, %zmm4
  vmovdqu64 3200(%r14), %zmm11
  vpmadd52huq %zmm3, %zmm10, %zmm31
  vpmadd52luq %zmm23, %zmm12, %zmm24
  vpunpcklqdq %zmm11, %zmm25, %zmm11
  vpmadd52huq %zmm1, %zmm14, %zmm31
  vpmadd52luq %zmm3, %zmm10, %zmm17
  valignq $4, %zmm22, %zmm19, %zmm3
  vmovdqu64 %zmm11, 128(%r9)
  vpmadd52luq %zmm15, %zmm3, %zmm4
  vpmadd52huq %zmm15, %zmm3, %zmm16
  vpmadd52luq %zmm1, %zmm14, %zmm17
  vpmadd52huq %zmm23, %zmm12, %zmm2
  vpmadd52huq %zmm1, %zmm6, %zmm30
  vmovdqu64 2752(%r14), %zmm11
  vpmadd52luq %zmm1, %zmm13, %zmm27
  vpmadd52luq 3184(%r9){1to8}, %zmm22, %zmm27
  vpbroadcastq 2800(%r9), %zmm15
  vpmadd52huq %zmm23, %zmm19, %zmm16
  vpbroadcastq 3152(%r9), %zmm23
  vpmadd52huq %zmm23, %zmm14, %zmm5
  vpmadd52luq %zmm15, %zmm22, %zmm28
  vpmadd52huq %zmm15, %zmm10, %zmm5
  vpmadd52luq %zmm23, %zmm3, %zmm27
  vmovdqu64 2944(%r14), %zmm23
  vpmadd52huq %zmm1, %zmm12, %zmm5
  vpmadd52luq %zmm15, %zmm19, %zmm27
  vpmadd52huq %zmm15, %zmm22, %zmm30
  vpaddq 2816(%r14), %zmm23, %zmm22
  vpbroadcastq 2768(%r9), %zmm23
  vpmadd52huq %zmm23, %zmm3, %zmm30
  vpsllq $5, %zmm22, %zmm22
  vmovdqu64 2880(%r14), %zmm1
  vpaddq 3008(%r14), %zmm1, %zmm1
  vpaddq 2688(%r14), %zmm11, %zmm11
  vpbroadcastq 1600(%r9), %zmm15
  vpmadd52huq %zmm15, %zmm9, %zmm16
  vpsllq $5, %zmm11, %zmm11
  vpmadd52luq %zmm15, %zmm9, %zmm4
  vpmadd52luq %zmm23, %zmm3, %zmm28
  vmovdqu64 3072(%r14), %zmm9
  vpaddq 3136(%r14), %zmm9, %zmm9
  vmovdqu64 3264(%r14), %zmm15
  vmovdqu64 %zmm30, 2944(%r14)
  vpaddq 2624(%r14), %zmm15, %zmm30
  vmovdqu64 %zmm20, 2816(%r14)
  vpbroadcastq 2784(%r9), %zmm15
  vpmadd52huq %zmm15, %zmm19, %zmm0
  vpbroadcastq 1632(%r9), %zmm19
  vpunpcklqdq %zmm20, %zmm26, %zmm20
  vmovdqu64 %zmm28, 2688(%r14)
  vpsllq $4, %zmm9, %zmm28
  vpbroadcastq 2752(%r9), %zmm9
  vpaddq %zmm28, %zmm30, %zmm28
  vmovdqu64 %zmm20, 3904(%r9)
  vpaddq %zmm22, %zmm7, %zmm22
  vpmadd52huq %zmm15, %zmm14, %zmm2
  vpaddq %zmm11, %zmm1, %zmm30
  vpmadd52huq %zmm9, %zmm10, %zmm2
  vpsrlq $47, %zmm28, %zmm1
  vpbroadcastq 1648(%r9), %zmm7
  vpmadd52huq %zmm7, %zmm8, %zmm31
  vpmadd52huq %zmm19, %zmm12, %zmm16
  vpbroadcastq 3136(%r9), %zmm11
  vpmadd52luq %zmm11, %zmm10, %zmm18
  vpmadd52luq %zmm9, %zmm8, %zmm18
  vpmadd52huq %zmm23, %zmm6, %zmm5
  vpmadd52luq %zmm19, %zmm12, %zmm4
  vpaddq %zmm20, %zmm20, %zmm19
  vmovdqu64 Lu_wide+34944(%rip), %zmm20
  vpmadd52luq %zmm9, %zmm10, %zmm24
  vbroadcasti64x2 160(%r9), %zmm10
  vpmadd52luq %zmm7, %zmm8, %zmm17
  vpxorq %xmm7, %xmm7, %xmm7
  vpsrlvq %zmm20, %zmm30, %zmm20
  vmovdqu64 %zmm21, 3008(%r14)
  vpunpcklqdq %zmm21, %zmm29, %zmm21
  vmovdqu64 %zmm21, 3520(%r9)
  vpmadd52luq %zmm15, %zmm6, %zmm18
  vmovdqu64 %zmm19, 896(%r9)
  vpxorq %xmm19, %xmm19, %xmm19
  vpbroadcastq Lu_constants+288(%rip), %zmm6
  vpbroadcastq 1616(%r9), %zmm8
  vpmadd52huq %zmm8, %zmm13, %zmm31
  vpandq %zmm6, %zmm22, %zmm6
  vpaddq %zmm20, %zmm6, %zmm6
  vmovdqu64 3456(%r14), %zmm12
  vpmadd52luq %zmm15, %zmm14, %zmm24
  vpaddq %zmm21, %zmm21, %zmm21
  vpsrlq $48, %zmm22, %zmm22
  vpxorq %xmm14, %xmm14, %xmm14
  vmovdqu64 %zmm2, 2880(%r14)
  vpxorq %xmm2, %xmm2, %xmm2
  vbroadcasti64x2 3936(%r9), %zmm15
  vpunpckhqdq %zmm6, %zmm25, %zmm25
  valignq $6, %zmm20, %zmm22, %zmm20
  vbroadcasti64x2 128(%r9), %zmm22
  vmovdqu64 %zmm21, 512(%r9)
  vmovdqu64 Lu_wide+35008(%rip), %zmm21
  vpandq %zmm21, %zmm30, %zmm21
  vpaddq %zmm1, %zmm21, %zmm21
  vpxorq %xmm30, %xmm30, %xmm30
  vpunpckhqdq %zmm21, %zmm26, %zmm26
  valignq $6, %zmm26, %zmm25, %zmm1
  vpmadd52luq %zmm8, %zmm13, %zmm17
  vmovdqu64 %zmm21, 3136(%r14)
  vpmadd52huq %zmm11, %zmm3, %zmm0
  vpxorq %xmm21, %xmm21, %xmm21
  vmovdqu64 %zmm31, 2624(%r14)
  vpmadd52luq %zmm10, %zmm26, %zmm7
  vpmadd52huq %zmm10, %zmm1, %zmm19
  vmovdqu64 %zmm16, 3264(%r14)
  vpbroadcastq Lu_constants+384(%rip), %zmm16
  vpandq %zmm16, %zmm28, %zmm16
  vpmadd52luq %zmm15, %zmm26, %zmm21
  vpmadd52luq %zmm12, %zmm23, %zmm27
  valignq $4, %zmm26, %zmm25, %zmm23
  vpaddq %zmm20, %zmm16, %zmm16
  vmovdqu64 %zmm16, 3072(%r14)
  vpxorq %xmm20, %xmm20, %xmm20
  vbroadcasti64x2 3952(%r9), %zmm28
  vbroadcasti64x2 3904(%r9), %zmm31
  vpmadd52huq %zmm9, %zmm12, %zmm0
  vpxorq %xmm3, %xmm3, %xmm3
  vmovdqu64 %zmm24, 2752(%r14)
  vpmadd52huq %zmm28, %zmm1, %zmm3
  vbroadcasti64x2 3568(%r9), %zmm24
  vpunpckhqdq %zmm16, %zmm29, %zmm16
  vpxorq %xmm29, %xmm29, %xmm29
  vpaddq %zmm16, %zmm16, %zmm8
  vbroadcasti64x2 944(%r9), %zmm9
  vpmadd52luq %zmm9, %zmm16, %zmm20
  valignq $4, %zmm1, %zmm8, %zmm9
  valignq $4, %zmm16, %zmm26, %zmm11
  vmovdqu64 2880(%r14), %zmm12
  vpmadd52huq %zmm10, %zmm26, %zmm2
  vmovdqu64 %zmm6, 3456(%r14)
  valignq $6, %zmm1, %zmm8, %zmm6
  vbroadcasti64x2 3920(%r9), %zmm13
  vpmadd52luq %zmm31, %zmm23, %zmm21
  vpaddq %zmm17, %zmm4, %zmm17
  valignq $2, %zmm1, %zmm8, %zmm4
  vmovdqu64 %zmm23, 3328(%r14)
  vpmadd52luq %zmm28, %zmm1, %zmm29
  vpmadd52huq %zmm22, %zmm9, %zmm19
  vpmadd52luq %zmm10, %zmm4, %zmm30
  vpxorq %xmm8, %xmm8, %xmm8
  vpmadd52luq %zmm22, %zmm6, %zmm30
  vpmadd52luq %zmm22, %zmm23, %zmm7
  vpmadd52luq %zmm13, %zmm9, %zmm29
  vpmadd52luq %zmm10, %zmm16, %zmm21
  vpmadd52huq %zmm24, %zmm1, %zmm8
  vpmadd52huq %zmm10, %zmm16, %zmm14
  vpmadd52luq %zmm15, %zmm4, %zmm7
  vpmadd52huq %zmm31, %zmm23, %zmm14
  vpmadd52huq %zmm22, %zmm23, %zmm2
  vpmadd52huq %zmm15, %zmm26, %zmm14
  vpmadd52huq %zmm22, %zmm11, %zmm14
  vpmadd52huq %zmm31, %zmm6, %zmm2
  vpmadd52luq %zmm31, %zmm6, %zmm7
  vpmadd52luq %zmm22, %zmm11, %zmm21
  vpxorq %xmm22, %xmm22, %xmm22
  vpaddq %zmm27, %zmm18, %zmm18
  vbroadcasti64x2 3520(%r9), %zmm23
  vbroadcasti64x2 144(%r9), %zmm27
  vpaddq %zmm5, %zmm0, %zmm31
  vpaddq 2944(%r14), %zmm12, %zmm0
  vpmadd52luq %zmm27, %zmm9, %zmm20
  vpmadd52huq %zmm23, %zmm6, %zmm14
  vpmadd52huq %zmm15, %zmm4, %zmm2
  vpsllq $4, %zmm31, %zmm31
  vbroadcasti64x2 512(%r9), %zmm5
  vpsllq $5, %zmm0, %zmm0
  vpaddq %zmm31, %zmm17, %zmm17
  vpxorq %xmm31, %xmm31, %xmm31
  valignq $6, %zmm16, %zmm26, %zmm10
  vpmadd52luq %zmm24, %zmm1, %zmm22
  vpmadd52huq %zmm28, %zmm6, %zmm31
  vbroadcasti64x2 560(%r9), %zmm24
  vmovdqu64 3264(%r14), %zmm12
  vpmadd52huq %zmm27, %zmm4, %zmm31
  vpaddq 2624(%r14), %zmm12, %zmm12
  vpmadd52luq %zmm28, %zmm10, %zmm22
  vpaddq %zmm0, %zmm18, %zmm18
  vpmadd52huq %zmm28, %zmm10, %zmm8
  vbroadcasti64x2 3536(%r9), %zmm28
  vpmadd52luq %zmm23, %zmm6, %zmm21
  vmovdqu64 2752(%r14), %zmm23
  vbroadcasti64x2 3552(%r9), %zmm0
  vpmadd52huq %zmm24, %zmm10, %zmm31
  valignq $2, %zmm16, %zmm26, %zmm6
  vpmadd52huq %zmm27, %zmm6, %zmm8
  vpaddq 2688(%r14), %zmm23, %zmm23
  vpmadd52luq %zmm27, %zmm6, %zmm22
  valignq $2, %zmm26, %zmm25, %zmm25
  vpmadd52huq %zmm13, %zmm25, %zmm8
  vpbroadcastq Lu_constants+288(%rip), %zmm15
  vpmadd52luq %zmm28, %zmm9, %zmm22
  vpmadd52huq %zmm0, %zmm4, %zmm14
  vpmadd52luq %zmm5, %zmm1, %zmm30
  vpmadd52luq %zmm13, %zmm25, %zmm22
  vpsllq $5, %zmm12, %zmm1
  vpmadd52huq %zmm27, %zmm25, %zmm3
  vmovdqu64 Lu_wide+34944(%rip), %zmm12
  vpaddq %zmm1, %zmm23, %zmm23
  vpsrlq $47, %zmm17, %zmm1
  vpandq %zmm15, %zmm18, %zmm15
  vpmadd52luq %zmm27, %zmm25, %zmm29
  vbroadcasti64x2 928(%r9), %zmm27
  vpmadd52luq %zmm27, %zmm6, %zmm30
  vpsrlq $48, %zmm18, %zmm18
  vpmadd52huq %zmm27, %zmm16, %zmm19
  vbroadcasti64x2 896(%r9), %zmm27
  vpsrlvq %zmm12, %zmm23, %zmm12
  vpmadd52huq %zmm28, %zmm9, %zmm8
  vpbroadcastq Lu_constants+384(%rip), %zmm28
  vpmadd52huq %zmm27, %zmm11, %zmm19
  vpmadd52luq %zmm27, %zmm10, %zmm30
  vpmadd52huq %zmm24, %zmm16, %zmm3
  vbroadcasti64x2 544(%r9), %zmm27
  vpmadd52luq %zmm24, %zmm16, %zmm29
  vpmadd52luq %zmm0, %zmm4, %zmm21
  vpandq %zmm28, %zmm17, %zmm16
  vpmadd52luq %zmm27, %zmm6, %zmm7
  vpxorq %xmm17, %xmm17, %xmm17
  valignq $6, %zmm12, %zmm18, %zmm18
  vmovdqu64 Lu_wide+35008(%rip), %zmm28
  vpandq %zmm28, %zmm23, %zmm23
  vpaddq %zmm12, %zmm15, %zmm28
  vbroadcasti64x2 528(%r9), %zmm0
  vpmadd52huq %zmm0, %zmm25, %zmm31
  vpxorq %xmm4, %xmm4, %xmm4
  vpaddq %zmm1, %zmm23, %zmm23
  vpxorq %xmm1, %xmm1, %xmm1
  vpaddq %zmm18, %zmm16, %zmm16
  vpmadd52luq %zmm0, %zmm11, %zmm29
  vpxorq %xmm18, %xmm18, %xmm18
  vpmadd52luq %zmm24, %zmm26, %zmm20
  vmovdqu64 3328(%r14), %zmm24
  vpaddq %zmm16, %zmm16, %zmm12
  vmovdqu64 %zmm14, 2944(%r14)
  vmovdqu64 %zmm28, 2048(%r9)
  vpmadd52luq %zmm5, %zmm10, %zmm7
  vpbroadcastq 2080(%r9), %zmm14
  vmovdqu64 %zmm8, 2752(%r14)
  vpmadd52huq %zmm5, %zmm10, %zmm2
  vbroadcasti64x2 912(%r9), %zmm8
  vpmadd52huq %zmm5, %zmm24, %zmm19
  vpbroadcastq 2048(%r9), %zmm5
  vpxorq %xmm10, %xmm10, %xmm10
  vmovdqu64 %zmm22, 3264(%r14)
  vpxorq %xmm22, %xmm22, %xmm22
  vpmadd52huq %zmm13, %zmm9, %zmm3
  vmovdqu64 %zmm16, 1280(%r9)
  vpxorq %xmm9, %xmm9, %xmm9
  vmovdqu64 %zmm23, 1664(%r9)
  vpaddq %zmm23, %zmm23, %zmm13
  vmovdqu64 %zmm12, 2432(%r9)
  vpxorq %xmm12, %xmm12, %xmm12
  vpmadd52huq %zmm27, %zmm6, %zmm2
  vpxorq %xmm15, %xmm15, %xmm15
  vpmadd52huq %zmm8, %zmm6, %zmm31
  vmovdqu64 %zmm13, 2816(%r9)
  vpunpckhqdq 2496(%r14), %zmm23, %zmm6
  vpmadd52huq %zmm27, %zmm26, %zmm19
  vpmadd52luq %zmm8, %zmm11, %zmm20
  vmovdqu64 3200(%r14), %zmm26
  vmovdqu64 %zmm23, 2496(%r14)
  vpunpckhqdq 2560(%r14), %zmm28, %zmm23
  valignq $2, %zmm6, %zmm23, %zmm8
  valignq $6, %zmm6, %zmm23, %zmm13
  vpmadd52luq %zmm24, %zmm0, %zmm20
  vpmadd52huq %zmm0, %zmm11, %zmm3
  vpaddq %zmm3, %zmm2, %zmm24
  vpunpckhqdq 2432(%r14), %zmm16, %zmm0
  vmovdqu64 %zmm31, 2624(%r14)
  vpaddq %zmm0, %zmm0, %zmm31
  vmovdqu64 %zmm21, 2688(%r14)
  vpmadd52luq %zmm14, %zmm0, %zmm12
  vmovdqu64 %zmm16, 2560(%r14)
  vpsllq $5, %zmm24, %zmm16
  vpxorq %xmm21, %xmm21, %xmm21
  vpmadd52luq %zmm27, %zmm25, %zmm30
  vpaddq %zmm20, %zmm30, %zmm20
  vpmadd52huq %zmm14, %zmm6, %zmm18
  vpaddq %zmm16, %zmm20, %zmm16
  valignq $4, %zmm6, %zmm23, %zmm20
  vpbroadcastq 1680(%r9), %zmm23
  vpbroadcastq 1712(%r9), %zmm24
  valignq $2, %zmm13, %zmm31, %zmm25
  vpaddq %zmm29, %zmm7, %zmm27
  vpbroadcastq 2064(%r9), %zmm29
  vpmadd52luq %zmm23, %zmm8, %zmm10
  vpmadd52luq %zmm14, %zmm25, %zmm9
  valignq $6, %zmm0, %zmm6, %zmm30
  vpmadd52huq %zmm29, %zmm8, %zmm17
  valignq $6, %zmm13, %zmm31, %zmm2
  vpunpckhqdq 3456(%r14), %zmm26, %zmm26
  vpbroadcastq 2464(%r9), %zmm3
  valignq $2, %zmm0, %zmm6, %zmm7
  valignq $4, %zmm0, %zmm6, %zmm11
  vmovdqu64 %zmm19, 3328(%r14)
  vpmadd52huq %zmm5, %zmm11, %zmm1
  vpmadd52huq %zmm24, %zmm2, %zmm22
  vpbroadcastq 1696(%r9), %zmm19
  vpmadd52luq %zmm19, %zmm6, %zmm12
  vpmadd52huq %zmm3, %zmm7, %zmm18
  vpmadd52huq %zmm19, %zmm6, %zmm1
  vmovdqu64 %zmm28, 2432(%r14)
  vpmadd52luq %zmm5, %zmm11, %zmm12
  vpmadd52huq %zmm14, %zmm13, %zmm21
  vpmadd52luq %zmm19, %zmm25, %zmm4
  vpmadd52luq %zmm24, %zmm13, %zmm15
  valignq $4, %zmm13, %zmm31, %zmm28
  vpmadd52luq %zmm14, %zmm6, %zmm4
  vpmadd52huq %zmm23, %zmm28, %zmm17
  vmovdqu64 %zmm26, 3968(%r9)
  vpmadd52huq %zmm19, %zmm25, %zmm18
  vpbroadcastq 2848(%r9), %zmm19
  vmovdqu64 2816(%r14), %zmm26
  vpmadd52huq %zmm19, %zmm0, %zmm21
  vpmadd52luq %zmm3, %zmm7, %zmm4
  vpmadd52luq %zmm19, %zmm7, %zmm9
  vpxorq %xmm19, %xmm19, %xmm19
  vpmadd52luq %zmm23, %zmm28, %zmm15
  vpmadd52huq %zmm23, %zmm8, %zmm19
  vmovdqu64 2944(%r14), %zmm23
  vpaddq 2752(%r14), %zmm23, %zmm23
  vpbroadcastq 1312(%r9), %zmm31
  vpmadd52huq %zmm3, %zmm6, %zmm21
  vpmadd52luq %zmm3, %zmm8, %zmm9
  vpmadd52huq %zmm29, %zmm25, %zmm22
  vpbroadcastq 1664(%r9), %zmm3
  vpmadd52huq %zmm14, %zmm0, %zmm1
  vpmadd52luq %zmm31, %zmm25, %zmm12
  vmovdqu64 3008(%r14), %zmm14
  vpmadd52huq %zmm5, %zmm20, %zmm18
  vpmadd52luq %zmm5, %zmm2, %zmm9
  vpunpckhqdq 3136(%r14), %zmm26, %zmm26
  vmovdqu64 %zmm20, 2880(%r14)
  vpmadd52huq %zmm31, %zmm25, %zmm1
  vpmadd52huq %zmm24, %zmm13, %zmm17
  vpbroadcastq 1328(%r9), %zmm25
  vpxorq %xmm31, %xmm31, %xmm31
  vpmadd52huq %zmm24, %zmm30, %zmm19
  vpmadd52luq %zmm29, %zmm8, %zmm15
  vpmadd52luq %zmm24, %zmm30, %zmm10
  vmovdqu64 3328(%r14), %zmm24
  vpunpckhqdq 3072(%r14), %zmm14, %zmm14
  vpmadd52huq %zmm29, %zmm7, %zmm19
  vpmadd52huq %zmm3, %zmm20, %zmm1
  vpmadd52luq %zmm3, %zmm2, %zmm4
  vpaddq 2624(%r14), %zmm24, %zmm24
  vpmadd52luq %zmm29, %zmm7, %zmm10
  vpmadd52huq %zmm25, %zmm13, %zmm19
  vmovdqu64 %zmm26, 3584(%r9)
  vpmadd52luq %zmm29, %zmm28, %zmm31
  vpmadd52luq %zmm25, %zmm13, %zmm10
  vmovdqu64 Lu_wide+35008(%rip), %zmm25
  vpmadd52huq %zmm5, %zmm28, %zmm21
  vpaddq %zmm26, %zmm26, %zmm26
  vpmadd52luq %zmm5, %zmm20, %zmm4
  vpbroadcastq 1280(%r9), %zmm29
  vmovdqu64 Lu_wide+34944(%rip), %zmm5
  vpsllq $5, %zmm23, %zmm23
  vpmadd52huq %zmm3, %zmm2, %zmm18
  vpaddq %zmm23, %zmm27, %zmm23
  vmovdqu64 %zmm26, 384(%r9)
  vpmadd52luq %zmm3, %zmm20, %zmm12
  vpmadd52huq %zmm29, %zmm2, %zmm1
  vpandq %zmm25, %zmm23, %zmm20
  vpbroadcastq Lu_constants+288(%rip), %zmm25
  vpandq %zmm25, %zmm16, %zmm25
  vpbroadcastq 2448(%r9), %zmm26
  vpsrlq $48, %zmm16, %zmm16
  vpbroadcastq 2832(%r9), %zmm27
  vpmadd52luq %zmm26, %zmm11, %zmm15
  vpmadd52luq %zmm27, %zmm11, %zmm31
  vpmadd52huq %zmm27, %zmm7, %zmm22
  vmovdqu64 2880(%r14), %zmm27
  vmovdqu64 2688(%r14), %zmm3
  vpaddq 3264(%r14), %zmm3, %zmm3
  vpbroadcastq 2432(%r9), %zmm7
  vpmadd52luq %zmm27, %zmm26, %zmm31
  vpsllq $4, %zmm24, %zmm24
  vpmadd52huq %zmm7, %zmm27, %zmm21
  vbroadcasti64x2 3584(%r9), %zmm27
  vmovdqu64 %zmm14, 3200(%r9)
  vpaddq %zmm14, %zmm14, %zmm14
  vpmadd52huq %zmm26, %zmm8, %zmm22
  vpsrlvq %zmm5, %zmm23, %zmm23
  vpbroadcastq 1296(%r9), %zmm5
  vpmadd52luq %zmm5, %zmm28, %zmm10
  vpmadd52luq %zmm29, %zmm2, %zmm12
  vpaddq %zmm23, %zmm25, %zmm25
  vpshufd $78, %zmm25, %zmm29
  vpaddq %zmm29, %zmm25, %zmm25
  vpbroadcastq 2480(%r9), %zmm2
  vpmadd52luq %zmm2, %zmm6, %zmm31
  vpaddq %zmm29, %zmm25, %zmm25{%k2}
  vpaddq %zmm24, %zmm3, %zmm24
  vpsrlq $47, %zmm24, %zmm29
  vpaddq %zmm29, %zmm20, %zmm20
  vpmadd52huq %zmm2, %zmm30, %zmm22
  vpmadd52luq %zmm2, %zmm0, %zmm15
  vpxorq %xmm29, %xmm29, %xmm29
  vpxorq %xmm3, %xmm3, %xmm3
  vpshufd $78, %zmm20, %zmm6
  valignq $6, %zmm23, %zmm16, %zmm16
  vpaddq %zmm6, %zmm20, %zmm20
  vpmadd52huq %zmm5, %zmm28, %zmm19
  vmovdqu64 %zmm15, 3456(%r14)
  vpmadd52huq %zmm2, %zmm0, %zmm17
  vpaddq %zmm6, %zmm20, %zmm20{%k2}
  vpmadd52luq %zmm7, %zmm30, %zmm4
  vpxorq %xmm23, %xmm23, %xmm23
  vpxorq %xmm28, %xmm28, %xmm28
  vbroadcasti64x2 3968(%r9), %zmm2
  vpbroadcastq 2816(%r9), %zmm5
  vpmadd52luq %zmm7, %zmm13, %zmm9
  vbroadcasti64x2 3600(%r9), %zmm6
  vpmadd52luq %zmm5, %zmm30, %zmm9
  vpbroadcastq Lu_constants+384(%rip), %zmm8
  vbroadcasti64x2 4000(%r9), %zmm13
  vmovdqu64 %zmm12, 2880(%r14)
  vpandq %zmm8, %zmm24, %zmm24
  vpaddq %zmm16, %zmm24, %zmm16
  vmovdqu64 %zmm19, 2752(%r14)
  valignq $4, %zmm20, %zmm25, %zmm19
  vpxorq %xmm24, %xmm24, %xmm24
  vpxorq %xmm8, %xmm8, %xmm8
  vpmadd52huq %zmm5, %zmm11, %zmm21
  vbroadcasti64x2 384(%r9), %zmm5
  vmovdqu64 %zmm14, 0(%r9)
  vpshufd $78, %zmm16, %zmm12
  vpaddq %zmm12, %zmm16, %zmm16
  vpmadd52huq %zmm26, %zmm11, %zmm17
  vpmadd52huq %zmm13, %zmm20, %zmm8
  vpxorq %xmm26, %xmm26, %xmm26
  vbroadcasti64x2 48(%r9), %zmm11
  vpaddq %zmm12, %zmm16, %zmm16{%k2}
  valignq $2, %zmm16, %zmm20, %zmm12
  vmovdqu64 %zmm1, 2944(%r14)
  vmovdqu64 %zmm22, 2624(%r14)
  vmovdqu64 %zmm10, 2688(%r14)
  vbroadcasti64x2 3984(%r9), %zmm22
  vpmadd52luq %zmm13, %zmm20, %zmm24
  valignq $6, %zmm20, %zmm25, %zmm1
  vmovdqu64 %zmm21, 3328(%r14)
  vpxorq %xmm21, %xmm21, %xmm21
  vpxorq %xmm10, %xmm10, %xmm10
  valignq $2, %zmm20, %zmm25, %zmm14
  vpaddq %zmm16, %zmm16, %zmm15
  vpmadd52huq %zmm7, %zmm30, %zmm18
  valignq $2, %zmm1, %zmm15, %zmm30
  vpxorq %xmm7, %xmm7, %xmm7
  vpmadd52luq 2864(%r9){1to8}, %zmm0, %zmm31
  vpmadd52luq %zmm13, %zmm16, %zmm7
  vpmadd52luq %zmm11, %zmm16, %zmm21
  vpmadd52huq %zmm27, %zmm19, %zmm3
  vpmadd52huq %zmm13, %zmm1, %zmm23
  vpmadd52huq %zmm22, %zmm12, %zmm28
  vpaddq %zmm31, %zmm9, %zmm31
  vpmadd52huq %zmm13, %zmm16, %zmm3
  vpxorq %xmm0, %xmm0, %xmm0
  vpmadd52luq %zmm27, %zmm19, %zmm7
  vbroadcasti64x2 416(%r9), %zmm9
  vpaddq %zmm17, %zmm18, %zmm17
  vpmadd52luq %zmm22, %zmm12, %zmm0
  vpmadd52huq %zmm2, %zmm19, %zmm8
  vpmadd52huq %zmm22, %zmm30, %zmm26
  vmovdqu64 %zmm25, 3264(%r14)
  vbroadcasti64x2 432(%r9), %zmm18
  vpsllq $5, %zmm17, %zmm17
  vpmadd52luq %zmm2, %zmm19, %zmm24
  valignq $4, %zmm1, %zmm15, %zmm25
  valignq $6, %zmm1, %zmm15, %zmm15
  vpaddq %zmm17, %zmm31, %zmm17
  vpmadd52luq %zmm18, %zmm16, %zmm10
  vpxorq %xmm18, %xmm18, %xmm18
  vpmadd52huq %zmm22, %zmm14, %zmm18
  vpmadd52luq %zmm27, %zmm15, %zmm24
  vpmadd52luq %zmm22, %zmm14, %zmm21
  vpmadd52luq %zmm6, %zmm14, %zmm0
  vpmadd52luq %zmm13, %zmm30, %zmm29
  vpmadd52huq %zmm9, %zmm16, %zmm23
  vpmadd52huq %zmm6, %zmm25, %zmm18
  vmovdqu64 2944(%r14), %zmm31
  vbroadcasti64x2 3248(%r9), %zmm13
  vpaddq 3456(%r14), %zmm4, %zmm4
  vpmadd52huq %zmm13, %zmm1, %zmm28
  vpmadd52huq %zmm11, %zmm16, %zmm18
  vpmadd52luq %zmm6, %zmm25, %zmm21
  vpaddq 2752(%r14), %zmm31, %zmm31
  vpmadd52huq %zmm2, %zmm25, %zmm23
  vpmadd52luq %zmm22, %zmm25, %zmm10
  valignq $4, %zmm16, %zmm20, %zmm22
  vpmadd52huq %zmm27, %zmm15, %zmm8
  vbroadcasti64x2 16(%r9), %zmm27
  vpmadd52huq %zmm2, %zmm22, %zmm3
  vpsllq $5, %zmm31, %zmm31
  vpmadd52luq %zmm2, %zmm15, %zmm29
  vpmadd52luq %zmm27, %zmm22, %zmm21
  vpmadd52huq %zmm6, %zmm14, %zmm28
  vpmadd52luq %zmm2, %zmm22, %zmm7
  vpmadd52luq %zmm9, %zmm12, %zmm29
  vbroadcasti64x2 400(%r9), %zmm2
  vmovdqu64 3328(%r14), %zmm6
  vpaddq %zmm31, %zmm4, %zmm31
  vbroadcasti64x2 3616(%r9), %zmm4
  vbroadcasti64x2 3632(%r9), %zmm9
  vpmadd52luq %zmm13, %zmm1, %zmm0
  vpmadd52huq %zmm5, %zmm22, %zmm23
  vpmadd52luq %zmm4, %zmm20, %zmm7
  vpmadd52luq %zmm9, %zmm1, %zmm21
  vpaddq 2624(%r14), %zmm6, %zmm6
  vpmadd52huq %zmm4, %zmm30, %zmm8
  vpmadd52huq %zmm2, %zmm12, %zmm26
  vpsllq $4, %zmm6, %zmm6
  vpmadd52luq %zmm4, %zmm30, %zmm24
  valignq $6, %zmm16, %zmm20, %zmm13
  vpmadd52huq %zmm27, %zmm22, %zmm18
  vmovdqu64 %zmm21, 3200(%r14)
  vpmadd52huq %zmm9, %zmm13, %zmm28
  vbroadcasti64x2 32(%r9), %zmm21
  vpmadd52huq %zmm21, %zmm12, %zmm8
  vpmadd52luq %zmm5, %zmm13, %zmm29
  vmovdqu64 2880(%r14), %zmm5
  vpmadd52huq %zmm9, %zmm1, %zmm18
  vpmadd52luq %zmm9, %zmm13, %zmm0
  vpmadd52luq %zmm2, %zmm22, %zmm10
  vmovdqu64 Lu_wide+34944(%rip), %zmm22
  vpaddq 2688(%r14), %zmm5, %zmm2
  vbroadcasti64x2 3216(%r9), %zmm5
  vpaddq %zmm6, %zmm2, %zmm2
  vpmadd52huq %zmm5, %zmm25, %zmm28
  vpmadd52luq %zmm21, %zmm14, %zmm29
  vpsrlq $47, %zmm2, %zmm6
  vpmadd52huq %zmm27, %zmm14, %zmm26
  vpmadd52luq %zmm5, %zmm25, %zmm0
  vpxorq %xmm25, %xmm25, %xmm25
  vpbroadcastq Lu_constants+384(%rip), %zmm5
  vpsrlvq %zmm22, %zmm31, %zmm22
  vpmadd52huq %zmm4, %zmm20, %zmm3
  vpmadd52luq %zmm21, %zmm12, %zmm24
  vpxorq %xmm4, %xmm4, %xmm4
  vpandq %zmm5, %zmm2, %zmm2
  vpxorq %xmm5, %xmm5, %xmm5
  vpsrlq $48, %zmm17, %zmm12
  vpmadd52huq %zmm21, %zmm20, %zmm23
  vmovdqu64 %zmm28, 2944(%r14)
  vbroadcasti64x2 0(%r9), %zmm21
  vpmadd52huq %zmm21, %zmm13, %zmm8
  vbroadcasti64x2 3232(%r9), %zmm28
  vmovdqu64 Lu_wide+35008(%rip), %zmm14
  vpmadd52luq %zmm11, %zmm20, %zmm10
  vpmadd52luq %zmm28, %zmm30, %zmm7
  vpmadd52luq %zmm21, %zmm13, %zmm24
  vpandq %zmm14, %zmm31, %zmm31
  vpmadd52luq %zmm21, %zmm1, %zmm29
  vpaddq %zmm6, %zmm31, %zmm31
  valignq $6, %zmm22, %zmm12, %zmm1
  vmovdqu64 %zmm8, 2816(%r14)
  vmovdqu64 Lu_wide+34432(%rip), %zmm6
  vbroadcasti64x2 3200(%r9), %zmm8
  vpmadd52luq %zmm8, %zmm15, %zmm7
  vbroadcasti64x2 768(%r11), %zmm12
  vpxorq %xmm14, %xmm14, %xmm14
  vpmadd52huq %zmm28, %zmm30, %zmm3
  vpbroadcastq Lu_constants+288(%rip), %zmm28
  vmovdqu64 %zmm29, 3008(%r14)
  vmovdqu64 %zmm20, 2624(%r14)
  vbroadcasti64x2 (%r11), %zmm20
  vbroadcasti64x2 1920(%r11), %zmm29
  vpmadd52huq %zmm9, %zmm15, %zmm26
  vpmadd52huq %zmm21, %zmm19, %zmm23
  vpandq %zmm28, %zmm17, %zmm17
  vpaddq %zmm22, %zmm17, %zmm17
  vpxorq %xmm21, %xmm21, %xmm21
  vbroadcasti64x2 1536(%r11), %zmm22
  vpmadd52huq %zmm8, %zmm15, %zmm3
  vpshufd $238, %zmm31, %zmm28
  vmovdqu64 %zmm16, 3328(%r14)
  vpshufd $238, %zmm17, %zmm16
  vpmadd52huq %zmm11, %zmm13, %zmm26
  vmovdqu64 %zmm17, 2688(%r14)
  vmovdqu64 Lu_wide+34560(%rip), %zmm17
  vmovdqu64 %zmm24, 3136(%r14)
  vpmadd52luq %zmm27, %zmm19, %zmm10
  valignq $2, %zmm28, %zmm16, %zmm19
  valignq $6, %zmm28, %zmm16, %zmm24
  vpaddq %zmm1, %zmm2, %zmm27
  vpshufd $238, %zmm27, %zmm30
  vpmadd52huq %zmm20, %zmm30, %zmm25
  valignq $4, %zmm30, %zmm28, %zmm1
  vpmadd52luq %zmm20, %zmm30, %zmm6
  vmovdqu64 %zmm18, 3072(%r14)
  vpaddq %zmm30, %zmm30, %zmm18
  vpxorq %xmm2, %xmm2, %xmm2
  vpmadd52huq %zmm22, %zmm18, %zmm2
  vpmadd52luq %zmm12, %zmm1, %zmm6
  vmovdqu64 Lu_wide+34496(%rip), %zmm11
  vmovdqu64 %zmm31, 2880(%r14)
  vbroadcasti64x2 1152(%r11), %zmm31
  vpxorq %xmm9, %xmm9, %xmm9
  vbroadcasti64x2 384(%r11), %zmm8
  vpmadd52huq %zmm8, %zmm19, %zmm5
  vbroadcasti64x2 2304(%r11), %zmm13
  vpaddq %zmm26, %zmm23, %zmm23
  vmovdqu64 %zmm10, 3392(%r14)
  vpmadd52huq %zmm12, %zmm1, %zmm25
  valignq $2, %zmm30, %zmm28, %zmm26
  vpmadd52huq %zmm8, %zmm26, %zmm4
  vpmadd52huq %zmm31, %zmm24, %zmm5
  vpmadd52luq %zmm20, %zmm28, %zmm11
  vpmadd52luq %zmm22, %zmm28, %zmm6
  valignq $2, %zmm24, %zmm18, %zmm10
  vpmadd52luq %zmm22, %zmm10, %zmm11
  vpmadd52luq %zmm20, %zmm10, %zmm17
  vpmadd52huq %zmm8, %zmm10, %zmm21
  vmovdqu64 %zmm0, 3584(%r14)
  vpmadd52luq %zmm8, %zmm26, %zmm9
  valignq $4, %zmm28, %zmm16, %zmm16
  valignq $4, %zmm24, %zmm18, %zmm0
  vpaddq %zmm26, %zmm26, %zmm26
  vpmadd52huq %zmm20, %zmm28, %zmm14
  vpxorq %xmm15, %xmm15, %xmm15
  vmovdqu64 %zmm3, 3456(%r14)
  vpmadd52huq %zmm29, %zmm0, %zmm5
  valignq $6, %zmm30, %zmm28, %zmm30
  vpxorq %xmm3, %xmm3, %xmm3
  vpmadd52luq %zmm22, %zmm26, %zmm17
  vpsllq $4, %zmm23, %zmm23
  vpmadd52huq %zmm12, %zmm0, %zmm2
  vmovdqu64 %zmm27, 2752(%r14)
  vpmadd52huq %zmm29, %zmm26, %zmm21
  vpaddq 3584(%r14), %zmm7, %zmm27
  vpmadd52huq %zmm12, %zmm16, %zmm14
  vpmadd52huq %zmm13, %zmm16, %zmm25
  vpmadd52luq %zmm31, %zmm30, %zmm9
  vpaddq %zmm1, %zmm1, %zmm1
  vpmadd52luq %zmm29, %zmm1, %zmm3
  valignq $6, %zmm24, %zmm18, %zmm7
  vpaddq %zmm23, %zmm27, %zmm23
  vpmadd52luq %zmm12, %zmm16, %zmm11
  vpaddq %zmm30, %zmm30, %zmm27
  vpmadd52huq %zmm31, %zmm30, %zmm4
  vpmadd52luq %zmm8, %zmm0, %zmm3
  vpmadd52luq %zmm8, %zmm19, %zmm15
  vpmadd52huq %zmm20, %zmm24, %zmm2
  vpmadd52huq %zmm22, %zmm28, %zmm25
  vmovdqu64 3136(%r14), %zmm20
  vpmadd52luq %zmm29, %zmm19, %zmm9
  vpmadd52luq %zmm31, %zmm24, %zmm15
  vpmadd52luq %zmm13, %zmm7, %zmm11
  vpaddq %zmm16, %zmm16, %zmm30
  vbroadcasti64x2 3840(%r11), %zmm8
  vpmadd52huq %zmm29, %zmm19, %zmm4
  vpmadd52luq %zmm13, %zmm16, %zmm6
  vpmadd52huq %zmm13, %zmm7, %zmm14
  vmovdqu64 2816(%r14), %zmm16
  vpaddq 3200(%r14), %zmm20, %zmm20
  vpmadd52huq %zmm8, %zmm27, %zmm14
  vpmadd52huq %zmm22, %zmm10, %zmm14
  vpaddq 3072(%r14), %zmm16, %zmm16
  vpmadd52huq %zmm13, %zmm1, %zmm2
  vbroadcasti64x2 2688(%r11), %zmm22
  vpmadd52huq %zmm22, %zmm27, %zmm21
  vpmadd52luq %zmm13, %zmm27, %zmm17
  vpmadd52huq %zmm31, %zmm7, %zmm21
  vpmadd52huq %zmm22, %zmm24, %zmm4
  vmovdqu64 Lu_wide+34944(%rip), %zmm13
  vpmadd52luq %zmm31, %zmm18, %zmm3
  vpmadd52luq %zmm22, %zmm18, %zmm15
  vpmadd52huq %zmm8, %zmm7, %zmm25
  vpmadd52luq %zmm8, %zmm27, %zmm11
  vpaddq %zmm19, %zmm19, %zmm19
  vmovdqu64 3456(%r14), %zmm27
  vpaddq 2944(%r14), %zmm27, %zmm27
  vbroadcasti64x2 3456(%r11), %zmm31
  vpmadd52luq %zmm12, %zmm7, %zmm17
  vpmadd52huq %zmm22, %zmm18, %zmm5
  vpaddq %zmm28, %zmm28, %zmm18
  vbroadcasti64x2 3072(%r11), %zmm28
  vpmadd52huq %zmm28, %zmm18, %zmm2
  vpmadd52huq %zmm31, %zmm19, %zmm21
  vpmadd52luq %zmm29, %zmm0, %zmm15
  vpmadd52huq %zmm8, %zmm30, %zmm2
  vpmadd52huq %zmm28, %zmm26, %zmm14
  vpsllq $5, %zmm16, %zmm16
  vpaddq %zmm21, %zmm2, %zmm21
  vpsllq $5, %zmm27, %zmm27
  vpmadd52huq %zmm31, %zmm1, %zmm5
  vpaddq %zmm5, %zmm14, %zmm29
  vpsllq $5, %zmm29, %zmm29
  vmovdqu64 Lu_wide+35008(%rip), %zmm2
  vmovdqu64 3008(%r14), %zmm5
  vpaddq 3392(%r14), %zmm5, %zmm5
  vpaddq %zmm27, %zmm20, %zmm20
  vpaddq %zmm16, %zmm5, %zmm16
  vpsrlq $48, %zmm16, %zmm27
  vpmadd52luq %zmm28, %zmm19, %zmm17
  vpmadd52huq %zmm31, %zmm0, %zmm4
  vpaddq %zmm24, %zmm24, %zmm19
  vpmadd52huq %zmm28, %zmm10, %zmm25
  vpsrlq $47, %zmm23, %zmm5
  vpandq %zmm2, %zmm20, %zmm12
  vpmadd52luq %zmm31, %zmm30, %zmm3
  vpbroadcastq Lu_constants+288(%rip), %zmm30
  vpaddq %zmm5, %zmm12, %zmm5
  vpmadd52luq %zmm8, %zmm19, %zmm17
  vpmadd52luq %zmm22, %zmm18, %zmm3
  vpsrlvq %zmm13, %zmm20, %zmm18
  valignq $6, %zmm18, %zmm27, %zmm19
  vpaddq %zmm3, %zmm17, %zmm17
  vpmadd52luq %zmm28, %zmm26, %zmm11
  vpaddq 2496(%r14), %zmm5, %zmm20
  vpbroadcastq Lu_constants+384(%rip), %zmm26
  vpandq %zmm30, %zmm16, %zmm16
  vpaddq %zmm18, %zmm16, %zmm16
  vpmadd52luq %zmm31, %zmm0, %zmm9
  vpmadd52luq %zmm8, %zmm7, %zmm6
  vpandq %zmm26, %zmm23, %zmm18
  vpaddq %zmm19, %zmm18, %zmm18
  vpmadd52luq %zmm28, %zmm10, %zmm6
  vpshufd $68, %zmm20, %zmm10
  vmovdqu64 3264(%r14), %zmm8
  vpaddq %zmm4, %zmm25, %zmm19
  vpmadd52luq %zmm22, %zmm24, %zmm9
  vmovdqu64 2624(%r14), %zmm7
  vmovdqu64 2880(%r14), %zmm4
  vpaddq %zmm9, %zmm6, %zmm20
  vpsllq $5, %zmm19, %zmm19
  vpaddq %zmm29, %zmm17, %zmm17
  vpaddq %zmm16, %zmm17, %zmm17{%k2}
  vpsrlq $48, %zmm17, %zmm22
  vpternlogq $234, Lu_wide+34880(%rip), %zmm30, %zmm17
  vpaddq 2560(%r14), %zmm18, %zmm23
  vpsllq $4, %zmm21, %zmm21
  vpshufd $68, %zmm23, %zmm9
  vmovdqu64 3328(%r14), %zmm6
  vpmadd52luq %zmm31, %zmm1, %zmm15
  vpaddq %zmm15, %zmm11, %zmm23
  vpaddq %zmm19, %zmm23, %zmm19
  vpaddq %zmm5, %zmm19, %zmm19{%k2}
  vpsrlvq %zmm13, %zmm19, %zmm23
  vpaddq %zmm23, %zmm17, %zmm17
  vmovdqu64 2688(%r14), %zmm5
  vpternlogq $234, Lu_wide+35072(%rip), %zmm2, %zmm19
  vmovdqa64 %zmm17, %zmm2
  valignq $6, %zmm23, %zmm22, %zmm17
  vpaddq 2432(%r14), %zmm16, %zmm16
  vpshufd $68, %zmm16, %zmm11
  vmovdqu64 2752(%r14), %zmm3
  vpaddq %zmm21, %zmm20, %zmm16
  vpaddq %zmm18, %zmm16, %zmm16{%k2}
  vmovdqa64 %zmm16, %zmm18
  vpternlogq $234, Lu_wide+34816(%rip), %zmm26, %zmm18
  vpaddq %zmm17, %zmm18, %zmm0
  vpsrlq $47, %zmm16, %zmm16
  vpaddq %zmm16, %zmm19, %zmm1
  subq $8, %r11
  subq $8, %r13
  decq %r10
  jne Lu_ifma521wide_step_loop
  vmovdqu64 %zmm11, 64(%r9)
  valignq $6, %zmm7, %zmm8, %zmm11
  vpxorq %xmm12, %xmm12, %xmm12
  vpxorq %xmm13, %xmm13, %xmm13
  vpaddq %zmm6, %zmm6, %zmm14
  vpxorq %xmm15, %xmm15, %xmm15
  vpxorq %xmm16, %xmm16, %xmm16
  vpxorq %xmm17, %xmm17, %xmm17
  valignq $2, %zmm6, %zmm7, %zmm18
  vpxorq %xmm19, %xmm19, %xmm19
  vmovdqu64 %zmm10, 3840(%r9)
  vpaddq %zmm10, %zmm10, %zmm10
  valignq $2, %zmm7, %zmm8, %zmm20
  vpaddq %zmm9, %zmm9, %zmm21
  vmovdqu64 %zmm9, 3456(%r9)
  vmovdqu64 %zmm10, 832(%r9)
  vmovdqu64 %zmm21, 448(%r9)
  valignq $4, %zmm6, %zmm7, %zmm9
  valignq $2, %zmm11, %zmm14, %zmm10
  valignq $4, %zmm11, %zmm14, %zmm21
  valignq $4, %zmm7, %zmm8, %zmm8
  vpbroadcastq 104(%r9), %zmm22
  vpmadd52huq %zmm22, %zmm11, %zmm12
  vpmadd52huq %zmm22, %zmm6, %zmm13
  valignq $6, %zmm11, %zmm14, %zmm14
  vpmadd52huq %zmm22, %zmm7, %zmm15
  vpmadd52luq %zmm22, %zmm6, %zmm16
  valignq $6, %zmm6, %zmm7, %zmm23
  vpmadd52luq %zmm22, %zmm7, %zmm17
  vpmadd52luq %zmm22, %zmm10, %zmm19
  vpbroadcastq 88(%r9), %zmm22
  vpmadd52huq %zmm22, %zmm10, %zmm12
  vpmadd52huq %zmm22, %zmm18, %zmm13
  vpmadd52huq %zmm22, %zmm20, %zmm15
  vpmadd52luq %zmm22, %zmm18, %zmm16
  vpmadd52luq %zmm22, %zmm20, %zmm17
  vpmadd52luq %zmm22, %zmm21, %zmm19
  vpbroadcastq 72(%r9), %zmm22
  vpmadd52huq %zmm22, %zmm21, %zmm12
  vpmadd52huq %zmm22, %zmm9, %zmm13
  vpmadd52huq %zmm22, %zmm8, %zmm15
  vpmadd52luq %zmm22, %zmm9, %zmm16
  vpmadd52luq %zmm22, %zmm8, %zmm17
  vpmadd52luq %zmm22, %zmm14, %zmm19
  vpbroadcastq 3896(%r9), %zmm22
  vpmadd52huq %zmm22, %zmm14, %zmm12
  vpmadd52huq %zmm22, %zmm23, %zmm13
  vpmadd52huq %zmm22, %zmm11, %zmm15
  vpmadd52luq %zmm22, %zmm23, %zmm16
  vpmadd52luq %zmm22, %zmm11, %zmm17
  vpmadd52luq 888(%r9){1to8}, %zmm6, %zmm19
  vpbroadcastq 872(%r9), %zmm22
  vpmadd52huq %zmm22, %zmm6, %zmm12
  vpbroadcastq 3880(%r9), %zmm24
  vpmadd52huq %zmm24, %zmm7, %zmm13
  vpmadd52huq %zmm24, %zmm10, %zmm15
  vpmadd52luq %zmm24, %zmm7, %zmm16
  vpmadd52luq %zmm24, %zmm10, %zmm17
  vpmadd52luq %zmm22, %zmm18, %zmm19
  vpbroadcastq 856(%r9), %zmm22
  vpmadd52huq %zmm22, %zmm18, %zmm12
  vpbroadcastq 3864(%r9), %zmm24
  vpmadd52huq %zmm24, %zmm20, %zmm13
  vpmadd52huq %zmm24, %zmm21, %zmm15
  vpmadd52luq %zmm24, %zmm20, %zmm16
  vpmadd52luq %zmm24, %zmm21, %zmm17
  vpmadd52luq %zmm22, %zmm9, %zmm19
  vpbroadcastq 840(%r9), %zmm22
  vpmadd52huq %zmm22, %zmm9, %zmm12
  vpbroadcastq 3848(%r9), %zmm24
  vpmadd52huq %zmm24, %zmm8, %zmm13
  vpmadd52huq %zmm24, %zmm14, %zmm15
  vpmadd52luq %zmm24, %zmm8, %zmm16
  vpmadd52luq %zmm24, %zmm14, %zmm17
  vpmadd52luq %zmm22, %zmm23, %zmm19
  vpbroadcastq 504(%r9), %zmm22
  vpmadd52huq %zmm22, %zmm23, %zmm12
  vpbroadcastq 3512(%r9), %zmm24
  vpmadd52huq %zmm24, %zmm11, %zmm13
  vpmadd52huq %zmm22, %zmm6, %zmm15
  vpmadd52luq %zmm24, %zmm11, %zmm16
  vpmadd52luq %zmm22, %zmm6, %zmm17
  vpmadd52luq %zmm22, %zmm7, %zmm19
  vpbroadcastq 488(%r9), %zmm6
  vpmadd52huq %zmm6, %zmm7, %zmm12
  vpbroadcastq 3496(%r9), %zmm7
  vpmadd52huq %zmm7, %zmm10, %zmm13
  vpmadd52huq %zmm6, %zmm18, %zmm15
  vpmadd52luq %zmm7, %zmm10, %zmm16
  vpsrlq $48, %zmm5, %zmm7
  vmovdqu64 Lu_wide+34944(%rip), %zmm10
  vpsrlvq %zmm10, %zmm4, %zmm22
  vpmadd52luq %zmm6, %zmm18, %zmm17
  vpmadd52luq %zmm6, %zmm20, %zmm19
  vpbroadcastq Lu_constants+384(%rip), %zmm6
  vpandq %zmm6, %zmm3, %zmm18
  vmovdqu64 Lu_wide+35008(%rip), %zmm24
  vpandq %zmm24, %zmm4, %zmm4
  valignq $6, %zmm22, %zmm7, %zmm7
  vpsrlq $47, %zmm3, %zmm3
  vpbroadcastq 472(%r9), %zmm25
  vpmadd52huq %zmm25, %zmm20, %zmm12
  vpbroadcastq 3480(%r9), %zmm20
  vpmadd52huq %zmm20, %zmm21, %zmm13
  vpbroadcastq Lu_constants+288(%rip), %zmm26
  vpandq %zmm26, %zmm5, %zmm5
  vpmadd52huq %zmm25, %zmm9, %zmm15
  vpmadd52luq %zmm20, %zmm21, %zmm16
  vpsrlq $48, %zmm2, %zmm20
  vpsrlvq %zmm10, %zmm1, %zmm21
  vpmadd52luq %zmm25, %zmm9, %zmm17
  vpmadd52luq %zmm25, %zmm8, %zmm19
  vpandq %zmm6, %zmm0, %zmm9
  vpaddq %zmm3, %zmm4, %zmm3
  valignq $6, %zmm21, %zmm20, %zmm4
  vpandq %zmm24, %zmm1, %zmm1
  vpsrlq $47, %zmm0, %zmm0
  vpaddq %zmm22, %zmm5, %zmm5
  vpbroadcastq 456(%r9), %zmm20
  vpmadd52huq %zmm20, %zmm8, %zmm12
  vpbroadcastq 3464(%r9), %zmm8
  vpmadd52huq %zmm8, %zmm14, %zmm13
  vpandq %zmm26, %zmm2, %zmm2
  vpaddq %zmm7, %zmm18, %zmm7
  vpmadd52huq %zmm20, %zmm23, %zmm15
  vpmadd52luq %zmm8, %zmm14, %zmm16
  vpaddq %zmm0, %zmm1, %zmm0
  vmovdqu64 %zmm3, 384(%r9)
  vmovdqu64 %zmm5, 768(%r9)
  vpmadd52luq %zmm20, %zmm23, %zmm17
  vpmadd52luq %zmm20, %zmm11, %zmm19
  vpaddq %zmm21, %zmm2, %zmm1
  vmovdqu64 %zmm7, 0(%r9)
  vpblendmq %zmm0, %zmm3, %zmm2{%k2}
  vpsllq $4, %zmm12, %zmm3
  vpsllq $5, %zmm13, %zmm8
  vpaddq %zmm4, %zmm9, %zmm4
  vpblendmq %zmm1, %zmm5, %zmm5{%k2}
  vpsllq $5, %zmm15, %zmm9
  vmovdqu64 %zmm2, 1536(%r9)
  vpaddq %zmm3, %zmm16, %zmm2
  vpaddq %zmm8, %zmm17, %zmm3
  vpblendmq %zmm4, %zmm7, %zmm7{%k2}
  vmovdqu64 %zmm5, 1920(%r9)
  vpaddq %zmm9, %zmm19, %zmm5
  vpsrlvq %zmm10, %zmm3, %zmm8
  vpandq %zmm24, %zmm3, %zmm3
  vpsrlq $47, %zmm2, %zmm9
  vpandq %zmm6, %zmm2, %zmm2
  vpsrlq $48, %zmm5, %zmm11
  vpandq %zmm26, %zmm5, %zmm5
  vmovdqu64 %zmm7, 1152(%r9)
  vpaddq %zmm9, %zmm3, %zmm3
  valignq $6, %zmm8, %zmm11, %zmm7
  vpaddq %zmm8, %zmm5, %zmm5
  vpsrlvq %zmm10, %zmm3, %zmm8
  vpandq %zmm24, %zmm3, %zmm3
  vpsrlq $48, %zmm5, %zmm9
  vpandq %zmm26, %zmm5, %zmm5
  valignq $6, %zmm8, %zmm9, %zmm9
  vpaddq %zmm8, %zmm5, %zmm5
  vpaddq %zmm7, %zmm2, %zmm2
  vpblendmq %zmm5, %zmm1, %zmm1{%k2}
  vpandq %zmm6, %zmm2, %zmm5
  vpsrlq $47, %zmm2, %zmm2
  vpshufd $78, %zmm1, %zmm1
  vpaddq %zmm9, %zmm5, %zmm5
  vpaddq %zmm2, %zmm3, %zmm2
  vmovdqu64 %zmm1, 3072(%r9)
  vpblendmq %zmm5, %zmm4, %zmm1{%k2}
  vpblendmq %zmm2, %zmm0, %zmm0{%k2}
  vpshufd $78, %zmm1, %zmm1
  vpshufd $78, %zmm0, %zmm0
  vmovdqu64 %zmm1, 2304(%r9)
  vmovdqu64 %zmm0, 2688(%r9)
  vmovdqu 800(%r9), %xmm0
  vmovdqu %xmm0, 112(%r9)
  vmovdqu 784(%r9), %xmm0
  vmovdqu %xmm0, 496(%r9)
  vmovdqu 768(%r9), %xmm0
  vmovdqu %xmm0, 880(%r9)
  vmovdqu 432(%r9), %xmm0
  vmovdqu %xmm0, 1264(%r9)
  vmovdqu 416(%r9), %xmm0
  vmovdqu %xmm0, 1648(%r9)
  vmovdqu 400(%r9), %xmm0
  vmovdqu %xmm0, 2032(%r9)
  vmovdqu 384(%r9), %xmm0
  vmovdqu %xmm0, 2416(%r9)
  vmovdqu 48(%r9), %xmm0
  vmovdqu %xmm0, 2800(%r9)
  vmovdqu 32(%r9), %xmm0
  vmovdqu %xmm0, 3184(%r9)
  vmovdqu 16(%r9), %xmm0
  vmovdqu %xmm0, 3568(%r9)
  vmovdqu 0(%r9), %xmm0
  vmovdqu %xmm0, 3952(%r9)
  vmovdqu 1952(%r9), %xmm0
  vmovdqu %xmm0, 128(%r9)
  vmovdqu 1936(%r9), %xmm0
  vmovdqu %xmm0, 512(%r9)
  vmovdqu 1920(%r9), %xmm0
  vmovdqu %xmm0, 896(%r9)
  vmovdqu 1584(%r9), %xmm0
  vmovdqu %xmm0, 1280(%r9)
  vmovdqu 1568(%r9), %xmm0
  vmovdqu %xmm0, 1664(%r9)
  vmovdqu 1552(%r9), %xmm0
  vmovdqu %xmm0, 2048(%r9)
  vmovdqu 1536(%r9), %xmm0
  vmovdqu %xmm0, 2432(%r9)
  vmovdqu 1200(%r9), %xmm0
  vmovdqu %xmm0, 2816(%r9)
  vmovdqu 1184(%r9), %xmm0
  vmovdqu %xmm0, 3200(%r9)
  vmovdqu 1168(%r9), %xmm0
  vmovdqu %xmm0, 3584(%r9)
  vmovdqu 1152(%r9), %xmm0
  vmovdqu %xmm0, 3968(%r9)
  vmovdqu 3104(%r9), %xmm0
  vmovdqu %xmm0, 144(%r9)
  vmovdqu 3088(%r9), %xmm0
  vmovdqu %xmm0, 528(%r9)
  vmovdqu 3072(%r9), %xmm0
  vmovdqu %xmm0, 912(%r9)
  vmovdqu 2736(%r9), %xmm0
  vmovdqu %xmm0, 1296(%r9)
  vmovdqu 2720(%r9), %xmm0
  vmovdqu %xmm0, 1680(%r9)
  vmovdqu 2704(%r9), %xmm0
  vmovdqu %xmm0, 2064(%r9)
  vmovdqu 2688(%r9), %xmm0
  vmovdqu %xmm0, 2448(%r9)
  vmovdqu 2352(%r9), %xmm0
  vmovdqu %xmm0, 2832(%r9)
  vmovdqu 2336(%r9), %xmm0
  vmovdqu %xmm0, 3216(%r9)
  vmovdqu 2320(%r9), %xmm0
  vmovdqu %xmm0, 3600(%r9)
  vmovdqu 2304(%r9), %xmm0
  vmovdqu %xmm0, 3984(%r9)
  ret
  .p2align 4
Lu_ifma521wide0:
  vmovdqu64 0(%rdx), %zmm15
  vmovdqu64 0(%rsi), %zmm0
  vpermt2d 64(%rsi), %zmm15, %zmm0
  vmovdqu64 128(%rsi), %zmm1
  vpermt2d 192(%rsi), %zmm15, %zmm1
  vpunpckldq %zmm1, %zmm0, %zmm0
  vpbroadcastq Lu_constants+288(%rip), %zmm1
  vpandq %zmm1, %zmm0, %zmm2
  vmovdqu64 %zmm2, 0(%rdi)
  vmovdqu64 256(%rsi), %zmm2
  vpermt2d 320(%rsi), %zmm15, %zmm2
  vmovdqu64 384(%rsi), %zmm3
  vpermt2d 448(%rsi), %zmm15, %zmm3
  vpunpckldq %zmm3, %zmm2, %zmm2
  vpshrdq $48, %zmm2, %zmm0, %zmm0
  vpbroadcastq Lu_constants+384(%rip), %zmm3
  vpandq %zmm3, %zmm0, %zmm0
  vmovdqu64 %zmm0, 448(%rdi)
  vmovdqu64 512(%rsi), %zmm0
  vpermt2d 576(%rsi), %zmm15, %zmm0
  vmovdqu64 640(%rsi), %zmm4
  vpermt2d 704(%rsi), %zmm15, %zmm4
  vpunpckldq %zmm4, %zmm0, %zmm0
  vpshrdq $31, %zmm0, %zmm2, %zmm2
  vpandq %zmm1, %zmm2, %zmm2
  vmovdqu64 %zmm2, 192(%rdi)
  vpsrlq $15, %zmm0, %zmm2
  vpandq %zmm3, %zmm2, %zmm2
  vmovdqu64 %zmm2, 640(%rdi)
  vmovdqu64 768(%rsi), %zmm2
  vpermt2d 832(%rsi), %zmm15, %zmm2
  vmovdqu64 896(%rsi), %zmm4
  vpermt2d 960(%rsi), %zmm15, %zmm4
  vpunpckldq %zmm4, %zmm2, %zmm2
  vpshrdq $62, %zmm2, %zmm0, %zmm0
  vpandq %zmm3, %zmm0, %zmm0
  vmovdqu64 %zmm0, 384(%rdi)
  vmovdqu64 1024(%rsi), %zmm0
  vpermt2d 1088(%rsi), %zmm15, %zmm0
  vmovdqu64 1152(%rsi), %zmm4
  vpermt2d 1216(%rsi), %zmm15, %zmm4
  vpunpckldq %zmm4, %zmm0, %zmm0
  vpshrdq $45, %zmm0, %zmm2, %zmm2
  vpandq %zmm1, %zmm2, %zmm2
  vmovdqu64 %zmm2, 128(%rdi)
  vmovdqu64 1280(%rsi), %zmm2
  vpermt2d 1344(%rsi), %zmm15, %zmm2
  vmovdqu64 1408(%rsi), %zmm4
  vpermt2d 1472(%rsi), %zmm15, %zmm4
  vpunpckldq %zmm4, %zmm2, %zmm2
  vpshrdq $29, %zmm2, %zmm0, %zmm0
  vpandq %zmm3, %zmm0, %zmm0
  vmovdqu64 %zmm0, 576(%rdi)
  vpsrlq $12, %zmm2, %zmm0
  vpandq %zmm3, %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rdi)
  vmovdqu64 1536(%rsi), %zmm0
  vpermt2d 1600(%rsi), %zmm15, %zmm0
  vmovdqu64 1664(%rsi), %zmm4
  vpermt2d 1728(%rsi), %zmm15, %zmm4
  vpunpckldq %zmm4, %zmm0, %zmm0
  vpshrdq $59, %zmm0, %zmm2, %zmm2
  vpandq %zmm1, %zmm2, %zmm1
  vmovdqu64 %zmm1, 64(%rdi)
  vmovdqu64 1792(%rsi), %zmm1
  vpermt2d 1856(%rsi), %zmm15, %zmm1
  vmovdqu64 1920(%rsi), %zmm2
  vpermt2d 1984(%rsi), %zmm15, %zmm2
  vpunpckldq %zmm2, %zmm1, %zmm1
  vpshrdq $43, %zmm1, %zmm0, %zmm0
  vpandq %zmm3, %zmm0, %zmm0
  vmovdqu64 %zmm0, 512(%rdi)
  vmovdqu64 2048(%rsi), %zmm0
  vpermt2d 2112(%rsi), %zmm15, %zmm0
  vpunpckldq %zmm0, %zmm0, %zmm0
  vpshrdq $26, %zmm0, %zmm1, %zmm0
  vpandq %zmm3, %zmm0, %zmm0
  vmovdqu64 %zmm0, 256(%rdi)
  ret
  .p2align 4
Lu_ifma521wide1:
  vpbroadcastq Lu_constants+384(%rip), %zmm0
  vmovdqu64 512(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm2
  vmovdqu64 512(%rdx), %zmm3
  vpsubq %zmm3, %zmm2, %zmm2
  vmovdqu64 %zmm2, 512(%rdi)
  vpaddq Lu_constants+792(%rip){1to8}, %zmm1, %zmm1
  vpsubq %zmm3, %zmm1, %zmm1
  vmovdqu64 %zmm1, 512(%rbx)
  vmovdqu64 256(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm2
  vmovdqu64 256(%rdx), %zmm3
  vpsubq %zmm3, %zmm2, %zmm2
  vmovdqu64 %zmm2, 256(%rdi)
  vpbroadcastq Lu_constants+312(%rip), %zmm2
  vpaddq %zmm2, %zmm1, %zmm1
  vpsubq %zmm3, %zmm1, %zmm1
  vmovdqu64 %zmm1, 256(%rbx)
  vpbroadcastq Lu_constants+288(%rip), %zmm1
  vmovdqu64 0(%rsi), %zmm3
  vpaddq %zmm3, %zmm1, %zmm4
  vmovdqu64 0(%rdx), %zmm5
  vpsubq %zmm5, %zmm4, %zmm4
  vmovdqu64 %zmm4, 0(%rdi)
  vpaddq Lu_constants+688(%rip){1to8}, %zmm3, %zmm3
  vpsubq %zmm5, %zmm3, %zmm3
  vmovdqu64 %zmm3, 0(%rbx)
  vmovdqu64 448(%rsi), %zmm3
  vpaddq %zmm3, %zmm0, %zmm4
  vmovdqu64 448(%rdx), %zmm5
  vpsubq %zmm5, %zmm4, %zmm4
  vmovdqu64 %zmm4, 448(%rdi)
  vpaddq Lu_constants+1816(%rip){1to8}, %zmm3, %zmm3
  vpsubq %zmm5, %zmm3, %zmm3
  vmovdqu64 %zmm3, 448(%rbx)
  vmovdqu64 192(%rsi), %zmm3
  vpaddq %zmm3, %zmm1, %zmm4
  vmovdqu64 192(%rdx), %zmm5
  vpsubq %zmm5, %zmm4, %zmm4
  vmovdqu64 %zmm4, 192(%rdi)
  vpaddq Lu_constants+880(%rip){1to8}, %zmm3, %zmm3
  vpsubq %zmm5, %zmm3, %zmm3
  vmovdqu64 %zmm3, 192(%rbx)
  vmovdqu64 640(%rsi), %zmm3
  vpaddq %zmm3, %zmm0, %zmm4
  vmovdqu64 640(%rdx), %zmm5
  vpsubq %zmm5, %zmm4, %zmm4
  vmovdqu64 %zmm4, 640(%rdi)
  vpaddq Lu_constants+1824(%rip){1to8}, %zmm3, %zmm3
  vpsubq %zmm5, %zmm3, %zmm3
  vmovdqu64 %zmm3, 640(%rbx)
  vmovdqu64 384(%rsi), %zmm3
  vpaddq %zmm3, %zmm0, %zmm4
  vmovdqu64 384(%rdx), %zmm5
  vpsubq %zmm5, %zmm4, %zmm4
  vmovdqu64 %zmm4, 384(%rdi)
  vpaddq %zmm3, %zmm2, %zmm2
  vpsubq %zmm5, %zmm2, %zmm2
  vmovdqu64 %zmm2, 384(%rbx)
  vmovdqu64 128(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm3
  vmovdqu64 128(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 128(%rdi)
  vpaddq Lu_constants+264(%rip){1to8}, %zmm2, %zmm2
  vpsubq %zmm4, %zmm2, %zmm2
  vmovdqu64 %zmm2, 128(%rbx)
  vmovdqu64 576(%rsi), %zmm2
  vpaddq %zmm2, %zmm0, %zmm3
  vmovdqu64 576(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 576(%rdi)
  vpaddq Lu_constants+648(%rip){1to8}, %zmm2, %zmm2
  vpsubq %zmm4, %zmm2, %zmm2
  vmovdqu64 %zmm2, 576(%rbx)
  vmovdqu64 320(%rsi), %zmm2
  vpaddq %zmm2, %zmm0, %zmm0
  vmovdqu64 320(%rdx), %zmm3
  vpsubq %zmm3, %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rdi)
  vpaddq Lu_constants+464(%rip){1to8}, %zmm2, %zmm0
  vpsubq %zmm3, %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rbx)
  vmovdqu64 64(%rsi), %zmm0
  vpaddq %zmm0, %zmm1, %zmm1
  vmovdqu64 64(%rdx), %zmm2
  vpsubq %zmm2, %zmm1, %zmm1
  vmovdqu64 %zmm1, 64(%rdi)
  vpaddq Lu_constants+1832(%rip){1to8}, %zmm0, %zmm0
  vpsubq %zmm2, %zmm0, %zmm0
  vmovdqu64 %zmm0, 64(%rbx)
  ret
  .p2align 4
Lu_ifma521wide2:
  vpbroadcastq Lu_constants+792(%rip), %zmm0
  vmovdqu64 512(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vmovdqu64 512(%rdx), %zmm2
  vpsubq %zmm2, %zmm0, %zmm0
  vmovdqu64 %zmm0, 512(%rdi)
  vpaddq %zmm1, %zmm2, %zmm0
  vmovdqu64 %zmm0, 512(%rbx)
  vpbroadcastq Lu_constants+312(%rip), %zmm0
  vmovdqu64 256(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm2
  vmovdqu64 256(%rdx), %zmm3
  vpsubq %zmm3, %zmm2, %zmm2
  vmovdqu64 %zmm2, 256(%rdi)
  vpaddq %zmm1, %zmm3, %zmm1
  vmovdqu64 %zmm1, 256(%rbx)
  vpbroadcastq Lu_constants+688(%rip), %zmm1
  vmovdqu64 0(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm1
  vmovdqu64 0(%rdx), %zmm3
  vpsubq %zmm3, %zmm1, %zmm1
  vmovdqu64 %zmm1, 0(%rdi)
  vpaddq %zmm2, %zmm3, %zmm1
  vmovdqu64 %zmm1, 0(%rbx)
  vpbroadcastq Lu_constants+1816(%rip), %zmm1
  vmovdqu64 448(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm1
  vmovdqu64 448(%rdx), %zmm3
  vpsubq %zmm3, %zmm1, %zmm1
  vmovdqu64 %zmm1, 448(%rdi)
  vpaddq %zmm2, %zmm3, %zmm1
  vmovdqu64 %zmm1, 448(%rbx)
  vpbroadcastq Lu_constants+880(%rip), %zmm1
  vmovdqu64 192(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm1
  vmovdqu64 192(%rdx), %zmm3
  vpsubq %zmm3, %zmm1, %zmm1
  vmovdqu64 %zmm1, 192(%rdi)
  vpaddq %zmm2, %zmm3, %zmm1
  vmovdqu64 %zmm1, 192(%rbx)
  vpbroadcastq Lu_constants+1824(%rip), %zmm1
  vmovdqu64 640(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm1
  vmovdqu64 640(%rdx), %zmm3
  vpsubq %zmm3, %zmm1, %zmm1
  vmovdqu64 %zmm1, 640(%rdi)
  vpaddq %zmm2, %zmm3, %zmm1
  vmovdqu64 %zmm1, 640(%rbx)
  vmovdqu64 384(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vmovdqu64 384(%rdx), %zmm2
  vpsubq %zmm2, %zmm0, %zmm0
  vmovdqu64 %zmm0, 384(%rdi)
  vpaddq %zmm1, %zmm2, %zmm0
  vmovdqu64 %zmm0, 384(%rbx)
  vpbroadcastq Lu_constants+264(%rip), %zmm0
  vmovdqu64 128(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vmovdqu64 128(%rdx), %zmm2
  vpsubq %zmm2, %zmm0, %zmm0
  vmovdqu64 %zmm0, 128(%rdi)
  vpaddq %zmm1, %zmm2, %zmm0
  vmovdqu64 %zmm0, 128(%rbx)
  vpbroadcastq Lu_constants+648(%rip), %zmm0
  vmovdqu64 576(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vmovdqu64 576(%rdx), %zmm2
  vpsubq %zmm2, %zmm0, %zmm0
  vmovdqu64 %zmm0, 576(%rdi)
  vpaddq %zmm1, %zmm2, %zmm0
  vmovdqu64 %zmm0, 576(%rbx)
  vpbroadcastq Lu_constants+464(%rip), %zmm0
  vmovdqu64 320(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vmovdqu64 320(%rdx), %zmm2
  vpsubq %zmm2, %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rdi)
  vpaddq %zmm1, %zmm2, %zmm0
  vmovdqu64 %zmm0, 320(%rbx)
  vpbroadcastq Lu_constants+1832(%rip), %zmm0
  vmovdqu64 64(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vmovdqu64 64(%rdx), %zmm2
  vpsubq %zmm2, %zmm0, %zmm0
  vmovdqu64 %zmm0, 64(%rdi)
  vpaddq %zmm1, %zmm2, %zmm0
  vmovdqu64 %zmm0, 64(%rbx)
  ret
  .p2align 4
Lu_ifma521wide3:
  vpxorq %xmm16, %xmm16, %xmm16
  vmovdqu64 512(%rsi), %zmm17
  vmovdqu64 0(%rsi), %zmm18
  vpxorq %xmm19, %xmm19, %xmm19
  vmovdqu64 448(%rsi), %zmm20
  vmovdqu64 640(%rsi), %zmm21
  vmovdqu64 0(%rdx), %zmm22
  vmovdqu64 256(%rdx), %zmm23
  vpaddq %zmm21, %zmm21, %zmm24
  vpxorq %xmm25, %xmm25, %xmm25
  vpaddq %zmm17, %zmm17, %zmm26
  vpaddq %zmm18, %zmm26, %zmm27
  vpaddq %zmm20, %zmm20, %zmm28
  vpaddq %zmm28, %zmm24, %zmm29
  vmovdqu64 320(%rdx), %zmm30
  vpmadd52huq %zmm30, %zmm27, %zmm19
  vmovdqu64 640(%rdx), %zmm31
  vpsubq %zmm31, %zmm23, %zmm31
  vpmadd52huq %zmm31, %zmm27, %zmm25
  vpbroadcastq 0(%rax), %zmm0
  vmovdqu64 %zmm26, 2560(%r14)
  vmovdqu64 64(%rsi), %zmm26
  vmovdqu64 128(%rsi), %zmm1
  vmovdqu64 384(%rsi), %zmm2
  vmovdqu64 192(%rdx), %zmm3
  vpbroadcastq 32(%rax), %zmm4
  vpbroadcastq 64(%rax), %zmm5
  vpaddq %zmm26, %zmm20, %zmm20
  vmovdqu64 576(%rdx), %zmm6
  vmovdqu64 64(%rdx), %zmm7
  vpbroadcastq 160(%rax), %zmm8
  vpmadd52luq %zmm31, %zmm29, %zmm0
  vpsubq %zmm23, %zmm7, %zmm23
  vpbroadcastq 96(%rax), %zmm9
  vpsubq %zmm3, %zmm22, %zmm10
  vpbroadcastq 224(%rax), %zmm11
  vpbroadcastq 128(%rax), %zmm12
  vpmadd52huq %zmm10, %zmm20, %zmm8
  vpaddq %zmm1, %zmm17, %zmm17
  vpaddq %zmm2, %zmm18, %zmm13
  vpmadd52luq %zmm31, %zmm27, %zmm4
  vpmadd52huq %zmm31, %zmm29, %zmm16
  vpsubq %zmm6, %zmm3, %zmm3
  vpmadd52luq %zmm10, %zmm13, %zmm9
  vpmadd52luq %zmm23, %zmm13, %zmm12
  vmovdqu64 %zmm28, 2752(%r14)
  vpmadd52huq %zmm3, %zmm27, %zmm16
  vpxorq %xmm28, %xmm28, %xmm28
  vpmadd52huq %zmm30, %zmm29, %zmm25
  vmovdqu64 576(%rsi), %zmm6
  vpmadd52luq %zmm10, %zmm20, %zmm12
  vpmadd52huq %zmm10, %zmm17, %zmm11
  vpaddq %zmm2, %zmm2, %zmm2
  vpmadd52luq %zmm30, %zmm29, %zmm4
  vpmadd52huq %zmm10, %zmm13, %zmm28
  vpaddq %zmm6, %zmm6, %zmm29
  vpbroadcastq 192(%rax), %zmm14
  vmovdqu64 %zmm17, 2496(%r14)
  vmovdqu64 512(%rdx), %zmm15
  vmovdqu64 %zmm2, 2880(%r14)
  vpmadd52luq %zmm30, %zmm27, %zmm5
  vmovdqu64 %zmm13, 2688(%r14)
  vpmadd52luq %zmm10, %zmm17, %zmm14
  vpmadd52luq %zmm23, %zmm20, %zmm14
  vpaddq %zmm2, %zmm29, %zmm17
  vpmadd52huq %zmm30, %zmm17, %zmm16
  vpmadd52huq %zmm23, %zmm20, %zmm11
  vpaddq %zmm24, %zmm1, %zmm2
  vpmadd52huq %zmm3, %zmm2, %zmm19
  vmovdqa64 %zmm16, %zmm10
  vpmadd52luq %zmm30, %zmm17, %zmm0
  vpmadd52huq %zmm23, %zmm13, %zmm8
  vmovdqu64 384(%rdx), %zmm17
  vpmadd52luq %zmm3, %zmm2, %zmm5
  vmovdqu64 %zmm20, 2432(%r14)
  vpmadd52luq %zmm3, %zmm27, %zmm0
  vmovdqu64 %zmm2, 3008(%r14)
  vpaddq %zmm26, %zmm29, %zmm20
  vpmadd52huq %zmm3, %zmm20, %zmm25
  vpmadd52luq %zmm3, %zmm20, %zmm4
  vmovdqu64 %zmm20, 2624(%r14)
  vpsubq %zmm17, %zmm22, %zmm17
  vpmadd52luq %zmm31, %zmm20, %zmm5
  vpmadd52huq %zmm31, %zmm20, %zmm19
  vmovdqu64 448(%rdx), %zmm20
  vpsubq %zmm20, %zmm7, %zmm22
  vpsubq %zmm31, %zmm22, %zmm27
  vmovdqu64 128(%rdx), %zmm31
  vpsubq %zmm15, %zmm31, %zmm2
  vpsubq %zmm30, %zmm2, %zmm7
  vpsubq %zmm30, %zmm31, %zmm30
  vpmadd52huq %zmm30, %zmm13, %zmm11
  vpmadd52huq %zmm27, %zmm24, %zmm10
  vpmadd52luq %zmm30, %zmm13, %zmm14
  vmovdqu64 320(%rsi), %zmm31
  vpaddq %zmm31, %zmm24, %zmm31
  vmovdqu64 256(%rsi), %zmm13
  vpsubq %zmm3, %zmm17, %zmm3
  vpmadd52huq %zmm23, %zmm31, %zmm28
  vpmadd52luq %zmm23, %zmm31, %zmm9
  vpmadd52luq %zmm30, %zmm31, %zmm12
  vmovdqa64 %zmm25, %zmm23
  vpmadd52huq %zmm3, %zmm18, %zmm10
  vpmadd52huq %zmm3, %zmm26, %zmm23
  vmovdqu64 %zmm31, 2816(%r14)
  vpmadd52huq %zmm30, %zmm31, %zmm8
  vpaddq %zmm13, %zmm29, %zmm31
  vpmadd52huq %zmm30, %zmm31, %zmm28
  vmovdqu64 %zmm31, 2944(%r14)
  vpmadd52luq %zmm30, %zmm31, %zmm9
  vpmadd52huq %zmm7, %zmm29, %zmm10
  vmovdqa64 %zmm0, %zmm30
  vpaddq %zmm13, %zmm21, %zmm21
  vmovdqa64 %zmm19, %zmm31
  vpmadd52huq %zmm7, %zmm18, %zmm31
  vpmadd52huq %zmm7, %zmm24, %zmm23
  vpmadd52luq %zmm7, %zmm29, %zmm30
  vmovdqa64 %zmm4, %zmm29
  vpsubq %zmm10, %zmm28, %zmm28
  vpaddq %zmm26, %zmm13, %zmm13
  vpmadd52huq %zmm3, %zmm1, %zmm31
  vmovdqu64 %zmm28, 3072(%r14)
  vpmadd52luq %zmm7, %zmm24, %zmm29
  vpmadd52luq %zmm3, %zmm18, %zmm30
  vmovdqa64 %zmm5, %zmm28
  vpmadd52luq %zmm7, %zmm18, %zmm28
  vpmadd52luq %zmm27, %zmm18, %zmm29
  vmovdqu64 %zmm21, 3392(%r14)
  vpmadd52luq %zmm3, %zmm26, %zmm29
  vpmadd52huq %zmm27, %zmm18, %zmm23
  vpmadd52huq %zmm27, %zmm26, %zmm31
  vpsubq %zmm31, %zmm11, %zmm7
  vpmadd52huq %zmm22, %zmm13, %zmm19
  vpmadd52luq %zmm27, %zmm26, %zmm28
  vmovdqu64 192(%rsi), %zmm11
  vpmadd52luq %zmm27, %zmm24, %zmm30
  vpaddq %zmm11, %zmm6, %zmm24
  vmovdqu64 640(%rdx), %zmm27
  vpmadd52luq %zmm22, %zmm13, %zmm5
  vpmadd52luq %zmm3, %zmm1, %zmm28
  vmovdqu64 384(%rdx), %zmm3
  vpsubq %zmm30, %zmm9, %zmm6
  vmovdqu64 %zmm6, 3136(%r14)
  vpmadd52luq %zmm17, %zmm13, %zmm4
  vpaddq %zmm18, %zmm11, %zmm6
  vpsubq %zmm29, %zmm12, %zmm9
  vmovdqu64 %zmm9, 3328(%r14)
  vpaddq %zmm21, %zmm21, %zmm21
  vpmadd52huq %zmm22, %zmm6, %zmm25
  vpmadd52luq %zmm15, %zmm21, %zmm29
  vpaddq 2752(%r14), %zmm1, %zmm9
  vpmadd52huq %zmm17, %zmm13, %zmm25
  vpaddq 2560(%r14), %zmm11, %zmm11
  vmovdqu64 %zmm24, 3200(%r14)
  vpsubq %zmm23, %zmm8, %zmm8
  vpmadd52luq %zmm22, %zmm6, %zmm4
  vmovdqu64 320(%rsi), %zmm12
  vpaddq %zmm1, %zmm12, %zmm1
  vpaddq %zmm12, %zmm12, %zmm12
  vpaddq %zmm12, %zmm18, %zmm18
  vpmadd52luq %zmm2, %zmm6, %zmm5
  vpsubq %zmm28, %zmm14, %zmm12
  vpaddq %zmm24, %zmm24, %zmm24
  vpmadd52luq %zmm15, %zmm24, %zmm30
  vpmadd52huq %zmm15, %zmm21, %zmm23
  vmovdqu64 %zmm8, 3264(%r14)
  vmovdqu64 576(%rdx), %zmm8
  vpsubq %zmm8, %zmm3, %zmm13
  vpmadd52huq %zmm13, %zmm9, %zmm31
  vpmadd52huq %zmm15, %zmm24, %zmm10
  vpmadd52huq %zmm13, %zmm18, %zmm10
  vpaddq 2880(%r14), %zmm26, %zmm26
  vpmadd52huq %zmm17, %zmm1, %zmm19
  vpmadd52huq %zmm13, %zmm26, %zmm23
  vpmadd52luq %zmm13, %zmm18, %zmm30
  vpmadd52luq %zmm13, %zmm26, %zmm29
  vpmadd52huq %zmm2, %zmm6, %zmm19
  vpmadd52luq %zmm17, %zmm1, %zmm5
  vpmadd52huq %zmm15, %zmm18, %zmm31
  vpmadd52luq %zmm17, %zmm6, %zmm0
  vpsubq %zmm27, %zmm20, %zmm1
  vpmadd52huq %zmm1, %zmm26, %zmm31
  vmovdqu64 2944(%r14), %zmm14
  vpsubq %zmm31, %zmm19, %zmm19
  vpmadd52luq %zmm13, %zmm9, %zmm28
  vpmadd52luq %zmm15, %zmm18, %zmm28
  vpmadd52luq %zmm1, %zmm26, %zmm28
  vpmadd52huq %zmm1, %zmm18, %zmm23
  vpmadd52huq %zmm17, %zmm6, %zmm16
  vpsubq %zmm28, %zmm5, %zmm17
  vmovdqu64 3008(%r14), %zmm5
  vpmadd52huq %zmm1, %zmm21, %zmm10
  vpaddq %zmm24, %zmm26, %zmm24
  vpaddq %zmm18, %zmm11, %zmm6
  vpbroadcastq 288(%rax), %zmm13
  vpmadd52huq %zmm15, %zmm6, %zmm19
  vpmadd52huq %zmm22, %zmm5, %zmm16
  vpmadd52luq %zmm1, %zmm18, %zmm29
  vpmadd52luq %zmm5, %zmm22, %zmm0
  vpmadd52huq %zmm2, %zmm5, %zmm25
  vmovdqu64 2624(%r14), %zmm22
  vpmadd52luq %zmm2, %zmm5, %zmm4
  vpmadd52huq %zmm2, %zmm22, %zmm16
  vpaddq %zmm14, %zmm26, %zmm26
  vpmadd52luq %zmm15, %zmm6, %zmm17
  vpsubq %zmm10, %zmm16, %zmm5
  vpmadd52luq %zmm1, %zmm21, %zmm30
  vpmadd52luq %zmm20, %zmm26, %zmm17
  vmovdqu64 2816(%r14), %zmm1
  vmovdqu64 %zmm31, 2816(%r14)
  vmovdqa64 %zmm29, %zmm31
  vpmadd52luq %zmm22, %zmm2, %zmm0
  vpsubq %zmm23, %zmm25, %zmm22
  vpaddq %zmm1, %zmm9, %zmm2
  vpmadd52luq %zmm3, %zmm2, %zmm17
  vmovdqu64 %zmm17, 2560(%r14)
  vpaddq %zmm21, %zmm9, %zmm17
  vpbroadcastq 352(%rax), %zmm21
  vpmadd52huq %zmm3, %zmm2, %zmm19
  vpmadd52huq %zmm20, %zmm26, %zmm19
  vpmadd52luq %zmm8, %zmm24, %zmm31
  vmovdqu64 320(%rdx), %zmm9
  vpmadd52huq %zmm15, %zmm17, %zmm22
  vpmadd52huq %zmm20, %zmm6, %zmm22
  vmovdqa64 %zmm23, %zmm23
  vpsubq %zmm16, %zmm13, %zmm16
  vmovdqu64 2496(%r14), %zmm13
  vpsubq %zmm25, %zmm21, %zmm21
  vmovdqu64 192(%rdx), %zmm25
  vpaddq %zmm1, %zmm13, %zmm1
  vpaddq %zmm13, %zmm13, %zmm13
  vmovdqa64 %zmm10, %zmm10
  vpaddq %zmm13, %zmm18, %zmm18
  vpmadd52huq %zmm8, %zmm24, %zmm23
  vpmadd52luq %zmm27, %zmm18, %zmm31
  vpbroadcastq 320(%rax), %zmm13
  vpmadd52huq %zmm8, %zmm18, %zmm10
  vpsubq %zmm4, %zmm13, %zmm13
  vpsllq $5, %zmm19, %zmm19
  vpaddq %zmm19, %zmm31, %zmm19
  vmovdqu64 %zmm19, 2944(%r14)
  vpmadd52huq %zmm27, %zmm18, %zmm23
  vpsllq $4, %zmm23, %zmm19
  vpsubq %zmm29, %zmm4, %zmm23
  vmovdqu64 2688(%r14), %zmm29
  vpaddq %zmm29, %zmm11, %zmm31
  vpmadd52luq %zmm3, %zmm26, %zmm23
  vpmadd52huq %zmm25, %zmm1, %zmm7
  vpmadd52huq %zmm9, %zmm31, %zmm7
  vpmadd52luq %zmm25, %zmm1, %zmm12
  vpmadd52luq %zmm9, %zmm31, %zmm12
  vmovdqu64 256(%rdx), %zmm4
  vmovdqu64 2432(%r14), %zmm11
  vpaddq %zmm11, %zmm14, %zmm14
  vpmadd52huq %zmm3, %zmm6, %zmm5
  vpmadd52huq %zmm4, %zmm14, %zmm7
  vpmadd52huq %zmm3, %zmm26, %zmm22
  vpmadd52luq %zmm15, %zmm17, %zmm23
  vpsllq $5, %zmm7, %zmm7
  vpmadd52luq %zmm4, %zmm14, %zmm12
  vpaddq %zmm19, %zmm12, %zmm19
  vmovdqa64 %zmm30, %zmm12
  vpmadd52luq %zmm8, %zmm18, %zmm12
  vpaddq 3392(%r14), %zmm11, %zmm18
  vpaddq %zmm18, %zmm18, %zmm11
  vpmadd52huq %zmm27, %zmm11, %zmm10
  vpmadd52luq %zmm27, %zmm11, %zmm12
  vpsllq $5, %zmm22, %zmm22
  vpmadd52luq %zmm20, %zmm6, %zmm23
  vpaddq 3200(%r14), %zmm29, %zmm29
  vpaddq %zmm7, %zmm23, %zmm23
  vpbroadcastq 256(%rax), %zmm7
  vmovdqu64 3328(%r14), %zmm11
  vpaddq %zmm22, %zmm12, %zmm22
  vpsubq %zmm0, %zmm7, %zmm7
  vpsubq %zmm11, %zmm13, %zmm12
  vpsubq %zmm30, %zmm0, %zmm30
  vpmadd52luq %zmm9, %zmm2, %zmm11
  vpmadd52luq %zmm3, %zmm6, %zmm30
  vmovdqu64 3072(%r14), %zmm0
  vmovdqu64 2816(%r14), %zmm3
  vpmadd52luq %zmm4, %zmm31, %zmm11
  vmovdqu64 0(%rdx), %zmm6
  vpsubq %zmm0, %zmm16, %zmm16
  vpmadd52huq %zmm6, %zmm29, %zmm16
  vpmadd52huq %zmm15, %zmm24, %zmm5
  vpmadd52luq %zmm25, %zmm14, %zmm11
  vpmadd52luq %zmm15, %zmm24, %zmm30
  vpmadd52luq %zmm20, %zmm17, %zmm30
  vpmadd52huq %zmm20, %zmm17, %zmm5
  vmovdqu64 3264(%r14), %zmm20
  vpsubq %zmm20, %zmm21, %zmm21
  vpmadd52huq %zmm4, %zmm31, %zmm20
  vpmadd52huq %zmm9, %zmm2, %zmm20
  vpmadd52huq %zmm25, %zmm14, %zmm20
  vmovdqu64 64(%rdx), %zmm13
  vpsllq $5, %zmm20, %zmm20
  vpaddq %zmm20, %zmm30, %zmm20
  vmovdqu64 3136(%r14), %zmm30
  vmovdqu64 128(%rdx), %zmm15
  vpsubq %zmm30, %zmm7, %zmm7
  vpsllq $4, %zmm10, %zmm10
  vpmadd52luq %zmm15, %zmm1, %zmm12
  vpmadd52huq %zmm9, %zmm26, %zmm0
  vpmadd52huq %zmm13, %zmm1, %zmm16
  vpmadd52luq %zmm8, %zmm17, %zmm28
  vpmadd52huq %zmm15, %zmm14, %zmm16
  vpmadd52luq %zmm4, %zmm2, %zmm30
  vpmadd52huq %zmm8, %zmm17, %zmm3
  vpmadd52luq %zmm27, %zmm24, %zmm28
  vpmadd52huq %zmm25, %zmm31, %zmm0
  vpsrlq $48, %zmm22, %zmm17
  vpmadd52luq %zmm6, %zmm18, %zmm12
  vpmadd52luq %zmm15, %zmm14, %zmm7
  vpsllq $5, %zmm16, %zmm16
  vmovdqu64 2944(%r14), %zmm8
  vpsrlq $47, %zmm23, %zmm14
  vpmadd52luq %zmm6, %zmm29, %zmm7
  vpmadd52luq %zmm13, %zmm1, %zmm7
  vpmadd52huq %zmm27, %zmm24, %zmm3
  vpbroadcastq Lu_constants+384(%rip), %zmm24
  vpaddq %zmm10, %zmm11, %zmm27
  vpsllq $4, %zmm3, %zmm3
  vpbroadcastq Lu_constants+288(%rip), %zmm10
  vpternlogq $234, 448(%rax){1to8}, %zmm10, %zmm22
  vpaddq 2560(%r14), %zmm16, %zmm16
  vpaddq %zmm14, %zmm22, %zmm22
  vpternlogq $234, 416(%rax){1to8}, %zmm24, %zmm23
  vpaddq %zmm3, %zmm7, %zmm3
  vpsrlq $47, %zmm3, %zmm7
  vpmadd52huq %zmm13, %zmm29, %zmm21
  vpsrlq $47, %zmm16, %zmm11
  vpmadd52luq %zmm25, %zmm31, %zmm30
  vpsrlq $47, %zmm27, %zmm25
  vpternlogq $234, 480(%rax){1to8}, %zmm24, %zmm27
  vpaddq %zmm17, %zmm27, %zmm17
  vpsrlq $47, %zmm19, %zmm27
  vpternlogq $234, 384(%rax){1to8}, %zmm24, %zmm19
  vpsrlq $48, %zmm8, %zmm31
  vpmadd52luq %zmm13, %zmm29, %zmm12
  vpsrlq $48, %zmm20, %zmm29
  vpaddq %zmm27, %zmm23, %zmm23
  vpaddq %zmm31, %zmm19, %zmm19
  vmovdqu64 %zmm19, 512(%rdi)
  vpternlogq $234, 672(%rax){1to8}, %zmm24, %zmm16
  vpaddq %zmm7, %zmm16, %zmm16
  vmovdqu64 %zmm16, 320(%rdi)
  vmovdqu64 %zmm23, 256(%rdi)
  vpmadd52huq %zmm4, %zmm2, %zmm0
  vpmadd52huq %zmm15, %zmm1, %zmm21
  vpternlogq $234, 640(%rax){1to8}, %zmm24, %zmm3
  vpternlogq $234, 704(%rax){1to8}, %zmm10, %zmm8
  vpternlogq $234, 512(%rax){1to8}, %zmm10, %zmm20
  vpaddq %zmm25, %zmm20, %zmm16
  vmovdqu64 %zmm16, 192(%rdi)
  vpaddq %zmm11, %zmm8, %zmm16
  vmovdqu64 %zmm17, 448(%rdi)
  vmovdqu64 %zmm16, 64(%rdi)
  vpsllq $4, %zmm5, %zmm16
  vpmadd52luq %zmm9, %zmm26, %zmm30
  vpmadd52huq %zmm6, %zmm18, %zmm21
  vpaddq %zmm16, %zmm12, %zmm16
  vpsrlq $47, %zmm16, %zmm17
  vpternlogq $234, 544(%rax){1to8}, %zmm24, %zmm16
  vpaddq %zmm29, %zmm16, %zmm16
  vmovdqu64 %zmm16, 640(%rdi)
  vpsllq $5, %zmm21, %zmm16
  vpaddq %zmm16, %zmm30, %zmm16
  vpsrlq $47, %zmm16, %zmm18
  vpternlogq $234, 576(%rax){1to8}, %zmm24, %zmm16
  vmovdqu64 %zmm22, 0(%rdi)
  vpaddq %zmm17, %zmm16, %zmm16
  vmovdqu64 %zmm16, 384(%rdi)
  vpsllq $5, %zmm0, %zmm16
  vpaddq %zmm16, %zmm28, %zmm16
  vpsrlq $48, %zmm16, %zmm17
  vpternlogq $234, 608(%rax){1to8}, %zmm10, %zmm16
  vpaddq %zmm18, %zmm16, %zmm16
  vmovdqu64 %zmm16, 128(%rdi)
  vpaddq %zmm17, %zmm3, %zmm16
  vmovdqu64 %zmm16, 576(%rdi)
  ret
  .p2align 4
Lu_ifma521wide4:
  vpbroadcastq Lu_constants+384(%rip), %zmm0
  vmovdqu64 512(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm2
  vmovdqu64 512(%rdx), %zmm3
  vpsubq %zmm3, %zmm2, %zmm2
  vmovdqu64 %zmm2, 512(%rdi)
  vpaddq %zmm1, %zmm3, %zmm1
  vmovdqu64 %zmm1, 512(%rbx)
  vmovdqu64 256(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm2
  vmovdqu64 256(%rdx), %zmm3
  vpsubq %zmm3, %zmm2, %zmm2
  vmovdqu64 %zmm2, 256(%rdi)
  vpaddq %zmm1, %zmm3, %zmm1
  vmovdqu64 %zmm1, 256(%rbx)
  vpbroadcastq Lu_constants+288(%rip), %zmm1
  vmovdqu64 0(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm3
  vmovdqu64 0(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 0(%rdi)
  vpaddq %zmm2, %zmm4, %zmm2
  vmovdqu64 %zmm2, 0(%rbx)
  vmovdqu64 448(%rsi), %zmm2
  vpaddq %zmm2, %zmm0, %zmm3
  vmovdqu64 448(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 448(%rdi)
  vpaddq %zmm2, %zmm4, %zmm2
  vmovdqu64 %zmm2, 448(%rbx)
  vmovdqu64 192(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm3
  vmovdqu64 192(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 192(%rdi)
  vpaddq %zmm2, %zmm4, %zmm2
  vmovdqu64 %zmm2, 192(%rbx)
  vmovdqu64 640(%rsi), %zmm2
  vpaddq %zmm2, %zmm0, %zmm3
  vmovdqu64 640(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 640(%rdi)
  vpaddq %zmm2, %zmm4, %zmm2
  vmovdqu64 %zmm2, 640(%rbx)
  vmovdqu64 384(%rsi), %zmm2
  vpaddq %zmm2, %zmm0, %zmm3
  vmovdqu64 384(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 384(%rdi)
  vpaddq %zmm2, %zmm4, %zmm2
  vmovdqu64 %zmm2, 384(%rbx)
  vmovdqu64 128(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm3
  vmovdqu64 128(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 128(%rdi)
  vpaddq %zmm2, %zmm4, %zmm2
  vmovdqu64 %zmm2, 128(%rbx)
  vmovdqu64 576(%rsi), %zmm2
  vpaddq %zmm2, %zmm0, %zmm3
  vmovdqu64 576(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 576(%rdi)
  vpaddq %zmm2, %zmm4, %zmm2
  vmovdqu64 %zmm2, 576(%rbx)
  vmovdqu64 320(%rsi), %zmm2
  vpaddq %zmm2, %zmm0, %zmm0
  vmovdqu64 320(%rdx), %zmm3
  vpsubq %zmm3, %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rdi)
  vpaddq %zmm2, %zmm3, %zmm0
  vmovdqu64 %zmm0, 320(%rbx)
  vmovdqu64 64(%rsi), %zmm0
  vpaddq %zmm0, %zmm1, %zmm1
  vmovdqu64 64(%rdx), %zmm2
  vpsubq %zmm2, %zmm1, %zmm1
  vmovdqu64 %zmm1, 64(%rdi)
  vpaddq %zmm0, %zmm2, %zmm0
  vmovdqu64 %zmm0, 64(%rbx)
  ret
  .p2align 4
Lu_ifma521wide5:
  vmovdqu64 0(%rdx), %zmm15
  vmovdqu64 0(%rsi), %zmm0
  vpermt2d 64(%rsi), %zmm15, %zmm0
  vmovdqu64 128(%rsi), %zmm1
  vpermt2d 192(%rsi), %zmm15, %zmm1
  vpunpckldq %zmm1, %zmm0, %zmm0
  vmovdqu64 0(%rcx), %zmm1
  vpbroadcastq Lu_constants+288(%rip), %zmm2
  vmovdqa64 %zmm0, %zmm3
  vpternlogq $40, %zmm2, %zmm1, %zmm3
  vmovdqu64 %zmm3, 0(%rdi)
  vmovdqu64 256(%rsi), %zmm3
  vpermt2d 320(%rsi), %zmm15, %zmm3
  vmovdqu64 384(%rsi), %zmm4
  vpermt2d 448(%rsi), %zmm15, %zmm4
  vpunpckldq %zmm4, %zmm3, %zmm3
  vpshrdq $48, %zmm3, %zmm0, %zmm0
  vpbroadcastq Lu_constants+384(%rip), %zmm4
  vpternlogq $40, %zmm4, %zmm1, %zmm0
  vmovdqu64 %zmm0, 448(%rdi)
  vmovdqu64 512(%rsi), %zmm0
  vpermt2d 576(%rsi), %zmm15, %zmm0
  vmovdqu64 640(%rsi), %zmm5
  vpermt2d 704(%rsi), %zmm15, %zmm5
  vpunpckldq %zmm5, %zmm0, %zmm0
  vpshrdq $31, %zmm0, %zmm3, %zmm3
  vpternlogq $40, %zmm2, %zmm1, %zmm3
  vmovdqu64 %zmm3, 192(%rdi)
  vpsrlq $15, %zmm0, %zmm3
  vpternlogq $40, %zmm4, %zmm1, %zmm3
  vmovdqu64 %zmm3, 640(%rdi)
  vmovdqu64 768(%rsi), %zmm3
  vpermt2d 832(%rsi), %zmm15, %zmm3
  vmovdqu64 896(%rsi), %zmm5
  vpermt2d 960(%rsi), %zmm15, %zmm5
  vpunpckldq %zmm5, %zmm3, %zmm3
  vpshrdq $62, %zmm3, %zmm0, %zmm0
  vpternlogq $40, %zmm4, %zmm1, %zmm0
  vmovdqu64 %zmm0, 384(%rdi)
  vmovdqu64 1024(%rsi), %zmm0
  vpermt2d 1088(%rsi), %zmm15, %zmm0
  vmovdqu64 1152(%rsi), %zmm5
  vpermt2d 1216(%rsi), %zmm15, %zmm5
  vpunpckldq %zmm5, %zmm0, %zmm0
  vpshrdq $45, %zmm0, %zmm3, %zmm3
  vpternlogq $40, %zmm2, %zmm1, %zmm3
  vmovdqu64 %zmm3, 128(%rdi)
  vmovdqu64 1280(%rsi), %zmm3
  vpermt2d 1344(%rsi), %zmm15, %zmm3
  vmovdqu64 1408(%rsi), %zmm5
  vpermt2d 1472(%rsi), %zmm15, %zmm5
  vpunpckldq %zmm5, %zmm3, %zmm3
  vpshrdq $29, %zmm3, %zmm0, %zmm0
  vpternlogq $40, %zmm4, %zmm1, %zmm0
  vmovdqu64 %zmm0, 576(%rdi)
  vpsrlq $12, %zmm3, %zmm0
  vpternlogq $40, %zmm4, %zmm1, %zmm0
  vmovdqu64 %zmm0, 320(%rdi)
  vmovdqu64 1536(%rsi), %zmm0
  vpermt2d 1600(%rsi), %zmm15, %zmm0
  vmovdqu64 1664(%rsi), %zmm5
  vpermt2d 1728(%rsi), %zmm15, %zmm5
  vpunpckldq %zmm5, %zmm0, %zmm0
  vpshrdq $59, %zmm0, %zmm3, %zmm3
  vpternlogq $40, %zmm2, %zmm1, %zmm3
  vmovdqu64 %zmm3, 64(%rdi)
  vmovdqu64 1792(%rsi), %zmm2
  vpermt2d 1856(%rsi), %zmm15, %zmm2
  vmovdqu64 1920(%rsi), %zmm3
  vpermt2d 1984(%rsi), %zmm15, %zmm3
  vpunpckldq %zmm3, %zmm2, %zmm2
  vpshrdq $43, %zmm2, %zmm0, %zmm0
  vpternlogq $40, %zmm4, %zmm1, %zmm0
  vmovdqu64 %zmm0, 512(%rdi)
  vmovdqu64 2048(%rsi), %zmm0
  vpermt2d 2112(%rsi), %zmm15, %zmm0
  vpunpckldq %zmm0, %zmm0, %zmm0
  vpshrdq $26, %zmm0, %zmm2, %zmm0
  vpternlogq $40, %zmm4, %zmm1, %zmm0
  vmovdqu64 %zmm0, 256(%rdi)
  ret
  .p2align 4
Lu_ifma521wide6:
  vmovdqu64 320(%rsi), %zmm16
  vmovdqu64 256(%rsi), %zmm17
  vpxorq %xmm18, %xmm18, %xmm18
  vmovdqu64 512(%rsi), %zmm19
  vpaddq %zmm19, %zmm19, %zmm20
  vpaddq %zmm17, %zmm17, %zmm21
  vpmadd52huq %zmm21, %zmm20, %zmm18
  vpaddq %zmm16, %zmm16, %zmm22
  vmovdqu64 448(%rsi), %zmm23
  vpaddq %zmm23, %zmm23, %zmm24
  vmovdqu64 384(%rsi), %zmm25
  vmovdqu64 192(%rsi), %zmm26
  vmovdqu64 640(%rsi), %zmm27
  vpaddq %zmm25, %zmm25, %zmm28
  vpaddq %zmm27, %zmm27, %zmm29
  vpxorq %xmm30, %xmm30, %xmm30
  vmovdqu64 128(%rsi), %zmm31
  vpaddq %zmm31, %zmm31, %zmm0
  vpbroadcastq 96(%rax), %zmm1
  vpbroadcastq 64(%rax), %zmm2
  vpbroadcastq 0(%rax), %zmm3
  vpmadd52luq %zmm20, %zmm24, %zmm1
  vpxorq %xmm4, %xmm4, %xmm4
  vpmadd52huq %zmm26, %zmm22, %zmm30
  vmovdqu64 576(%rsi), %zmm5
  vpaddq %zmm5, %zmm5, %zmm6
  vpmadd52huq %zmm22, %zmm6, %zmm4
  vpxorq %xmm7, %xmm7, %xmm7
  vpbroadcastq 32(%rax), %zmm8
  vpmadd52luq %zmm29, %zmm22, %zmm1
  vpmadd52luq %zmm31, %zmm31, %zmm1
  vpmadd52luq %zmm6, %zmm28, %zmm1
  vpmadd52huq %zmm17, %zmm17, %zmm30
  vpmadd52huq %zmm28, %zmm25, %zmm18
  vpmadd52huq %zmm29, %zmm6, %zmm30
  vpaddq %zmm26, %zmm26, %zmm9
  vpbroadcastq 192(%rax), %zmm10
  vpmadd52huq %zmm9, %zmm6, %zmm18
  vpxorq %xmm11, %xmm11, %xmm11
  vpmadd52huq %zmm28, %zmm29, %zmm11
  vmovdqu64 64(%rsi), %zmm12
  vpmadd52huq %zmm31, %zmm31, %zmm7
  vpmadd52huq %zmm20, %zmm19, %zmm11
  vpmadd52luq %zmm29, %zmm6, %zmm2
  vpmadd52huq %zmm24, %zmm6, %zmm11
  vpmadd52huq %zmm12, %zmm9, %zmm7
  vpmadd52huq %zmm12, %zmm24, %zmm30
  vpmadd52luq %zmm12, %zmm9, %zmm1
  vpmadd52huq %zmm31, %zmm28, %zmm30
  vmovdqu64 0(%rsi), %zmm13
  vpmadd52huq %zmm13, %zmm20, %zmm30
  vpsllq $5, %zmm30, %zmm30
  vpmadd52luq %zmm13, %zmm21, %zmm1
  vpaddq %zmm30, %zmm1, %zmm30
  vpmadd52huq %zmm26, %zmm0, %zmm11
  vpaddq %zmm12, %zmm12, %zmm1
  vpbroadcastq 224(%rax), %zmm14
  vmovdqu64 %zmm30, 2432(%r14)
  vpmadd52luq %zmm26, %zmm22, %zmm2
  vpaddq %zmm13, %zmm13, %zmm30
  vpmadd52huq %zmm24, %zmm23, %zmm4
  vpmadd52luq %zmm12, %zmm24, %zmm2
  vpmadd52luq %zmm12, %zmm30, %zmm8
  vpmadd52luq %zmm16, %zmm30, %zmm3
  vpmadd52huq %zmm0, %zmm29, %zmm18
  vpmadd52huq %zmm13, %zmm21, %zmm7
  vpmadd52luq %zmm31, %zmm28, %zmm2
  vpmadd52luq %zmm17, %zmm17, %zmm2
  vpmadd52huq %zmm12, %zmm30, %zmm18
  vpxorq %xmm15, %xmm15, %xmm15
  vpmadd52huq %zmm16, %zmm30, %zmm11
  vpmadd52luq %zmm28, %zmm20, %zmm10
  vpmadd52luq %zmm22, %zmm6, %zmm10
  vpmadd52luq %zmm17, %zmm1, %zmm3
  vpmadd52luq %zmm22, %zmm24, %zmm8
  vpmadd52huq %zmm21, %zmm29, %zmm4
  vpmadd52huq %zmm31, %zmm1, %zmm4
  vpmadd52huq %zmm29, %zmm22, %zmm7
  vpmadd52huq %zmm16, %zmm0, %zmm15
  vpmadd52huq %zmm28, %zmm20, %zmm4
  vpmadd52huq %zmm22, %zmm24, %zmm18
  vpmadd52huq %zmm26, %zmm30, %zmm4
  vpmadd52huq %zmm17, %zmm1, %zmm11
  vpsllq $5, %zmm11, %zmm11
  vpsllq $4, %zmm18, %zmm18
  vpmadd52luq %zmm13, %zmm20, %zmm2
  vpaddq %zmm18, %zmm2, %zmm18
  vpxorq %xmm2, %xmm2, %xmm2
  vmovdqu64 %zmm18, 2496(%r14)
  vpmadd52huq %zmm20, %zmm29, %zmm15
  vpmadd52luq %zmm26, %zmm24, %zmm14
  vpmadd52luq %zmm31, %zmm20, %zmm14
  vpmadd52luq %zmm9, %zmm6, %zmm8
  vpmadd52huq %zmm25, %zmm1, %zmm15
  vpbroadcastq 160(%rax), %zmm18
  vpmadd52luq %zmm28, %zmm29, %zmm3
  vpmadd52luq %zmm20, %zmm19, %zmm3
  vpmadd52luq %zmm21, %zmm20, %zmm8
  vpmadd52huq %zmm6, %zmm28, %zmm7
  vpmadd52luq %zmm16, %zmm16, %zmm14
  vpsllq $4, %zmm4, %zmm4
  vpmadd52luq %zmm0, %zmm29, %zmm8
  vpmadd52luq %zmm17, %zmm28, %zmm14
  vpmadd52huq %zmm20, %zmm24, %zmm7
  vpmadd52luq %zmm12, %zmm6, %zmm14
  vpmadd52huq %zmm6, %zmm5, %zmm15
  vpmadd52huq %zmm31, %zmm20, %zmm2
  vpmadd52luq %zmm28, %zmm25, %zmm8
  vpmadd52huq %zmm23, %zmm30, %zmm15
  vpaddq %zmm11, %zmm8, %zmm8
  vpbroadcastq 128(%rax), %zmm11
  vpmadd52huq %zmm17, %zmm9, %zmm15
  vmovdqu64 %zmm8, 2560(%r14)
  vpmadd52luq %zmm20, %zmm9, %zmm11
  vpmadd52luq %zmm6, %zmm0, %zmm11
  vpmadd52luq %zmm23, %zmm30, %zmm18
  vpmadd52luq %zmm29, %zmm1, %zmm11
  vpsllq $5, %zmm15, %zmm8
  vpmadd52huq %zmm17, %zmm28, %zmm2
  vpxorq %xmm15, %xmm15, %xmm15
  vpmadd52luq %zmm24, %zmm21, %zmm11
  vpmadd52luq %zmm21, %zmm29, %zmm10
  vpmadd52luq %zmm17, %zmm9, %zmm18
  vpmadd52huq %zmm28, %zmm22, %zmm15
  vpmadd52luq %zmm24, %zmm23, %zmm10
  vpmadd52luq %zmm13, %zmm29, %zmm14
  vpmadd52huq %zmm29, %zmm1, %zmm15
  vpmadd52luq %zmm20, %zmm29, %zmm18
  vpxorq %xmm17, %xmm17, %xmm17
  vpmadd52huq %zmm16, %zmm21, %zmm17
  vpmadd52luq %zmm28, %zmm22, %zmm11
  vpmadd52huq %zmm20, %zmm9, %zmm15
  vpmadd52luq %zmm13, %zmm13, %zmm11
  vpmadd52luq %zmm31, %zmm1, %zmm10
  vpmadd52huq %zmm29, %zmm27, %zmm17
  vpmadd52huq %zmm24, %zmm21, %zmm15
  vpmadd52luq %zmm16, %zmm0, %zmm18
  vpmadd52huq %zmm6, %zmm0, %zmm15
  vpmadd52luq %zmm25, %zmm1, %zmm18
  vpmadd52luq %zmm24, %zmm6, %zmm3
  vpsllq $5, %zmm7, %zmm7
  vpaddq %zmm7, %zmm11, %zmm7
  vpbroadcastq 320(%rax), %zmm11
  vpaddq %zmm4, %zmm14, %zmm4
  vpxorq %xmm14, %xmm14, %xmm14
  vpmadd52huq %zmm19, %zmm1, %zmm17
  vpmadd52luq %zmm16, %zmm21, %zmm11
  vpmadd52huq %zmm16, %zmm16, %zmm2
  vpmadd52luq %zmm29, %zmm27, %zmm11
  vpmadd52huq %zmm29, %zmm24, %zmm14
  vmovdqu64 2496(%r14), %zmm16
  vpmadd52huq %zmm12, %zmm6, %zmm2
  vpmadd52luq %zmm19, %zmm1, %zmm11
  vpbroadcastq 288(%rax), %zmm19
  vpmadd52luq %zmm29, %zmm9, %zmm19
  vpbroadcastq 256(%rax), %zmm27
  vpmadd52luq %zmm6, %zmm20, %zmm27
  vpxorq %xmm1, %xmm1, %xmm1
  vpmadd52huq %zmm20, %zmm22, %zmm1
  vpmadd52huq %zmm13, %zmm0, %zmm1
  vpmadd52huq %zmm12, %zmm12, %zmm1
  vpmadd52huq %zmm6, %zmm20, %zmm14
  vpmadd52huq %zmm29, %zmm9, %zmm1
  vpmadd52huq %zmm13, %zmm13, %zmm15
  vpmadd52luq %zmm20, %zmm22, %zmm19
  vpmadd52luq %zmm26, %zmm30, %zmm10
  vpmadd52luq %zmm6, %zmm5, %zmm18
  vpmadd52huq %zmm5, %zmm30, %zmm17
  vpmadd52huq %zmm23, %zmm0, %zmm17
  vpmadd52luq %zmm13, %zmm0, %zmm19
  vmovdqu64 2432(%r14), %zmm20
  vpmadd52huq %zmm25, %zmm9, %zmm17
  vpaddq %zmm8, %zmm10, %zmm8
  vpmadd52luq %zmm29, %zmm24, %zmm27
  vpmadd52luq %zmm13, %zmm28, %zmm27
  vpmadd52huq %zmm24, %zmm28, %zmm1
  vpmadd52luq %zmm6, %zmm21, %zmm19
  vpmadd52luq %zmm23, %zmm0, %zmm11
  vpmadd52luq %zmm12, %zmm12, %zmm19
  vpsllq $5, %zmm17, %zmm17
  vpmadd52luq %zmm12, %zmm22, %zmm27
  vmovdqu64 2560(%r14), %zmm23
  vpmadd52huq %zmm6, %zmm21, %zmm1
  vpmadd52huq %zmm13, %zmm28, %zmm14
  vpmadd52luq %zmm25, %zmm9, %zmm11
  vpmadd52huq %zmm26, %zmm24, %zmm2
  vpmadd52huq %zmm13, %zmm29, %zmm2
  vpmadd52luq %zmm31, %zmm21, %zmm27
  vpsllq $4, %zmm1, %zmm25
  vpmadd52luq %zmm5, %zmm30, %zmm11
  vpmadd52luq %zmm26, %zmm26, %zmm27
  vpsrlq $47, %zmm20, %zmm29
  vpmadd52luq %zmm26, %zmm0, %zmm3
  vpsrlq $47, %zmm16, %zmm30
  vpaddq %zmm25, %zmm11, %zmm25
  vpsrlq $47, %zmm4, %zmm0
  vpsrlq $47, %zmm25, %zmm1
  vpsrlq $48, %zmm23, %zmm5
  vpmadd52huq %zmm12, %zmm22, %zmm14
  vpbroadcastq Lu_constants+384(%rip), %zmm22
  vpternlogq $234, 608(%rax){1to8}, %zmm22, %zmm25
  vpternlogq $234, 512(%rax){1to8}, %zmm22, %zmm4
  vpmadd52huq %zmm31, %zmm21, %zmm14
  vpmadd52luq %zmm24, %zmm28, %zmm19
  vpmadd52huq %zmm26, %zmm26, %zmm14
  vpternlogq $234, 384(%rax){1to8}, %zmm22, %zmm20
  vpaddq %zmm17, %zmm3, %zmm17
  vpsrlq $48, %zmm8, %zmm21
  vpsllq $4, %zmm15, %zmm24
  vpaddq %zmm24, %zmm18, %zmm18
  vpsrlq $47, %zmm18, %zmm24
  vpsllq $5, %zmm14, %zmm26
  vpsrlq $47, %zmm17, %zmm28
  vpaddq %zmm26, %zmm19, %zmm19
  vpternlogq $234, 352(%rax){1to8}, %zmm22, %zmm16
  vpsrlq $48, %zmm7, %zmm26
  vpaddq %zmm5, %zmm16, %zmm16
  vpsllq $5, %zmm2, %zmm31
  vpaddq %zmm31, %zmm27, %zmm27
  vpaddq %zmm21, %zmm4, %zmm21
  vpbroadcastq Lu_constants+288(%rip), %zmm31
  vpaddq %zmm30, %zmm20, %zmm20
  vpternlogq $234, 480(%rax){1to8}, %zmm31, %zmm8
  vpaddq %zmm24, %zmm8, %zmm24
  vmovdqu64 %zmm24, 192(%rdi)
  vpternlogq $234, 416(%rax){1to8}, %zmm31, %zmm7
  vpaddq %zmm29, %zmm7, %zmm24
  vpternlogq $234, 672(%rax){1to8}, %zmm31, %zmm23
  vpsrlq $47, %zmm27, %zmm29
  vmovdqu64 %zmm24, 0(%rdi)
  vpternlogq $234, 544(%rax){1to8}, %zmm22, %zmm27
  vmovdqu64 %zmm16, 512(%rdi)
  vmovdqu64 %zmm21, 640(%rdi)
  vpsrlq $48, %zmm19, %zmm16
  vpaddq %zmm16, %zmm25, %zmm16
  vpternlogq $234, 576(%rax){1to8}, %zmm31, %zmm19
  vpaddq %zmm29, %zmm19, %zmm19
  vpternlogq $234, 448(%rax){1to8}, %zmm22, %zmm18
  vpternlogq $234, 640(%rax){1to8}, %zmm22, %zmm17
  vmovdqu64 %zmm16, 576(%rdi)
  vpaddq %zmm0, %zmm27, %zmm16
  vpaddq %zmm1, %zmm17, %zmm17
  vpaddq %zmm26, %zmm18, %zmm18
  vmovdqu64 %zmm18, 448(%rdi)
  vmovdqu64 %zmm19, 128(%rdi)
  vpaddq %zmm28, %zmm23, %zmm18
  vmovdqu64 %zmm20, 256(%rdi)
  vmovdqu64 %zmm17, 320(%rdi)
  vmovdqu64 %zmm16, 384(%rdi)
  vmovdqu64 %zmm18, 64(%rdi)
  ret
  .p2align 4
Lu_ifma521wide7:
  vmovdqu64 0(%rsi), %zmm16
  vmovdqu64 256(%rsi), %zmm17
  vpbroadcastq 64(%rax), %zmm18
  vpbroadcastq 32(%rax), %zmm19
  vmovdqu64 448(%rsi), %zmm20
  vpaddq %zmm20, %zmm20, %zmm21
  vmovdqu64 320(%rsi), %zmm22
  vpaddq %zmm22, %zmm22, %zmm23
  vmovdqu64 192(%rsi), %zmm24
  vmovdqu64 128(%rsi), %zmm25
  vmovdqu64 512(%rsi), %zmm26
  vpxorq %xmm27, %xmm27, %xmm27
  vmovdqu64 64(%rsi), %zmm28
  vpmadd52luq %zmm23, %zmm21, %zmm19
  vpaddq %zmm26, %zmm26, %zmm29
  vpaddq %zmm24, %zmm24, %zmm30
  vpmadd52huq %zmm29, %zmm26, %zmm27
  vmovdqu64 576(%rsi), %zmm31
  vpaddq %zmm31, %zmm31, %zmm0
  vmovdqu64 640(%rsi), %zmm1
  vpaddq %zmm1, %zmm1, %zmm2
  vpmadd52luq %zmm17, %zmm17, %zmm18
  vpxorq %xmm3, %xmm3, %xmm3
  vpbroadcastq 192(%rax), %zmm4
  vpxorq %xmm5, %xmm5, %xmm5
  vpmadd52huq %zmm17, %zmm17, %zmm5
  vpmadd52luq %zmm16, %zmm29, %zmm18
  vpaddq %zmm16, %zmm16, %zmm6
  vpmadd52huq %zmm22, %zmm6, %zmm27
  vpmadd52luq %zmm2, %zmm0, %zmm18
  vpaddq %zmm17, %zmm17, %zmm7
  vpxorq %xmm8, %xmm8, %xmm8
  vpaddq %zmm25, %zmm25, %zmm9
  vpmadd52huq %zmm2, %zmm0, %zmm5
  vpmadd52huq %zmm24, %zmm9, %zmm27
  vpxorq %xmm10, %xmm10, %xmm10
  vpmadd52luq %zmm24, %zmm23, %zmm18
  vpmadd52huq %zmm16, %zmm16, %zmm10
  vmovdqu64 384(%rsi), %zmm11
  vpmadd52huq %zmm0, %zmm31, %zmm8
  vpmadd52huq %zmm29, %zmm2, %zmm8
  vpbroadcastq 160(%rax), %zmm12
  vpmadd52huq %zmm24, %zmm23, %zmm5
  vpaddq %zmm11, %zmm11, %zmm13
  vpmadd52huq %zmm25, %zmm13, %zmm5
  vpmadd52huq %zmm16, %zmm29, %zmm5
  vpmadd52luq %zmm7, %zmm29, %zmm19
  vpmadd52luq %zmm28, %zmm6, %zmm19
  vpmadd52huq %zmm13, %zmm11, %zmm3
  vpmadd52huq %zmm28, %zmm6, %zmm3
  vpbroadcastq 96(%rax), %zmm14
  vpxorq %xmm15, %xmm15, %xmm15
  vpmadd52luq %zmm0, %zmm13, %zmm14
  vpmadd52luq %zmm2, %zmm23, %zmm14
  vpmadd52luq %zmm16, %zmm7, %zmm14
  vpmadd52luq %zmm28, %zmm30, %zmm14
  vpmadd52luq %zmm25, %zmm25, %zmm14
  vpmadd52huq %zmm28, %zmm21, %zmm5
  vpsllq $5, %zmm5, %zmm5
  vpmadd52luq %zmm29, %zmm21, %zmm14
  vpmadd52luq %zmm25, %zmm13, %zmm18
  vpaddq %zmm5, %zmm14, %zmm5
  vmovdqu64 %zmm5, 2496(%r14)
  vpmadd52huq %zmm30, %zmm0, %zmm3
  vpmadd52luq %zmm28, %zmm21, %zmm18
  vpxorq %xmm5, %xmm5, %xmm5
  vpmadd52luq %zmm17, %zmm30, %zmm12
  vpmadd52huq %zmm2, %zmm1, %zmm5
  vpmadd52luq %zmm20, %zmm6, %zmm12
  vpmadd52huq %zmm23, %zmm21, %zmm3
  vpmadd52huq %zmm7, %zmm29, %zmm3
  vpmadd52huq %zmm29, %zmm30, %zmm10
  vpmadd52huq %zmm9, %zmm2, %zmm3
  vpsllq $4, %zmm3, %zmm3
  vpmadd52huq %zmm21, %zmm0, %zmm27
  vpaddq %zmm28, %zmm28, %zmm14
  vpmadd52huq %zmm11, %zmm14, %zmm8
  vpmadd52huq %zmm13, %zmm2, %zmm27
  vpmadd52huq %zmm17, %zmm14, %zmm27
  vpsllq $5, %zmm27, %zmm27
  vpmadd52huq %zmm22, %zmm9, %zmm8
  vpmadd52luq %zmm9, %zmm2, %zmm19
  vpmadd52huq %zmm11, %zmm30, %zmm5
  vpmadd52luq %zmm13, %zmm11, %zmm19
  vpmadd52luq %zmm0, %zmm31, %zmm12
  vpmadd52huq %zmm0, %zmm9, %zmm10
  vpmadd52huq %zmm2, %zmm14, %zmm10
  vpaddq %zmm3, %zmm18, %zmm18
  vpmadd52huq %zmm21, %zmm7, %zmm10
  vpmadd52luq %zmm30, %zmm0, %zmm19
  vpaddq %zmm27, %zmm19, %zmm19
  vpbroadcastq 0(%rax), %zmm27
  vpmadd52luq %zmm21, %zmm0, %zmm27
  vpxorq %xmm3, %xmm3, %xmm3
  vpmadd52huq %zmm16, %zmm7, %zmm3
  vpmadd52huq %zmm20, %zmm6, %zmm8
  vpmadd52huq %zmm26, %zmm14, %zmm5
  vpmadd52luq %zmm29, %zmm26, %zmm27
  vmovdqu64 %zmm18, 2432(%r14)
  vpmadd52luq %zmm22, %zmm9, %zmm12
  vpbroadcastq 320(%rax), %zmm18
  vpmadd52huq %zmm0, %zmm7, %zmm15
  vpmadd52huq %zmm2, %zmm23, %zmm3
  vpmadd52huq %zmm22, %zmm7, %zmm5
  vpmadd52huq %zmm0, %zmm13, %zmm3
  vpmadd52luq %zmm26, %zmm14, %zmm18
  vpmadd52luq %zmm2, %zmm1, %zmm18
  vpmadd52luq %zmm24, %zmm6, %zmm4
  vpmadd52huq %zmm28, %zmm30, %zmm3
  vmovdqu64 %zmm19, 2560(%r14)
  vpbroadcastq 224(%rax), %zmm19
  vpmadd52huq %zmm29, %zmm21, %zmm3
  vpmadd52huq %zmm2, %zmm30, %zmm15
  vpmadd52huq %zmm13, %zmm23, %zmm10
  vpsllq $4, %zmm10, %zmm26
  vpmadd52huq %zmm17, %zmm30, %zmm8
  vpmadd52luq %zmm21, %zmm20, %zmm4
  vpmadd52luq %zmm24, %zmm21, %zmm19
  vpmadd52luq %zmm22, %zmm6, %zmm27
  vpmadd52luq %zmm11, %zmm14, %zmm12
  vpmadd52luq %zmm13, %zmm2, %zmm27
  vpmadd52huq %zmm31, %zmm6, %zmm5
  vpbroadcastq 128(%rax), %zmm1
  vpmadd52luq %zmm7, %zmm2, %zmm4
  vpmadd52luq %zmm21, %zmm7, %zmm1
  vpmadd52luq %zmm2, %zmm14, %zmm1
  vpmadd52luq %zmm16, %zmm16, %zmm1
  vpmadd52luq %zmm20, %zmm9, %zmm18
  vpmadd52huq %zmm20, %zmm9, %zmm5
  vpmadd52huq %zmm29, %zmm23, %zmm15
  vpmadd52luq %zmm29, %zmm2, %zmm12
  vpmadd52luq %zmm29, %zmm30, %zmm1
  vpaddq %zmm26, %zmm12, %zmm26
  vpbroadcastq 288(%rax), %zmm10
  vpsubq 448(%rdx), %zmm26, %zmm26
  vpmadd52luq %zmm17, %zmm14, %zmm27
  vpsllq $5, %zmm5, %zmm5
  vpmadd52luq %zmm31, %zmm6, %zmm18
  vpmadd52luq %zmm28, %zmm0, %zmm19
  vpmadd52luq %zmm11, %zmm30, %zmm18
  vpmadd52luq %zmm24, %zmm9, %zmm27
  vpaddq %zmm5, %zmm27, %zmm27
  vpmadd52luq %zmm22, %zmm22, %zmm19
  vpbroadcastq Lu_constants+288(%rip), %zmm31
  vpmadd52luq %zmm2, %zmm30, %zmm10
  vpxorq %xmm30, %xmm30, %xmm30
  vpmadd52luq %zmm16, %zmm9, %zmm10
  vpmadd52huq %zmm28, %zmm28, %zmm15
  vpsllq $5, %zmm8, %zmm5
  vpmadd52huq %zmm25, %zmm14, %zmm30
  vpmadd52huq %zmm21, %zmm13, %zmm15
  vpmadd52luq %zmm13, %zmm29, %zmm4
  vpxorq %xmm8, %xmm8, %xmm8
  vpmadd52huq %zmm13, %zmm29, %zmm30
  vpbroadcastq 256(%rax), %zmm11
  vpmadd52luq %zmm25, %zmm7, %zmm11
  vpmadd52luq %zmm13, %zmm23, %zmm1
  vpmadd52luq %zmm0, %zmm7, %zmm10
  vpmadd52luq %zmm0, %zmm9, %zmm1
  vpmadd52huq %zmm7, %zmm2, %zmm30
  vpmadd52huq %zmm28, %zmm23, %zmm8
  vpmadd52huq %zmm2, %zmm21, %zmm8
  vpmadd52huq %zmm21, %zmm20, %zmm30
  vpmadd52luq %zmm25, %zmm14, %zmm4
  vmovdqu64 2560(%r14), %zmm20
  vpmadd52huq %zmm24, %zmm24, %zmm8
  vpmadd52huq %zmm25, %zmm25, %zmm3
  vpmadd52huq %zmm16, %zmm9, %zmm15
  vpmadd52huq %zmm16, %zmm13, %zmm8
  vpsllq $5, %zmm3, %zmm3
  vpaddq %zmm3, %zmm1, %zmm1
  vmovdqu64 2496(%r14), %zmm3
  vpmadd52huq %zmm24, %zmm6, %zmm30
  vpmadd52luq %zmm28, %zmm28, %zmm10
  vpmadd52luq %zmm22, %zmm7, %zmm18
  vpsubq 0(%rdx), %zmm1, %zmm1
  vpsrlq $48, %zmm1, %zmm6
  vpsubq 256(%rdx), %zmm3, %zmm3
  vpsrlq $47, %zmm3, %zmm9
  vpternlogq $234, 416(%rax){1to8}, %zmm31, %zmm1
  vpaddq %zmm9, %zmm1, %zmm1
  vpsrlq $47, %zmm26, %zmm9
  vpmadd52huq %zmm25, %zmm7, %zmm8
  vpmadd52huq %zmm23, %zmm0, %zmm30
  vpmadd52huq %zmm0, %zmm29, %zmm8
  vpxorq %xmm7, %xmm7, %xmm7
  vpmadd52huq %zmm24, %zmm21, %zmm7
  vpmadd52luq %zmm25, %zmm29, %zmm19
  vpmadd52huq %zmm16, %zmm2, %zmm7
  vpsllq $5, %zmm8, %zmm8
  vpsubq 64(%rdx), %zmm20, %zmm20
  vpsubq 320(%rdx), %zmm27, %zmm27
  vmovdqu64 %zmm1, 0(%rdi)
  vpmadd52huq %zmm25, %zmm29, %zmm7
  vpbroadcastq Lu_constants+384(%rip), %zmm25
  vpmadd52luq %zmm17, %zmm13, %zmm19
  vpmadd52huq %zmm17, %zmm13, %zmm7
  vmovdqu64 2432(%r14), %zmm17
  vpsubq 512(%rdx), %zmm17, %zmm17
  vpsllq $4, %zmm30, %zmm30
  vpmadd52luq %zmm21, %zmm13, %zmm10
  vpsrlq $47, %zmm27, %zmm1
  vpmadd52luq %zmm28, %zmm23, %zmm11
  vpsrlq $47, %zmm17, %zmm12
  vpternlogq $234, 352(%rax){1to8}, %zmm25, %zmm17
  vpmadd52huq %zmm28, %zmm0, %zmm7
  vpmadd52luq %zmm0, %zmm29, %zmm11
  vpmadd52luq %zmm23, %zmm0, %zmm4
  vpsllq $4, %zmm15, %zmm28
  vpaddq %zmm28, %zmm18, %zmm18
  vpsubq 576(%rdx), %zmm18, %zmm18
  vpmadd52luq %zmm16, %zmm13, %zmm11
  vpmadd52luq %zmm29, %zmm23, %zmm10
  vpsrlq $47, %zmm18, %zmm23
  vpsrlq $48, %zmm20, %zmm28
  vpternlogq $234, 672(%rax){1to8}, %zmm31, %zmm20
  vpaddq %zmm1, %zmm20, %zmm20
  vmovdqu64 %zmm20, 64(%rdi)
  vpaddq %zmm28, %zmm17, %zmm17
  vmovdqu64 %zmm17, 512(%rdi)
  vpaddq %zmm8, %zmm10, %zmm17
  vpsubq 128(%rdx), %zmm17, %zmm17
  vpsrlq $48, %zmm17, %zmm20
  vpternlogq $234, 640(%rax){1to8}, %zmm25, %zmm27
  vpmadd52luq %zmm24, %zmm24, %zmm11
  vpaddq %zmm23, %zmm27, %zmm23
  vpaddq %zmm5, %zmm4, %zmm24
  vpsubq 192(%rdx), %zmm24, %zmm24
  vmovdqu64 %zmm23, 320(%rdi)
  vpsrlq $48, %zmm24, %zmm23
  vpternlogq $234, 384(%rax){1to8}, %zmm25, %zmm3
  vpternlogq $234, 608(%rax){1to8}, %zmm25, %zmm18
  vpaddq %zmm12, %zmm3, %zmm27
  vpmadd52luq %zmm16, %zmm2, %zmm19
  vpaddq %zmm30, %zmm19, %zmm16
  vpsubq 640(%rdx), %zmm16, %zmm16
  vpsrlq $47, %zmm16, %zmm19
  vmovdqu64 %zmm27, 256(%rdi)
  vpternlogq $234, 512(%rax){1to8}, %zmm25, %zmm16
  vpaddq %zmm23, %zmm16, %zmm16
  vpternlogq $234, 448(%rax){1to8}, %zmm25, %zmm26
  vmovdqu64 %zmm16, 640(%rdi)
  vpmadd52luq %zmm2, %zmm21, %zmm11
  vpmadd52huq %zmm22, %zmm22, %zmm7
  vpsllq $5, %zmm7, %zmm16
  vpaddq %zmm16, %zmm11, %zmm16
  vpsubq 384(%rdx), %zmm16, %zmm16
  vpternlogq $234, 576(%rax){1to8}, %zmm31, %zmm17
  vpternlogq $234, 480(%rax){1to8}, %zmm31, %zmm24
  vpaddq %zmm9, %zmm24, %zmm21
  vmovdqu64 %zmm21, 192(%rdi)
  vpaddq %zmm6, %zmm26, %zmm21
  vpaddq %zmm20, %zmm18, %zmm18
  vmovdqu64 %zmm21, 448(%rdi)
  vmovdqu64 %zmm18, 576(%rdi)
  vpsrlq $47, %zmm16, %zmm18
  vpaddq %zmm18, %zmm17, %zmm17
  vmovdqu64 %zmm17, 128(%rdi)
  vpternlogq $234, 544(%rax){1to8}, %zmm25, %zmm16
  vpaddq %zmm19, %zmm16, %zmm16
  vmovdqu64 %zmm16, 384(%rdi)
  ret
  .p2align 4
Lu_ifma521wide8:
  vpbroadcastq Lu_constants+792(%rip), %zmm0
  vpaddq 512(%rsi), %zmm0, %zmm0
  vpsubq 512(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 512(%rdi)
  vpbroadcastq Lu_constants+312(%rip), %zmm0
  vpaddq 256(%rsi), %zmm0, %zmm1
  vpsubq 256(%rdx), %zmm1, %zmm1
  vmovdqu64 %zmm1, 256(%rdi)
  vpbroadcastq Lu_constants+688(%rip), %zmm1
  vpaddq 0(%rsi), %zmm1, %zmm1
  vpsubq 0(%rdx), %zmm1, %zmm1
  vmovdqu64 %zmm1, 0(%rdi)
  vpbroadcastq Lu_constants+1816(%rip), %zmm1
  vpaddq 448(%rsi), %zmm1, %zmm1
  vpsubq 448(%rdx), %zmm1, %zmm1
  vmovdqu64 %zmm1, 448(%rdi)
  vpbroadcastq Lu_constants+880(%rip), %zmm1
  vpaddq 192(%rsi), %zmm1, %zmm1
  vpsubq 192(%rdx), %zmm1, %zmm1
  vmovdqu64 %zmm1, 192(%rdi)
  vpbroadcastq Lu_constants+1824(%rip), %zmm1
  vpaddq 640(%rsi), %zmm1, %zmm1
  vpsubq 640(%rdx), %zmm1, %zmm1
  vmovdqu64 %zmm1, 640(%rdi)
  vpaddq 384(%rsi), %zmm0, %zmm0
  vpsubq 384(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 384(%rdi)
  vpbroadcastq Lu_constants+264(%rip), %zmm0
  vpaddq 128(%rsi), %zmm0, %zmm0
  vpsubq 128(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 128(%rdi)
  vpbroadcastq Lu_constants+648(%rip), %zmm0
  vpaddq 576(%rsi), %zmm0, %zmm0
  vpsubq 576(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 576(%rdi)
  vpbroadcastq Lu_constants+464(%rip), %zmm0
  vpaddq 320(%rsi), %zmm0, %zmm0
  vpsubq 320(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rdi)
  vpbroadcastq Lu_constants+1832(%rip), %zmm0
  vpaddq 64(%rsi), %zmm0, %zmm0
  vpsubq 64(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 64(%rdi)
  ret
  .p2align 4
Lu_ifma521wide9:
  vpbroadcastq Lu_constants+760(%rip), %zmm0
  vmovdqu64 512(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vpaddq %zmm1, %zmm0, %zmm0
  vpsubq 512(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 512(%rdi)
  vpbroadcastq Lu_constants+768(%rip), %zmm0
  vmovdqu64 256(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm2
  vpaddq %zmm1, %zmm2, %zmm1
  vpsubq 256(%rdx), %zmm1, %zmm1
  vmovdqu64 %zmm1, 256(%rdi)
  vpbroadcastq Lu_constants+776(%rip), %zmm1
  vmovdqu64 0(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm1
  vpaddq %zmm2, %zmm1, %zmm1
  vpsubq 0(%rdx), %zmm1, %zmm1
  vmovdqu64 %zmm1, 0(%rdi)
  vpbroadcastq Lu_constants+736(%rip), %zmm1
  vmovdqu64 448(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm1
  vpaddq %zmm2, %zmm1, %zmm1
  vpsubq 448(%rdx), %zmm1, %zmm1
  vmovdqu64 %zmm1, 448(%rdi)
  vpbroadcastq Lu_constants+784(%rip), %zmm1
  vmovdqu64 192(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm1
  vpaddq %zmm2, %zmm1, %zmm1
  vpsubq 192(%rdx), %zmm1, %zmm1
  vmovdqu64 %zmm1, 192(%rdi)
  vpbroadcastq Lu_constants+648(%rip), %zmm1
  vmovdqu64 640(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm1
  vpaddq %zmm2, %zmm1, %zmm1
  vpsubq 640(%rdx), %zmm1, %zmm1
  vmovdqu64 %zmm1, 640(%rdi)
  vmovdqu64 384(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vpaddq %zmm1, %zmm0, %zmm0
  vpsubq 384(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 384(%rdi)
  vpbroadcastq Lu_constants+360(%rip), %zmm0
  vmovdqu64 128(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vpaddq %zmm1, %zmm0, %zmm0
  vpsubq 128(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 128(%rdi)
  vpbroadcastq Lu_constants+792(%rip), %zmm0
  vmovdqu64 576(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vpaddq %zmm1, %zmm0, %zmm0
  vpsubq 576(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 576(%rdi)
  vpbroadcastq Lu_constants+464(%rip), %zmm0
  vmovdqu64 320(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vpaddq %zmm1, %zmm0, %zmm0
  vpsubq 320(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rdi)
  vpbroadcastq Lu_constants+800(%rip), %zmm0
  vmovdqu64 64(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vpaddq %zmm1, %zmm0, %zmm0
  vpsubq 64(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 64(%rdi)
  ret
  .p2align 4
Lu_ifma521wide10:
  vpbroadcastq 192(%rax), %zmm16
  vpxorq %xmm17, %xmm17, %xmm17
  vmovdqu64 640(%rdx), %zmm18
  vmovdqu64 448(%rsi), %zmm19
  vmovdqu64 512(%rsi), %zmm20
  vmovdqu64 128(%rsi), %zmm21
  vmovdqu64 0(%rdx), %zmm22
  vmovdqu64 576(%rsi), %zmm23
  vpbroadcastq 224(%rax), %zmm24
  vmovdqu64 192(%rdx), %zmm25
  vpbroadcastq 128(%rax), %zmm26
  vpsubq %zmm25, %zmm22, %zmm22
  vpaddq %zmm21, %zmm20, %zmm27
  vmovdqu64 384(%rsi), %zmm28
  vpbroadcastq 64(%rax), %zmm29
  vpmadd52huq %zmm22, %zmm27, %zmm24
  vmovdqu64 64(%rsi), %zmm30
  vpaddq %zmm23, %zmm23, %zmm23
  vpaddq %zmm30, %zmm23, %zmm31
  vpaddq %zmm20, %zmm20, %zmm20
  vmovdqu64 320(%rdx), %zmm0
  vmovdqu64 0(%rsi), %zmm1
  vmovdqu64 64(%rdx), %zmm2
  vmovdqu64 640(%rsi), %zmm3
  vmovdqu64 %zmm27, 2496(%r14)
  vpbroadcastq 160(%rax), %zmm4
  vmovdqu64 576(%rdx), %zmm5
  vpaddq %zmm28, %zmm1, %zmm6
  vpxorq %xmm7, %xmm7, %xmm7
  vpaddq %zmm1, %zmm20, %zmm1
  vpsubq %zmm5, %zmm25, %zmm25
  vmovdqu64 256(%rdx), %zmm5
  vpmadd52luq %zmm0, %zmm1, %zmm29
  vpsubq %zmm5, %zmm2, %zmm8
  vpsubq %zmm18, %zmm5, %zmm18
  vpmadd52huq %zmm18, %zmm31, %zmm17
  vpmadd52huq %zmm8, %zmm6, %zmm4
  vmovdqu64 %zmm6, 2688(%r14)
  vpaddq %zmm30, %zmm19, %zmm30
  vpbroadcastq 32(%rax), %zmm5
  vmovdqu64 %zmm25, 3200(%r14)
  vpmadd52luq %zmm18, %zmm1, %zmm5
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52huq %zmm18, %zmm1, %zmm9
  vpaddq %zmm28, %zmm28, %zmm28
  vpbroadcastq 0(%rax), %zmm10
  vpmadd52luq %zmm25, %zmm1, %zmm10
  vpmadd52huq %zmm22, %zmm30, %zmm4
  vpaddq %zmm28, %zmm23, %zmm11
  vpmadd52huq %zmm0, %zmm11, %zmm7
  vmovdqu64 320(%rsi), %zmm12
  vpaddq %zmm3, %zmm3, %zmm3
  vpaddq %zmm3, %zmm21, %zmm21
  vmovdqu64 %zmm21, 3008(%r14)
  vpmadd52luq %zmm8, %zmm30, %zmm16
  vpmadd52luq %zmm0, %zmm11, %zmm10
  vpaddq %zmm12, %zmm3, %zmm11
  vpmadd52luq %zmm25, %zmm31, %zmm5
  vpmadd52huq %zmm25, %zmm21, %zmm17
  vmovdqu64 0(%r8), %zmm12
  vpaddq %zmm19, %zmm19, %zmm19
  vpaddq %zmm19, %zmm3, %zmm13
  vmovdqu64 %zmm20, 2560(%r14)
  vpmadd52luq %zmm18, %zmm31, %zmm29
  vmovdqu64 256(%rsi), %zmm20
  vmovdqu64 640(%rcx), %zmm14
  vpmadd52luq %zmm22, %zmm30, %zmm26
  vmovdqu64 %zmm31, 2624(%r14)
  vmovdqu64 %zmm30, 2432(%r14)
  vmovdqu64 448(%rdx), %zmm15
  vpsubq %zmm15, %zmm2, %zmm2
  vmovdqu64 %zmm28, 2880(%r14)
  vpmadd52huq %zmm25, %zmm1, %zmm7
  vpaddq %zmm20, %zmm23, %zmm20
  vpxorq %xmm28, %xmm28, %xmm28
  vpmadd52huq %zmm8, %zmm30, %zmm24
  vmovdqu64 576(%rcx), %zmm30
  vpbroadcastq 96(%rax), %zmm15
  vpmadd52luq %zmm22, %zmm6, %zmm15
  vpmadd52huq %zmm0, %zmm13, %zmm9
  vpaddq %zmm14, %zmm14, %zmm14
  vpaddq %zmm30, %zmm30, %zmm30
  vmovdqu64 %zmm19, 2752(%r14)
  vpmadd52luq %zmm8, %zmm11, %zmm15
  vpmadd52huq %zmm22, %zmm6, %zmm28
  vpmadd52huq %zmm8, %zmm11, %zmm28
  vmovdqu64 128(%rdx), %zmm19
  vmovdqu64 %zmm11, 2816(%r14)
  vpmadd52huq %zmm18, %zmm13, %zmm7
  vpmadd52huq %zmm0, %zmm1, %zmm17
  vmovdqu64 %zmm20, 2944(%r14)
  vmovdqu64 640(%r8), %zmm1
  vpmadd52luq %zmm8, %zmm6, %zmm26
  vpmadd52luq %zmm0, %zmm13, %zmm5
  vpmadd52luq %zmm18, %zmm13, %zmm10
  vpsubq %zmm0, %zmm19, %zmm8
  vpmadd52luq %zmm8, %zmm20, %zmm15
  vpmadd52huq %zmm8, %zmm6, %zmm24
  vmovdqu64 320(%r8), %zmm13
  vpmadd52luq %zmm8, %zmm11, %zmm26
  vpmadd52huq %zmm8, %zmm20, %zmm28
  vpmadd52huq %zmm8, %zmm11, %zmm4
  vpmadd52luq %zmm8, %zmm6, %zmm16
  vmovdqu64 0(%rcx), %zmm20
  vpmadd52luq %zmm22, %zmm27, %zmm16
  vpmadd52luq %zmm25, %zmm21, %zmm29
  vmovdqu64 192(%r8), %zmm21
  vmovdqu64 512(%rcx), %zmm22
  vmovdqu64 576(%r8), %zmm27
  vmovdqu64 448(%rcx), %zmm6
  vpmadd52huq %zmm25, %zmm31, %zmm9
  vpaddq %zmm6, %zmm6, %zmm25
  vmovdqu64 %zmm25, 3072(%r14)
  vmovdqu64 256(%r8), %zmm31
  vpaddq %zmm22, %zmm22, %zmm8
  vpsubq %zmm1, %zmm31, %zmm1
  vpaddq %zmm25, %zmm14, %zmm25
  vpmadd52huq %zmm1, %zmm25, %zmm7
  vpaddq %zmm20, %zmm8, %zmm11
  vpsubq %zmm18, %zmm2, %zmm18
  vpmadd52huq %zmm1, %zmm11, %zmm9
  vpsubq %zmm21, %zmm12, %zmm12
  vpmadd52huq %zmm13, %zmm11, %zmm17
  vpsubq %zmm27, %zmm21, %zmm21
  vpmadd52luq %zmm21, %zmm11, %zmm10
  vpmadd52huq %zmm13, %zmm25, %zmm9
  vpmadd52luq %zmm1, %zmm25, %zmm10
  vmovdqu64 %zmm8, 3392(%r14)
  vpmadd52luq %zmm1, %zmm11, %zmm5
  vmovdqu64 320(%rcx), %zmm27
  vpmadd52huq %zmm21, %zmm11, %zmm7
  vpmadd52luq %zmm13, %zmm25, %zmm5
  vmovdqu64 64(%r8), %zmm25
  vpmadd52luq %zmm13, %zmm11, %zmm29
  vmovdqu64 64(%rcx), %zmm8
  vpaddq %zmm8, %zmm30, %zmm11
  vpmadd52huq %zmm21, %zmm11, %zmm9
  vpaddq %zmm27, %zmm14, %zmm27
  vmovdqu64 %zmm9, 3840(%r14)
  vpsubq %zmm31, %zmm25, %zmm31
  vpmadd52huq %zmm1, %zmm11, %zmm17
  vpmadd52luq %zmm31, %zmm27, %zmm15
  vpaddq %zmm8, %zmm6, %zmm6
  vpmadd52luq %zmm12, %zmm6, %zmm26
  vpmadd52luq %zmm31, %zmm6, %zmm16
  vpmadd52huq %zmm12, %zmm6, %zmm4
  vmovdqu64 %zmm6, 3328(%r14)
  vpmadd52luq %zmm1, %zmm11, %zmm29
  vpmadd52luq %zmm21, %zmm11, %zmm5
  vmovdqu64 %zmm27, 3584(%r14)
  vmovdqu64 %zmm11, 3264(%r14)
  vpmadd52huq %zmm31, %zmm6, %zmm24
  vmovdqu64 384(%rcx), %zmm6
  vmovdqa64 %zmm9, %zmm9
  vpaddq %zmm6, %zmm20, %zmm11
  vpmadd52huq %zmm31, %zmm11, %zmm4
  vpmadd52luq %zmm31, %zmm11, %zmm26
  vmovdqu64 %zmm11, 3456(%r14)
  vpmadd52huq %zmm12, %zmm11, %zmm28
  vpmadd52huq %zmm31, %zmm27, %zmm28
  vpmadd52luq %zmm12, %zmm11, %zmm15
  vmovdqu64 448(%r8), %zmm31
  vpsubq %zmm31, %zmm25, %zmm25
  vpsubq %zmm1, %zmm25, %zmm31
  vpaddq %zmm6, %zmm6, %zmm1
  vmovdqu64 %zmm1, 3520(%r14)
  vpaddq %zmm1, %zmm30, %zmm1
  vmovdqu64 128(%rcx), %zmm6
  vpaddq %zmm6, %zmm22, %zmm22
  vpmadd52huq %zmm12, %zmm22, %zmm24
  vpmadd52luq %zmm12, %zmm22, %zmm16
  vmovdqu64 512(%rdx), %zmm12
  vpsubq %zmm12, %zmm19, %zmm19
  vpsubq %zmm0, %zmm19, %zmm0
  vmovdqu64 %zmm22, 3136(%r14)
  vmovdqu64 %zmm19, 3776(%r14)
  vpmadd52luq %zmm13, %zmm1, %zmm10
  vmovdqu64 128(%r8), %zmm19
  vpmadd52huq %zmm13, %zmm1, %zmm7
  vmovdqa64 %zmm7, %zmm22
  vpmadd52huq %zmm0, %zmm23, %zmm22
  vpsubq %zmm13, %zmm19, %zmm1
  vpmadd52huq %zmm1, %zmm11, %zmm24
  vpmadd52luq %zmm1, %zmm11, %zmm16
  vpmadd52huq %zmm1, %zmm27, %zmm4
  vpmadd52luq %zmm1, %zmm27, %zmm26
  vmovdqu64 256(%rcx), %zmm27
  vpmadd52huq %zmm18, %zmm3, %zmm22
  vmovdqa64 %zmm10, %zmm11
  vpmadd52luq %zmm0, %zmm23, %zmm11
  vpaddq %zmm27, %zmm30, %zmm23
  vpmadd52huq %zmm1, %zmm23, %zmm28
  vpmadd52luq %zmm31, %zmm14, %zmm11
  vmovdqu64 512(%r8), %zmm27
  vpsubq %zmm27, %zmm19, %zmm19
  vpsubq %zmm13, %zmm19, %zmm13
  vpmadd52luq %zmm1, %zmm23, %zmm15
  vmovdqu64 %zmm23, 3712(%r14)
  vpaddq %zmm14, %zmm6, %zmm23
  vpmadd52luq %zmm21, %zmm23, %zmm29
  vpmadd52huq %zmm13, %zmm30, %zmm22
  vpmadd52huq %zmm13, %zmm14, %zmm9
  vpmadd52luq %zmm13, %zmm30, %zmm11
  vmovdqu64 %zmm23, 3648(%r14)
  vmovdqa64 %zmm29, %zmm30
  vpmadd52huq %zmm21, %zmm23, %zmm17
  vmovdqa64 %zmm17, %zmm23
  vmovdqu64 %zmm29, 3904(%r14)
  vmovdqu64 0(%rsi), %zmm29
  vpmadd52huq %zmm13, %zmm20, %zmm23
  vpmadd52huq %zmm0, %zmm29, %zmm23
  vmovdqa64 %zmm5, %zmm1
  vpmadd52luq %zmm13, %zmm14, %zmm1
  vpmadd52huq %zmm31, %zmm8, %zmm23
  vpmadd52luq %zmm18, %zmm3, %zmm11
  vpmadd52huq %zmm31, %zmm14, %zmm22
  vmovdqu64 384(%rdx), %zmm14
  vpmadd52luq %zmm0, %zmm3, %zmm1
  vpmadd52luq %zmm13, %zmm20, %zmm30
  vpmadd52luq %zmm0, %zmm29, %zmm30
  vpmadd52huq %zmm31, %zmm20, %zmm9
  vmovdqu64 0(%rdx), %zmm13
  vpsubq %zmm14, %zmm13, %zmm13
  vpmadd52luq %zmm31, %zmm8, %zmm30
  vpsubq 3200(%r14), %zmm13, %zmm14
  vpmadd52huq %zmm0, %zmm3, %zmm9
  vpmadd52huq %zmm18, %zmm29, %zmm9
  vpmadd52luq %zmm18, %zmm29, %zmm1
  vmovdqu64 128(%rsi), %zmm0
  vmovdqu64 384(%r8), %zmm3
  vpmadd52luq %zmm0, %zmm14, %zmm30
  vmovdqu64 %zmm5, 3200(%r14)
  vpmadd52luq %zmm31, %zmm20, %zmm1
  vmovdqu64 0(%r8), %zmm31
  vpmadd52luq %zmm29, %zmm14, %zmm11
  vmovdqu64 64(%rsi), %zmm5
  vpmadd52luq %zmm18, %zmm5, %zmm30
  vpmadd52huq %zmm18, %zmm5, %zmm23
  vpmadd52huq %zmm14, %zmm29, %zmm22
  vpmadd52huq %zmm14, %zmm0, %zmm23
  vpsubq %zmm3, %zmm31, %zmm18
  vpsubq %zmm21, %zmm18, %zmm21
  vpmadd52huq %zmm21, %zmm20, %zmm22
  vpmadd52luq %zmm21, %zmm8, %zmm1
  vpmadd52luq %zmm21, %zmm6, %zmm30
  vmovdqu64 640(%rsi), %zmm31
  vpmadd52huq %zmm14, %zmm5, %zmm9
  vpsubq %zmm22, %zmm28, %zmm28
  vmovdqu64 256(%rsi), %zmm0
  vpmadd52luq %zmm5, %zmm14, %zmm1
  vpsubq %zmm1, %zmm26, %zmm26
  vmovdqu64 3904(%r14), %zmm14
  vpmadd52luq %zmm21, %zmm20, %zmm11
  vmovdqu64 %zmm26, 3904(%r14)
  vmovdqu64 %zmm28, 3968(%r14)
  vpmadd52huq %zmm21, %zmm8, %zmm9
  vpmadd52huq %zmm21, %zmm6, %zmm23
  vpsubq %zmm9, %zmm4, %zmm21
  vpaddq %zmm0, %zmm31, %zmm26
  vpsubq %zmm11, %zmm15, %zmm28
  vmovdqu64 3200(%r14), %zmm31
  vpsubq %zmm30, %zmm16, %zmm16
  vmovdqu64 %zmm16, 4224(%r14)
  vmovdqu64 192(%rsi), %zmm16
  vpsubq %zmm23, %zmm24, %zmm24
  vmovdqu64 576(%rsi), %zmm4
  vmovdqu64 %zmm28, 4032(%r14)
  vpaddq %zmm16, %zmm4, %zmm28
  vpaddq %zmm5, %zmm0, %zmm0
  vmovdqu64 3840(%r14), %zmm4
  vmovdqu64 %zmm21, 3200(%r14)
  vmovdqu64 320(%rsi), %zmm21
  vmovdqu64 %zmm26, 4160(%r14)
  vmovdqu64 3008(%r14), %zmm15
  vpmadd52huq %zmm2, %zmm15, %zmm7
  vpaddq 2880(%r14), %zmm5, %zmm5
  vpmadd52luq %zmm13, %zmm0, %zmm31
  vpmadd52huq %zmm13, %zmm0, %zmm4
  vpmadd52huq %zmm2, %zmm0, %zmm17
  vmovdqu64 %zmm24, 4096(%r14)
  vpmadd52luq %zmm2, %zmm0, %zmm14
  vmovdqu64 128(%rsi), %zmm24
  vpaddq %zmm24, %zmm21, %zmm0
  vpmadd52huq %zmm13, %zmm0, %zmm17
  vmovdqu64 %zmm28, 3840(%r14)
  vpaddq %zmm28, %zmm28, %zmm28
  vpmadd52luq %zmm12, %zmm28, %zmm11
  vpmadd52luq %zmm13, %zmm0, %zmm14
  vpmadd52luq %zmm15, %zmm2, %zmm10
  vmovdqu64 448(%rdx), %zmm0
  vpaddq %zmm29, %zmm16, %zmm16
  vpmadd52luq %zmm13, %zmm16, %zmm10
  vpaddq 2752(%r14), %zmm24, %zmm24
  vpaddq %zmm26, %zmm26, %zmm26
  vpmadd52huq %zmm12, %zmm26, %zmm9
  vpmadd52luq %zmm2, %zmm16, %zmm31
  vmovdqu64 %zmm28, 4288(%r14)
  vpaddq %zmm21, %zmm21, %zmm21
  vpaddq %zmm21, %zmm29, %zmm21
  vpmadd52luq %zmm12, %zmm21, %zmm30
  vmovdqu64 3776(%r14), %zmm29
  vmovdqu64 %zmm26, 4352(%r14)
  vpmadd52huq %zmm12, %zmm28, %zmm22
  vmovdqu64 640(%rcx), %zmm28
  vpmadd52huq %zmm29, %zmm15, %zmm4
  vpmadd52huq %zmm13, %zmm16, %zmm7
  vpmadd52huq %zmm29, %zmm16, %zmm17
  vpmadd52luq %zmm29, %zmm16, %zmm14
  vpmadd52huq %zmm2, %zmm16, %zmm4
  vmovdqu64 2624(%r14), %zmm16
  vpmadd52luq %zmm16, %zmm29, %zmm10
  vpmadd52luq %zmm12, %zmm26, %zmm1
  vmovdqu64 384(%rdx), %zmm2
  vmovdqu64 640(%rdx), %zmm13
  vpsubq %zmm13, %zmm0, %zmm13
  vpmadd52luq %zmm29, %zmm15, %zmm31
  vpmadd52luq %zmm13, %zmm21, %zmm1
  vpmadd52huq %zmm13, %zmm5, %zmm23
  vpmadd52luq %zmm13, %zmm26, %zmm11
  vmovdqu64 576(%rdx), %zmm15
  vpmadd52huq %zmm29, %zmm16, %zmm7
  vpmadd52luq %zmm13, %zmm5, %zmm30
  vmovdqu64 320(%rcx), %zmm16
  vpsubq %zmm15, %zmm2, %zmm29
  vpaddq %zmm6, %zmm16, %zmm15
  vpaddq %zmm16, %zmm16, %zmm16
  vpaddq %zmm16, %zmm20, %zmm16
  vpmadd52luq %zmm29, %zmm21, %zmm11
  vpmadd52huq %zmm29, %zmm5, %zmm9
  vpmadd52huq %zmm29, %zmm24, %zmm23
  vpmadd52huq %zmm13, %zmm26, %zmm22
  vpmadd52luq %zmm29, %zmm24, %zmm30
  vpaddq 3520(%r14), %zmm8, %zmm26
  vpmadd52huq %zmm29, %zmm21, %zmm22
  vpmadd52huq %zmm13, %zmm21, %zmm9
  vpmadd52luq %zmm18, %zmm15, %zmm14
  vmovdqu64 256(%rcx), %zmm13
  vpmadd52huq %zmm18, %zmm15, %zmm17
  vpaddq %zmm8, %zmm13, %zmm8
  vpmadd52luq %zmm25, %zmm8, %zmm14
  vpaddq 3072(%r14), %zmm6, %zmm6
  vmovdqu64 192(%rcx), %zmm15
  vpmadd52huq %zmm25, %zmm8, %zmm17
  vpmadd52luq %zmm18, %zmm8, %zmm31
  vpaddq %zmm13, %zmm28, %zmm28
  vmovdqu64 %zmm28, 2624(%r14)
  vmovdqu64 448(%r8), %zmm13
  vpaddq %zmm28, %zmm28, %zmm28
  vpmadd52huq %zmm18, %zmm8, %zmm4
  vmovdqu64 640(%r8), %zmm8
  vpmadd52luq %zmm27, %zmm28, %zmm1
  vpmadd52luq %zmm29, %zmm5, %zmm1
  vmovdqu64 576(%rcx), %zmm29
  vpsubq %zmm8, %zmm13, %zmm8
  vpmadd52huq %zmm12, %zmm21, %zmm23
  vpmadd52huq %zmm8, %zmm16, %zmm9
  vpaddq %zmm20, %zmm15, %zmm20
  vpaddq %zmm15, %zmm29, %zmm29
  vmovdqu64 %zmm29, 3776(%r14)
  vpaddq %zmm29, %zmm29, %zmm29
  vmovdqu64 %zmm29, 2752(%r14)
  vmovdqu64 %zmm28, 2880(%r14)
  vpmadd52huq %zmm25, %zmm20, %zmm4
  vpmadd52huq %zmm27, %zmm29, %zmm22
  vpmadd52luq %zmm8, %zmm28, %zmm11
  vpmadd52luq %zmm18, %zmm20, %zmm10
  vpmadd52huq %zmm18, %zmm20, %zmm7
  vpmadd52huq %zmm27, %zmm28, %zmm9
  vpmadd52huq %zmm8, %zmm28, %zmm22
  vmovdqu64 576(%r8), %zmm18
  vpmadd52luq %zmm19, %zmm20, %zmm14
  vpmadd52luq %zmm27, %zmm29, %zmm11
  vpsubq %zmm18, %zmm3, %zmm28
  vmovdqu64 3264(%r14), %zmm29
  vpaddq 3392(%r14), %zmm15, %zmm15
  vpmadd52luq %zmm25, %zmm20, %zmm31
  vpmadd52huq %zmm28, %zmm16, %zmm22
  vpmadd52huq %zmm19, %zmm20, %zmm17
  vpmadd52huq %zmm27, %zmm16, %zmm23
  vmovdqu64 3648(%r14), %zmm20
  vpmadd52huq %zmm19, %zmm20, %zmm4
  vpmadd52huq %zmm28, %zmm6, %zmm23
  vpmadd52luq %zmm20, %zmm25, %zmm10
  vpmadd52huq %zmm28, %zmm26, %zmm9
  vpmadd52luq %zmm28, %zmm6, %zmm30
  vpmadd52luq %zmm27, %zmm16, %zmm30
  vpmadd52huq %zmm8, %zmm26, %zmm23
  vpmadd52luq %zmm8, %zmm16, %zmm1
  vpmadd52huq %zmm25, %zmm20, %zmm7
  vpmadd52luq %zmm19, %zmm20, %zmm31
  vpaddq 2752(%r14), %zmm26, %zmm20
  vmovdqu64 %zmm22, 3008(%r14)
  vpsubq %zmm9, %zmm4, %zmm22
  vpmadd52luq %zmm29, %zmm19, %zmm10
  vpmadd52luq %zmm28, %zmm26, %zmm1
  vpaddq 4288(%r14), %zmm5, %zmm25
  vmovdqu64 %zmm20, 2752(%r14)
  vpmadd52luq %zmm8, %zmm26, %zmm30
  vpsubq %zmm1, %zmm31, %zmm8
  vmovdqu64 %zmm10, 3392(%r14)
  vpmadd52huq %zmm19, %zmm29, %zmm7
  vmovdqu64 3136(%r14), %zmm19
  vmovdqu64 3584(%r14), %zmm29
  vpaddq %zmm29, %zmm19, %zmm10
  vmovdqa64 %zmm9, %zmm9
  vmovdqu64 %zmm7, 3072(%r14)
  vpsubq %zmm30, %zmm14, %zmm7
  vpaddq %zmm19, %zmm19, %zmm19
  vmovdqu64 3712(%r14), %zmm14
  vmovdqu64 %zmm25, 4416(%r14)
  vpaddq %zmm19, %zmm16, %zmm19
  vmovdqa64 %zmm1, %zmm1
  vpmadd52luq %zmm18, %zmm20, %zmm1
  vmovdqu64 %zmm30, 3264(%r14)
  vmovdqu64 2496(%r14), %zmm30
  vpmadd52huq %zmm18, %zmm20, %zmm9
  vpsubq %zmm23, %zmm17, %zmm17
  vmovdqu64 576(%rdx), %zmm18
  vpmadd52luq %zmm28, %zmm16, %zmm11
  vpmadd52huq %zmm18, %zmm25, %zmm9
  vpaddq %zmm14, %zmm26, %zmm20
  vpmadd52huq %zmm13, %zmm20, %zmm17
  vmovdqu64 2816(%r14), %zmm26
  vpaddq %zmm26, %zmm24, %zmm28
  vpaddq %zmm29, %zmm6, %zmm29
  vpmadd52luq %zmm18, %zmm25, %zmm1
  vpaddq %zmm16, %zmm15, %zmm16
  vpmadd52luq %zmm27, %zmm16, %zmm7
  vpmadd52huq %zmm3, %zmm20, %zmm22
  vpaddq %zmm26, %zmm30, %zmm18
  vmovdqu64 %zmm29, 3520(%r14)
  vpmadd52luq %zmm2, %zmm28, %zmm7
  vpaddq %zmm30, %zmm30, %zmm25
  vpaddq %zmm25, %zmm21, %zmm25
  vpaddq 2880(%r14), %zmm6, %zmm26
  vpmadd52huq %zmm2, %zmm28, %zmm17
  vmovdqu64 %zmm10, 3584(%r14)
  vpmadd52huq %zmm27, %zmm16, %zmm17
  vmovdqu64 2944(%r14), %zmm30
  vmovdqu64 %zmm28, 3648(%r14)
  vpmadd52huq %zmm27, %zmm26, %zmm22
  vpaddq 4352(%r14), %zmm24, %zmm24
  vmovdqu64 640(%rdx), %zmm28
  vpaddq %zmm30, %zmm5, %zmm5
  vmovdqu64 192(%rsi), %zmm6
  vpaddq 2560(%r14), %zmm6, %zmm6
  vmovdqu64 %zmm23, 2560(%r14)
  vmovdqu64 640(%r8), %zmm23
  vpmadd52huq %zmm2, %zmm5, %zmm22
  vpmadd52huq %zmm12, %zmm24, %zmm22
  vpmadd52luq %zmm0, %zmm5, %zmm7
  vpmadd52huq %zmm3, %zmm29, %zmm17
  vpmadd52luq %zmm23, %zmm19, %zmm1
  vpmadd52luq %zmm2, %zmm5, %zmm8
  vpaddq %zmm21, %zmm6, %zmm21
  vpmadd52luq %zmm3, %zmm29, %zmm7
  vpbroadcastq 320(%rax), %zmm29
  vpsubq %zmm31, %zmm29, %zmm29
  vpmadd52huq %zmm0, %zmm21, %zmm22
  vpmadd52luq %zmm12, %zmm24, %zmm8
  vpmadd52huq %zmm0, %zmm5, %zmm17
  vpmadd52huq %zmm12, %zmm21, %zmm17
  vpsllq $5, %zmm17, %zmm17
  vpmadd52huq %zmm28, %zmm25, %zmm9
  vmovdqu64 192(%rdx), %zmm31
  vpmadd52huq %zmm13, %zmm16, %zmm22
  vpmadd52luq %zmm28, %zmm25, %zmm1
  vpaddq %zmm17, %zmm1, %zmm17
  vmovdqu64 2688(%r14), %zmm1
  vpaddq %zmm1, %zmm6, %zmm1
  vmovdqu64 3456(%r14), %zmm6
  vpaddq %zmm6, %zmm15, %zmm6
  vpmadd52luq %zmm12, %zmm21, %zmm7
  vmovdqu64 4224(%r14), %zmm15
  vmovdqu64 %zmm17, 4224(%r14)
  vpmadd52huq %zmm23, %zmm19, %zmm9
  vmovdqu64 4096(%r14), %zmm17
  vpmadd52huq %zmm31, %zmm18, %zmm17
  vmovdqu64 %zmm18, 4096(%r14)
  vpmadd52luq %zmm31, %zmm18, %zmm15
  vpmadd52luq %zmm13, %zmm20, %zmm7
  vpmadd52luq %zmm27, %zmm26, %zmm8
  vmovdqu64 %zmm7, 4288(%r14)
  vmovdqu64 256(%rdx), %zmm18
  vpmadd52luq %zmm0, %zmm21, %zmm8
  vpsllq $4, %zmm9, %zmm31
  vmovdqu64 192(%r8), %zmm7
  vpmadd52luq %zmm7, %zmm10, %zmm15
  vpmadd52luq %zmm3, %zmm20, %zmm8
  vmovdqu64 256(%r8), %zmm9
  vpmadd52huq %zmm7, %zmm10, %zmm17
  vmovdqu64 320(%rdx), %zmm7
  vmovdqu64 3328(%r14), %zmm10
  vpaddq %zmm10, %zmm14, %zmm14
  vpmadd52luq %zmm9, %zmm14, %zmm15
  vpmadd52huq %zmm9, %zmm14, %zmm17
  vpbroadcastq 352(%rax), %zmm9
  vpsubq %zmm4, %zmm9, %zmm4
  vmovdqu64 2432(%r14), %zmm9
  vpaddq %zmm9, %zmm30, %zmm30
  vpmadd52huq %zmm18, %zmm30, %zmm17
  vpmadd52luq %zmm18, %zmm30, %zmm15
  vmovdqu64 320(%r8), %zmm18
  vpmadd52huq %zmm18, %zmm6, %zmm17
  vpmadd52huq %zmm7, %zmm1, %zmm17
  vpmadd52luq %zmm13, %zmm16, %zmm8
  vpsllq $5, %zmm17, %zmm17
  vpaddq %zmm17, %zmm8, %zmm17
  vpmadd52luq %zmm7, %zmm1, %zmm15
  vpmadd52luq %zmm18, %zmm6, %zmm15
  vpaddq 4160(%r14), %zmm9, %zmm8
  vmovdqa64 %zmm11, %zmm9
  vpaddq %zmm31, %zmm15, %zmm31
  vmovdqu64 576(%rdx), %zmm15
  vmovdqu64 %zmm17, 2880(%r14)
  vpaddq 2624(%r14), %zmm10, %zmm17
  vmovdqu64 3008(%r14), %zmm10
  vpmadd52luq %zmm15, %zmm25, %zmm9
  vpmadd52huq %zmm15, %zmm25, %zmm10
  vpaddq %zmm17, %zmm17, %zmm25
  vpmadd52luq %zmm23, %zmm25, %zmm9
  vpmadd52huq %zmm23, %zmm25, %zmm10
  vpaddq %zmm8, %zmm8, %zmm23
  vmovdqu64 192(%r8), %zmm25
  vpmadd52luq %zmm28, %zmm23, %zmm9
  vpmadd52huq %zmm28, %zmm23, %zmm10
  vmovdqu64 576(%r8), %zmm23
  vpmadd52luq %zmm23, %zmm19, %zmm9
  vpsllq $5, %zmm22, %zmm22
  vpaddq %zmm22, %zmm9, %zmm22
  vmovdqu64 3904(%r14), %zmm28
  vmovdqu64 3520(%r14), %zmm9
  vpsubq %zmm28, %zmm29, %zmm29
  vpmadd52huq %zmm23, %zmm19, %zmm10
  vmovdqu64 %zmm22, 3328(%r14)
  vmovdqu64 3200(%r14), %zmm19
  vmovdqu64 256(%r8), %zmm22
  vmovdqu64 192(%rdx), %zmm23
  vmovdqu64 %zmm31, 3200(%r14)
  vmovdqu64 256(%rdx), %zmm31
  vmovdqu64 %zmm14, 2624(%r14)
  vpsubq %zmm19, %zmm4, %zmm4
  vpmadd52huq %zmm31, %zmm1, %zmm19
  vpmadd52luq %zmm31, %zmm1, %zmm28
  vpmadd52luq %zmm25, %zmm14, %zmm28
  vpmadd52huq %zmm18, %zmm9, %zmm19
  vpmadd52huq %zmm25, %zmm14, %zmm19
  vpmadd52huq %zmm23, %zmm30, %zmm19
  vpmadd52luq %zmm22, %zmm6, %zmm28
  vpmadd52luq %zmm9, %zmm18, %zmm28
  vpmadd52luq %zmm23, %zmm30, %zmm28
  vpsllq $4, %zmm10, %zmm10
  vmovdqu64 3648(%r14), %zmm14
  vpmadd52luq %zmm14, %zmm7, %zmm28
  vpaddq %zmm10, %zmm28, %zmm28
  vmovdqu64 %zmm28, 2432(%r14)
  vmovdqu64 3392(%r14), %zmm28
  vpsubq %zmm11, %zmm28, %zmm10
  vpbroadcastq 256(%rax), %zmm11
  vpmadd52huq %zmm22, %zmm6, %zmm19
  vpsubq %zmm28, %zmm11, %zmm28
  vmovdqu64 %zmm30, 3904(%r14)
  vpmadd52luq %zmm3, %zmm16, %zmm10
  vmovdqu64 3072(%r14), %zmm30
  vpmadd52luq %zmm2, %zmm21, %zmm10
  vpsubq 3008(%r14), %zmm30, %zmm11
  vpmadd52huq %zmm2, %zmm21, %zmm11
  vmovdqu64 2752(%r14), %zmm21
  vpmadd52huq %zmm3, %zmm16, %zmm11
  vmovdqu64 0(%rdx), %zmm16
  vpmadd52luq %zmm13, %zmm26, %zmm10
  vpmadd52huq %zmm16, %zmm8, %zmm4
  vpmadd52huq %zmm7, %zmm14, %zmm19
  vpmadd52huq %zmm27, %zmm21, %zmm11
  vpbroadcastq 288(%rax), %zmm2
  vmovdqu64 4416(%r14), %zmm3
  vpsubq %zmm30, %zmm2, %zmm30
  vpmadd52huq %zmm13, %zmm26, %zmm11
  vmovdqu64 0(%r8), %zmm2
  vpmadd52luq %zmm0, %zmm24, %zmm10
  vpmadd52luq %zmm3, %zmm12, %zmm10
  vpmadd52huq %zmm2, %zmm17, %zmm4
  vpmadd52huq %zmm12, %zmm3, %zmm11
  vpsllq $5, %zmm19, %zmm19
  vpmadd52luq %zmm21, %zmm27, %zmm10
  vpmadd52huq %zmm0, %zmm24, %zmm11
  vmovdqu64 128(%r8), %zmm27
  vmovdqu64 3776(%r14), %zmm0
  vpaddq 3456(%r14), %zmm0, %zmm0
  vpmadd52luq %zmm16, %zmm8, %zmm29
  vpsllq $4, %zmm11, %zmm8
  vpaddq %zmm19, %zmm10, %zmm19
  vmovdqu64 %zmm19, 3456(%r14)
  vmovdqu64 3840(%r14), %zmm19
  vmovdqu64 128(%rdx), %zmm10
  vpmadd52luq %zmm2, %zmm17, %zmm29
  vmovdqu64 4096(%r14), %zmm17
  vmovdqu64 3584(%r14), %zmm11
  vpaddq 2688(%r14), %zmm19, %zmm19
  vpmadd52luq %zmm27, %zmm11, %zmm29
  vpmadd52luq %zmm10, %zmm17, %zmm29
  vmovdqu64 64(%rdx), %zmm12
  vpmadd52luq %zmm12, %zmm19, %zmm29
  vmovdqu64 64(%r8), %zmm13
  vpmadd52luq %zmm13, %zmm0, %zmm29
  vpaddq %zmm8, %zmm29, %zmm29
  vmovdqu64 %zmm29, 3072(%r14)
  vmovdqu64 3968(%r14), %zmm29
  vpsubq %zmm29, %zmm30, %zmm30
  vpmadd52huq %zmm25, %zmm6, %zmm29
  vpmadd52huq %zmm7, %zmm5, %zmm29
  vmovdqu64 4032(%r14), %zmm8
  vpmadd52huq %zmm12, %zmm19, %zmm4
  vpsubq %zmm8, %zmm28, %zmm28
  vpmadd52luq %zmm25, %zmm6, %zmm8
  vpmadd52luq %zmm23, %zmm1, %zmm8
  vpmadd52luq %zmm18, %zmm20, %zmm8
  vpmadd52luq %zmm7, %zmm5, %zmm8
  vmovdqu64 576(%r8), %zmm25
  vpmadd52huq %zmm16, %zmm19, %zmm30
  vpbroadcastq Lu_constants+384(%rip), %zmm5
  vmovdqu64 2560(%r14), %zmm6
  vpmadd52huq %zmm13, %zmm11, %zmm30
  vpmadd52luq %zmm13, %zmm11, %zmm28
  vpmadd52huq %zmm22, %zmm9, %zmm29
  vmovdqu64 3904(%r14), %zmm7
  vpmadd52huq %zmm13, %zmm0, %zmm4
  vpmadd52huq %zmm15, %zmm24, %zmm6
  vmovdqu64 3072(%r14), %zmm13
  vpmadd52huq %zmm10, %zmm17, %zmm4
  vpmadd52huq %zmm25, %zmm26, %zmm6
  vpmadd52huq %zmm23, %zmm1, %zmm29
  vmovdqu64 3264(%r14), %zmm23
  vpmadd52luq %zmm25, %zmm26, %zmm23
  vpmadd52luq %zmm15, %zmm24, %zmm23
  vpsrlq $47, %zmm13, %zmm24
  vpmadd52huq %zmm12, %zmm17, %zmm30
  vmovdqu64 640(%rdx), %zmm25
  vpmadd52huq %zmm31, %zmm14, %zmm29
  vmovdqu64 2624(%r14), %zmm26
  vpbroadcastq Lu_constants+288(%rip), %zmm1
  vpmadd52huq %zmm25, %zmm3, %zmm6
  vmovdqu64 640(%r8), %zmm15
  vpmadd52luq %zmm31, %zmm14, %zmm8
  vpmadd52luq %zmm22, %zmm9, %zmm8
  vpmadd52huq %zmm18, %zmm20, %zmm29
  vpmadd52huq %zmm15, %zmm21, %zmm6
  vpmadd52luq %zmm12, %zmm17, %zmm28
  vpmadd52huq %zmm27, %zmm11, %zmm4
  vpmadd52luq %zmm15, %zmm21, %zmm23
  vmovdqu64 2432(%r14), %zmm17
  vpmadd52huq %zmm27, %zmm26, %zmm30
  vmovdqu64 3328(%r14), %zmm18
  vpsrlq $48, %zmm18, %zmm20
  vpsllq $5, %zmm29, %zmm21
  vpternlogq $234, 544(%rax){1to8}, %zmm5, %zmm13
  vmovdqu64 2880(%r14), %zmm22
  vmovdqu64 4224(%r14), %zmm29
  vpmadd52luq %zmm25, %zmm3, %zmm23
  vpaddq %zmm21, %zmm23, %zmm21
  vpsrlq $48, %zmm21, %zmm23
  vpmadd52huq %zmm2, %zmm0, %zmm30
  vpmadd52huq %zmm10, %zmm7, %zmm30
  vpsllq $5, %zmm30, %zmm25
  vpaddq 4288(%r14), %zmm25, %zmm25
  vpternlogq $234, 448(%rax){1to8}, %zmm1, %zmm18
  vmovdqu64 3200(%r14), %zmm30
  vpsrlq $47, %zmm25, %zmm31
  vpsrlq $48, %zmm29, %zmm3
  vpternlogq $234, 704(%rax){1to8}, %zmm1, %zmm29
  vpsrlq $47, %zmm17, %zmm9
  vpsrlq $47, %zmm22, %zmm11
  vpsllq $5, %zmm4, %zmm4
  vpmadd52luq %zmm2, %zmm0, %zmm28
  vmovdqu64 3456(%r14), %zmm0
  vpaddq %zmm31, %zmm29, %zmm29
  vpternlogq $234, 608(%rax){1to8}, %zmm1, %zmm21
  vmovdqu64 %zmm29, 64(%rdi)
  vpsllq $4, %zmm6, %zmm29
  vpaddq %zmm11, %zmm18, %zmm18
  vmovdqu64 %zmm18, 0(%rdi)
  vpternlogq $234, 416(%rax){1to8}, %zmm5, %zmm22
  vpsrlq $47, %zmm30, %zmm18
  vpternlogq $234, 480(%rax){1to8}, %zmm5, %zmm17
  vpaddq %zmm18, %zmm22, %zmm18
  vpaddq %zmm20, %zmm17, %zmm17
  vpsrlq $48, %zmm0, %zmm20
  vpaddq %zmm20, %zmm13, %zmm20
  vmovdqu64 %zmm20, 640(%rdi)
  vpternlogq $234, 512(%rax){1to8}, %zmm1, %zmm0
  vpaddq %zmm9, %zmm0, %zmm20
  vmovdqu64 %zmm20, 192(%rdi)
  vpmadd52luq %zmm26, %zmm27, %zmm28
  vmovdqu64 %zmm18, 256(%rdi)
  vmovdqu64 %zmm17, 448(%rdi)
  vpmadd52luq %zmm7, %zmm10, %zmm28
  vpmadd52luq %zmm16, %zmm19, %zmm28
  vpternlogq $234, 672(%rax){1to8}, %zmm5, %zmm25
  vpternlogq $234, 384(%rax){1to8}, %zmm5, %zmm30
  vpaddq %zmm3, %zmm30, %zmm16
  vpaddq %zmm4, %zmm8, %zmm17
  vpsrlq $47, %zmm17, %zmm18
  vpternlogq $234, 576(%rax){1to8}, %zmm5, %zmm17
  vpaddq %zmm29, %zmm28, %zmm19
  vpsrlq $47, %zmm19, %zmm20
  vpternlogq $234, 640(%rax){1to8}, %zmm5, %zmm19
  vpaddq %zmm24, %zmm17, %zmm17
  vmovdqu64 %zmm17, 384(%rdi)
  vmovdqu64 %zmm16, 512(%rdi)
  vpaddq %zmm18, %zmm21, %zmm16
  vmovdqu64 %zmm16, 128(%rdi)
  vpaddq %zmm20, %zmm25, %zmm16
  vpaddq %zmm23, %zmm19, %zmm17
  vmovdqu64 %zmm17, 576(%rdi)
  vmovdqu64 %zmm16, 320(%rdi)
  ret
  .p2align 4
Lu_ifma521wide11:
  vmovdqu64 512(%rsi), %zmm0
  vpaddq 512(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 512(%rdi)
  vmovdqu64 256(%rsi), %zmm0
  vpaddq 256(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 256(%rdi)
  vmovdqu64 0(%rsi), %zmm0
  vpaddq 0(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 0(%rdi)
  vmovdqu64 448(%rsi), %zmm0
  vpaddq 448(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 448(%rdi)
  vmovdqu64 192(%rsi), %zmm0
  vpaddq 192(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 192(%rdi)
  vmovdqu64 640(%rsi), %zmm0
  vpaddq 640(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 640(%rdi)
  vmovdqu64 384(%rsi), %zmm0
  vpaddq 384(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 384(%rdi)
  vmovdqu64 128(%rsi), %zmm0
  vpaddq 128(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 128(%rdi)
  vmovdqu64 576(%rsi), %zmm0
  vpaddq 576(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 576(%rdi)
  vmovdqu64 320(%rsi), %zmm0
  vpaddq 320(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rdi)
  vmovdqu64 64(%rsi), %zmm0
  vpaddq 64(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 64(%rdi)
  ret
  .p2align 4
Lu_ifma521wide12:
  vpbroadcastq Lu_constants+464(%rip), %zmm0
  vmovdqu64 512(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm2
  vmovdqu64 512(%rdx), %zmm3
  vpsubq %zmm3, %zmm2, %zmm2
  vmovdqu64 %zmm2, 512(%rdi)
  vpaddq %zmm1, %zmm3, %zmm1
  vmovdqu64 %zmm1, 512(%rbx)
  vmovdqu64 256(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm2
  vmovdqu64 256(%rdx), %zmm3
  vpsubq %zmm3, %zmm2, %zmm2
  vmovdqu64 %zmm2, 256(%rdi)
  vpaddq %zmm1, %zmm3, %zmm1
  vmovdqu64 %zmm1, 256(%rbx)
  vpbroadcastq Lu_constants+312(%rip), %zmm1
  vmovdqu64 0(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm3
  vmovdqu64 0(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 0(%rdi)
  vpaddq %zmm2, %zmm4, %zmm2
  vmovdqu64 %zmm2, 0(%rbx)
  vmovdqu64 448(%rsi), %zmm2
  vpaddq %zmm2, %zmm0, %zmm3
  vmovdqu64 448(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 448(%rdi)
  vpaddq %zmm2, %zmm4, %zmm2
  vmovdqu64 %zmm2, 448(%rbx)
  vmovdqu64 192(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm3
  vmovdqu64 192(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 192(%rdi)
  vpaddq %zmm2, %zmm4, %zmm2
  vmovdqu64 %zmm2, 192(%rbx)
  vmovdqu64 640(%rsi), %zmm2
  vpaddq %zmm2, %zmm0, %zmm3
  vmovdqu64 640(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 640(%rdi)
  vpaddq %zmm2, %zmm4, %zmm2
  vmovdqu64 %zmm2, 640(%rbx)
  vmovdqu64 384(%rsi), %zmm2
  vpaddq %zmm2, %zmm0, %zmm3
  vmovdqu64 384(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 384(%rdi)
  vpaddq %zmm2, %zmm4, %zmm2
  vmovdqu64 %zmm2, 384(%rbx)
  vmovdqu64 128(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm3
  vmovdqu64 128(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 128(%rdi)
  vpaddq %zmm2, %zmm4, %zmm2
  vmovdqu64 %zmm2, 128(%rbx)
  vmovdqu64 576(%rsi), %zmm2
  vpaddq %zmm2, %zmm0, %zmm3
  vmovdqu64 576(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 576(%rdi)
  vpaddq %zmm2, %zmm4, %zmm2
  vmovdqu64 %zmm2, 576(%rbx)
  vmovdqu64 320(%rsi), %zmm2
  vpaddq %zmm2, %zmm0, %zmm0
  vmovdqu64 320(%rdx), %zmm3
  vpsubq %zmm3, %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rdi)
  vpaddq %zmm2, %zmm3, %zmm0
  vmovdqu64 %zmm0, 320(%rbx)
  vmovdqu64 64(%rsi), %zmm0
  vpaddq %zmm0, %zmm1, %zmm1
  vmovdqu64 64(%rdx), %zmm2
  vpsubq %zmm2, %zmm1, %zmm1
  vmovdqu64 %zmm1, 64(%rdi)
  vpaddq %zmm0, %zmm2, %zmm0
  vmovdqu64 %zmm0, 64(%rbx)
  ret
  .p2align 4
Lu_ifma521wide13:
  vmovdqu64 512(%rsi), %zmm0
  vpaddq %zmm0, %zmm0, %zmm0
  vmovdqu64 %zmm0, 512(%rdi)
  vmovdqu64 256(%rsi), %zmm0
  vpaddq %zmm0, %zmm0, %zmm0
  vmovdqu64 %zmm0, 256(%rdi)
  vmovdqu64 0(%rsi), %zmm0
  vpaddq %zmm0, %zmm0, %zmm0
  vmovdqu64 %zmm0, 0(%rdi)
  vmovdqu64 448(%rsi), %zmm0
  vpaddq %zmm0, %zmm0, %zmm0
  vmovdqu64 %zmm0, 448(%rdi)
  vmovdqu64 192(%rsi), %zmm0
  vpaddq %zmm0, %zmm0, %zmm0
  vmovdqu64 %zmm0, 192(%rdi)
  vmovdqu64 640(%rsi), %zmm0
  vpaddq %zmm0, %zmm0, %zmm0
  vmovdqu64 %zmm0, 640(%rdi)
  vmovdqu64 384(%rsi), %zmm0
  vpaddq %zmm0, %zmm0, %zmm0
  vmovdqu64 %zmm0, 384(%rdi)
  vmovdqu64 128(%rsi), %zmm0
  vpaddq %zmm0, %zmm0, %zmm0
  vmovdqu64 %zmm0, 128(%rdi)
  vmovdqu64 576(%rsi), %zmm0
  vpaddq %zmm0, %zmm0, %zmm0
  vmovdqu64 %zmm0, 576(%rdi)
  vmovdqu64 320(%rsi), %zmm0
  vpaddq %zmm0, %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rdi)
  vmovdqu64 64(%rsi), %zmm0
  vpaddq %zmm0, %zmm0, %zmm0
  vmovdqu64 %zmm0, 64(%rdi)
  ret
  .p2align 4
Lu_ifma521wide14:
  vpbroadcastq Lu_constants+1840(%rip), %zmm0
  vmovdqu64 512(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vmovdqu64 512(%rdx), %zmm2
  vpsubq %zmm2, %zmm0, %zmm0
  vmovdqu64 %zmm0, 512(%rdi)
  vpaddq %zmm1, %zmm2, %zmm0
  vmovdqu64 %zmm0, 512(%rbx)
  vpbroadcastq Lu_constants+1848(%rip), %zmm0
  vmovdqu64 256(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm2
  vmovdqu64 256(%rdx), %zmm3
  vpsubq %zmm3, %zmm2, %zmm2
  vmovdqu64 %zmm2, 256(%rdi)
  vpaddq %zmm1, %zmm3, %zmm1
  vmovdqu64 %zmm1, 256(%rbx)
  vpbroadcastq Lu_constants+1856(%rip), %zmm1
  vmovdqu64 0(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm1
  vmovdqu64 0(%rdx), %zmm3
  vpsubq %zmm3, %zmm1, %zmm1
  vmovdqu64 %zmm1, 0(%rdi)
  vpaddq %zmm2, %zmm3, %zmm1
  vmovdqu64 %zmm1, 0(%rbx)
  vpbroadcastq Lu_constants+1864(%rip), %zmm1
  vmovdqu64 448(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm1
  vmovdqu64 448(%rdx), %zmm3
  vpsubq %zmm3, %zmm1, %zmm1
  vmovdqu64 %zmm1, 448(%rdi)
  vpaddq %zmm2, %zmm3, %zmm1
  vmovdqu64 %zmm1, 448(%rbx)
  vpbroadcastq Lu_constants+880(%rip), %zmm1
  vmovdqu64 192(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm1
  vmovdqu64 192(%rdx), %zmm3
  vpsubq %zmm3, %zmm1, %zmm1
  vmovdqu64 %zmm1, 192(%rdi)
  vpaddq %zmm2, %zmm3, %zmm1
  vmovdqu64 %zmm1, 192(%rbx)
  vpbroadcastq Lu_constants+1824(%rip), %zmm1
  vmovdqu64 640(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm1
  vmovdqu64 640(%rdx), %zmm3
  vpsubq %zmm3, %zmm1, %zmm1
  vmovdqu64 %zmm1, 640(%rdi)
  vpaddq %zmm2, %zmm3, %zmm1
  vmovdqu64 %zmm1, 640(%rbx)
  vmovdqu64 384(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vmovdqu64 384(%rdx), %zmm2
  vpsubq %zmm2, %zmm0, %zmm0
  vmovdqu64 %zmm0, 384(%rdi)
  vpaddq %zmm1, %zmm2, %zmm0
  vmovdqu64 %zmm0, 384(%rbx)
  vpbroadcastq Lu_constants+280(%rip), %zmm0
  vmovdqu64 128(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vmovdqu64 128(%rdx), %zmm2
  vpsubq %zmm2, %zmm0, %zmm0
  vmovdqu64 %zmm0, 128(%rdi)
  vpaddq %zmm1, %zmm2, %zmm0
  vmovdqu64 %zmm0, 128(%rbx)
  vpbroadcastq Lu_constants+1872(%rip), %zmm0
  vmovdqu64 576(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vmovdqu64 576(%rdx), %zmm2
  vpsubq %zmm2, %zmm0, %zmm0
  vmovdqu64 %zmm0, 576(%rdi)
  vpaddq %zmm1, %zmm2, %zmm0
  vmovdqu64 %zmm0, 576(%rbx)
  vpbroadcastq Lu_constants+464(%rip), %zmm0
  vmovdqu64 320(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vmovdqu64 320(%rdx), %zmm2
  vpsubq %zmm2, %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rdi)
  vpaddq %zmm1, %zmm2, %zmm0
  vmovdqu64 %zmm0, 320(%rbx)
  vpbroadcastq Lu_constants+1880(%rip), %zmm0
  vmovdqu64 64(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vmovdqu64 64(%rdx), %zmm2
  vpsubq %zmm2, %zmm0, %zmm0
  vmovdqu64 %zmm0, 64(%rdi)
  vpaddq %zmm1, %zmm2, %zmm0
  vmovdqu64 %zmm0, 64(%rbx)
  ret
  .p2align 4
Lu_ifma521wide15:
  vpbroadcastq Lu_constants+1840(%rip), %zmm0
  vpaddq 512(%rsi), %zmm0, %zmm0
  vpsubq 512(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 512(%rdi)
  vpbroadcastq Lu_constants+1848(%rip), %zmm0
  vpaddq 256(%rsi), %zmm0, %zmm1
  vpsubq 256(%rdx), %zmm1, %zmm1
  vmovdqu64 %zmm1, 256(%rdi)
  vpbroadcastq Lu_constants+1856(%rip), %zmm1
  vpaddq 0(%rsi), %zmm1, %zmm1
  vpsubq 0(%rdx), %zmm1, %zmm1
  vmovdqu64 %zmm1, 0(%rdi)
  vpbroadcastq Lu_constants+1864(%rip), %zmm1
  vpaddq 448(%rsi), %zmm1, %zmm1
  vpsubq 448(%rdx), %zmm1, %zmm1
  vmovdqu64 %zmm1, 448(%rdi)
  vpbroadcastq Lu_constants+880(%rip), %zmm1
  vpaddq 192(%rsi), %zmm1, %zmm1
  vpsubq 192(%rdx), %zmm1, %zmm1
  vmovdqu64 %zmm1, 192(%rdi)
  vpbroadcastq Lu_constants+1824(%rip), %zmm1
  vpaddq 640(%rsi), %zmm1, %zmm1
  vpsubq 640(%rdx), %zmm1, %zmm1
  vmovdqu64 %zmm1, 640(%rdi)
  vpaddq 384(%rsi), %zmm0, %zmm0
  vpsubq 384(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 384(%rdi)
  vpbroadcastq Lu_constants+280(%rip), %zmm0
  vpaddq 128(%rsi), %zmm0, %zmm0
  vpsubq 128(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 128(%rdi)
  vpbroadcastq Lu_constants+1872(%rip), %zmm0
  vpaddq 576(%rsi), %zmm0, %zmm0
  vpsubq 576(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 576(%rdi)
  vpbroadcastq Lu_constants+464(%rip), %zmm0
  vpaddq 320(%rsi), %zmm0, %zmm0
  vpsubq 320(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rdi)
  vpbroadcastq Lu_constants+1880(%rip), %zmm0
  vpaddq 64(%rsi), %zmm0, %zmm0
  vpsubq 64(%rdx), %zmm0, %zmm0
  vmovdqu64 %zmm0, 64(%rdi)
  ret
  .p2align 4
Lu_ifma521wide16:
  vpbroadcastq Lu_constants+584(%rip), %zmm0
  vpaddq 512(%rsi), %zmm0, %zmm0
  vmovdqu64 %zmm0, 512(%rdi)
  vpbroadcastq Lu_constants+400(%rip), %zmm0
  vpaddq 256(%rsi), %zmm0, %zmm1
  vmovdqu64 %zmm1, 256(%rdi)
  vpbroadcastq Lu_constants+592(%rip), %zmm1
  vpaddq 0(%rsi), %zmm1, %zmm1
  vmovdqu64 %zmm1, 0(%rdi)
  vpbroadcastq Lu_constants+600(%rip), %zmm1
  vpaddq 448(%rsi), %zmm1, %zmm1
  vmovdqu64 %zmm1, 448(%rdi)
  vpbroadcastq Lu_constants+608(%rip), %zmm1
  vpaddq 192(%rsi), %zmm1, %zmm1
  vmovdqu64 %zmm1, 192(%rdi)
  vpbroadcastq Lu_constants+432(%rip), %zmm1
  vpaddq 640(%rsi), %zmm1, %zmm1
  vmovdqu64 %zmm1, 640(%rdi)
  vpaddq 384(%rsi), %zmm0, %zmm0
  vmovdqu64 %zmm0, 384(%rdi)
  vpbroadcastq Lu_constants+328(%rip), %zmm0
  vpaddq 128(%rsi), %zmm0, %zmm0
  vmovdqu64 %zmm0, 128(%rdi)
  vpbroadcastq Lu_constants+440(%rip), %zmm0
  vpaddq 576(%rsi), %zmm0, %zmm0
  vmovdqu64 %zmm0, 576(%rdi)
  vpbroadcastq Lu_constants+384(%rip), %zmm0
  vpaddq 320(%rsi), %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rdi)
  vpbroadcastq Lu_constants+616(%rip), %zmm0
  vpaddq 64(%rsi), %zmm0, %zmm0
  vmovdqu64 %zmm0, 64(%rdi)
  ret
  .p2align 4
Lu_ifma521wide17:
  vpbroadcastq Lu_constants+456(%rip), %zmm0
  vmovdqu64 512(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm2
  vpaddq %zmm1, %zmm2, %zmm2
  vmovdqu64 512(%rdx), %zmm3
  vpsubq %zmm3, %zmm2, %zmm2
  vpsubq %zmm3, %zmm2, %zmm2
  vmovdqu64 %zmm2, 512(%rdi)
  vpaddq Lu_constants+1840(%rip){1to8}, %zmm1, %zmm1
  vpsubq %zmm3, %zmm1, %zmm1
  vmovdqu64 %zmm1, 512(%rbx)
  vmovdqu64 256(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm2
  vpaddq %zmm1, %zmm2, %zmm2
  vmovdqu64 256(%rdx), %zmm3
  vpsubq %zmm3, %zmm2, %zmm2
  vpsubq %zmm3, %zmm2, %zmm2
  vmovdqu64 %zmm2, 256(%rdi)
  vpbroadcastq Lu_constants+1848(%rip), %zmm2
  vpaddq %zmm2, %zmm1, %zmm1
  vpsubq %zmm3, %zmm1, %zmm1
  vmovdqu64 %zmm1, 256(%rbx)
  vpbroadcastq Lu_constants+328(%rip), %zmm1
  vmovdqu64 0(%rsi), %zmm3
  vpaddq %zmm3, %zmm1, %zmm4
  vpaddq %zmm3, %zmm4, %zmm4
  vmovdqu64 0(%rdx), %zmm5
  vpsubq %zmm5, %zmm4, %zmm4
  vpsubq %zmm5, %zmm4, %zmm4
  vmovdqu64 %zmm4, 0(%rdi)
  vpaddq Lu_constants+1856(%rip){1to8}, %zmm3, %zmm3
  vpsubq %zmm5, %zmm3, %zmm3
  vmovdqu64 %zmm3, 0(%rbx)
  vmovdqu64 448(%rsi), %zmm3
  vpaddq %zmm3, %zmm0, %zmm4
  vpaddq %zmm3, %zmm4, %zmm4
  vmovdqu64 448(%rdx), %zmm5
  vpsubq %zmm5, %zmm4, %zmm4
  vpsubq %zmm5, %zmm4, %zmm4
  vmovdqu64 %zmm4, 448(%rdi)
  vpaddq Lu_constants+1864(%rip){1to8}, %zmm3, %zmm3
  vpsubq %zmm5, %zmm3, %zmm3
  vmovdqu64 %zmm3, 448(%rbx)
  vmovdqu64 192(%rsi), %zmm3
  vpaddq %zmm3, %zmm1, %zmm4
  vpaddq %zmm3, %zmm4, %zmm4
  vmovdqu64 192(%rdx), %zmm5
  vpsubq %zmm5, %zmm4, %zmm4
  vpsubq %zmm5, %zmm4, %zmm4
  vmovdqu64 %zmm4, 192(%rdi)
  vpaddq Lu_constants+880(%rip){1to8}, %zmm3, %zmm3
  vpsubq %zmm5, %zmm3, %zmm3
  vmovdqu64 %zmm3, 192(%rbx)
  vmovdqu64 640(%rsi), %zmm3
  vpaddq %zmm3, %zmm0, %zmm4
  vpaddq %zmm3, %zmm4, %zmm4
  vmovdqu64 640(%rdx), %zmm5
  vpsubq %zmm5, %zmm4, %zmm4
  vpsubq %zmm5, %zmm4, %zmm4
  vmovdqu64 %zmm4, 640(%rdi)
  vpaddq Lu_constants+1824(%rip){1to8}, %zmm3, %zmm3
  vpsubq %zmm5, %zmm3, %zmm3
  vmovdqu64 %zmm3, 640(%rbx)
  vmovdqu64 384(%rsi), %zmm3
  vpaddq %zmm3, %zmm0, %zmm4
  vpaddq %zmm3, %zmm4, %zmm4
  vmovdqu64 384(%rdx), %zmm5
  vpsubq %zmm5, %zmm4, %zmm4
  vpsubq %zmm5, %zmm4, %zmm4
  vmovdqu64 %zmm4, 384(%rdi)
  vpaddq %zmm3, %zmm2, %zmm2
  vpsubq %zmm5, %zmm2, %zmm2
  vmovdqu64 %zmm2, 384(%rbx)
  vmovdqu64 128(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm3
  vpaddq %zmm2, %zmm3, %zmm3
  vmovdqu64 128(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 128(%rdi)
  vpaddq Lu_constants+280(%rip){1to8}, %zmm2, %zmm2
  vpsubq %zmm4, %zmm2, %zmm2
  vmovdqu64 %zmm2, 128(%rbx)
  vmovdqu64 576(%rsi), %zmm2
  vpaddq %zmm2, %zmm0, %zmm3
  vpaddq %zmm2, %zmm3, %zmm3
  vmovdqu64 576(%rdx), %zmm4
  vpsubq %zmm4, %zmm3, %zmm3
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 576(%rdi)
  vpaddq Lu_constants+1872(%rip){1to8}, %zmm2, %zmm2
  vpsubq %zmm4, %zmm2, %zmm2
  vmovdqu64 %zmm2, 576(%rbx)
  vmovdqu64 320(%rsi), %zmm2
  vpaddq %zmm2, %zmm0, %zmm0
  vpaddq %zmm2, %zmm0, %zmm0
  vmovdqu64 320(%rdx), %zmm3
  vpsubq %zmm3, %zmm0, %zmm0
  vpsubq %zmm3, %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rdi)
  vpaddq Lu_constants+464(%rip){1to8}, %zmm2, %zmm0
  vpsubq %zmm3, %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rbx)
  vmovdqu64 64(%rsi), %zmm0
  vpaddq %zmm0, %zmm1, %zmm1
  vpaddq %zmm0, %zmm1, %zmm1
  vmovdqu64 64(%rdx), %zmm2
  vpsubq %zmm2, %zmm1, %zmm1
  vpsubq %zmm2, %zmm1, %zmm1
  vmovdqu64 %zmm1, 64(%rdi)
  vpaddq Lu_constants+1880(%rip){1to8}, %zmm0, %zmm0
  vpsubq %zmm2, %zmm0, %zmm0
  vmovdqu64 %zmm0, 64(%rbx)
  ret
  .p2align 4
Lu_ifma521wide18:
  vpbroadcastq Lu_constants+672(%rip), %zmm0
  vmovdqu64 512(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vmovdqu64 512(%rdx), %zmm2
  vpaddq %zmm2, %zmm0, %zmm0
  vmovdqu64 %zmm0, 512(%rdi)
  vpbroadcastq Lu_constants+464(%rip), %zmm0
  vpaddq %zmm0, %zmm2, %zmm2
  vpsubq %zmm1, %zmm2, %zmm1
  vmovdqu64 %zmm1, 512(%rbx)
  vpbroadcastq Lu_constants+680(%rip), %zmm1
  vmovdqu64 256(%rsi), %zmm2
  vpaddq %zmm2, %zmm1, %zmm3
  vmovdqu64 256(%rdx), %zmm4
  vpaddq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 256(%rdi)
  vpaddq %zmm4, %zmm0, %zmm3
  vpsubq %zmm2, %zmm3, %zmm2
  vmovdqu64 %zmm2, 256(%rbx)
  vpbroadcastq Lu_constants+688(%rip), %zmm2
  vmovdqu64 0(%rsi), %zmm3
  vpaddq %zmm3, %zmm2, %zmm2
  vmovdqu64 0(%rdx), %zmm4
  vpaddq %zmm4, %zmm2, %zmm2
  vmovdqu64 %zmm2, 0(%rdi)
  vpbroadcastq Lu_constants+312(%rip), %zmm2
  vpaddq %zmm2, %zmm4, %zmm4
  vpsubq %zmm3, %zmm4, %zmm3
  vmovdqu64 %zmm3, 0(%rbx)
  vpbroadcastq Lu_constants+696(%rip), %zmm3
  vmovdqu64 448(%rsi), %zmm4
  vpaddq %zmm4, %zmm3, %zmm3
  vmovdqu64 448(%rdx), %zmm5
  vpaddq %zmm5, %zmm3, %zmm3
  vmovdqu64 %zmm3, 448(%rdi)
  vpaddq %zmm5, %zmm0, %zmm3
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 448(%rbx)
  vpbroadcastq Lu_constants+424(%rip), %zmm3
  vmovdqu64 192(%rsi), %zmm4
  vpaddq %zmm4, %zmm3, %zmm3
  vmovdqu64 192(%rdx), %zmm5
  vpaddq %zmm5, %zmm3, %zmm3
  vmovdqu64 %zmm3, 192(%rdi)
  vpaddq %zmm5, %zmm2, %zmm3
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 192(%rbx)
  vpbroadcastq Lu_constants+432(%rip), %zmm3
  vmovdqu64 640(%rsi), %zmm4
  vpaddq %zmm4, %zmm3, %zmm3
  vmovdqu64 640(%rdx), %zmm5
  vpaddq %zmm5, %zmm3, %zmm3
  vmovdqu64 %zmm3, 640(%rdi)
  vpaddq %zmm5, %zmm0, %zmm3
  vpsubq %zmm4, %zmm3, %zmm3
  vmovdqu64 %zmm3, 640(%rbx)
  vmovdqu64 384(%rsi), %zmm3
  vpaddq %zmm3, %zmm1, %zmm1
  vmovdqu64 384(%rdx), %zmm4
  vpaddq %zmm4, %zmm1, %zmm1
  vmovdqu64 %zmm1, 384(%rdi)
  vpaddq %zmm4, %zmm0, %zmm1
  vpsubq %zmm3, %zmm1, %zmm1
  vmovdqu64 %zmm1, 384(%rbx)
  vpbroadcastq Lu_constants+264(%rip), %zmm1
  vmovdqu64 128(%rsi), %zmm3
  vpaddq %zmm3, %zmm1, %zmm1
  vmovdqu64 128(%rdx), %zmm4
  vpaddq %zmm4, %zmm1, %zmm1
  vmovdqu64 %zmm1, 128(%rdi)
  vpaddq %zmm4, %zmm2, %zmm1
  vpsubq %zmm3, %zmm1, %zmm1
  vmovdqu64 %zmm1, 128(%rbx)
  vpbroadcastq Lu_constants+584(%rip), %zmm1
  vmovdqu64 576(%rsi), %zmm3
  vpaddq %zmm3, %zmm1, %zmm1
  vmovdqu64 576(%rdx), %zmm4
  vpaddq %zmm4, %zmm1, %zmm1
  vmovdqu64 %zmm1, 576(%rdi)
  vpaddq %zmm4, %zmm0, %zmm1
  vpsubq %zmm3, %zmm1, %zmm1
  vmovdqu64 %zmm1, 576(%rbx)
  vpbroadcastq Lu_constants+384(%rip), %zmm1
  vmovdqu64 320(%rsi), %zmm3
  vpaddq %zmm3, %zmm1, %zmm1
  vmovdqu64 320(%rdx), %zmm4
  vpaddq %zmm4, %zmm1, %zmm1
  vmovdqu64 %zmm1, 320(%rdi)
  vpaddq %zmm4, %zmm0, %zmm0
  vpsubq %zmm3, %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rbx)
  vpbroadcastq Lu_constants+704(%rip), %zmm0
  vmovdqu64 64(%rsi), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vmovdqu64 64(%rdx), %zmm3
  vpaddq %zmm3, %zmm0, %zmm0
  vmovdqu64 %zmm0, 64(%rdi)
  vpaddq %zmm3, %zmm2, %zmm0
  vpsubq %zmm1, %zmm0, %zmm0
  vmovdqu64 %zmm0, 64(%rbx)
  ret
  .p2align 4
Lu_ifma521wide19:
  vpermq $177, 512(%rsi), %zmm0
  vpaddq Lu_constants+584(%rip){1to8}, %zmm0, %zmm1
  vmovdqu64 %zmm1, 512(%rdi)
  vmovdqu64 %zmm0, 512(%rbx)
  vpermq $177, 256(%rsi), %zmm0
  vpbroadcastq Lu_constants+400(%rip), %zmm1
  vpaddq %zmm1, %zmm0, %zmm2
  vmovdqu64 %zmm2, 256(%rdi)
  vmovdqu64 %zmm0, 256(%rbx)
  vpermq $177, 0(%rsi), %zmm0
  vpaddq Lu_constants+592(%rip){1to8}, %zmm0, %zmm2
  vmovdqu64 %zmm2, 0(%rdi)
  vmovdqu64 %zmm0, 0(%rbx)
  vpermq $177, 448(%rsi), %zmm0
  vpaddq Lu_constants+600(%rip){1to8}, %zmm0, %zmm2
  vmovdqu64 %zmm2, 448(%rdi)
  vmovdqu64 %zmm0, 448(%rbx)
  vpermq $177, 192(%rsi), %zmm0
  vpaddq Lu_constants+608(%rip){1to8}, %zmm0, %zmm2
  vmovdqu64 %zmm2, 192(%rdi)
  vmovdqu64 %zmm0, 192(%rbx)
  vpermq $177, 640(%rsi), %zmm0
  vpaddq Lu_constants+432(%rip){1to8}, %zmm0, %zmm2
  vmovdqu64 %zmm2, 640(%rdi)
  vmovdqu64 %zmm0, 640(%rbx)
  vpermq $177, 384(%rsi), %zmm0
  vpaddq %zmm0, %zmm1, %zmm1
  vmovdqu64 %zmm1, 384(%rdi)
  vmovdqu64 %zmm0, 384(%rbx)
  vpermq $177, 128(%rsi), %zmm0
  vpaddq Lu_constants+328(%rip){1to8}, %zmm0, %zmm1
  vmovdqu64 %zmm1, 128(%rdi)
  vmovdqu64 %zmm0, 128(%rbx)
  vpermq $177, 576(%rsi), %zmm0
  vpaddq Lu_constants+440(%rip){1to8}, %zmm0, %zmm1
  vmovdqu64 %zmm1, 576(%rdi)
  vmovdqu64 %zmm0, 576(%rbx)
  vpermq $177, 320(%rsi), %zmm0
  vpaddq Lu_constants+384(%rip){1to8}, %zmm0, %zmm1
  vmovdqu64 %zmm1, 320(%rdi)
  vmovdqu64 %zmm0, 320(%rbx)
  vpermq $177, 64(%rsi), %zmm0
  vpaddq Lu_constants+616(%rip){1to8}, %zmm0, %zmm1
  vmovdqu64 %zmm1, 64(%rdi)
  vmovdqu64 %zmm0, 64(%rbx)
  ret
  .p2align 4
Lu_ifma521wide20:
  vpermq $78, 512(%rsi), %zmm0
  vpaddq Lu_constants+584(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 512(%rdi)
  vpermq $78, 256(%rsi), %zmm0
  vpbroadcastq Lu_constants+400(%rip), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vmovdqu64 %zmm0, 256(%rdi)
  vpermq $78, 0(%rsi), %zmm0
  vpaddq Lu_constants+592(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 0(%rdi)
  vpermq $78, 448(%rsi), %zmm0
  vpaddq Lu_constants+600(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 448(%rdi)
  vpermq $78, 192(%rsi), %zmm0
  vpaddq Lu_constants+608(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 192(%rdi)
  vpermq $78, 640(%rsi), %zmm0
  vpaddq Lu_constants+432(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 640(%rdi)
  vpermq $78, 384(%rsi), %zmm0
  vpaddq %zmm0, %zmm1, %zmm0
  vmovdqu64 %zmm0, 384(%rdi)
  vpermq $78, 128(%rsi), %zmm0
  vpaddq Lu_constants+328(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 128(%rdi)
  vpermq $78, 576(%rsi), %zmm0
  vpaddq Lu_constants+440(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 576(%rdi)
  vpermq $78, 320(%rsi), %zmm0
  vpaddq Lu_constants+384(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rdi)
  vpermq $78, 64(%rsi), %zmm0
  vpaddq Lu_constants+616(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 64(%rdi)
  ret
  .p2align 4
Lu_ifma521wide21:
  vmovdqu64 512(%rsi), %zmm0
  vshufi64x2 $78, %zmm0, %zmm0, %zmm0
  vpaddq Lu_constants+584(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 512(%rdi)
  vmovdqu64 256(%rsi), %zmm0
  vshufi64x2 $78, %zmm0, %zmm0, %zmm0
  vpbroadcastq Lu_constants+400(%rip), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vmovdqu64 %zmm0, 256(%rdi)
  vmovdqu64 0(%rsi), %zmm0
  vshufi64x2 $78, %zmm0, %zmm0, %zmm0
  vpaddq Lu_constants+592(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 0(%rdi)
  vmovdqu64 448(%rsi), %zmm0
  vshufi64x2 $78, %zmm0, %zmm0, %zmm0
  vpaddq Lu_constants+600(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 448(%rdi)
  vmovdqu64 192(%rsi), %zmm0
  vshufi64x2 $78, %zmm0, %zmm0, %zmm0
  vpaddq Lu_constants+608(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 192(%rdi)
  vmovdqu64 640(%rsi), %zmm0
  vshufi64x2 $78, %zmm0, %zmm0, %zmm0
  vpaddq Lu_constants+432(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 640(%rdi)
  vmovdqu64 384(%rsi), %zmm0
  vshufi64x2 $78, %zmm0, %zmm0, %zmm0
  vpaddq %zmm0, %zmm1, %zmm0
  vmovdqu64 %zmm0, 384(%rdi)
  vmovdqu64 128(%rsi), %zmm0
  vshufi64x2 $78, %zmm0, %zmm0, %zmm0
  vpaddq Lu_constants+328(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 128(%rdi)
  vmovdqu64 576(%rsi), %zmm0
  vshufi64x2 $78, %zmm0, %zmm0, %zmm0
  vpaddq Lu_constants+440(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 576(%rdi)
  vmovdqu64 320(%rsi), %zmm0
  vshufi64x2 $78, %zmm0, %zmm0, %zmm0
  vpaddq Lu_constants+384(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 320(%rdi)
  vmovdqu64 64(%rsi), %zmm0
  vshufi64x2 $78, %zmm0, %zmm0, %zmm0
  vpaddq Lu_constants+616(%rip){1to8}, %zmm0, %zmm0
  vmovdqu64 %zmm0, 64(%rdi)
  ret
  .p2align 4
Lu_ifma521wide22:
  vmovdqu64 64(%rsi), %zmm0
  vpsrlq $48, %zmm0, %zmm1
  vmovdqu64 512(%rsi), %zmm2
  vpsrlq $47, %zmm2, %zmm3
  vpbroadcastq Lu_constants+384(%rip), %zmm4
  vpandq %zmm4, %zmm2, %zmm2
  vpaddq %zmm1, %zmm2, %zmm1
  vmovdqu64 256(%rsi), %zmm2
  vpsrlq $47, %zmm2, %zmm5
  vpandq %zmm4, %zmm2, %zmm2
  vpaddq %zmm3, %zmm2, %zmm2
  vmovdqu64 0(%rsi), %zmm3
  vpsrlq $48, %zmm3, %zmm6
  vpbroadcastq Lu_constants+288(%rip), %zmm7
  vpandq %zmm7, %zmm3, %zmm3
  vpaddq %zmm5, %zmm3, %zmm3
  vmovdqu64 448(%rsi), %zmm5
  vpsrlq $47, %zmm5, %zmm8
  vpandq %zmm4, %zmm5, %zmm5
  vpaddq %zmm6, %zmm5, %zmm5
  vmovdqu64 192(%rsi), %zmm6
  vpsrlq $48, %zmm6, %zmm9
  vpandq %zmm7, %zmm6, %zmm6
  vpaddq %zmm8, %zmm6, %zmm6
  vmovdqu64 640(%rsi), %zmm8
  vpsrlq $47, %zmm8, %zmm10
  vpandq %zmm4, %zmm8, %zmm8
  vpaddq %zmm9, %zmm8, %zmm8
  vmovdqu64 384(%rsi), %zmm9
  vpsrlq $47, %zmm9, %zmm11
  vpandq %zmm4, %zmm9, %zmm9
  vpaddq %zmm10, %zmm9, %zmm9
  vmovdqu64 128(%rsi), %zmm10
  vpsrlq $48, %zmm10, %zmm12
  vpandq %zmm7, %zmm10, %zmm10
  vpaddq %zmm11, %zmm10, %zmm10
  vmovdqu64 576(%rsi), %zmm11
  vpsrlq $47, %zmm11, %zmm13
  vpandq %zmm4, %zmm11, %zmm11
  vpaddq %zmm12, %zmm11, %zmm11
  vmovdqu64 320(%rsi), %zmm12
  vpsrlq $47, %zmm12, %zmm14
  vpandq %zmm4, %zmm12, %zmm4
  vpaddq %zmm13, %zmm4, %zmm4
  vpandq %zmm7, %zmm0, %zmm0
  vpaddq %zmm14, %zmm0, %zmm0
  vmovdqu64 %zmm1, 512(%rdi)
  vmovdqu64 %zmm2, 256(%rdi)
  vmovdqu64 %zmm3, 0(%rdi)
  vmovdqu64 %zmm5, 448(%rdi)
  vmovdqu64 %zmm6, 192(%rdi)
  vmovdqu64 %zmm8, 640(%rdi)
  vmovdqu64 %zmm9, 384(%rdi)
  vmovdqu64 %zmm10, 128(%rdi)
  vmovdqu64 %zmm11, 576(%rdi)
  vmovdqu64 %zmm4, 320(%rdi)
  vmovdqu64 %zmm0, 64(%rdi)
  ret
  .p2align 4
Lu_ifma521wide23:
  vpermq $81, 512(%rsi), %zmm0
  vmovdqu64 %zmm0, 512(%rdi)
  vpermq $81, 256(%rsi), %zmm0
  vmovdqu64 %zmm0, 256(%rdi)
  vpermq $81, 0(%rsi), %zmm0
  vmovdqu64 %zmm0, 0(%rdi)
  vpermq $81, 448(%rsi), %zmm0
  vmovdqu64 %zmm0, 448(%rdi)
  vpermq $81, 192(%rsi), %zmm0
  vmovdqu64 %zmm0, 192(%rdi)
  vpermq $81, 640(%rsi), %zmm0
  vmovdqu64 %zmm0, 640(%rdi)
  vpermq $81, 384(%rsi), %zmm0
  vmovdqu64 %zmm0, 384(%rdi)
  vpermq $81, 128(%rsi), %zmm0
  vmovdqu64 %zmm0, 128(%rdi)
  vpermq $81, 576(%rsi), %zmm0
  vmovdqu64 %zmm0, 576(%rdi)
  vpermq $81, 320(%rsi), %zmm0
  vmovdqu64 %zmm0, 320(%rdi)
  vpermq $81, 64(%rsi), %zmm0
  vmovdqu64 %zmm0, 64(%rdi)
  ret
  .p2align 4
Lu_ifma521wide24:
  vpbroadcastq 512(%rsi), %zmm0
  vpbroadcastq Lu_constants+584(%rip), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  movl $0x22, %eax
  kmovw %eax, %k2
  vpaddq 520(%rdx){1to8}, %zmm1, %zmm0{%k2}
  movl $0xcc, %eax
  kmovw %eax, %k3
  vpaddq 512(%rcx){1to8}, %zmm1, %zmm0{%k3}
  vmovdqu64 %zmm0, 512(%rdi)
  vpbroadcastq 256(%rsi), %zmm0
  vpbroadcastq Lu_constants+400(%rip), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vpaddq 264(%rdx){1to8}, %zmm1, %zmm0{%k2}
  vpaddq 256(%rcx){1to8}, %zmm1, %zmm0{%k3}
  vmovdqu64 %zmm0, 256(%rdi)
  vpbroadcastq 0(%rsi), %zmm0
  vpbroadcastq Lu_constants+592(%rip), %zmm2
  vpaddq %zmm2, %zmm0, %zmm0
  vpaddq 8(%rdx){1to8}, %zmm2, %zmm0{%k2}
  vpaddq 0(%rcx){1to8}, %zmm2, %zmm0{%k3}
  vmovdqu64 %zmm0, 0(%rdi)
  vpbroadcastq 448(%rsi), %zmm0
  vpbroadcastq Lu_constants+600(%rip), %zmm2
  vpaddq %zmm2, %zmm0, %zmm0
  vpaddq 456(%rdx){1to8}, %zmm2, %zmm0{%k2}
  vpaddq 448(%rcx){1to8}, %zmm2, %zmm0{%k3}
  vmovdqu64 %zmm0, 448(%rdi)
  vpbroadcastq 192(%rsi), %zmm0
  vpbroadcastq Lu_constants+608(%rip), %zmm2
  vpaddq %zmm2, %zmm0, %zmm0
  vpaddq 200(%rdx){1to8}, %zmm2, %zmm0{%k2}
  vpaddq 192(%rcx){1to8}, %zmm2, %zmm0{%k3}
  vmovdqu64 %zmm0, 192(%rdi)
  vpbroadcastq 640(%rsi), %zmm0
  vpbroadcastq Lu_constants+432(%rip), %zmm2
  vpaddq %zmm2, %zmm0, %zmm0
  vpaddq 648(%rdx){1to8}, %zmm2, %zmm0{%k2}
  vpaddq 640(%rcx){1to8}, %zmm2, %zmm0{%k3}
  vmovdqu64 %zmm0, 640(%rdi)
  vpaddq 384(%rsi){1to8}, %zmm1, %zmm0
  vpaddq 392(%rdx){1to8}, %zmm1, %zmm0{%k2}
  vpaddq 384(%rcx){1to8}, %zmm1, %zmm0{%k3}
  vmovdqu64 %zmm0, 384(%rdi)
  vpbroadcastq 128(%rsi), %zmm0
  vpbroadcastq Lu_constants+328(%rip), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vpaddq 136(%rdx){1to8}, %zmm1, %zmm0{%k2}
  vpaddq 128(%rcx){1to8}, %zmm1, %zmm0{%k3}
  vmovdqu64 %zmm0, 128(%rdi)
  vpbroadcastq 576(%rsi), %zmm0
  vpbroadcastq Lu_constants+440(%rip), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vpaddq 584(%rdx){1to8}, %zmm1, %zmm0{%k2}
  vpaddq 576(%rcx){1to8}, %zmm1, %zmm0{%k3}
  vmovdqu64 %zmm0, 576(%rdi)
  vpbroadcastq 320(%rsi), %zmm0
  vpbroadcastq Lu_constants+384(%rip), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vpaddq 328(%rdx){1to8}, %zmm1, %zmm0{%k2}
  vpaddq 320(%rcx){1to8}, %zmm1, %zmm0{%k3}
  vmovdqu64 %zmm0, 320(%rdi)
  vpbroadcastq 64(%rsi), %zmm0
  vpbroadcastq Lu_constants+616(%rip), %zmm1
  vpaddq %zmm1, %zmm0, %zmm0
  vpaddq 72(%rdx){1to8}, %zmm1, %zmm0{%k2}
  vpaddq 64(%rcx){1to8}, %zmm1, %zmm0{%k3}
  vmovdqu64 %zmm0, 64(%rdi)
  ret
  .p2align 4
Lu_ifma521wide25:
  vpbroadcastq 528(%rsi), %zmm0
  vpaddq %zmm0, %zmm0, %zmm0
  vpbroadcastq 512(%rdx), %zmm1
  movl $0xcc, %eax
  kmovw %eax, %k2
  vpaddq %zmm1, %zmm1, %zmm0{%k2}
  vpbroadcastq 536(%rsi), %zmm2
  vpbroadcastq Lu_constants+464(%rip), %zmm3
  vpaddq %zmm3, %zmm2, %zmm2
  movl $0x22, %eax
  kmovw %eax, %k3
  vpsubq 528(%rdx){1to8}, %zmm2, %zmm0{%k3}
  vmovdqu64 %zmm0, 512(%rdi)
  vpbroadcastq Lu_constants+584(%rip), %zmm0
  vpaddq %zmm0, %zmm1, %zmm1
  vpaddq 512(%rsi){1to8}, %zmm0, %zmm1{%k3}
  vpaddq 520(%rdx){1to8}, %zmm0, %zmm1{%k2}
  vmovdqu64 %zmm1, 512(%rbx)
  vpbroadcastq 272(%rsi), %zmm0
  vpaddq %zmm0, %zmm0, %zmm0
  vpbroadcastq 256(%rdx), %zmm1
  vpaddq %zmm1, %zmm1, %zmm0{%k2}
  vpaddq 280(%rsi){1to8}, %zmm3, %zmm2
  vpsubq 272(%rdx){1to8}, %zmm2, %zmm0{%k3}
  vmovdqu64 %zmm0, 256(%rdi)
  vpbroadcastq Lu_constants+400(%rip), %zmm0
  vpaddq %zmm0, %zmm1, %zmm1
  vpaddq 256(%rsi){1to8}, %zmm0, %zmm1{%k3}
  vpaddq 264(%rdx){1to8}, %zmm0, %zmm1{%k2}
  vmovdqu64 %zmm1, 256(%rbx)
  vpbroadcastq 16(%rsi), %zmm1
  vpaddq %zmm1, %zmm1, %zmm1
  vpbroadcastq 0(%rdx), %zmm2
  vpaddq %zmm2, %zmm2, %zmm1{%k2}
  vpbroadcastq 24(%rsi), %zmm4
  vpbroadcastq Lu_constants+312(%rip), %zmm5
  vpaddq %zmm5, %zmm4, %zmm4
  vpsubq 16(%rdx){1to8}, %zmm4, %zmm1{%k3}
  vmovdqu64 %zmm1, 0(%rdi)
  vpbroadcastq Lu_constants+592(%rip), %zmm1
  vpaddq %zmm1, %zmm2, %zmm2
  vpaddq 0(%rsi){1to8}, %zmm1, %zmm2{%k3}
  vpaddq 8(%rdx){1to8}, %zmm1, %zmm2{%k2}
  vmovdqu64 %zmm2, 0(%rbx)
  vpbroadcastq 464(%rsi), %zmm1
  vpaddq %zmm1, %zmm1, %zmm1
  vpbroadcastq 448(%rdx), %zmm2
  vpaddq %zmm2, %zmm2, %zmm1{%k2}
  vpaddq 472(%rsi){1to8}, %zmm3, %zmm4
  vpsubq 464(%rdx){1to8}, %zmm4, %zmm1{%k3}
  vmovdqu64 %zmm1, 448(%rdi)
  vpbroadcastq Lu_constants+600(%rip), %zmm1
  vpaddq %zmm1, %zmm2, %zmm2
  vpaddq 448(%rsi){1to8}, %zmm1, %zmm2{%k3}
  vpaddq 456(%rdx){1to8}, %zmm1, %zmm2{%k2}
  vmovdqu64 %zmm2, 448(%rbx)
  vpbroadcastq 208(%rsi), %zmm1
  vpaddq %zmm1, %zmm1, %zmm1
  vpbroadcastq 192(%rdx), %zmm2
  vpaddq %zmm2, %zmm2, %zmm1{%k2}
  vpaddq 216(%rsi){1to8}, %zmm5, %zmm4
  vpsubq 208(%rdx){1to8}, %zmm4, %zmm1{%k3}
  vmovdqu64 %zmm1, 192(%rdi)
  vpbroadcastq Lu_constants+608(%rip), %zmm1
  vpaddq %zmm1, %zmm2, %zmm2
  vpaddq 192(%rsi){1to8}, %zmm1, %zmm2{%k3}
  vpaddq 200(%rdx){1to8}, %zmm1, %zmm2{%k2}
  vmovdqu64 %zmm2, 192(%rbx)
  vpbroadcastq 656(%rsi), %zmm1
  vpaddq %zmm1, %zmm1, %zmm1
  vpbroadcastq 640(%rdx), %zmm2
  vpaddq %zmm2, %zmm2, %zmm1{%k2}
  vpaddq 664(%rsi){1to8}, %zmm3, %zmm4
  vpsubq 656(%rdx){1to8}, %zmm4, %zmm1{%k3}
  vmovdqu64 %zmm1, 640(%rdi)
  vpbroadcastq Lu_constants+432(%rip), %zmm1
  vpaddq %zmm1, %zmm2, %zmm2
  vpaddq 640(%rsi){1to8}, %zmm1, %zmm2{%k3}
  vpaddq 648(%rdx){1to8}, %zmm1, %zmm2{%k2}
  vmovdqu64 %zmm2, 640(%rbx)
  vpbroadcastq 400(%rsi), %zmm1
  vpaddq %zmm1, %zmm1, %zmm1
  vpbroadcastq 384(%rdx), %zmm2
  vpaddq %zmm2, %zmm2, %zmm1{%k2}
  vpaddq 408(%rsi){1to8}, %zmm3, %zmm4
  vpsubq 400(%rdx){1to8}, %zmm4, %zmm1{%k3}
  vmovdqu64 %zmm1, 384(%rdi)
  vpaddq %zmm0, %zmm2, %zmm1
  vpaddq 384(%rsi){1to8}, %zmm0, %zmm1{%k3}
  vpaddq 392(%rdx){1to8}, %zmm0, %zmm1{%k2}
  vmovdqu64 %zmm1, 384(%rbx)
  vpbroadcastq 144(%rsi), %zmm0
  vpaddq %zmm0, %zmm0, %zmm0
  vpbroadcastq 128(%rdx), %zmm1
  vpaddq %zmm1, %zmm1, %zmm0{%k2}
  vpaddq 152(%rsi){1to8}, %zmm5, %zmm2
  vpsubq 144(%rdx){1to8}, %zmm2, %zmm0{%k3}
  vmovdqu64 %zmm0, 128(%rdi)
  vpbroadcastq Lu_constants+328(%rip), %zmm0
  vpaddq %zmm0, %zmm1, %zmm1
  vpaddq 128(%rsi){1to8}, %zmm0, %zmm1{%k3}
  vpaddq 136(%rdx){1to8}, %zmm0, %zmm1{%k2}
  vmovdqu64 %zmm1, 128(%rbx)
  vpbroadcastq 592(%rsi), %zmm0
  vpaddq %zmm0, %zmm0, %zmm0
  vpbroadcastq 576(%rdx), %zmm1
  vpaddq %zmm1, %zmm1, %zmm0{%k2}
  vpaddq 600(%rsi){1to8}, %zmm3, %zmm2
  vpsubq 592(%rdx){1to8}, %zmm2, %zmm0{%k3}
  vmovdqu64 %zmm0, 576(%rdi)
  vpbroadcastq Lu_constants+440(%rip), %zmm0
  vpaddq %zmm0, %zmm1, %zmm1
  vpaddq 576(%rsi){1to8}, %zmm0, %zmm1{%k3}
  vpaddq 584(%rdx){1to8}, %zmm0, %zmm1{%k2}
  vmovdqu64 %zmm1, 576(%rbx)
  vpbroadcastq 336(%rsi), %zmm0
  vpaddq %zmm0, %zmm0, %zmm0
  vpbroadcastq 320(%rdx), %zmm1
  vpaddq %zmm1, %zmm1, %zmm0{%k2}
  vpaddq 344(%rsi){1to8}, %zmm3, %zmm2
  vpsubq 336(%rdx){1to8}, %zmm2, %zmm0{%k3}
  vmovdqu64 %zmm0, 320(%rdi)
  vpbroadcastq Lu_constants+384(%rip), %zmm0
  vpaddq %zmm0, %zmm1, %zmm1
  vpaddq 320(%rsi){1to8}, %zmm0, %zmm1{%k3}
  vpaddq 328(%rdx){1to8}, %zmm0, %zmm1{%k2}
  vmovdqu64 %zmm1, 320(%rbx)
  vpbroadcastq 80(%rsi), %zmm0
  vpaddq %zmm0, %zmm0, %zmm0
  vpbroadcastq 64(%rdx), %zmm1
  vpaddq %zmm1, %zmm1, %zmm0{%k2}
  vpaddq 88(%rsi){1to8}, %zmm5, %zmm2
  vpsubq 80(%rdx){1to8}, %zmm2, %zmm0{%k3}
  vmovdqu64 %zmm0, 64(%rdi)
  vpbroadcastq Lu_constants+616(%rip), %zmm0
  vpaddq %zmm0, %zmm1, %zmm1
  vpaddq 64(%rsi){1to8}, %zmm0, %zmm1{%k3}
  vpaddq 72(%rdx){1to8}, %zmm0, %zmm1{%k2}
  vmovdqu64 %zmm1, 64(%rbx)
  ret
FASTP_RODATA small_data771
  .p2align 6, 0x0
Lu_ifma521wide0_comb:
  .long 0x2286545a, 0x1c8b96bd, 0x5db7d73, 0x9cd79077, 0x76303b9, 0x730c4241, 0x63c986f, 0xc49bdd02
  .long 0xc493c3c5, 0xd59b3ccf, 0x45b5da62, 0x2de30c4a, 0xd284a733, 0x25c342b6, 0x70332a9c, 0x4654a505
  .long 0x37cddd47, 0x560979d5, 0x8862aa3c, 0x86474b74, 0xc2037932, 0xe601d987, 0xa94a708c, 0xaefae639
  .long 0x329e92f7, 0x48a795f8, 0x7008bf79, 0x6fdbc667, 0x282252aa, 0xb1080a0d, 0x87f9939, 0x2048d9f8
  .long 0x480feae1, 0xec81780b, 0x5ab199e0, 0xcc4f6d92, 0x23a71b2f, 0xc24d6e47, 0xf0b4ff40, 0xd27ff315
  .long 0x27e79036, 0x23bfdafe, 0xd3b42729, 0x44f83d27, 0xe8634da5, 0x92e6a25b, 0x8c84f764, 0xb78c6f32
  .long 0x709e5508, 0xad33865e, 0x2cdc6548, 0xc4b163ca, 0xcb3d95c, 0x5b02f991, 0xef1ebb5e, 0x556e3e73
  .long 0xbf63b6fe, 0x4f4abb22, 0xb44e0a9, 0x59a875ee, 0xdab61d04, 0x75a05454, 0x250e9889, 0x39284f3c
  .long 0xc46b2ea5, 0xfd61b144, 0x11192470, 0xedefb639, 0x46c8e74c, 0x41d83dcd, 0x3f033f15, 0xe4f79da
  .long 0x27b8ac87, 0xc6f410bd, 0x81294c8e, 0xa58e71f7, 0xf9ea0b95, 0xf22004c5, 0x4dccda34, 0xbb62f98b
  .long 0x67f353df, 0x94f6efbf, 0x3e9c3ac7, 0x5a3257b7, 0x2f0c4f04, 0x80cfe099, 0x4adbd049, 0x735dbdf
  .long 0xbbae0f34, 0x57e75864, 0x2122dc7a, 0x4035037a, 0xfadb15e5, 0x75e1b388, 0x1d659bf9, 0xdb2ea2c1
  .long 0x5b89f97, 0x2d24d154, 0x302bc956, 0x6797d6af, 0xa48ece48, 0x8443cd07, 0xcf3a8f0b, 0xc2f05adf
  .long 0x1b1dd9ad, 0x19195501, 0xdea2602d, 0xf163513c, 0xda09b8df, 0x76dafc59, 0x9a948b83, 0x4c45943c
  .long 0xafb9cc02, 0x3283397e, 0xd6f3b16f, 0xbc83ab27, 0x74bef62c, 0x3d3fe477, 0x47f7ba61, 0x7a79c10b
  .long 0x67443faf, 0x93b7dc3a, 0xd403f2b4, 0x40709cfc, 0xe0bac759, 0x8bbdeaae, 0x89bf12f2, 0x2e132f6
  .long 0x832c8cfd, 0x87a9789a, 0x47e37dc2, 0xcd72aa8f, 0x68f88ad9, 0xd7e1d34f, 0xc07b8da7, 0xdccbb063
  .long 0xb50f4ed3, 0x950c12a3, 0xcecc5778, 0x347d2999, 0xb2164b3, 0xbe067df9, 0x531dcbe2, 0x2a7d22ba
  .long 0xcbb031d5, 0x811a7b17, 0x2299ccb2, 0xaf878b10, 0x58bcd412, 0xa26998ce, 0x5a65098d, 0x9ec03f83
  .long 0xd3fa6cb6, 0x89ad45fb, 0x2690bb09, 0x36967f, 0x66c3c072, 0xb23aa08c, 0xa01ad2c2, 0xacfab599
  .long 0xf2093bab, 0x5bbcc303, 0xed0d5bf, 0x3b7f7378, 0xb55f363a, 0x1d7d376f, 0x50a1dfa6, 0xc3b29f50
  .long 0x8204890d, 0x86a9f350, 0x71cc417c, 0xa2075be6, 0x5ef8447b, 0x938c18fd, 0xc825f5b1, 0x7f2c1e68
  .long 0xaf093f83, 0x3b1e93d4, 0x625f4f69, 0x6bad3965, 0x41eb1888, 0xda5e38dc, 0x585a62f9, 0xa5fa3c33
  .long 0x8704fc69, 0x83600009, 0xa9d5086a, 0x4a885f38, 0x6b7d710, 0x509246c3, 0xa0f22dce, 0xcf6dd4ee
  .long 0xceb1a961, 0xfaa4c4aa, 0x8149c94b, 0x835adfb1, 0x4b31c936, 0xb9b31640, 0x4166ec64, 0x36971cbe
  .long 0xd5d4dc33, 0x649e491, 0x4a0e32f4, 0xb6292305, 0x5d2c57, 0x94a33de4, 0x48f38581, 0x9b9a1b0c
  .long 0x3898726, 0x12040b12, 0x25fa7cbe, 0x3f843442, 0xa95a27d2, 0x2af99840, 0x387e3e54, 0x41395266
  .long 0xf748873e, 0x17fa4f67, 0x3c52f48, 0xeedcf322, 0x338bcc1e, 0x97e800c2, 0x6b858d21, 0x471c0a4
  .long 0x7ef41777, 0x2dcdeb4, 0xd8a709ee, 0x58f5f6f2, 0xf8edaae1, 0x3d16fb88, 0xf755cc72, 0xfa12cdd1
  .long 0x5ab6e6fa, 0xad17f38f, 0x50cbc820, 0x436420e6, 0x801c5b70, 0xd9c4c0b4, 0xa40829d, 0xbd3a9679
  .long 0x21b01fa, 0xdf3472c2, 0x6b93f4c6, 0x8e2ecde, 0x5ba7f863, 0x51f648b1, 0x4f59097e, 0xd0620c86
  .long 0x29ca86e7, 0x98bfd55c, 0xe3bf2e7f, 0x2f3c866e, 0xb798aafa, 0x2552e72, 0xe6b506c9, 0xffd0e1ed
  .long 0xce8da8c1, 0x261d9bc0, 0xc4fd9dcb, 0xb1b827cc, 0x584e5ee2, 0xe09359e5, 0x85956830, 0xd16d94ab
  .long 0xe1ff7716, 0x49ce43e9, 0x60fe5fa5, 0x6d482016, 0x8e7c2660, 0x127b0707, 0x68663f91, 0x83a96291
  .long 0x6baa6c63, 0x927f6276, 0x89f7e207, 0xe9ab21bb, 0xf366c5e5, 0x7a936334, 0xcbf14149, 0x224069bd
  .long 0x7c9aca0e, 0x118e6425, 0x9ace0f1f, 0x710babb6, 0x122ea5e, 0x6e4991c1, 0xddce3281, 0x6798bd6b
  .long 0x4065dec, 0xba69bdba, 0x548bda0b, 0x8ed16755, 0x90b87db5, 0x8a642427, 0xbee79c71, 0x74e75aed
  .long 0xb478e184, 0x79268b4d, 0xbbe1f63a, 0x449e758b, 0x1861b83f, 0xe9602a4d, 0xea43490b, 0x69dd1f3c
  .long 0x5cc50aae, 0x19421bf3, 0x212763e1, 0x7a30a9c, 0x8aa9d416, 0xb3dc36d0, 0x8ae81e6b, 0x477abe1f
  .long 0x899fcd30, 0xa555aaab, 0x7ef2157c, 0xd1a80080, 0x24500be5, 0x4417cdbd, 0x468cfa64, 0x70d4f3e3
  .long 0x1236257a, 0x6e1dbabd, 0x9fc1eb2d, 0xe409529d, 0xd9f025ed, 0xe890f650, 0x42f91cab, 0xa32fda0f
  .long 0x3ef2bc27, 0x14a23eb3, 0x41033673, 0x85affdb0, 0x489122c8, 0xf7a8e1ec, 0xc6e920eb, 0x1e0b39ad
  .long 0x347809ec, 0x9ca3d746, 0x47f84062, 0x9d37d877, 0xb2d45044, 0x8907991a, 0x8452135e, 0xc498219c
  .long 0xc9184d54, 0xc75caf89, 0xbe2c6bec, 0xc31cf4dc, 0x5b36df81, 0x266fd68d, 0x69545c94, 0xb5049455
  .long 0x61750ac3, 0xc9c00ed2, 0x660f848c, 0x39a46e1c, 0x147e5b9f, 0xee617c1a, 0xbaa3ce42, 0xe895a8a2
  .long 0x2541d99a, 0x111df1dc, 0xd93bc8d7, 0x2d62f09e, 0x259988d5, 0xf3158aad, 0x34bcc994, 0xfc2518c2
  .long 0xab1e72f5, 0x591907c4, 0x9d5abc37, 0x2884165f, 0xa96b4993, 0x769755da, 0x8b1373a2, 0x3f8e0c3c
  .long 0x582a0d38, 0x4cf80803, 0x9b340887, 0xb9518853, 0x5fd923c6, 0x6de8b8e, 0x3748a1a6, 0xfd15069d
  .long 0xab866f5d, 0xd02cf842, 0x92bedddd, 0xc07e24f0, 0x4b52ad14, 0x45824c73, 0xabef66d8, 0xf73bbd39
  .long 0xb80a32c, 0x773996cc, 0x46e575b5, 0x7a58559d, 0x47437042, 0xa07e68a2, 0xb0f705db, 0xce05fbd
  .long 0x303f5673, 0x8b14ce9a, 0xfe088220, 0xc45b6b54, 0x58146475, 0xae30acf0, 0x4c3ddacf, 0xe150d980
  .long 0x50a4465e, 0x202e79f, 0xf57e8ad8, 0x4644af09, 0x600535b3, 0x6eac0dad, 0xb88c47e9, 0xaaedeaf4
  .long 0x3dc1514d, 0xb0906529, 0x440de42f, 0xf5106a1a, 0x6508af99, 0x421ef514, 0x293df51b, 0xe5b74780
  .long 0x580141ee, 0xb6a26049, 0x79390888, 0x9956b9b5, 0x6f1a214b, 0x92a73ef5, 0xc57eadde, 0x7389d1ca
  .long 0x73a9f463, 0xc5523927, 0x4f7cff19, 0x23606cb5, 0x7f0b5e34, 0xc7c3e3bc, 0x483ed3c6, 0x990616f9
  .long 0xd24493b0, 0x10e958f7, 0x27d416ab, 0x17bc541c, 0xeab707fe, 0x77545706, 0x882a3da1, 0x92c9e4ab
  .long 0xe895cd22, 0xbc40e6b4, 0x494e2bf, 0xcc136ba6, 0x269b0af, 0x85430d5d, 0x16f21492, 0xb48eebe5
  .long 0x43f0e28c, 0xd43503f4, 0xb028b781, 0xa1498f02, 0xbab3a183, 0xfc520508, 0x130055a4, 0x9c44adae
  .long 0xd9c96a09, 0x26d5eb16, 0x933b82f0, 0x6c3582a8, 0x31cd4a14, 0x71dffc76, 0x9c5326c8, 0xe3a01ef6
  .long 0x7d72d5b5, 0xc36e997d, 0xbc9ef359, 0x2299cd92, 0x1cc73a46, 0x264630b6, 0x1af37aad, 0x759a8c47
  .long 0xee035175, 0x80ceb7b4, 0x70fcc93d, 0xf846bc18, 0xcd3ff255, 0xb6502430, 0x5a412d4e, 0x5c2c793
  .long 0x928b8038, 0x60f9f513, 0xb20c1b43, 0xbf729b66, 0x5c0b681c, 0x53f3be56, 0xaadc42ba, 0x7ce7c901
  .long 0x43b5898d, 0x2c363cd3, 0x7d41b3e2, 0xb7640d3, 0x40e9cabd, 0x688a85cd, 0x7e4a8896, 0xbd6e9bcf
  .long 0x1b735f8d, 0xee35290c, 0x6d709919, 0xedf95665, 0x51c11de3, 0x88ee6866, 0xab054302, 0x2fc0c7f5
  .long 0x149, 0x1d, 0x189, 0x15e, 0xf3, 0x183, 0x24, 0x65
  .long 0xad, 0x5, 0x5c, 0x199, 0x92, 0x9b, 0xdf, 0x16c
  .long 0x73, 0x53, 0x14f, 0xc0, 0x16a, 0x92, 0x107, 0x13c
  .long 0x27, 0x1d3, 0x174, 0x18d, 0x1bd, 0xf5, 0x16c, 0x11
  .long 0x9d10bb38, 0x2c3a6191, 0x9ab3cd6a, 0x8625cd02, 0xf92ced63, 0x48ff6e6a, 0x41eeb399, 0x559832f3
  .long 0x4bd926c1, 0x1f607a83, 0x6d7b8657, 0xf94c774a, 0x95832779, 0x5e0f58, 0x8855391f, 0x48ff4ea3
  .long 0xe86f551, 0x83fcac3b, 0x1a902c7c, 0xbe28296b, 0xfc388c27, 0xa0cfbed8, 0x2c7c8c5e, 0x5ea7bdb6
  .long 0xce41d94a, 0xd48a0a87, 0x3452478c, 0x2959229b, 0xcd4c59b7, 0x58c22e3, 0xe95b0629, 0x74139902
  .long 0xe74f228d, 0xd1dfbba8, 0xc5145494, 0x843bd29f, 0x2099d4f5, 0xbafd631c, 0x2c0dedad, 0x774490c0
  .long 0x7b2abfe9, 0x76a397cd, 0x49bfa50c, 0x6e2facd6, 0x195f11ae, 0xa9ee2307, 0x60acd510, 0x9c659787
  .long 0x5c9539b5, 0x194a354a, 0x452381b2, 0x4524feda, 0x7b9d036e, 0x461c0d0b, 0xb43d2391, 0x7459d9b5
  .long 0x277b4c13, 0xabb41599, 0xa7ef1f2b, 0x8169ec3c, 0xa21de6c, 0x491b0bf1, 0xd3004780, 0x27a4a7f
  .long 0xcb0273b4, 0xafeeddd8, 0xcd5759cf, 0x3221e9b8, 0x377ecee, 0x17c687e6, 0x19143b33, 0xdc79c78d
  .long 0x86b4f49c, 0xe619d8fe, 0xc99f5f5, 0xc8c21259, 0xca7f8002, 0x23a2572d, 0xc7c08b97, 0x60629a5f
  .long 0xab8c826, 0x144d1e21, 0xe4b939d0, 0xd961eae5, 0xc5ef2f76, 0x331441e3, 0x1ed5dc48, 0xd290a6f6
  .long 0x5c2d9b6, 0x954675ce, 0xd18c3ca2, 0xeea7410f, 0x5b1a16fd, 0x99ef25cb, 0xf3552200, 0x1241f03e
  .long 0x77f5c630, 0x25832793, 0xe1572d2e, 0x7d7f4802, 0x8656d43, 0x8846e647, 0xd3fd84aa, 0xcf7e5b63
  .long 0xfc38109b, 0xf45101df, 0x3e692358, 0x8dd0663a, 0x23ac85e8, 0xed8d9519, 0x3109afff, 0xdfda66e4
  .long 0x93778497, 0xabd86af3, 0x8c5636e5, 0xc30823fe, 0x2f167423, 0x37f33391, 0xd51fdee0, 0xe487073
  .long 0xaa83a150, 0x309d6526, 0xd06be761, 0x24eee379, 0xe364466c, 0x2cdb5865, 0xc7497bfd, 0x65493a45
  .long 0x7933ddab, 0x9f0a0800, 0x3843d34c, 0xae71c120, 0xec55bfff, 0x8e8a5711, 0xed18e173, 0xcf41c9f1
  .long 0xc4039b70, 0xa35c571a, 0x399f0ef8, 0x997c7074, 0xc4bcd6f4, 0xaa1eb769, 0xe1346e3f, 0x8f32fa42
  .long 0x5a5e286f, 0xc8ab60f1, 0xfd46b691, 0x587813a3, 0xcf539811, 0x443d3a0b, 0x81d2620f, 0x929d0417
  .long 0x28481d24, 0xa0456855, 0x98bf4ac8, 0x5c1e18a0, 0x788bf3e3, 0x36ad9645, 0x766c8dc0, 0xfccf6f2
  .long 0xb6434aa7, 0x84257050, 0x7fbb3382, 0x858f5191, 0x31293fce, 0x76aa8599, 0xb970b8, 0x3d7df2f9
  .long 0xe1e7e215, 0xb9cb4843, 0xbedc3af, 0x15b2daa2, 0xe47532a6, 0x84354f6f, 0xcb7f821b, 0xaa2b6a73
  .long 0xf22ebe01, 0x98bb7ab2, 0xdc9d5d59, 0x6f4e9c16, 0x93a3c756, 0x1e11ec66, 0x483ac25f, 0x4875556d
  .long 0x59e6d92b, 0xa8275d4a, 0xa463ce2f, 0x582faeeb, 0x5d113114, 0x94bd66da, 0x3ee16fc2, 0x96f37717
  .long 0xf53b7066, 0x210e3542, 0x4d818708, 0x52b7f66b, 0x7ae49b9, 0x17db972, 0x7d7e2e83, 0xc17296f8
  .long 0x922d7d96, 0x7b95f95, 0xcca148b5, 0x4ab00204, 0x1ec8893, 0x29f0ea54, 0x69a9819, 0x2d6f1b5a
  .long 0x9d2bc957, 0x7af30b01, 0xfe95b786, 0xb8348b49, 0xc2f83bab, 0xb6614536, 0x40db0ba3, 0x58e9a902
  .long 0xdacfb932, 0x6bcfa886, 0x2710eee0, 0x8580abc9, 0x4c8e26e1, 0xdcd8303d, 0x478038fd, 0x2cae84ca
  .long 0x4aeb1925, 0x5afd7d5e, 0x5f1f3d71, 0xa121194c, 0x80d9d206, 0x31e75c2d, 0x6d2b5a7a, 0xdd885ea4
  .long 0x35a9c9ad, 0xa4cd20b5, 0xa533c7b5, 0xd1b6dff5, 0x88814796, 0x3713aa68, 0xe13181b5, 0x358d9444
  .long 0xde8583c4, 0xc6f38038, 0xf4b3ed8, 0x744da9c5, 0x868abde8, 0x692a919e, 0xec163111, 0x88d72a6
  .long 0xa9556b2b, 0x3c0dbd66, 0x7c441a8e, 0x5a723602, 0x12f5c544, 0x508e2efc, 0x1e963184, 0x71bb823a
  .long 0x6402c2f8, 0x2ac99834, 0x3db0a0b1, 0x3ae6b6c, 0xe844e512, 0x97714fb, 0xde3c3144, 0x1301c88
  .long 0x1cf17087, 0x1454cd2c, 0x48f41112, 0xb0bc9a91, 0x232d2741, 0x1d3a1377, 0x2e60652, 0x3c152376
  .long 0xcc3356d4, 0x7c4f83d3, 0xf88e9841, 0xde82ce75, 0x7f444d1b, 0x94ef40c1, 0x6acd665b, 0xa99ccdb5
  .long 0xd80c4a4f, 0x1435b608, 0x66f9fb30, 0xccd3e453, 0x634f53a6, 0x86a33c2e, 0xd14f2b01, 0xa7d13850
  .long 0x3f55af2a, 0x7910a7b3, 0x806e471a, 0xc4c51ed8, 0x9dd972e7, 0xd7425eb0, 0x80200523, 0x62af1e3f
  .long 0xfd354f3a, 0xa177d648, 0x390be278, 0x48ceb599, 0x9926a3f4, 0x80a3ff09, 0x42962046, 0xf2a53d5b
  .long 0xc96581fa, 0xa3c6d37, 0x5d1c15c2, 0x52598b44, 0xbba9720c, 0xb8db37c8, 0xbb71bd62, 0x92d897b6
  .long 0x9530a661, 0x6c0bcbc2, 0x29143061, 0xab01ac1a, 0xe0126226, 0xcacd0da6, 0x35e98351, 0x2277fd1
  .long 0xda56499f, 0x34e0cd4f, 0x763e2211, 0x5b9102e9, 0xe6c20a4, 0xaf07fc26, 0xc8f5042b, 0x741b949
  .long 0xb90fffdd, 0x7471ff02, 0x32ad41c6, 0xf1ec38da, 0xc634e3db, 0x2be5ad53, 0xedcb04b4, 0x81deecc1
  .long 0xe60d5fbf, 0x31b8790c, 0x72681444, 0x9e77428a, 0x175e7517, 0x2827beca, 0xf85aef0b, 0x82afade5
  .long 0x22ea6bab, 0x26c21ff6, 0x80a9ac8f, 0xc733b693, 0x9aabed65, 0x8ee74d6d, 0xc1e424b8, 0xe98c3e0f
  .long 0x15c4f121, 0xf176b4fa, 0x7705eae6, 0xb2a95525, 0xa2711207, 0x283a0e67, 0xd2a9e1e9, 0xf1bbb2c4
  .long 0x74c7633d, 0x720f6c24, 0x2c9aa25, 0x2c7d16e4, 0x1c4786b6, 0x15748638, 0xd6101214, 0x8c24654f
  .long 0xfa09c073, 0x40b4f65d, 0x100d640d, 0x9634f1b, 0x74c427cf, 0xcd79228, 0x993f1d33, 0x2acc58e9
  .long 0xe49483e5, 0xaeb7ac5d, 0x8a0687d, 0x41283a07, 0xf5b8eeda, 0x4a2c63fc, 0x311a6634, 0x5f02fb99
  .long 0x6ac9cfb9, 0x325e5262, 0xd644dc39, 0xffa45f3d, 0x7f288009, 0x10bd61ef, 0x43258a0e, 0xa0fdc32d
  .long 0x72cd7294, 0x85ae8893, 0xc28f749a, 0xd7339aa6, 0xb1e61903, 0x3d8c21fc, 0x7020c724, 0xa6279aa3
  .long 0x8fc81d12, 0x41d174a1, 0x77f7dfe1, 0x6e34fedb, 0x5d62438, 0x15277c18, 0xb126bca0, 0xf756cf78
  .long 0x1e62e03, 0xca414617, 0x531b2c2e, 0x322a80b2, 0xaa7383ab, 0x69eef609, 0xcbdc41d5, 0x8d922184
  .long 0xacac469, 0xc9e55929, 0xfd7b15f3, 0x899147a2, 0x26d59cf3, 0x2d91ec7c, 0x6d9afacc, 0xe20358f6
  .long 0x4cacb2d2, 0xcb2cb1d0, 0x6905d5dd, 0x7196056b, 0xa0336b2a, 0xf0f512bd, 0xcf91eab5, 0x2a6d631b
  .long 0x754d0c3d, 0x92d08845, 0x71e6d706, 0xf54892ec, 0x64b3ff9d, 0x7227882c, 0xa7c01fde, 0x3ab46009
  .long 0x621f894, 0x499bc0b6, 0x330bbb7c, 0xb5001a, 0xd8a1971a, 0x4841e136, 0x848d434c, 0x30686df7
  .long 0xbd6b1afa, 0x7cbe6443, 0x6ebbeb85, 0xb87628ad, 0xd4759fce, 0x5e18c9c9, 0x3e544eb9, 0xa5852de7
  .long 0xa205d1c8, 0xd2b24edc, 0x4db4604f, 0x4fc7512, 0x34a732dc, 0xf99ad279, 0x26839623, 0x7ed678f9
  .long 0x5a70d53a, 0x8c2d130b, 0xe6881165, 0x337fbdb4, 0x6f850de9, 0x46901b27, 0x3693a3f4, 0x2b02e68d
  .long 0x2302afc8, 0x612938d2, 0x5f6c8cd0, 0x3be213ea, 0x9668151f, 0xea5e507a, 0x3b7de20a, 0x92de9f48
  .long 0x1cfb4c88, 0xff377d09, 0x683e610b, 0x2a3e200, 0x6c09f41a, 0x7cd1494b, 0x58747faa, 0x3f5f9585
  .long 0x46dfe2c0, 0xdac36d23, 0xf55c6dae, 0xcfb34724, 0x4a0bf100, 0x2e7013d3, 0xa8f29e5c, 0xe019e2cc
  .long 0x699e0797, 0x850dba38, 0x677230a7, 0xc5c50856, 0x2f976ce0, 0xad98da31, 0x324d6ec7, 0x4a66adee
  .long 0x84d575f6, 0xebfb722b, 0x3bb69ee8, 0x4ff98857, 0xc7e4ef08, 0x2a30d006, 0x73bf7709, 0xc7bf6433
  .long 0x1ef, 0x14, 0x1a6, 0xb6, 0x16a, 0x2d, 0x71, 0xdf
  .long 0xf5, 0x13, 0x4e, 0x16f, 0xce, 0x181, 0x27, 0xb6
  .long 0x1d1, 0xd7, 0xe9, 0x14d, 0x1eb, 0x18c, 0x100, 0x4b
  .long 0x8b, 0x1b8, 0x130, 0x19b, 0x7a, 0xa8, 0xee, 0x68
  .long 0x993447d0, 0x770b45df, 0x2abdbccd, 0xfdbc6c92, 0x2c46c98b, 0xb03e8c1a, 0x5a2b3cbe, 0xe712b37f
  .long 0x50466569, 0x8ce713bc, 0xa17e75ae, 0xae81accd, 0x8520fe5a, 0x5fccbd95, 0xf3590f8f, 0xb23d24f3
  .long 0xac071905, 0x261becd1, 0x84bae9ef, 0x6e829249, 0x6ce769dd, 0xe1b8798c, 0xf7d01309, 0x6a71ca53
  .long 0xa211cfd6, 0xbaa562e, 0x2fd63a05, 0x8746750c, 0x60846884, 0x23aff743, 0x72ca6067, 0xf01ee371
  .long 0xd1c771e, 0x50d34f30, 0x4d1be461, 0x82d915b, 0xb5cce511, 0xd81d4b3f, 0x1b52a1e2, 0x444484ea
  .long 0xcd26d311, 0xbee75b4e, 0x23c57b53, 0xa037ec28, 0x14eea69d, 0xa84234bd, 0x6ef08f60, 0xd8492602
  .long 0xae369e8b, 0xb563b42d, 0x2237900c, 0x76860179, 0xc7fa20cb, 0x5b26edf4, 0x79062910, 0x830cc44a
  .long 0xcfbcb511, 0xa69aa0e8, 0xd9c49ed3, 0x881a9e13, 0xfdcc7fd1, 0x1dde2aeb, 0x453f155a, 0x70fb1a89
  .long 0x32dbc6ce, 0x271e0cb9, 0xbfc29b37, 0x406b9efb, 0x253f8259, 0x29bcdb8d, 0xd49de4ad, 0x619f87dd
  .long 0xf6daaf1e, 0x6679ab65, 0x297d1a06, 0x237e798f, 0xc07a2941, 0xab52de69, 0x9a3ca8dc, 0x977f92c
  .long 0xc47763fa, 0xd27f2e8e, 0x2c289860, 0xd41531ec, 0x5e1ccd73, 0x2ec05ee2, 0x77f59d1b, 0xd6ab22f0
  .long 0xf5cbb7a4, 0x415acd3a, 0x21109c16, 0xc5eb409f, 0x8aed1173, 0xa6bb0d15, 0x908eaba7, 0x6120c5c3
  .long 0x85e0fbb5, 0x82eabb7f, 0x3ccf0658, 0x5bc599aa, 0x6d4863d8, 0xf9354b63, 0xfc7576b2, 0xe2e03813
  .long 0xc9806124, 0x4c28b6a, 0x4a4e50e8, 0x3f10e7f5, 0x65d8e446, 0xd5577b7, 0x55a0f2da, 0xedbc3e77
  .long 0x2b9e4489, 0x6b4c35cf, 0xf7151b17, 0x26f2eed7, 0xed14c4f8, 0x33a48070, 0x68dcc3f, 0xe44beaa3
  .long 0x85f3a7b1, 0x62573de6, 0xa6e2f58c, 0x8255dd91, 0xe858d795, 0xbc0e07e2, 0xadda55be, 0xbde88323
  .long 0xb48ee950, 0xe8ed6cde, 0xa6648438, 0x7d1d052, 0xfef3d8f4, 0xfa076e0c, 0xdf1a4d8a, 0xa54b75ec
  .long 0xae7d977b, 0x22c28d5, 0xa49d8a7e, 0xae741cc1, 0x70b31e2c, 0xa81a2429, 0x6c576489, 0x4328c637
  .long 0x589deb17, 0x56f2effd, 0x15bee3f7, 0xd0bc94ec, 0xf684d19f, 0x84f178b, 0x30a0432b, 0xe058c327
  .long 0x89dc38e, 0x4ba3772, 0x3f21db32, 0x582b8d8f, 0x923c2479, 0xe2e95634, 0x2cb419c5, 0x2f57050d
  .long 0x3de5161d, 0xe458aff4, 0x1026724f, 0x59ae5dca, 0xb63b4978, 0xa04603b3, 0x9d55a2ae, 0x1955e117
  .long 0x97d2e529, 0xb332745f, 0x6daddf6e, 0xca57a214, 0x542b3311, 0x1eaf3228, 0xb6009830, 0x3d940146
  .long 0xe02aeb38, 0x9f8448a4, 0xf4401409, 0x4c38b444, 0xe5c3b374, 0x1a39d034, 0x8b3e704e, 0x15249734
  .long 0x5a66d737, 0x157e800b, 0x6d88901b, 0x7d043b88, 0xd8f323cd, 0x49a20c8, 0x240b8a2d, 0xb598aa47
  .long 0x759d2bb4, 0xe99795ed, 0x23ef1efe, 0xb08f7958, 0xd713a0d7, 0xfdcbb409, 0x4b145f66, 0x7cd71efc
  .long 0x9c886929, 0xd071926c, 0xd640866, 0xc404bfb9, 0x572d8f6e, 0xeb41d03c, 0xd47b35a1, 0xcdf9fa72
  .long 0x3914364f, 0x3da742c3, 0xa7ff7379, 0x734c3eae, 0xbf4dd870, 0x59fe7291, 0x984d7a81, 0xad51b81d
  .long 0xe90f4c7f, 0x524d059b, 0x5b57a06a, 0x2b626d36, 0x45b5c89a, 0x6fb093eb, 0x75be0229, 0x4075d1a
  .long 0xcdefdf0, 0xedc9dfa4, 0xb0121bcc, 0xeb9606c1, 0xf766721a, 0x1b7c9620, 0xd0548ba1, 0xc9ec880
  .long 0xf87d8af2, 0x58c66ea5, 0xb9414cff, 0xc34f6d29, 0x426b35a9, 0x9e5486d2, 0x750abed0, 0x120ad5a2
  .long 0x1ce969c5, 0xe27466b1, 0x9c418f5, 0x3f552a3c, 0xc2c528e9, 0xccc31c24, 0x226ab763, 0x29522b96
  .long 0x2e3db389, 0x8fd02b55, 0x557fb1e7, 0x9845cf11, 0xe1964dd7, 0xce2c867b, 0xe3e2f5d5, 0xf8cf0460
  .long 0x2a2653a4, 0xf0c2d924, 0xe2d1a56c, 0x2144a587, 0xd0001442, 0xa21e007e, 0x5344ed60, 0x805d018
  .long 0x955aa138, 0x36a43cc7, 0x1852775e, 0x139f8e53, 0x9bbdbfb9, 0xc004f257, 0xce8d65e4, 0x28e75bc9
  .long 0xb0f8434c, 0x74d3e480, 0x3d86cb7f, 0x2d954ff, 0x3cbfec05, 0x2a9c0a4f, 0xbbc1ae58, 0x38dcb781
  .long 0x62cb7c1f, 0x7ed38aba, 0x801e613d, 0x7c7769c7, 0x3e837ec5, 0x4bfd18e, 0xc029ae15, 0xf4917320
  .long 0x16d5428f, 0xad98fdb3, 0x898765ee, 0x87bbacd5, 0x1b4f06c3, 0xb051aae2, 0x4e7fc18b, 0x1a76a95b
  .long 0x21c3942, 0x7217e367, 0x376e3eda, 0xca917e6e, 0xad592746, 0xc338ccda, 0x146112e6, 0xeec52831
  .long 0x61c1c9d, 0xdfff66af, 0xbc8cb24a, 0x6b8f3db1, 0xf254f6aa, 0x6ed29321, 0x4977c81c, 0xdd366855
  .long 0xca62ca55, 0x89f76b3b, 0xee8b891e, 0xb505ef72, 0x281bd5d4, 0x50ae2641, 0x74d302c0, 0x366d2c2e
  .long 0x773e5645, 0xddcd8f12, 0x718c9930, 0xd3d9b313, 0xf7ac43a2, 0xfa104014, 0x95785eef, 0xc67a8192
  .long 0xd681b40c, 0xdbb1b22e, 0xc4295064, 0xef7ff9e8, 0xefeceb4f, 0x46de5b64, 0x67003836, 0x63ad2996
  .long 0x9e0cb492, 0xf809ddba, 0xb591853, 0xae0ea0bd, 0xac84957e, 0x8a5d417e, 0x4b78452, 0x16f8a5a4
  .long 0xc66c80a7, 0x59b48b31, 0x685e66f0, 0x56198ec5, 0x65b9b1d8, 0x65820e23, 0xb7dbf10f, 0x36887819
  .long 0x49995543, 0xd0337d12, 0x152a8d7c, 0xa4b5001d, 0x94ae0246, 0xd224e328, 0xa54cc6f3, 0x3e1088ba
  .long 0x4258ecbe, 0x70b53465, 0xca77857, 0x1de2f61a, 0x67c65cc2, 0xd880a308, 0x9eada1fb, 0xefd97086
  .long 0xe2054953, 0xe49fd463, 0xde223e4e, 0x28d1cea9, 0x3a99ec17, 0xafadff6, 0xeb5f3fc, 0x61a37568
  .long 0x6c21fa5e, 0x9696f0b1, 0x6d0d7fe0, 0x5aed220, 0x2b8b314f, 0x2ac6b55, 0x58a0bd37, 0xfaf2686
  .long 0x6eb49f44, 0xa73217bd, 0xfb90d68a, 0xb19e27a0, 0xe041a91c, 0x6fbe8631, 0x6488e82, 0x7dbcd29d
  .long 0xd25ece36, 0x27cfc177, 0x3b1bd227, 0xff3b2f13, 0x6339f629, 0x8b9a9ea4, 0x91eac845, 0xc1b04be3
  .long 0x3950b4bf, 0x5de886c0, 0x655faf98, 0xad66e01, 0xab8a151f, 0x67d3eb3, 0x705e1e08, 0x65b31e65
  .long 0x1438b11b, 0x5fe68167, 0x5fd9eb25, 0xa769f7f8, 0xd5875549, 0x898525fc, 0xcfc356d0, 0xce452d79
  .long 0x1556d176, 0x31f14a22, 0xcdfa7c82, 0x404ef3b9, 0x3b50309f, 0xd20567e2, 0x149ce704, 0x387753f6
  .long 0x24d319f7, 0xde223701, 0x15f4cf95, 0xd1c4a771, 0xf267de0b, 0xa8e2583e, 0x8e1fe4fc, 0xd5c500ee
  .long 0x5ce82e0b, 0x44a27eb0, 0xe8cb83f5, 0x15da63ec, 0x6b95cd16, 0x6b8120f4, 0x49bc656c, 0xa316a7a3
  .long 0x5b8fbf9, 0xcff1a768, 0x2da2c265, 0x40b55586, 0xbced0935, 0x2cb9a193, 0xa15fc01c, 0xbca2b1db
  .long 0x326504fe, 0x617ac646, 0xf34ffdde, 0x675b6ce2, 0x4c9a0f3b, 0x71478747, 0xad7d5210, 0xd5864144
  .long 0x2fbfa3cb, 0xd396fc7, 0x1103ea53, 0xcf69d63d, 0xc35aa857, 0x54f4bf1d, 0x58846934, 0xe4fa7d37
  .long 0x6232b4bb, 0x6eb94aac, 0xf54ce8fb, 0x2833004e, 0x1603721c, 0xf7bbbc41, 0x714b1319, 0xccfbeb14
  .long 0xe73e473d, 0xbf382cb2, 0x598df613, 0x324f3385, 0x3428154a, 0x20f843c2, 0xf6970f53, 0xe7dc5fe7
  .long 0x8e9f6f53, 0x6055ba25, 0x13c66999, 0x4bbeed27, 0xbc73d039, 0xdd9d6765, 0x66760a79, 0xff4bee19
  .long 0xd4ec0207, 0x2b354c56, 0x2277b6f, 0xd95e0029, 0xef000313, 0xdeefcac1, 0x38e81380, 0xdb0d0a7c
  .long 0x2a8ea61f, 0x40209a8c, 0xcc4caae2, 0x28a33d20, 0x57949d1e, 0x90079bd2, 0xea326c75, 0x97a95b8e
  .long 0x338fcfa0, 0xec79a816, 0xe87818a7, 0xa5079ea7, 0x3fb5a5db, 0xd023fdf7, 0x4dc26dfa, 0x62d40473
  .long 0x8b, 0xd2, 0x2a, 0x15b, 0x61, 0x1f0, 0xbc, 0xea
  .long 0x125, 0xcc, 0x1f4, 0x10e, 0xb5, 0x16d, 0x4e, 0x137
  .long 0x165, 0x1dd, 0x156, 0x81, 0x195, 0x22, 0x55, 0x155
  .long 0x77, 0x78, 0x1f, 0x7f, 0x1d9, 0x7f, 0x78, 0x1a3
  .long 0x3829a1da, 0x298c5370, 0xd0d67fa2, 0x48778f8b, 0xd34617c1, 0x49565675, 0x48976072, 0xcb9b450
  .long 0x2bfcb61, 0xe01c49e2, 0xec53eed, 0xd5a2b4d2, 0x27774ddc, 0xfed0d962, 0x9752c60a, 0x1490a161
  .long 0x4d348a64, 0xb7341f13, 0x285091fc, 0xa50100fd, 0x9b5b3fa3, 0x9c9ece94, 0xce2f59aa, 0xf5a1c2c4
  .long 0x932aed75, 0xf43a5f8b, 0x5b4caa51, 0x87a0009a, 0x36e3335f, 0x8906c1d4, 0x93a73e7a, 0xb7f1cb42
  .long 0xf0cc7c4b, 0x3f55d204, 0x1eba9bd1, 0xe8c0a22f, 0x110e981, 0x27a17ae9, 0x6a288844, 0xb6d16b61
  .long 0x379ad029, 0xb214c9dd, 0x15307fde, 0x2b7e71a9, 0xfa3c49b0, 0x3d43ebf1, 0xf7d70bdf, 0xea5cf44d
  .long 0xfdee39f1, 0xde8454a, 0x3108f33a, 0x2aeaab5e, 0x5ca393a4, 0xc3f85266, 0x8d289420, 0x1c520851
  .long 0xba9716dc, 0x7f3eb76b, 0xaa2c170c, 0xd287af26, 0x133e7b63, 0xe627fa12, 0x70e668b1, 0x84c0da7b
  .long 0x219815c3, 0x7efdcaaf, 0xdf9e6d2c, 0x35b11d21, 0xc9cf14b4, 0x4212bf08, 0x1bc247c, 0x7581a527
  .long 0x2bb48270, 0xe463c11e, 0xe1ba26f8, 0x3955ad70, 0xd0b1bf80, 0x6fa11946, 0x98ca510c, 0x2fb055c
  .long 0x6c014859, 0xc0db313c, 0x9ff146c9, 0x916d9158, 0x8de78685, 0xe16384d7, 0x6a0981f7, 0xcebafeff
  .long 0x6552fb1c, 0x502ea717, 0xd17c4fda, 0xed9f3d97, 0xda5bf98a, 0x5b7fd563, 0xfeca5fd0, 0x58f1819c
  .long 0x4f66d05e, 0xc2ee8ac4, 0xa4eacfb3, 0x6cc89485, 0xc07b2a8e, 0xef5a7be0, 0xdcee1ad7, 0x8d5341b6
  .long 0x699d4bfc, 0xc93a0cec, 0x3586335, 0xfd02271, 0x63ce32b0, 0x8c06f1e3, 0x1d3ebe04, 0x5acbf689
  .long 0x6d9c8d2e, 0x1fef385e, 0x81e2adaa, 0xc31662cc, 0x64c54e5, 0x33c12ea1, 0x44d7313c, 0xcf2c557b
  .long 0x7294c630, 0xb8bf46e1, 0x7d76fe35, 0x7e33f916, 0xab82229a, 0x7986588, 0x96b4699b, 0x131302d9
  .long 0x2c57293d, 0xac83e541, 0x1efcacfe, 0x5122a17f, 0x4bc10fd0, 0x98e09ed2, 0xe6796476, 0x7bcdd052
  .long 0x9a41037f, 0x17cc1e67, 0x2e7cd3f9, 0x23ec91eb, 0xbb2cef24, 0xd3511fd2, 0xeffd8b2d, 0x5e37917f
  .long 0x9d8a94db, 0xd18e1b8a, 0x88e39256, 0xa322b217, 0x751fb7d4, 0x19cdff6c, 0x96683292, 0x3517dc10
  .long 0x6ab43de, 0xe8131d6, 0x201de4a0, 0x7249f6d2, 0xda61ea08, 0xb1e2854d, 0x919f024b, 0x3ad6eebe
  .long 0x6d29dbb, 0xd2611c8, 0xb03982e5, 0x29e0cdc7, 0x7e42e1a4, 0xd1d8363f, 0xb492ca58, 0x89824491
  .long 0xccf936b, 0xf3719fb7, 0xfec52517, 0x1628c112, 0x24df649b, 0xb60008c3, 0x7784ab69, 0x6337cd38
  .long 0x4f73701f, 0x346cfc90, 0x9bf50530, 0xfe4c08be, 0x682cf3be, 0xe45a361c, 0xa65a4b4e, 0xc36f4bc3
  .long 0xf7282a7f, 0x44443a5e, 0x748cd247, 0x460a5bf1, 0xb203a24a, 0x819c1cbf, 0x61a4d8c2, 0xba4897b3
  .long 0xc7713ae, 0x509c1aa7, 0xa0de0c34, 0xf91169f2, 0xa22badfe, 0x77a7fb6a, 0x74b81292, 0x47885ee7
  .long 0x595bf5aa, 0x995d5ca9, 0xf7ff1520, 0x9637bae3, 0xf033630, 0x47cd63a5, 0xf38ae4ce, 0xd4ef8c82
  .long 0xef41d76, 0xa4a8adb8, 0x4fc1ee44, 0x8b38c9da, 0x499e271c, 0xba614601, 0x27a9942b, 0x35b8fddd
  .long 0xa31d9c33, 0xcb5a4fcd, 0x65aebc18, 0x1bb1ae6a, 0x202b4a14, 0x992d4853, 0x452a8701, 0x260e3c88
  .long 0x89a3bc9d, 0x217d9a68, 0x81a9e3e0, 0x27e79319, 0x8918e3a8, 0x295978b2, 0x7493f474, 0x1b3e4f6a
  .long 0x4189459f, 0xec99412e, 0x3e52c81c, 0x1e2dd9ce, 0x31b21dd8, 0xd5597f18, 0xa952d4e4, 0xccab960b
  .long 0x7b5af048, 0x623f5e92, 0x96977a94, 0x2bb9da7d, 0x73fb928e, 0xb1959a1c, 0xef765097, 0xe2f843cb
  .long 0x502ce88f, 0xf261ba61, 0x1e2e6696, 0xd659a801, 0x91925eb5, 0x94d91507, 0x965fe9f8, 0x8b9ebe32
  .long 0x8c6a97f9, 0xb56e3ae8, 0x17d75556, 0xef3679a0, 0x7476318e, 0xea8b7864, 0x77b4ba8f, 0x7aafb3b6
  .long 0x4b984049, 0x1337b380, 0x18280301, 0xef6a9234, 0x9bbcb0bf, 0xd24ec665, 0x8c86e0b1, 0x6acc8282
  .long 0xf8542150, 0x7d680996, 0x7db1a496, 0x12e8634a, 0x8a49fac, 0x7a3b60d9, 0xa0674ea, 0x1f82c57c
  .long 0x4148c712, 0x4ee55f65, 0x6c5a4d72, 0x3ded997b, 0xfd929a59, 0xc41c8e48, 0x6e5dc5dc, 0x32adf07
  .long 0x63f0ecb8, 0x2d0aafec, 0x3d70c4ed, 0xba1af4a5, 0xbaed0f8f, 0x47a630ad, 0x3d354493, 0xf6f9789a
  .long 0x28ef9180, 0xae7f2eaf, 0x52126b8c, 0x6f6de053, 0x28e3aa15, 0x7383c2c7, 0xab09fb2a, 0x7ad59ed6
  .long 0x40573d83, 0x6e31794d, 0x74b332e3, 0xc6e4a030, 0xc2bae095, 0x92bee98e, 0x18a1c005, 0xdd494c5b
  .long 0xd264380d, 0x9879a9f9, 0xe39b1f3f, 0x81b6eaaa, 0xbb291368, 0x648fca1b, 0x18885b0, 0x94b21a9a
  .long 0xef383702, 0xce986c04, 0xec939eef, 0xe3a14da, 0xa50fb3f4, 0xc5a579c9, 0x98f18bc0, 0x481e8211
  .long 0x51582b3d, 0xbcd2f2e0, 0xce788de7, 0xe6013a36, 0xb9165a27, 0x713f9335, 0x576c320d, 0x91b85dfb
  .long 0xc791c46a, 0xa9d03e4f, 0xb5da02d6, 0x4dc1cd07, 0x33167b57, 0xe7533702, 0xb690650c, 0xbc352a59
  .long 0x7e6ea390, 0xa40085, 0xf240fa10, 0x9e73e31, 0x6c463670, 0x754bc7f, 0x459350dc, 0x2be78136
  .long 0x53be06e4, 0x3b66d9e1, 0xde476435, 0xd6844c58, 0xa3284440, 0x85fc9576, 0xa3175fe5, 0x75292f7b
  .long 0xd0ab787d, 0x160bcfaf, 0x6f06d82a, 0xc607adce, 0x418d19d9, 0x3bc481e0, 0x22ee57c, 0x31b4d9a2
  .long 0x1b48bb95, 0x39db5f68, 0xfcc845b2, 0x6b84b9f1, 0x9811da0c, 0xbc840c15, 0xec8d50, 0x50f364ef
  .long 0x2090beee, 0x4f06a28, 0x7b6e0d56, 0x82c6e5cf, 0x53266004, 0x8f80de4, 0x565bfa76, 0x1fdac381
  .long 0xe62d7b51, 0x79918ea5, 0xbc74abf8, 0xe3757b75, 0x33e3a811, 0x91bd4bdf, 0x353e21e, 0x5ecff959
  .long 0x11b18853, 0x29561b3f, 0x2573ab34, 0x909db1bc, 0x5d5e284f, 0x5b0a7c77, 0xfe1a5d5d, 0xdecbd23a
  .long 0xab3c22c8, 0x8b7ee36e, 0xc550668a, 0xa672a1fb, 0xde164ba1, 0xfbb34b6a, 0x903d542d, 0x9964935f
  .long 0xe6ebf5e, 0x60fef429, 0x23def21d, 0x8a62c5ba, 0xc9a346e9, 0xd5e611e5, 0x9d39cbae, 0xe8c0cea5
  .long 0x3eae0b5c, 0x305e6556, 0x27a2a5e9, 0xc2cb6f99, 0xc69a0de, 0x6b69e3eb, 0x4f895509, 0xb855e881
  .long 0xe5a8a0e0, 0xa63b7b1e, 0x9e0b9443, 0x42308c88, 0x4c638762, 0x1d04607d, 0xe10d9eab, 0x45e252a0
  .long 0x5b639191, 0xec5e7c21, 0xce1f0a41, 0xb0d0744f, 0xbc5cbde, 0xa5a16658, 0x44f0d5f3, 0x19471c70
  .long 0x856c04e5, 0xb24f2f54, 0xd6650883, 0xde52fede, 0x36a2563f, 0x6524a403, 0xe45bb83a, 0x1d924010
  .long 0x51b34986, 0x59ef22b9, 0x282d50e, 0x15e293d0, 0x11216546, 0x43fe9cce, 0x7e7068e2, 0xf52f11e7
  .long 0xdc08d997, 0x38abed16, 0x50c29820, 0x8c4c359e, 0xe6e96475, 0xa8ed23da, 0x9f2e4f70, 0x4560261
  .long 0x8e732aa5, 0xd50e6ca2, 0x78f66bb7, 0xc778492f, 0xce1e3305, 0x1f7e6eb6, 0x6f6549ed, 0xe3717aa3
  .long 0x4a547ae2, 0xf44cd151, 0x79e5765e, 0xbf374ebb, 0x2228ec9d, 0xfdae0e4b, 0x245520b4, 0x9eaa356f
  .long 0x9f4287bd, 0x2717737f, 0xb3ee6f58, 0x81e14e83, 0xf42e921b, 0x5adee749, 0xacca84ba, 0x645e756d
  .long 0x3c23aebb, 0x4825273e, 0x14f19be0, 0x7a55e27f, 0xc4560fa8, 0x5c261098, 0x930fe41d, 0x5247f47d
  .long 0xd3b88f06, 0x519d9da0, 0xcf839bfa, 0x918b7c4e, 0x3683922f, 0x9b96400e, 0x1883ca79, 0x7283fb75
  .long 0x5593a8da, 0x205382c8, 0x630e6a63, 0xc47db0da, 0xe7bb1866, 0x883a96bb, 0x3f36d316, 0x4778b89a
  .long 0x125, 0x1b8, 0x16, 0x18f, 0x93, 0x13, 0x33, 0x157
  .long 0x146, 0x3a, 0x19d, 0xc0, 0xfd, 0x12, 0x14a, 0x1ff
  .long 0x6b, 0x15c, 0x149, 0x1c1, 0x76, 0xe8, 0x3a, 0x6c
  .long 0x1af, 0x172, 0x1e8, 0x1e2, 0x157, 0x24, 0x1f0, 0x46
  .long 0xd24fba9f, 0xf27a878e, 0x568f3566, 0x968366b9, 0xb5c6bc31, 0x7134f735, 0xc5a32a00, 0x84320285
  .long 0x341fcebf, 0xae209a96, 0x177dbac2, 0x82bca133, 0x1206a259, 0x6b7351f8, 0x8d27ccf3, 0xdc30d3b3
  .long 0x4139237d, 0xdd840812, 0x9aad3081, 0x1e0139e7, 0xc833ed9a, 0x428078da, 0x9067483e, 0x1c57015b
  .long 0xd621ab80, 0xe1c376de, 0x2304dbd, 0xa124bdb3, 0xce09fa27, 0x879381d0, 0x6529f3c3, 0x1404732a
  .long 0xcd9ced64, 0x8d2af096, 0xc266ef07, 0xc2b7d23f, 0xfdd2d5db, 0xe4958dce, 0x3d125f2a, 0x5726a2fd
  .long 0xf64bafef, 0xb728621a, 0xe67a2c9f, 0xd8d5a1e8, 0x297611d1, 0xcbe9b37, 0xeb832c09, 0x6b759467
  .long 0xd5178a17, 0x32cc8d3d, 0x7cd21c22, 0x1d20be74, 0x520eeb26, 0x21387af7, 0x7415a324, 0xaef75e6b
  .long 0xc4ea1b6d, 0xd63be95b, 0x1a10f662, 0x24ca954e, 0x126791e9, 0x7a027dad, 0x23c726a3, 0xe3a2f7dc
  .long 0xb7f85aed, 0x30f0876, 0xa69d1edb, 0x17469c1a, 0x6ec6f189, 0x3a882473, 0x77ce39ce, 0x192dcbc0
  .long 0x2be536c3, 0xf292cce, 0xa742059c, 0x35d412a6, 0x3eb67ef5, 0x1ee58067, 0x8fdc08d4, 0xbb1ee803
  .long 0xc1dea998, 0x985566d9, 0xdf28f11b, 0x70c97ca0, 0x1aac317f, 0xfaafcd62, 0xfec8b78b, 0x6b8d91b8
  .long 0xad803558, 0x526acf14, 0x48a7a1f, 0x2abd1b65, 0xe250dca3, 0x6f73a207, 0x53c2dd26, 0xe8a8e86e
  .long 0xfa590e8d, 0x2a2b9072, 0xc698082b, 0x25a63b3e, 0x52979690, 0xc56b5fe, 0x449b4258, 0x350e2ae5
  .long 0x9ab4c5c, 0x2b490368, 0x1ad7ec5b, 0x3e098d54, 0x51fa236c, 0x16d5d29a, 0xa4460762, 0x5ce07874
  .long 0xc0a01899, 0xcb0d7f88, 0x89e101bb, 0x240a90f3, 0x7349241d, 0x21712449, 0x7a74121d, 0x79e6dc54
  .long 0x54ba754d, 0xd28d1a3e, 0x8b08f6f3, 0xbc52b19c, 0xf8621eb, 0x774c7b62, 0xf0b9a783, 0x6f9f0275
  .long 0x1192b0d8, 0xe3b32bd6, 0x1bae7b89, 0xaa1aa0a6, 0xadbd7d9, 0xe4b50585, 0xf748c72d, 0x419c3446
  .long 0xe8d107f9, 0x2fbe10ca, 0xc9bf4a0a, 0x4430d431, 0x89c594dd, 0x64cbfed, 0x5ef6756f, 0x2870c36f
  .long 0xd6fc39b1, 0xff9b3626, 0x98496127, 0x435f18e0, 0xe48c36e1, 0x90ae7630, 0xa1d82c27, 0xdcbbc5c8
  .long 0xf7af3c60, 0x2a8c06eb, 0x64619bbc, 0x7e1bde3b, 0xdcb69b11, 0xd5fdebe1, 0xfea53373, 0x8505aa35
  .long 0x6950bd60, 0x571853a5, 0xf8fbb491, 0xdf132d27, 0xf0076435, 0x63448f5f, 0xdbdd1ad8, 0xdcc66ace
  .long 0xf05c1c84, 0xa418e471, 0x65e24457, 0x1281a6c8, 0x6ca1705a, 0x66f240fd, 0x9d3b439d, 0xf8446345
  .long 0x91a30392, 0x13d21ae0, 0xdc592bc, 0xea189884, 0x62bf2c2c, 0x42ab53b9, 0x52b2cb27, 0xcc94e258
  .long 0x7936ff99, 0xcc3297a6, 0xb1a0661c, 0xcb24ca7e, 0x66e294e6, 0xa7d86689, 0xc85e2d73, 0x63ffdeb8
  .long 0xffaa3c28, 0xd296f2b6, 0xa9f28e1f, 0x2df71192, 0x19851bc4, 0x52f94c4f, 0xfbe36d7b, 0x3b843d00
  .long 0x4361fa00, 0x3fbeffa8, 0x159c463b, 0x9d3d8d58, 0x9ad37edb, 0xc1be2425, 0x5888666a, 0x84aa8828
  .long 0x84abbe30, 0x5863f4c3, 0xd0dc6f3, 0x439bcaf9, 0x326e6346, 0xfa3a8e9d, 0x9c045b88, 0xc8c06b23
  .long 0x250d71af, 0xb7302c8f, 0xe046fdd2, 0xc4ad4709, 0xe8ff271f, 0x4b60d42f, 0x424778fa, 0xa14b8b83
  .long 0x356cbded, 0xc716cc78, 0x325766a1, 0x40ebe9d6, 0x12efff25, 0x369579a8, 0x90b813, 0x9d61ac5d
  .long 0x58bf16a7, 0x2e01a616, 0xd48da14a, 0x85aa529c, 0x17cd4c66, 0x9ad05989, 0x4ce3a2b2, 0x46a66675
  .long 0x592b42e4, 0xd64b2336, 0x8030eac0, 0x83b90fd9, 0xca178997, 0x9b13f347, 0xbc77ffd1, 0xcf6d5472
  .long 0x6e20df58, 0x880a0430, 0xf5a39dac, 0x69478280, 0x33fa07e0, 0xff2aeb1a, 0xac861615, 0x675099bc
  .long 0x9174b497, 0xef8662a, 0xcb10bb84, 0x321ad61, 0x16572488, 0x454671f5, 0xf3537e3e, 0x79b9b35f
  .long 0xe9c3c4b5, 0xb800c37d, 0xe7969599, 0xe69d22ce, 0xdfce8656, 0x2504c617, 0x6111b547, 0xacb57892
  .long 0x5d20da8c, 0x1e37d3ff, 0x4452654, 0x80328ec6, 0x5035c38b, 0x9c993efd, 0x1b4d5e51, 0x59a7940d
  .long 0x37a5ae9, 0x860de512, 0xff0aa9f6, 0x6035a609, 0xc7e5553e, 0xbd0e500c, 0x5119127d, 0x1a8ebc42
  .long 0x85ee0dfe, 0x6933771c, 0xd665f723, 0xefc7a9d9, 0x9a7a9bf, 0x406a73b1, 0xf0483125, 0xc07c0d9d
  .long 0x6f4a479d, 0x6c35117f, 0x9725df6a, 0xd396877b, 0x46266bec, 0xc800bdbb, 0x30876422, 0xf8f10afa
  .long 0x9a634562, 0xe01e71ff, 0x9f175cec, 0xfc1c917, 0x65654124, 0x15afd195, 0x1fae2c1a, 0xa82dd546
  .long 0xf1317614, 0xb9bd4a6, 0x8454c205, 0x6744a993, 0x854d4420, 0xcd3e35f4, 0xf42ab7f1, 0xfefc4817
  .long 0x77cf3f6e, 0x3c06c831, 0x142f5fce, 0x485e1b7b, 0x38a5f346, 0x11e98247, 0x45387196, 0x2dac0bd6
  .long 0x99ddb56c, 0x979e0187, 0x2c246c18, 0x421ac76a, 0x7a62bb98, 0xaf155038, 0xfa9396e8, 0x2eac2b31
  .long 0x400a6584, 0xe843202d, 0xe6b25d54, 0x7399b0fb, 0x2183f901, 0x43734089, 0xb6c518f0, 0xbc05019a
  .long 0x72318547, 0x83cb7e7e, 0x5c46e2a4, 0x3e89fc29, 0x11b88c67, 0xd5ae79ca, 0xaa90dfcf, 0x4b96dace
  .long 0x82daf06c, 0xda17b647, 0x2e12c219, 0xe51d3b1f, 0x6115eb0f, 0x762ae7a, 0xe89be505, 0x4309d1c1
  .long 0x840165e, 0xa14b88af, 0xc9d1ac58, 0xd96bd58d, 0xedd44167, 0xad8a71d9, 0x26e67258, 0x5626c1ba
  .long 0xec512eb8, 0xd1da2dc1, 0xac667a7d, 0x856522d, 0xdfb821e8, 0x88a7e12a, 0x7c58012a, 0x4b9bd840
  .long 0xe2dadc2, 0x76bcf9ed, 0xedfdada9, 0xa2a44fed, 0x95624019, 0x22c4b61b, 0x6b9439df, 0xb2498d46
  .long 0x3b0f98c9, 0x808a0d55, 0xf1ca8525, 0x7b703ec, 0x5d75eb40, 0xd2a17622, 0xde2e41ac, 0x9c28509e
  .long 0xf4b6ad3a, 0x8590c74a, 0x888918b4, 0x572bcd4c, 0xf8b2b227, 0x181b553e, 0x48b0f0c5, 0xc7ac7062
  .long 0x971b9b26, 0x599a80a, 0x484345ab, 0xd27ee0a9, 0xefd171d5, 0x784b0652, 0xc1d58ea8, 0x7f5664ea
  .long 0xcf8f8f99, 0xb9db0092, 0x4d2e261e, 0x8eb66b10, 0x4fa64e5b, 0xb704c106, 0x3822d2db, 0x20a7ac50
  .long 0x3f28213f, 0x83a4076f, 0x24e0380, 0xd35a257c, 0x96269bef, 0x32e17504, 0x65c91352, 0xf09b8358
  .long 0xc2f270ee, 0x44425e49, 0x721ed110, 0xbf5902a, 0xc2dfdf57, 0x930bcad0, 0x48c109a9, 0xfc961258
  .long 0xfca971f5, 0xefec5e31, 0xb13d6c75, 0x9bec42c8, 0xfc5544d0, 0xd1838c4b, 0x6c97c2a2, 0xf3a627c0
  .long 0xd0625e96, 0x1ffea323, 0xa439ed56, 0x6453dd03, 0x2f17f451, 0xcf13f566, 0xd263176f, 0x8f0379a4
  .long 0xe7c87c38, 0xb8f11f72, 0xb6434f47, 0x6cc36cc9, 0xd4a6a152, 0x7c81cf64, 0x1f8b71cf, 0xaa3db6bb
  .long 0x18b0874a, 0xd0081cc4, 0xbe8dad89, 0x271c9295, 0x45b52fa7, 0xc505912e, 0xb273ce32, 0xd2a7c7a
  .long 0x20a88aa8, 0xff22afe1, 0xdce72f77, 0x351a055e, 0xdcacfd48, 0x1f270e93, 0x3aee2b2e, 0x78915266
  .long 0x7b2d7ac3, 0xa5eaec2c, 0x68241665, 0x37a92992, 0x16f1ae1e, 0x797f800e, 0xb601e6da, 0x7d607a5a
  .long 0xd13439c, 0x79770211, 0xac95b72c, 0xa6aa39ad, 0xf8f2deda, 0x60c33090, 0x72a76c73, 0xc916cd57
  .long 0x5ac3a6b2, 0x1a218587, 0xdc33320c, 0xb21c532, 0x10b53de8, 0xd7e730d, 0xfb588747, 0xe16b9e3e
  .long 0x25590e21, 0x5c2e07ef, 0x4f4af0d4, 0xcb980319, 0xa38d5811, 0xb7c8d2b5, 0x262278e5, 0xcd92cdb7
  .long 0x921e4339, 0x92affa84, 0x53b33e6a, 0xce2dd12a, 0x86d96a2c, 0x7f778543, 0x41255c49, 0x5062eb3d
  .long 0x138, 0x5, 0x147, 0x4f, 0x150, 0x41, 0xf1, 0x103
  .long 0x188, 0x1e5, 0x1c3, 0x3c, 0x59, 0x9d, 0x149, 0x19f
  .long 0xd7, 0x5d, 0x169, 0x12a, 0x1a2, 0x143, 0xc3, 0x168
  .long 0x1d4, 0xd4, 0x1cf, 0xd7, 0xfc, 0x137, 0x1d5, 0x5e
  .long 0x5c58c398, 0xeb7b389c, 0x5c594f30, 0xb5e968cf, 0x76651eac, 0xedbe9bd4, 0x20d83374, 0x51777f21
  .long 0xc39bce72, 0xdbf48359, 0x16da0f8a, 0x378b2ef2, 0x4d213d2, 0xe7ca81b2, 0x464c6e57, 0x114ddda7
  .long 0x49d8a62c, 0xbc5bddcf, 0x468953a3, 0x2678978c, 0xc6bfc90b, 0x72b523ca, 0x105e1f72, 0xef574577
  .long 0x2f6d1ec3, 0xc64486, 0xdbcb5101, 0xb0cf0107, 0x3419ee10, 0x8f03e0c3, 0x93455ebd, 0x9f23db01
  .long 0x3a11201a, 0x7b86edd1, 0xf834cf1e, 0x1c4112e2, 0xb289663, 0x397edc97, 0x4d946136, 0x9f2096bc
  .long 0xf6dad7a5, 0x596eeb35, 0xa4e0f4b8, 0xb93fdd2, 0x1e21a10a, 0xa0cb339e, 0x21092fe2, 0x38a234e
  .long 0x2e56e54e, 0x4a00d31d, 0x6cf9507a, 0xcdc8c2ae, 0x2401adba, 0xd39945af, 0x1530eb65, 0xee800b8c
  .long 0x5f94405f, 0xf215d01a, 0x82278a07, 0x481b07c9, 0x2e0957f1, 0xce17f583, 0x87f680d9, 0xc60add5d
  .long 0x95936510, 0x148cd3c, 0xbdd4771c, 0xae938674, 0x15c7091b, 0x74dd7b40, 0x620a05af, 0x20eeddc3
  .long 0xd6265233, 0xb2f7f4a9, 0xc056bd08, 0xb97e7479, 0x95f84891, 0xcb45705e, 0x870cd0b0, 0x1c3c338e
  .long 0x1daaa635, 0x497d9d1a, 0xd20830ef, 0xa66e6da4, 0x85d3b7f2, 0x9270b7a8, 0xc5339fd1, 0xcd3eb03b
  .long 0xeeb63ba3, 0x9714fba3, 0x941bdc0, 0x5b422662, 0x70efd168, 0x4d20703c, 0x5cc12e92, 0x26959f3c
  .long 0xf618c8ff, 0x3483f547, 0xcc7d2bcb, 0xbea7a63e, 0x3d656a5f, 0xdabe293d, 0x168f6f96, 0x6a2d1fdc
  .long 0x61197e41, 0xcfd9df8d, 0x9d822fbe, 0x6fe4303c, 0xe7130db, 0x103d6e5b, 0xe125a254, 0xf617d01d
  .long 0xf40be96c, 0x27c244e5, 0x9e28441b, 0x76540cc8, 0x52b6a159, 0xc1e0b784, 0x434197c8, 0x380be644
  .long 0x1dfa253d, 0xb16c815, 0x49a8ced3, 0xb10173d6, 0xcec816c1, 0x5f520ec5, 0xfe3ee1b1, 0xbb1a2a14
  .long 0x58a2be73, 0xb4b1ec0f, 0x84a7dbdb, 0xfe44210b, 0x5521f113, 0xa19c58d7, 0x24dc9764, 0x6a883c03
  .long 0xee5b9a06, 0xe3cfce3d, 0xf5e7f70, 0x27e60ed7, 0xd4b71dd7, 0xb83c72d2, 0xd02eb414, 0xa167aef8
  .long 0xde883dba, 0x4d2b0560, 0x18145e15, 0x74d8f84f, 0xf94af5ca, 0xa15d9ea2, 0xfd05e8cd, 0xa93781bf
  .long 0x3a5a877e, 0x5a255e38, 0xa40e34a7, 0xd15b934f, 0x83e1893c, 0xfd92d8d9, 0xa0f8c125, 0xe36781e5
  .long 0x2c1237ff, 0xfe25dd6c, 0xc8b877d7, 0x335d94f9, 0x41f304f4, 0x5cfe88dd, 0x4e7c5f02, 0xaf06e6c9
  .long 0xc4ea7603, 0x4253521f, 0x98426a1a, 0xa54ef766, 0x7e444e7e, 0x18433a32, 0xf9e2a4, 0x84d3ef4f
  .long 0xa4d31f46, 0x66522325, 0xf4ac8961, 0x9345ad50, 0x139ae525, 0x1ae9a8eb, 0xb4f4e28f, 0xaf0d235d
  .long 0xdb20cae8, 0x8a4cbbd2, 0xda689711, 0x3df8c8ce, 0x2ffa90d2, 0xd8a70574, 0x7ef1273d, 0xff3739b0
  .long 0x825a00b0, 0x20970334, 0x6b119f26, 0xe5e07d44, 0xbfda446b, 0xd31638cd, 0x5eba7c6f, 0xbf225fd4
  .long 0x73f08805, 0x24c2e2ba, 0x36ac173e, 0xdb79fb84, 0xd244dcb0, 0xdd69d491, 0x1848d471, 0x6b796383
  .long 0x76633ade, 0x1f8a8ffe, 0xcfbc6271, 0xf00b66ce, 0xc049e9ff, 0x1827073b, 0x24ed4538, 0x493bf254
  .long 0x3306cbac, 0xa8299af, 0xa67c57e1, 0xc653205a, 0x4b56ff1, 0x30f5853e, 0x9d87972a, 0xf83e3c59
  .long 0x5087b250, 0xffe70ac3, 0xa3766b04, 0x3ba3f413, 0xc1bdd85a, 0xf65d26fc, 0x8b2783cc, 0xd1af00aa
  .long 0x101667bc, 0xb023f756, 0xfaae8a3f, 0x67f3e407, 0xaa3186ec, 0xb56b7882, 0xe62ee48c, 0x2a76a66c
  .long 0x6305e53b, 0x4841c575, 0x8694db5a, 0xc7f6c594, 0xa2edf83b, 0xa2ddda8b, 0xdbab580c, 0xecccec8
  .long 0x8bc8be1a, 0xb379f7d6, 0xcdfd5a71, 0xab2efdde, 0x964e6c0a, 0xd1f9e482, 0xc0cf9f17, 0xb3a7e507
  .long 0x8afb635d, 0xe562828d, 0x975ec157, 0xa8fb215, 0x57f65998, 0xc90fd862, 0x43c51dcc, 0xdb3ac7f4
  .long 0x78f7c4c0, 0xb700eabf, 0x2310892a, 0xa3f8cb37, 0x24f2859d, 0x46c2611e, 0x56818e5d, 0x4a414241
  .long 0x3a3c329, 0x92c0dc0f, 0xe3a56852, 0x5f368ffb, 0x64c22c34, 0xbdef1449, 0xa12c5238, 0xb577fe60
  .long 0x2d8ccfe, 0xfb3f51b8, 0xb13111e4, 0x42fdf, 0x9712e172, 0x117ccca7, 0xb3beae37, 0x11c16f03
  .long 0xd7408002, 0x49d6234d, 0xc8e88507, 0x45719f0, 0x65185560, 0x84e302c, 0x92d6bab, 0x8c4ff08e
  .long 0xf029519e, 0x2b821e6b, 0x69fce46f, 0xc6f0aa85, 0xb4059c07, 0x1f0b6352, 0xbcccb2f8, 0x29317db3
  .long 0x41506d1a, 0x9bc9102b, 0x63e65dd4, 0xc59b84ab, 0x519d92ef, 0x59bca65d, 0x468351a, 0x42d076ca
  .long 0xb423110c, 0x4e4498f6, 0x7f91b22a, 0x6322cf37, 0xa8520655, 0x6a2e96d3, 0xcc8968c7, 0x84de7625
  .long 0xdae8369e, 0xc5f4ec62, 0x99e0cbb1, 0x588f7cab, 0x3f60b16b, 0x2b440d60, 0xfff30dad, 0xef670797
  .long 0x67c424f4, 0xebe3c76, 0xb179a802, 0xf9da15f0, 0x601777ae, 0x957df543, 0xd54cf12a, 0x7200db7e
  .long 0x2f9f40a2, 0xf589310e, 0xe24b1c21, 0xa0165602, 0x29b6640c, 0x993d6201, 0x3537a967, 0x76b5dde2
  .long 0x6cd767ea, 0xda30d8a0, 0xa357d1f0, 0xfeb6f0d0, 0xb2ee0438, 0x8ffa0bff, 0xdb792ba9, 0xd20828eb
  .long 0x7e2aeedb, 0xba60ca84, 0xb1f37bd3, 0xc46c7388, 0xa3395d5a, 0xdfd28ee8, 0xfd3ccedf, 0xf94438fa
  .long 0x7d908ca, 0x63cb9863, 0x78cdbfeb, 0x2d277448, 0x2f960b9f, 0x3e10f46d, 0x30f75007, 0xb621155e
  .long 0xd0123f50, 0x453c6984, 0x7004dc21, 0x49e8718c, 0xe8d773d5, 0xf72fd9b8, 0x9078d648, 0x3bdc8827
  .long 0x7f965970, 0x6b381956, 0x49df34c4, 0x71bd06ac, 0x10b05152, 0x6354059, 0x10c34b5e, 0x7d2f935e
  .long 0x87a351a2, 0xa25b2f90, 0xa68989a4, 0xd7d3f93c, 0xf0949025, 0xa4f266a, 0x37f4d638, 0x1bfead94
  .long 0xea3c19ef, 0xb14c11f, 0x780a0cd6, 0x29d9bacc, 0x12aa6e1, 0xa86a8aec, 0xe55e9ab4, 0x830d39a3
  .long 0xe9b700df, 0xcb3a876c, 0x4f275226, 0xad6c0a8a, 0x8412de68, 0x71ac9e45, 0xe2ba68c6, 0xf755140e
  .long 0x5612430e, 0xe46a712c, 0x4be488cc, 0x3f2fbd3f, 0x3eb32ff4, 0x8d02cd07, 0x588d6c27, 0xcc6bfe45
  .long 0x7892de61, 0xdf3f0248, 0x165a757d, 0x6b30cd1c, 0x8bd45cf1, 0x2efa2721, 0x40ea3961, 0xfabcde52
  .long 0x587de149, 0xf4c734bf, 0xd9f98ff9, 0x30831a05, 0x53f9d2c, 0xa3d124a7, 0xa8b77940, 0x57457634
  .long 0x3f3d4d24, 0xe929b2b0, 0xbeb0d49, 0x299ab0e1, 0x1feac3d6, 0xead20e98, 0x9dfa6ae4, 0xfd374abc
  .long 0x375e5281, 0xb22b910d, 0x2b527062, 0x784f78b, 0x78284a09, 0x5be3b74a, 0x932b4be3, 0xdf838d50
  .long 0x56850563, 0x3dd1792e, 0x7479ccac, 0x32affdb4, 0x43e71218, 0xf54167f8, 0xc25adb4a, 0x27901fa1
  .long 0xa8d54598, 0xdc251da9, 0x62bdf330, 0xe20396bf, 0x743342a4, 0xd15fc9b3, 0xd327cfe8, 0xcd27fd0d
  .long 0x18aa87db, 0x8b54c640, 0x28de5104, 0xb036315f, 0xe6113eac, 0x355273a5, 0x403e5703, 0x73b2dbc8
  .long 0x780f131a, 0xe8532ec2, 0xaaccd485, 0x755c85e1, 0x4cb24ee2, 0x5927f008, 0x5710e057, 0xbf469d5
  .long 0xbae7631c, 0xcbb3da2a, 0x85bb880f, 0x8fbdb0c3, 0x1c341b87, 0xf2d07423, 0x4c4567aa, 0x9065b972
  .long 0xd77bac71, 0xfc534a5, 0xd9ef0618, 0x59917af4, 0x2492e811, 0xecc0423d, 0xc9b52c0a, 0x494cd6aa
  .long 0xe04d4c4d, 0x63081154, 0x12986c35, 0xbf18efb5, 0x4f01b354, 0xaf4f9103, 0xad781aa, 0x1f89a6fe
  .long 0x47013e51, 0x1e9cd29e, 0xf617c466, 0x49ad73b9, 0x3cd9fd48, 0x48572543, 0x2b81998c, 0xa9a922f3
  .long 0x6b, 0x30, 0x1a0, 0x1f7, 0x65, 0x89, 0x115, 0x2d
  .long 0x5e, 0x17c, 0x16f, 0x152, 0x154, 0x1ae, 0x116, 0x10c
  .long 0x1b2, 0x7e, 0x14d, 0x2e, 0x19c, 0x65, 0xc4, 0xf
  .long 0x9e, 0xd6, 0x0, 0x1d, 0xcb, 0xb3, 0xba, 0x119
  .long 0xe83c70, 0x7f90823f, 0xda3100ee, 0x386c93c2, 0x43491e5c, 0xf5241bd4, 0x99ed9eee, 0x2673da3c
  .long 0x7a7216ae, 0x53121f97, 0x529dfa74, 0x41a5b0d, 0x5529790a, 0xdf7ab8d5, 0xd39f7f01, 0x2a0a32ff
  .long 0x6894838b, 0x5921f32d, 0xef0e2654, 0xaff5a3cd, 0xb19a3ffe, 0x580ae07, 0xdfc1b5c4, 0x409c709c
  .long 0xc903b447, 0xa6579db3, 0x1ad89319, 0x2a8f1d6d, 0xda1385f3, 0x97ff0a20, 0x2adb7441, 0xedb08a98
  .long 0xd9e105d9, 0x77f3e562, 0x7cd4bae9, 0x12165295, 0x6a3271af, 0x574476ab, 0x23661aea, 0xc02c1a6
  .long 0x8a25161d, 0xbd436211, 0xf7cb8112, 0xc10b2c21, 0xf24be753, 0xaae7d19a, 0x4f374a5e, 0x863eada0
  .long 0x5081eba3, 0x80b48947, 0x9faf50db, 0xb7dd864d, 0xf32da734, 0x10b16bd0, 0xbe853f34, 0x3583b2fa
  .long 0x3c313731, 0x6627319, 0xaa3d77eb, 0x218ce9fd, 0x921957bb, 0xf40c70dc, 0x639dcb93, 0x502d0788
  .long 0x6e47513c, 0x597b25c5, 0xcecc86d8, 0x8c0fb329, 0x288551b2, 0xc8d8e429, 0x2555c8fe, 0x5be4efab
  .long 0x2725e844, 0xc4a5ae56, 0x90fc757c, 0x9c69a3a, 0xbb86c96b, 0x9418d172, 0x19fc1916, 0xdc259cc4
  .long 0x92c455f3, 0x802bb354, 0x36bd34b, 0x85c1fe6f, 0x7bed53d2, 0x6e0f4da9, 0x1a054274, 0x79822e0d
  .long 0x49ce3170, 0x41be8b36, 0x509eeb4f, 0xe0447d83, 0xd1c1a652, 0x898eab47, 0xd1a84ade, 0x624c9227
  .long 0x3f61dfdb, 0x656afdfa, 0x9b3e5af0, 0xcc250324, 0xdb4ce96d, 0x335664ed, 0xc54e3144, 0xe5c524ab
  .long 0x683b5da3, 0x40f75770, 0xff5de241, 0x14b38d0a, 0xceb822ef, 0x303f030, 0xabb19b0f, 0x99b12eaf
  .long 0xb6044bd3, 0x60a14ba9, 0x125a7946, 0x13a54503, 0x3f812c08, 0x1e86ad30, 0x5d3f0837, 0x83e5d379
  .long 0x7021251, 0x7bb81bc7, 0xd9225eed, 0x3c81b57f, 0xfc27a7a5, 0xbfefa08a, 0x8d35e7d6, 0x9aca3895
  .long 0x3c6b2d37, 0x1e2af7d8, 0xae991f84, 0x3db53591, 0x739f4839, 0x1ce0b54, 0xd4d3c38c, 0xb96c6717
  .long 0x4911f738, 0xf4a81d03, 0x9906f1da, 0xf69b0ff2, 0xc4d2cf04, 0x16c66630, 0x3da90551, 0x3a6f036
  .long 0xb6e52602, 0x83131946, 0xc2f5cfd6, 0xc66e9d62, 0x5f7e0ba5, 0x510fd161, 0xbdde96d5, 0x4a8bc6ca
  .long 0x604f4ce2, 0xe99c9cba, 0x88a6a7b0, 0x1705d63b, 0xe944e5bf, 0x11d50eae, 0x2026c64b, 0x6284ac59
  .long 0x70c1eb3b, 0x1b3893ca, 0xf0516402, 0x5c56360, 0x61038585, 0x55d340e4, 0xc041f38a, 0x2907274b
  .long 0xc4f57324, 0x75e2f0fe, 0xc53f1ca, 0x4447c593, 0x62387d5b, 0x72b83da6, 0x206ee157, 0x1840c24c
  .long 0x936eaa94, 0xc0f69335, 0x734b4e78, 0x3e1e5b57, 0x94845aef, 0x26baac14, 0x60ddf0db, 0x858d57f2
  .long 0xe6b4179f, 0x3e15b2aa, 0x595ce23a, 0x7cb4c9a4, 0x437ebc5, 0x4f721b10, 0xffbad054, 0xfe98e9da
  .long 0xa2251b68, 0x3453a83b, 0x7bdd8e17, 0xf2af5a86, 0x355fff80, 0x7c587806, 0xe728f089, 0x3db00f50
  .long 0xb1dc5b7f, 0x4940abbd, 0x88b038c0, 0x58167bdf, 0x12b57583, 0x9be7d529, 0x5a92d4f8, 0xed476f11
  .long 0x8a8dfdd5, 0x6aad9099, 0xc4c4e375, 0x368c28fb, 0x7ab937f6, 0xd106ce8e, 0x872370ee, 0x7ea4e82e
  .long 0x79c6352f, 0x41dd74a7, 0x3a360bb, 0x265508d3, 0xf4a7244c, 0x19020720, 0x64717834, 0xf6d1ee89
  .long 0xa5e11fc2, 0xb226883d, 0x6dda1407, 0xf731ce49, 0xaec7a021, 0xb8631aec, 0x7fd6d388, 0x671de874
  .long 0x8352dc2, 0x90ccd1e5, 0x2d17d9f9, 0x26debc1c, 0xf5ae813a, 0x9f74b50a, 0x86f502cd, 0x8695f465
  .long 0x5b401d8b, 0x1c0f204f, 0x334aeccb, 0x64b52820, 0x2ee75783, 0xa8dd45cb, 0x293d64dd, 0x3c1df2e0
  .long 0x44c76b63, 0xc9e59289, 0xa22046ad, 0xcb483dce, 0x332c3e55, 0x71c80672, 0xcda7bc8b, 0x5db6e701
  .long 0xce4f5290, 0xfd87144d, 0xa8c934a5, 0x189976f3, 0xce372c5f, 0x691fa09, 0xa2c0b305, 0x5196d5e0
  .long 0x63cd9c38, 0xeaf064b7, 0xb5f11f3b, 0x56a38937, 0x7b232e0c, 0xad2c5770, 0xeb231e12, 0xff4625ff
  .long 0xba4df024, 0x4b2ed6c4, 0xfaf65e4b, 0xe07feef7, 0x60fed464, 0xbd7aa5bc, 0x176a9823, 0x9e20f7d4
  .long 0xe6aebc08, 0x50fce5a1, 0x71f1e62f, 0xc9f33f9, 0xf4c0305, 0x2a41ed79, 0xc20df672, 0x78493bc5
  .long 0x101616dd, 0xdcc9d27d, 0xb7c878f2, 0x31c0be76, 0x27051ad1, 0x2765f5eb, 0xd0cb3521, 0x93c1e6b7
  .long 0xe766ead0, 0xd4512899, 0x1e555d88, 0xb2f64dc3, 0xfd14023b, 0x5e9b86, 0x4c708b5e, 0xd904c8fe
  .long 0x41346c70, 0xe3c00ed5, 0x4aa09563, 0x994a6199, 0x21a251a2, 0x258fd81c, 0x28afe295, 0x8ac9ee1b
  .long 0xca9881c3, 0xa8bd39a, 0x49966795, 0x9e97a524, 0x28452d3, 0x752926cb, 0xbfa80b25, 0xb07de0
  .long 0x70de5e8d, 0x85680ea7, 0x3f385cdd, 0x91c35386, 0x38614f77, 0xb5f8b337, 0x53e31fab, 0xae24900c
  .long 0xcfd1bd53, 0xd9f86b50, 0xbc68ade8, 0xb9772330, 0xba8ca784, 0xf314f88d, 0x55c567a8, 0x4198d731
  .long 0xff51c4e4, 0x42af77b4, 0x3e1ff46f, 0x4656e874, 0x7a9c4dbe, 0x70ec5253, 0x5465b9ed, 0x4387d3d5
  .long 0x5f354f93, 0x5281d1bd, 0xfb0d6264, 0x318921ea, 0x8e494588, 0x50472ca2, 0x5995788e, 0xd8545536
  .long 0x8035bc5b, 0x8ec12281, 0xb2f1feef, 0x521e8f58, 0xdebe5f4f, 0xcc8b217, 0x51f1fb0c, 0xfca41137
  .long 0x9b6a75af, 0xf8fb1b21, 0x1cc509cf, 0x79042ad3, 0x936854fa, 0xccd94d7, 0x4c198791, 0x65e4958
  .long 0x5edd8deb, 0x967cd8f4, 0x90dfa34e, 0xe39245bc, 0x4d958974, 0x8a0a62fa, 0x1101cefc, 0xd080c49e
  .long 0xe646e80, 0x4e6f9a35, 0x8ca31ef8, 0x639b17b3, 0x1f94ddda, 0x677ee9a3, 0x2c34ec6e, 0x17b6028
  .long 0x6d8f8a05, 0x85f9e972, 0xf5cb2150, 0x3be109b4, 0xc88c97e0, 0xc5aba379, 0x44d0e849, 0x914ea204
  .long 0x57e4ebc0, 0xa5b0ac78, 0x6d00876a, 0xbfce852, 0xb8e03bbb, 0x26bda03d, 0xee9a3984, 0x574e7f91
  .long 0x3667912d, 0x12154be7, 0xf9ac8dd6, 0x91d979f7, 0xf15a0a09, 0xc9a6e001, 0x54249e0c, 0xb0ff67e5
  .long 0x9fa03bd2, 0xfff80804, 0xe32b155a, 0xb487eea6, 0xba055935, 0xb1065f47, 0x89fae096, 0x817728ba
  .long 0x7a0cd6cf, 0x6a752b95, 0xec99c128, 0x1bb9808e, 0xd9dd9435, 0x401f1ca0, 0x54943c4e, 0xaf16a820
  .long 0x91c62455, 0x6d72f73a, 0xab034e33, 0x8f5ce9e8, 0xbb859e1e, 0x52d1d74e, 0x7d520621, 0x6c20fb72
  .long 0x9327c4d9, 0x9f058611, 0xfb4cb41a, 0x30f28038, 0xe8ddd5db, 0xc1f93f8e, 0x6777b9df, 0x16a9ba24
  .long 0xb41f04de, 0x33d1f5ea, 0x5009fdb1, 0xfb725582, 0x77f4ee14, 0x42bb65e8, 0x1f7b59e5, 0x3fc7a3
  .long 0x499c4b3, 0x88311c65, 0x7a8d5783, 0x820e9c03, 0x3bcd9648, 0x27b59966, 0xa60bb356, 0xc362b744
  .long 0x6dfef76f, 0xac314b5c, 0xcce32574, 0x9c791cf4, 0x63cbd7f0, 0xe8d7aeed, 0x5a16fce0, 0x17d9251a
  .long 0x770f29b2, 0xf9422c2c, 0x9cd18256, 0xffa625c1, 0x28487835, 0x882e8ee2, 0xcfd6ad87, 0x8d89715d
  .long 0x283dcc29, 0xb9685b35, 0x7fd50a9a, 0xe0253698, 0x957fc632, 0xcd57853e, 0x9d654b44, 0xbb9ad864
  .long 0x810a6cb5, 0x7570fd69, 0x89b23de6, 0x9a070210, 0xd2405dc, 0xd3978b64, 0x40a8c43a, 0xcf1ece6b
  .long 0x2a8c10cf, 0xeaf79bcd, 0x470611fd, 0xb1667730, 0x4c5b37cb, 0xb23a10b1, 0x76c0c935, 0xcdd5da28
  .long 0xfa5b8f43, 0x7afc35a4, 0x6b5054df, 0xc021cef9, 0x19fae369, 0x1d1a4c6b, 0x46c2073, 0x6bc02c44
  .long 0x620e6d1b, 0x2a2aebd7, 0xf6ff9639, 0xeaff127b, 0x720ef00, 0x18b86e8c, 0xffbba0bb, 0x4766c0a6
  .long 0x142, 0x1e4, 0x6a, 0xae, 0x146, 0x116, 0x5c, 0x174
  .long 0x34, 0xcf, 0x1e7, 0x16a, 0xdd, 0x138, 0xd0, 0x61
  .long 0x16c, 0xe9, 0x144, 0xf9, 0x93, 0x19d, 0x11c, 0x141
  .long 0xb8, 0x1e, 0x1a5, 0x166, 0x18b, 0x8, 0x39, 0x1f0
  .long 0x5ede077b, 0x217f1d66, 0xbc4f2e1e, 0xf40e0c48, 0x2f8ce227, 0x9b361a98, 0xa0968cc3, 0xd6aa6642
  .long 0xcdbc19e6, 0x27df92c8, 0xec87a110, 0x4c2556f5, 0x1bb5a8b8, 0xde88202c, 0x55e548e3, 0x2987a2f3
  .long 0xcc926a30, 0xf8ed5654, 0xde5b7145, 0x663d3ebe, 0xb771a5f4, 0xc36a8412, 0xf6f7b6d9, 0xc6611483
  .long 0x694ac569, 0x595a3463, 0x96bd7f4b, 0x76ca3d85, 0x410f26e0, 0xcbaa05e8, 0x21289d0c, 0xc5d70e43
  .long 0x3b70ef2, 0x1d6ff3c4, 0x2887c7b9, 0x9654abb7, 0x9b3ef0f7, 0xd992e581, 0x93fecf8b, 0xa99e3a87
  .long 0xbdaf4e7b, 0x73e26cff, 0xa273a72d, 0xb7a0f1e7, 0x349f8766, 0x5b1bdefd, 0x9f5c2333, 0x9759fa1
  .long 0x707a1356, 0xd905332e, 0xb6a6014b, 0x31bccfe4, 0x34bdb018, 0x7133303e, 0xcf925436, 0x63e8f26f
  .long 0x2ef6868e, 0x76ddcaee, 0xd6aa23f6, 0x173ef68d, 0x7ba550fc, 0x387dc66, 0xba29288e, 0x4faac88f
  .long 0x82b42822, 0x88fdcc9e, 0x2ac7d30f, 0xddfccba5, 0xc1a9710a, 0xa3689391, 0xf481b981, 0x42594898
  .long 0x57ce77d0, 0xe8fea69, 0x5a4cd8c5, 0xd37c7108, 0x1717d16e, 0x40195e94, 0xf30ab5a9, 0xb28de096
  .long 0xa706d04a, 0xc439bb52, 0xc10ca46d, 0x2d3add3f, 0x121a8d0a, 0xafd6232c, 0x9ca44a9d, 0x5d3cdae6
  .long 0x7933e500, 0x95dce36c, 0xb9a8e59a, 0x97d94b7c, 0xbd0be8e4, 0xaa8e9647, 0x40e842d4, 0xc3d56072
  .long 0x45187fc3, 0xbf8d1452, 0x4eb9a9d3, 0x5c4fe0de, 0x445c41c2, 0x72b8c3d8, 0xcbfe1a3d, 0x46aaf89d
  .long 0xbcef28af, 0x11250820, 0x4788e828, 0x8bef48a0, 0x245b3fbb, 0x154c01cb, 0xa42f54a0, 0xa5dbb00
  .long 0x4a710dad, 0x88e50053, 0xcd8ed7eb, 0x691798cb, 0x454fd51, 0xe6e6a7ea, 0xd88fed63, 0xea3c5949
  .long 0x1451eaec, 0x1bee46ca, 0x93c57ed6, 0xfccda78e, 0xe53e98e3, 0x8863aeb5, 0xde58889f, 0x88bb1d30
  .long 0x690e08e8, 0x28a3fefd, 0xe0fab21d, 0x1df22dfc, 0x645be277, 0xf0b6b95a, 0x5aab3ea3, 0x5cbeacda
  .long 0xce243c7c, 0xcb8a69d9, 0x5b8ee213, 0xa1772117, 0xdba89d60, 0x1c79374f, 0x9184d77f, 0xe2967e2d
  .long 0x4740e9b9, 0xb4c8f81a, 0xb22e8a74, 0x188b8027, 0x54a915c3, 0x9e0e3de3, 0x337a61bf, 0x8a8eb3ad
  .long 0x86415921, 0x673e5b55, 0xbc5e2602, 0xba4c17f, 0x4f999443, 0xce3e14ea, 0x4e55e90a, 0xfbaba781
  .long 0x737d8591, 0x9f6369d9, 0x56310582, 0x4c3f10c1, 0x687c6e51, 0x9c738e48, 0xb79ddbe2, 0x3de16e7
  .long 0xee6fe37c, 0x806df99e, 0xe6bec707, 0xe2d0c6dc, 0x3a135ef7, 0x6c4ede4, 0x2d57ea67, 0x2429c7b0
  .long 0xa2d49931, 0x39fe24c3, 0x84969be7, 0x9f749c91, 0x7cde1142, 0xa6fedeba, 0xa0693ee8, 0x7cc0210b
  .long 0xb7140a85, 0x9586bccd, 0x5ae210a7, 0xc84fe28, 0x4b483424, 0xe12b511e, 0x272cacc5, 0x8832e9cf
  .long 0x2838964e, 0x33a2a1c6, 0x5ddbbfb, 0x66fc3f2a, 0xb8ca224, 0xec916ba3, 0x746aa1ad, 0x564a1c17
  .long 0xc9d58d9f, 0x3514f3ba, 0x211bc2a, 0x921af8ed, 0xad2bbea6, 0x332dbfab, 0xba6379e5, 0xbda41db2
  .long 0xb8d79235, 0xff1daaa4, 0x9b4598f7, 0x8d8282a, 0xdd0547d5, 0xacc6b5bb, 0x94877f5d, 0x59bcd02
  .long 0x50570bd4, 0x11c975ad, 0xcee6446c, 0x7289a6e2, 0x7c20347e, 0x1212cb5e, 0x1cb563e6, 0xebf03e1f
  .long 0xce354509, 0xdcca20e, 0xb13ea3bb, 0x74b3b45, 0xd7b7b23, 0x9413b9bf, 0x950fe3d7, 0x6ff06f7a
  .long 0xd1a4e223, 0x799dc4c7, 0x484cfc18, 0x1302a1bd, 0xbf0d52c2, 0x207b9a0b, 0x81fbd18c, 0xfbc81259
  .long 0x44b1a55b, 0x26adbb20, 0xd8e5d82e, 0x39af9d8d, 0x10b7a156, 0x5bb34c17, 0xce3c731e, 0x9fd9b46f
  .long 0x53c2ffdc, 0xf820a9e2, 0x5655a0f1, 0xaf098528, 0x6bed0d3e, 0x5b1ebcb5, 0x559f4e94, 0x691ed4c6
  .long 0xc70219fe, 0x6d45381c, 0x3876e7c9, 0xfccd5c4e, 0xec1deb11, 0x32b5c1e2, 0xa3d91, 0x6e683b93
  .long 0x2d62409d, 0x59886522, 0x6be1df3c, 0xb90275c1, 0x4f8e7b6b, 0xc13d351c, 0x22c58f7f, 0x48587288
  .long 0x85b5621f, 0x792fd579, 0xa9fe377b, 0xd108ea9c, 0x496caebc, 0xd33dbaf5, 0x66ce4724, 0x376583a8
  .long 0xaa0ec810, 0xb48c2812, 0xe3b585b0, 0x429aaae6, 0x4550703b, 0x22982258, 0x3e62c8aa, 0x7137ee46
  .long 0x13b387fb, 0xa4c1ca42, 0xbb4d99fa, 0xaceab5e1, 0x24959a45, 0xdaf0b398, 0x60adc8fe, 0xa3564726
  .long 0xcc3b5575, 0x2e0f87a0, 0x631a791f, 0xaa7b43, 0xce83e99b, 0xb11e393b, 0x865da7bc, 0x3bee07e6
  .long 0xec5f6b68, 0x50bb5ca3, 0x83cc824e, 0x5da55905, 0xc6bf38e8, 0xac6cab63, 0xd2e4973c, 0x75b6c055
  .long 0x6caee322, 0x79ed4be, 0x1ed990ad, 0x387e6cc, 0xc842a2b6, 0x4666db11, 0xa133ffc5, 0xbfb1209e
  .long 0x28972833, 0xd2663951, 0xf318769d, 0xb81b8b35, 0x67180a60, 0x8a73545c, 0x69fe3615, 0x4e20ee9c
  .long 0xe505db69, 0xf488fd76, 0x66a591a1, 0xa301e805, 0xb183692a, 0x5bd60d08, 0x6738dbd8, 0xb0294bdf
  .long 0x7d060a2b, 0x35cd0ea6, 0xe82ae760, 0xdce9ae9, 0x88700a38, 0xf90f1a65, 0x6a045f03, 0x12db9e4d
  .long 0xeaafe9e7, 0x2779b343, 0xacedbd3c, 0x7697393c, 0x6fb4040b, 0x938e7a4c, 0xb3fba15c, 0x73807431
  .long 0x491f5628, 0x73695ac, 0x75b9a96, 0x5d72ff02, 0x67193b40, 0xffbe98c4, 0x636a1e02, 0x7333b6e8
  .long 0x8f65d6d3, 0x564f369f, 0xcc2ea02, 0x9ef54832, 0xaa93b4a8, 0x5ed00e28, 0x564d77cc, 0xd938e0d8
  .long 0x8e0354fb, 0x2efcafc3, 0xd81e9ab6, 0x1605afed, 0xd9d21043, 0x58b48fa6, 0xa3829921, 0xb65b7f96
  .long 0xc92ebba7, 0xb381a36e, 0xc8d8be85, 0x9d567b6b, 0xdf7fc715, 0x293bea68, 0xeb819a19, 0xd42ba90f
  .long 0x77a1b217, 0x249c677f, 0xf4c709e2, 0xe70869b4, 0x1d1560bf, 0xcaae5e12, 0x56a3265a, 0x4f2bf483
  .long 0x4b40846d, 0x1cfa05da, 0x7255fd33, 0xdd1135db, 0xf0154938, 0x9d80c7b4, 0xedd05507, 0xeddbcde6
  .long 0x324c3be, 0x46adc581, 0x60898fd, 0x6797466a, 0xdd8a6c31, 0x3e3631f3, 0x5ac833a8, 0xd6b5d6b1
  .long 0x947c9701, 0xe303ef5c, 0x783e0e27, 0x878c2bf3, 0xf877769c, 0xab02db55, 0x4be78fa1, 0x70957672
  .long 0x574b9911, 0x6286e034, 0x5787a512, 0x3775cd, 0x1fb89808, 0x8e4f000a, 0x22e7a2af, 0x6d207801
  .long 0x84959392, 0x46bf5009, 0xb9e0db26, 0x42ba5ef1, 0x468136e7, 0x855204e4, 0x8bb45018, 0x4383a2e8
  .long 0x1f773b3c, 0xf1c910df, 0xae02924f, 0xe16453c6, 0xbcc7f72f, 0xd8ddc323, 0xc7ae8456, 0xb4814e0d
  .long 0x6f3be1c2, 0xe018d6ec, 0xd9d9790d, 0xe0408646, 0xa93b77db, 0x5b3869b0, 0x5f55bfac, 0x14ca5bc
  .long 0x11595e03, 0x68b7836e, 0xd7cb59aa, 0x46eedc75, 0x26ad6802, 0x1734b498, 0x79fdc943, 0x72cb4d58
  .long 0x662e6690, 0xfa5e03df, 0x73eee0b3, 0x1d5e8372, 0x60e8f8be, 0x2bb374f0, 0xb80dae2c, 0xf27dc919
  .long 0x7158640a, 0x81b55581, 0x4b82bd10, 0x3a133bb8, 0x6f2eb1ef, 0x3725c3cf, 0x9336e69a, 0x8ad8330a
  .long 0xf6c6f3a3, 0x37f1f1b3, 0xd395f456, 0x6d0d81ac, 0x2fb3f5de, 0xdb951bdd, 0xb0c273c8, 0x47b8adf6
  .long 0x79a1c7a4, 0xe8ac31b2, 0x1bc5569b, 0x3432ba31, 0xd336a03e, 0x4a9eb3a7, 0xfa7de6f2, 0xfab57913
  .long 0xf4af27ac, 0xa28212d9, 0x90403de1, 0x512c7706, 0x9e1e6c1b, 0x79e1affe, 0xa07340e8, 0xc8065d26
  .long 0xf18f9aaf, 0xa32adec4, 0x726cfa8, 0x5b97f98e, 0x62ce9565, 0xab1c8d5d, 0x2ac049e4, 0x411735e5
  .long 0x4aea7f6e, 0x9f1c8d67, 0x79181e65, 0xed89d6a8, 0xa671eb2e, 0x2601182b, 0x852b0108, 0xedcf7b09
  .long 0x13d, 0x189, 0x1b2, 0x164, 0xc4, 0xc4, 0x115, 0x14
  .long 0x10b, 0x1a3, 0x48, 0x18d, 0x162, 0x88, 0x6c, 0x1df
  .long 0x122, 0x17b, 0xe, 0x1cf, 0x126, 0x93, 0xb8, 0x1bf
  .long 0xb5, 0x1d4, 0x165, 0x19b, 0x1c5, 0x14e, 0x7c, 0x49
  .long 0x281aa477, 0xba8de508, 0xa9f366e8, 0x70baf6c6, 0x3f959178, 0xbfda9c69, 0x9f66f825, 0xe689a966
  .long 0x37a2690, 0x2194089f, 0x68e3c63c, 0x425b97c2, 0xd6ab0250, 0xf7d79753, 0xd73fd63a, 0x2c59175e
  .long 0x82ccff22, 0x37b632c9, 0x84e5697f, 0x9d47a6fc, 0x2fc8dd5b, 0x25ecd518, 0x694d196d, 0x76e3de47
  .long 0x689edbd8, 0x10c6eb80, 0xb4b620df, 0xce187c90, 0x60e06a91, 0xde7fe03e, 0xbca3890b, 0x13e924dd
  .long 0xd97015bb, 0xd7cd6c1a, 0xaaef5419, 0xb4662fb5, 0x2c37d4b9, 0x2f29ae97, 0x5fb7eb0d, 0x3c92dc31
  .long 0xa8cfac9, 0x1c3647c6, 0xdfb1cbe1, 0x8347ef0c, 0x173edcc4, 0xdc96a12a, 0xbd006a95, 0x5c80560b
  .long 0x4942d988, 0x78ad054d, 0xf3e644ce, 0x81e92b28, 0x4a3e6d8e, 0x1d1ee24f, 0x86b0e25e, 0x299c1d36
  .long 0x7fc4e58e, 0x8680d15a, 0xef06c4b2, 0x2ea74a80, 0x1be359ec, 0xc23b073f, 0x25fbb721, 0xc5a02621
  .long 0xe6c0175e, 0x9a3f17b3, 0x47c3df1d, 0x7e104b5b, 0x875f3835, 0x2a0a719d, 0x4d454b83, 0xdfce872
  .long 0xfaa26d0e, 0x4997bb1c, 0x596a3b02, 0x9a4ffd99, 0xc82e87be, 0x524bfe61, 0x4900cddc, 0x6e544680
  .long 0xb55eaac1, 0x4d220d9b, 0x51530f5c, 0xc836e8c0, 0x966c3989, 0xf71c720, 0x573aee6b, 0xd67bdd5
  .long 0xde1fb03a, 0xdd8b099, 0x836c3258, 0x606c8ed0, 0xf225948e, 0x4a4b51df, 0x157a396a, 0xf0774980
  .long 0x94ec73c6, 0x9ff5d410, 0x7e773987, 0xcf555635, 0xaeec0efe, 0xbc26c817, 0xa5ae4329, 0x5b10468f
  .long 0x8f79eb10, 0x3142e745, 0xc2ccec56, 0x5b87fdb2, 0x6049cc84, 0x684a5a05, 0xd56eabfd, 0x3dc7ad6
  .long 0x6db6aed3, 0x8ca64638, 0xdda00fea, 0x91415307, 0x6a579227, 0x8119d79c, 0x3a425823, 0xda60d7aa
  .long 0xd888b246, 0x2abe492e, 0xba7a4824, 0x62f57eea, 0xbbf76cc6, 0x2a635c56, 0x6c8f8779, 0xa6e8856
  .long 0x4b9f118e, 0x271b2700, 0x30fffd4d, 0xdd8c4fdf, 0xedf07446, 0x59bcf323, 0xae7be6bf, 0x3eb0c4b9
  .long 0xe63e2218, 0x9b5c8a52, 0x64b17bf3, 0x8873c845, 0xa38f44a2, 0xb07150f8, 0x36537120, 0x4ad53249
  .long 0x502e9669, 0xedde5d94, 0xfa9bd571, 0xe983a4bb, 0x9367d2dd, 0x83c34fe, 0xa739750, 0xc0d6828
  .long 0xa6a2dbde, 0xbae72875, 0x8c2f5bfd, 0x5ef7fda9, 0xc627af23, 0x16550305, 0xfcbf5466, 0x732a16e2
  .long 0x68360c57, 0xe28c340d, 0x4d22e430, 0x469f0ab9, 0xc2f6f20e, 0xb0e24185, 0xa0e9562e, 0x58c203eb
  .long 0xb64c5a15, 0x8a87246d, 0x7c28c1a0, 0xea142112, 0x935f5082, 0xb4064b41, 0xce6743fa, 0x607e94f6
  .long 0xb7e2bec8, 0x204b1c98, 0xd5f895bf, 0x66922bd0, 0xedc3eab0, 0x96fa42cc, 0xb1df6c99, 0x3a6a475
  .long 0x3b460908, 0x70366569, 0xb31b82b1, 0x313d7bf0, 0xec3a1896, 0xf8fe6985, 0xda6a22fe, 0x3845968
  .long 0xa568cf67, 0xe0f7e70e, 0x154428a9, 0xcf3d8734, 0x8ec07a86, 0xc71c5639, 0xe022bcb4, 0xd8e4733b
  .long 0xb826abb6, 0xf72bb7e5, 0x6288fb0b, 0x8291530f, 0x6f3f724b, 0x7a8ba0c1, 0x58c7cd6c, 0xd5a9fa72
  .long 0x5674555c, 0x10619114, 0x38c29eb, 0xf85d701c, 0xb2fd0a94, 0xc7dfbdce, 0xf1514e6f, 0x51e8be1b
  .long 0xdc6fc5e7, 0x7e13fe3f, 0x71b9d0d6, 0xe0dcc6ea, 0x991d613a, 0x35e31b43, 0x6c842a1a, 0x508ab1bb
  .long 0xb34940b9, 0xb7ec76c7, 0x88eafe0c, 0xace3c5f2, 0x8aaed7b4, 0xc22a784, 0xe430bdd3, 0xc3b89a8a
  .long 0xa9af883e, 0xb434db36, 0xbda4faf4, 0xd32d3813, 0xf862e65, 0x4d403fef, 0xd01f3dc2, 0xc31cf7f9
  .long 0x2231acf7, 0x30c6fbc5, 0xdbe907ca, 0xabaa9767, 0x7b291e9b, 0x3b9b7ff0, 0xace81a73, 0x66854f4f
  .long 0x963332d3, 0x7f6ea52a, 0xe421362d, 0xa6aa6145, 0x7856dd56, 0x18b23f44, 0x74673f8e, 0x6928d588
  .long 0xa7edd56b, 0x62007d1c, 0xde0ef102, 0x9aca13a3, 0x60b1e16c, 0xbfd72661, 0xdebc1440, 0x63389258
  .long 0x619842d7, 0xd92677f8, 0xb49ff0aa, 0x631be25b, 0x2eeaf7d, 0xcbc76c04, 0xb17b1efd, 0x3abd05bf
  .long 0xccec04ab, 0xc5218c39, 0x5511e6d8, 0x4b439697, 0xb7d75c1a, 0x71aa6b08, 0x72d95ed, 0xaa2ef70a
  .long 0x23e5cd22, 0xc60a4330, 0xe3fe5bae, 0xc5f69096, 0xde72e7ef, 0xcc822aee, 0xacd17c1d, 0x2eb4f551
  .long 0x686b38c2, 0x7e9e3f44, 0xd8724d7d, 0x55d5e59a, 0xa0bd9ce, 0xc064406, 0xebea79c6, 0x26d9b708
  .long 0xf6c3e86d, 0xb62a353a, 0xd53cfa1a, 0x7f0f114b, 0xc6c05457, 0x927f9612, 0xd8f50755, 0x734f4eb
  .long 0x503fc0e1, 0xea576ac7, 0x16c2a8fe, 0xa0a82de9, 0xd3d7aac7, 0x6d2063c3, 0x721cc592, 0x26435597
  .long 0xb4141f2, 0xe995702d, 0x7a1655f6, 0x16fbb7fc, 0xa4c48da3, 0xbbbc60ee, 0xaedf835e, 0x9cdcf304
  .long 0x9a8b5042, 0x276c7dba, 0xa8f57a2a, 0xd03153e6, 0x956bff01, 0x17093b78, 0xe962a17a, 0xd141641a
  .long 0x84f414f8, 0xec2634ca, 0xa1ab182e, 0xbd83a1b, 0xfbbcbf36, 0xd038de6e, 0x7172267, 0x69aad068
  .long 0x641d2d0e, 0x2ebe1e79, 0xb1e440a4, 0x2d08c69f, 0xeac6d212, 0x3e963c8e, 0x5c7f720e, 0xc143a6b7
  .long 0x6f98d8f4, 0x77da400d, 0x5a7d62dd, 0x8e7511c2, 0xf1fe44b1, 0x90b825d9, 0x9caec588, 0x8395880
  .long 0x969824bc, 0x3b653bbc, 0xe0a170e8, 0x9be91ec, 0x9c975fd8, 0x43980fa3, 0x3776035d, 0x71a3498d
  .long 0x194d1a70, 0x500d3608, 0xf84eddf5, 0x961d38f1, 0x570bd7f2, 0x9435e0bd, 0xfe5a123f, 0x84f33834
  .long 0xfdd87e28, 0xddae70fb, 0xd979c261, 0x34343282, 0x29ae1048, 0xd8bfb275, 0xa6e954e8, 0xd76d8129
  .long 0x1805535d, 0x1cc4aff6, 0x23f0639e, 0x3e530aa5, 0xb081ecc7, 0xb96be6e9, 0xa1a2b8c2, 0x22737458
  .long 0x89085159, 0xcc9093a2, 0x8f4833d9, 0x31395951, 0x90d75cd2, 0xa622988b, 0x2982507f, 0xe8cb4c9e
  .long 0x98ec657e, 0xae30c1c3, 0x904a896a, 0x182e6277, 0x84a3c24b, 0xd1d95017, 0x2a199bff, 0x97c7f84b
  .long 0xcb3317d7, 0x7a162377, 0x68fe56ac, 0x80b84e73, 0x661a1361, 0xcb4b729d, 0x14ceeeee, 0x4ccffa4b
  .long 0xdae68a41, 0x8849b270, 0x9edf1099, 0xbd7b00df, 0x9304ff35, 0x6eeaa1e, 0xbcff2f95, 0xf178c0ea
  .long 0xd59a657a, 0x88b2f609, 0xa566b116, 0xaf10ae6, 0x8a9eb5a2, 0xb8cc749e, 0x428f9c01, 0x9c0ad925
  .long 0xca29d3b2, 0x9b4bb65e, 0x2fbcf020, 0xa8a5a3d8, 0xf88cd3bd, 0x37dab124, 0xa0594d58, 0x79a5bf47
  .long 0x53dffd5, 0x39323b48, 0x3c3ecfc8, 0x10530297, 0xd64c73de, 0xc208817c, 0x506eb99, 0x48f106af
  .long 0x98b04ee3, 0x9ad6a71a, 0xe460eb9c, 0x5559de6b, 0x6d7c7545, 0x948777f8, 0x844945bf, 0xcc1a77c1
  .long 0x8ca87bee, 0x9161e34a, 0x92460d36, 0x9946e4c3, 0xacbcdb8c, 0x3532ce60, 0x64370c9, 0x7dfa2b99
  .long 0xa2cea8be, 0x7c839bc9, 0xfe897796, 0xf3f647f9, 0xfd4baad2, 0xab3abce0, 0x2ab51583, 0x63e9964f
  .long 0xd0733fde, 0xff6e81e7, 0xcae359e5, 0x9eeabd10, 0x3bb9b158, 0x7c9e61eb, 0x4281d6c, 0x8f18b035
  .long 0xb506ebe7, 0x3bc6795, 0x43767ad7, 0x938a1884, 0xfc7dc961, 0x2cb9bb9c, 0xe58aba64, 0x428ffd59
  .long 0x89bf89c4, 0x86a74e67, 0x1488139c, 0xd3e58794, 0x6f919c5c, 0x7397c6e6, 0xbd6b899e, 0x124136b2
  .long 0x67d49c8e, 0xe4bd303e, 0x9b846bf5, 0x8c4cdcfc, 0xc63d3e8e, 0xf29da526, 0x4a2ad2, 0x37865788
  .long 0x2477b070, 0xeaa3800e, 0xcca49e20, 0xef42ea18, 0xc91c5c57, 0x90ad0bcf, 0x47baee4d, 0x589ab330
  .long 0xcd9d6798, 0x38040f52, 0x4698fada, 0x6a751a57, 0x5d53e3f9, 0x68949f4e, 0x628b7bc1, 0x665421a6
  .long 0x12d, 0x167, 0x122, 0x4b, 0xdd, 0xdc, 0x197, 0x99
  .long 0x158, 0x16d, 0x7e, 0x87, 0x7, 0x19c, 0xc1, 0x173
  .long 0xbf, 0x13d, 0x1d6, 0x82, 0x125, 0x189, 0x7d, 0x40
  .long 0x192, 0x1c8, 0x143, 0x1d5, 0x19, 0xa6, 0x1a2, 0x48
  .long 0x159b8f34, 0x54fb6a54, 0x99255da2, 0x3833cedf, 0x505cbcc0, 0xf4f6b112, 0x4c7ca68, 0x9d09e540
  .long 0x8a2798da, 0x73524efa, 0xab21de66, 0xae6d951a, 0x7feb62ed, 0xb31af2e6, 0xcdf08a8f, 0x9be1c64f
  .long 0x62a2fa40, 0xddbd7b8f, 0x310d4e46, 0x9bd6177a, 0x39242092, 0x286ec903, 0x6bd021c7, 0x9a05584c
  .long 0x6fb00613, 0x53991804, 0xbed2e402, 0xcbddf9e8, 0x9b24cc81, 0xe75b4f8c, 0xa2cd411f, 0xe43a1372
  .long 0x1bbcbba9, 0xf2dcedb7, 0x8351d879, 0xf86fa032, 0xe831ac3, 0x565cbdcd, 0x3ae303a2, 0x29b8619e
  .long 0xd524024d, 0x863f235, 0xd6680c4a, 0x6ee099a8, 0xb8c5a454, 0xb0a8fa8d, 0xddb6b46f, 0x69eebe18
  .long 0x8aa65c50, 0x99f364b7, 0xb130c911, 0x8c800aed, 0xe18dae9d, 0x1c30e27b, 0xfc28a98f, 0xe9b1c10c
  .long 0x57a9b816, 0xb418ca90, 0xf9d26aa0, 0x65dc1013, 0xea1b531, 0x552f710, 0x88485918, 0xb7004717
  .long 0x50def6fe, 0xfb435921, 0x2018cba, 0x3054e298, 0x11cc52d4, 0x2a144140, 0xb0d6cb39, 0x3656332b
  .long 0xeddef5c9, 0x86bfcd87, 0xbc71f3a2, 0xb4c59245, 0x3f92a951, 0xb2fd2562, 0x3513e555, 0xb911d9cc
  .long 0x7b34fafa, 0xc50445f3, 0xcceb01ac, 0xa4a22680, 0xfac41587, 0x5801426, 0xdf627238, 0x2b6aa0
  .long 0xb7876ff0, 0xb7f72539, 0x6e51dc73, 0x4dd12467, 0x3c62fa48, 0xb2ea51fd, 0x9e20ff0c, 0xd883464e
  .long 0x862a7921, 0xfe764478, 0x94cdb3da, 0x8d9aa694, 0x9ee5e0c8, 0xda6360df, 0x9ec060a3, 0xf9ad5f81
  .long 0x4fdaf0d7, 0xc6931a33, 0xb63176fa, 0xa7391b45, 0xf7aab65e, 0x110c90ad, 0x923c5b4c, 0xb5c1aff6
  .long 0x3ca3fed1, 0xef66fe43, 0x2130733c, 0x96ef0fd1, 0x2d6c17ff, 0x1f9f7638, 0xc92eb917, 0xce464e33
  .long 0x4acc411c, 0xdb250908, 0x3d9a3faf, 0x99778bd0, 0x32f526c8, 0x9cc8b117, 0x69543b12, 0x9c998595
  .long 0xcdc4bf3b, 0x3adae5a9, 0x3fef4851, 0x1e0dfb74, 0xbcf9988b, 0x1667f6ad, 0x52165ecc, 0x207d1f47
  .long 0xd76ed06, 0x6d9e1386, 0xd4fca721, 0x6fc091df, 0xca23cd27, 0xc56dc2fc, 0xa1254fcd, 0x45900114
  .long 0x8031edf9, 0x12251be5, 0x363994a6, 0xe6218b61, 0x91cbae08, 0x7b9c683b, 0x706afc23, 0x2b4da26f
  .long 0x2529eb7, 0x8b1c645a, 0xe186141c, 0x7266333e, 0x176d568b, 0x38d2bbea, 0x9ec2ba09, 0x76b16d8f
  .long 0x7b65a7c2, 0x536f69fb, 0x4ec6b967, 0x9a007b8e, 0xf32ab2ee, 0x61d25981, 0x9313713, 0x82497545
  .long 0x4bd10038, 0x1636130b, 0x2f6fecb2, 0x46737269, 0x6cd17b4a, 0xc0e54268, 0x4b100dd7, 0xe6034fcf
  .long 0x4aa74a80, 0x1558d404, 0x8b378d2e, 0x2c851b3b, 0x7e83833f, 0x7fe66a4e, 0x3a0d039a, 0x4df4eaf3
  .long 0x2d3e7d64, 0x2607e82, 0x3b935742, 0x933993, 0x2763ec8f, 0x126ae77f, 0x83001812, 0x1b3fc02d
  .long 0x45f78cbf, 0x9a9a19e2, 0x10556b0c, 0xf342c9d9, 0x33b534a1, 0x920a1f6, 0x8e44f83a, 0x8416aa6c
  .long 0xa7e52a7e, 0x13f0037, 0xa74d7d57, 0x65d039a4, 0x3919389, 0x28b70999, 0x39273307, 0x2c470e5f
  .long 0xbc4fe571, 0x230f760a, 0x4eee57cb, 0xa9a95385, 0x79e0b858, 0x2d1cc7f9, 0xcb09d2af, 0x4a52166d
  .long 0x3e991f30, 0x39a66cf1, 0xe01548e3, 0xc98cedb8, 0x7ea38740, 0x7334ae5a, 0xd73b54e2, 0xd2041c96
  .long 0x1c193a1, 0x728ee9a2, 0xd874b5b6, 0x729310f3, 0xdb9ddc3d, 0x381be827, 0xd2b8fa23, 0xf2e7fb28
  .long 0xffe326d9, 0xf56dc94e, 0x9ade2cc5, 0xe2fcb335, 0x9ddd5cbd, 0x5f3fdfdd, 0xe30f8f2f, 0xd84d5017
  .long 0xaa58bcac, 0x6ac5e225, 0xd410580, 0x10723e98, 0x71ab21d0, 0x5fae77ee, 0x16eb13e3, 0xae07e523
  .long 0x74874390, 0x1c625f91, 0x1f4e3068, 0xe652ad7c, 0x457eaf10, 0x90da9481, 0xd896b77b, 0x87a8c225
  .long 0x370c0e0e, 0xda749c08, 0x9f1d2370, 0xacf6d8f8, 0x5747d6ab, 0x75d93c08, 0x3169cf0, 0x37bf114a
  .long 0x93bede37, 0x3c8e22f8, 0x8d182400, 0x781177c1, 0x62a2c86, 0xf7e70251, 0x1f988d26, 0xf010957
  .long 0x40f27f75, 0x975aabd1, 0x9134c78b, 0xfa71b3b3, 0xd6984e09, 0xdf9647c5, 0xa982e768, 0xa3026282
  .long 0x460f2116, 0xffa85441, 0x227d4434, 0x1f40f631, 0x1ebccc9d, 0xc07b6ee7, 0x362bfc2f, 0x65aadc33
  .long 0x42722cbf, 0x9b6b148d, 0x966e5b6e, 0xa523711a, 0xad861c49, 0x148131b3, 0xd13dc09a, 0xb97a8026
  .long 0xbe1a36e9, 0xe2b1db6, 0xe25f4b3, 0x52ce0b05, 0x136365a3, 0xf841335c, 0xf9536d6d, 0x47813ebb
  .long 0x222722a5, 0xfd702cd0, 0x75956f17, 0x63bef616, 0xd313293d, 0xbd31fe3, 0x922c9b20, 0x374a651a
  .long 0xdc4d41df, 0x67835a81, 0x4e5b482c, 0x81799985, 0x2ec628ca, 0xfaa14330, 0x8ebef917, 0x244d05d8
  .long 0xba2bea90, 0x86b3e1e6, 0x9a56ace5, 0x4d91d3c, 0x6435ed73, 0x1cedb7bf, 0xea491b9a, 0x3431eb6
  .long 0x813b0f14, 0xd4e1abb7, 0x38952e60, 0x36dc41f9, 0xf386c1d4, 0x5393aca1, 0xceb21c9, 0x1e64b1e
  .long 0xf966dc92, 0xf6610386, 0xf03fb198, 0x88bbeea5, 0xfd0e3e65, 0x6bb6bf1c, 0x4a7a9dc1, 0x263a95f2
  .long 0xe92edade, 0xadc70967, 0x1433dd5e, 0x62f4398a, 0x1c4e712f, 0xb4ec1e0d, 0x6492d0d0, 0x98a34562
  .long 0x44b04741, 0x853e2ed0, 0x1c34f687, 0x77c7f0f5, 0x8ab6ebbb, 0x3c57e7ac, 0x72483a5e, 0xb4b7dc73
  .long 0x55a843e, 0x8871a287, 0x6b666ddd, 0x160fadf5, 0x6083fb5a, 0xc3c362a0, 0x8773fcb0, 0xd5fbc31e
  .long 0x23d0f636, 0x2ab8fb7e, 0xd11bd980, 0xe4804476, 0x43bd18b7, 0x4f36da10, 0x3b7b4351, 0x410973f9
  .long 0xa5b4e7aa, 0x4762e17a, 0x68039aa7, 0xa17dbad0, 0x29e8b7ad, 0xb76f406c, 0x85dd2097, 0xf72196f1
  .long 0xa10e8b55, 0x422960c7, 0x428880d9, 0xb260ad14, 0xe17ae44b, 0xbc0e6090, 0x2714f27, 0x153fcd7b
  .long 0xc5f0b640, 0xae1f99ae, 0xe2df67ca, 0xacf13615, 0x2efdc056, 0x8112fc2b, 0xa19fdb5e, 0xcc4bfce4
  .long 0x133d6289, 0xd8e4044f, 0x996cd136, 0x5cb7e7cc, 0x81e9ffe1, 0xb09b845, 0xcc5e5ef2, 0x58446e8
  .long 0x7139946c, 0x6adae1c6, 0xe26fdf0e, 0xc53bdd8a, 0xd13a79f7, 0x1f874529, 0xa730d274, 0x6969faae
  .long 0xd227e735, 0xe5339f6e, 0xe44520b5, 0xb66039ac, 0x21b11b38, 0xe404fba8, 0xffcf1b87, 0x30c501f7
  .long 0x790cc76b, 0x4fa74a45, 0x3674eea2, 0x17f3d5ac, 0x7bcbef67, 0xa8e052d8, 0x9aaa280c, 0x1c4278f9
  .long 0x9c68b07d, 0xce66f8a9, 0x11d3c3dc, 0xef395717, 0xd9123abd, 0xbe861654, 0xa63755c4, 0x27f1172e
  .long 0xe8d5b749, 0xc2585040, 0x283bba3d, 0x23808e88, 0x69c6f571, 0xd5230ff7, 0xbbce034a, 0x3347e7df
  .long 0x70c52c34, 0x527a88d0, 0xe5ab0c11, 0x1e67d6f1, 0x2677e53f, 0x7d2646ae, 0x6bacc4df, 0x2175d83f
  .long 0xe5e8b0d4, 0x1f29c3d3, 0x5e121d86, 0xe81c1e51, 0xcb63b1d8, 0xf606b107, 0x31aeb541, 0x87c96374
  .long 0x49738827, 0x80f017df, 0x1f432b3f, 0xe59fa658, 0xa9b5b4d2, 0xeed6e86b, 0x9057dc88, 0x816ea54b
  .long 0x25c4246b, 0x73dfa9e9, 0xc29a14b2, 0xc6912a46, 0xa6332367, 0x5b44bb75, 0x871001ee, 0x2ee4adae
  .long 0xf2f6b1bd, 0xc8295cea, 0x3403324c, 0xb99bff2f, 0x2e12a5c0, 0x4c35b6f9, 0x1e44cf3e, 0x8490d94b
  .long 0xff9d4bd5, 0x18b67743, 0xbcbf65b2, 0x75da7696, 0x2d1e641, 0xc7024a15, 0x4b04f6e5, 0xe6750a30
  .long 0x39fed0cb, 0x647105a4, 0x5462202c, 0x9993d4c, 0xe9896c3, 0x2259d8e9, 0xe38fc49, 0xec4e3001
  .long 0x4a78763d, 0x2500f8a8, 0x351f70be, 0x800e2a77, 0x5d6c2697, 0x911e65a5, 0x809fab4c, 0x9b242dda
  .long 0x1b6, 0xe9, 0x8d, 0x1d1, 0x49, 0x34, 0x0, 0x190
  .long 0x14e, 0x12f, 0xfa, 0x110, 0x134, 0xe8, 0x18e, 0x13f
  .long 0x8c, 0x78, 0x139, 0x1a1, 0x137, 0x30, 0xac, 0x134
  .long 0x194, 0x14e, 0x1c5, 0xb4, 0xb8, 0xe9, 0x1be, 0xfc
  .long 0xd1048a43, 0xe511055, 0x18508698, 0xa7a24e36, 0xe28aae94, 0x50034db, 0xf63b9781, 0x70dc8759
  .long 0xa0a53b18, 0x6fceec6, 0xb1f2108e, 0xa4573300, 0xea9eb804, 0x50d2f301, 0x8f27d59c, 0x4750c997
  .long 0xb52f095c, 0xa77df5da, 0x560ea302, 0x7f19640f, 0xabcf6d6e, 0x1e270f22, 0xf6120537, 0x852b616
  .long 0x4f32da25, 0x683cbea2, 0x8ab57243, 0xa2aab643, 0xdc5736c7, 0x335d5d0d, 0x50879799, 0x8d7f30b6
  .long 0xb64b5685, 0xfc6ce8ee, 0xcc114754, 0xe6e69aa9, 0xf2e6e59c, 0x35f9ea9b, 0xea11ec25, 0xe01c8e90
  .long 0x3a0899ce, 0xd6f70046, 0x9651c3b, 0x5a583d86, 0xeb715c81, 0x897ee550, 0xc75008, 0x7ed46e37
  .long 0x3773933f, 0xadaac8ca, 0xda0a00d4, 0x66719520, 0x8041050e, 0x58e80db1, 0xf223a1eb, 0xf18f1a70
  .long 0x69107ed4, 0xd885b63d, 0x52878113, 0xfd8274dc, 0xf9047ef4, 0xe0e1dbcc, 0x14d162f5, 0x16cfa131
  .long 0xbcd790b9, 0x4edea12a, 0xe1e8a811, 0x48c53521, 0xe108cd63, 0xa6ca6010, 0xa19dc460, 0x9e95d31
  .long 0xc0e18e4d, 0xe376c7b4, 0x1a139c3e, 0xe5946cd9, 0xd09efe8b, 0x9763bbdb, 0x89fcca5b, 0x452e4435
  .long 0x242d4d72, 0x48828325, 0x859c2fdc, 0xf906e03e, 0x6191d14b, 0xde99d4a4, 0x9f0dd61, 0x6b371cfb
  .long 0xa4f08f93, 0xfacc02fd, 0xec20d0a6, 0xe21128f0, 0x955a61e5, 0x82e5c61e, 0x35d1439e, 0x6f90deab
  .long 0x8d09f350, 0x2b5f7404, 0xc4633408, 0x5b861efb, 0xb0b6d818, 0xc41feba, 0x3984ce29, 0xf69bf485
  .long 0xa843e08e, 0x223ea0b8, 0xd25d8994, 0x9d545f2a, 0x4fddd6b0, 0x1c036e2f, 0x1b36b9ea, 0x3b94c613
  .long 0xfe91b4e5, 0x5dda9956, 0x8c37dd3b, 0xa3a6de42, 0xa62ef606, 0x7179959b, 0xcb72af90, 0x94935fcf
  .long 0x8a7b3973, 0x9f0c02db, 0x9e4eede0, 0xfa42e42a, 0xee0c9535, 0x83b7bcda, 0x34ca2bdd, 0x5fc0d2a5
  .long 0xc128da94, 0xc2e2d3d0, 0x964a9fa2, 0xd4ac7f25, 0xcfa4fe6e, 0xab6d4981, 0xc8d2b945, 0x20094eea
  .long 0x36acd217, 0xe272a9fc, 0x2c3ca9fd, 0xb6a52b24, 0x2585f54c, 0xe1f2eb8, 0x9e9212f9, 0x72fcf146
  .long 0x54d88108, 0xe43280b1, 0xd07a7546, 0xada17ed7, 0x66f4a920, 0x1e54cc05, 0xeba93068, 0xcaaac62
  .long 0xd911ef2a, 0x413eed75, 0xcc6b44da, 0x3776c4a4, 0x8e933841, 0xa8e8dd5d, 0xe06864cb, 0xd152c6c4
  .long 0x8f4abf2b, 0xfab0c383, 0xc2f06b34, 0x64941ee9, 0x27f903d2, 0xd6c76178, 0xb5d59824, 0x63491f20
  .long 0x3efdddfb, 0x21468ef1, 0xf9932bce, 0x940c602d, 0x21df7878, 0x98659da4, 0x7c14c68e, 0x43db577f
  .long 0xfce1763d, 0xe234e0a4, 0x96977d53, 0x44a736f4, 0xf25a4e52, 0xa8ec084, 0x1df7c6de, 0x7c9c3a77
  .long 0x8c197af9, 0x4f4f150c, 0x3bdd593f, 0xc6796738, 0xbf9089c7, 0x48c74463, 0x38beb4f0, 0x72fba00d
  .long 0xcb5f9cee, 0x2eb6105d, 0x6c311142, 0xba376966, 0xf765c4ba, 0x67eb20e0, 0x6a298c0a, 0xac1ba443
  .long 0xcf0a4b5a, 0xcfe6dbe, 0xb342df07, 0x36cb0779, 0x74331e3d, 0x75e9b997, 0x468d0da4, 0xea120aaf
  .long 0x5d47c382, 0xe04e2ae9, 0xfebbfc3a, 0x53633794, 0xf624519, 0x13ef2ab, 0x22af1596, 0x6d62f075
  .long 0x639fb60, 0xba7cd04e, 0xeaba17dc, 0x50da701f, 0x8f78d8b9, 0x19c751d8, 0xd67335c8, 0x42c10f41
  .long 0x9ae29fed, 0xd768c364, 0x4a0a2012, 0xa5f911b9, 0x395de0d1, 0x10ca4b9e, 0xe4053dec, 0x1cd9c828
  .long 0x62d25672, 0xdcd70be2, 0x9f663bf8, 0x7685418e, 0x937c87fc, 0x69557047, 0x919a137d, 0xb659027c
  .long 0xe6f4a930, 0xa4872379, 0x2843896d, 0x91c57db7, 0xc8ee1414, 0x719e493f, 0xe733acbe, 0x1612a48d
  .long 0xa6f84ab1, 0x9d061241, 0x12daabcc, 0xdaa8f0ba, 0x1effd08b, 0x173b11a6, 0xda4db9f6, 0x87a4d4c9
  .long 0x3b4300e9, 0xb91be645, 0xca116c03, 0xf3039f04, 0x96aa66d2, 0x1142c60f, 0x74ff742c, 0x5983bce6
  .long 0x7a14460f, 0xedec3b4, 0x59073ccd, 0xb3bde41f, 0xfe07a48c, 0x61b43c6f, 0x62f93462, 0x79293dd7
  .long 0xd19093f4, 0xecbee429, 0x3fc84965, 0x28368e15, 0x5141a65c, 0xa08b20b5, 0xe2deeeca, 0xaea267d0
  .long 0xe323c739, 0x2184091c, 0xfd302e72, 0x76d58cc4, 0xcfe8ea27, 0xe4b3912a, 0xadb4893f, 0xec1775bb
  .long 0xae08ac6d, 0x4ea87f27, 0x68a7214d, 0x18e81fdd, 0x830361a1, 0x698632a5, 0x661f80a, 0xe674122e
  .long 0x887e9417, 0x21c1aa3c, 0xe350ce7a, 0xb54c17b8, 0x6a7a4546, 0x43d4b989, 0x54ee6e77, 0x492aabee
  .long 0x31efe835, 0xa062cd18, 0x101131bc, 0x89b845c4, 0x56844e6a, 0x601f410a, 0xbb502f69, 0x41346db9
  .long 0xf800d75c, 0x203f263e, 0xebb106f5, 0xbffbfcbf, 0x50c390bc, 0x5d8cd64b, 0x548a2f9a, 0x68404b6b
  .long 0x126dd66e, 0x60116e81, 0x5f3fd842, 0xf85276f5, 0x77bf70a7, 0x91b3286a, 0x21ddb8d, 0x47c05f4e
  .long 0x9e826937, 0x33c6f358, 0x247748de, 0x49357fae, 0xe86f8efd, 0x220af08, 0x76e10076, 0xf3282299
  .long 0x43fc8536, 0xcacb8180, 0x77a7c2cf, 0xba34225f, 0xf859328d, 0xf9ac5c1e, 0x572d8f42, 0x514e590
  .long 0x9640f816, 0xe6894924, 0xe7996ec3, 0x7dea5801, 0xdbb82f7e, 0xa0331cd, 0x68f344a1, 0xcf637aee
  .long 0x46210b29, 0xd3b408d8, 0x66c76f65, 0x1b9d32bc, 0xa042f024, 0x6562643a, 0xb1f6dc72, 0xbd7b977f
  .long 0xbb8bc842, 0xb4f4a759, 0xeb69b749, 0x52870c03, 0xf2e7c1a0, 0x1e4bae3d, 0x19f67ef0, 0x33c6beab
  .long 0xbeecb3ea, 0x595a3083, 0x8acf17e, 0xb3f57b99, 0xd499affe, 0x390b312, 0xa8f6e12a, 0xb77c94cd
  .long 0x9f861c2b, 0xc0e7a749, 0xe8cf7357, 0xd56ac7ce, 0xc2ce3627, 0xb975827, 0xc90418cd, 0x21b35ba3
  .long 0x12ec5b04, 0x406642e3, 0xf4071d70, 0x9fda4932, 0xc1af087f, 0x6ba0a029, 0xf6907f7a, 0x66827f9e
  .long 0xbe047d99, 0x61ecad7d, 0x2edc1be5, 0xddda3d5, 0xdfadff0a, 0xbc97a1f4, 0x3697b4cf, 0x6be02e11
  .long 0x9126c324, 0xdf7d2217, 0x26b6f227, 0xd541cdc8, 0xc428218c, 0x98861a31, 0x55c5b9c7, 0x54f8cea7
  .long 0x51301d5, 0xe94a2f2a, 0xf3fa097b, 0x1b1b4bc1, 0xb551c65d, 0x544415a8, 0xb6c71479, 0xe1d65e51
  .long 0x6fadcf80, 0x66c71d69, 0x1bfc7f87, 0x5986322c, 0x82caae7f, 0xa4929602, 0xa75f6b82, 0x1de7eb4d
  .long 0x14eefaa6, 0x69e825de, 0x16b963ea, 0xaf9108f1, 0xd5ea5b3e, 0x78c34754, 0x8af46046, 0x56c3aa3d
  .long 0x8ee4cd3c, 0x83cd26f8, 0x32e5e76d, 0x67484273, 0xbb93f3a3, 0xf0cac630, 0xdcb35ed9, 0x933e976f
  .long 0x7c105133, 0x7447fc31, 0x8710e8ba, 0x160c09c9, 0x4f0eeb9d, 0x5415b26b, 0x40a9a71d, 0xf7099380
  .long 0x89be2f3b, 0xf794633b, 0x388b8d23, 0x4ee440c9, 0x428fc17c, 0x6e3e2e8, 0xd63e69b6, 0xb1c4b37
  .long 0x5c4e43d5, 0x58d71934, 0xe81b0b2b, 0xdea5ba74, 0xab3071b3, 0x56959d48, 0xdbc5a3b8, 0x1d21c831
  .long 0x93d5347c, 0x8cd6bc7e, 0x5e6b82d2, 0xf3dc57db, 0x91fab66, 0x37ed5dfb, 0x5a4a247a, 0x22297e82
  .long 0xab930010, 0x27368d55, 0x9bda4601, 0x3ac3e9a, 0x35eec3a6, 0x1e442a2b, 0x6ca049be, 0x9fe4512d
  .long 0x2a15d211, 0xdcbcb445, 0xfef7fbdd, 0x7396b6c2, 0x93dcdecf, 0x85192779, 0x8fa59c03, 0x1156b2ad
  .long 0xfe8d4751, 0xcad0588c, 0x8bb493a7, 0xd97e9f2c, 0xc03c8ecf, 0x7c42a7cd, 0xdda47d8e, 0xfd494f2e
  .long 0xfda1f97e, 0x2c64cae1, 0xfde848f8, 0x83629514, 0x98527fd4, 0x43c60dff, 0x219b9d42, 0x812140d2
  .long 0x344279fd, 0x94d7e3c1, 0xc96237fd, 0x7dcfbae6, 0x773adf6, 0xc6f12098, 0xb8c9aacc, 0xcd5009f8
  .long 0x1a5, 0x51, 0xff, 0x122, 0xba, 0x191, 0x1ef, 0x5b
  .long 0x8b, 0xe6, 0xf7, 0x6d, 0x14e, 0x19, 0x1c3, 0x160
  .long 0x15e, 0xf4, 0x40, 0x5a, 0x32, 0x10, 0x1fc, 0x1a9
  .long 0x173, 0xac, 0x7a, 0x1fa, 0x7a, 0x127, 0xe9, 0x1b6
  .long 0x30fdca9c, 0x2b6ec274, 0x5e33018d, 0xc4309eda, 0xd18fc86f, 0x981cecbf, 0x162771c9, 0xda39ad05
  .long 0xb0d50f1, 0x80d7ea07, 0xb956ae2, 0xeea42fea, 0xf2350f4f, 0x3afe6626, 0x51f3a097, 0x9a13d214
  .long 0x624fe9a0, 0x8904f4b4, 0x5a97f12f, 0x389ac262, 0x495261d, 0xb80ddc59, 0x13d3e7ac, 0x400a3b76
  .long 0xab23329, 0xe3c98fb6, 0x1147d92e, 0xd9fcb2da, 0x629f8eb, 0x3a48928, 0xadf7d009, 0x3099f448
  .long 0x9e4440bf, 0x39c04e2b, 0xe247c485, 0xf9c3a17c, 0x9ba86906, 0x8aca2fee, 0x2f5b9ef1, 0x2d221262
  .long 0x83080268, 0xe5b24e21, 0x1cf2865c, 0x12823d2f, 0x51364bc4, 0x82a5334d, 0x961bd86d, 0x805f022
  .long 0x1aa8dc0d, 0x752c92e3, 0x7143e564, 0x966cd363, 0xb22e3f06, 0x16f24b00, 0x8af8caeb, 0x2f4f7965
  .long 0x843510c0, 0xe8f3a420, 0xa507acd3, 0x98eef6cd, 0x473a7f4e, 0xbd1cb51, 0x4677dda1, 0x501fd35f
  .long 0x5b19db48, 0x6b619bd4, 0x71276427, 0x26e59df2, 0xd74ac2b7, 0x7bbc2693, 0xafb0b59, 0x9f32cddc
  .long 0xdf004f60, 0xa407d694, 0x8a0bee6b, 0x69b56b54, 0x45d7960a, 0xed848da9, 0x71afa33a, 0xd0c248ee
  .long 0x109b2229, 0x565ca69d, 0x9fd64766, 0xf0761d6b, 0x61d4532e, 0x2d8e47ec, 0x92bf5d06, 0xe5425a56
  .long 0xd3e598f0, 0x287579c, 0x63dc8489, 0x466ea6b5, 0x56fe9a5, 0x651cb562, 0xd05717c, 0xee0bd91
  .long 0x2447582b, 0xb5ef1c8a, 0xf15ceaf9, 0xd7cba065, 0x37c00a66, 0x37b83a3e, 0x6b76dc1b, 0xb43cdef3
  .long 0xd7854a00, 0x8af34d22, 0x59060cda, 0x28b7a51, 0x31fb7ab4, 0x8ea8565, 0xf8f5dcbd, 0xc3f8c8af
  .long 0x7051e9bd, 0xc10a9b0e, 0x4cbe9d50, 0x1a4eb7ff, 0xb4a5f70d, 0xdb57d38a, 0xe94599ec, 0x35230e01
  .long 0xf23eef31, 0x709c6c10, 0xb376eb53, 0x7398cdb2, 0xe849216, 0x91f6c67a, 0xbb6070c9, 0x65b43170
  .long 0xf518adf8, 0x40aa8201, 0xc37e5c22, 0xcee1c17f, 0x9d234acf, 0xa264ade0, 0x997015ae, 0xe2186d84
  .long 0xc03b430, 0xd0332179, 0x61c04ec0, 0x136f8968, 0xa271e4e8, 0xacb6e26b, 0x15f08f7e, 0x7667493e
  .long 0xd89d9dce, 0xecf06531, 0x87b8b5e2, 0x79e8ae25, 0xec2ea808, 0x81cd49fa, 0xd95020d9, 0xa41f07dc
  .long 0xdd05499a, 0x61a36679, 0x45772a9a, 0xceb3a568, 0x7d3e0d1d, 0x966e4597, 0x7583f9c, 0x17c27395
  .long 0x38b23fcf, 0xde27b2be, 0x563b44e2, 0x8f3980e, 0x93c63045, 0x3f9298c4, 0xc3bcf6ed, 0x7a2295dc
  .long 0x4bcf0aaa, 0x54798db1, 0x6a1bda10, 0xc58190f5, 0x450b899e, 0xe396bd9, 0x6a577b93, 0x6e95b281
  .long 0x112ac40d, 0xb59f93ee, 0x25261f7a, 0x446b094a, 0x1ff06d82, 0x731c9771, 0x140943b3, 0xc658a315
  .long 0x122f634f, 0xb4e0163b, 0x34d1216d, 0xc9f4e0a, 0xa4631944, 0x8c63d08f, 0xdb8c8f7e, 0xc692b7cc
  .long 0xb46c0f48, 0x4b14681f, 0x55c592ba, 0xd78418ab, 0xad0e5c5f, 0x6fa01125, 0x813ae57f, 0xcbe9b588
  .long 0xcf8dba95, 0xa7af5edd, 0x4ab01776, 0xd383a569, 0xdae5164b, 0x6fb97d5, 0xad23bc2a, 0x6f2045ca
  .long 0xf2123e20, 0x89508e20, 0xd7e3c4a2, 0x3433a955, 0x1c8045d3, 0xf7c65578, 0x8ec8a6c, 0x8d77d4c
  .long 0x60d02a62, 0x8f46fc50, 0xebe2e2b, 0xc08ca44b, 0x840e2f2e, 0xe781938d, 0xffbec3bd, 0x1492e974
  .long 0xed3530c9, 0x3006a9b2, 0x8cc4fd7, 0x569f47c4, 0xb2995cab, 0x205d004d, 0xbb515ca6, 0x61ed922d
  .long 0xb0441012, 0x2779a44d, 0xd4714b63, 0xa4d423e3, 0xdaa6d1cb, 0xb4661f01, 0x8aefc55a, 0xf256d0ab
  .long 0x5dbea70b, 0x6213da1, 0x5d06a325, 0xbb7e4998, 0x1f3b962f, 0x783f29f6, 0x9a87cd79, 0x600e7d77
  .long 0x59e19080, 0x24c2bf05, 0x9c2c5b01, 0x6e2b17b2, 0xdbc204f2, 0x85e6e028, 0x7db71683, 0x2b5cc898
  .long 0xa20f9c06, 0xd05b32fd, 0x2571a0be, 0xaf00993e, 0x95249b0, 0x4d7d4de7, 0x776efe9e, 0xbadf3fdd
  .long 0x1707a5c5, 0xf7ec6e1, 0x5f51f53d, 0xdc55e8d2, 0xc0dbb35e, 0xe64cb1e1, 0x5ea24465, 0x2762e434
  .long 0xe813f80b, 0x78b9c1d8, 0x81fbb5c1, 0xdf4aeccf, 0x41d803c4, 0x1ce5685a, 0x7207f04, 0xe0f3c925
  .long 0xeaa61288, 0xd45fbd73, 0xec47208f, 0x4effa7b5, 0xbcb50665, 0xa71f6882, 0xfda51bcf, 0xbb2cc346
  .long 0xb4418ca, 0x70925b27, 0x7cd4d0fc, 0xbc6e9e52, 0xebb0052c, 0xa4422a05, 0x960cec71, 0xac3ddea3
  .long 0x3a1f3d63, 0x9dbd98bb, 0xbf2e7855, 0xfccdb9e4, 0x62ec7334, 0x1fbbb626, 0x30b9dd04, 0x4e84b603
  .long 0xd6ba7f71, 0x1d629b0d, 0x3ce9ff6, 0xe775e7e0, 0x62552e98, 0x317c28e0, 0x241a1be2, 0xaab21170
  .long 0x93b2c046, 0x33c76bf0, 0x35f90fb, 0x15a5c740, 0xac3f0c63, 0x3126f349, 0x8cf1e962, 0xd963a124
  .long 0x5aaf954, 0x2e2053d3, 0x9bb7b0ec, 0xd94d5f9c, 0x358454e1, 0xf15d8e5f, 0xd052fb14, 0x12db6cab
  .long 0x20a9694e, 0x82bcef5b, 0x16e7e64f, 0xd5f31dd4, 0x29ef20a6, 0x1a367fda, 0x83ae45ed, 0xd332351
  .long 0x914e4c65, 0xd92f71d, 0xd4d642dc, 0x6bb0e96b, 0xcbc1e324, 0x4ce0f4e4, 0xd160b689, 0xb35cd744
  .long 0x8c072af, 0xb87ef0b8, 0x53bf081b, 0x68907a79, 0x221bab43, 0x46ceaffa, 0xc5a97fa5, 0x51039393
  .long 0xd15caaa8, 0x8acfedbe, 0x260a84e3, 0x6122c21c, 0x4752bd5a, 0x4b8b4bd1, 0xb1418865, 0x1494bab9
  .long 0x945bd9af, 0xd9b328dd, 0x72b50cb1, 0x2880df7c, 0x399efc80, 0xe64a848e, 0xb48f2a5e, 0xcc6bd020
  .long 0xd657d537, 0xb5b3aab6, 0x93c74a18, 0x46e2d71, 0x689f3e78, 0xf0686bcd, 0x7a24c571, 0x9837e49e
  .long 0xbcba63a8, 0x538a6534, 0x421b4402, 0x5a20d436, 0x65af6569, 0xd00dab7b, 0xb804021d, 0xe1f9a315
  .long 0xfc252d27, 0x3b266ed8, 0x194271d8, 0xca135246, 0x81767e41, 0xf219335f, 0x98cdf998, 0x5a17ac33
  .long 0x9675d4ae, 0x34d78311, 0xed793327, 0x1f848e12, 0x87308570, 0x165fbbd, 0xf473df3a, 0x1742ac9c
  .long 0x28c2e424, 0x68e62942, 0x3d7b6d7b, 0xcb58ef8c, 0x6a26597a, 0x5ed56f47, 0x84b8df00, 0xbe95d7c7
  .long 0x220a8d42, 0xbd919c75, 0xd58ab206, 0x38dd1928, 0xadefe9a9, 0xae314bcd, 0x7edb6c0f, 0x604668c7
  .long 0xe0622224, 0xd69d31ca, 0xc77ce05d, 0xddb64644, 0x32ff8d2d, 0x37315b1b, 0xcc77bb18, 0x1a036c75
  .long 0xff88a4e3, 0x4418a471, 0x3ef67b76, 0x33dd64a2, 0x5ad02439, 0xdca1c580, 0x6c727db6, 0xb31bb594
  .long 0xe478f4df, 0x8d44975e, 0xf15e0395, 0x95248e82, 0x2e6daf7d, 0x8ca3ab94, 0xe703c209, 0xc3168007
  .long 0x3c5c201d, 0x2c5c89b5, 0xead132af, 0xa25d17d9, 0x6eb16ec9, 0xca1a707f, 0x10ddce86, 0x24096a8a
  .long 0x5b7b3400, 0x6bf874f2, 0x1982a2be, 0xe8619fc1, 0x12f3e4ad, 0x6b4c76ec, 0x19eca941, 0x6778f1ea
  .long 0xe884dc2e, 0x6251f31, 0xe40a316e, 0xa5c2af57, 0x3f7a5425, 0x5913b17b, 0xb9daeb6e, 0xf74fd476
  .long 0x46badb72, 0x8bfc3a4b, 0x54b5c2dc, 0xa59c6bd4, 0xdbac009d, 0xb3a3369f, 0x3c95d1d, 0x9cca9972
  .long 0xa8aef719, 0xd80028ac, 0xbafb9e08, 0xbfac30b7, 0x9f0e86ec, 0xb6a576b9, 0x71dbf08b, 0x341e8369
  .long 0xdb8db389, 0x1e800edd, 0x4c49f39d, 0x8413e2a7, 0x4dd4a108, 0x38d2790, 0xad87c48b, 0xb0d01605
  .long 0x5b496522, 0xf4068530, 0x2f7ae06f, 0xebb8f34a, 0xb3e4f1bc, 0xb2f01132, 0x915253, 0x8d9baea6
  .long 0x1e9ae532, 0x3de1982d, 0x248d344c, 0xa5cea35e, 0xb66f5e6c, 0xabb57333, 0xdd1fc0f2, 0x83c901cf
  .long 0xe3e24e8d, 0xa051217e, 0x1affac32, 0x78a936eb, 0x1673d409, 0xf393fce2, 0x8f97818d, 0xcce55f0b
  .long 0xaa, 0x81, 0x90, 0x77, 0x1e4, 0xbd, 0x1fa, 0xc3
  .long 0x1c9, 0x152, 0x27, 0x11a, 0x144, 0x106, 0xa9, 0x195
  .long 0x1bd, 0x26, 0x76, 0x31, 0x14e, 0xeb, 0x1af, 0x161
  .long 0x1c3, 0xef, 0xd, 0x11f, 0xf7, 0x87, 0xe, 0x160
  .long 0x664c4d35, 0x9c9337e6, 0xc5ddaa45, 0x4cf5d993, 0x5a48233f, 0xcea0b632, 0x2036fe69, 0x8f1d715c
  .long 0x14341ae4, 0xfa664d71, 0x42029e9f, 0x22e2acc5, 0xf85983f1, 0x77d9a7bc, 0x3b93cad9, 0x7364550b
  .long 0xe0013c12, 0x3f03349a, 0x1c48fc20, 0xe4594dda, 0xab79ad9c, 0xc8e3f7f, 0x99d2cb25, 0x16018a0b
  .long 0x5ae6b8f6, 0x4557864c, 0x99bb1c0b, 0xc33b2541, 0x26b980b9, 0x58077fe, 0x6caa68f6, 0x7c06123a
  .long 0x87d3dafd, 0x26258fbc, 0x6cd1b5be, 0x840251cd, 0xd05304a, 0x2a6bdfa3, 0xd6141c7f, 0x91a7ddcc
  .long 0x9c09c2b1, 0x9c3c0f4a, 0xe3e94678, 0x514c5b1e, 0xdbf7c6c0, 0x52148ac4, 0x2c17767b, 0x373031cf
  .long 0x7ddae495, 0x2f6c118d, 0xeec4c54c, 0x5211605f, 0x3fdf0275, 0xe288f449, 0x1fdc956f, 0xa053c29a
  .long 0xf72fe87b, 0x95db57b8, 0x7781c702, 0x6bcf26d9, 0x93c6bff2, 0x7b8f5180, 0xf016b70d, 0x228dcbdf
  .long 0x8c9ad213, 0x62af305d, 0x5c979dd8, 0x8a6c39dc, 0xa0c3be17, 0x3770c18a, 0x3d24f4cd, 0x725d4112
  .long 0xc4e9403a, 0xe0cc1cca, 0x809f3cca, 0xb14214ec, 0xe7477d3, 0x65f93766, 0x498b03c9, 0x7ed37e53
  .long 0x88bfc35b, 0xee7b04f4, 0x64e9ab65, 0x8b88e269, 0x72e36cfa, 0x4a4f5802, 0x26b60b28, 0xc3534352
  .long 0x59d1ddef, 0x59578890, 0x3e3ecdb3, 0x17260985, 0x7bde4a26, 0x995b2e, 0x838ac7d0, 0x78a0679f
  .long 0x9d1c27e7, 0xe0984840, 0xa003e865, 0x788c979a, 0xccfa90ed, 0x4c55bca6, 0xf1f7b010, 0xc793b40d
  .long 0x3d126f00, 0x2155fcb2, 0x40163b6b, 0xe9fd7080, 0xa2883a59, 0x568b1e4b, 0xbbecc546, 0xa65e2e53
  .long 0x82d9b363, 0x6cc77fcb, 0xdbf559c4, 0xf3e02323, 0xf6b40b8b, 0xa196f04c, 0x347a85e3, 0x4af1ce55
  .long 0x87dde125, 0x4c0e512e, 0x69f6c8fd, 0xa1961848, 0x8768999a, 0xb71988e1, 0x92e63b5, 0x3a123e51
  .long 0x4c803824, 0xa188da98, 0x90f565c8, 0x80a49816, 0x7f714cfd, 0x6c61d89e, 0x952304ce, 0x1f3c38a0
  .long 0xbb35e5e1, 0xfac176e8, 0x5e6a8ba6, 0x7dacf2c1, 0x1b2d978c, 0xfe90492b, 0x791f251a, 0xdef8cedf
  .long 0x5a11b4b5, 0xf918658f, 0xa2f50b26, 0x4ee5c12e, 0x9ad2ae86, 0x9931cc2, 0xf77bff52, 0xf66ff88
  .long 0xb0852ea9, 0xdeae8acc, 0x9aa7935d, 0x813b1cfe, 0x5979b70b, 0xdbe87e65, 0xc4f38278, 0xc801fc88
  .long 0x12309648, 0x202bca6c, 0x7b5339d, 0x51d38564, 0xddaeb67e, 0x5447a12a, 0xf97d6dab, 0x4b9567a3
  .long 0x6918aca3, 0x905d1e94, 0x4333b12b, 0xdaf04b95, 0xb803496b, 0x27001b6f, 0xd6af68fc, 0xa18a4476
  .long 0xca42e98f, 0xffad843, 0xa3724233, 0x803addec, 0xca33aa73, 0xb2993dd5, 0x8e8d2ffe, 0x97c683d0
  .long 0x58f6bb78, 0x57806b67, 0x70d48398, 0xc0f64eac, 0x19997087, 0x42eb6224, 0xf9f6acee, 0xbe4f3890
  .long 0x8cdccd35, 0xdfda5796, 0xbb581c04, 0xa30a0d52, 0x5f3f5189, 0x15c04b22, 0xcadeb0da, 0xf497b11
  .long 0x58afe528, 0xe9d7cf7, 0xdcf6cf7d, 0xa7dee685, 0xb09f7510, 0x38e259c0, 0x54a2d40, 0x2d1c821f
  .long 0xc238b85c, 0xaa6de6c9, 0x1a61808a, 0x367af02d, 0xfe8f12af, 0xbfb79185, 0x2e95892e, 0xdfcea1f0
  .long 0xb2b694ca, 0x3280b059, 0xf6577097, 0x9ab4172, 0xc23c3670, 0x7d0b9264, 0x398a4f81, 0x3e3134ba
  .long 0x7d97a66f, 0x2fbfbad3, 0x9693553c, 0x9f9da561, 0x51352f3e, 0x1e112890, 0x2414a40c, 0x7ae054be
  .long 0x27c410f4, 0xb6f520aa, 0x12c37a6, 0xf1152e48, 0xa1eaf3b7, 0xef4fe6af, 0xebc9eb28, 0xc4ec3116
  .long 0x526cd33e, 0xee48d29c, 0xd97b1e3c, 0x82eac170, 0xdb454f52, 0xb474632a, 0xc9a82004, 0xf94c661a
  .long 0x76c3d134, 0x3fe0bc24, 0x82961b52, 0xfc7fc8b3, 0x9a9d8950, 0x7d77dc72, 0xb0f27a8d, 0xe86722a3
  .long 0xd7e4f812, 0xffee3370, 0x52d340e6, 0x74734aaa, 0xfffa8a12, 0x6fc233a, 0x8afd80ac, 0x379b69fd
  .long 0x5919e26d, 0x3546c78e, 0xbceec753, 0x594a6541, 0x3eb3ee4e, 0x241cf89f, 0x275ead7c, 0x37bd7e9f
  .long 0xa0c82425, 0x15a91de8, 0xdf0cbc1d, 0xa56b317d, 0xf0f174ed, 0x9a5e98fd, 0xfb81f4fe, 0x8e99db6d
  .long 0xc1010fc6, 0xd11ae7d2, 0x5aaf1631, 0x5a353229, 0x4362e407, 0x6bcf5504, 0xcc3e4ca5, 0xfc2cf8cf
  .long 0x5d2c6d9e, 0x61145d6a, 0x5771d2ed, 0xdb2c5f79, 0x33c2a226, 0xd69e49f5, 0x50b7, 0x441d389d
  .long 0xd87d81c4, 0x66a997ef, 0x639d79b, 0xb0c34a7d, 0xa72e5fc6, 0xf684a6fc, 0x757b17f3, 0x460b3e28
  .long 0xe28711a0, 0x26bc00ea, 0x5866e213, 0x63247a3c, 0x4495c464, 0x5d9847c3, 0xc93632e4, 0x5d9bb5d4
  .long 0xa3ecf7d1, 0xd1b1f01d, 0x5df2ce73, 0x863db81f, 0xc1b222c0, 0x2139202a, 0x76c9190, 0x4780408c
  .long 0x8d600bb, 0x4ba3e074, 0xe935037d, 0xf43d988a, 0x1afc4829, 0x69404050, 0xa1a2b31c, 0xf029e3cc
  .long 0x7d22e298, 0xeb3184ae, 0x6349559f, 0x43672d00, 0xf5467bbc, 0x920ff8e4, 0xeb95cae1, 0xcfc16ea5
  .long 0x44323207, 0x35de3cbd, 0x52257a80, 0x15a0344, 0xc98e9d87, 0x94ad178b, 0xdd1171c, 0xf3c415e
  .long 0xcda4a5d3, 0x90155915, 0xe4d98613, 0x4e4a3509, 0x69067067, 0x45b734e0, 0x42223071, 0xc5b6d2d5
  .long 0x1ad6fd4c, 0x42ea59df, 0x9defcc92, 0x9452f4bd, 0x7432d2d6, 0x4560f019, 0xd8147d21, 0x1d64d791
  .long 0x100399d1, 0x61e14ff7, 0xef451c17, 0xa021a47b, 0x8c0232f0, 0x73e3e644, 0x24da54f9, 0x7eb697a3
  .long 0x2be60eb8, 0x2a06200c, 0xfae03e5a, 0xc7dfef11, 0xae74c33, 0xd4585c06, 0x4ef9279e, 0xf27b9e04
  .long 0x5bd56057, 0x71afc375, 0xfd5f02bc, 0xbd628a8b, 0x68db251c, 0x5a758baf, 0x542bffa1, 0xe31b456e
  .long 0x7a7a37a0, 0xa8927943, 0x5266bf42, 0x35263e77, 0x67a15511, 0xa3dcef0b, 0xf48430c1, 0x4ba109e3
  .long 0x32b61b80, 0xa1b441db, 0xb805847c, 0xfcc3c510, 0xd002d5fe, 0x24b50ee1, 0x98ab880, 0x2ab58e8e
  .long 0xc2df7eaf, 0x44ac3759, 0x2af4d19c, 0x1887be06, 0x57edea5e, 0x729956f7, 0x44755143, 0x518c41ba
  .long 0x17bc0fd1, 0x85286fce, 0x153eec90, 0x502e3ffe, 0x619d8ca9, 0x667dd93b, 0xb44712f0, 0xfd568573
  .long 0x5084b273, 0x340c92cb, 0x691bd23a, 0x58dba79a, 0x8a320ba5, 0x845f3aeb, 0x3d95af15, 0xa9bbcd21
  .long 0x170c90d9, 0xda8e03ba, 0x4b9848c0, 0xc221ba5a, 0xf59bd39, 0xce93ec6b, 0x4fb22ff4, 0x3f367e63
  .long 0xfdab1acd, 0xe3ec26ae, 0x2312987e, 0x2c6cdacd, 0xd4bf47bd, 0x9d18276c, 0xdea762a, 0x7726f24a
  .long 0x9e7a7451, 0x4750bae0, 0x601370db, 0x895d4a39, 0x88361f9, 0x27308cfd, 0xcef8ca22, 0xe66242a1
  .long 0xe2134e72, 0xf6279adf, 0x93fd6582, 0xa570c523, 0x64c3f797, 0x16a8de09, 0x14762615, 0x9458d65a
  .long 0x3eb2ed44, 0x8b4cf185, 0x6251e868, 0x5b8d2ceb, 0xac785d15, 0xdda784cd, 0x4a1a2fc0, 0x4bba4a30
  .long 0x1f736ac3, 0x190b6fda, 0xac880da6, 0x916dfe23, 0x67cd7c6b, 0x164bb0a7, 0xc8061a3b, 0xf87c3bc
  .long 0x3ef0d091, 0x57946e0, 0xadf4e37f, 0xa99714a3, 0xc12cfe9b, 0x5d6a27df, 0x8573eed5, 0x89f3efd4
  .long 0xe9b3f626, 0x30eb90c7, 0x5b0a8017, 0xcd2c4257, 0xe09973ca, 0x933a1c38, 0x4d8dafb6, 0xcdfda2de
  .long 0x932ee030, 0x6cf5afc4, 0xd1eba84b, 0x57cd6f8, 0xe300241f, 0x2d246118, 0x1e7ef6ac, 0xfa5a897f
  .long 0x6c2d9c40, 0x340f8145, 0x2a1293ab, 0xaacbed0d, 0x1fd476e5, 0x74bb3e6f, 0x24ecd643, 0xa2f25518
  .long 0xcedbc853, 0xb7b5d4b3, 0x3bbb56b1, 0x535eb63f, 0xfdddcab6, 0x291ee2b2, 0x46cae352, 0x14e03894
  .long 0x1d8, 0xa0, 0x1a9, 0x39, 0xc9, 0x15e, 0x118, 0x104
  .long 0x17f, 0x86, 0x13e, 0x11a, 0x10b, 0x163, 0x4b, 0x1ea
  .long 0x8c, 0x1a0, 0x1b8, 0x6a, 0x2f, 0x28, 0x1e7, 0x1e4
  .long 0x19f, 0xa7, 0x78, 0x11b, 0x169, 0xf, 0xd7, 0x12b
  .long 0x239a66aa, 0xbfd9f508, 0x3c902266, 0xb925bbf, 0xec883d90, 0x537ba3cd, 0xa1446e8d, 0x6fed65a3
  .long 0xc1135c33, 0x20d7e2bf, 0xf6a8569, 0xc14a3475, 0xd56b66e0, 0xc9244761, 0xf50e891, 0x8e72b8a4
  .long 0x4ec11212, 0xdd73cbdd, 0xbc05914, 0x878d7357, 0xb02bcc6d, 0x16451f67, 0x473c2660, 0xafce7190
  .long 0xd527390f, 0x5f0e89b, 0x226af49d, 0xf19c85e3, 0x9d9ce199, 0x8fa0d8bd, 0xd820a6bc, 0x607631a1
  .long 0x5518ba1d, 0x35eda320, 0xb0b45562, 0x84619715, 0x95d3f3fe, 0xa466bb1e, 0x847bf7d8, 0x908f5e99
  .long 0x2d1a1215, 0x44fb7b62, 0xbc20b023, 0xc4677d35, 0xd4dd28ea, 0xe1001898, 0xc8810214, 0x453d86e0
  .long 0xab920874, 0x874bb877, 0xc4e43239, 0x7646fec6, 0xba59b25d, 0xb3eb3162, 0x2a87efaf, 0x73ae7188
  .long 0xfad1116, 0x6d122acb, 0x2877d261, 0x21b71d6a, 0x8aa650d5, 0x5fb34743, 0x8558812, 0x5e2732ae
  .long 0xbfe64c1b, 0x4c31a7a2, 0xd351949e, 0xdb7f0be3, 0x31412a79, 0xa25fac76, 0xb4db03e9, 0xf92c00af
  .long 0x8c197c80, 0x68c054a6, 0x55e97dab, 0xcba61426, 0x6f69c5cb, 0xaa30da0f, 0x60d3007f, 0xeb9bbcc0
  .long 0x82714fda, 0x52feed69, 0xdccc214e, 0x31cf8c43, 0x75653e98, 0xd3186f78, 0xc2ca0a97, 0x45faf9c3
  .long 0x4bc2cc, 0x49a16afe, 0x21921fba, 0x89b7de62, 0x50db3fca, 0x665fb5e4, 0x2d289d65, 0xed5ea2fc
  .long 0x93173330, 0xfd92f4f3, 0xb143f3a0, 0x3713f717, 0x83a5b307, 0x1e16656a, 0x66305c3b, 0x273098a1
  .long 0x34a80794, 0xa59e5573, 0x895d900, 0xa6b3219a, 0xff64f642, 0x2768eb52, 0x9259c929, 0x1628a369
  .long 0xd43ca528, 0xa898e9f6, 0x4eaf6376, 0x9642a783, 0x7b4e262f, 0x6cc1563b, 0xfdc22a00, 0xcb1886ae
  .long 0x46bda1c2, 0x5ab069f6, 0xaa889243, 0x50915cff, 0x6dbbf35e, 0x6db774c, 0x3f7b4c67, 0xab644d46
  .long 0x513a72bf, 0x3944aa67, 0x303edc0e, 0x7c3dd6e1, 0x30744247, 0x980d2160, 0x9606ed01, 0xd8186add
  .long 0xc5a249f9, 0x3d0d3f80, 0x93768909, 0xc5ce2824, 0x47186582, 0xd438b3df, 0x4d41ec88, 0x830e98f4
  .long 0x628c6a0f, 0x245f6d1d, 0x74bbe26e, 0x1ab17ce2, 0x78b10933, 0x673e78cd, 0xdd35b22f, 0x7c90e890
  .long 0xdad24da9, 0x5c960aea, 0x3a28bb65, 0x760c4ca4, 0x1c41c272, 0x6e62d5fc, 0x7d9dcea1, 0xf90bd946
  .long 0xc8feb863, 0x96bd8231, 0x9bb67afb, 0x9751b3b, 0x6f3002a5, 0x3dd3cc47, 0x592b71a, 0x277f0102
  .long 0xaff909f3, 0x7fd3ac19, 0x2f1375c6, 0xf7300915, 0x56e7d676, 0x23e0b437, 0x72412cdf, 0xc3b5e220
  .long 0xdd9d965e, 0xe605a4c3, 0xe37d8f30, 0x9269956c, 0xfeb5b819, 0x2947e1f6, 0xc45c4294, 0xc22bb0ef
  .long 0xb14e4d6c, 0x7fce6337, 0xaa52ae3b, 0x7e1b6522, 0x9bb22921, 0x7ecec8f1, 0x8397e4bf, 0x1263e0f5
  .long 0x9a407246, 0xc4b08adb, 0x55147ea4, 0xa61597fa, 0xed04f663, 0xabfc205e, 0xa242661f, 0xdb2cf873
  .long 0x3fda87, 0x274c05c, 0xfe78b87f, 0x496f0ac5, 0x6c4e3b7b, 0x617354af, 0x5486f329, 0x84e2593f
  .long 0x4cf84120, 0x1a7cc932, 0x2ba105d9, 0xe9a61b12, 0xd632756c, 0x66c8552d, 0xe9c1375e, 0xa8e84cb6
  .long 0xefc89043, 0xb114a86b, 0x451168e3, 0xccdb8e82, 0x7da2a37d, 0xd4e92a0d, 0x8006331c, 0x8136aad4
  .long 0xbe4c298a, 0xbc16d85d, 0x43d0e677, 0xfc7ef2e1, 0x1f391492, 0x82f6a6d4, 0xa7951d20, 0x1404b503
  .long 0x7a80b021, 0xf38e5a31, 0xf121eae4, 0x7e2c8ddf, 0xf003402c, 0xace6e38, 0xe5e38c6f, 0x44f62ba4
  .long 0x79fd9c4c, 0x236f1aed, 0x7f656cd4, 0xcf5aa946, 0xe10a359c, 0xdf810a9d, 0xe7ae513, 0x678be61b
  .long 0x33208692, 0xba918640, 0xda7997a9, 0xee4bad02, 0x2c04c0e9, 0x8e1ed342, 0x2cb3082f, 0xf5113f74
  .long 0xc5cd255e, 0x75cd2452, 0xdc6101a6, 0x9096a3f5, 0x7f7516bd, 0xa25e999, 0x32787ee5, 0xd2582467
  .long 0x937f6d2, 0xc9aa7e6c, 0x82b616f9, 0x7fdf4778, 0x542baa2e, 0xba4862f7, 0x205c765d, 0x3c48d6b5
  .long 0xb0f2a5cb, 0x63508b42, 0xddf95797, 0x8fba9165, 0x5186f5a, 0x9cb35588, 0xa3d292b7, 0xb1cd0906
  .long 0x508f64dd, 0xb8c01793, 0x77ac0092, 0xd84aaed1, 0x65c4edb6, 0x39b5367c, 0x1a2bfda4, 0x907b7bcf
  .long 0x94787494, 0x46c479ea, 0xa082e2da, 0x147c7039, 0x1dc1780a, 0xa6269dfc, 0x695c248c, 0x7784e05
  .long 0x4bd719c1, 0x48a2fd6c, 0x9173465c, 0x3312aef0, 0x657b6b6f, 0x45b98e07, 0xd452d75e, 0x12117f0d
  .long 0x880a3189, 0x6da55d6f, 0xf9bf9958, 0x14836fa, 0xd341ef41, 0x6a47458d, 0xf232f583, 0x492a2877
  .long 0xb2c889bb, 0xa2c4b8da, 0xafa2d850, 0xd45784e3, 0xd2a385d8, 0xc8820558, 0x1654d88e, 0x6c3b7fca
  .long 0xcd62ad69, 0x6aa4e0d0, 0x1f958f62, 0xfd60a90d, 0x52debcba, 0x8709ee06, 0xf2732cbc, 0xf6ce1d74
  .long 0xee00285e, 0x5bf804a0, 0xed09cdf2, 0xeb715946, 0xb364b3ca, 0x9a2a2f3b, 0xf53173df, 0x392f420
  .long 0x8b3ac086, 0x52e6a900, 0x9e75f07a, 0xfc173e4b, 0x723cd7ae, 0xa1f695ba, 0x13d73351, 0xb0384e88
  .long 0x9a280591, 0x44d4faf5, 0x1f1b7a72, 0xfd18a1a6, 0xfbdfab9a, 0xb6ee4511, 0x41dbe42e, 0xd73b5083
  .long 0xce12875, 0x86320d46, 0xca431a6c, 0xdf6c2da4, 0x5d4d0c51, 0x4122559e, 0xb3274325, 0x64daa316
  .long 0x6c376e4d, 0x193db353, 0xd65ffaeb, 0xaf6c4b12, 0x22a09e2c, 0x6adf9aa1, 0xd61b87e7, 0xb6fd1c06
  .long 0x34ff4ccd, 0xab7a3282, 0xc38a9e89, 0x87fb6d84, 0x248a338b, 0x1c27fb95, 0xd81efdd5, 0xab4f849f
  .long 0x198a5cb7, 0x3e699469, 0xafdfe374, 0x7d1fccec, 0x2e4ed80, 0x1ef610bb, 0xe7c52b74, 0xb3ed4dc7
  .long 0x59477971, 0xa9ded212, 0x8def6423, 0x427fc505, 0x7b1bb458, 0x2d18e6e6, 0x2425580, 0xf2a47a8c
  .long 0xaf0eb987, 0x2249889a, 0x31cdc63f, 0x41426dc4, 0xf296c7cf, 0x6ec0ea1, 0xd666221e, 0x494968db
  .long 0x8b46874a, 0x1c8cdd20, 0x554c6cbb, 0x28533959, 0x1e89788f, 0xb9d8dd93, 0xd48bd1c4, 0x11126d47
  .long 0x78c69fde, 0xa0e09f3, 0xb8d5191e, 0xc3c98d69, 0x1f915741, 0x107a7a86, 0xfbdf3a7, 0xcc6a1884
  .long 0xc009c29e, 0xe4b897ab, 0x8785a298, 0x3f907d79, 0x8189e1fe, 0xc107ca12, 0xf2d9e909, 0x471df16c
  .long 0x354344d2, 0xcb756ba, 0xb6f41d63, 0xd7e13932, 0x3f562fac, 0xbe451f70, 0x8e744575, 0xd5843ec2
  .long 0xe2323946, 0x9cf74d04, 0x4ee5f877, 0x322f7b27, 0x1565c80d, 0xe576bcde, 0x1c381b0e, 0x2dc532f
  .long 0xf7a0c425, 0xad5b7562, 0x4fff9f7, 0xf5cd1dd0, 0x1b4f79c1, 0x147c58cf, 0x43d85307, 0xfcbb138d
  .long 0xe90a49a5, 0x833c30f1, 0xfa9ff265, 0x81289a23, 0xb2c04e47, 0x804fe19d, 0x4fe3c3cb, 0x46abb07d
  .long 0xba40e09b, 0x2f0ccf8f, 0x8c4bf715, 0x362468d6, 0xc90bebfa, 0x10d57da1, 0x1083eae4, 0x6be915bf
  .long 0xb03a7dab, 0x8b82bef3, 0xfbb5a9dc, 0x9a94fedc, 0x608e5392, 0xadd5699a, 0x46906681, 0x82fdc912
  .long 0x5809ad44, 0xedbdf9c3, 0x43b594d0, 0xe6a6664a, 0x11630f14, 0x1a89292b, 0xc7394435, 0xd294a1a1
  .long 0x4332c98a, 0xee621783, 0x5db106c7, 0x8e4d1a6e, 0x3b17d00b, 0xafdb8d1a, 0xdea56870, 0x3e929ec7
  .long 0xf882690d, 0x170ef6b, 0x3b395e04, 0xcdeeb6a3, 0x8777ecbe, 0x30035732, 0xb2d1daf4, 0xd31677f1
  .long 0x347f320d, 0xa1ca9c94, 0x74a28d93, 0x4104efbd, 0x6b49e41b, 0x28c0bfdd, 0xfadc5786, 0x388f339c
  .long 0x490788, 0x8fcfef01, 0xfe864e9a, 0x2a3b3a22, 0x54625c6b, 0x6a6f83fe, 0x713c49ed, 0xcf008495
  .long 0x61, 0xf6, 0x122, 0xf7, 0x13, 0x77, 0xe6, 0xbb
  .long 0x19c, 0xde, 0xd1, 0x22, 0x107, 0x20, 0x198, 0x14b
  .long 0xd0, 0x136, 0x180, 0x1bf, 0x61, 0x153, 0x156, 0x4d
  .long 0x168, 0x2b, 0x174, 0xc5, 0x1e9, 0x1b1, 0x52, 0x7f
  .long 0x621410f0, 0x54db0e3c, 0x6cb1fd8a, 0xda60fd7c, 0x582b8120, 0x759936d8, 0x787a813f, 0xb2474c17
  .long 0xd9710ee7, 0xe32586da, 0x36cf4cf8, 0xb849603, 0x3b478d91, 0x10f7b92a, 0x8c9ba490, 0x176fe09b
  .long 0x2b3e4b09, 0xdc08943f, 0xafd13d4f, 0xca9a3415, 0x3e3b3b7, 0xc748abc0, 0x718c722, 0xd1510c3c
  .long 0x61913b46, 0xa33ac6b2, 0x94a00df6, 0x7e3d1d5a, 0xe52efdfe, 0x215b3624, 0xee786aac, 0x8cc54889
  .long 0xc33e1426, 0x9b53225d, 0xd9c7aab3, 0x2e7bce4c, 0x287704c, 0xd8d79f6, 0x94ca3b9c, 0xf9feb2d
  .long 0xbb013e44, 0xd011875e, 0x1c5751e3, 0x7d3f368b, 0xba9b89fd, 0x6c39f540, 0x760d2503, 0xa6535299
  .long 0x4409678b, 0x3a067ca2, 0xa67e3ec, 0x41efe1c, 0xb38856be, 0x78b05a08, 0xb757c873, 0x4b69bb87
  .long 0x93c5a96d, 0x35569a06, 0x79607fec, 0xf7f78e7, 0x475e7b16, 0x842ecf63, 0x63262cc9, 0xa8d4703b
  .long 0x35dc86cc, 0x49df6c71, 0xb10b3f0f, 0x701a7881, 0xd44d5d3e, 0xdde7a144, 0x926064fa, 0x789d3ad7
  .long 0x992e519e, 0xe60957ca, 0xc7642dc0, 0x164076e1, 0xc080a8fa, 0x39933ade, 0x52b8cd39, 0x19c88a9b
  .long 0x76847965, 0xe6ec86c5, 0x8ec9a374, 0xdbd97c0f, 0xa462d3d4, 0x7a3cc97a, 0x9e3f74ac, 0xa1c99a8d
  .long 0xb03498f6, 0xaed9f558, 0xfca618fd, 0x4c800747, 0x65abe5a3, 0xb16a3003, 0x78e2df0, 0xe0aa5ec8
  .long 0xb5c9750e, 0x39d969be, 0xf68c0885, 0xab9b5ee0, 0x5c9a133, 0x75308d26, 0x1d85c7e2, 0xc2f43d56
  .long 0x22e37839, 0x7a2757da, 0x8fb121, 0xf642b4eb, 0xd1043237, 0xe3c1fe30, 0x9f5733f0, 0x73c5ee90
  .long 0x6a2dcb2e, 0xac1e6d89, 0xf386a524, 0x53f30b2, 0x1134f1a4, 0x6aa79df, 0x7c03d664, 0x340ecffb
  .long 0xf700c936, 0xb2ef5784, 0xb8340104, 0x9a184c4d, 0x626877ab, 0xa68ec67d, 0x2d3de896, 0x977cba64
  .long 0x7c6e6fd4, 0x69f78391, 0x9defe38f, 0xb5bb5065, 0xc48ec472, 0x3e636cfc, 0x4d2b043b, 0x3bf46795
  .long 0x81f3ca4c, 0xb6f8de0d, 0x4f0e34db, 0xd7ade6ef, 0x8a0e1166, 0x842eee44, 0x97df07a1, 0x8d7a50bd
  .long 0xdbe1ba9d, 0x4f4afe31, 0x38293b12, 0xaa383c79, 0xadbcf933, 0x95342b97, 0xf301444f, 0xbc7573e
  .long 0x36799a48, 0xa3a616e6, 0x90f48cf8, 0xb70b26df, 0x74351e33, 0xe8e9769b, 0xa5fbdfbb, 0xa04646bf
  .long 0x81c42302, 0xe501b8f6, 0x40c6b292, 0x78044cde, 0xd13e0172, 0x13de1983, 0x27ba2ad8, 0xbcced15c
  .long 0x1772464a, 0xed4163e1, 0x49a165aa, 0x38c6f5b2, 0x816942ce, 0xd512f762, 0xe5c72c1d, 0xfdec1f92
  .long 0x7f28e0da, 0x57a58d43, 0xceba6a3b, 0x8c7739fc, 0xa0c8938f, 0x52e12163, 0x1a1922ef, 0x52950fb2
  .long 0xa7f7c97b, 0x7d87ebbb, 0x31e03630, 0x2c740c26, 0x3d74161d, 0x2d0ebe86, 0x15ee6747, 0x1a029863
  .long 0x46488e57, 0xd6fcd1c, 0x5ed04204, 0xe3c4aad5, 0x57cc5791, 0x9137a8de, 0x37d37810, 0xc9b08792
  .long 0x274dee4f, 0x74365f26, 0x26030e4, 0x90bf4abe, 0x618b9160, 0xb66cdb5, 0xf5db60ff, 0x781e7845
  .long 0xd45ae983, 0x9c772f24, 0x9caa317f, 0xb187de5, 0x22d8ffdc, 0x16d5249e, 0xa19b201d, 0x30e30546
  .long 0xca1b51e7, 0x8dcd0b81, 0x40674e70, 0x9893af20, 0x5ca7d8e7, 0xf7594444, 0x2893fa0c, 0x1116d108
  .long 0xff3ed75a, 0x67588ebf, 0x143c56e, 0x5bfe478f, 0x4fd7dae4, 0xedf2a7a, 0x1b0cfd0f, 0xceb59fd
  .long 0x90774d3b, 0x84ee1584, 0xdae16be7, 0x11795c8a, 0x9166a1cf, 0x6c224f65, 0x26404af5, 0xb28bca75
  .long 0x6924fcf8, 0x887c913b, 0x75d319, 0x7e6eaee, 0xcf147989, 0xb83e9992, 0xd99e9ee7, 0x8769d600
  .long 0xecd8c36, 0x8890e8ae, 0x5aabb71f, 0x2027a354, 0x5f3208f4, 0xe9e5e261, 0x90fa8b3c, 0x5ff1a43
  .long 0xdd48f05b, 0x5f2bbf23, 0x240028d9, 0x736a5b09, 0x3d7b0e3, 0x3f3254e7, 0x43e94818, 0x367e5f12
  .long 0x7055d99, 0xbacada4, 0x96012a25, 0x8431c62c, 0x93189fd0, 0x19547cff, 0x5f731be9, 0x6e298374
  .long 0x71a36727, 0xe076b9fd, 0xd208dd20, 0xee894c78, 0xede855b5, 0xa8267486, 0xf5517951, 0x3662204e
  .long 0xef710cea, 0xbca3b0b4, 0x498e4f6e, 0x640aec39, 0x7555dd0d, 0x6a226cef, 0x34dd13aa, 0x3340d150
  .long 0x3a2fc9bf, 0xfe217f86, 0xf62ae1b8, 0x454f865e, 0x30bbdf27, 0x22697fd3, 0xbdf56371, 0x847d427
  .long 0xf6b55e39, 0x11fb34cc, 0xde7ea33e, 0xd0e2a0a4, 0x23165432, 0x1a705d50, 0x3fcee749, 0x93df8368
  .long 0x56fb797c, 0x46a20980, 0xfab3de69, 0xbd220b7c, 0xd4838a7c, 0x9fa37753, 0xaf896c9d, 0x9a7a20ae
  .long 0x981f5540, 0x5bab9837, 0x53eaae24, 0xb75039c2, 0x971be4ad, 0x36241ed1, 0x97447e7e, 0xdde58409
  .long 0xda7d9e5d, 0xfde114a0, 0x65fac39b, 0x81d35e50, 0x4580791b, 0x76071b8d, 0x8309a37c, 0x97f4e439
  .long 0x862098f0, 0xaf66b227, 0x79e5e255, 0xa8d8917d, 0xc316b746, 0xa9c47bf, 0x5f609aff, 0xd67495b8
  .long 0x4460ff61, 0x4bed632c, 0x8201bce7, 0x81cf7790, 0xd94b22ab, 0x846f9ae0, 0xb30397c, 0xd200ea3
  .long 0xff018859, 0x44704c94, 0x25ed4c73, 0x658d25e8, 0x9db00fe1, 0x4e6122a6, 0x2f29cd2e, 0xf4df11c4
  .long 0x4be1e30f, 0x329da66f, 0xab273bf6, 0xdea52bea, 0x62249148, 0xeb98670d, 0xc3b560d0, 0x73408452
  .long 0xc9d04c9d, 0xad8a9a2, 0xaea4355c, 0x635894c8, 0xbd4a16fb, 0xdecf93be, 0x3c4a4ca3, 0xc0f8c0e2
  .long 0x9d1b4ac6, 0x56777dd3, 0xf3e8f24f, 0xec6a6005, 0xf6c21b35, 0xe283e096, 0xbfc8a4d1, 0xa94de332
  .long 0x96d099f1, 0x8e50010e, 0x207805c5, 0x3a40f07d, 0x9d6ea316, 0x4281baa8, 0xd0b1bedb, 0xb33884cf
  .long 0x85a7ab4f, 0x38fee7f1, 0xf0354cd3, 0xc510ce3f, 0xc9ac63b1, 0x5f484e7d, 0x1a2d34fa, 0x3802853d
  .long 0x420e29fb, 0xdb2d7fa4, 0x5a0e422f, 0x51979eec, 0xc5d40c06, 0x540ba19e, 0x1a6e774e, 0xcc59b9fe
  .long 0x1da8c84e, 0xd29a8f3b, 0x7dcdff6f, 0x714c27a4, 0x2514a592, 0xb16d6347, 0x3709c7b3, 0x9aa89cbc
  .long 0xf313b908, 0x9bce52da, 0xac37ddd5, 0xddc599e2, 0x69f0e6e0, 0x62b625ff, 0x89d0245, 0xfe077e6c
  .long 0x12d15c33, 0x3b2b0c10, 0x446328dd, 0x48022855, 0x9e9f69af, 0xfc5c5029, 0xf496b4ef, 0x1325a3bf
  .long 0x38349cba, 0xf8cb2dd0, 0xef4ca8d0, 0xb83d496, 0xefef6210, 0xb4b2e48e, 0x4844468e, 0xe1762260
  .long 0x60b1bed7, 0x879513e6, 0x3a7db8a9, 0x357fb238, 0x8edd628c, 0xf1db3899, 0x4f33250d, 0xed0bdc22
  .long 0x88b86fc2, 0xa6c8166d, 0x4958af0b, 0x23653c6d, 0xbdbd1e6f, 0xabd44367, 0x83f92198, 0xbaa0d250
  .long 0x65804f77, 0x553a79c7, 0x307c5913, 0x9527e20b, 0x80270bf0, 0x6ac924fc, 0x32243c4e, 0xa0a1e9b4
  .long 0x54e774b2, 0x84e1f9f6, 0xacffc622, 0xfe1ba0ea, 0x2b60de46, 0x74c482ad, 0x36566df8, 0x5bd8be92
  .long 0x5094c102, 0x99891d22, 0x83a91d2a, 0x36f2674c, 0xefedc2e6, 0xd84ba026, 0x933b2531, 0xc0365d3c
  .long 0xed9668d4, 0x6bfc370e, 0xbdc96cc5, 0xc6e434, 0xd0c10ddb, 0xb12aeb18, 0x4b1c5614, 0x403c15e0
  .long 0x25b896d0, 0x3f553c25, 0x28f32144, 0xb600397e, 0x73b90b72, 0x4ca33265, 0x2d941e4f, 0x58e4d7aa
  .long 0x7b5d08ff, 0x948bbf58, 0xf124129d, 0xac92fb73, 0x65422ed, 0x197c4730, 0x77b22558, 0xb394888a
  .long 0xd18fd0fe, 0x5361721b, 0x52c5cf90, 0xa9b4852f, 0xba8e8719, 0x5c7d78fd, 0xcf18ce84, 0xd8bc16a4
  .long 0xe1db3c4c, 0xab036d62, 0x75ab48ea, 0xabc46328, 0xf7d86a83, 0xaf1d013f, 0xb4c5fadc, 0x5f68c822
  .long 0xc8, 0x1f4, 0x180, 0x107, 0x168, 0x1d4, 0xe2, 0x1fe
  .long 0x134, 0x11e, 0x1d3, 0x1be, 0x107, 0x5d, 0x1b0, 0x4f
  .long 0x177, 0x69, 0x66, 0x165, 0x150, 0xa, 0x11d, 0x1ee
  .long 0x93, 0x1fb, 0x94, 0x1eb, 0x19e, 0x153, 0x6c, 0x1c6
  .long 0xf3484a66, 0x496a09c3, 0xb834f0bf, 0x3d6ce25b, 0x1a01539, 0xd72efc4b, 0xfe653d99, 0xe9c09bdd
  .long 0xfbc83231, 0x193af355, 0x128497cb, 0xb06ef95d, 0x63c09d35, 0x3b035cfe, 0xd1366fce, 0x39352196
  .long 0x3393f1c6, 0x760c0711, 0x9567226e, 0x3d266a9e, 0xaf45bbe3, 0x6006ce6f, 0xb7bdd8c6, 0x224bcf83
  .long 0xcf97e312, 0x4dd92227, 0xa0954bbc, 0xcf263bd2, 0x565fe095, 0xf3f83a75, 0x1773f43c, 0x1d275d4
  .long 0xea294f05, 0x3a697eaf, 0x6880447, 0x856d286f, 0xdd26c7e2, 0x4cdc8b28, 0xd6d4922c, 0xf6959ee8
  .long 0x4a43449c, 0xad3ccc86, 0x3e610362, 0xd9184c47, 0xba6eb82a, 0xf48f8423, 0x9f36206b, 0x660e1317
  .long 0xe5333885, 0xa5756dc7, 0x1014984c, 0x2b87fddc, 0x98e0b7db, 0xac8e6b3, 0xaa41068d, 0xe8277f3a
  .long 0xb2fca365, 0x104fa5cf, 0x3a907429, 0xcbf318ca, 0x450e6db2, 0x39e69899, 0x73e98d98, 0xcae7062a
  .long 0x7b469f0, 0x267aacfc, 0x8c1b1c21, 0x29acd851, 0xc3211445, 0xe139cdf7, 0xb55af41c, 0x29e1d5b
  .long 0xdd6710dc, 0x7b5467df, 0x542cd45, 0x5dd8e34c, 0x81cfc7a6, 0xb909b6aa, 0xce90eea7, 0x785af46b
  .long 0xf689e961, 0xefa51239, 0x7896090e, 0xb2e308b, 0xca8f5005, 0x9050a709, 0x4d3be577, 0xf261e29e
  .long 0x508801dc, 0x19b03a6c, 0x31d38106, 0x5e221286, 0x1d104889, 0x4cd4a6a4, 0x69ce3556, 0xec9c2b60
  .long 0x9a11924f, 0xcda5a00e, 0x67a989d9, 0x8fcc74bf, 0x71b91fee, 0xb34abec, 0x3ac0e01e, 0xb9f3363d
  .long 0x730fc5dc, 0x4c3019a9, 0xf591ea18, 0x10476544, 0xb6501ff1, 0x7b9d0f17, 0xa894046b, 0xee77f3c9
  .long 0xcc2111ea, 0xd53ac2aa, 0xa8566592, 0xeaafb325, 0x8b83b072, 0x3c37a0f6, 0xe605e95f, 0x8c5dd0ad
  .long 0xa73ee239, 0xb6cba745, 0xb45eabd1, 0xb21f57c9, 0xde53ba06, 0x212c5226, 0xeea19233, 0x12a4a7b6
  .long 0xb1ddd878, 0xac27142d, 0x3a3ee15, 0xeade577b, 0x51963567, 0xce6f24d7, 0xe2154af7, 0xa78d0f28
  .long 0x3fcd530d, 0x26339941, 0x790baf08, 0x9ceb3372, 0xb76266a0, 0x86e81919, 0x3a8d56e6, 0x305620f
  .long 0xeb76e22b, 0x4c18b1f3, 0x4caca74d, 0x37d875c9, 0x21ebde13, 0x25ad39d9, 0xeb3171c6, 0xc4bda368
  .long 0x71aaba47, 0x41b6a4f8, 0xa9a87b2a, 0x70f323a7, 0x7ac45b6a, 0xb7c12ca0, 0x3ef38de1, 0x29507677
  .long 0x41278e35, 0xe4d5e4c2, 0xa0742e2a, 0xf0ce910f, 0x9eee535c, 0x4df4ceaf, 0x997176a7, 0x8cb5a3dd
  .long 0xb7323d85, 0x9cc17b2c, 0x7c932e5c, 0x9c21844, 0x34eda418, 0x82bd652, 0xa51aacc0, 0x227690e2
  .long 0xcea062a8, 0xd6c2c753, 0x478e990f, 0x78c5c84c, 0xd7ab7e39, 0x8b26fb0a, 0x3e689169, 0xc9ff4c33
  .long 0xc9d43a1f, 0x4481aed5, 0xda2e7cd7, 0x86366a4e, 0x9a3a4ee2, 0x2a7bef31, 0xca58bc3a, 0xda8f97e0
  .long 0x48afac3b, 0x7bc1bfb9, 0xb31d28ea, 0xab344d64, 0xe6352c75, 0x6911857a, 0xdeba5f21, 0xc62e2683
  .long 0xf0feb199, 0xc2f3d191, 0xea229b5d, 0xbb3a3f0d, 0xada03df8, 0xe264d19a, 0x1af81df5, 0xfe8d50e9
  .long 0x668ce399, 0x47a56cc4, 0x611e9d25, 0x6d4e4b62, 0xf595b83c, 0xacdd82b4, 0x9633d219, 0x13322636
  .long 0x20947728, 0xccc4061c, 0xa8ad747, 0x8b37a988, 0xc0ffed0a, 0x9505926, 0x1fe96d95, 0x698e1c30
  .long 0xbdda8423, 0x8d5338d5, 0x6a4ba650, 0x77f6e36c, 0x3847ee8c, 0x8c921416, 0x733ed3eb, 0x606c84de
  .long 0x43914040, 0xf501defd, 0xc360f686, 0x8b70df61, 0xf632c3e7, 0xb49114b3, 0xaeb6c629, 0x8342a1f6
  .long 0x5e8a1f92, 0xeefba48e, 0xbdfe9c90, 0x732417ff, 0xf5da7f79, 0xeba4dabb, 0x7c221db5, 0x4374909b
  .long 0x28285815, 0xb992d37d, 0xff5627e7, 0xa4e860d, 0x9f0ec702, 0xd9f538c9, 0xb7364d28, 0xf68b611f
  .long 0x19012171, 0x22bf6d23, 0xe81afa7a, 0xd7cd198a, 0x411e3353, 0xf73d6e5d, 0x47aa4e2c, 0xb6966cca
  .long 0x5bb52a0f, 0x133b19cb, 0xfa295922, 0xab801dc7, 0xa1d3e582, 0xe7e83cff, 0x9be437d6, 0x709eae04
  .long 0xa1b8d753, 0x26e3375e, 0x5e16a02c, 0x12305de5, 0x98579b60, 0x39dd5484, 0xb70336cf, 0xf23141cb
  .long 0xf2146ddd, 0x25ce180a, 0x86be57df, 0xec743197, 0xea3cda6a, 0x9eb165, 0x47cb5d32, 0x4de70920
  .long 0x2b289858, 0x907ecf37, 0xb120c480, 0x13edfc52, 0x4dfd669d, 0xe9567da3, 0xf461c2b4, 0x9995034f
  .long 0xb8aa80c, 0xb3a1d030, 0xaa21022, 0x5ebe6e67, 0xcf370c22, 0xdc236fd3, 0x1513ce86, 0x8d89568a
  .long 0xdaa22464, 0xd2c82eef, 0xce6a5ea, 0x26952efb, 0xeb8d9e01, 0x86ad5ffc, 0x26fe9203, 0xcf189285
  .long 0x27b5ae80, 0x901d400a, 0x85b020bc, 0x586f14a1, 0xbc3af127, 0x160dc00, 0xef538bb, 0x6f9a6dab
  .long 0xc1df5d46, 0xdaeca822, 0xd0adc2df, 0xc718b25c, 0xcda6455f, 0x99ae2b02, 0xee66bce7, 0xa3badde6
  .long 0x78a92908, 0xf6704299, 0xd4957461, 0x2f68a2f8, 0x43cf891d, 0x52abd795, 0xbb8596a6, 0xad799d82
  .long 0xd03a498e, 0xba43b753, 0x887210e4, 0x2a1dc42c, 0xc87783b5, 0x291f65d0, 0xe9f058ba, 0x98728b48
  .long 0xa25d60fd, 0xefab0057, 0xaf19ddb, 0xe128de48, 0xb1555e7c, 0xefdd0c75, 0xafd15a31, 0xa0df200b
  .long 0xdb6f571c, 0xb63d418c, 0x57b6b66, 0x6d14796f, 0xdce174e1, 0x924513d, 0x713e619e, 0x3e308a26
  .long 0xd97c92c1, 0xb4fbeaa2, 0x2f4ee22a, 0x5a347bc, 0x9f891174, 0x3aefcb07, 0x54e443d1, 0x2afcb301
  .long 0xf87f9d4c, 0x6fe5ed96, 0xf394749, 0xc49fd918, 0xd1343f20, 0x993f5446, 0xb8666287, 0x176423fe
  .long 0xe95d2b21, 0xdc27537b, 0x4fa49f20, 0x1d0889b7, 0x2f704989, 0xb67b5c46, 0xef846577, 0x4f600a59
  .long 0x34b6ed9a, 0xf8c01e9a, 0x7a0df27c, 0xa732082c, 0x30a90bae, 0x8e6d430f, 0x7785fce, 0x3847c7db
  .long 0x951ca4e3, 0x390397a0, 0xb6caad4e, 0xe6d8c8f, 0xb660ac71, 0xb20b8923, 0x90b30125, 0xd2e205d7
  .long 0xb0662a13, 0x24b4a63a, 0xdf3c8b73, 0xd1db2e74, 0xf8100f67, 0x7ee84f6, 0x45165771, 0x32ca94ce
  .long 0xffe2e715, 0xdc07c62f, 0x571a170e, 0xb2ec83c9, 0x93ccc1a8, 0x9433805c, 0xa7de6e86, 0xafd6b9c6
  .long 0xa82b2d21, 0x4daafb1a, 0xf720b74, 0xc4b3ba2e, 0x4afd8bbc, 0x5eadb7a1, 0x9db7059c, 0x12a2a15f
  .long 0xb0083150, 0x17c138ae, 0xaf3b9893, 0x5e9abf45, 0xdab6da21, 0xd6595d48, 0x888662fd, 0xdd004355
  .long 0x856c399f, 0xc77435dc, 0xaf9af70e, 0xc9502724, 0xf688700, 0x492ec4eb, 0xd5a9d839, 0x271e0d3e
  .long 0x613546e8, 0x67bc3480, 0x58781e97, 0x4fd800d, 0xaad240f0, 0x13721003, 0xb4485527, 0x1c28cb7c
  .long 0x3023b7f2, 0xd1a058df, 0xd85a415, 0x7a314ec1, 0xc3d4451c, 0x7e4ad7a6, 0x1dca5cd4, 0x9a1d12ae
  .long 0x15562bd7, 0xb04e1c15, 0xc0a855bb, 0x9aa2115, 0xcdaabc3e, 0xc3a6a91f, 0x39761144, 0x35b3c2c
  .long 0x475f4698, 0xc15698d2, 0xd2f6f329, 0x2399f9c5, 0xcf9b27ff, 0x8a3aaf64, 0x906d785a, 0x2b87cb24
  .long 0x39c40784, 0x5b5333ee, 0x53550a32, 0x887f8204, 0xa7b749a7, 0x2123fd23, 0xd567c1f2, 0x57ab8e4e
  .long 0x3db1a9ee, 0xbbd804a4, 0x3347f89b, 0xd4674741, 0x4a5b4d0d, 0x215a2b93, 0x80283991, 0xc6abce01
  .long 0x9db37c3f, 0x78525570, 0xf076ab6f, 0x3a7725c9, 0xe15accf7, 0x42f13f65, 0x324834d6, 0xa93f47cf
  .long 0xd6da6c70, 0xae6a2486, 0xf37555f0, 0x715cfd45, 0x727d8e68, 0x7ceaceaf, 0xbaba14ac, 0x7c43ffd1
  .long 0x2ca5584d, 0x4ebc59d1, 0x5b2e471f, 0xd2a0e1ea, 0x7b43fb3c, 0xbbb2443b, 0xd980723b, 0x94116cb6
  .long 0x108, 0x38, 0x1fb, 0x19, 0x1d3, 0x167, 0x1da, 0x1c1
  .long 0xdd, 0x3c, 0x188, 0x71, 0x1a4, 0x7, 0x17f, 0x106
  .long 0x1d4, 0x155, 0xb4, 0x161, 0x15c, 0xf4, 0x185, 0x10c
  .long 0x4, 0x135, 0x11b, 0x4f, 0x96, 0x2c, 0xb0, 0x10c
  .long 0x33c14300, 0xec02bfea, 0x3195fa94, 0xf0211478, 0xbdb50860, 0x42d42094, 0xf5864b1f, 0xebc46dfd
  .long 0xf08d027a, 0x14e3dd8c, 0xbe04f4c6, 0x202817c9, 0xb4b2f1de, 0x8b3ab01b, 0x2c6334d8, 0xf4f23552
  .long 0x4d3c10a9, 0xe80c75e0, 0x4dadfcd1, 0x7536c4b3, 0x46093c3d, 0x3b75c56b, 0x7be05994, 0x6a92474e
  .long 0x3ef6615e, 0x553a7a3c, 0xbbd72ad4, 0x3f424774, 0xd4d38073, 0x1a18103b, 0x607eaf87, 0x847049ee
  .long 0x86a4f754, 0x963d6f84, 0x95ac36f9, 0xabf3a867, 0x9cc3b5a9, 0xca440707, 0xa50d0d8b, 0x4f1fcd7e
  .long 0xcf33d247, 0x92548e7f, 0xac3f9666, 0x57c3db3f, 0x48177d14, 0xda40b2d8, 0x5e603499, 0x6224d93f
  .long 0x92ea3295, 0xb5eeb64c, 0x5d0d7a2a, 0x861ad47a, 0x4f4b0cb2, 0x8303b9fe, 0x763cc58a, 0x2c48b2b5
  .long 0xa3e76209, 0xbf40a329, 0x6b5b6ba0, 0xac887e73, 0x56d27f59, 0xf308c51a, 0x83cbaba, 0x47903f82
  .long 0xd6f72911, 0x2806820b, 0x49312779, 0xb31b0461, 0x998548fe, 0x3593a0ae, 0x68f51281, 0x71249620
  .long 0xf5d49695, 0x42e36c89, 0xc99e202a, 0x5bfbf58b, 0x9470f3cd, 0x976f2493, 0x16d269ed, 0x39197cb1
  .long 0x94ffd37c, 0x75066dc5, 0x3524983b, 0x53c303e7, 0xc0d95307, 0xfc8e38fc, 0x1bc50db8, 0xd410b0a1
  .long 0xede05a7, 0xa0bc64e5, 0x7506e4be, 0xbd10a6db, 0x6752b300, 0x70765fe8, 0xe3fd10c3, 0x74556af3
  .long 0xc6414b5e, 0x82576413, 0xce0b6b3, 0x6f2e483f, 0x876e9cf8, 0xa820aa38, 0xa1e79fce, 0xd9b1ae50
  .long 0xee4848f2, 0x58fa48c4, 0x9c79e3e, 0xcc4e1df2, 0x26c8b8f, 0x70a88bfc, 0xc4a28914, 0xa4bb2809
  .long 0x391b00ea, 0xc4b9a9c5, 0x8c824c56, 0x264a9847, 0xa845af8a, 0x62be0447, 0x278aeb40, 0x2fec7bc1
  .long 0x1b2d1ea4, 0x53dc7968, 0xb92df3bb, 0xe5f24322, 0x74926eb8, 0x188194d4, 0x27987b20, 0x5bb7fa91
  .long 0x88287c5d, 0x23bc1d44, 0xde5ce88a, 0x7ebc6dd, 0x333ffda9, 0x155bb246, 0xf6fa011b, 0x7453920a
  .long 0xbe850fdd, 0x8d6319fb, 0x4846f050, 0x62e825dc, 0xda3a56bd, 0x90f5fa2f, 0x3d121790, 0xf697bc99
  .long 0xafa8a328, 0x4ef59cbf, 0xef984dcd, 0x1d9c662c, 0x38a47b8b, 0x5f0c4219, 0x2157b88, 0xce6fbe85
  .long 0x3c180578, 0xeee7733d, 0x508ddc6e, 0xd158e4ce, 0x90771ce5, 0x59f5eeb2, 0x6acb582d, 0xebdf19d0
  .long 0x7881c3ff, 0x9ed8c9b0, 0x42a94447, 0xf9689aa, 0x8cc9fab0, 0x6fea49f0, 0x89b82be8, 0xdf6da8bc
  .long 0x5865b3b6, 0xc1a8d64e, 0xb1d33740, 0x3125faeb, 0x3bab937f, 0xc4f0a85d, 0x66e33a6b, 0x7bea59bf
  .long 0xbcc85745, 0xfddc35ee, 0xc22a96be, 0xdd9e6355, 0x181f7d2d, 0xbef01b11, 0x3b48e4a6, 0x9ebf3626
  .long 0x5a012eff, 0x660b8436, 0x7da732a5, 0x609a40a7, 0x1882c2cc, 0xc0524454, 0x4f2407f4, 0x54711cd5
  .long 0xc5552ec5, 0x4c5aa168, 0x3c398171, 0xb215bc56, 0xeda6e9d5, 0x2a75753b, 0x9c793eb1, 0xe0955fb
  .long 0x73926d7a, 0x37c6aa2, 0x1cb00e4, 0x276797b2, 0x8d57042b, 0xda271804, 0x4ba7e043, 0xf745c230
  .long 0x2c0636f0, 0x69929168, 0xb5e8e11a, 0xecf0336, 0xa63be0fe, 0x307d5350, 0x2e090ae5, 0xc3106929
  .long 0xa2a2eea3, 0x14dcabc6, 0x98e96bc, 0x73b5c56d, 0xf8392da, 0x824adb2f, 0x58592918, 0x7ea3dd2e
  .long 0x56d59d75, 0x1e3ca4fb, 0xb0e14e5d, 0xdb68824a, 0xa5746f7d, 0xe0ff731b, 0xce31cf4a, 0xea142bef
  .long 0x61e9702c, 0xd48b809f, 0xa5dd6f3e, 0x2db22fcb, 0x9f64d095, 0xa181ea5f, 0x531c2dba, 0xf5238f35
  .long 0x31bcf9e5, 0x61f3aa34, 0xf627f15e, 0xe77aeafa, 0x1c724a96, 0xc463160e, 0x383e4c2, 0xe62e8bb5
  .long 0x858c526c, 0xc88d29f3, 0xc46f9761, 0x37307513, 0x20613af9, 0x73de972a, 0x65d39676, 0x7d1e7b5
  .long 0x5b5f93a6, 0xdf73a525, 0xcfbf2e80, 0x2f3e5737, 0xe18018fe, 0x5245219f, 0x6e204f88, 0xf151d856
  .long 0x7479c3b0, 0xbf91a31, 0x6e9fa566, 0x24e84f8d, 0x6f7313e2, 0xd07eb89f, 0x48ebd1e0, 0xb4b979b5
  .long 0x907c2adc, 0xaa9b91cb, 0x7da824bc, 0xc9d771d7, 0xb56cb612, 0xfa3b58c1, 0x5fb8a5ca, 0xfeef04b6
  .long 0xcb954b53, 0xe4ea0450, 0xb1857433, 0x67aa53dc, 0xc680714b, 0xc47c6a0, 0xf33984b1, 0xda617683
  .long 0x80eaca35, 0xbde295f7, 0x236bdc1d, 0xc00bca83, 0xd1266dd9, 0x591b0472, 0xb68b200a, 0x6eb24da
  .long 0xdde4a9ab, 0xbf04dc2a, 0xb31f43b8, 0x577f346a, 0xc3579ae2, 0x8ef362d1, 0x9625457c, 0xa3fa2e53
  .long 0x96cc57ec, 0x90c6f3b7, 0x72404efa, 0xd6b95ab8, 0xabc84f1, 0x59704050, 0x8a39338b, 0xa428a94e
  .long 0xeeb28caa, 0x8c9bb9a4, 0xa09209ff, 0x8f282e86, 0x6c926b68, 0xa400a18f, 0xa6498f98, 0xc361805c
  .long 0x70755c2d, 0x4a043ba5, 0xcbcefa56, 0x23e83bbe, 0x35f9d0ed, 0x341aa719, 0x29b1a5ae, 0x145bb94d
  .long 0x25dbff92, 0xdf3d3718, 0xd19bf9a2, 0x395937cb, 0x78426a71, 0xdb8acc1f, 0x364653d, 0xb1cef6c2
  .long 0x927dc5b8, 0xcacfd040, 0x99cf7452, 0xdc90e925, 0xf8840fd, 0xdc7ac5dc, 0x9d66ad29, 0xb793245f
  .long 0xc4b969e5, 0xb0e8cff8, 0x5169bdb4, 0xe9ca8c3b, 0x69eaa74f, 0x95a9287a, 0x60524164, 0xa363b620
  .long 0x9128f981, 0x2ac8ec44, 0x77223d9c, 0x84be95fb, 0xd028714f, 0xfbfbe3a1, 0xc47fec06, 0x9b916ad
  .long 0xab64185a, 0xa75298bf, 0x6f4b4411, 0xb1e28e7f, 0x8d16762, 0x38a052de, 0x898a557, 0xb3525034
  .long 0x74d7765e, 0xa95a9b78, 0x37f66f46, 0x428d5ff5, 0x6d339015, 0x7323edbc, 0x629c030d, 0x74ba3b5d
  .long 0x52c1317d, 0x2eaf305c, 0x8a7ff6c5, 0xf34de6de, 0xa69c3a47, 0x3736b34d, 0x13a11c38, 0xad39fe73
  .long 0x936be4a8, 0xa56546ed, 0xde1b8d52, 0x50fbfc7b, 0x68988dbe, 0x62eaf96d, 0x9fadae3f, 0xe2fcbe5e
  .long 0x1986851c, 0x51ee4072, 0x80d9be8e, 0xbace70a5, 0x6778cde7, 0xd66c440, 0x1641d08a, 0x1a160e33
  .long 0x99ba8ab6, 0x579f8e33, 0xceeaee5e, 0x427e74fb, 0x8d13ad06, 0x61eb041, 0x94a6bf44, 0x3fb6889d
  .long 0x22705f5, 0x74d34c72, 0xf648b287, 0x549d5ff4, 0xbd6a31a1, 0x40dac430, 0xb3090a78, 0x239f6d56
  .long 0xc5591a61, 0xb1bcadc0, 0xede6a1cc, 0xf39058e1, 0x47d8d6b5, 0xa8438cab, 0x6339bbf5, 0xa3c1fd5e
  .long 0x6d927ae6, 0x836ba7b7, 0x4dba7b, 0x51b01de, 0xd5410887, 0xe75bba41, 0x8aabf815, 0xe34ec77e
  .long 0x777798c2, 0xc14aca0b, 0x459c3038, 0x693e1fb4, 0xda4b9937, 0x4c6b513d, 0x2538542, 0x8cd28e72
  .long 0x6fa17a91, 0x554e6bae, 0x2cffa93b, 0x2c7da637, 0xcf8651bd, 0xba90a1e6, 0xae48e77c, 0xfbd35b8e
  .long 0xe0e9ba34, 0x622a7719, 0x3874523e, 0xdb114359, 0xe6ea363c, 0x6cfa4794, 0xf82f7dbd, 0xf7e919d2
  .long 0xb7a6592, 0x9ddbad79, 0xffe37c13, 0x39f79a46, 0xd8c7b24d, 0xd361cbc8, 0x6d022479, 0x557af117
  .long 0xda7e9580, 0xff29a9ac, 0xbb87d0be, 0x7fbdd989, 0xba00f4ef, 0xb0e894c6, 0x172f61b5, 0x19a6ef52
  .long 0xadbcffeb, 0xbbf99e86, 0x35043d21, 0xc8f16ba3, 0x8e62b4cf, 0x3fb564a2, 0x9a4e9abb, 0x40d3739a
  .long 0x974e81d2, 0xd8942c0, 0x812e6614, 0xb302f52c, 0xc985b942, 0xa9973721, 0x1e38ce0d, 0xecebdc0e
  .long 0x1b879a47, 0x5643a5b0, 0x99353604, 0x1caeaeaa, 0xac11fd4, 0x613a71d0, 0xfeb4e00e, 0x405f1415
  .long 0xe0b5f0dc, 0x616f0abc, 0x96f9b5af, 0x3e08d2a9, 0x7540d778, 0x811660e8, 0x750bc279, 0x96728d21
  .long 0xa952c737, 0xa4ab35f9, 0xfff41ab3, 0x92133971, 0x220870ab, 0xfc9fd8ad, 0xc9a9da7, 0x9687d7f1
  .long 0x1ca, 0x1a5, 0x12f, 0x1f8, 0x2d, 0x42, 0x172, 0x133
  .long 0x11d, 0x137, 0x46, 0x147, 0x150, 0x127, 0x99, 0x1ad
  .long 0x1a2, 0x86, 0x1ba, 0x133, 0xe, 0x14d, 0xab, 0x1c4
  .long 0x134, 0x4d, 0x67, 0x1e9, 0x1a0, 0x88, 0x136, 0x194
  .long 0x47396538, 0x776a5dd, 0x438f585c, 0x15bf9596, 0x551b79cb, 0xdb376e5d, 0x3c208343, 0x6cd917ac
  .long 0x6af74f75, 0xebd9afc2, 0xaf99b100, 0xcd23f1cc, 0x99b0284a, 0xa860ae66, 0x5ee28b94, 0x33ac409c
  .long 0xcc0bcebd, 0xb4fcfefd, 0xaae3852c, 0x51cec542, 0x57288b45, 0x32793bca, 0x57922d8a, 0xff7968b5
  .long 0x43d0763c, 0xbdfe64a8, 0x98c9176b, 0x5e701beb, 0x62895612, 0xef5ce3df, 0x8452f327, 0x9cfdb085
  .long 0x525938f4, 0x807f2ab0, 0x1f113e9, 0x9c9924ae, 0x7235f7d, 0xc98872cf, 0x6ef5a784, 0xca83204a
  .long 0x45664cf3, 0xe62be42, 0x2f92c910, 0x7af1290b, 0x23e28693, 0x2ca06de5, 0x6639f26f, 0x90e88f39
  .long 0xd01c57b9, 0x1f04d86, 0x6f0b7dd, 0x62dfebe, 0x5993ef7, 0x32aa6187, 0x87eaab93, 0xed4397de
  .long 0x53e0ffa7, 0x25f4385, 0xa22866be, 0x5e0a6a05, 0x4cb76c8f, 0xf5698ef0, 0x4692a5b1, 0xb32f9b69
  .long 0x679bfeca, 0x64c8d37a, 0x8bde0955, 0x98ffa550, 0xdab8d047, 0xb4dbffaa, 0x9cc4cc55, 0x300f1c61
  .long 0x886b577c, 0x4b5e72b, 0x90e7d514, 0x53682c4d, 0xdcdf98f1, 0x961be1f6, 0x358c8d42, 0x985679c9
  .long 0x71f13330, 0x99b840e1, 0x49fc55e8, 0x6fcd98f9, 0xe43caf0f, 0x8686e4a4, 0x2ed5ad6c, 0xeb334f
  .long 0x7795f392, 0x8be6e584, 0x8350fd88, 0xe7315e2, 0x80b62ac3, 0xe31ec710, 0x34d9021e, 0xbab1fcef
  .long 0x31510747, 0x98ac2a83, 0xd797b561, 0x4dbce2b4, 0xcb63d5a0, 0x3fa3f58e, 0x18d42294, 0x7b6944a0
  .long 0x91b892b8, 0x84a06063, 0xed4c2653, 0x30c3590f, 0xc83c423e, 0xbf464542, 0x5d05f670, 0x75474d57
  .long 0xf4ac597b, 0xc5fd48a6, 0xfbd4ba74, 0xc3b348a9, 0x58302e7f, 0xd0cf8828, 0x37f40f85, 0x754cda19
  .long 0x1df8fee1, 0xb8705d2e, 0x5fa79eaf, 0x4a52d687, 0x446f0249, 0x71b8108b, 0xf258284d, 0x5fbdd5f4
  .long 0x1a2ee0fa, 0xb8e282b2, 0x4e6607fe, 0xaba61d2d, 0x1fd13fbe, 0xb7c7017d, 0x21e995b4, 0x667cdcc2
  .long 0xe8bda020, 0xadbec646, 0x581f4502, 0x97528206, 0x33d26e69, 0xa1e1d792, 0xd32886e6, 0x33d0dcf7
  .long 0x4585819e, 0x8fa4528b, 0x4a284560, 0xa14a0d2, 0xddaf9cda, 0x8d6a3d1d, 0xf20ba0d3, 0x607c0770
  .long 0x3f4ad566, 0x4cfcc447, 0xe287b44c, 0xfeb54490, 0xd2f34d8d, 0x9baeafea, 0x872258d8, 0x3a3f1f29
  .long 0x4bd6cae8, 0x1cef3607, 0x2b1446d8, 0xf6e3a111, 0xfbc4f684, 0x97448df8, 0x875d6cd0, 0x3eece81
  .long 0x7a41d323, 0x74956f81, 0xc78c9bd2, 0xe19bab3c, 0xd5466d89, 0xae2bda18, 0x40e7a1f4, 0x58157790
  .long 0x1ec6ed05, 0x64a520ee, 0xc56f6e28, 0x620637e8, 0x4d4c4107, 0x9bda9e05, 0xdf30bd41, 0xe5108ddc
  .long 0x3ded701e, 0xaf7f935c, 0x852eef1, 0xd14aab91, 0x36b2591a, 0x87d0d8d3, 0xb68b18e0, 0xad98ce42
  .long 0xe040d0e2, 0x1e011f42, 0x6e02b60d, 0xfec4a1a1, 0xa8e4b584, 0x38f83e59, 0xc7c9a671, 0x1b996443
  .long 0x7a8730dc, 0x959eb481, 0xe81f9fdd, 0x6b4bcd6c, 0x88c74918, 0x417d092c, 0x8b061c52, 0x1549544
  .long 0x5f72e18e, 0x70736b82, 0x88cec491, 0x30de14f6, 0xf4442fae, 0x6e74558d, 0xaaadac79, 0x304aecab
  .long 0x1e04e1e4, 0xb9cd7cf5, 0x278ea39b, 0xc2ce2059, 0x21d662b0, 0x3567832c, 0x93396372, 0x690b1227
  .long 0x62daddda, 0x66f88742, 0xb5e84844, 0xb577eb9e, 0x23f706ae, 0x495b3fce, 0x66475f0b, 0x5e9e7d2b
  .long 0x5dc8b4b9, 0xa5df8273, 0x27772a9c, 0x9083e03d, 0x284e7acf, 0x5bc1e6cc, 0x80b606d6, 0x1ad0e9ae
  .long 0xbdc80f5b, 0xb7be0b65, 0xefb7f838, 0x54d72b23, 0x931203a7, 0x8f438787, 0x8938abb8, 0x8956525c
  .long 0x7e675310, 0xdfeae8d2, 0x5b6a80f0, 0x554dcdd5, 0xda2ca7ce, 0x1207b12b, 0x32bf2d93, 0x86615802
  .long 0x23619aa7, 0xd6c29a00, 0xbf72696f, 0xa0e9a805, 0xfd6e9b27, 0x410b5ddb, 0x793e8b0b, 0x16ec3cda
  .long 0x35448f92, 0x421f4da9, 0x4122f53f, 0xca5d4c8, 0xd3fb0b06, 0x39eea9e5, 0xcc0eee00, 0xf8aa0b33
  .long 0x4aecc4ae, 0xc91facb7, 0x11b410b0, 0x5552cf3e, 0x672a5d17, 0x3cb18317, 0xa29a3bf2, 0x48bad52d
  .long 0x4dcd265f, 0xd54e226a, 0x5bfac051, 0xfb2d32c1, 0x9d71d915, 0x979bcb9d, 0x9eb82447, 0xca4fcdcc
  .long 0x83516f59, 0xb9af8725, 0x37e6409f, 0x62c9e458, 0xdc79db86, 0x93fb2e0a, 0x32230d62, 0x18aacd1c
  .long 0xa4d3f5b4, 0x7b5e7e5a, 0x29317df9, 0x93d047bd, 0x4f3ce074, 0x7163c5fc, 0xdb04a998, 0xe0a0e0d
  .long 0xf24c8722, 0x4d10df36, 0x90e71e8c, 0xd74f1e8e, 0x79a618bc, 0xb1c29f38, 0xd8ea0726, 0xc1f2cc36
  .long 0xe1c9fb8a, 0x7307a841, 0x14021d1c, 0x32c4b7ef, 0x62d8c9f, 0x95494212, 0x2fce9e7c, 0xf8edce13
  .long 0x766745f0, 0xe2ad167a, 0xad79d3d8, 0x68911fb, 0x7a9defbe, 0x4d97329, 0x3417bf6a, 0xf45fd245
  .long 0x649627eb, 0xa5e016e1, 0x2ed3ae7c, 0x683dae4e, 0x1d81125c, 0xa57bc387, 0x74022abb, 0x4be8c9ba
  .long 0xe770ceab, 0xccee737d, 0x39f1386c, 0xaee7aebe, 0x9dbe28a8, 0xf8d4e7ac, 0x2f01584f, 0x21b9b62b
  .long 0x3121ce65, 0x8567e355, 0x3df2ae3e, 0x36e03b81, 0x24d7ef9c, 0x15b491e4, 0xf46eb2e, 0xf741c94
  .long 0x6881d491, 0x5a568905, 0x588551fb, 0x440c7f7b, 0xb7dbcb78, 0x8d55b858, 0x7e89b3bc, 0x19b0d5
  .long 0x842c9745, 0xe4f7a1be, 0x91738b69, 0x215e88d4, 0xca72bf4f, 0x4e4cb3b, 0x7bfbec8, 0xdbec3ace
  .long 0xa6605c75, 0x4f47977d, 0x8a2173c1, 0xde31d24f, 0x9ae6bcab, 0x6f320cbc, 0xea17c740, 0xc606839a
  .long 0x4cd7c806, 0x31f7de53, 0xfa118b09, 0xef80aa0a, 0x5e48da21, 0xf806a4e7, 0xc288d48b, 0xfd71efec
  .long 0x727217e4, 0x298be3bb, 0x126c431, 0xb8e16e33, 0x396f30d9, 0x2f13856a, 0x743da2b1, 0x953f8019
  .long 0xf4dfbee5, 0x2410143c, 0xda158944, 0x6d7269a8, 0x7695950c, 0x589661e8, 0xfce09d7a, 0x4f6fa890
  .long 0xc193baef, 0x84bc7bd, 0xd4baf5a9, 0xdfe7d2c0, 0xed9baa71, 0x49935d70, 0xa7d44016, 0x96e87109
  .long 0xc18c0631, 0xac38e449, 0x187bbe2, 0xab46a3a2, 0x40b4d1bb, 0xe0596472, 0xa4e9a587, 0x19df58f9
  .long 0xa113b8a2, 0x3ffeeebd, 0xd1daf4a7, 0x2930d08b, 0x9d781e58, 0xdd936448, 0xdf242eb0, 0x431c267b
  .long 0xe7e460a9, 0xb6994d58, 0x6757f090, 0x64c2e184, 0x6e181cc2, 0xe90db6b7, 0x6d77250, 0x8facef6f
  .long 0x73aa5fae, 0xc21efb38, 0x6f00bfb2, 0x1f4b7d12, 0x4449bb, 0xd9c52b32, 0x9a835140, 0xb7f8bebf
  .long 0x91f6954e, 0xb23cbd9d, 0xe338db03, 0x1f375ad0, 0x4fe8433, 0xf7640202, 0x9f3ad7f3, 0xfcdd1ce9
  .long 0x5569056a, 0x1d15ad98, 0x4c334726, 0xec7933e2, 0x5ee8e301, 0x5a0e803f, 0xb1513757, 0x1022c1f0
  .long 0x37e48d40, 0x90ec15a0, 0x3e84f5fb, 0x1e406b9, 0x81c79954, 0x5ceb785c, 0xf6021c75, 0xd7992e1c
  .long 0xc5b98192, 0xe6e08f2c, 0xb72e9d42, 0xbb208a5c, 0xa1e6f0e7, 0x589f556e, 0x35c1d0b0, 0x6f67e294
  .long 0x618d25ff, 0xee208ce6, 0x8f1f446, 0x2b5850b3, 0x6bff1eea, 0x7b1d55cf, 0xe4f09605, 0xa46eb067
  .long 0xdfc4b317, 0xd3e74c9b, 0xef88c69, 0x2d1f811d, 0x38068fd8, 0xd97f40b9, 0x78107db8, 0xc469df
  .long 0x60761c4c, 0x2281c0c3, 0xd9479024, 0x6d02eeff, 0xa05d4ba9, 0x1379273, 0xe053d6a3, 0x8e575d79
  .long 0x2da8debf, 0xa1258640, 0x88938820, 0x84914e77, 0xb2326ced, 0xcf8c96c5, 0x682a684c, 0x21c28b5f
  .long 0x7256ebc5, 0x3bcb30d9, 0x8a7fa908, 0xf57c5247, 0x2ef7042d, 0x4cfaf773, 0xcafbb712, 0xfa8ecdec
  .long 0x161, 0x64, 0x44, 0x6a, 0x35, 0x79, 0x1f0, 0xf1
  .long 0x13a, 0x17f, 0xab, 0xec, 0x1b2, 0x1bd, 0x10, 0x72
  .long 0x62, 0x14e, 0x7b, 0x16c, 0x145, 0x1c5, 0x1e0, 0x1f8
  .long 0x2f, 0x6a, 0x13e, 0x10, 0x56, 0x16f, 0x106, 0xe8
  .long 0x8ee5bfdf, 0x3e954a65, 0x9370f43c, 0xb1861cb6, 0x824b69fa, 0xa62a5ff4, 0x6ca95e1, 0x9ab27c2c
  .long 0x9663a8de, 0x5b2f619d, 0xdb17165e, 0x7c13b812, 0x685eab89, 0xec3390cf, 0xa0bcd038, 0xd46615fd
  .long 0x3cbc3fa, 0x7c134209, 0x1d99fed4, 0xc6d1c8e5, 0xbd59cca8, 0x57b9299a, 0xd4bd0294, 0xdf013ae6
  .long 0xa5de7fb5, 0xabb02887, 0x6cac654a, 0xdad1525b, 0x3a1e8e6c, 0x82a26e8e, 0xdac52324, 0x3d9f2aef
  .long 0xe3166044, 0x4e0cd59a, 0xae960cbc, 0xc4967bc4, 0xd7bc6b37, 0xb198a8f7, 0x98026c3f, 0xb8884473
  .long 0xb5b9e78e, 0xeb55c516, 0x9f97834e, 0x73cb2c13, 0x3b4c4452, 0x724f816a, 0x677bd6a5, 0x171c94f3
  .long 0xde92119c, 0xb75c798e, 0x17fb6c94, 0xd1bf8c34, 0x26cb8f8a, 0x937c2225, 0x964db727, 0x97e6c002
  .long 0x4447f0d8, 0xd8cf7b5, 0xd611a179, 0xc80e94b7, 0xff5512ae, 0x321cd0fd, 0x8ee883c9, 0x223bad28
  .long 0x29c0702d, 0x561c0678, 0x2f06d4ed, 0x45fbfe49, 0xcd4eecd9, 0x42d68a35, 0xc06c030, 0x5a62b871
  .long 0x6ec68c3e, 0xc5db5bed, 0x3332a0c7, 0xdcc18771, 0x72de97df, 0xce8d6273, 0x6bdf0b30, 0x6a461ebf
  .long 0xe0b56cbf, 0xdd9b58a4, 0x704a3b5c, 0x26f41b29, 0x97c53242, 0xc47be2d9, 0x598a94cc, 0x8e20db0f
  .long 0xa91c8c60, 0x4d717577, 0x66ae286b, 0xf421d15f, 0xefd18268, 0x58bb7e04, 0xd4896d3c, 0x7610283a
  .long 0xda0f6fa1, 0xd1006d95, 0x1edd8ee9, 0xf21be835, 0x6734d72d, 0xfbba4cad, 0x9c44d9ab, 0x47dee8a2
  .long 0xdb347f7c, 0xd2a76368, 0x935eb688, 0x331ce178, 0x51bf5264, 0x398fc266, 0xfbe59a59, 0x25352c20
  .long 0x514b8baa, 0xc5f3df65, 0x1a9ff97a, 0x183fb8af, 0x4280dfaa, 0x1f7ae227, 0xea4f9afd, 0xda472079
  .long 0xcb93de37, 0xbe0a4f91, 0x699c520, 0xe126d18d, 0x2fa45a0f, 0xa22afd95, 0xb901186, 0x372995b5
  .long 0x7d5045b0, 0x5a089398, 0x30b670ce, 0xf44bdc08, 0x3662b8e, 0xb0e74156, 0x66db55ce, 0x3b2cdd1a
  .long 0xb68742d5, 0x752bad1e, 0x3da3e590, 0x357107f, 0xb9572ad8, 0x46994a2e, 0x97b2fc89, 0x714f79ed
  .long 0x5b7faaef, 0x76c08ffd, 0x8054ae76, 0x6e18b028, 0x6e08a514, 0x4fd53a6b, 0x256cc5ac, 0x1d305957
  .long 0xbad97a98, 0x3b59b9cc, 0xc2c5f535, 0x92942d4, 0x76bbbb6b, 0xaeb100c7, 0xf5c188be, 0x3e137c75
  .long 0xf5d3a46d, 0x9c53502d, 0x9392cfae, 0xcbbf0800, 0x58a53096, 0xe29dbce5, 0x9f5bde0d, 0xe349783f
  .long 0x997f9b6e, 0x2e5475e4, 0x3ad6b3bd, 0xfc458cf0, 0x67e10475, 0x367da851, 0x67efdf7f, 0x81a6911a
  .long 0xf4ff0951, 0xaf9adaf, 0x357c95b8, 0xaaa050c, 0x708cf115, 0xf7d0fd58, 0xdd842cba, 0x8daaf911
  .long 0x12a625e0, 0x4750328d, 0xee17234c, 0x2c23a218, 0xa31ad843, 0x7891a20c, 0x5e1bc8fa, 0x5d2ae3c8
  .long 0x742e9952, 0x876635f5, 0x632f2a13, 0x96ebf30a, 0x4f89a126, 0x48f59d48, 0x2418b17e, 0x6c7f98e9
  .long 0x35539f64, 0xdd0eb39d, 0xcb8e9b67, 0x379e3d10, 0x5230224b, 0x7bcad357, 0x14d20d78, 0x9651659a
  .long 0xeecaa48d, 0xfb7cdcff, 0xb34fa1d, 0x48bb6009, 0x37aab9a3, 0x5871312b, 0x192f6375, 0x8821a177
  .long 0x5b932532, 0x3ae2f85c, 0xc76cd4ff, 0x3069de2c, 0xa82b434f, 0xe10209c0, 0xef8b23b3, 0xc857ca5c
  .long 0xc4bfae83, 0xab162734, 0x1c3fe7a1, 0x1aa53531, 0x7034bdfb, 0x109a870b, 0x9a26d4bf, 0xf4831179
  .long 0xd973c55a, 0x7e8185, 0x1a084ac7, 0x4c26f626, 0xdedc2805, 0xc9f843b0, 0xd2e2efe3, 0xefe7238e
  .long 0x6bc60a65, 0x61520d6b, 0x8cd195c5, 0xbf57fdc2, 0xcce71b62, 0x3b5a7310, 0xc333570f, 0x3e9aceff
  .long 0x83b87630, 0xfeb3ad0d, 0xcf09c6b8, 0x5ce597ac, 0x10a098ee, 0x793c497e, 0x6e3ca40c, 0x5baa2f02
  .long 0xa69e0089, 0x9e0f5a45, 0x49afeee0, 0x862a3c4e, 0x35d49edb, 0x268308a9, 0x4e2db294, 0x90676353
  .long 0x9b1ad9, 0x35cbeec8, 0x1b5314bc, 0xd2af0982, 0x75736064, 0xa6e9ae4c, 0x23bd9911, 0x3851a2c2
  .long 0x94f68de0, 0x372fa799, 0x313aacbb, 0xee84f6a8, 0x93d4d043, 0x12a679b2, 0xaf6e9e7c, 0xeac63f31
  .long 0x83c566f7, 0xf21ba0e2, 0x799163ea, 0x9cad1450, 0x4c7132cc, 0x106f68a3, 0x66fba93d, 0x7e208900
  .long 0x89b9a7b8, 0xa627ba18, 0xdd85f249, 0xf963623b, 0xdf9aa958, 0x9f7c5337, 0xbbb91789, 0x6d86610b
  .long 0xc99eb150, 0xdc5e53f4, 0x2da8d023, 0x3a38c0ca, 0xe282236f, 0x55f9b83c, 0x63eabdf6, 0xf7d942d3
  .long 0x25d75b35, 0xacf529ca, 0x2163837d, 0xf11c1da3, 0x8194286a, 0x966c7a93, 0xc3f68133, 0xa13e588a
  .long 0x928cfd91, 0x6b492f6b, 0x97f2e05e, 0x3692faa0, 0xea65b73a, 0xb4aa0763, 0x7b59a7b3, 0x8a18d764
  .long 0x3bbceef6, 0xc92a4727, 0x8e5064a4, 0x2a71792f, 0x21a57756, 0x9e3d4f52, 0xed49299c, 0xafc53cfa
  .long 0xdd1a121a, 0x2c23df64, 0x680f09ee, 0x145dee6c, 0xb5645612, 0x83177f93, 0x51f58605, 0x57f8df1d
  .long 0xa0149ab0, 0x29e2eb35, 0x83c793cf, 0xe183d739, 0xdfdb0c4a, 0x9b35ab9c, 0x5258f4e9, 0xfcc7239d
  .long 0x1048eb1c, 0x5865da2c, 0x2d99eb87, 0x2ebb663, 0xfc89f27a, 0x54280815, 0xd811b, 0x3334befd
  .long 0x28b8458a, 0xf8308d9b, 0x8aa40b8a, 0x3faff984, 0x4ee8aa6d, 0x46385566, 0xf7485d13, 0x88b782d4
  .long 0xf551655a, 0x6b5a0753, 0x3eb2d864, 0xf9c654b8, 0x920e9149, 0x7e2ef6ce, 0x2286b636, 0x2e5f580f
  .long 0x2a77e69c, 0xf919dffc, 0x39bf426c, 0x4ea66ed, 0x3689dc41, 0x5c931e3c, 0xdb26046f, 0x42be7135
  .long 0xc896fd2a, 0xc5f021ad, 0x758a9236, 0xed1d666e, 0xfa26787a, 0xe3902d28, 0xe3a5f454, 0xdd2fe68
  .long 0xb2da6829, 0x2db6c45c, 0x39d9ae27, 0xbb954c7d, 0xd0e51816, 0x268f707e, 0x276322e1, 0x7fbcf67a
  .long 0xcd74f494, 0xda10c0fd, 0x3cb0b634, 0x3f0eeb58, 0xdf73de1e, 0xc7c33fb5, 0x817c667b, 0x33bcbb2d
  .long 0xe3825ee8, 0x464d64d8, 0xfa155c27, 0xdc84a2f1, 0xf008c758, 0xe17ae881, 0xab2a3593, 0x7107f23
  .long 0x63c951c3, 0xb279dac9, 0x681f834, 0xeffa9887, 0x41227802, 0x404a3cf5, 0x6a27d0f5, 0xd4a84949
  .long 0xb25030cc, 0x840c50b6, 0x61b257b1, 0x48bdd11b, 0xc4a594f5, 0x1c2aa2f7, 0x5e9b883d, 0x887a5151
  .long 0xc9a3b6ce, 0x61304207, 0x62ef7092, 0x67e5236c, 0xe10dbf41, 0x281e65c4, 0xb98f8a57, 0x6c6bfc8d
  .long 0xd8d565db, 0x2304608b, 0xd4e2ceb0, 0x13d88c54, 0x9e419afa, 0xc2059dc4, 0xfe414b86, 0x6cef6926
  .long 0xd573b12a, 0xee19abfb, 0xb7859fba, 0x16cefb95, 0x9c7b9dab, 0x6b536e69, 0xa31fd878, 0xd43816ea
  .long 0x8fa618b7, 0xaf67254a, 0x735d3952, 0xcbbe5567, 0x779c5956, 0x39992518, 0x5162e53b, 0xcff3fbd6
  .long 0x88952e6, 0x1c914fe3, 0xbe0c42fc, 0x1c1cfa7a, 0xc798fd7a, 0xe89e625, 0xd41f26a5, 0x73c1d27f
  .long 0x222245b2, 0x6623dd40, 0x18d43870, 0x3156c392, 0xe286d9e0, 0x2bb63b09, 0x4114fd17, 0x810bfa19
  .long 0x72bd43f, 0x8f136f52, 0xe2880c94, 0x3e94342f, 0x63b532ce, 0xf7b10093, 0x3a3a18b1, 0x6b300d6c
  .long 0x2a21a34a, 0x5ae8b4bb, 0x4827d8fd, 0x8c98639c, 0x41731e68, 0x19324c6f, 0x5a7cb7bc, 0x85e97137
  .long 0x33aac9d9, 0x85cab040, 0x53f94ea3, 0x9043039, 0xa54fe790, 0xded83799, 0xf58237df, 0x2b6e50c
  .long 0x986bdc6, 0xe78c323a, 0x1966a1a2, 0x8c82639b, 0xff7c2ff, 0x6eadfe4b, 0x4752e055, 0xb6a8e6d5
  .long 0x5b13e92, 0xa646ffcc, 0x2b6aaa25, 0xf5849486, 0x3c844b31, 0xbb44944, 0x5e33b434, 0x8cb64700
  .long 0xb9, 0x63, 0x115, 0x143, 0x127, 0x158, 0x74, 0x12e
  .long 0x1ec, 0x59, 0xc1, 0xb, 0x50, 0x5a, 0x8c, 0x1eb
  .long 0x199, 0x86, 0xec, 0x1ba, 0x5c, 0x1e, 0x134, 0x147
  .long 0x12d, 0x89, 0x1e0, 0x187, 0x12c, 0xf1, 0x93, 0x144
  .long 0xdd688fe8, 0x6594e2f7, 0xf8d929b2, 0x7a558851, 0x65027f36, 0x5b3c1f3b, 0x824dcd5e, 0xeb8d1073
  .long 0xc7d171a8, 0xa5f5a9cc, 0x84c506a8, 0x464c0522, 0x5feef8a6, 0xa4a4ad65, 0xd73eef59, 0xcd1e2852
  .long 0x10fcdf56, 0x438fbe4a, 0x362cd464, 0x5356dfd3, 0x380bc2b5, 0x28f7cd83, 0x90d57bcb, 0x472d0d71
  .long 0x9b1e33cc, 0xa1f6670d, 0x84161e3f, 0xa1620e51, 0x32a3624f, 0xedb2f04b, 0x76d8e15, 0x858d300c
  .long 0xfd2c0117, 0xb47eead5, 0xb6dabd7a, 0x61e43358, 0x8ca84a99, 0x8f69df95, 0xec1bc611, 0xd9761ae0
  .long 0xeee492dc, 0xf6d3acf, 0x7513884d, 0x5d099127, 0x569c1308, 0x84302057, 0xab7a461a, 0x3c2f8030
  .long 0x770da29, 0x3151b2c, 0x7553e589, 0xea4303cb, 0x35f2b732, 0xd3f22e9, 0xe9f1c98c, 0xfefd1950
  .long 0x855e189, 0x89672934, 0xb4c58979, 0x1d82f5f7, 0x9c5980eb, 0x9cdf88da, 0xd1918436, 0xd7ed704e
  .long 0xc88badd0, 0x93e34620, 0x49a3aa9d, 0xb6a572ca, 0x11bd0bd4, 0x1e50023b, 0x81697b13, 0x7510358b
  .long 0x2e9955f1, 0xb3f43dd8, 0xb76e5bb8, 0x8a63c491, 0x382417c0, 0xce17a6a4, 0x5c2caf2c, 0x56ab91bf
  .long 0x649a691a, 0x5412d2cd, 0x1614031a, 0xc27b02fa, 0xc7b524cc, 0xca1ffdda, 0x70801ac, 0x5b8e6b6c
  .long 0x9bc62b71, 0xc806c28, 0x3e4c41aa, 0xb21bfdac, 0xac179c3c, 0x6691d281, 0x476d2a7b, 0x442f699b
  .long 0x8c1aa7c7, 0x60e976d7, 0x5ce6a75a, 0x930329a6, 0xeea37068, 0x5f3310e5, 0x673463bc, 0x46020628
  .long 0xa3a41bda, 0xff5be529, 0x8fb5eeb8, 0x18ee36c0, 0xffc63bfc, 0xe17de76d, 0xfb476d1c, 0x6a457bf5
  .long 0x9a362c22, 0xd6843e79, 0xc19b6cb0, 0xc5c93ca4, 0x76f962fa, 0x8b0b06de, 0xa6bc7031, 0x849f14bc
  .long 0x2f117c46, 0x9b85dda9, 0x544109de, 0xcb25ab8e, 0xacc3940f, 0xd36d7cb4, 0x4d774425, 0x8775a96e
  .long 0xe6420293, 0x6d15911f, 0xb4858314, 0x4f0b5a76, 0xed8dc85a, 0xbd624329, 0xaa635961, 0xef0da073
  .long 0x9a249fb8, 0xb67ce828, 0xc8babc6, 0x2b6095a7, 0x1c6e7dc5, 0x68e864c8, 0x582631f9, 0x737373dd
  .long 0xc8cd670, 0x846283fd, 0x46be6beb, 0x33fd18b1, 0x669548c4, 0x939ad7b9, 0x3f8bbe06, 0x11a349a8
  .long 0x3f048faf, 0xd323834e, 0x22b2bbd8, 0x158dfe00, 0xe5c6aa79, 0x9982bab0, 0xb3571ef8, 0x6c3324b3
  .long 0x456a682d, 0x6757f634, 0xf4a04b60, 0xd5fafb1c, 0x167e0b2d, 0xf73acd29, 0x3af1ad1e, 0xb4fc16fd
  .long 0x3c47aa9a, 0x6d6a2730, 0x634ca27, 0xe39a7552, 0x380c52fc, 0xc3363691, 0x2f981bbf, 0xc6a6ef21
  .long 0x6593bae3, 0x90f3112, 0x6caaa1e0, 0x9248d61b, 0xfa132e38, 0xe31bc097, 0x87913ee7, 0x2dab9a01
  .long 0xf0662396, 0x31475755, 0xa74e8396, 0x8939d9a6, 0x56cf90d5, 0xd092f5e9, 0x4ded97dc, 0xa8bbbe0b
  .long 0x73093bd7, 0xf82b72d6, 0x2c087295, 0x72d4f9c0, 0x89b8a8dd, 0x95c795be, 0x1d421781, 0xda7b2747
  .long 0xb89d0269, 0xd7a8d4b7, 0x483f00b7, 0xceabb1e8, 0x3b75e62f, 0xf17f884e, 0x64ba0b13, 0x9d365666
  .long 0xa227eb25, 0x4f5519cf, 0x5ca6de01, 0xd6f11430, 0x4dcefbaa, 0x3bdd87e0, 0xb11bea13, 0xb8d2ae8c
  .long 0xeb8811e5, 0x6e13a51c, 0xab330289, 0xf63aa68f, 0x84f1cbc4, 0x379528f3, 0x43e48846, 0xb3904798
  .long 0x7157ef89, 0x8f9e4e9b, 0xdca792ab, 0x5cfdf85, 0x1aacd0b9, 0x6aa55ac9, 0xf806cef0, 0xe962e8e7
  .long 0x971d21c4, 0x2891f5ef, 0xcb89925, 0xa2fa0778, 0xb180e71f, 0x34a16b9c, 0x7f2dd7fb, 0x93d95d89
  .long 0x44ec0827, 0x8eb89b, 0x3585cc8f, 0xcdacdd09, 0x3717a585, 0x243146a3, 0x1aab9d6f, 0x70db6e50
  .long 0xe3dbb161, 0xf5bdf290, 0xd69a20d1, 0x1b1364f1, 0x5595b7f2, 0x8a4ae6b2, 0x7fab50ba, 0x235e185c
  .long 0x10f0960a, 0xeee4fa4, 0x2eaf32c3, 0xf76689b2, 0x3fa1f216, 0x4c8e4d59, 0x2f186e1c, 0x7c6a5f04
  .long 0x12453971, 0xa3fd412, 0xdae4c480, 0x8095d3bc, 0x574f1f19, 0x90b80bbc, 0x8dc42aee, 0x53196b0a
  .long 0x65919c9, 0xcf738336, 0x80eb922d, 0xa72d246b, 0x176e6da4, 0x4897c2d8, 0x1c39870c, 0x90391d03
  .long 0xf65eed83, 0x225865ad, 0x1ea887e3, 0x5362b16f, 0x900a42f9, 0x25780888, 0x103af28c, 0x4bdef4b
  .long 0xfbd8c87c, 0x5f71210e, 0xe157ada4, 0x234bf119, 0xf4f3fd1a, 0x9ef10455, 0x57e299a5, 0xc0ab47e1
  .long 0x3c58d179, 0xc0109c7c, 0xce5ee3f, 0xb1e096d3, 0x228024e3, 0x6d3d5ef8, 0xf9cd10c5, 0xf115da6c
  .long 0x4bc4add2, 0x97a4c77a, 0xadc26f0a, 0x8fd46bbc, 0x8252ed19, 0xe434211f, 0x568b8083, 0x2865bdc8
  .long 0x76cf7ebb, 0x2b72580, 0x571a506e, 0x697988e7, 0x650bc694, 0xe8a51358, 0xc59af747, 0xc55bbd95
  .long 0x3950742b, 0xef920d55, 0x6c7efd7a, 0x205d91fc, 0xa79e7a4c, 0x3700a559, 0x1ae8b02f, 0xd9f335f5
  .long 0x4efdb759, 0x27eadf79, 0xfbe9b357, 0xc0e23820, 0x53cef7a8, 0xb8b51c8f, 0xc785a69e, 0x4fb752f4
  .long 0x9a390394, 0x71f5444f, 0xc55b396d, 0x4b3b07ce, 0x223d99ff, 0xd0c96ee1, 0xb7615822, 0xd52e91c6
  .long 0x3d6d7ce1, 0x10e8fbf6, 0x265e17f3, 0x13615753, 0x87fbc4a2, 0xc05420a3, 0x8fbd1c72, 0xd82d6e3c
  .long 0x6c54c83c, 0xf49a2dd2, 0xe50a83c8, 0x789912b7, 0x766f13cc, 0x966d39fe, 0x3fffcebc, 0x718b537e
  .long 0x8bedbaae, 0x47fc207d, 0x803b3c2f, 0xf9725718, 0xa73775b8, 0x8801dcf1, 0x64d1c1e, 0x9494869c
  .long 0x6bdbd699, 0xfcc5672e, 0x9515cadf, 0x7e120ca6, 0x1f147305, 0x4c889d6b, 0x38e96e60, 0x1f417aef
  .long 0x6b6d8d95, 0x68761843, 0xcb5a2d9a, 0x5b5f5709, 0xd3eb2183, 0xa56dc9d1, 0x1cb2ded9, 0x50739642
  .long 0xd53cc04d, 0xef04c8fe, 0x2677e491, 0xa88ceb70, 0xfec0eab6, 0xa4d37d83, 0xfc4f1dd1, 0x1d7cf867
  .long 0x81538570, 0x23d2ef3d, 0xb4289310, 0x30a48295, 0x5dc2398e, 0x51ffb00f, 0xe9c16f28, 0xc4d0cac
  .long 0xc7e6f62b, 0xeea482fc, 0xc1729dc6, 0xbeb61036, 0x8ce1eb51, 0x28b46b68, 0xe349446f, 0x806dbb17
  .long 0xf7dd69c8, 0x6f9d37c4, 0x3fc6a4d8, 0x603c8416, 0xe5b963f0, 0xcbcdb004, 0xb733f645, 0xf14deed9
  .long 0xbeb5f425, 0xf5cdc288, 0x2f1fe94e, 0x1a571057, 0xf6829469, 0x45f36864, 0x48dcd9f8, 0x49625f8b
  .long 0x9353226f, 0xd9920a51, 0xd8b17fc2, 0xd1b6ffdf, 0xca888f65, 0x257c2ea0, 0xe14b672d, 0x5758fbb1
  .long 0x4bbfb1f1, 0x3baa84fa, 0x57c2485, 0xa74ff53c, 0x49d9e06b, 0xb6bf2384, 0xa666dc55, 0xa1e6c693
  .long 0x81bc3199, 0xe53b249d, 0xcea13fd1, 0x6803d581, 0xd22a54fc, 0x42d93e4c, 0xc9c67ae4, 0x4b02b346
  .long 0xcde6f0e7, 0x5e395717, 0xf3a0a2c1, 0x1cd15d5d, 0xc0c6b30a, 0xfc746e72, 0x4f50d88b, 0x682a0602
  .long 0x850477b, 0x993e4f9f, 0x5607d64d, 0xa73fadae, 0xf6561480, 0xc13959af, 0x8a225d0a, 0xcc0d82d4
  .long 0xf3bd8fb2, 0xeaa4666f, 0x9e57c897, 0xd5cecf3b, 0x2fd72a96, 0x88c54203, 0x7cd092fc, 0x9c10407e
  .long 0x578ed304, 0x7b51abdd, 0x35c517a6, 0xa86c4f78, 0x9428766a, 0xe5c476e8, 0xa39aeb03, 0xa2658b2d
  .long 0x1ebaaa7b, 0x977ce06b, 0xce28e2c7, 0xce0adbde, 0x4024acac, 0x3b9615c7, 0xfac0fa68, 0x6857266e
  .long 0xa5b78340, 0x460d0347, 0x35805e82, 0x92a79e83, 0x685c7bbf, 0xbc1e5067, 0xd6546657, 0x6d661047
  .long 0xcdcc4000, 0x49751f72, 0xa99b5c6b, 0x91dc4c31, 0xb66db5d5, 0xa2d93a82, 0x74b9b617, 0xa98aac7e
  .long 0xbb6ff8df, 0x5a6a4981, 0xae58eaa1, 0x25293204, 0x6f0ccdd3, 0x652135dd, 0x84a24d90, 0x31474b06
  .long 0x94, 0x13e, 0x2a, 0x120, 0x11d, 0x182, 0x14a, 0xb
  .long 0x166, 0x178, 0xd, 0x1a3, 0x64, 0x131, 0x26, 0x1d9
  .long 0x15c, 0x5a, 0x1ba, 0x160, 0x10a, 0x1d5, 0x6c, 0xfe
  .long 0x68, 0x106, 0x13, 0x111, 0x1db, 0xeb, 0x124, 0x9d
  .long 0x973d7316, 0x8f8d8912, 0xd01771de, 0xa6b77807, 0x4a28d06c, 0x6f3e2244, 0xf870cb80, 0xa0b23d0c
  .long 0x45f72f98, 0x60f0dfd5, 0xf9b3a804, 0x1c591986, 0xc747633, 0x64e48a6a, 0x9cd3920, 0x2e548781
  .long 0x7692295b, 0x983fe838, 0x627d50e7, 0x8efc1231, 0xb1e69ab2, 0xe731730, 0xc2290a19, 0x452d98ce
  .long 0xe2ebf2ad, 0x8c0e6659, 0x6031c318, 0x5a283afe, 0x15f05519, 0xfa217765, 0xa25d6fda, 0xf0268ccd
  .long 0x1053dea2, 0x9a6b7d6, 0x60f90b16, 0xcf5068ea, 0xdd1952e8, 0xc80fd38f, 0xf10a9b8d, 0x4710e7a2
  .long 0x4db90d5f, 0x3161f3a7, 0x2e0ae060, 0xc53ad5a4, 0xde03ed2c, 0xf0be2e37, 0xe8967da5, 0xea559a81
  .long 0x8f08813, 0x7092d216, 0x7262071b, 0xbf05992f, 0x97a7c5c6, 0x18444168, 0x1578ff18, 0x6ebd091a
  .long 0x42e6752a, 0x2abede51, 0xea1cbbd4, 0xfcaba579, 0xd7a13d69, 0x7eee3b52, 0x485c0617, 0xd759c4c4
  .long 0xd7c8e276, 0x7a099c66, 0xbc21e3a1, 0x9c4a967c, 0x2151a802, 0xb73542ce, 0xf5e4c1b2, 0xa5effb74
  .long 0x6724fe02, 0xb6e2d6b4, 0x5b9f8fbc, 0x4879f63b, 0x39954f0a, 0x21c828a1, 0x11721140, 0x579070b9
  .long 0x28c8fd6a, 0xd0ae80fa, 0xb4b3f864, 0x533af223, 0x19ae123b, 0xe575948b, 0xc929bdb2, 0xbb316fb7
  .long 0x9028945b, 0x3ace2e3, 0xf684ab35, 0xeb896fee, 0x217fbccc, 0x22a11396, 0x90a27c26, 0xf76cd5e4
  .long 0x8c2a4954, 0x75b61b31, 0xb3106ac5, 0x7d80e17c, 0x25e8904e, 0xfe2ec488, 0x3facb71f, 0xbb4636a3
  .long 0xa812d672, 0x363ed997, 0xc2d91684, 0xcf17743f, 0xcc0418c5, 0x4d235ba1, 0x2781dde8, 0x6736693e
  .long 0x5c818ead, 0xf141baf2, 0x4f5558d1, 0x7e3ba8a, 0x7ee80eb3, 0x2c2c4449, 0x68ce3267, 0x6549a8df
  .long 0x5b19c621, 0xb9d79db6, 0x3ffdd76b, 0xd707914d, 0xf9bf4e9a, 0x94e45bff, 0x3bd8406d, 0x592d6019
  .long 0xc5000396, 0xabc75a51, 0xfc3d171, 0x2cd7ac31, 0xecfba350, 0x88a52132, 0xb9a5dcf9, 0x5676d852
  .long 0x87ac2dc1, 0xd9808909, 0xa2f5cdf3, 0xf6d947f9, 0x4085d144, 0x93c065ae, 0x8634bf4e, 0x92b89e91
  .long 0x42e6500a, 0x2025adbe, 0xcab8b78f, 0x91bba0f6, 0x6e5c5293, 0x9b8382f2, 0xf5ba07cc, 0x64cf087f
  .long 0x65419600, 0xbc6d1426, 0x51d98e75, 0x825ebc87, 0x8db57e31, 0x694f465f, 0x710c5abc, 0x7d46c00f
  .long 0x86fef5df, 0x54de4eb4, 0x346165a9, 0x50872fbc, 0x2e4a3427, 0xf1fd65fa, 0xe5d4ef51, 0xc190462
  .long 0x611059d5, 0xad14efca, 0xf00ba664, 0xa8cfa15, 0xcb7d5b30, 0x4a8eed58, 0xa2a2d1ac, 0xe99f773f
  .long 0x6400c600, 0xfa034924, 0xba03f8c0, 0xfce874af, 0xa046fdd2, 0xfd0f2af4, 0xa635d0d1, 0x7af73414
  .long 0x9f40303e, 0xbbe9235a, 0xc398f1b6, 0x4c92691, 0x41aef012, 0xf9a45eff, 0x70e199a9, 0x9bd4132
  .long 0xb700449d, 0x775be856, 0x1ec16eec, 0xf591d27a, 0x4e023805, 0x29c218f1, 0x45b4f4b3, 0x7812d87e
  .long 0x4ad6a38e, 0x14390789, 0x6d12611d, 0x920932, 0x30dd8f06, 0xe4270816, 0x4f40a9f7, 0x34c14f47
  .long 0x267881a1, 0xe3af9fd1, 0x62840a4a, 0xa815b45c, 0x7cf42024, 0x194f9b84, 0x59abdc, 0x8ec44cbf
  .long 0x86f2940f, 0x4a92315b, 0xa70fd805, 0x361daf80, 0xa6e0c0ea, 0x79f5386c, 0xdf2bdca5, 0x8022309f
  .long 0x1a3012d1, 0x155cb100, 0xe01b8639, 0x922ba1f8, 0x4f59d06e, 0x96165f3c, 0x2efc304, 0x2ff555a2
  .long 0xdb0c0303, 0xb4648c79, 0x96207bfd, 0x3a0da0c1, 0x921b618, 0x95fd649d, 0x4fe0e705, 0x48265596
  .long 0xd3180f16, 0x69731b0c, 0xe7957a3c, 0x760e153c, 0x64f40b44, 0x4f19f670, 0xf7ff4b9e, 0xd533086
  .long 0x29d836aa, 0xf804327a, 0xbffb3d27, 0x534c429a, 0x588d426f, 0xcb2c8d76, 0x6edb0812, 0x5cf18a55
  .long 0xdf448e63, 0x90466255, 0x8ce34b03, 0x1f854587, 0xf56e99a1, 0x10a95b74, 0xb0360bff, 0xce5cd5e6
  .long 0xda5908eb, 0xd9a0e316, 0x6182b886, 0x2f537e8b, 0x6f79cd5a, 0x7b3d7c23, 0x12356e4b, 0xa0bea86a
  .long 0x6627e4ff, 0xba018527, 0xd1604b65, 0xef2c30c1, 0x79ea8347, 0x1b42d7d6, 0xffaedc53, 0x56bd9b88
  .long 0x7349d739, 0xdff32974, 0x6632247b, 0xb0baa476, 0xa3b92ade, 0x79fb072f, 0xa47d12, 0x6a20db07
  .long 0x3ef85002, 0x5723ee32, 0x243581b, 0x7752eb75, 0xfcb68d02, 0x740a5cc0, 0xa20d5ec5, 0x26fb2ae8
  .long 0x9983d242, 0x7c6bdd86, 0xdce7dec6, 0x24738f2d, 0xae7c3781, 0xef9396f3, 0x7150b590, 0xb88e8e8f
  .long 0x85a613f2, 0xeb9fb135, 0xa3403965, 0x3573b990, 0xcfc2357e, 0xb40550fb, 0x8c5ec6d4, 0xf7939d2f
  .long 0x590594c7, 0xd8d28aee, 0x2d781bc9, 0x136f9679, 0xee298a09, 0x2fb2629, 0x485aa305, 0x59f7d12e
  .long 0xfef54a43, 0x835593d5, 0x10d3ce20, 0x7c7c7b20, 0xb3a550f5, 0x56d7bb1c, 0xc9827b48, 0x13f51e56
  .long 0x83bc3d32, 0xae127454, 0xf5012e67, 0x48342a4c, 0x3b494a5d, 0x1c0272f5, 0xd735f03a, 0x52e01347
  .long 0x2327836d, 0x34d8edd4, 0x5e39c778, 0x9fb99bc4, 0x89fc6368, 0x50e13e70, 0x7f3a3ea8, 0xd80166a4
  .long 0x721e06bb, 0xaf31184a, 0x2d1c6f1d, 0xe60d308f, 0x5e783351, 0xe1575dce, 0x368ff805, 0x4b71fa9e
  .long 0xb0d66d9f, 0xd8e7e2d5, 0x33427d4f, 0x9ffe3ad3, 0xdbcaa86b, 0xc5ae507a, 0x529dc4a9, 0xe16b3b7
  .long 0x19c049d6, 0xb46efd1, 0xd54c8c81, 0x78d4522, 0x9b52b381, 0x8f270452, 0xfe045f38, 0xe191fbf4
  .long 0xc3fa6499, 0xda3482b2, 0x3cc37da2, 0x9dfd9a0b, 0xbf9a8a8c, 0x2cb6441f, 0x6581d503, 0xe45854aa
  .long 0x3ca3ccce, 0xe0eb783c, 0x903d8d98, 0xcb21286b, 0x95531e36, 0xff398ea0, 0x44e07211, 0xa49dd34c
  .long 0x7db9571f, 0xfd7eb5b0, 0xf942ee9f, 0xb6106df4, 0x4bbcbe8c, 0xf11eacd6, 0x87aad17c, 0x9c0e6d30
  .long 0x2a859f90, 0x8c3a7b0, 0x8d0401bf, 0x2eeda057, 0xc35c1076, 0x98d6cd44, 0x54774358, 0xe6d08bff
  .long 0xa7a42a3a, 0x96dfe08b, 0xeb510cb6, 0xf2662742, 0xdd97998f, 0x26ea0675, 0x70a2c819, 0x184c7cc4
  .long 0x9c027794, 0x33b74237, 0x7fa221e2, 0x1779ed0d, 0x852d319f, 0x464c02a8, 0xe0129a53, 0x5ff4b04d
  .long 0x25e3dfd9, 0x40f7489, 0x46e8108b, 0xf59a25f6, 0xf78288, 0xb6d83fd0, 0x4fad4a3a, 0x86fdd062
  .long 0xcbd6a326, 0xc14e22fb, 0x28de6f2f, 0x7d15b1c2, 0x168689c2, 0x4bc094a9, 0x8303fc18, 0x230e5e7b
  .long 0xf7f6ee18, 0x24083bea, 0xc13faca1, 0xf6450dcb, 0xd18e5561, 0xed337bbd, 0x2d1a07ce, 0xc646fe74
  .long 0xb309d33a, 0xedbce859, 0x35a84971, 0xbbc034ec, 0xd4a60cf3, 0x92d1f1e3, 0x343d4f21, 0xf79cc0d5
  .long 0x96218923, 0xf7056ae, 0x37054e81, 0xf893267b, 0xc7f3423b, 0x37541419, 0xf9954e75, 0x63f222ba
  .long 0x31dadfd2, 0x69af3530, 0x374f52a5, 0xadd4e556, 0x9be0791, 0x7c8ba252, 0xfc7b0dcb, 0xf2d1fcdc
  .long 0x3a71e124, 0xc7a37f50, 0x637910ad, 0xc7cffc75, 0x74e17fb7, 0xa4717f9d, 0xc894b81c, 0x656b05aa
  .long 0x5bc75b1b, 0xc214ffa9, 0xc4df9e2b, 0x5f34236c, 0x40d2c837, 0x73ff74f2, 0x724334bd, 0x53189116
  .long 0x26f92173, 0x66e549ab, 0x18992891, 0xfd2f17ee, 0xabf3b5a9, 0xa8acd3a9, 0x9dd1f54e, 0xcb0691d1
  .long 0x3967050d, 0x8e6575f6, 0xd24e4f41, 0x61d210bf, 0xbb0afb13, 0x91f1360d, 0x5e143858, 0xb0438ef3
  .long 0xf461b861, 0x41dcedbc, 0x9376746d, 0x233bef86, 0xde06b777, 0x7e52ee10, 0xc68c1b0e, 0xede25091
  .long 0x9eadf7e9, 0x118f98ed, 0x7224fe7b, 0x66ae5dee, 0x71fc230d, 0xa564013, 0xa1f70439, 0xca11ed05
  .long 0x1bf, 0x50, 0x1d1, 0x1f1, 0x33, 0x188, 0x11, 0x1f7
  .long 0x36, 0x126, 0x55, 0x145, 0xc0, 0x1a4, 0x86, 0x1c2
  .long 0x112, 0xe5, 0x88, 0x56, 0x10d, 0x1dd, 0x48, 0x1fc
  .long 0xee, 0xa7, 0x173, 0x23, 0x108, 0x1df, 0x1a, 0x1a2
  .long 0x71282951, 0x64603927, 0xc1cbf2f5, 0x70b65dba, 0xcdaefbb2, 0xaa086628, 0x640d89db, 0xee1a572e
  .long 0x6c49454c, 0xbe62c9b4, 0xb92a0ede, 0x79f9eb99, 0x393fa369, 0xf4041ec9, 0xa34cd12b, 0x50c006dd
  .long 0xc7df986, 0x70af139e, 0x9598a97a, 0xf2976f7c, 0x3bcdfda, 0xa3e1deb9, 0xcf23b99c, 0x49cb918e
  .long 0x7faad1f3, 0x798145c9, 0xb83992a6, 0xfc55c844, 0x81672677, 0x6dc0a795, 0xa824fd93, 0x7f8d82c2
  .long 0x6f69a09, 0xac58aa87, 0xe87a4ea1, 0xff13b74f, 0x70d202f3, 0x60093c26, 0xd0d9402f, 0x64ef833e
  .long 0x78f2cdad, 0x9baf64a6, 0x68aa039e, 0x74543cbb, 0xad4f0b58, 0x84b23e03, 0xcf057e3c, 0x752be0b9
  .long 0x2c4e9d7b, 0xb3a665e, 0x54c0cf20, 0xa25f92f3, 0xe4201a7d, 0x892cc325, 0x860f7dfe, 0x8785935
  .long 0xeb8f059b, 0xd92b8674, 0xc1393aa2, 0x9e47a24b, 0x7f43f45a, 0x59238214, 0xede58eeb, 0x62244b21
  .long 0x7b9f6b8a, 0x1f4b7bc0, 0x5c6ade79, 0x394b4a78, 0x5277f5da, 0x4eaa8937, 0x1414434e, 0x2e05a4b3
  .long 0x5d9cfd3, 0xee78d1b, 0x8df5c13b, 0x7c0cfed2, 0x43e3b3d1, 0x81c7c4e5, 0x10adad68, 0x391390cf
  .long 0x14f5a3fb, 0x59028564, 0xb9c078d1, 0x4578eb85, 0xfec2632f, 0x8402341b, 0x9018e3f5, 0xbe928b1f
  .long 0x56ca2359, 0x610742a2, 0x60c51fe2, 0x90639f49, 0x57e544a5, 0x970d5d, 0x856e8d66, 0x157fad65
  .long 0xb69db7da, 0x3831aa8e, 0x42d7222d, 0x4ee11337, 0x13d5800c, 0xcede5996, 0xb28e89dc, 0x24590bbe
  .long 0xa39a4874, 0x9380e8b4, 0x79d8204d, 0xd2816655, 0x52e2ea07, 0xbf70828d, 0x5d26034c, 0xe236b6f7
  .long 0x5ecbacf8, 0xf16b508a, 0xc55c8dc0, 0xe847ff4f, 0x43da9ca2, 0x94be9dc0, 0xec0ad7a8, 0x6255af2c
  .long 0x56f305ef, 0x1d29b58f, 0xf047c67e, 0xc034c96f, 0xa2c9c7bb, 0xf60f4e8a, 0xf8f649c1, 0xead3df37
  .long 0x671ebdaf, 0x41d359e2, 0x5de1b2c6, 0x370b13f9, 0x5b9f328e, 0x5b5bfd1e, 0x91ee5d01, 0xa9f40de6
  .long 0xe90a0b6e, 0x842fb364, 0xf79f3f94, 0x47866043, 0x65bfdbe8, 0xea611de4, 0xdb6ec1, 0xc7b302d
  .long 0xcf5f8297, 0x76848906, 0x159ac248, 0x376462b8, 0xedfafc3a, 0xadb438f3, 0xf67039a0, 0x306ee576
  .long 0xa1e27838, 0xc712d7d1, 0x4e220d23, 0x53765a86, 0x6d6b32a0, 0xb6144e0b, 0x78868e5d, 0x15116e4d
  .long 0xf4f0a903, 0x4929cec3, 0x143412eb, 0x10ec1aa0, 0xb0ee4a38, 0xf9c5b3b1, 0xf4b75838, 0x1347567e
  .long 0x80882c15, 0x7ef7e399, 0xccf45a6d, 0xa5857d2c, 0x8ebe0f63, 0xc9fe8b30, 0x8aa1302, 0x8617f858
  .long 0xa9d37c51, 0x535c44cd, 0xa6f76cb9, 0x343791c7, 0x90ca5cb1, 0xaf709c0f, 0xe477f26a, 0x43a1214d
  .long 0x60e86b37, 0xd3a1fdc9, 0x2a4e665b, 0xf54b1589, 0x2844f891, 0xd1006f37, 0xb50e9ce5, 0xc765ccae
  .long 0xbc2f068e, 0xadd5dfd, 0x8efbf8f2, 0x14f99898, 0x2fd37759, 0xbacd31c6, 0x2f871cae, 0x575f2c27
  .long 0x627dd015, 0x6422226e, 0x14e80bf1, 0x9ae2074e, 0x28e6efe0, 0x922d7f9f, 0x9c443906, 0xb8939d96
  .long 0xcc7b6ee6, 0xb2b05d4d, 0xfe6769d6, 0x64a5da36, 0x62f8bc49, 0x7dffa9e6, 0xe6872672, 0x9336c2cf
  .long 0x247a502, 0x156e022e, 0xe2577ac6, 0x360aabe1, 0xd2a176d0, 0x6534d356, 0xfbd21d44, 0x3829c92e
  .long 0xb2ac7ae, 0xe055d0d3, 0xcc373006, 0x8f0cba86, 0x15b8808b, 0x5699c5b7, 0xd5bc6bda, 0x40f786ad
  .long 0x50f0dc2b, 0x3f42a15e, 0xf1891651, 0xffd69b0d, 0xba926435, 0xa058ae2b, 0xfe2dbf20, 0x12af83a3
  .long 0xf4f78745, 0x4ffc3bb3, 0x46238e71, 0x57efb258, 0xc4b9d442, 0xf9acb077, 0xb8eb765c, 0x8d8bd3ef
  .long 0xaa1df73a, 0xd6c8a3fe, 0x10202199, 0x432dbb0, 0x69334420, 0xb3c2b80, 0x7285e4ed, 0x841f537e
  .long 0x63252e98, 0x827d4131, 0xe7bfae43, 0x12eef3e7, 0x210f6199, 0x2c9d860e, 0xc7ba7739, 0xd2cb720e
  .long 0x761b9cd7, 0x2184304c, 0x7e6928f2, 0xbce0f136, 0x246aea6f, 0x7ea7088b, 0x766e2500, 0x43b6a65e
  .long 0xde8a6fb3, 0x91e3c1bd, 0xe86baaa8, 0x78f48d88, 0xa65c33e3, 0x9df1ffca, 0x4fe639a7, 0xf90f8d19
  .long 0xdf159c78, 0xec446693, 0xbf7d2e8, 0x5073f3e5, 0x9b451c76, 0x75b5da22, 0xbaf9648c, 0xb1a1dd98
  .long 0x50312c9c, 0x97a5d8e1, 0x2899fc43, 0x68b96f95, 0xa932c611, 0x59fb4272, 0xba6f9cec, 0xe8933a32
  .long 0x41cf3a2f, 0x434949cd, 0x33a45a9a, 0xbc1528a8, 0xbd2d1f36, 0x77e7fd7, 0xa161ed89, 0x3bdf98ed
  .long 0x7f0a989b, 0x55e0a29d, 0xe2c65a9a, 0x5374a498, 0xd3c280ab, 0xb897109, 0xf8fb8919, 0x1b57e8e2
  .long 0xa7e2b894, 0x9c13ab29, 0x75d26886, 0x827ebd6f, 0x9df275, 0x3fffe3cf, 0x36ca46a, 0x40b09766
  .long 0xc201dce9, 0x80138b3f, 0xbd9beb44, 0x96bcd1be, 0xcad352c4, 0x6b315426, 0x1b80fd67, 0x928e07c
  .long 0x27d7b5cd, 0x18463459, 0x7091ca61, 0xb2a509d9, 0xac0ef2d9, 0x2ce9a252, 0xbba3a006, 0x44a0bbd3
  .long 0x1cc448c9, 0xab11d665, 0x629c1af1, 0x652a3a3d, 0xdff7b11, 0x2ab27fb7, 0xd29fa9f2, 0xb0bc9cac
  .long 0x4a71cb13, 0x79afc76d, 0x97f5060, 0xb3397317, 0xdaaf4be, 0x86c6b770, 0x3f9e16a, 0xeee8db0a
  .long 0xa37b048a, 0x853dcb53, 0xf463691, 0x17603b18, 0xb909be98, 0x51c2bf90, 0x39a07b5f, 0x1ae914f5
  .long 0xbc434ff5, 0xe479fbe7, 0xd5b40a54, 0x56c7dd27, 0x7881e39d, 0x96626f19, 0x7a84b0f1, 0xe605b982
  .long 0xbb32848a, 0x22c60899, 0x31303364, 0xf2bf7934, 0x10b20cb4, 0xcb42b198, 0xa59fb8eb, 0xf146ebce
  .long 0xe94f7641, 0x76fbbcd0, 0xc15d00a5, 0x7c796d93, 0x40ba2136, 0x28606a9, 0x435878dd, 0xc2ebbe24
  .long 0x5f354235, 0xbc7b5e4f, 0x406095ad, 0xb427c198, 0xa3319820, 0x272ec9fc, 0x34be60fe, 0x5aea0978
  .long 0xdea87f79, 0xf518893a, 0x927a69a7, 0x1f8a52e7, 0xff158fb3, 0x23ea4c08, 0xa3a3d5d6, 0x764c7b5f
  .long 0xc8d173ca, 0x39989765, 0x4fa95175, 0x2e17e865, 0x8dd02672, 0xa5b85d32, 0x1e809a84, 0x73e4ed54
  .long 0xcaecaa6d, 0x2001fc6e, 0x2ae98edf, 0xe818e912, 0x7224c52b, 0xcaaa63e8, 0x4c724eb3, 0xb91dde4e
  .long 0x28c33433, 0x8b0129d6, 0xe6e6949b, 0xcf40e1a1, 0xa52039a9, 0x90f9bf1d, 0x4f5014b8, 0x87348a2f
  .long 0x7e2b1267, 0x3458fe19, 0x9a49f26e, 0x29839872, 0x9caf19ec, 0x1da87320, 0x1327ef8e, 0xa8243185
  .long 0x7db2d867, 0xa4fe73e2, 0x78d722aa, 0x9304303c, 0x4fd413b5, 0x8bc029aa, 0x82c05ba5, 0x72574fac
  .long 0x2b416e1a, 0x3619eb04, 0x189050f6, 0x8d09bd4d, 0xf62f124a, 0x636b5297, 0x6a641d1a, 0x89243fd3
  .long 0xf6ac749e, 0xfe7d6ca4, 0x9973b854, 0x90b5412e, 0x28cea63e, 0xbd3f24d3, 0x3840cd64, 0xb8e322d
  .long 0x100db0e, 0xd8892de2, 0xe8301560, 0x3bb4810e, 0x669d9861, 0x6db2a43, 0x7502afc1, 0x9871e863
  .long 0xa0432c19, 0x4b7f18d3, 0x3e878308, 0xe5f21315, 0x8c982915, 0x6dbc886c, 0x9268b183, 0x51be4f35
  .long 0xa3ac5138, 0xc2d56483, 0xa79aa6af, 0xf858916f, 0xd0f9148c, 0x3835732, 0x8c6a22b7, 0xce8e5ac6
  .long 0x376a9844, 0xc9803ae5, 0xf947be5a, 0xd1c2c5ca, 0xfd4bc191, 0xa699a110, 0xb4ace1b7, 0x6e2b0988
  .long 0x9612b8dd, 0x9f68170d, 0xed4e019d, 0xc1e6cc2c, 0x5e9061fa, 0x8b3e58c7, 0x982aa199, 0xa6c080b1
  .long 0x7a8eb61b, 0x2bc73493, 0x2a809712, 0x2990637d, 0xd0529fd7, 0x29ec528b, 0x50ed30ca, 0xcdfcb4d6
  .long 0x39e4dd6d, 0x6945619f, 0x76ee32b3, 0x86d66ddd, 0xf72e1384, 0xfa2a3bda, 0x80192eb6, 0x89805734
  .long 0x26, 0x8, 0x14c, 0x5c, 0x106, 0xa8, 0x127, 0x70
  .long 0x1e6, 0xad, 0x1eb, 0x186, 0x5d, 0x115, 0x16d, 0x2f
  .long 0x175, 0xd2, 0x195, 0x12c, 0x1ea, 0xf, 0x14c, 0x1a0
  .long 0xd6, 0xa0, 0x17d, 0xd8, 0x146, 0x5f, 0x1ed, 0x17b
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
