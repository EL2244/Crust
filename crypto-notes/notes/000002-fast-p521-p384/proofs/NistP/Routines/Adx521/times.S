#include "fastp_asm.h"
FASTP_TEXT cut_text
  .p2align 4
Lu_times521planes:
  leaq 168(%rsp), %rsi
  leaq 7656(%rsp), %rdi
  movl $6, %ecx
Lu_times521planes_third:
  vmovdqu 5376(%rsi), %ymm0
  vmovdqu 5568(%rsi), %ymm1
  vmovdqu 5760(%rsi), %ymm2
  vmovdqu 5952(%rsi), %ymm3
  vmovdqu 3648(%rsi), %ymm4
  vmovdqu 3264(%rsi), %ymm5
  vmovdqu 3072(%rsi), %ymm6
  vmovdqu 3456(%rsi), %ymm7
  vpunpckhdq %ymm1, %ymm0, %ymm14
  vpunpckldq %ymm1, %ymm0, %ymm0
  vpunpckhdq %ymm3, %ymm2, %ymm1
  vpunpckldq %ymm3, %ymm2, %ymm2
  vpunpckhdq %ymm5, %ymm4, %ymm3
  vpunpckldq %ymm5, %ymm4, %ymm4
  vpunpckhdq %ymm7, %ymm6, %ymm5
  vpunpckldq %ymm7, %ymm6, %ymm6
  vpunpckhqdq %ymm2, %ymm0, %ymm7
  vpunpcklqdq %ymm2, %ymm0, %ymm0
  vpunpckhqdq %ymm1, %ymm14, %ymm2
  vpunpcklqdq %ymm1, %ymm14, %ymm14
  vpunpckhqdq %ymm6, %ymm4, %ymm1
  vpunpcklqdq %ymm6, %ymm4, %ymm4
  vpunpckhqdq %ymm5, %ymm3, %ymm6
  vpunpcklqdq %ymm5, %ymm3, %ymm3
  vperm2i128 $0x31, %ymm4, %ymm0, %ymm5
  vperm2i128 $0x20, %ymm4, %ymm0, %ymm0
  vperm2i128 $0x31, %ymm3, %ymm14, %ymm4
  vperm2i128 $0x20, %ymm3, %ymm14, %ymm14
  vperm2i128 $0x31, %ymm1, %ymm7, %ymm3
  vperm2i128 $0x20, %ymm1, %ymm7, %ymm7
  vperm2i128 $0x31, %ymm6, %ymm2, %ymm1
  vperm2i128 $0x20, %ymm6, %ymm2, %ymm2
  vmovdqu %ymm0, 0(%rdi)
  vmovdqu %ymm7, 32(%rdi)
  vmovdqu %ymm14, 64(%rdi)
  vmovdqu %ymm2, 96(%rdi)
  vmovdqu %ymm5, 128(%rdi)
  vmovdqu %ymm3, 160(%rdi)
  vmovdqu 1344(%rsi), %ymm0
  vmovdqu 960(%rsi), %ymm1
  vmovdqu 576(%rsi), %ymm2
  vmovdqu 192(%rsi), %ymm3
  vmovdqu 0(%rsi), %ymm4
  vmovdqu 384(%rsi), %ymm5
  vmovdqu 768(%rsi), %ymm6
  vmovdqu 1152(%rsi), %ymm7
  vpunpckhdq %ymm1, %ymm0, %ymm14
  vpunpckldq %ymm1, %ymm0, %ymm0
  vpunpckhdq %ymm3, %ymm2, %ymm1
  vpunpckldq %ymm3, %ymm2, %ymm2
  vpunpckhdq %ymm5, %ymm4, %ymm3
  vpunpckldq %ymm5, %ymm4, %ymm4
  vpunpckhdq %ymm7, %ymm6, %ymm5
  vpunpckldq %ymm7, %ymm6, %ymm6
  vpunpckhqdq %ymm2, %ymm0, %ymm7
  vpunpcklqdq %ymm2, %ymm0, %ymm0
  vpunpckhqdq %ymm1, %ymm14, %ymm2
  vpunpcklqdq %ymm1, %ymm14, %ymm14
  vpunpckhqdq %ymm6, %ymm4, %ymm1
  vpunpcklqdq %ymm6, %ymm4, %ymm4
  vpunpckhqdq %ymm5, %ymm3, %ymm6
  vpunpcklqdq %ymm5, %ymm3, %ymm3
  vperm2i128 $0x31, %ymm4, %ymm0, %ymm5
  vperm2i128 $0x20, %ymm4, %ymm0, %ymm0
  vperm2i128 $0x31, %ymm3, %ymm14, %ymm4
  vperm2i128 $0x20, %ymm3, %ymm14, %ymm14
  vperm2i128 $0x31, %ymm1, %ymm7, %ymm3
  vperm2i128 $0x20, %ymm1, %ymm7, %ymm7
  vperm2i128 $0x31, %ymm6, %ymm2, %ymm1
  vperm2i128 $0x20, %ymm6, %ymm2, %ymm2
  vmovdqu %ymm0, 192(%rdi)
  vmovdqu %ymm7, 224(%rdi)
  vmovdqu %ymm14, 256(%rdi)
  vmovdqu %ymm2, 288(%rdi)
  vmovdqu %ymm5, 320(%rdi)
  vmovdqu %ymm3, 352(%rdi)
  vmovdqu 4416(%rsi), %ymm0
  vmovdqu 4032(%rsi), %ymm1
  vmovdqu 3840(%rsi), %ymm2
  vmovdqu 4224(%rsi), %ymm3
  vmovdqu 2880(%rsi), %ymm4
  vmovdqu 2496(%rsi), %ymm5
  vmovdqu 2112(%rsi), %ymm6
  vmovdqu 1728(%rsi), %ymm7
  vpunpckhdq %ymm1, %ymm0, %ymm14
  vpunpckldq %ymm1, %ymm0, %ymm0
  vpunpckhdq %ymm3, %ymm2, %ymm1
  vpunpckldq %ymm3, %ymm2, %ymm2
  vpunpckhdq %ymm5, %ymm4, %ymm3
  vpunpckldq %ymm5, %ymm4, %ymm4
  vpunpckhdq %ymm7, %ymm6, %ymm5
  vpunpckldq %ymm7, %ymm6, %ymm6
  vpunpckhqdq %ymm2, %ymm0, %ymm7
  vpunpcklqdq %ymm2, %ymm0, %ymm0
  vpunpckhqdq %ymm1, %ymm14, %ymm2
  vpunpcklqdq %ymm1, %ymm14, %ymm14
  vpunpckhqdq %ymm6, %ymm4, %ymm1
  vpunpcklqdq %ymm6, %ymm4, %ymm4
  vpunpckhqdq %ymm5, %ymm3, %ymm6
  vpunpcklqdq %ymm5, %ymm3, %ymm3
  vperm2i128 $0x31, %ymm4, %ymm0, %ymm5
  vperm2i128 $0x20, %ymm4, %ymm0, %ymm0
  vperm2i128 $0x31, %ymm3, %ymm14, %ymm4
  vperm2i128 $0x20, %ymm3, %ymm14, %ymm14
  vperm2i128 $0x31, %ymm1, %ymm7, %ymm3
  vperm2i128 $0x20, %ymm1, %ymm7, %ymm7
  vperm2i128 $0x31, %ymm6, %ymm2, %ymm1
  vperm2i128 $0x20, %ymm6, %ymm2, %ymm2
  vmovdqu %ymm0, 384(%rdi)
  vmovdqu %ymm7, 416(%rdi)
  vmovdqu %ymm14, 448(%rdi)
  vmovdqu %ymm2, 480(%rdi)
  vmovdqu %ymm5, 512(%rdi)
  vmovdqu %ymm3, 544(%rdi)
  vmovdqu 1536(%rsi), %ymm0
  vmovdqu 1920(%rsi), %ymm1
  vmovdqu 2304(%rsi), %ymm2
  vmovdqu 2688(%rsi), %ymm3
  vmovdqu 5184(%rsi), %ymm4
  vmovdqu 4800(%rsi), %ymm5
  vmovdqu 4608(%rsi), %ymm6
  vmovdqu 4992(%rsi), %ymm7
  vpunpckhdq %ymm1, %ymm0, %ymm14
  vpunpckldq %ymm1, %ymm0, %ymm0
  vpunpckhdq %ymm3, %ymm2, %ymm1
  vpunpckldq %ymm3, %ymm2, %ymm2
  vpunpckhdq %ymm5, %ymm4, %ymm3
  vpunpckldq %ymm5, %ymm4, %ymm4
  vpunpckhdq %ymm7, %ymm6, %ymm5
  vpunpckldq %ymm7, %ymm6, %ymm6
  vpunpckhqdq %ymm2, %ymm0, %ymm7
  vpunpcklqdq %ymm2, %ymm0, %ymm0
  vpunpckhqdq %ymm1, %ymm14, %ymm2
  vpunpcklqdq %ymm1, %ymm14, %ymm14
  vpunpckhqdq %ymm6, %ymm4, %ymm1
  vpunpcklqdq %ymm6, %ymm4, %ymm4
  vpunpckhqdq %ymm5, %ymm3, %ymm6
  vpunpcklqdq %ymm5, %ymm3, %ymm3
  vperm2i128 $0x31, %ymm4, %ymm0, %ymm5
  vperm2i128 $0x20, %ymm4, %ymm0, %ymm0
  vperm2i128 $0x31, %ymm3, %ymm14, %ymm4
  vperm2i128 $0x20, %ymm3, %ymm14, %ymm14
  vperm2i128 $0x31, %ymm1, %ymm7, %ymm3
  vperm2i128 $0x20, %ymm1, %ymm7, %ymm7
  vperm2i128 $0x31, %ymm6, %ymm2, %ymm1
  vperm2i128 $0x20, %ymm6, %ymm2, %ymm2
  vmovdqu %ymm0, 576(%rdi)
  vmovdqu %ymm7, 608(%rdi)
  vmovdqu %ymm14, 640(%rdi)
  vmovdqu %ymm2, 672(%rdi)
  vmovdqu %ymm5, 704(%rdi)
  vmovdqu %ymm3, 736(%rdi)
  addq $32, %rsi
  addq $768, %rdi
  decl %ecx
  jne Lu_times521planes_third
  ret
  .p2align 4
Lu_times521eight:
  leaq (%rax,%rax,2), %rax
  vmovdqu 8(%rsp,%rax,2), %xmm0
  vpbroadcastq %xmm0, %ymm0
  vpsrlvq Lu_wide+48288(%rip), %ymm0, %ymm1
  vpsrlvq Lu_wide+48320(%rip), %ymm0, %ymm0
  vpsllq $32, %ymm0, %ymm0
  vpblendd $0xaa, %ymm0, %ymm1, %ymm13
  vpslld $26, %ymm13, %ymm0
  vpsrad $31, %ymm0, %ymm0
  vpcmpeqd %ymm1, %ymm1, %ymm1
  vpxor %ymm0, %ymm1, %ymm0
  vmovdqu %ymm0, 6312(%rsp)
  vpxor %ymm0, %ymm13, %ymm13
  vpslld $27, %ymm13, %ymm0
  vpsrld $30, %ymm0, %ymm0
  vpxor %xmm2, %xmm2, %xmm2
  vpcmpeqd %ymm2, %ymm0, %ymm8
  vpaddd %ymm1, %ymm0, %ymm0
  vpcmpeqd %ymm2, %ymm0, %ymm9
  vpaddd %ymm1, %ymm0, %ymm0
  vpcmpeqd %ymm2, %ymm0, %ymm10
  vpaddd %ymm1, %ymm0, %ymm0
  vpcmpeqd %ymm2, %ymm0, %ymm11
  vpaddd %ymm1, %ymm0, %ymm0
  leaq 7656(%rsp), %rsi
  leaq 168(%rsp), %rdi
  movl $6, %ecx
Lu_times521eight_third:
  vpermd 0(%rsi), %ymm13, %ymm0
  vpand %ymm8, %ymm0, %ymm0
  vpermd 192(%rsi), %ymm13, %ymm6
  vpand %ymm9, %ymm6, %ymm6
  vpor %ymm6, %ymm0, %ymm0
  vpermd 384(%rsi), %ymm13, %ymm6
  vpand %ymm10, %ymm6, %ymm6
  vpor %ymm6, %ymm0, %ymm0
  vpermd 576(%rsi), %ymm13, %ymm6
  vpand %ymm11, %ymm6, %ymm6
  vpor %ymm6, %ymm0, %ymm0
  vpermd 32(%rsi), %ymm13, %ymm1
  vpand %ymm8, %ymm1, %ymm1
  vpermd 224(%rsi), %ymm13, %ymm6
  vpand %ymm9, %ymm6, %ymm6
  vpor %ymm6, %ymm1, %ymm1
  vpermd 416(%rsi), %ymm13, %ymm6
  vpand %ymm10, %ymm6, %ymm6
  vpor %ymm6, %ymm1, %ymm1
  vpermd 608(%rsi), %ymm13, %ymm6
  vpand %ymm11, %ymm6, %ymm6
  vpor %ymm6, %ymm1, %ymm1
  vpermd 64(%rsi), %ymm13, %ymm2
  vpand %ymm8, %ymm2, %ymm2
  vpermd 256(%rsi), %ymm13, %ymm6
  vpand %ymm9, %ymm6, %ymm6
  vpor %ymm6, %ymm2, %ymm2
  vpermd 448(%rsi), %ymm13, %ymm6
  vpand %ymm10, %ymm6, %ymm6
  vpor %ymm6, %ymm2, %ymm2
  vpermd 640(%rsi), %ymm13, %ymm6
  vpand %ymm11, %ymm6, %ymm6
  vpor %ymm6, %ymm2, %ymm2
  vpermd 96(%rsi), %ymm13, %ymm3
  vpand %ymm8, %ymm3, %ymm3
  vpermd 288(%rsi), %ymm13, %ymm6
  vpand %ymm9, %ymm6, %ymm6
  vpor %ymm6, %ymm3, %ymm3
  vpermd 480(%rsi), %ymm13, %ymm6
  vpand %ymm10, %ymm6, %ymm6
  vpor %ymm6, %ymm3, %ymm3
  vpermd 672(%rsi), %ymm13, %ymm6
  vpand %ymm11, %ymm6, %ymm6
  vpor %ymm6, %ymm3, %ymm3
  vpermd 128(%rsi), %ymm13, %ymm4
  vpand %ymm8, %ymm4, %ymm4
  vpermd 320(%rsi), %ymm13, %ymm6
  vpand %ymm9, %ymm6, %ymm6
  vpor %ymm6, %ymm4, %ymm4
  vpermd 512(%rsi), %ymm13, %ymm6
  vpand %ymm10, %ymm6, %ymm6
  vpor %ymm6, %ymm4, %ymm4
  vpermd 704(%rsi), %ymm13, %ymm6
  vpand %ymm11, %ymm6, %ymm6
  vpor %ymm6, %ymm4, %ymm4
  vpermd 160(%rsi), %ymm13, %ymm5
  vpand %ymm8, %ymm5, %ymm5
  vpermd 352(%rsi), %ymm13, %ymm6
  vpand %ymm9, %ymm6, %ymm6
  vpor %ymm6, %ymm5, %ymm5
  vpermd 544(%rsi), %ymm13, %ymm6
  vpand %ymm10, %ymm6, %ymm6
  vpor %ymm6, %ymm5, %ymm5
  vpermd 736(%rsi), %ymm13, %ymm6
  vpand %ymm11, %ymm6, %ymm6
  vpor %ymm6, %ymm5, %ymm5
  vpunpckhdq %ymm1, %ymm0, %ymm14
  vpunpckldq %ymm1, %ymm0, %ymm0
  vpunpckhdq %ymm3, %ymm2, %ymm1
  vpunpckldq %ymm3, %ymm2, %ymm2
  vpunpckhdq %ymm5, %ymm4, %ymm3
  vpunpckldq %ymm5, %ymm4, %ymm4
  vpunpckhdq %ymm7, %ymm6, %ymm5
  vpunpckldq %ymm7, %ymm6, %ymm6
  vpunpckhqdq %ymm2, %ymm0, %ymm7
  vpunpcklqdq %ymm2, %ymm0, %ymm0
  vpunpckhqdq %ymm1, %ymm14, %ymm2
  vpunpcklqdq %ymm1, %ymm14, %ymm14
  vpunpckhqdq %ymm6, %ymm4, %ymm1
  vpunpcklqdq %ymm6, %ymm4, %ymm4
  vpunpckhqdq %ymm5, %ymm3, %ymm6
  vpunpcklqdq %ymm5, %ymm3, %ymm3
  vperm2i128 $0x31, %ymm4, %ymm0, %ymm5
  vperm2i128 $0x20, %ymm4, %ymm0, %ymm0
  vperm2i128 $0x31, %ymm3, %ymm14, %ymm4
  vperm2i128 $0x20, %ymm3, %ymm14, %ymm14
  vperm2i128 $0x31, %ymm1, %ymm7, %ymm3
  vperm2i128 $0x20, %ymm1, %ymm7, %ymm7
  vperm2i128 $0x31, %ymm6, %ymm2, %ymm1
  vperm2i128 $0x20, %ymm6, %ymm2, %ymm2
  vmovdqu %ymm0, 0(%rdi)
  vmovdqu %ymm7, 192(%rdi)
  vmovdqu %ymm14, 384(%rdi)
  vmovdqu %ymm2, 576(%rdi)
  vmovdqu %ymm5, 768(%rdi)
  vmovdqu %ymm3, 960(%rdi)
  vmovdqu %ymm4, 1152(%rdi)
  vmovdqu %ymm1, 1344(%rdi)
  addq $768, %rsi
  addq $32, %rdi
  decl %ecx
  jne Lu_times521eight_third
  vmovdqu Lu_constants+1056(%rip), %ymm15
  vmovdqu Lu_wide+48352(%rip), %ymm12
  vmovdqu Lu_wide+48384(%rip), %ymm14
  ret
  .p2align 4
Lu_times521entry:
  movl %r15d, %eax
  andl $7, %eax
  vpbroadcastd 6312(%rsp,%rax,4), %ymm11
  imulq $192, %rax, %rax
  vmovdqu 264(%rsp,%rax,1), %ymm0
  vmovdqu 296(%rsp,%rax,1), %ymm1
  vmovdqu 328(%rsp,%rax,1), %ymm2
  vmovdqu 168(%rsp,%rax,1), %ymm3
  vmovdqu 200(%rsp,%rax,1), %ymm4
  vmovdqu 232(%rsp,%rax,1), %ymm5
  vmovdqu %ymm3, 12840(%rsp)
  vmovdqu %ymm4, 12872(%rsp)
  vmovdqu %ymm5, 12904(%rsp)
  call Lu_times521signed
  vmovdqu %ymm0, 12936(%rsp)
  vmovdqu %ymm1, 12968(%rsp)
  vmovdqu %ymm2, 13000(%rsp)
  ret
  .p2align 4
Lu_times521signed:
  vpxor %ymm11, %ymm0, %ymm0
  vpsubq %ymm11, %ymm0, %ymm0
  vpand Lu_wide+48416(%rip), %ymm11, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpxor %ymm11, %ymm1, %ymm1
  vpsubq %ymm11, %ymm1, %ymm1
  vpand Lu_wide+48448(%rip), %ymm11, %ymm3
  vpaddq %ymm3, %ymm1, %ymm1
  vpxor %ymm11, %ymm2, %ymm2
  vpsubq %ymm11, %ymm2, %ymm2
  vpand Lu_wide+48448(%rip), %ymm11, %ymm3
  vpaddq %ymm3, %ymm2, %ymm2
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  ret
  .p2align 4
Lfastp521_times_adx:
  endbr64
  subq $48, %rsp
  movq %r15, 0(%rsp)
  movq %r14, 8(%rsp)
  movq %r13, 16(%rsp)
  movq %r12, 24(%rsp)
  movq %rbp, 32(%rsp)
  movq %rbx, 40(%rsp)
  movq %rsp, %r14
  subq $24640, %rsp
  andq $-32, %rsp
  movq %r14, 144(%rsp)
  vpxor %xmm0, %xmm0, %xmm0
  leaq 13792(%rsp), %rax
  leaq 24640(%rsp), %rcx
Lfastp521_times_adx_clear:
  vmovdqu %ymm0, (%rax)
  addq $32, %rax
  cmpq %rcx, %rax
  jne Lfastp521_times_adx_clear
  movq %rdi, 128(%rsp)
Lfastp521_times_adx_digits:
  movq $0xbb6fb71e91386409, %rax
  movq $0x3bb5c9b8899c47ae, %rcx
  movq $0x7fcc0148f709a5d0, %rbx
  movq $0x51868783bf2f966b, %rbp
  movq $0xfffffffffffffffa, %r8
  movq $0xffffffffffffffff, %r9
  movq $0xffffffffffffffff, %r10
  movq $0xffffffffffffffff, %r11
  movq $0x1ff, %r12
  subq 0(%rsi), %rax
  sbbq 8(%rsi), %rcx
  sbbq 16(%rsi), %rbx
  sbbq 24(%rsi), %rbp
  sbbq 32(%rsi), %r8
  sbbq 40(%rsi), %r9
  sbbq 48(%rsi), %r10
  sbbq 56(%rsi), %r11
  sbbq 64(%rsi), %r12
  movl $1, %r13d
  andq 0(%rsi), %r13
  decq %r13
  xorq 0(%rsi), %rax
  andq %r13, %rax
  xorq 0(%rsi), %rax
  movq %rax, 0(%rsp)
  xorq 8(%rsi), %rcx
  andq %r13, %rcx
  xorq 8(%rsi), %rcx
  movq %rcx, 8(%rsp)
  xorq 16(%rsi), %rbx
  andq %r13, %rbx
  xorq 16(%rsi), %rbx
  movq %rbx, 16(%rsp)
  xorq 24(%rsi), %rbp
  andq %r13, %rbp
  xorq 24(%rsi), %rbp
  movq %rbp, 24(%rsp)
  xorq 32(%rsi), %r8
  andq %r13, %r8
  xorq 32(%rsi), %r8
  movq %r8, 32(%rsp)
  xorq 40(%rsi), %r9
  andq %r13, %r9
  xorq 40(%rsi), %r9
  movq %r9, 40(%rsp)
  xorq 48(%rsi), %r10
  andq %r13, %r10
  xorq 48(%rsi), %r10
  movq %r10, 48(%rsp)
  xorq 56(%rsi), %r11
  andq %r13, %r11
  xorq 56(%rsi), %r11
  movq %r11, 56(%rsp)
  xorq 64(%rsi), %r12
  andq %r13, %r12
  xorq 64(%rsi), %r12
  orq $1024, %r12
  movq %r12, 64(%rsp)
  vmovq %r13, %xmm0
  vpbroadcastq %xmm0, %ymm0
  vmovdqu %ymm0, 96(%rsp)
  xorl %eax, %eax
  xorl %ecx, %ecx
  xorl %ebx, %ebx
  xorl %ebp, %ebp
  xorl %r8d, %r8d
  xorl %r9d, %r9d
  xorl %r10d, %r10d
  xorl %r11d, %r11d
  xorl %r12d, %r12d
  xorl %r13d, %r13d
  movq %rax, 72(%rsp)
  movq %rax, 80(%rsp)
#@ cut point
  vmovq 0(%rdx), %xmm0
  vmovhps 24(%rdx), %xmm0, %xmm0
  vmovq 48(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 12832(%rsp)
  vmovq 8(%rdx), %xmm0
  vmovhps 32(%rdx), %xmm0, %xmm0
  vmovq 56(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 12864(%rsp)
  vmovq 16(%rdx), %xmm0
  vmovhps 40(%rdx), %xmm0, %xmm0
  vmovq 64(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 12896(%rsp)
  vmovq 72(%rdx), %xmm0
  vmovhps 96(%rdx), %xmm0, %xmm0
  vmovq 120(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 12928(%rsp)
  vmovq 80(%rdx), %xmm0
  vmovhps 104(%rdx), %xmm0, %xmm0
  vmovq 128(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 12960(%rsp)
  vmovq 88(%rdx), %xmm0
  vmovhps 112(%rdx), %xmm0, %xmm0
  vmovq 136(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 12992(%rsp)
  vmovq 144(%rdx), %xmm0
  vmovhps 168(%rdx), %xmm0, %xmm0
  vmovq 192(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 12640(%rsp)
  vmovq 152(%rdx), %xmm0
  vmovhps 176(%rdx), %xmm0, %xmm0
  vmovq 200(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 12672(%rsp)
  vmovq 160(%rdx), %xmm0
  vmovhps 184(%rdx), %xmm0, %xmm0
  vmovq 208(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 12704(%rsp)
  vmovdqu Lu_constants+1056(%rip), %ymm15
  vmovdqu Lu_wide+48352(%rip), %ymm12
  vmovdqu Lu_wide+48384(%rip), %ymm14
Lfastp521_times_adx_table:
  vmovdqu 12640(%rsp), %ymm0
  vmovdqu 12672(%rsp), %ymm1
  vmovdqu 12704(%rsp), %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 12928(%rsp), %ymm0
  vpsllq $1, %ymm0, %ymm0
  vmovdqu 12960(%rsp), %ymm1
  vpsllq $1, %ymm1, %ymm1
  vmovdqu 12992(%rsp), %ymm2
  vpsllq $1, %ymm2, %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521carryfactors
  movl $13896, %r15d
  leaq 13888(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521square0square1
  vmovdqu 12832(%rsp), %ymm0
  vmovdqu 12864(%rsp), %ymm1
  vmovdqu 12896(%rsp), %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521factors
  movl $14088, %r15d
  leaq 14080(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521square0square1gather0onwardsgather1
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  movl $13896, %r15d
  leaq 13888(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521square0square1
  movl $15048, %r15d
  leaq 15040(%rsp), %r14
  leaq 15200(%rsp), %rdi
  leaq 14624(%rsp), %rsi
  call Lu_open521square0square1gather0onwardsgather1
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  leaq 14240(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 15520(%rsp)
  vmovdqu %ymm1, 15552(%rsp)
  vmovdqu %ymm2, 15584(%rsp)
  leaq 15200(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 15616(%rsp)
  vmovdqu %ymm1, 15648(%rsp)
  vmovdqu %ymm2, 15680(%rsp)
  vmovdqu Lu_wide+48480(%rip), %ymm0
  vmovdqu 15520(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vmovdqu 15616(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpsubq %ymm4, %ymm0, %ymm0
  vpsllq $1, %ymm3, %ymm4
  vpsubq %ymm4, %ymm0, %ymm0
  vmovdqu Lu_wide+48512(%rip), %ymm1
  vmovdqu 15552(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu 15648(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpsubq %ymm4, %ymm1, %ymm1
  vpsllq $1, %ymm3, %ymm4
  vpsubq %ymm4, %ymm1, %ymm1
  vmovdqu Lu_wide+48512(%rip), %ymm2
  vmovdqu 15584(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vmovdqu 15680(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpsubq %ymm4, %ymm2, %ymm2
  vpsllq $1, %ymm3, %ymm4
  vpsubq %ymm4, %ymm2, %ymm2
  leaq 15808(%rsp), %rcx
  call Lu_open521carryfactors
  movl $13896, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $15816, %r15d
  leaq 15808(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521square0square1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 15520(%rsp)
  vmovdqu %ymm1, 15552(%rsp)
  vmovdqu %ymm2, 15584(%rsp)
  movl $15048, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  leaq 14624(%rsp), %rsi
  call Lu_open521square0square1gather0onwardsgather1
  vpaddq Lu_wide+48416(%rip), %ymm0, %ymm0
  vmovdqu 15520(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpsubq %ymm4, %ymm0, %ymm0
  vpsllq $1, %ymm3, %ymm4
  vpsubq %ymm4, %ymm0, %ymm0
  vpaddq Lu_wide+48448(%rip), %ymm1, %ymm1
  vmovdqu 15552(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpsubq %ymm4, %ymm1, %ymm1
  vpsllq $1, %ymm3, %ymm4
  vpsubq %ymm4, %ymm1, %ymm1
  vpaddq Lu_wide+48448(%rip), %ymm2, %ymm2
  vmovdqu 15584(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpsubq %ymm4, %ymm2, %ymm2
  vpsllq $1, %ymm3, %ymm4
  vpsubq %ymm4, %ymm2, %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 15520(%rsp), %ymm0
  vpsllq $2, %ymm0, %ymm0
  vmovdqu 15552(%rsp), %ymm1
  vpsllq $2, %ymm1, %ymm1
  vmovdqu 15584(%rsp), %ymm2
  vpsllq $2, %ymm2, %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  movl $13896, %r15d
  leaq 13888(%rsp), %r14
  leaq 14624(%rsp), %rdi
  call Lu_open521square0square1
  movl $15816, %r15d
  leaq 13888(%rsp), %r14
  leaq 15200(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 15520(%rsp)
  vmovdqu %ymm1, 15552(%rsp)
  vmovdqu %ymm2, 15584(%rsp)
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 15808(%rsp), %rcx
  call Lu_open521carryfactors
  leaq 15200(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  vpaddq 15520(%rsp), %ymm0, %ymm0
  vpsllq $1, %ymm0, %ymm0
  vpaddq 15552(%rsp), %ymm1, %ymm1
  vpsllq $1, %ymm1, %ymm1
  vpaddq 15584(%rsp), %ymm2, %ymm2
  vpsllq $1, %ymm2, %ymm2
  leaq 16000(%rsp), %rcx
  call Lu_open521carryfactors
  movl $13896, %r15d
  leaq 15808(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $15048, %r15d
  leaq 15808(%rsp), %r14
  leaq 14624(%rsp), %rdi
  call Lu_open521product0product1
  movl $16008, %r15d
  leaq 16000(%rsp), %r14
  leaq 15200(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521square0square1gather0onwardsgather1
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 15616(%rsp)
  vmovdqu %ymm1, 15648(%rsp)
  vmovdqu %ymm2, 15680(%rsp)
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 16096(%rsp)
  vmovdqu %ymm1, 16128(%rsp)
  vmovdqu %ymm2, 16160(%rsp)
  vmovdqu 15520(%rsp), %ymm0
  vpsllq $3, %ymm0, %ymm0
  vmovdqu 15552(%rsp), %ymm1
  vpsllq $3, %ymm1, %ymm1
  vmovdqu 15584(%rsp), %ymm2
  vpsllq $3, %ymm2, %ymm2
  leaq 15808(%rsp), %rcx
  call Lu_open521carryfactors
  leaq 15200(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  vpaddq Lu_wide+48544(%rip), %ymm0, %ymm0
  vmovdqu 15616(%rsp), %ymm3
  vpsllq $2, %ymm3, %ymm4
  vpsubq %ymm4, %ymm0, %ymm0
  vpsubq 16096(%rsp), %ymm0, %ymm0
  vpsubq 16096(%rsp), %ymm0, %ymm0
  vpaddq Lu_wide+48576(%rip), %ymm1, %ymm1
  vmovdqu 15648(%rsp), %ymm3
  vpsllq $2, %ymm3, %ymm4
  vpsubq %ymm4, %ymm1, %ymm1
  vpsubq 16128(%rsp), %ymm1, %ymm1
  vpsubq 16128(%rsp), %ymm1, %ymm1
  vpaddq Lu_wide+48576(%rip), %ymm2, %ymm2
  vmovdqu 15680(%rsp), %ymm3
  vpsllq $2, %ymm3, %ymm4
  vpsubq %ymm4, %ymm2, %ymm2
  vpsubq 16160(%rsp), %ymm2, %ymm2
  vpsubq 16160(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 15520(%rsp)
  vmovdqu %ymm1, 15552(%rsp)
  vmovdqu %ymm2, 15584(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16096(%rsp), %ymm0, %ymm0
  vpsubq 15520(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16128(%rsp), %ymm1, %ymm1
  vpsubq 15552(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16160(%rsp), %ymm2, %ymm2
  vpsubq 15584(%rsp), %ymm2, %ymm2
  leaq 16384(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 16192(%rsp)
  vmovdqu %ymm1, 16224(%rsp)
  vmovdqu %ymm2, 16256(%rsp)
  movl $15816, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $16008, %r15d
  leaq 16384(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 16480(%rsp)
  vmovdqu %ymm1, 16512(%rsp)
  vmovdqu %ymm2, 16544(%rsp)
  vmovdqu 16192(%rsp), %ymm0
  vmovdqu 15616(%rsp), %ymm3
  vpsllq $2, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vmovdqu 16224(%rsp), %ymm1
  vmovdqu 15648(%rsp), %ymm3
  vpsllq $2, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu 16256(%rsp), %ymm2
  vmovdqu 15680(%rsp), %ymm3
  vpsllq $2, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  vpsllq $1, %ymm0, %ymm0
  vpaddq 16480(%rsp), %ymm0, %ymm0
  vpsllq $1, %ymm1, %ymm1
  vpaddq 16512(%rsp), %ymm1, %ymm1
  vpsllq $1, %ymm2, %ymm2
  vpaddq 16544(%rsp), %ymm2, %ymm2
  leaq 15808(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 15616(%rsp)
  vmovdqu %ymm1, 15648(%rsp)
  vmovdqu %ymm2, 15680(%rsp)
  movl $16392, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $16008, %r15d
  leaq 15808(%rsp), %r14
  leaq 14624(%rsp), %rdi
  call Lu_open521product0product1
  movl $14088, %r15d
  leaq 13888(%rsp), %r14
  leaq 15200(%rsp), %rdi
  leaq 14624(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  vmovdqu %ymm0, 16192(%rsp)
  vmovdqu %ymm1, 16224(%rsp)
  vmovdqu %ymm2, 16256(%rsp)
  leaq 14240(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  vpaddq Lu_wide+48608(%rip), %ymm0, %ymm0
  vpsubq 16192(%rsp), %ymm0, %ymm0
  vpaddq Lu_wide+48640(%rip), %ymm1, %ymm1
  vpsubq 16224(%rsp), %ymm1, %ymm1
  vpaddq Lu_wide+48640(%rip), %ymm2, %ymm2
  vpsubq 16256(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 16192(%rsp)
  vmovdqu %ymm1, 16224(%rsp)
  vmovdqu %ymm2, 16256(%rsp)
  leaq 15200(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  vpsllq $1, %ymm0, %ymm0
  vpsllq $1, %ymm1, %ymm1
  vpsllq $1, %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 16576(%rsp)
  vmovdqu %ymm1, 16608(%rsp)
  vmovdqu %ymm2, 16640(%rsp)
  movl $15816, %r15d
  leaq 15808(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521square0square1
  vmovdqu 15520(%rsp), %ymm0
  vmovdqu 15552(%rsp), %ymm1
  vmovdqu 15584(%rsp), %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 16192(%rsp), %ymm0
  vmovdqu 16224(%rsp), %ymm1
  vmovdqu 16256(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521factors
  leaq 14240(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 15520(%rsp)
  vmovdqu %ymm1, 15552(%rsp)
  vmovdqu %ymm2, 15584(%rsp)
  movl $14088, %r15d
  leaq 14080(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521square0square1
  movl $13896, %r15d
  leaq 15040(%rsp), %r14
  leaq 14624(%rsp), %rdi
  call Lu_open521product0product1
  movl $15048, %r15d
  leaq 15040(%rsp), %r14
  leaq 15200(%rsp), %rdi
  leaq 14624(%rsp), %rsi
  call Lu_open521square0square1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 16192(%rsp)
  vmovdqu %ymm1, 16224(%rsp)
  vmovdqu %ymm2, 16256(%rsp)
  leaq 14240(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  vpaddq Lu_wide+48672(%rip), %ymm0, %ymm0
  vpsubq 16192(%rsp), %ymm0, %ymm0
  vpsubq 16192(%rsp), %ymm0, %ymm0
  vpaddq Lu_wide+48704(%rip), %ymm1, %ymm1
  vpsubq 16224(%rsp), %ymm1, %ymm1
  vpsubq 16224(%rsp), %ymm1, %ymm1
  vpaddq Lu_wide+48704(%rip), %ymm2, %ymm2
  vpsubq 16256(%rsp), %ymm2, %ymm2
  vpsubq 16256(%rsp), %ymm2, %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 16672(%rsp)
  vmovdqu %ymm1, 16704(%rsp)
  vmovdqu %ymm2, 16736(%rsp)
  vpaddq Lu_wide+48416(%rip), %ymm0, %ymm0
  vpsubq 16192(%rsp), %ymm0, %ymm0
  vpaddq Lu_wide+48448(%rip), %ymm1, %ymm1
  vpsubq 16224(%rsp), %ymm1, %ymm1
  vpaddq Lu_wide+48448(%rip), %ymm2, %ymm2
  vpsubq 16256(%rsp), %ymm2, %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  leaq 15200(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 16768(%rsp)
  vmovdqu %ymm1, 16800(%rsp)
  vmovdqu %ymm2, 16832(%rsp)
  movl $14088, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $15048, %r15d
  leaq 15040(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521square0square1gather0onwardsgather1
  vpsllq $1, %ymm0, %ymm0
  vpaddq 16768(%rsp), %ymm0, %ymm0
  vpsllq $1, %ymm1, %ymm1
  vpaddq 16800(%rsp), %ymm1, %ymm1
  vpsllq $1, %ymm2, %ymm2
  vpaddq 16832(%rsp), %ymm2, %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 16864(%rsp)
  vmovdqu %ymm1, 16896(%rsp)
  vmovdqu %ymm2, 16928(%rsp)
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 16960(%rsp)
  vmovdqu %ymm1, 16992(%rsp)
  vmovdqu %ymm2, 17024(%rsp)
  movl $15048, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521square0square1
  movl $14088, %r15d
  leaq 15040(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 14080(%rsp), %rcx
  call Lu_open521carryfactors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  vpaddq 16960(%rsp), %ymm0, %ymm0
  vpaddq 16992(%rsp), %ymm1, %ymm1
  vpaddq 17024(%rsp), %ymm2, %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  movl $13896, %r15d
  leaq 14080(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $15048, %r15d
  leaq 15040(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521square0square1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 16960(%rsp)
  vmovdqu %ymm1, 16992(%rsp)
  vmovdqu %ymm2, 17024(%rsp)
  movl $14088, %r15d
  leaq 14080(%rsp), %r14
  leaq 14240(%rsp), %rdi
  leaq 14624(%rsp), %rsi
  call Lu_open521square0square1gather0onwardsgather1
  vpaddq Lu_wide+48672(%rip), %ymm0, %ymm0
  vpsubq 16960(%rsp), %ymm0, %ymm0
  vpsubq 16960(%rsp), %ymm0, %ymm0
  vpaddq Lu_wide+48704(%rip), %ymm1, %ymm1
  vpsubq 16992(%rsp), %ymm1, %ymm1
  vpsubq 16992(%rsp), %ymm1, %ymm1
  vpaddq Lu_wide+48704(%rip), %ymm2, %ymm2
  vpsubq 17024(%rsp), %ymm2, %ymm2
  vpsubq 17024(%rsp), %ymm2, %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vpaddq Lu_wide+48416(%rip), %ymm0, %ymm0
  vpsubq 16960(%rsp), %ymm0, %ymm0
  vpaddq Lu_wide+48448(%rip), %ymm1, %ymm1
  vpsubq 16992(%rsp), %ymm1, %ymm1
  vpaddq Lu_wide+48448(%rip), %ymm2, %ymm2
  vpsubq 17024(%rsp), %ymm2, %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521carryfactors
  leaq 14240(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 16960(%rsp)
  vmovdqu %ymm1, 16992(%rsp)
  vmovdqu %ymm2, 17024(%rsp)
  movl $15048, %r15d
  leaq 14080(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $14088, %r15d
  leaq 14080(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521square0square1gather0onwardsgather1
  vpsllq $1, %ymm0, %ymm0
  vpaddq 16960(%rsp), %ymm0, %ymm0
  vpsllq $1, %ymm1, %ymm1
  vpaddq 16992(%rsp), %ymm1, %ymm1
  vpsllq $1, %ymm2, %ymm2
  vpaddq 17024(%rsp), %ymm2, %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 16960(%rsp)
  vmovdqu %ymm1, 16992(%rsp)
  vmovdqu %ymm2, 17024(%rsp)
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 17056(%rsp)
  vmovdqu %ymm1, 17088(%rsp)
  vmovdqu %ymm2, 17120(%rsp)
  movl $14088, %r15d
  leaq 14080(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521square0square1
  movl $15048, %r15d
  leaq 14080(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 14080(%rsp), %rcx
  call Lu_open521carryfactors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  vpaddq 17056(%rsp), %ymm0, %ymm0
  vpaddq 17088(%rsp), %ymm1, %ymm1
  vpaddq 17120(%rsp), %ymm2, %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  movl $13896, %r15d
  leaq 14080(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $15048, %r15d
  leaq 15040(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521square0square1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 17056(%rsp)
  vmovdqu %ymm1, 17088(%rsp)
  vmovdqu %ymm2, 17120(%rsp)
  movl $14088, %r15d
  leaq 14080(%rsp), %r14
  leaq 14240(%rsp), %rdi
  leaq 14624(%rsp), %rsi
  call Lu_open521square0square1gather0onwardsgather1
  vpaddq Lu_wide+48672(%rip), %ymm0, %ymm0
  vpsubq 17056(%rsp), %ymm0, %ymm0
  vpsubq 17056(%rsp), %ymm0, %ymm0
  vpaddq Lu_wide+48704(%rip), %ymm1, %ymm1
  vpsubq 17088(%rsp), %ymm1, %ymm1
  vpsubq 17088(%rsp), %ymm1, %ymm1
  vpaddq Lu_wide+48704(%rip), %ymm2, %ymm2
  vpsubq 17120(%rsp), %ymm2, %ymm2
  vpsubq 17120(%rsp), %ymm2, %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vpaddq Lu_wide+48416(%rip), %ymm0, %ymm0
  vpsubq 17056(%rsp), %ymm0, %ymm0
  vpaddq Lu_wide+48448(%rip), %ymm1, %ymm1
  vpsubq 17088(%rsp), %ymm1, %ymm1
  vpaddq Lu_wide+48448(%rip), %ymm2, %ymm2
  vpsubq 17120(%rsp), %ymm2, %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521carryfactors
  leaq 14240(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 17152(%rsp)
  vmovdqu %ymm1, 17184(%rsp)
  vmovdqu %ymm2, 17216(%rsp)
  movl $15048, %r15d
  leaq 14080(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $14088, %r15d
  leaq 14080(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521square0square1gather0onwardsgather1
  vpsllq $1, %ymm0, %ymm0
  vpaddq 17152(%rsp), %ymm0, %ymm0
  vpsllq $1, %ymm1, %ymm1
  vpaddq 17184(%rsp), %ymm1, %ymm1
  vpsllq $1, %ymm2, %ymm2
  vpaddq 17216(%rsp), %ymm2, %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 15520(%rsp), %ymm0
  vmovdqu 15552(%rsp), %ymm1
  vmovdqu 15584(%rsp), %ymm2
  leaq 15808(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 15520(%rsp)
  vmovdqu %ymm1, 15552(%rsp)
  vmovdqu %ymm2, 15584(%rsp)
  movl $14088, %r15d
  leaq 14080(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521square0square1
  movl $15048, %r15d
  leaq 14080(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 16096(%rsp), %ymm0
  vmovdqu 16128(%rsp), %ymm1
  vmovdqu 16160(%rsp), %ymm2
  leaq 16000(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  vpaddq 15520(%rsp), %ymm0, %ymm0
  vpaddq 15552(%rsp), %ymm1, %ymm1
  vpaddq 15584(%rsp), %ymm2, %ymm2
  leaq 16384(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 17056(%rsp), %ymm0
  vmovdqu 17088(%rsp), %ymm1
  vmovdqu 17120(%rsp), %ymm2
  leaq 17344(%rsp), %rcx
  call Lu_open521factors
  movl $13896, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $16392, %r15d
  leaq 16384(%rsp), %r14
  leaq 14624(%rsp), %rdi
  call Lu_open521square0square1
  movl $17352, %r15d
  leaq 15040(%rsp), %r14
  leaq 15200(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 15520(%rsp)
  vmovdqu %ymm1, 15552(%rsp)
  vmovdqu %ymm2, 15584(%rsp)
  vmovdqu 16864(%rsp), %ymm0
  vmovdqu 16896(%rsp), %ymm1
  vmovdqu 16928(%rsp), %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 16960(%rsp), %ymm0
  vmovdqu 16992(%rsp), %ymm1
  vmovdqu 17024(%rsp), %ymm2
  leaq 17344(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  vpaddq Lu_wide+48672(%rip), %ymm0, %ymm0
  vpsubq 15520(%rsp), %ymm0, %ymm0
  vpsubq 15520(%rsp), %ymm0, %ymm0
  vpaddq Lu_wide+48704(%rip), %ymm1, %ymm1
  vpsubq 15552(%rsp), %ymm1, %ymm1
  vpsubq 15552(%rsp), %ymm1, %ymm1
  vpaddq Lu_wide+48704(%rip), %ymm2, %ymm2
  vpsubq 15584(%rsp), %ymm2, %ymm2
  vpsubq 15584(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 16096(%rsp)
  vmovdqu %ymm1, 16128(%rsp)
  vmovdqu %ymm2, 16160(%rsp)
  movl $13896, %r15d
  leaq 17344(%rsp), %r14
  leaq 14240(%rsp), %rdi
  leaq 15200(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 16960(%rsp)
  vmovdqu %ymm1, 16992(%rsp)
  vmovdqu %ymm2, 17024(%rsp)
  movl $16008, %r15d
  leaq 15808(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 17056(%rsp)
  vmovdqu %ymm1, 17088(%rsp)
  vmovdqu %ymm2, 17120(%rsp)
  movl $15048, %r15d
  leaq 14080(%rsp), %r14
  leaq 14240(%rsp), %rdi
  leaq 14624(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 17440(%rsp)
  vmovdqu %ymm1, 17472(%rsp)
  vmovdqu %ymm2, 17504(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16096(%rsp), %ymm0, %ymm0
  vpsubq 15520(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16128(%rsp), %ymm1, %ymm1
  vpsubq 15552(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16160(%rsp), %ymm2, %ymm2
  vpsubq 15584(%rsp), %ymm2, %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  leaq 14240(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 16000(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 17152(%rsp), %ymm0
  vmovdqu 17184(%rsp), %ymm1
  vmovdqu 17216(%rsp), %ymm2
  leaq 17344(%rsp), %rcx
  call Lu_open521factors
  movl $15048, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521square0square1
  movl $16392, %r15d
  leaq 13888(%rsp), %r14
  leaq 14624(%rsp), %rdi
  call Lu_open521product0product1
  movl $17352, %r15d
  leaq 16000(%rsp), %r14
  leaq 15200(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 17152(%rsp)
  vmovdqu %ymm1, 17184(%rsp)
  vmovdqu %ymm2, 17216(%rsp)
  vmovdqu 17056(%rsp), %ymm0
  vmovdqu 17088(%rsp), %ymm1
  vmovdqu 17120(%rsp), %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  vpsllq $1, %ymm0, %ymm0
  vpaddq 17152(%rsp), %ymm0, %ymm0
  vpsllq $1, %ymm1, %ymm1
  vpaddq 17184(%rsp), %ymm1, %ymm1
  vpsllq $1, %ymm2, %ymm2
  vpaddq 17216(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 17056(%rsp)
  vmovdqu %ymm1, 17088(%rsp)
  vmovdqu %ymm2, 17120(%rsp)
  movl $13896, %r15d
  leaq 14080(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16672(%rsp), %ymm0, %ymm0
  vpsubq 17440(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16704(%rsp), %ymm1, %ymm1
  vpsubq 17472(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16736(%rsp), %ymm2, %ymm2
  vpsubq 17504(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 17536(%rsp)
  vmovdqu %ymm1, 17568(%rsp)
  vmovdqu %ymm2, 17600(%rsp)
  leaq 15200(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 17632(%rsp)
  vmovdqu %ymm1, 17664(%rsp)
  vmovdqu %ymm2, 17696(%rsp)
  leaq 14240(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 17728(%rsp)
  vmovdqu %ymm1, 17760(%rsp)
  vmovdqu %ymm2, 17792(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpsubq 17632(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpsubq 17664(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpsubq 17696(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 17632(%rsp)
  vmovdqu %ymm1, 17664(%rsp)
  vmovdqu %ymm2, 17696(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpsubq 17056(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpsubq 17088(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpsubq 17120(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 17056(%rsp)
  vmovdqu %ymm1, 17088(%rsp)
  vmovdqu %ymm2, 17120(%rsp)
  vmovdqu 15616(%rsp), %ymm0
  vmovdqu 15648(%rsp), %ymm1
  vmovdqu 15680(%rsp), %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 16480(%rsp), %ymm0
  vmovdqu 16512(%rsp), %ymm1
  vmovdqu 16544(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521factors
  movl $15816, %r15d
  leaq 13888(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  leaq 14240(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16096(%rsp), %ymm0, %ymm0
  vpsubq 16960(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16128(%rsp), %ymm1, %ymm1
  vpsubq 16992(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16160(%rsp), %ymm2, %ymm2
  vpsubq 17024(%rsp), %ymm2, %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 17728(%rsp), %ymm0
  vmovdqu 17760(%rsp), %ymm1
  vmovdqu 17792(%rsp), %ymm2
  leaq 15808(%rsp), %rcx
  call Lu_open521factors
  movl $14088, %r15d
  leaq 13888(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $15816, %r15d
  leaq 15040(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 16480(%rsp)
  vmovdqu %ymm1, 16512(%rsp)
  vmovdqu %ymm2, 16544(%rsp)
  vmovdqu 17536(%rsp), %ymm0
  vmovdqu 17568(%rsp), %ymm1
  vmovdqu 17600(%rsp), %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 16576(%rsp), %ymm0
  vmovdqu 16608(%rsp), %ymm1
  vmovdqu 16640(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 15808(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 16576(%rsp)
  vmovdqu %ymm1, 16608(%rsp)
  vmovdqu %ymm2, 16640(%rsp)
  movl $13896, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $13896, %r15d
  leaq 15808(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vpsllq $1, %ymm0, %ymm0
  vpsllq $1, %ymm1, %ymm1
  vpsllq $1, %ymm2, %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 15808(%rsp), %rcx
  call Lu_open521carryfactors
  vpsllq $1, %ymm0, %ymm0
  vpsllq $1, %ymm1, %ymm1
  vpsllq $1, %ymm2, %ymm2
  leaq 16000(%rsp), %rcx
  call Lu_open521carryfactors
  movl $15048, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521square0square1
  movl $16008, %r15d
  leaq 16000(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521square0square1gather0onwardsgather1
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 17440(%rsp), %ymm0
  vmovdqu 17472(%rsp), %ymm1
  vmovdqu 17504(%rsp), %ymm2
  leaq 16384(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 17344(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 16672(%rsp), %ymm0
  vmovdqu 16704(%rsp), %ymm1
  vmovdqu 16736(%rsp), %ymm2
  leaq 17920(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 15616(%rsp), %ymm0
  vmovdqu 15648(%rsp), %ymm1
  vmovdqu 15680(%rsp), %ymm2
  leaq 18112(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 16480(%rsp), %ymm0
  vmovdqu 16512(%rsp), %ymm1
  vmovdqu 16544(%rsp), %ymm2
  leaq 18304(%rsp), %rcx
  call Lu_open521factors
  movl $16392, %r15d
  leaq 17344(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $17928, %r15d
  leaq 17344(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 15616(%rsp)
  vmovdqu %ymm1, 15648(%rsp)
  vmovdqu %ymm2, 15680(%rsp)
  movl $14088, %r15d
  leaq 18112(%rsp), %r14
  leaq 14240(%rsp), %rdi
  leaq 14624(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 16672(%rsp)
  vmovdqu %ymm1, 16704(%rsp)
  vmovdqu %ymm2, 16736(%rsp)
  movl $15816, %r15d
  leaq 17344(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 14080(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 16960(%rsp), %ymm0
  vmovdqu 16992(%rsp), %ymm1
  vmovdqu 17024(%rsp), %ymm2
  leaq 15808(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 16192(%rsp), %ymm0
  vmovdqu 16224(%rsp), %ymm1
  vmovdqu 16256(%rsp), %ymm2
  leaq 16384(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 17920(%rsp), %rcx
  call Lu_open521carryfactors
  movl $15816, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $16392, %r15d
  leaq 17344(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 16192(%rsp)
  vmovdqu %ymm1, 16224(%rsp)
  vmovdqu %ymm2, 16256(%rsp)
  movl $14088, %r15d
  leaq 16000(%rsp), %r14
  leaq 14240(%rsp), %rdi
  leaq 14624(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 16960(%rsp)
  vmovdqu %ymm1, 16992(%rsp)
  vmovdqu %ymm2, 17024(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpsubq 16768(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpsubq 16800(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpsubq 16832(%rsp), %ymm2, %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521carryfactors
  leaq 14240(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 15808(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 12640(%rsp), %ymm0
  vmovdqu 12672(%rsp), %ymm1
  vmovdqu 12704(%rsp), %ymm2
  leaq 16000(%rsp), %rcx
  call Lu_open521factors
  movl $13896, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $18312, %r15d
  leaq 17920(%rsp), %r14
  leaq 14624(%rsp), %rdi
  call Lu_open521product0product1
  movl $15816, %r15d
  leaq 16000(%rsp), %r14
  leaq 15200(%rsp), %rdi
  call Lu_open521product0product1
  movl $14088, %r15d
  leaq 17920(%rsp), %r14
  leaq 18464(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 15520(%rsp), %ymm0
  vmovdqu 15552(%rsp), %ymm1
  vmovdqu 15584(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 7264(%rsp)
  vmovdqu %ymm1, 7296(%rsp)
  vmovdqu %ymm2, 7328(%rsp)
  movl $14088, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  leaq 15200(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 13120(%rsp)
  vmovdqu %ymm1, 13152(%rsp)
  vmovdqu %ymm2, 13184(%rsp)
  vmovdqu 16096(%rsp), %ymm0
  vmovdqu 16128(%rsp), %ymm1
  vmovdqu 16160(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 16864(%rsp), %ymm0
  vpaddq 16480(%rsp), %ymm0, %ymm0
  vmovdqu 16896(%rsp), %ymm1
  vpaddq 16512(%rsp), %ymm1, %ymm1
  vmovdqu 16928(%rsp), %ymm2
  vpaddq 16544(%rsp), %ymm2, %ymm2
  leaq 15808(%rsp), %rcx
  call Lu_open521carryfactors
  movl $14088, %r15d
  leaq 15040(%rsp), %r14
  leaq 14624(%rsp), %rdi
  call Lu_open521product0product1
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16864(%rsp), %ymm0, %ymm0
  vpsubq 16480(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16896(%rsp), %ymm1, %ymm1
  vpsubq 16512(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16928(%rsp), %ymm2, %ymm2
  vpsubq 16544(%rsp), %ymm2, %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 16576(%rsp), %ymm0
  vmovdqu 16608(%rsp), %ymm1
  vmovdqu 16640(%rsp), %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 15520(%rsp)
  vmovdqu %ymm1, 15552(%rsp)
  vmovdqu %ymm2, 15584(%rsp)
  movl $15816, %r15d
  leaq 15040(%rsp), %r14
  leaq 14624(%rsp), %rdi
  call Lu_open521product0product1
  movl $14088, %r15d
  leaq 15040(%rsp), %r14
  leaq 15200(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 16096(%rsp)
  vmovdqu %ymm1, 16128(%rsp)
  vmovdqu %ymm2, 16160(%rsp)
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 16480(%rsp)
  vmovdqu %ymm1, 16512(%rsp)
  vmovdqu %ymm2, 16544(%rsp)
  leaq 15200(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 16576(%rsp)
  vmovdqu %ymm1, 16608(%rsp)
  vmovdqu %ymm2, 16640(%rsp)
  leaq 18464(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 7360(%rsp)
  vmovdqu %ymm1, 7392(%rsp)
  vmovdqu %ymm2, 7424(%rsp)
  vmovdqu 16576(%rsp), %ymm0
  vmovdqu 16608(%rsp), %ymm1
  vmovdqu 16640(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 16672(%rsp), %ymm0
  vpaddq 15616(%rsp), %ymm0, %ymm0
  vmovdqu 16704(%rsp), %ymm1
  vpaddq 15648(%rsp), %ymm1, %ymm1
  vmovdqu 16736(%rsp), %ymm2
  vpaddq 15680(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 16576(%rsp)
  vmovdqu %ymm1, 16608(%rsp)
  vmovdqu %ymm2, 16640(%rsp)
  vmovdqu 17632(%rsp), %ymm0
  vmovdqu 17664(%rsp), %ymm1
  vmovdqu 17696(%rsp), %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521factors
  movl $14088, %r15d
  leaq 14080(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521square0square1
  vmovdqu 17152(%rsp), %ymm0
  vmovdqu 17184(%rsp), %ymm1
  vmovdqu 17216(%rsp), %ymm2
  leaq 15808(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 17056(%rsp), %ymm0
  vmovdqu 17088(%rsp), %ymm1
  vmovdqu 17120(%rsp), %ymm2
  leaq 16000(%rsp), %rcx
  call Lu_open521factors
  movl $15048, %r15d
  leaq 13888(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  vpsubq 16576(%rsp), %ymm0, %ymm0
  vpsubq 16608(%rsp), %ymm1, %ymm1
  vpsubq 16640(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 16672(%rsp)
  vmovdqu %ymm1, 16704(%rsp)
  vmovdqu %ymm2, 16736(%rsp)
  movl $15816, %r15d
  leaq 13888(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $16008, %r15d
  leaq 13888(%rsp), %r14
  leaq 15200(%rsp), %rdi
  leaq 14624(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 6784(%rsp)
  vmovdqu %ymm1, 6816(%rsp)
  vmovdqu %ymm2, 6848(%rsp)
  vmovdqu 16480(%rsp), %ymm0
  vmovdqu 16512(%rsp), %ymm1
  vmovdqu 16544(%rsp), %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521factors
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 15616(%rsp), %ymm0, %ymm0
  vpsubq 16672(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 15648(%rsp), %ymm1, %ymm1
  vpsubq 16704(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 15680(%rsp), %ymm2, %ymm2
  vpsubq 16736(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 16480(%rsp)
  vmovdqu %ymm1, 16512(%rsp)
  vmovdqu %ymm2, 16544(%rsp)
  leaq 14240(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 6400(%rsp)
  vmovdqu %ymm1, 6432(%rsp)
  vmovdqu %ymm2, 6464(%rsp)
  movl $13896, %r15d
  leaq 13888(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521square0square1
  vmovdqu 16480(%rsp), %ymm0
  vmovdqu 16512(%rsp), %ymm1
  vmovdqu 16544(%rsp), %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521factors
  leaq 15200(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 6592(%rsp)
  vmovdqu %ymm1, 6624(%rsp)
  vmovdqu %ymm2, 6656(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 17056(%rsp), %ymm0, %ymm0
  vpsubq 17632(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 17088(%rsp), %ymm1, %ymm1
  vpsubq 17664(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 17120(%rsp), %ymm2, %ymm2
  vpsubq 17696(%rsp), %ymm2, %ymm2
  leaq 15808(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 17536(%rsp), %ymm0
  vmovdqu 17568(%rsp), %ymm1
  vmovdqu 17600(%rsp), %ymm2
  leaq 16000(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 17056(%rsp), %ymm0
  vpaddq 17632(%rsp), %ymm0, %ymm0
  vmovdqu 17088(%rsp), %ymm1
  vpaddq 17664(%rsp), %ymm1, %ymm1
  vmovdqu 17120(%rsp), %ymm2
  vpaddq 17696(%rsp), %ymm2, %ymm2
  leaq 16384(%rsp), %rcx
  call Lu_open521carryfactors
  movl $15816, %r15d
  leaq 16000(%rsp), %r14
  leaq 14624(%rsp), %rdi
  call Lu_open521product0product1
  movl $16392, %r15d
  leaq 16000(%rsp), %r14
  leaq 15200(%rsp), %rdi
  leaq 14624(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 15808(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 15520(%rsp), %ymm0
  vpaddq 16192(%rsp), %ymm0, %ymm0
  vmovdqu 15552(%rsp), %ymm1
  vpaddq 16224(%rsp), %ymm1, %ymm1
  vmovdqu 15584(%rsp), %ymm2
  vpaddq 16256(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 16480(%rsp)
  vmovdqu %ymm1, 16512(%rsp)
  vmovdqu %ymm2, 16544(%rsp)
  leaq 15200(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 16768(%rsp)
  vmovdqu %ymm1, 16800(%rsp)
  vmovdqu %ymm2, 16832(%rsp)
  movl $15816, %r15d
  leaq 15808(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521square0square1gather0onwardsgather1
  vpsubq 16576(%rsp), %ymm0, %ymm0
  vpsubq 16608(%rsp), %ymm1, %ymm1
  vpsubq 16640(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 16576(%rsp)
  vmovdqu %ymm1, 16608(%rsp)
  vmovdqu %ymm2, 16640(%rsp)
  vmovdqu 16768(%rsp), %ymm0
  vmovdqu 16800(%rsp), %ymm1
  vmovdqu 16832(%rsp), %ymm2
  leaq 16000(%rsp), %rcx
  call Lu_open521factors
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 15616(%rsp), %ymm0, %ymm0
  vpsubq 16576(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 15648(%rsp), %ymm1, %ymm1
  vpsubq 16608(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 15680(%rsp), %ymm2, %ymm2
  vpsubq 16640(%rsp), %ymm2, %ymm2
  leaq 16384(%rsp), %rcx
  call Lu_open521carryfactors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  vpsubq 16480(%rsp), %ymm0, %ymm0
  vpsubq 16512(%rsp), %ymm1, %ymm1
  vpsubq 16544(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 16768(%rsp)
  vmovdqu %ymm1, 16800(%rsp)
  vmovdqu %ymm2, 16832(%rsp)
  movl $16008, %r15d
  leaq 16000(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521square0square1
  movl $14088, %r15d
  leaq 15040(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  vpsubq 16480(%rsp), %ymm0, %ymm0
  vpsubq 16512(%rsp), %ymm1, %ymm1
  vpsubq 16544(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 16480(%rsp)
  vmovdqu %ymm1, 16512(%rsp)
  vmovdqu %ymm2, 16544(%rsp)
  movl $13896, %r15d
  leaq 16384(%rsp), %r14
  leaq 14240(%rsp), %rdi
  leaq 14624(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  vpsubq 7264(%rsp), %ymm0, %ymm0
  vpsubq 7296(%rsp), %ymm1, %ymm1
  vpsubq 7328(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 7552(%rsp)
  vmovdqu %ymm1, 7584(%rsp)
  vmovdqu %ymm2, 7616(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16192(%rsp), %ymm0, %ymm0
  vpsubq 16768(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16224(%rsp), %ymm1, %ymm1
  vpsubq 16800(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16256(%rsp), %ymm2, %ymm2
  vpsubq 16832(%rsp), %ymm2, %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  leaq 14240(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  vpaddq 7264(%rsp), %ymm0, %ymm0
  vpaddq 7296(%rsp), %ymm1, %ymm1
  vpaddq 7328(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 7456(%rsp)
  vmovdqu %ymm1, 7488(%rsp)
  vmovdqu %ymm2, 7520(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16096(%rsp), %ymm0, %ymm0
  vpsubq 15616(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16128(%rsp), %ymm1, %ymm1
  vpsubq 15648(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16160(%rsp), %ymm2, %ymm2
  vpsubq 15680(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 16864(%rsp)
  vmovdqu %ymm1, 16896(%rsp)
  vmovdqu %ymm2, 16928(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16096(%rsp), %ymm0, %ymm0
  vpsubq 16960(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16128(%rsp), %ymm1, %ymm1
  vpsubq 16992(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16160(%rsp), %ymm2, %ymm2
  vpsubq 17024(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 17056(%rsp)
  vmovdqu %ymm1, 17088(%rsp)
  vmovdqu %ymm2, 17120(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16096(%rsp), %ymm0, %ymm0
  vpsubq 16576(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16128(%rsp), %ymm1, %ymm1
  vpsubq 16608(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16160(%rsp), %ymm2, %ymm2
  vpsubq 16640(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 17152(%rsp)
  vmovdqu %ymm1, 17184(%rsp)
  vmovdqu %ymm2, 17216(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 15520(%rsp), %ymm0, %ymm0
  vpsubq 16672(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 15552(%rsp), %ymm1, %ymm1
  vpsubq 16704(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 15584(%rsp), %ymm2, %ymm2
  vpsubq 16736(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 17440(%rsp)
  vmovdqu %ymm1, 17472(%rsp)
  vmovdqu %ymm2, 17504(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16096(%rsp), %ymm0, %ymm0
  vpsubq 16672(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16128(%rsp), %ymm1, %ymm1
  vpsubq 16704(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16160(%rsp), %ymm2, %ymm2
  vpsubq 16736(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 17536(%rsp)
  vmovdqu %ymm1, 17568(%rsp)
  vmovdqu %ymm2, 17600(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 15520(%rsp), %ymm0, %ymm0
  vpsubq 16576(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 15552(%rsp), %ymm1, %ymm1
  vpsubq 16608(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 15584(%rsp), %ymm2, %ymm2
  vpsubq 16640(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 17632(%rsp)
  vmovdqu %ymm1, 17664(%rsp)
  vmovdqu %ymm2, 17696(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 15520(%rsp), %ymm0, %ymm0
  vpsubq 15616(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 15552(%rsp), %ymm1, %ymm1
  vpsubq 15648(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 15584(%rsp), %ymm2, %ymm2
  vpsubq 15680(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 17728(%rsp)
  vmovdqu %ymm1, 17760(%rsp)
  vmovdqu %ymm2, 17792(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 15520(%rsp), %ymm0, %ymm0
  vpsubq 16960(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 15552(%rsp), %ymm1, %ymm1
  vpsubq 16992(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 15584(%rsp), %ymm2, %ymm2
  vpsubq 17024(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 18784(%rsp)
  vmovdqu %ymm1, 18816(%rsp)
  vmovdqu %ymm2, 18848(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16192(%rsp), %ymm0, %ymm0
  vpsubq 16480(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16224(%rsp), %ymm1, %ymm1
  vpsubq 16512(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16256(%rsp), %ymm2, %ymm2
  vpsubq 16544(%rsp), %ymm2, %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16192(%rsp), %ymm0, %ymm0
  vpsubq 15616(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16224(%rsp), %ymm1, %ymm1
  vpsubq 15648(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16256(%rsp), %ymm2, %ymm2
  vpsubq 15680(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 18880(%rsp)
  vmovdqu %ymm1, 18912(%rsp)
  vmovdqu %ymm2, 18944(%rsp)
  movl $15816, %r15d
  leaq 13888(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $16008, %r15d
  leaq 14080(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  vpsubq 6784(%rsp), %ymm0, %ymm0
  vpsubq 6816(%rsp), %ymm1, %ymm1
  vpsubq 6848(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 7168(%rsp)
  vmovdqu %ymm1, 7200(%rsp)
  vmovdqu %ymm2, 7232(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16192(%rsp), %ymm0, %ymm0
  vpsubq 16960(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16224(%rsp), %ymm1, %ymm1
  vpsubq 16992(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16256(%rsp), %ymm2, %ymm2
  vpsubq 17024(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 18976(%rsp)
  vmovdqu %ymm1, 19008(%rsp)
  vmovdqu %ymm2, 19040(%rsp)
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  vpaddq 6784(%rsp), %ymm0, %ymm0
  vpaddq 6816(%rsp), %ymm1, %ymm1
  vpaddq 6848(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 6976(%rsp)
  vmovdqu %ymm1, 7008(%rsp)
  vmovdqu %ymm2, 7040(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16768(%rsp), %ymm0, %ymm0
  vpsubq 16960(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16800(%rsp), %ymm1, %ymm1
  vpsubq 16992(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16832(%rsp), %ymm2, %ymm2
  vpsubq 17024(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 19072(%rsp)
  vmovdqu %ymm1, 19104(%rsp)
  vmovdqu %ymm2, 19136(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16768(%rsp), %ymm0, %ymm0
  vpsubq 15616(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16800(%rsp), %ymm1, %ymm1
  vpsubq 15648(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16832(%rsp), %ymm2, %ymm2
  vpsubq 15680(%rsp), %ymm2, %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 19168(%rsp)
  vmovdqu %ymm1, 19200(%rsp)
  vmovdqu %ymm2, 19232(%rsp)
  vmovdqu 19072(%rsp), %ymm0
  vmovdqu 19104(%rsp), %ymm1
  vmovdqu 19136(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 19072(%rsp)
  vmovdqu %ymm1, 19104(%rsp)
  vmovdqu %ymm2, 19136(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16480(%rsp), %ymm0, %ymm0
  vpsubq 16960(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16512(%rsp), %ymm1, %ymm1
  vpsubq 16992(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16544(%rsp), %ymm2, %ymm2
  vpsubq 17024(%rsp), %ymm2, %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 19264(%rsp)
  vmovdqu %ymm1, 19296(%rsp)
  vmovdqu %ymm2, 19328(%rsp)
  movl $14088, %r15d
  leaq 13888(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16480(%rsp), %ymm0, %ymm0
  vpsubq 15616(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16512(%rsp), %ymm1, %ymm1
  vpsubq 15648(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16544(%rsp), %ymm2, %ymm2
  vpsubq 15680(%rsp), %ymm2, %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 19360(%rsp)
  vmovdqu %ymm1, 19392(%rsp)
  vmovdqu %ymm2, 19424(%rsp)
  vmovdqu 18976(%rsp), %ymm0
  vmovdqu 19008(%rsp), %ymm1
  vmovdqu 19040(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521factors
  leaq 14240(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 15808(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 18976(%rsp)
  vmovdqu %ymm1, 19008(%rsp)
  vmovdqu %ymm2, 19040(%rsp)
  vmovdqu 16864(%rsp), %ymm0
  vmovdqu 16896(%rsp), %ymm1
  vmovdqu 16928(%rsp), %ymm2
  leaq 16000(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 19456(%rsp)
  vmovdqu %ymm1, 19488(%rsp)
  vmovdqu %ymm2, 19520(%rsp)
  movl $15816, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  vmovdqu 17056(%rsp), %ymm0
  vmovdqu 17088(%rsp), %ymm1
  vmovdqu 17120(%rsp), %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 18880(%rsp), %ymm0
  vmovdqu 18912(%rsp), %ymm1
  vmovdqu 18944(%rsp), %ymm2
  leaq 15808(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 17152(%rsp), %ymm0
  vmovdqu 17184(%rsp), %ymm1
  vmovdqu 17216(%rsp), %ymm2
  leaq 16384(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 17536(%rsp), %ymm0
  vmovdqu 17568(%rsp), %ymm1
  vmovdqu 17600(%rsp), %ymm2
  leaq 17344(%rsp), %rcx
  call Lu_open521factors
  leaq 14240(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 17920(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 18880(%rsp)
  vmovdqu %ymm1, 18912(%rsp)
  vmovdqu %ymm2, 18944(%rsp)
  movl $16008, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $17928, %r15d
  leaq 13888(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 19552(%rsp)
  vmovdqu %ymm1, 19584(%rsp)
  vmovdqu %ymm2, 19616(%rsp)
  vmovdqu 17440(%rsp), %ymm0
  vmovdqu 17472(%rsp), %ymm1
  vmovdqu 17504(%rsp), %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 16000(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 17440(%rsp)
  vmovdqu %ymm1, 17472(%rsp)
  vmovdqu %ymm2, 17504(%rsp)
  movl $13896, %r15d
  leaq 16384(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $16008, %r15d
  leaq 14080(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 19648(%rsp)
  vmovdqu %ymm1, 19680(%rsp)
  vmovdqu %ymm2, 19712(%rsp)
  vmovdqu 17632(%rsp), %ymm0
  vmovdqu 17664(%rsp), %ymm1
  vmovdqu 17696(%rsp), %ymm2
  leaq 16000(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 16384(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 17632(%rsp)
  vmovdqu %ymm1, 17664(%rsp)
  vmovdqu %ymm2, 17696(%rsp)
  movl $13896, %r15d
  leaq 17344(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $16392, %r15d
  leaq 15808(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 19744(%rsp)
  vmovdqu %ymm1, 19776(%rsp)
  vmovdqu %ymm2, 19808(%rsp)
  vmovdqu 17728(%rsp), %ymm0
  vmovdqu 17760(%rsp), %ymm1
  vmovdqu 17792(%rsp), %ymm2
  leaq 16384(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 17344(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 19840(%rsp)
  vmovdqu %ymm1, 19872(%rsp)
  vmovdqu %ymm2, 19904(%rsp)
  vmovdqu 18784(%rsp), %ymm0
  vmovdqu 18816(%rsp), %ymm1
  vmovdqu 18848(%rsp), %ymm2
  leaq 17920(%rsp), %rcx
  call Lu_open521factors
  movl $13896, %r15d
  leaq 16384(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $17352, %r15d
  leaq 15040(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 18784(%rsp)
  vmovdqu %ymm1, 18816(%rsp)
  vmovdqu %ymm2, 18848(%rsp)
  vmovdqu 17728(%rsp), %ymm0
  vmovdqu 17760(%rsp), %ymm1
  vmovdqu 17792(%rsp), %ymm2
  leaq 16384(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 17344(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 17728(%rsp)
  vmovdqu %ymm1, 17760(%rsp)
  vmovdqu %ymm2, 17792(%rsp)
  movl $13896, %r15d
  leaq 17920(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $17352, %r15d
  leaq 16000(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 19936(%rsp)
  vmovdqu %ymm1, 19968(%rsp)
  vmovdqu %ymm2, 20000(%rsp)
  vmovdqu 17536(%rsp), %ymm0
  vmovdqu 17568(%rsp), %ymm1
  vmovdqu 17600(%rsp), %ymm2
  leaq 17344(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 18112(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 17536(%rsp)
  vmovdqu %ymm1, 17568(%rsp)
  vmovdqu %ymm2, 17600(%rsp)
  movl $13896, %r15d
  leaq 16000(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $18120, %r15d
  leaq 17920(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 20032(%rsp)
  vmovdqu %ymm1, 20064(%rsp)
  vmovdqu %ymm2, 20096(%rsp)
  vmovdqu 17152(%rsp), %ymm0
  vmovdqu 17184(%rsp), %ymm1
  vmovdqu 17216(%rsp), %ymm2
  leaq 16000(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 17920(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 17152(%rsp)
  vmovdqu %ymm1, 17184(%rsp)
  vmovdqu %ymm2, 17216(%rsp)
  movl $13896, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $17928, %r15d
  leaq 16384(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 20128(%rsp)
  vmovdqu %ymm1, 20160(%rsp)
  vmovdqu %ymm2, 20192(%rsp)
  vmovdqu 17056(%rsp), %ymm0
  vmovdqu 17088(%rsp), %ymm1
  vmovdqu 17120(%rsp), %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 16384(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 17056(%rsp)
  vmovdqu %ymm1, 17088(%rsp)
  vmovdqu %ymm2, 17120(%rsp)
  movl $13896, %r15d
  leaq 15808(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $16392, %r15d
  leaq 17344(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 20224(%rsp)
  vmovdqu %ymm1, 20256(%rsp)
  vmovdqu %ymm2, 20288(%rsp)
  vmovdqu 16864(%rsp), %ymm0
  vmovdqu 16896(%rsp), %ymm1
  vmovdqu 16928(%rsp), %ymm2
  leaq 15808(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 16384(%rsp), %rcx
  call Lu_open521carryfactors
  movl $13896, %r15d
  leaq 14080(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $16392, %r15d
  leaq 16000(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 16864(%rsp)
  vmovdqu %ymm1, 16896(%rsp)
  vmovdqu %ymm2, 16928(%rsp)
  vmovdqu 19360(%rsp), %ymm0
  vmovdqu 19392(%rsp), %ymm1
  vmovdqu 19424(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 16000(%rsp), %rcx
  call Lu_open521carryfactors
  movl $13896, %r15d
  leaq 14080(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $16008, %r15d
  leaq 15040(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 19360(%rsp)
  vmovdqu %ymm1, 19392(%rsp)
  vmovdqu %ymm2, 19424(%rsp)
  vmovdqu 19264(%rsp), %ymm0
  vmovdqu 19296(%rsp), %ymm1
  vmovdqu 19328(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 19264(%rsp)
  vmovdqu %ymm1, 19296(%rsp)
  vmovdqu %ymm2, 19328(%rsp)
  movl $13896, %r15d
  leaq 14080(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $15048, %r15d
  leaq 15808(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 20320(%rsp)
  vmovdqu %ymm1, 20352(%rsp)
  vmovdqu %ymm2, 20384(%rsp)
  vmovdqu 19168(%rsp), %ymm0
  vmovdqu 19200(%rsp), %ymm1
  vmovdqu 19232(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 13120(%rsp), %ymm0
  vmovdqu 13152(%rsp), %ymm1
  vmovdqu 13184(%rsp), %ymm2
  leaq 15808(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 19456(%rsp), %ymm0
  vmovdqu 19488(%rsp), %ymm1
  vmovdqu 19520(%rsp), %ymm2
  leaq 17344(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 19552(%rsp), %ymm0
  vmovdqu 19584(%rsp), %ymm1
  vmovdqu 19616(%rsp), %ymm2
  leaq 17920(%rsp), %rcx
  call Lu_open521factors
  movl $15048, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521square0square1
  vmovdqu 19648(%rsp), %ymm0
  vmovdqu 19680(%rsp), %ymm1
  vmovdqu 19712(%rsp), %ymm2
  leaq 18112(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 17056(%rsp), %ymm0
  vmovdqu 17088(%rsp), %ymm1
  vmovdqu 17120(%rsp), %ymm2
  leaq 18304(%rsp), %rcx
  call Lu_open521factors
  movl $13896, %r15d
  leaq 14080(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 17056(%rsp)
  vmovdqu %ymm1, 17088(%rsp)
  vmovdqu %ymm2, 17120(%rsp)
  movl $15816, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $15048, %r15d
  leaq 13888(%rsp), %r14
  leaq 15200(%rsp), %rdi
  call Lu_open521product0product1
  movl $17352, %r15d
  leaq 16000(%rsp), %r14
  leaq 18464(%rsp), %rdi
  leaq 15200(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 19168(%rsp)
  vmovdqu %ymm1, 19200(%rsp)
  vmovdqu %ymm2, 19232(%rsp)
  movl $17928, %r15d
  leaq 16384(%rsp), %r14
  leaq 15200(%rsp), %rdi
  call Lu_open521product0product1
  movl $18120, %r15d
  leaq 18304(%rsp), %r14
  leaq 20480(%rsp), %rdi
  leaq 14624(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 19456(%rsp)
  vmovdqu %ymm1, 19488(%rsp)
  vmovdqu %ymm2, 19520(%rsp)
  vmovdqu 19744(%rsp), %ymm0
  vmovdqu 19776(%rsp), %ymm1
  vmovdqu 19808(%rsp), %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 17152(%rsp), %ymm0
  vmovdqu 17184(%rsp), %ymm1
  vmovdqu 17216(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 18784(%rsp), %ymm0
  vmovdqu 18816(%rsp), %ymm1
  vmovdqu 18848(%rsp), %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 17536(%rsp), %ymm0
  vmovdqu 17568(%rsp), %ymm1
  vmovdqu 17600(%rsp), %ymm2
  leaq 15808(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 19936(%rsp), %ymm0
  vmovdqu 19968(%rsp), %ymm1
  vmovdqu 20000(%rsp), %ymm2
  leaq 16000(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 17728(%rsp), %ymm0
  vmovdqu 17760(%rsp), %ymm1
  vmovdqu 17792(%rsp), %ymm2
  leaq 16384(%rsp), %rcx
  call Lu_open521factors
  movl $13896, %r15d
  leaq 14080(%rsp), %r14
  leaq 14624(%rsp), %rdi
  call Lu_open521product0product1
  movl $15048, %r15d
  leaq 15808(%rsp), %r14
  leaq 20864(%rsp), %rdi
  call Lu_open521product0product1
  movl $16008, %r15d
  leaq 16384(%rsp), %r14
  leaq 21248(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 13120(%rsp)
  vmovdqu %ymm1, 13152(%rsp)
  vmovdqu %ymm2, 13184(%rsp)
  leaq 18464(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 832(%rsp)
  vmovdqu %ymm1, 864(%rsp)
  vmovdqu %ymm2, 896(%rsp)
  leaq 15200(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 1216(%rsp)
  vmovdqu %ymm1, 1248(%rsp)
  vmovdqu %ymm2, 1280(%rsp)
  leaq 20480(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 1600(%rsp)
  vmovdqu %ymm1, 1632(%rsp)
  vmovdqu %ymm2, 1664(%rsp)
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 1984(%rsp)
  vmovdqu %ymm1, 2016(%rsp)
  vmovdqu %ymm2, 2048(%rsp)
  leaq 20864(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 2368(%rsp)
  vmovdqu %ymm1, 2400(%rsp)
  vmovdqu %ymm2, 2432(%rsp)
  leaq 21248(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 2752(%rsp)
  vmovdqu %ymm1, 2784(%rsp)
  vmovdqu %ymm2, 2816(%rsp)
  vmovdqu 19264(%rsp), %ymm0
  vmovdqu 19296(%rsp), %ymm1
  vmovdqu 19328(%rsp), %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 448(%rsp)
  vmovdqu %ymm1, 480(%rsp)
  vmovdqu %ymm2, 512(%rsp)
  vmovdqu 20032(%rsp), %ymm0
  vmovdqu 20064(%rsp), %ymm1
  vmovdqu 20096(%rsp), %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 19840(%rsp), %ymm0
  vmovdqu 19872(%rsp), %ymm1
  vmovdqu 19904(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 19456(%rsp), %ymm0
  vmovdqu 19488(%rsp), %ymm1
  vmovdqu 19520(%rsp), %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 5440(%rsp)
  vmovdqu %ymm1, 5472(%rsp)
  vmovdqu %ymm2, 5504(%rsp)
  vmovdqu 20128(%rsp), %ymm0
  vmovdqu 20160(%rsp), %ymm1
  vmovdqu 20192(%rsp), %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 17632(%rsp), %ymm0
  vmovdqu 17664(%rsp), %ymm1
  vmovdqu 17696(%rsp), %ymm2
  leaq 15808(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 20224(%rsp), %ymm0
  vmovdqu 20256(%rsp), %ymm1
  vmovdqu 20288(%rsp), %ymm2
  leaq 16000(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 17440(%rsp), %ymm0
  vmovdqu 17472(%rsp), %ymm1
  vmovdqu 17504(%rsp), %ymm2
  leaq 16384(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 16864(%rsp), %ymm0
  vmovdqu 16896(%rsp), %ymm1
  vmovdqu 16928(%rsp), %ymm2
  leaq 17344(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 18880(%rsp), %ymm0
  vmovdqu 18912(%rsp), %ymm1
  vmovdqu 18944(%rsp), %ymm2
  leaq 17920(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 19360(%rsp), %ymm0
  vmovdqu 19392(%rsp), %ymm1
  vmovdqu 19424(%rsp), %ymm2
  leaq 18112(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 18976(%rsp), %ymm0
  vmovdqu 19008(%rsp), %ymm1
  vmovdqu 19040(%rsp), %ymm2
  leaq 18304(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 20320(%rsp), %ymm0
  vmovdqu 20352(%rsp), %ymm1
  vmovdqu 20384(%rsp), %ymm2
  leaq 21664(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 19072(%rsp), %ymm0
  vmovdqu 19104(%rsp), %ymm1
  vmovdqu 19136(%rsp), %ymm2
  leaq 21856(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 16096(%rsp), %ymm0
  vmovdqu 16128(%rsp), %ymm1
  vmovdqu 16160(%rsp), %ymm2
  leaq 22048(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 17056(%rsp), %ymm0
  vmovdqu 17088(%rsp), %ymm1
  vmovdqu 17120(%rsp), %ymm2
  leaq 22240(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 15520(%rsp), %ymm0
  vmovdqu 15552(%rsp), %ymm1
  vmovdqu 15584(%rsp), %ymm2
  leaq 22432(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 16192(%rsp), %ymm0
  vmovdqu 16224(%rsp), %ymm1
  vmovdqu 16256(%rsp), %ymm2
  leaq 22624(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 16480(%rsp), %ymm0
  vmovdqu 16512(%rsp), %ymm1
  vmovdqu 16544(%rsp), %ymm2
  leaq 22816(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 16768(%rsp), %ymm0
  vmovdqu 16800(%rsp), %ymm1
  vmovdqu 16832(%rsp), %ymm2
  leaq 23008(%rsp), %rcx
  call Lu_open521factors
  movl $13896, %r15d
  leaq 14080(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $15048, %r15d
  leaq 15808(%rsp), %r14
  leaq 14624(%rsp), %rdi
  call Lu_open521product0product1
  movl $16008, %r15d
  leaq 16384(%rsp), %r14
  leaq 15200(%rsp), %rdi
  call Lu_open521product0product1
  movl $17352, %r15d
  leaq 17920(%rsp), %r14
  leaq 18464(%rsp), %rdi
  call Lu_open521product0product1
  movl $18120, %r15d
  leaq 18304(%rsp), %r14
  leaq 20480(%rsp), %rdi
  call Lu_open521product0product1
  movl $21672, %r15d
  leaq 21856(%rsp), %r14
  leaq 20864(%rsp), %rdi
  call Lu_open521product0product1
  movl $22056, %r15d
  leaq 22240(%rsp), %r14
  leaq 21248(%rsp), %rdi
  call Lu_open521product0product1
  movl $22440, %r15d
  leaq 22240(%rsp), %r14
  leaq 23168(%rsp), %rdi
  call Lu_open521product0product1
  movl $22632, %r15d
  leaq 22240(%rsp), %r14
  leaq 23552(%rsp), %rdi
  call Lu_open521product0product1
  movl $22824, %r15d
  leaq 22240(%rsp), %r14
  leaq 23936(%rsp), %rdi
  call Lu_open521product0product1
  movl $23016, %r15d
  leaq 22240(%rsp), %r14
  leaq 24320(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 3136(%rsp)
  vmovdqu %ymm1, 3168(%rsp)
  vmovdqu %ymm2, 3200(%rsp)
  vmovdqu 15616(%rsp), %ymm0
  vmovdqu 15648(%rsp), %ymm1
  vmovdqu 15680(%rsp), %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521factors
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 3520(%rsp)
  vmovdqu %ymm1, 3552(%rsp)
  vmovdqu %ymm2, 3584(%rsp)
  vmovdqu 7264(%rsp), %ymm0
  vmovdqu 7296(%rsp), %ymm1
  vmovdqu 7328(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 19168(%rsp), %ymm0
  vmovdqu 19200(%rsp), %ymm1
  vmovdqu 19232(%rsp), %ymm2
  leaq 15040(%rsp), %rcx
  call Lu_open521factors
  movl $13896, %r15d
  leaq 22240(%rsp), %r14
  leaq 14240(%rsp), %rdi
  call Lu_open521product0product1
  movl $14088, %r15d
  leaq 15040(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 15200(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 3904(%rsp)
  vmovdqu %ymm1, 3936(%rsp)
  vmovdqu %ymm2, 3968(%rsp)
  vmovdqu 16960(%rsp), %ymm0
  vmovdqu 16992(%rsp), %ymm1
  vmovdqu 17024(%rsp), %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521factors
  leaq 18464(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 4288(%rsp)
  vmovdqu %ymm1, 4320(%rsp)
  vmovdqu %ymm2, 4352(%rsp)
  vmovdqu 7360(%rsp), %ymm0
  vmovdqu 7392(%rsp), %ymm1
  vmovdqu 7424(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521factors
  movl $13896, %r15d
  leaq 22240(%rsp), %r14
  leaq 15200(%rsp), %rdi
  call Lu_open521product0product1
  movl $14088, %r15d
  leaq 15040(%rsp), %r14
  leaq 18464(%rsp), %rdi
  leaq 20480(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 4672(%rsp)
  vmovdqu %ymm1, 4704(%rsp)
  vmovdqu %ymm2, 4736(%rsp)
  vmovdqu 16576(%rsp), %ymm0
  vmovdqu 16608(%rsp), %ymm1
  vmovdqu 16640(%rsp), %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521factors
  leaq 20864(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 5056(%rsp)
  vmovdqu %ymm1, 5088(%rsp)
  vmovdqu %ymm2, 5120(%rsp)
  vmovdqu 7456(%rsp), %ymm0
  vmovdqu 7488(%rsp), %ymm1
  vmovdqu 7520(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521factors
  movl $13896, %r15d
  leaq 22240(%rsp), %r14
  leaq 20480(%rsp), %rdi
  call Lu_open521product0product1
  movl $14088, %r15d
  leaq 15040(%rsp), %r14
  leaq 20864(%rsp), %rdi
  leaq 21248(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 6304(%rsp)
  vmovdqu %ymm1, 6336(%rsp)
  vmovdqu %ymm2, 6368(%rsp)
  vmovdqu 16672(%rsp), %ymm0
  vmovdqu 16704(%rsp), %ymm1
  vmovdqu 16736(%rsp), %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521factors
  leaq 23168(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 6496(%rsp)
  vmovdqu %ymm1, 6528(%rsp)
  vmovdqu %ymm2, 6560(%rsp)
  vmovdqu 7552(%rsp), %ymm0
  vmovdqu 7584(%rsp), %ymm1
  vmovdqu 7616(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521factors
  movl $13896, %r15d
  leaq 22240(%rsp), %r14
  leaq 21248(%rsp), %rdi
  call Lu_open521product0product1
  movl $14088, %r15d
  leaq 15040(%rsp), %r14
  leaq 23168(%rsp), %rdi
  leaq 23552(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 6688(%rsp)
  vmovdqu %ymm1, 6720(%rsp)
  vmovdqu %ymm2, 6752(%rsp)
  leaq 23936(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 6880(%rsp)
  vmovdqu %ymm1, 6912(%rsp)
  vmovdqu %ymm2, 6944(%rsp)
  leaq 24320(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 7072(%rsp)
  vmovdqu %ymm1, 7104(%rsp)
  vmovdqu %ymm2, 7136(%rsp)
  leaq 14240(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 5536(%rsp)
  vmovdqu %ymm1, 5568(%rsp)
  vmovdqu %ymm2, 5600(%rsp)
  leaq 14624(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 5632(%rsp)
  vmovdqu %ymm1, 5664(%rsp)
  vmovdqu %ymm2, 5696(%rsp)
  leaq 15200(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 5728(%rsp)
  vmovdqu %ymm1, 5760(%rsp)
  vmovdqu %ymm2, 5792(%rsp)
  leaq 18464(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 5824(%rsp)
  vmovdqu %ymm1, 5856(%rsp)
  vmovdqu %ymm2, 5888(%rsp)
  leaq 20480(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 5920(%rsp)
  vmovdqu %ymm1, 5952(%rsp)
  vmovdqu %ymm2, 5984(%rsp)
  leaq 20864(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 6016(%rsp)
  vmovdqu %ymm1, 6048(%rsp)
  vmovdqu %ymm2, 6080(%rsp)
  leaq 21248(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 6112(%rsp)
  vmovdqu %ymm1, 6144(%rsp)
  vmovdqu %ymm2, 6176(%rsp)
  leaq 23168(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 6208(%rsp)
  vmovdqu %ymm1, 6240(%rsp)
  vmovdqu %ymm2, 6272(%rsp)
  xorl %ecx, %ecx
Lfastp521_times_adx_pair:
  movq %rcx, 152(%rsp)
  leaq Lu_constants+3168(%rip), %rax
  vmovdqu (%rax,%rcx,2), %xmm0
  imulq $48, %rcx, %rcx
  vmovq %xmm0, %rax
  vpsrldq $8, %xmm0, %xmm0
  vmovq %xmm0, %rbx
  vmovdqu 6304(%rsp,%rax,1), %ymm0
  vmovdqu %ymm0, 12256(%rsp)
  vmovdqu 6336(%rsp,%rax,1), %ymm0
  vmovdqu %ymm0, 12288(%rsp)
  vmovdqu 6368(%rsp,%rax,1), %ymm0
  vmovdqu %ymm0, 12320(%rsp)
  vmovdqu 6400(%rsp,%rax,1), %ymm0
  vmovdqu %ymm0, 12352(%rsp)
  vmovdqu 6432(%rsp,%rax,1), %ymm0
  vmovdqu %ymm0, 12384(%rsp)
  vmovdqu 6464(%rsp,%rax,1), %ymm0
  vmovdqu %ymm0, 12416(%rsp)
  vmovdqu 5536(%rsp,%rbx,2), %ymm0
  vmovdqu %ymm0, 12448(%rsp)
  vmovdqu 5568(%rsp,%rbx,2), %ymm0
  vmovdqu %ymm0, 12480(%rsp)
  vmovdqu 5600(%rsp,%rbx,2), %ymm0
  vmovdqu %ymm0, 12512(%rsp)
  vmovdqu 5632(%rsp,%rbx,2), %ymm0
  vmovdqu %ymm0, 12544(%rsp)
  vmovdqu 5664(%rsp,%rbx,2), %ymm0
  vmovdqu %ymm0, 12576(%rsp)
  vmovdqu 5696(%rsp,%rbx,2), %ymm0
  vmovdqu %ymm0, 12608(%rsp)
  vmovdqu 7264(%rsp,%rbx,1), %ymm0
  vmovdqu %ymm0, 12640(%rsp)
  vmovdqu 7296(%rsp,%rbx,1), %ymm0
  vmovdqu %ymm0, 12672(%rsp)
  vmovdqu 7328(%rsp,%rbx,1), %ymm0
  vmovdqu %ymm0, 12704(%rsp)
  vmovdqu 448(%rsp,%rcx,1), %ymm0
  vmovdqu %ymm0, 13024(%rsp)
  vmovdqu 480(%rsp,%rcx,1), %ymm0
  vmovdqu %ymm0, 13056(%rsp)
  vmovdqu 512(%rsp,%rcx,1), %ymm0
  vmovdqu %ymm0, 13088(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 12352(%rsp), %ymm0, %ymm0
  vpsubq 12640(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 12384(%rsp), %ymm1, %ymm1
  vpsubq 12672(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 12416(%rsp), %ymm2, %ymm2
  vpsubq 12704(%rsp), %ymm2, %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 13024(%rsp), %ymm0
  vmovdqu 13056(%rsp), %ymm1
  vmovdqu 13088(%rsp), %ymm2
  leaq 14080(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 12352(%rsp), %ymm0
  vpaddq 12640(%rsp), %ymm0, %ymm0
  vmovdqu 12384(%rsp), %ymm1
  vpaddq 12672(%rsp), %ymm1, %ymm1
  vmovdqu 12416(%rsp), %ymm2
  vpaddq 12704(%rsp), %ymm2, %ymm2
  leaq 14272(%rsp), %rcx
  movl $13896, %r15d
  leaq 14080(%rsp), %r14
  leaq 14432(%rsp), %rdi
  call Lu_open521carryfactorsproduct0product1
  movl $14280, %r15d
  leaq 14080(%rsp), %r14
  leaq 14816(%rsp), %rdi
  leaq 14432(%rsp), %rsi
  call Lu_open521product0gather0product1onwardsgather1
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 12256(%rsp), %ymm0
  vpaddq 12448(%rsp), %ymm0, %ymm0
  vmovdqu 12288(%rsp), %ymm1
  vpaddq 12480(%rsp), %ymm1, %ymm1
  vmovdqu 12320(%rsp), %ymm2
  vpaddq 12512(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 15136(%rsp)
  vmovdqu %ymm1, 15168(%rsp)
  vmovdqu %ymm2, 15200(%rsp)
  leaq 14816(%rsp), %rsi
  movl $13896, %r15d
  leaq 13888(%rsp), %r14
  leaq 14432(%rsp), %rdi
  call Lu_open521gather0square0onwardsgather1
  leaq 14080(%rsp), %rcx
  movl $13992, %r15d
  leaq 13984(%rsp), %r14
  leaq 14624(%rsp), %rdi
  call Lu_open521carryfactorssquare0
  movl $14088, %r15d
  leaq 14080(%rsp), %r14
  leaq 14816(%rsp), %rdi
  leaq 14432(%rsp), %rsi
  call Lu_open521square0gather0square1onwardsgather1
  vpsubq 15136(%rsp), %ymm0, %ymm0
  vpsubq 15168(%rsp), %ymm1, %ymm1
  vpsubq 15200(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 12736(%rsp)
  vmovdqu %ymm1, 12768(%rsp)
  vmovdqu %ymm2, 12800(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 12448(%rsp), %ymm0, %ymm0
  vpsubq 12736(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 12480(%rsp), %ymm1, %ymm1
  vpsubq 12768(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 12512(%rsp), %ymm2, %ymm2
  vpsubq 12800(%rsp), %ymm2, %ymm2
  leaq 14272(%rsp), %rcx
  call Lu_open521carryfactors
  leaq 14816(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  vpsubq 15136(%rsp), %ymm0, %ymm0
  vpsubq 15168(%rsp), %ymm1, %ymm1
  vpsubq 15200(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 12928(%rsp)
  vmovdqu %ymm1, 12960(%rsp)
  vmovdqu %ymm2, 12992(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 12448(%rsp), %ymm0, %ymm0
  vpsubq 12928(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 12480(%rsp), %ymm1, %ymm1
  vpsubq 12960(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 12512(%rsp), %ymm2, %ymm2
  vpsubq 12992(%rsp), %ymm2, %ymm2
  leaq 15328(%rsp), %rcx
  movl $13896, %r15d
  leaq 14272(%rsp), %r14
  leaq 14432(%rsp), %rdi
  call Lu_open521carryfactorsproduct0product1
  movl $14088, %r15d
  leaq 15328(%rsp), %r14
  leaq 14816(%rsp), %rdi
  leaq 14432(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  vpsubq 12544(%rsp), %ymm0, %ymm0
  vpsubq 12576(%rsp), %ymm1, %ymm1
  vpsubq 12608(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 12832(%rsp)
  vmovdqu %ymm1, 12864(%rsp)
  vmovdqu %ymm2, 12896(%rsp)
  leaq 14816(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  vpaddq 12544(%rsp), %ymm0, %ymm0
  vpaddq 12576(%rsp), %ymm1, %ymm1
  vpaddq 12608(%rsp), %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 13024(%rsp)
  vmovdqu %ymm1, 13056(%rsp)
  vmovdqu %ymm2, 13088(%rsp)
  vmovq 152(%rsp), %xmm0
  vmovq %xmm0, %rax
  imulq $48, %rax, %rcx
  vmovdqu 12736(%rsp), %ymm0
  vmovdqu %ymm0, 160(%rsp,%rcx,1)
  vmovdqu 12768(%rsp), %ymm0
  vmovdqu %ymm0, 192(%rsp,%rcx,1)
  vmovdqu 12800(%rsp), %ymm0
  vmovdqu %ymm0, 224(%rsp,%rcx,1)
  vmovdqu 12832(%rsp), %ymm0
  vmovdqu %ymm0, 256(%rsp,%rcx,1)
  vmovdqu 12864(%rsp), %ymm0
  vmovdqu %ymm0, 288(%rsp,%rcx,1)
  vmovdqu 12896(%rsp), %ymm0
  vmovdqu %ymm0, 320(%rsp,%rcx,1)
  vmovdqu 12928(%rsp), %ymm0
  vmovdqu %ymm0, 352(%rsp,%rcx,1)
  vmovdqu 12960(%rsp), %ymm0
  vmovdqu %ymm0, 384(%rsp,%rcx,1)
  vmovdqu 12992(%rsp), %ymm0
  vmovdqu %ymm0, 416(%rsp,%rcx,1)
  vmovdqu 13024(%rsp), %ymm0
  vmovdqu %ymm0, 448(%rsp,%rcx,1)
  vmovdqu 13056(%rsp), %ymm0
  vmovdqu %ymm0, 480(%rsp,%rcx,1)
  vmovdqu 13088(%rsp), %ymm0
  vmovdqu %ymm0, 512(%rsp,%rcx,1)
  leaq 8(%rax), %rcx
  cmpq $112, %rcx
  jne Lfastp521_times_adx_pair
Lfastp521_times_adx_start:
  call Lu_times521planes
  movl $10, %eax
  call Lu_times521eight
  movl $86, %r15d
  call Lu_times521entry
  movq %r15, 136(%rsp)
#@ cut first
  movl $1, %eax
  vmovq %rax, %xmm0
  vmovdqu %ymm0, 12640(%rsp)
  vpxor %xmm0, %xmm0, %xmm0
  vmovdqu %ymm0, 12672(%rsp)
  vmovdqu %ymm0, 12704(%rsp)
  vmovdqu 13120(%rsp), %ymm0
  vmovdqu 13152(%rsp), %ymm1
  vmovdqu 13184(%rsp), %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521factors
  vmovdqu 12928(%rsp), %ymm0
  vpsllq $3, %ymm0, %ymm0
  vmovdqu 12960(%rsp), %ymm1
  vpsllq $3, %ymm1, %ymm1
  vmovdqu 12992(%rsp), %ymm2
  vpsllq $3, %ymm2, %ymm2
  leaq 13504(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 12544(%rsp)
  vmovdqu %ymm1, 12576(%rsp)
  vmovdqu %ymm2, 12608(%rsp)
  movl $13896, %r15d
  leaq 13888(%rsp), %r14
  leaq 14048(%rsp), %rdi
  call Lu_open521square0square1
  movl $13512, %r15d
  leaq 13504(%rsp), %r14
  leaq 14432(%rsp), %rdi
  leaq 14048(%rsp), %rsi
  call Lu_open521square0square1gather0onwardsgather1
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu 12832(%rsp), %ymm0
  vmovdqu 12864(%rsp), %ymm1
  vmovdqu 12896(%rsp), %ymm2
  leaq 14848(%rsp), %rcx
  call Lu_open521factors
  vpsllq $2, %ymm0, %ymm0
  vpsllq $2, %ymm1, %ymm1
  vpsllq $2, %ymm2, %ymm2
  call Lu_open521carry
  vmovdqu %ymm0, 12736(%rsp)
  vmovdqu %ymm1, 12768(%rsp)
  vmovdqu %ymm2, 12800(%rsp)
  leaq 14432(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  leaq 15040(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 12448(%rsp)
  vmovdqu %ymm1, 12480(%rsp)
  vmovdqu %ymm2, 12512(%rsp)
  movl $13896, %r15d
  leaq 13888(%rsp), %r14
  leaq 14048(%rsp), %rdi
  call Lu_open521square0square1
  movl $14856, %r15d
  leaq 14848(%rsp), %r14
  leaq 14432(%rsp), %rdi
  call Lu_open521square0square1
  vmovdqu 12736(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vmovdqu %ymm4, %ymm0
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpsllq $1, %ymm0, %ymm0
  vmovdqu 12768(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vmovdqu %ymm4, %ymm1
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vpsllq $1, %ymm1, %ymm1
  vmovdqu 12800(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vmovdqu %ymm4, %ymm2
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpsllq $1, %ymm2, %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521carryfactors
  leaq 14048(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 15136(%rsp)
  vmovdqu %ymm1, 15168(%rsp)
  vmovdqu %ymm2, 15200(%rsp)
  movl $13896, %r15d
  leaq 15040(%rsp), %r14
  leaq 14048(%rsp), %rdi
  leaq 14432(%rsp), %rsi
  call Lu_open521product0product1gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 15232(%rsp)
  vmovdqu %ymm1, 15264(%rsp)
  vmovdqu %ymm2, 15296(%rsp)
  vmovdqu Lu_wide+48480(%rip), %ymm0
  vmovdqu 15136(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vmovdqu 15232(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpsubq %ymm4, %ymm0, %ymm0
  vpsllq $1, %ymm3, %ymm4
  vpsubq %ymm4, %ymm0, %ymm0
  vpsllq $3, %ymm0, %ymm0
  vmovdqu Lu_wide+48512(%rip), %ymm1
  vmovdqu 15168(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu 15264(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpsubq %ymm4, %ymm1, %ymm1
  vpsllq $1, %ymm3, %ymm4
  vpsubq %ymm4, %ymm1, %ymm1
  vpsllq $3, %ymm1, %ymm1
  vmovdqu Lu_wide+48512(%rip), %ymm2
  vmovdqu 15200(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vmovdqu 15296(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpsubq %ymm4, %ymm2, %ymm2
  vpsllq $1, %ymm3, %ymm4
  vpsubq %ymm4, %ymm2, %ymm2
  vpsllq $3, %ymm2, %ymm2
  leaq 13312(%rsp), %rcx
  call Lu_open521carryfactors
  vmovdqu %ymm0, 12256(%rsp)
  vmovdqu %ymm1, 12288(%rsp)
  vmovdqu %ymm2, 12320(%rsp)
  vmovdqu 12640(%rsp), %ymm0
  vpsllq $1, %ymm0, %ymm0
  vmovdqu 12672(%rsp), %ymm1
  vpsllq $1, %ymm1, %ymm1
  vmovdqu 12704(%rsp), %ymm2
  vpsllq $1, %ymm2, %ymm2
  leaq 13696(%rsp), %rcx
  call Lu_open521carryfactors
  leaq 14048(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  vmovdqu %ymm0, 12352(%rsp)
  vmovdqu %ymm1, 12384(%rsp)
  vmovdqu %ymm2, 12416(%rsp)
#@ cut begun
  vmovq 136(%rsp), %xmm0
  vmovq %xmm0, %r15
Lfastp521_times_adx_window:
  testl $0x07, %r15d
  jne Lfastp521_times_adx_chosen
  movl %r15d, %eax
  shrl $3, %eax
  decl %eax
  call Lu_times521eight
Lfastp521_times_adx_chosen:
  decl %r15d
  movq %r15, 136(%rsp)
  call Lu_times521entry
  movl $5, %ecx
Lfastp521_times_adx_double:
  movq %rcx, 152(%rsp)
  movl $13312, %r15d
  leaq 13312(%rsp), %r14
  leaq 13856(%rsp), %rdi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  mulxq -80(%r14), %r9, %r12
  mulxq -96(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  rorxq $63, 8(%r14), %rbp
  rorxq $63, 16(%r14), %rdx
  mulxq 16(%r14), %r9, %r12
  mulxq 0(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq (%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 8(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, 40(%r14), %rbp
  rorxq $63, 48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq 48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  mulxq 32(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  mulxq %rbp, %r8, %r11
  movq 32(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 40(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, 72(%r14), %rbp
  rorxq $63, 80(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  mulxq 80(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq 64(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  mulxq %rbp, %r8, %r11
  movq 64(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 72(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 13856(%rsp), %rsi
  movl $13696, %r15d
  leaq 13504(%rsp), %r14
  leaq 14240(%rsp), %rdi
  movq -96(%rsp,%r15,1), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  vmovdqu 0(%rsi), %ymm13
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  vpsrlq $6, %ymm13, %ymm13
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq %ymm13, %ymm9, %ymm9
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vmovdqu 64(%rsi), %ymm7
  vpsrlq $6, %ymm7, %ymm7
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 192(%rsi), %rsi
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsubq %ymm6, %ymm8, %ymm8
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  vpaddq -32(%rsi), %ymm7, %ymm7
  vpsubq -32(%rsi), %ymm8, %ymm8
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsubq -32(%rsi), %ymm9, %ymm9
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpsubq %ymm13, %ymm7, %ymm7
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq %ymm13, %ymm8, %ymm8
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsubq 32(%rsi), %ymm8, %ymm8
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vmovdqu 64(%rsi), %ymm13
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq %ymm13, %ymm10, %ymm10
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpermq $0xd2, %ymm9, %ymm9
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vmovdqu %ymm0, 14560(%rsp)
  vmovdqu %ymm1, 14592(%rsp)
  vmovdqu %ymm2, 14624(%rsp)
  vpsllq $1, %ymm0, %ymm0
  vpaddq Lu_wide+48736(%rip), %ymm0, %ymm0
  vpsubq 12352(%rsp), %ymm0, %ymm0
  vpsllq $1, %ymm1, %ymm1
  vpaddq Lu_wide+48768(%rip), %ymm1, %ymm1
  vpsubq 12384(%rsp), %ymm1, %ymm1
  vpsllq $1, %ymm2, %ymm2
  vpaddq Lu_wide+48768(%rip), %ymm2, %ymm2
  vpsubq 12416(%rsp), %ymm2, %ymm2
  leaq 14848(%rsp), %rcx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu %ymm0, 14656(%rsp)
  vmovdqu %ymm1, 14688(%rsp)
  vmovdqu %ymm2, 14720(%rsp)
  vmovdqu Lu_wide+48800(%rip), %ymm0
  vpaddq 12448(%rsp), %ymm0, %ymm0
  vpaddq 12448(%rsp), %ymm0, %ymm0
  vpsubq 14656(%rsp), %ymm0, %ymm0
  vpsubq 12256(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48832(%rip), %ymm1
  vpaddq 12480(%rsp), %ymm1, %ymm1
  vpaddq 12480(%rsp), %ymm1, %ymm1
  vpsubq 14688(%rsp), %ymm1, %ymm1
  vpsubq 12288(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48832(%rip), %ymm2
  vpaddq 12512(%rsp), %ymm2, %ymm2
  vpaddq 12512(%rsp), %ymm2, %ymm2
  vpsubq 14720(%rsp), %ymm2, %ymm2
  vpsubq 12320(%rsp), %ymm2, %ymm2
  leaq 15040(%rsp), %rcx
  movl $14848, %r15d
  leaq 14848(%rsp), %r14
  leaq 13856(%rsp), %rdi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  mulxq -80(%r14), %r9, %r12
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  mulxq -96(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  vpaddq %ymm4, %ymm2, %ymm2
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $58, %ymm0, %ymm4
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpand %ymm15, %ymm0, %ymm0
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpaddq %ymm4, %ymm1, %ymm1
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpermq $0xd2, %ymm3, %ymm3
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsllq $3, %ymm0, %ymm3
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsllq $3, %ymm1, %ymm4
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsllq $3, %ymm2, %ymm5
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpaddq %ymm3, %ymm5, %ymm13
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu %ymm13, -64(%rcx)
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu 14656(%rsp), %ymm0
  vpaddq 12256(%rsp), %ymm0, %ymm0
  vpaddq 12448(%rsp), %ymm0, %ymm0
  vpaddq 12448(%rsp), %ymm0, %ymm0
  vmovdqu 14688(%rsp), %ymm1
  vpaddq 12288(%rsp), %ymm1, %ymm1
  vpaddq 12480(%rsp), %ymm1, %ymm1
  vpaddq 12480(%rsp), %ymm1, %ymm1
  vmovdqu 14720(%rsp), %ymm2
  vpaddq 12320(%rsp), %ymm2, %ymm2
  vpaddq 12512(%rsp), %ymm2, %ymm2
  vpaddq 12512(%rsp), %ymm2, %ymm2
  leaq 15232(%rsp), %rcx
  movl $14944, %r15d
  leaq 14944(%rsp), %r14
  leaq 14048(%rsp), %rdi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  mulxq -80(%r14), %r9, %r12
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  mulxq -96(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  vpaddq %ymm4, %ymm2, %ymm2
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $58, %ymm0, %ymm4
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpand %ymm15, %ymm0, %ymm0
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpaddq %ymm4, %ymm1, %ymm1
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpermq $0xd2, %ymm3, %ymm3
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsllq $3, %ymm0, %ymm3
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsllq $3, %ymm1, %ymm4
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsllq $3, %ymm2, %ymm5
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpaddq %ymm3, %ymm5, %ymm13
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu %ymm13, -64(%rcx)
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  leaq 13856(%rsp), %rsi
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  vmovdqu 64(%rsi), %ymm7
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  vmovdqu 14560(%rsp), %ymm0
  vpaddq 14656(%rsp), %ymm0, %ymm0
  vpsllq $3, %ymm0, %ymm0
  vmovdqu 14592(%rsp), %ymm1
  vpaddq 14688(%rsp), %ymm1, %ymm1
  vpsllq $3, %ymm1, %ymm1
  vmovdqu 14624(%rsp), %ymm2
  vpaddq 14720(%rsp), %ymm2, %ymm2
  vpsllq $3, %ymm2, %ymm2
  leaq 14848(%rsp), %rcx
  movl $15232, %r15d
  leaq 15040(%rsp), %r14
  leaq 15392(%rsp), %rdi
  leaq 14048(%rsp), %rsi
  movq -96(%rsp,%r15,1), %rdx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  vpand %ymm15, %ymm1, %ymm1
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq %ymm4, %ymm2, %ymm2
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $58, %ymm0, %ymm4
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpermq $0xd2, %ymm3, %ymm3
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  vpaddq %ymm3, %ymm0, %ymm0
  vpsllq $3, %ymm0, %ymm3
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsllq $3, %ymm1, %ymm4
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsllq $3, %ymm2, %ymm5
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpaddq %ymm4, %ymm5, %ymm13
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vmovdqu %ymm13, -64(%rcx)
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vmovdqu %ymm3, 0(%rcx)
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu %ymm4, 32(%rcx)
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  movq (%rsp,%r15,1), %rdx
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  vpsubq %ymm6, %ymm8, %ymm8
  mulxq 0(%r14), %r8, %r11
  vpaddq -32(%rsi), %ymm7, %ymm7
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  mulxq 8(%r14), %r9, %r12
  vmovdqu 0(%rsi), %ymm13
  mulxq 16(%r14), %r10, %r13
  movq 8(%rsp,%r15,1), %rdx
  vpsrlq $6, %ymm13, %ymm13
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 16(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 32(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  mulxq 32(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq 32(%rsi), %ymm9, %ymm9
  mulxq 40(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsubq 32(%rsi), %ymm10, %ymm10
  mulxq 48(%r14), %r10, %r13
  movq 40(%rsp,%r15,1), %rdx
  vpsubq 32(%rsi), %ymm8, %ymm8
  vmovdqu 64(%rsi), %ymm13
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsrlq $6, %ymm13, %ymm13
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 48(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 64(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  mulxq 64(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpaddq 96(%rsi), %ymm14, %ymm11
  mulxq 72(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsubq 96(%rsi), %ymm9, %ymm9
  mulxq 80(%r14), %r10, %r13
  movq 72(%rsp,%r15,1), %rdx
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 80(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq %ymm9, %ymm6, %ymm0
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vmovdqu %ymm0, 14656(%rsp)
  vmovdqu %ymm1, 14688(%rsp)
  vmovdqu %ymm2, 14720(%rsp)
  leaq 15392(%rsp), %rsi
  movl $13792, %r15d
  leaq 13600(%rsp), %r14
  leaq 14432(%rsp), %rdi
  movq -96(%rsp,%r15,1), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  vmovdqu 0(%rsi), %ymm13
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  vpsrlq $6, %ymm13, %ymm13
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq %ymm13, %ymm9, %ymm9
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vmovdqu 64(%rsi), %ymm7
  vpsrlq $6, %ymm7, %ymm7
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 192(%rsi), %rsi
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsubq %ymm6, %ymm8, %ymm8
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  vpaddq -32(%rsi), %ymm7, %ymm7
  vpsubq -32(%rsi), %ymm8, %ymm8
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsubq -32(%rsi), %ymm9, %ymm9
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpsubq %ymm13, %ymm7, %ymm7
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq %ymm13, %ymm8, %ymm8
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsubq 32(%rsi), %ymm8, %ymm8
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vmovdqu 64(%rsi), %ymm13
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq %ymm13, %ymm10, %ymm10
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpermq $0xd2, %ymm9, %ymm9
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpaddq 14560(%rsp), %ymm0, %ymm0
  vpaddq 14656(%rsp), %ymm0, %ymm0
  vpsllq $1, %ymm0, %ymm0
  vpaddq 14592(%rsp), %ymm1, %ymm1
  vpaddq 14688(%rsp), %ymm1, %ymm1
  vpsllq $1, %ymm1, %ymm1
  vpaddq 14624(%rsp), %ymm2, %ymm2
  vpaddq 14720(%rsp), %ymm2, %ymm2
  vpsllq $1, %ymm2, %ymm2
  leaq 13504(%rsp), %rcx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu %ymm0, 12544(%rsp)
  vmovdqu %ymm1, 12576(%rsp)
  vmovdqu %ymm2, 12608(%rsp)
  leaq 14240(%rsp), %rsi
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  vmovdqu 64(%rsi), %ymm7
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  vpaddq 12256(%rsp), %ymm0, %ymm0
  vpaddq 12288(%rsp), %ymm1, %ymm1
  vpaddq 12320(%rsp), %ymm2, %ymm2
  leaq 15040(%rsp), %rcx
  movl $13504, %r15d
  leaq 13504(%rsp), %r14
  leaq 13856(%rsp), %rdi
  leaq 14432(%rsp), %rsi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  mulxq -80(%r14), %r9, %r12
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  mulxq -96(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  vpaddq %ymm4, %ymm2, %ymm2
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $58, %ymm0, %ymm4
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpand %ymm15, %ymm0, %ymm0
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpaddq %ymm4, %ymm1, %ymm1
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpermq $0xd2, %ymm3, %ymm3
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsllq $3, %ymm0, %ymm3
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vmovdqu %ymm13, -64(%rcx)
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpaddq %ymm3, %ymm4, %ymm13
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu %ymm4, 32(%rcx)
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  rorxq $63, 8(%r14), %rbp
  rorxq $63, 16(%r14), %rdx
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  mulxq 16(%r14), %r9, %r12
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  vpsubq -32(%rsi), %ymm8, %ymm8
  mulxq 0(%r14), %r10, %r13
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  mulxq %rbp, %r8, %r11
  movq (%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq %ymm13, %ymm7, %ymm7
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 8(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, 40(%r14), %rbp
  rorxq $63, 48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq %ymm13, %ymm8, %ymm8
  mulxq 48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpaddq 32(%rsi), %ymm9, %ymm9
  mulxq 32(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsubq 32(%rsi), %ymm10, %ymm10
  mulxq %rbp, %r8, %r11
  movq 32(%rsp,%r15,1), %rdx
  vpsubq 32(%rsi), %ymm8, %ymm8
  vmovdqu 64(%rsi), %ymm13
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $6, %ymm13, %ymm13
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 40(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, 72(%r14), %rbp
  rorxq $63, 80(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsubq %ymm13, %ymm9, %ymm9
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  mulxq 80(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsubq 96(%rsi), %ymm10, %ymm10
  mulxq 64(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpermq $0xd2, %ymm9, %ymm9
  mulxq %rbp, %r8, %r11
  movq 64(%rsp,%r15,1), %rdx
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpermq $0xd2, %ymm10, %ymm10
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 72(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpsllq $1, %ymm0, %ymm0
  vpsllq $1, %ymm1, %ymm1
  vpsllq $1, %ymm2, %ymm2
  leaq 13696(%rsp), %rcx
  movl $15040, %r15d
  leaq 15040(%rsp), %r14
  leaq 14240(%rsp), %rdi
  leaq 13856(%rsp), %rsi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  mulxq -80(%r14), %r9, %r12
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  mulxq -96(%r14), %r10, %r13
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq %ymm3, %ymm0, %ymm0
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vmovdqu %ymm13, -32(%rcx)
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpaddq -32(%rsi), %ymm12, %ymm9
  vmovdqu 0(%rsi), %ymm13
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $6, %ymm13, %ymm13
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  vmovdqu 64(%rsi), %ymm7
  vpsrlq $6, %ymm7, %ymm7
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 192(%rsi), %rsi
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vmovdqu 0(%rsi), %ymm13
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 64(%rsi), %ymm13
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  leaq 15232(%rsp), %rcx
  movl $15136, %r15d
  leaq 15136(%rsp), %r14
  leaq 14432(%rsp), %rdi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  mulxq -80(%r14), %r9, %r12
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  mulxq -96(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  vpaddq %ymm4, %ymm2, %ymm2
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $58, %ymm0, %ymm4
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpand %ymm15, %ymm0, %ymm0
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpaddq %ymm4, %ymm1, %ymm1
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpermq $0xd2, %ymm3, %ymm3
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsllq $3, %ymm0, %ymm3
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsllq $3, %ymm1, %ymm4
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsllq $3, %ymm2, %ymm5
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpaddq %ymm3, %ymm5, %ymm13
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu %ymm13, -64(%rcx)
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu %ymm0, 12448(%rsp)
  vmovdqu %ymm1, 12480(%rsp)
  vmovdqu %ymm2, 12512(%rsp)
  movl $15232, %r15d
  leaq 14848(%rsp), %r14
  leaq 13856(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  movq -96(%rsp,%r15,1), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  vmovdqu 0(%rsi), %ymm13
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $6, %ymm13, %ymm13
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vmovdqu 64(%rsi), %ymm7
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsrlq $6, %ymm7, %ymm7
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 192(%rsi), %rsi
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu -64(%rsi), %ymm6
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsubq %ymm6, %ymm8, %ymm8
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpaddq -32(%rsi), %ymm7, %ymm7
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vmovdqu 0(%rsi), %ymm13
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $6, %ymm13, %ymm13
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  movq (%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 0(%r14), %r8, %r11
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  mulxq 8(%r14), %r9, %r12
  vpsubq 32(%rsi), %ymm10, %ymm10
  mulxq 16(%r14), %r10, %r13
  movq 8(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsubq 32(%rsi), %ymm8, %ymm8
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 16(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 64(%rsi), %ymm13
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 32(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 32(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq %ymm13, %ymm10, %ymm10
  mulxq 40(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsubq %ymm13, %ymm8, %ymm8
  mulxq 48(%r14), %r10, %r13
  movq 40(%rsp,%r15,1), %rdx
  vpaddq 96(%rsi), %ymm14, %ymm11
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsubq 96(%rsi), %ymm9, %ymm9
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 48(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq 96(%rsi), %ymm10, %ymm10
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 64(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  mulxq 64(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpaddq %ymm9, %ymm6, %ymm0
  mulxq 72(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpermq $0xd2, %ymm10, %ymm10
  mulxq 80(%r14), %r10, %r13
  movq 72(%rsp,%r15,1), %rdx
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq %ymm10, %ymm7, %ymm1
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 80(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpermq $0xd2, %ymm11, %ymm11
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpaddq Lu_wide+48800(%rip), %ymm0, %ymm0
  vpsubq 14656(%rsp), %ymm0, %ymm0
  vpsubq 14656(%rsp), %ymm0, %ymm0
  vpsubq 14560(%rsp), %ymm0, %ymm0
  vpsubq 12448(%rsp), %ymm0, %ymm0
  vpaddq Lu_wide+48832(%rip), %ymm1, %ymm1
  vpsubq 14688(%rsp), %ymm1, %ymm1
  vpsubq 14688(%rsp), %ymm1, %ymm1
  vpsubq 14592(%rsp), %ymm1, %ymm1
  vpsubq 12480(%rsp), %ymm1, %ymm1
  vpaddq Lu_wide+48832(%rip), %ymm2, %ymm2
  vpsubq 14720(%rsp), %ymm2, %ymm2
  vpsubq 14720(%rsp), %ymm2, %ymm2
  vpsubq 14624(%rsp), %ymm2, %ymm2
  vpsubq 12512(%rsp), %ymm2, %ymm2
  leaq 13312(%rsp), %rcx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu %ymm0, 12256(%rsp)
  vmovdqu %ymm1, 12288(%rsp)
  vmovdqu %ymm2, 12320(%rsp)
  leaq 13856(%rsp), %rsi
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  vmovdqu 64(%rsi), %ymm7
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 192(%rsi), %rsi
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  vmovdqu 64(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vmovdqu %ymm0, 12352(%rsp)
  vmovdqu %ymm1, 12384(%rsp)
  vmovdqu %ymm2, 12416(%rsp)
#@ cut doubled
  vmovq 152(%rsp), %xmm0
  vmovq %xmm0, %rcx
  decl %ecx
  jne Lfastp521_times_adx_double
Lfastp521_times_adx_add:
  vmovdqu 12544(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vmovdqu %ymm4, %ymm0
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vmovdqu 12576(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vmovdqu %ymm4, %ymm1
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu 12608(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vmovdqu %ymm4, %ymm2
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  leaq 13888(%rsp), %rcx
  movl $13312, %r15d
  leaq 13312(%rsp), %r14
  leaq 14048(%rsp), %rdi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  mulxq -80(%r14), %r9, %r12
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  mulxq -96(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  vpaddq %ymm4, %ymm2, %ymm2
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $58, %ymm0, %ymm4
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpand %ymm15, %ymm0, %ymm0
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpaddq %ymm4, %ymm1, %ymm1
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpermq $0xd2, %ymm3, %ymm3
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsllq $3, %ymm0, %ymm3
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsllq $3, %ymm1, %ymm4
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsllq $3, %ymm2, %ymm5
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpaddq %ymm3, %ymm5, %ymm13
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu %ymm13, -64(%rcx)
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  movl $13696, %r15d
  leaq 13888(%rsp), %r14
  leaq 14432(%rsp), %rdi
  movq -96(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  movq (%rsp,%r15,1), %rdx
  mulxq 0(%r14), %r8, %r11
  mulxq 8(%r14), %r9, %r12
  mulxq 16(%r14), %r10, %r13
  movq 8(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 16(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 32(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  mulxq 32(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq 40(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  mulxq 48(%r14), %r10, %r13
  movq 40(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 48(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 64(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  mulxq 64(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  mulxq 72(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq 80(%r14), %r10, %r13
  movq 72(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 80(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  movl $13408, %r15d
  leaq 13408(%rsp), %r14
  leaq 14240(%rsp), %rdi
  leaq 14432(%rsp), %rsi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  mulxq -80(%r14), %r9, %r12
  vpaddq -32(%rsi), %ymm12, %ymm9
  vmovdqu 0(%rsi), %ymm13
  mulxq -96(%r14), %r10, %r13
  vpsrlq $6, %ymm13, %ymm13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  vpaddq %ymm13, %ymm9, %ymm9
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vmovdqu 64(%rsi), %ymm7
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 192(%rsi), %rsi
  vmovdqu -64(%rsi), %ymm6
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsrlq $6, %ymm6, %ymm6
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsubq %ymm6, %ymm7, %ymm7
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq -32(%rsi), %ymm8, %ymm8
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vmovdqu 64(%rsi), %ymm13
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm9, %ymm9
  vpaddq %ymm13, %ymm10, %ymm10
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq %ymm13, %ymm8, %ymm8
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpsllq $1, %ymm0, %ymm0
  vpsllq $1, %ymm1, %ymm1
  vpsllq $1, %ymm2, %ymm2
  leaq 13888(%rsp), %rcx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu 12928(%rsp), %ymm0
  vmovdqu 12960(%rsp), %ymm1
  vmovdqu 12992(%rsp), %ymm2
  leaq 14848(%rsp), %rcx
  movl $13888, %r15d
  leaq 13888(%rsp), %r14
  leaq 14432(%rsp), %rdi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  mulxq -80(%r14), %r9, %r12
  vpsllq $3, %ymm2, %ymm5
  mulxq -96(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  vpaddq %ymm3, %ymm5, %ymm13
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vmovdqu %ymm13, -96(%rcx)
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpaddq %ymm4, %ymm5, %ymm13
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vmovdqu %ymm13, -64(%rcx)
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpaddq %ymm3, %ymm4, %ymm13
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vmovdqu %ymm13, -32(%rcx)
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vmovdqu %ymm3, 0(%rcx)
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vmovdqu %ymm4, 32(%rcx)
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vmovdqu %ymm5, 64(%rcx)
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vmovdqu 12832(%rsp), %ymm0
  vmovdqu 12864(%rsp), %ymm1
  vmovdqu 12896(%rsp), %ymm2
  leaq 15040(%rsp), %rcx
  movl $13984, %r15d
  leaq 13984(%rsp), %r14
  leaq 14624(%rsp), %rdi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  mulxq -80(%r14), %r9, %r12
  vpsllq $3, %ymm2, %ymm5
  mulxq -96(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  vpaddq %ymm3, %ymm5, %ymm13
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vmovdqu %ymm13, -96(%rcx)
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpaddq %ymm4, %ymm5, %ymm13
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vmovdqu %ymm13, -64(%rcx)
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpaddq %ymm3, %ymm4, %ymm13
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vmovdqu %ymm13, -32(%rcx)
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vmovdqu %ymm3, 0(%rcx)
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vmovdqu %ymm4, 32(%rcx)
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vmovdqu %ymm5, 64(%rcx)
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vmovdqu 12448(%rsp), %ymm0
  vmovdqu 12480(%rsp), %ymm1
  vmovdqu 12512(%rsp), %ymm2
  leaq 15232(%rsp), %rcx
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  leaq 14432(%rsp), %rsi
  movl $14848, %r15d
  leaq 13888(%rsp), %r14
  leaq 15392(%rsp), %rdi
  movq -96(%rsp,%r15,1), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  vmovdqu 0(%rsi), %ymm13
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $6, %ymm13, %ymm13
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vmovdqu 64(%rsi), %ymm7
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsrlq $6, %ymm7, %ymm7
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 192(%rsi), %rsi
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu -64(%rsi), %ymm6
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsubq %ymm6, %ymm8, %ymm8
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpaddq -32(%rsi), %ymm7, %ymm7
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vmovdqu 0(%rsi), %ymm13
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $6, %ymm13, %ymm13
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  movq (%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 0(%r14), %r8, %r11
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  mulxq 8(%r14), %r9, %r12
  vpsubq 32(%rsi), %ymm10, %ymm10
  mulxq 16(%r14), %r10, %r13
  movq 8(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsubq 32(%rsi), %ymm8, %ymm8
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 16(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 64(%rsi), %ymm13
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 32(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 32(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq %ymm13, %ymm10, %ymm10
  mulxq 40(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsubq %ymm13, %ymm8, %ymm8
  mulxq 48(%r14), %r10, %r13
  movq 40(%rsp,%r15,1), %rdx
  vpaddq 96(%rsi), %ymm14, %ymm11
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsubq 96(%rsi), %ymm9, %ymm9
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 48(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq 96(%rsi), %ymm10, %ymm10
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 64(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  mulxq 64(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpaddq %ymm9, %ymm6, %ymm0
  mulxq 72(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpermq $0xd2, %ymm10, %ymm10
  mulxq 80(%r14), %r10, %r13
  movq 72(%rsp,%r15,1), %rdx
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq %ymm10, %ymm7, %ymm1
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 80(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpermq $0xd2, %ymm11, %ymm11
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  leaq 14048(%rsp), %rsi
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  vmovdqu 64(%rsi), %ymm7
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 14848(%rsp), %rcx
  leaq 14240(%rsp), %rsi
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  vmovdqu 64(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vmovdqu %ymm0, 15712(%rsp)
  vmovdqu %ymm1, 15744(%rsp)
  vmovdqu %ymm2, 15776(%rsp)
  vpsllq $1, %ymm0, %ymm0
  vpaddq Lu_wide+48736(%rip), %ymm0, %ymm0
  vpsubq 12352(%rsp), %ymm0, %ymm0
  vpsllq $1, %ymm1, %ymm1
  vpaddq Lu_wide+48768(%rip), %ymm1, %ymm1
  vpsubq 12384(%rsp), %ymm1, %ymm1
  vpsllq $1, %ymm2, %ymm2
  vpaddq Lu_wide+48768(%rip), %ymm2, %ymm2
  vpsubq 12416(%rsp), %ymm2, %ymm2
  leaq 16000(%rsp), %rcx
  movl $15040, %r15d
  leaq 14848(%rsp), %r14
  leaq 14048(%rsp), %rdi
  movq -96(%rsp,%r15,1), %rdx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpand %ymm15, %ymm1, %ymm1
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpand %ymm15, %ymm0, %ymm0
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq %ymm4, %ymm1, %ymm1
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vpaddq %ymm3, %ymm0, %ymm0
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsllq $3, %ymm0, %ymm3
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  movq (%rsp,%r15,1), %rdx
  vpsllq $3, %ymm1, %ymm4
  mulxq 0(%r14), %r8, %r11
  vpsllq $3, %ymm2, %ymm5
  mulxq 8(%r14), %r9, %r12
  mulxq 16(%r14), %r10, %r13
  movq 8(%rsp,%r15,1), %rdx
  vpaddq %ymm3, %ymm5, %ymm13
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 16(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu %ymm13, -96(%rcx)
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 32(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  mulxq 32(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq 40(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  mulxq 48(%r14), %r10, %r13
  movq 40(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq %ymm3, %ymm4, %ymm13
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 48(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu %ymm13, -32(%rcx)
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 64(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vmovdqu %ymm3, 0(%rcx)
  mulxq 64(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vmovdqu %ymm4, 32(%rcx)
  mulxq 72(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq 80(%r14), %r10, %r13
  movq 72(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vmovdqu %ymm5, 64(%rcx)
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 80(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vmovdqu %ymm0, 15808(%rsp)
  vmovdqu %ymm1, 15840(%rsp)
  vmovdqu %ymm2, 15872(%rsp)
  vmovdqu 15712(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vmovdqu %ymm4, %ymm0
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vmovdqu 15808(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpsllq $2, %ymm0, %ymm0
  vmovdqu 15744(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vmovdqu %ymm4, %ymm1
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu 15840(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vpsllq $2, %ymm1, %ymm1
  vmovdqu 15776(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vmovdqu %ymm4, %ymm2
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vmovdqu 15872(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpsllq $2, %ymm2, %ymm2
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vmovdqu %ymm0, 12736(%rsp)
  vmovdqu %ymm1, 12768(%rsp)
  vmovdqu %ymm2, 12800(%rsp)
  leaq 14048(%rsp), %rsi
  movl $15232, %r15d
  leaq 15232(%rsp), %r14
  leaq 14432(%rsp), %rdi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  mulxq -80(%r14), %r9, %r12
  vpaddq -32(%rsi), %ymm12, %ymm9
  vmovdqu 0(%rsi), %ymm13
  mulxq -96(%r14), %r10, %r13
  vpsrlq $6, %ymm13, %ymm13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  vpaddq %ymm13, %ymm9, %ymm9
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vmovdqu 64(%rsi), %ymm7
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 192(%rsi), %rsi
  vmovdqu -64(%rsi), %ymm6
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsrlq $6, %ymm6, %ymm6
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsubq %ymm6, %ymm7, %ymm7
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq -32(%rsi), %ymm8, %ymm8
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vmovdqu 64(%rsi), %ymm13
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm9, %ymm9
  vpaddq %ymm13, %ymm10, %ymm10
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq %ymm13, %ymm8, %ymm8
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpsubq 12736(%rsp), %ymm0, %ymm0
  vpsubq 12768(%rsp), %ymm1, %ymm1
  vpsubq 12800(%rsp), %ymm2, %ymm2
  leaq 15040(%rsp), %rcx
  movl $13312, %r15d
  leaq 16000(%rsp), %r14
  leaq 14048(%rsp), %rdi
  leaq 15392(%rsp), %rsi
  movq -96(%rsp,%r15,1), %rdx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  mulxq -96(%r14), %r8, %r11
  vpand %ymm15, %ymm1, %ymm1
  mulxq -88(%r14), %r9, %r12
  vpaddq %ymm4, %ymm2, %ymm2
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  vpsrlq $58, %ymm0, %ymm4
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpand %ymm15, %ymm0, %ymm0
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsllq $3, %ymm0, %ymm3
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq %ymm3, %ymm4, %ymm13
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu -64(%rsi), %ymm8
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vmovdqu 0(%rsi), %ymm13
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  vpsrlq $6, %ymm13, %ymm13
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  vmovdqu 64(%rsi), %ymm7
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 192(%rsi), %rsi
  vmovdqu -64(%rsi), %ymm6
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $6, %ymm6, %ymm6
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsubq %ymm6, %ymm7, %ymm7
  vpsubq %ymm6, %ymm8, %ymm8
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpaddq -32(%rsi), %ymm7, %ymm7
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq 32(%rsi), %ymm9, %ymm9
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  vmovdqu 64(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm9, %ymm9
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq 96(%rsi), %ymm9, %ymm9
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  leaq 16192(%rsp), %rcx
  movl $13408, %r15d
  leaq 16096(%rsp), %r14
  leaq 14240(%rsp), %rdi
  movq -96(%rsp,%r15,1), %rdx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  vpand %ymm15, %ymm1, %ymm1
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq %ymm4, %ymm2, %ymm2
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq %ymm4, %ymm1, %ymm1
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpermq $0xd2, %ymm3, %ymm3
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsllq $3, %ymm0, %ymm3
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsllq $3, %ymm1, %ymm4
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vmovdqu %ymm13, -96(%rcx)
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpaddq %ymm4, %ymm5, %ymm13
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vmovdqu %ymm13, -32(%rcx)
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu %ymm3, 0(%rcx)
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  movl $16192, %r15d
  leaq 14848(%rsp), %r14
  leaq 15392(%rsp), %rdi
  leaq 14048(%rsp), %rsi
  movq -96(%rsp,%r15,1), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 0(%rsi), %ymm13
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  vpaddq %ymm13, %ymm9, %ymm9
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 64(%rsi), %ymm7
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsrlq $6, %ymm7, %ymm7
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vpaddq 96(%rsi), %ymm8, %ymm8
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  movl $15328, %r15d
  leaq 15328(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  mulxq -80(%r14), %r9, %r12
  vpsubq %ymm6, %ymm7, %ymm7
  vpsubq %ymm6, %ymm8, %ymm8
  mulxq -96(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  vpaddq -32(%rsi), %ymm7, %ymm7
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq -32(%rsi), %ymm8, %ymm8
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpsubq -32(%rsi), %ymm9, %ymm9
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vmovdqu 0(%rsi), %ymm13
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm9, %ymm9
  vpsubq %ymm13, %ymm7, %ymm7
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq %ymm13, %ymm8, %ymm8
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  vmovdqu 64(%rsi), %ymm13
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq %ymm9, %ymm6, %ymm0
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vmovdqu %ymm0, 15712(%rsp)
  vmovdqu %ymm1, 15744(%rsp)
  vmovdqu %ymm2, 15776(%rsp)
  leaq 14432(%rsp), %rsi
  movl $15040, %r15d
  leaq 15040(%rsp), %r14
  leaq 14048(%rsp), %rdi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  mulxq -80(%r14), %r9, %r12
  vpaddq -32(%rsi), %ymm12, %ymm9
  mulxq -96(%r14), %r10, %r13
  vmovdqu 0(%rsi), %ymm13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $6, %ymm13, %ymm13
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq %ymm13, %ymm9, %ymm9
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vmovdqu 64(%rsi), %ymm7
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  leaq 192(%rsi), %rsi
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vmovdqu -64(%rsi), %ymm6
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsrlq $6, %ymm6, %ymm6
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsubq %ymm6, %ymm7, %ymm7
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq -32(%rsi), %ymm8, %ymm8
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  rorxq $63, 8(%r14), %rbp
  rorxq $63, 16(%r14), %rdx
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 16(%r14), %r9, %r12
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  mulxq 0(%r14), %r10, %r13
  vpsubq 32(%rsi), %ymm10, %ymm10
  mulxq %rbp, %r8, %r11
  movq (%rsp,%r15,1), %rdx
  vpsubq 32(%rsi), %ymm8, %ymm8
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 64(%rsi), %ymm13
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 8(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, 40(%r14), %rbp
  rorxq $63, 48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  mulxq 48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 32(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpaddq %ymm13, %ymm10, %ymm10
  mulxq %rbp, %r8, %r11
  movq 32(%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq 96(%rsi), %ymm9, %ymm9
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 40(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, 72(%r14), %rbp
  rorxq $63, 80(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsubq 96(%rsi), %ymm10, %ymm10
  mulxq 80(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpermq $0xd2, %ymm9, %ymm9
  mulxq 64(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  mulxq %rbp, %r8, %r11
  movq 64(%rsp,%r15,1), %rdx
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 72(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpsllq $1, %ymm0, %ymm0
  vpsubq 15712(%rsp), %ymm0, %ymm0
  vpsllq $1, %ymm1, %ymm1
  vpsubq 15744(%rsp), %ymm1, %ymm1
  vpsllq $1, %ymm2, %ymm2
  vpsubq 15776(%rsp), %ymm2, %ymm2
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vmovdqu %ymm0, 15712(%rsp)
  vmovdqu %ymm1, 15744(%rsp)
  vmovdqu %ymm2, 15776(%rsp)
  leaq 14048(%rsp), %rsi
  movl $16288, %r15d
  leaq 14944(%rsp), %r14
  leaq 15584(%rsp), %rdi
  movq -96(%rsp,%r15,1), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 0(%rsi), %ymm13
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  vpaddq %ymm13, %ymm9, %ymm9
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 64(%rsi), %ymm7
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsrlq $6, %ymm7, %ymm7
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vpaddq 96(%rsi), %ymm8, %ymm8
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vmovdqu 15712(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vmovdqu %ymm4, %ymm0
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpsllq $3, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpsllq $4, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vmovdqu 15744(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vmovdqu %ymm4, %ymm1
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vpsllq $3, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vpsllq $4, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu 15776(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vmovdqu %ymm4, %ymm2
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpsllq $3, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpsllq $4, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vmovdqu %ymm0, 15712(%rsp)
  vmovdqu %ymm1, 15744(%rsp)
  vmovdqu %ymm2, 15776(%rsp)
  leaq 14240(%rsp), %rsi
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  vmovdqu 64(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  leaq 15392(%rsp), %rsi
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  vmovdqu 64(%rsi), %ymm7
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 14848(%rsp), %rcx
  leaq 15584(%rsp), %rsi
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  vmovdqu 64(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpaddq Lu_wide+48800(%rip), %ymm0, %ymm0
  vmovdqu 15712(%rsp), %ymm3
  vpsllq $2, %ymm3, %ymm4
  vpsubq %ymm4, %ymm0, %ymm0
  vpaddq Lu_wide+48832(%rip), %ymm1, %ymm1
  vmovdqu 15744(%rsp), %ymm3
  vpsllq $2, %ymm3, %ymm4
  vpsubq %ymm4, %ymm1, %ymm1
  vpaddq Lu_wide+48832(%rip), %ymm2, %ymm2
  vmovdqu 15776(%rsp), %ymm3
  vpsllq $2, %ymm3, %ymm4
  vpsubq %ymm4, %ymm2, %ymm2
  leaq 15232(%rsp), %rcx
  movl $15040, %r15d
  leaq 14848(%rsp), %r14
  leaq 14048(%rsp), %rdi
  movq -96(%rsp,%r15,1), %rdx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  vpand %ymm15, %ymm1, %ymm1
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq %ymm4, %ymm2, %ymm2
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq %ymm4, %ymm1, %ymm1
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpermq $0xd2, %ymm3, %ymm3
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsllq $3, %ymm0, %ymm3
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsllq $3, %ymm1, %ymm4
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vmovdqu %ymm13, -96(%rcx)
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpaddq %ymm4, %ymm5, %ymm13
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vmovdqu %ymm13, -32(%rcx)
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu %ymm3, 0(%rcx)
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu %ymm0, 15808(%rsp)
  vmovdqu %ymm1, 15840(%rsp)
  vmovdqu %ymm2, 15872(%rsp)
  vmovdqu 12736(%rsp), %ymm0
  vmovdqu 12768(%rsp), %ymm1
  vmovdqu 12800(%rsp), %ymm2
  leaq 16000(%rsp), %rcx
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  leaq 14048(%rsp), %rsi
  movl $15232, %r15d
  leaq 15232(%rsp), %r14
  leaq 14432(%rsp), %rdi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  mulxq -80(%r14), %r9, %r12
  vpaddq -32(%rsi), %ymm12, %ymm9
  mulxq -96(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 0(%rsi), %ymm13
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpaddq %ymm13, %ymm9, %ymm9
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vmovdqu 64(%rsi), %ymm7
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsrlq $6, %ymm7, %ymm7
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpaddq 96(%rsi), %ymm8, %ymm8
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  movl $16000, %r15d
  leaq 14848(%rsp), %r14
  leaq 15392(%rsp), %rdi
  movq -96(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  movl $15136, %r15d
  leaq 14944(%rsp), %r14
  leaq 14240(%rsp), %rdi
  movq -96(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  movl $15328, %r15d
  leaq 15328(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  mulxq -80(%r14), %r9, %r12
  vpsubq %ymm6, %ymm7, %ymm7
  vpsubq %ymm6, %ymm8, %ymm8
  mulxq -96(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  vpaddq -32(%rsi), %ymm7, %ymm7
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq -32(%rsi), %ymm8, %ymm8
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpsubq -32(%rsi), %ymm9, %ymm9
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vmovdqu 0(%rsi), %ymm13
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm9, %ymm9
  vpsubq %ymm13, %ymm7, %ymm7
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq %ymm13, %ymm8, %ymm8
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  vmovdqu 64(%rsi), %ymm13
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq %ymm9, %ymm6, %ymm0
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  movl $16096, %r15d
  leaq 14944(%rsp), %r14
  leaq 15584(%rsp), %rdi
  leaq 14432(%rsp), %rsi
  movq -96(%rsp,%r15,1), %rdx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  vpand %ymm15, %ymm1, %ymm1
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq %ymm4, %ymm2, %ymm2
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq %ymm4, %ymm1, %ymm1
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpermq $0xd2, %ymm3, %ymm3
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu -64(%rsi), %ymm8
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vmovdqu 0(%rsi), %ymm13
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 64(%rsi), %ymm7
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  vmovdqu %ymm0, 16288(%rsp)
  vmovdqu %ymm1, 16320(%rsp)
  vmovdqu %ymm2, 16352(%rsp)
  leaq 14624(%rsp), %rsi
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  vmovdqu 64(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vmovdqu %ymm0, 16384(%rsp)
  vmovdqu %ymm1, 16416(%rsp)
  vmovdqu %ymm2, 16448(%rsp)
  leaq 15392(%rsp), %rsi
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  vmovdqu 64(%rsi), %ymm7
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  vmovdqu 16288(%rsp), %ymm0
  vmovdqu 16320(%rsp), %ymm1
  vmovdqu 16352(%rsp), %ymm2
  leaq 14848(%rsp), %rcx
  leaq 15584(%rsp), %rsi
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  vmovdqu 64(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vmovdqu %ymm0, 16480(%rsp)
  vmovdqu %ymm1, 16512(%rsp)
  vmovdqu %ymm2, 16544(%rsp)
  vmovdqu 15712(%rsp), %ymm0
  vpsllq $5, %ymm0, %ymm0
  vmovdqu 15744(%rsp), %ymm1
  vpsllq $5, %ymm1, %ymm1
  vmovdqu 15776(%rsp), %ymm2
  vpsllq $5, %ymm2, %ymm2
  leaq 16000(%rsp), %rcx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16288(%rsp), %ymm0, %ymm0
  vmovdqu 16480(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpsubq 16384(%rsp), %ymm0, %ymm0
  vpsllq $3, %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16320(%rsp), %ymm1, %ymm1
  vmovdqu 16512(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vpsubq 16416(%rsp), %ymm1, %ymm1
  vpsllq $3, %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16352(%rsp), %ymm2, %ymm2
  vmovdqu 16544(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpsubq 16448(%rsp), %ymm2, %ymm2
  vpsllq $3, %ymm2, %ymm2
  leaq 16192(%rsp), %rcx
  movl $16000, %r15d
  leaq 14848(%rsp), %r14
  leaq 14048(%rsp), %rdi
  movq -96(%rsp,%r15,1), %rdx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpand %ymm15, %ymm1, %ymm1
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpand %ymm15, %ymm0, %ymm0
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq %ymm4, %ymm1, %ymm1
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vpaddq %ymm3, %ymm0, %ymm0
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsllq $3, %ymm0, %ymm3
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  movq (%rsp,%r15,1), %rdx
  vpsllq $3, %ymm1, %ymm4
  mulxq 0(%r14), %r8, %r11
  vpsllq $3, %ymm2, %ymm5
  mulxq 8(%r14), %r9, %r12
  mulxq 16(%r14), %r10, %r13
  movq 8(%rsp,%r15,1), %rdx
  vpaddq %ymm3, %ymm5, %ymm13
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 16(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu %ymm13, -96(%rcx)
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 32(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  mulxq 32(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq 40(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  mulxq 48(%r14), %r10, %r13
  movq 40(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq %ymm3, %ymm4, %ymm13
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 48(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu %ymm13, -32(%rcx)
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 64(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vmovdqu %ymm3, 0(%rcx)
  mulxq 64(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vmovdqu %ymm4, 32(%rcx)
  mulxq 72(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq 80(%r14), %r10, %r13
  movq 72(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vmovdqu %ymm5, 64(%rcx)
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 80(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  movl $15232, %r15d
  leaq 16192(%rsp), %r14
  leaq 14432(%rsp), %rdi
  leaq 14048(%rsp), %rsi
  movq -96(%rsp,%r15,1), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 0(%rsi), %ymm13
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsrlq $6, %ymm13, %ymm13
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpaddq %ymm13, %ymm9, %ymm9
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  movq (%rsp,%r15,1), %rdx
  vmovdqu 64(%rsi), %ymm7
  mulxq 0(%r14), %r8, %r11
  mulxq 8(%r14), %r9, %r12
  mulxq 16(%r14), %r10, %r13
  movq 8(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 16(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $6, %ymm7, %ymm7
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 32(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  mulxq 32(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq 40(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  mulxq 48(%r14), %r10, %r13
  movq 40(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq 96(%rsi), %ymm8, %ymm8
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 48(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 64(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  mulxq 64(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  mulxq 72(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq 80(%r14), %r10, %r13
  movq 72(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 80(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vmovdqu Lu_wide+48480(%rip), %ymm0
  vpaddq 16384(%rsp), %ymm0, %ymm0
  vpsubq 16288(%rsp), %ymm0, %ymm0
  vpsubq 16480(%rsp), %ymm0, %ymm0
  vpsubq 16480(%rsp), %ymm0, %ymm0
  vpsllq $2, %ymm0, %ymm0
  vmovdqu Lu_wide+48512(%rip), %ymm1
  vpaddq 16416(%rsp), %ymm1, %ymm1
  vpsubq 16320(%rsp), %ymm1, %ymm1
  vpsubq 16512(%rsp), %ymm1, %ymm1
  vpsubq 16512(%rsp), %ymm1, %ymm1
  vpsllq $2, %ymm1, %ymm1
  vmovdqu Lu_wide+48512(%rip), %ymm2
  vpaddq 16448(%rsp), %ymm2, %ymm2
  vpsubq 16352(%rsp), %ymm2, %ymm2
  vpsubq 16544(%rsp), %ymm2, %ymm2
  vpsubq 16544(%rsp), %ymm2, %ymm2
  vpsllq $2, %ymm2, %ymm2
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vmovdqu %ymm0, 12736(%rsp)
  vmovdqu %ymm1, 12768(%rsp)
  vmovdqu %ymm2, 12800(%rsp)
  leaq 14240(%rsp), %rsi
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  vmovdqu 64(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vmovdqu %ymm0, 15712(%rsp)
  vmovdqu %ymm1, 15744(%rsp)
  vmovdqu %ymm2, 15776(%rsp)
  leaq 14432(%rsp), %rsi
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  vmovdqu 64(%rsi), %ymm7
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 192(%rsi), %rsi
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  vmovdqu 64(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpaddq Lu_wide+48608(%rip), %ymm0, %ymm0
  vpsubq 15712(%rsp), %ymm0, %ymm0
  vpaddq Lu_wide+48640(%rip), %ymm1, %ymm1
  vpsubq 15744(%rsp), %ymm1, %ymm1
  vpaddq Lu_wide+48640(%rip), %ymm2, %ymm2
  vpsubq 15776(%rsp), %ymm2, %ymm2
  leaq 13504(%rsp), %rcx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu %ymm0, 12544(%rsp)
  vmovdqu %ymm1, 12576(%rsp)
  vmovdqu %ymm2, 12608(%rsp)
  vmovdqu Lu_wide+48416(%rip), %ymm0
  vpaddq 16288(%rsp), %ymm0, %ymm0
  vpaddq 16288(%rsp), %ymm0, %ymm0
  vmovdqu 16480(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpsubq 16384(%rsp), %ymm0, %ymm0
  vmovdqu Lu_wide+48448(%rip), %ymm1
  vpaddq 16320(%rsp), %ymm1, %ymm1
  vpaddq 16320(%rsp), %ymm1, %ymm1
  vmovdqu 16512(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vpsubq 16416(%rsp), %ymm1, %ymm1
  vmovdqu Lu_wide+48448(%rip), %ymm2
  vpaddq 16352(%rsp), %ymm2, %ymm2
  vpaddq 16352(%rsp), %ymm2, %ymm2
  vmovdqu 16544(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpsubq 16448(%rsp), %ymm2, %ymm2
  leaq 14848(%rsp), %rcx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu 12736(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vmovdqu %ymm4, %ymm0
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpsllq $1, %ymm0, %ymm0
  vmovdqu 12768(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vmovdqu %ymm4, %ymm1
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vpsllq $1, %ymm1, %ymm1
  vmovdqu 12800(%rsp), %ymm3
  vpsllq $0, %ymm3, %ymm4
  vmovdqu %ymm4, %ymm2
  vpsllq $1, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpsllq $1, %ymm2, %ymm2
  movl $13504, %r15d
  leaq 13504(%rsp), %r14
  leaq 14048(%rsp), %rdi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  mulxq -80(%r14), %r9, %r12
  vpsrlq $58, %ymm1, %ymm4
  mulxq -96(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  vpand %ymm15, %ymm1, %ymm1
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq %ymm4, %ymm2, %ymm2
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsrlq $58, %ymm0, %ymm4
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpand %ymm15, %ymm0, %ymm0
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq %ymm4, %ymm1, %ymm1
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpermq $0xd2, %ymm3, %ymm3
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpaddq %ymm3, %ymm0, %ymm0
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vmovdqu %ymm0, 15712(%rsp)
  vmovdqu %ymm1, 15744(%rsp)
  vmovdqu %ymm2, 15776(%rsp)
  vmovdqu 15808(%rsp), %ymm0
  vpaddq 12544(%rsp), %ymm0, %ymm0
  vmovdqu 15840(%rsp), %ymm1
  vpaddq 12576(%rsp), %ymm1, %ymm1
  vmovdqu 15872(%rsp), %ymm2
  vpaddq 12608(%rsp), %ymm2, %ymm2
  leaq 15232(%rsp), %rcx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  leaq 14048(%rsp), %rsi
  movl $13600, %r15d
  leaq 13600(%rsp), %r14
  leaq 14240(%rsp), %rdi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  mulxq -80(%r14), %r9, %r12
  vpaddq -32(%rsi), %ymm12, %ymm9
  mulxq -96(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 0(%rsi), %ymm13
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpaddq %ymm13, %ymm9, %ymm9
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vmovdqu 64(%rsi), %ymm7
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsrlq $6, %ymm7, %ymm7
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpaddq 96(%rsi), %ymm8, %ymm8
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  movl $16192, %r15d
  leaq 14848(%rsp), %r14
  leaq 14432(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  movq -96(%rsp,%r15,1), %rdx
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  vpsubq %ymm6, %ymm8, %ymm8
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq -32(%rsi), %ymm7, %ymm7
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq -32(%rsi), %ymm8, %ymm8
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq 32(%rsi), %ymm9, %ymm9
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  vmovdqu 64(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpaddq 96(%rsi), %ymm14, %ymm11
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsubq 96(%rsi), %ymm9, %ymm9
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq %ymm9, %ymm6, %ymm0
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  movl $16288, %r15d
  leaq 14944(%rsp), %r14
  leaq 14624(%rsp), %rdi
  movq -96(%rsp,%r15,1), %rdx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpand %ymm15, %ymm1, %ymm1
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpand %ymm15, %ymm0, %ymm0
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq %ymm4, %ymm1, %ymm1
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpermq $0xd2, %ymm3, %ymm3
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq %ymm3, %ymm0, %ymm0
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vmovdqu %ymm0, 12448(%rsp)
  vmovdqu %ymm1, 12480(%rsp)
  vmovdqu %ymm2, 12512(%rsp)
  movl $15040, %r15d
  leaq 13888(%rsp), %r14
  leaq 14048(%rsp), %rdi
  leaq 14432(%rsp), %rsi
  movq -96(%rsp,%r15,1), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  vmovdqu 0(%rsi), %ymm13
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $6, %ymm13, %ymm13
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vmovdqu 64(%rsi), %ymm7
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsrlq $6, %ymm7, %ymm7
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 192(%rsi), %rsi
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu -64(%rsi), %ymm6
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsubq %ymm6, %ymm8, %ymm8
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpaddq -32(%rsi), %ymm7, %ymm7
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vmovdqu 0(%rsi), %ymm13
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $6, %ymm13, %ymm13
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  movq (%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 0(%r14), %r8, %r11
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  mulxq 8(%r14), %r9, %r12
  vpsubq 32(%rsi), %ymm10, %ymm10
  mulxq 16(%r14), %r10, %r13
  movq 8(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsubq 32(%rsi), %ymm8, %ymm8
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 16(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 64(%rsi), %ymm13
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 32(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 32(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq %ymm13, %ymm10, %ymm10
  mulxq 40(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsubq %ymm13, %ymm8, %ymm8
  mulxq 48(%r14), %r10, %r13
  movq 40(%rsp,%r15,1), %rdx
  vpaddq 96(%rsi), %ymm14, %ymm11
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsubq 96(%rsi), %ymm9, %ymm9
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 48(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq 96(%rsi), %ymm10, %ymm10
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 64(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  mulxq 64(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpaddq %ymm9, %ymm6, %ymm0
  mulxq 72(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpermq $0xd2, %ymm10, %ymm10
  mulxq 80(%r14), %r10, %r13
  movq 72(%rsp,%r15,1), %rdx
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq %ymm10, %ymm7, %ymm1
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 80(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpermq $0xd2, %ymm11, %ymm11
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vmovdqu %ymm0, 15808(%rsp)
  vmovdqu %ymm1, 15840(%rsp)
  vmovdqu %ymm2, 15872(%rsp)
  vmovdqu 15712(%rsp), %ymm0
  vmovdqu 15744(%rsp), %ymm1
  vmovdqu 15776(%rsp), %ymm2
  leaq 13888(%rsp), %rcx
  movl $15232, %r15d
  leaq 15232(%rsp), %r14
  leaq 14432(%rsp), %rdi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  mulxq -80(%r14), %r9, %r12
  vpsllq $3, %ymm2, %ymm5
  mulxq -96(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  vpaddq %ymm3, %ymm5, %ymm13
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vmovdqu %ymm13, -96(%rcx)
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpaddq %ymm4, %ymm5, %ymm13
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vmovdqu %ymm13, -64(%rcx)
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpaddq %ymm3, %ymm4, %ymm13
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vmovdqu %ymm13, -32(%rcx)
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vmovdqu %ymm3, 0(%rcx)
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vmovdqu %ymm4, 32(%rcx)
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vmovdqu %ymm5, 64(%rcx)
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vmovdqu 12448(%rsp), %ymm0
  vmovdqu 12480(%rsp), %ymm1
  vmovdqu 12512(%rsp), %ymm2
  leaq 14848(%rsp), %rcx
  movl $15328, %r15d
  leaq 15328(%rsp), %r14
  leaq 14624(%rsp), %rdi
  leaq 14048(%rsp), %rsi
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  mulxq -80(%r14), %r9, %r12
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  mulxq -96(%r14), %r10, %r13
  vpaddq %ymm4, %ymm5, %ymm13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu %ymm13, -32(%rcx)
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpaddq -32(%rsi), %ymm12, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vmovdqu 64(%rsi), %ymm7
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  leaq 192(%rsi), %rsi
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  vpsubq %ymm6, %ymm8, %ymm8
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpaddq -32(%rsi), %ymm7, %ymm7
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsubq %ymm13, %ymm9, %ymm9
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsubq 32(%rsi), %ymm8, %ymm8
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vmovdqu 64(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpsllq $1, %ymm0, %ymm0
  vpsllq $1, %ymm1, %ymm1
  vpsllq $1, %ymm2, %ymm2
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  leaq 14432(%rsp), %rsi
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  vmovdqu 64(%rsi), %ymm7
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 13696(%rsp), %rcx
  movl $13888, %r15d
  leaq 14848(%rsp), %r14
  leaq 14048(%rsp), %rdi
  leaq 14624(%rsp), %rsi
  movq -96(%rsp,%r15,1), %rdx
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  vpaddq %ymm3, %ymm5, %ymm13
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu %ymm13, -96(%rcx)
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq %ymm3, %ymm4, %ymm13
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vmovdqu %ymm13, -32(%rcx)
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vmovdqu %ymm5, 64(%rcx)
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu -64(%rsi), %ymm6
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsubq %ymm6, %ymm8, %ymm8
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpaddq -32(%rsi), %ymm7, %ymm7
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vpsubq -32(%rsi), %ymm8, %ymm8
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsubq -32(%rsi), %ymm9, %ymm9
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 0(%rsi), %ymm13
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  movq (%rsp,%r15,1), %rdx
  vpsrlq $6, %ymm13, %ymm13
  mulxq 0(%r14), %r8, %r11
  vpsubq %ymm13, %ymm9, %ymm9
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  mulxq 8(%r14), %r9, %r12
  vpaddq 32(%rsi), %ymm9, %ymm9
  mulxq 16(%r14), %r10, %r13
  movq 8(%rsp,%r15,1), %rdx
  vpsubq 32(%rsi), %ymm10, %ymm10
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 16(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq 32(%rsi), %ymm8, %ymm8
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 32(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vmovdqu 64(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  mulxq 32(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 40(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpaddq %ymm13, %ymm10, %ymm10
  mulxq 48(%r14), %r10, %r13
  movq 40(%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsubq 96(%rsi), %ymm9, %ymm9
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 48(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq 96(%rsi), %ymm10, %ymm10
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 64(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  mulxq 64(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpaddq %ymm9, %ymm6, %ymm0
  mulxq 72(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpermq $0xd2, %ymm10, %ymm10
  mulxq 80(%r14), %r10, %r13
  movq 72(%rsp,%r15,1), %rdx
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq %ymm10, %ymm7, %ymm1
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 80(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpermq $0xd2, %ymm11, %ymm11
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vpaddq Lu_wide+48736(%rip), %ymm0, %ymm0
  vpsubq 16384(%rsp), %ymm0, %ymm0
  vpsubq 12448(%rsp), %ymm0, %ymm0
  vpsubq 15808(%rsp), %ymm0, %ymm0
  vpaddq Lu_wide+48768(%rip), %ymm1, %ymm1
  vpsubq 16416(%rsp), %ymm1, %ymm1
  vpsubq 12480(%rsp), %ymm1, %ymm1
  vpsubq 15840(%rsp), %ymm1, %ymm1
  vpaddq Lu_wide+48768(%rip), %ymm2, %ymm2
  vpsubq 16448(%rsp), %ymm2, %ymm2
  vpsubq 12512(%rsp), %ymm2, %ymm2
  vpsubq 15872(%rsp), %ymm2, %ymm2
  leaq 13312(%rsp), %rcx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  vmovdqu %ymm0, 12256(%rsp)
  vmovdqu %ymm1, 12288(%rsp)
  vmovdqu %ymm2, 12320(%rsp)
  leaq 14048(%rsp), %rsi
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  vmovdqu 64(%rsi), %ymm7
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 192(%rsi), %rsi
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  vmovdqu 64(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  vmovdqu %ymm0, 12352(%rsp)
  vmovdqu %ymm1, 12384(%rsp)
  vmovdqu %ymm2, 12416(%rsp)
#@ cut added
  vmovq 136(%rsp), %xmm0
  vmovq %xmm0, %r15
  testl %r15d, %r15d
  jne Lfastp521_times_adx_window
Lfastp521_times_adx_result:
  vmovdqu 13120(%rsp), %ymm0
  vmovdqu 13152(%rsp), %ymm1
  vmovdqu 13184(%rsp), %ymm2
  leaq 13888(%rsp), %rcx
  call Lu_open521factors
  movl $13704, %r15d
  leaq 13888(%rsp), %r14
  leaq 14048(%rsp), %rdi
  call Lu_open521product0product1
  leaq 14048(%rsp), %rsi
  call Lu_open521gather0onwardsgather1
  call Lu_open521carry
  vmovdqu %ymm0, 12640(%rsp)
  vmovdqu %ymm1, 12672(%rsp)
  vmovdqu %ymm2, 12704(%rsp)
  vmovq 128(%rsp), %xmm0
  vmovq %xmm0, %rcx
  vmovdqu 12736(%rsp), %ymm0
  vmovdqu 12768(%rsp), %ymm1
  vmovdqu 12800(%rsp), %ymm2
  vmovq %xmm0, 0(%rcx)
  vmovhps %xmm0, 24(%rcx)
  vextracti128 $1, %ymm0, %xmm0
  vmovq %xmm0, 48(%rcx)
  vmovq %xmm1, 8(%rcx)
  vmovhps %xmm1, 32(%rcx)
  vextracti128 $1, %ymm1, %xmm1
  vmovq %xmm1, 56(%rcx)
  vmovq %xmm2, 16(%rcx)
  vmovhps %xmm2, 40(%rcx)
  vextracti128 $1, %ymm2, %xmm2
  vmovq %xmm2, 64(%rcx)
  vmovdqu 12544(%rsp), %ymm0
  vmovdqu 12576(%rsp), %ymm1
  vmovdqu 12608(%rsp), %ymm2
  vmovdqu 96(%rsp), %ymm11
  call Lu_times521signed
  vmovq %xmm0, 72(%rcx)
  vmovhps %xmm0, 96(%rcx)
  vextracti128 $1, %ymm0, %xmm0
  vmovq %xmm0, 120(%rcx)
  vmovq %xmm1, 80(%rcx)
  vmovhps %xmm1, 104(%rcx)
  vextracti128 $1, %ymm1, %xmm1
  vmovq %xmm1, 128(%rcx)
  vmovq %xmm2, 88(%rcx)
  vmovhps %xmm2, 112(%rcx)
  vextracti128 $1, %ymm2, %xmm2
  vmovq %xmm2, 136(%rcx)
  vmovdqu 12640(%rsp), %ymm0
  vmovdqu 12672(%rsp), %ymm1
  vmovdqu 12704(%rsp), %ymm2
  vmovq %xmm0, 144(%rcx)
  vmovhps %xmm0, 168(%rcx)
  vextracti128 $1, %ymm0, %xmm0
  vmovq %xmm0, 192(%rcx)
  vmovq %xmm1, 152(%rcx)
  vmovhps %xmm1, 176(%rcx)
  vextracti128 $1, %ymm1, %xmm1
  vmovq %xmm1, 200(%rcx)
  vmovq %xmm2, 160(%rcx)
  vmovhps %xmm2, 184(%rcx)
  vextracti128 $1, %ymm2, %xmm2
  vmovq %xmm2, 208(%rcx)
#@ cut done
  vmovq 144(%rsp), %xmm0
  vmovq %xmm0, %rsp
  vmovq 0(%rsp), %xmm0
  vmovq %xmm0, %r15
  vmovq 8(%rsp), %xmm0
  vmovq %xmm0, %r14
  vmovq 16(%rsp), %xmm0
  vmovq %xmm0, %r13
  vmovq 24(%rsp), %xmm0
  vmovq %xmm0, %r12
  vmovq 32(%rsp), %xmm0
  vmovq %xmm0, %rbp
  vmovq 40(%rsp), %xmm0
  vmovq %xmm0, %rbx
  addq $48, %rsp
  ret
  .p2align 4
Lu_open521factors:
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  ret
  .p2align 4
Lu_open521carryfactors:
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpsllq $3, %ymm0, %ymm3
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm2, %ymm5
  vpaddq %ymm3, %ymm5, %ymm13
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  ret
  .p2align 4
Lu_open521square0square1:
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  mulxq -80(%r14), %r9, %r12
  mulxq -96(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  rorxq $63, 8(%r14), %rbp
  rorxq $63, 16(%r14), %rdx
  mulxq 16(%r14), %r9, %r12
  mulxq 0(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq (%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 8(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, 40(%r14), %rbp
  rorxq $63, 48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq 48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  mulxq 32(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  mulxq %rbp, %r8, %r11
  movq 32(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 40(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, 72(%r14), %rbp
  rorxq $63, 80(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  mulxq 80(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq 64(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  mulxq %rbp, %r8, %r11
  movq 64(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 72(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  ret
  .p2align 4
Lu_open521square0square1gather0onwardsgather1:
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  mulxq -80(%r14), %r9, %r12
  vpaddq -32(%rsi), %ymm12, %ymm9
  mulxq -96(%r14), %r10, %r13
  vmovdqu 0(%rsi), %ymm13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $6, %ymm13, %ymm13
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq %ymm13, %ymm9, %ymm9
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vmovdqu 64(%rsi), %ymm7
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  leaq 192(%rsi), %rsi
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vmovdqu -64(%rsi), %ymm6
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsrlq $6, %ymm6, %ymm6
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsubq %ymm6, %ymm7, %ymm7
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq -32(%rsi), %ymm8, %ymm8
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  rorxq $63, 8(%r14), %rbp
  rorxq $63, 16(%r14), %rdx
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 16(%r14), %r9, %r12
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  mulxq 0(%r14), %r10, %r13
  vpsubq 32(%rsi), %ymm10, %ymm10
  mulxq %rbp, %r8, %r11
  movq (%rsp,%r15,1), %rdx
  vpsubq 32(%rsi), %ymm8, %ymm8
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 64(%rsi), %ymm13
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 8(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, 40(%r14), %rbp
  rorxq $63, 48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  mulxq 48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 32(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpaddq %ymm13, %ymm10, %ymm10
  mulxq %rbp, %r8, %r11
  movq 32(%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq 96(%rsi), %ymm9, %ymm9
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 40(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, 72(%r14), %rbp
  rorxq $63, 80(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsubq 96(%rsi), %ymm10, %ymm10
  mulxq 80(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpermq $0xd2, %ymm9, %ymm9
  mulxq 64(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  mulxq %rbp, %r8, %r11
  movq 64(%rsp,%r15,1), %rdx
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 72(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  ret
  .p2align 4
Lu_open521gather0onwardsgather1:
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  vmovdqu 64(%rsi), %ymm7
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 192(%rsi), %rsi
  vmovdqu -64(%rsi), %ymm6
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  vmovdqu 64(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  vpaddq %ymm13, %ymm10, %ymm10
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  ret
  .p2align 4
Lu_open521carry:
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  vpand %ymm15, %ymm0, %ymm0
  vpaddq %ymm4, %ymm1, %ymm1
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  ret
  .p2align 4
Lu_open521product0product1:
  movq -96(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  movq (%rsp,%r15,1), %rdx
  mulxq 0(%r14), %r8, %r11
  mulxq 8(%r14), %r9, %r12
  mulxq 16(%r14), %r10, %r13
  movq 8(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 16(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 32(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  mulxq 32(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq 40(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  mulxq 48(%r14), %r10, %r13
  movq 40(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 48(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 64(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  mulxq 64(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  mulxq 72(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq 80(%r14), %r10, %r13
  movq 72(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 80(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  ret
  .p2align 4
Lu_open521product0product1gather0onwardsgather1:
  movq -96(%rsp,%r15,1), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  vmovdqu 0(%rsi), %ymm13
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $6, %ymm13, %ymm13
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vmovdqu 64(%rsi), %ymm7
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsrlq $6, %ymm7, %ymm7
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 192(%rsi), %rsi
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu -64(%rsi), %ymm6
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsubq %ymm6, %ymm8, %ymm8
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpaddq -32(%rsi), %ymm7, %ymm7
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vmovdqu 0(%rsi), %ymm13
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $6, %ymm13, %ymm13
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  movq (%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 0(%r14), %r8, %r11
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  mulxq 8(%r14), %r9, %r12
  vpsubq 32(%rsi), %ymm10, %ymm10
  mulxq 16(%r14), %r10, %r13
  movq 8(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsubq 32(%rsi), %ymm8, %ymm8
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 16(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 64(%rsi), %ymm13
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 32(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 32(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq %ymm13, %ymm10, %ymm10
  mulxq 40(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsubq %ymm13, %ymm8, %ymm8
  mulxq 48(%r14), %r10, %r13
  movq 40(%rsp,%r15,1), %rdx
  vpaddq 96(%rsi), %ymm14, %ymm11
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsubq 96(%rsi), %ymm9, %ymm9
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 48(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq 96(%rsi), %ymm10, %ymm10
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 64(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  mulxq 64(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpaddq %ymm9, %ymm6, %ymm0
  mulxq 72(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpermq $0xd2, %ymm10, %ymm10
  mulxq 80(%r14), %r10, %r13
  movq 72(%rsp,%r15,1), %rdx
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq %ymm10, %ymm7, %ymm1
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 80(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpermq $0xd2, %ymm11, %ymm11
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  ret
  .p2align 4
Lu_open521carryfactorsproduct0product1:
  movq -96(%rsp,%r15,1), %rdx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  vpsrlq $58, %ymm1, %ymm4
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpand %ymm15, %ymm1, %ymm1
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpaddq %ymm4, %ymm2, %ymm2
  vpsrlq $58, %ymm0, %ymm4
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpand %ymm15, %ymm0, %ymm0
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq %ymm4, %ymm1, %ymm1
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpermq $0xd2, %ymm3, %ymm3
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vpaddq %ymm3, %ymm0, %ymm0
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsllq $3, %ymm0, %ymm3
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  movq (%rsp,%r15,1), %rdx
  vpsllq $3, %ymm1, %ymm4
  mulxq 0(%r14), %r8, %r11
  vpsllq $3, %ymm2, %ymm5
  mulxq 8(%r14), %r9, %r12
  mulxq 16(%r14), %r10, %r13
  movq 8(%rsp,%r15,1), %rdx
  vpaddq %ymm3, %ymm5, %ymm13
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 16(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu %ymm13, -96(%rcx)
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 32(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpaddq %ymm4, %ymm5, %ymm13
  vmovdqu %ymm13, -64(%rcx)
  mulxq 32(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  mulxq 40(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  mulxq 48(%r14), %r10, %r13
  movq 40(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq %ymm3, %ymm4, %ymm13
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 48(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu %ymm13, -32(%rcx)
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 64(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vmovdqu %ymm3, 0(%rcx)
  mulxq 64(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vmovdqu %ymm4, 32(%rcx)
  mulxq 72(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  mulxq 80(%r14), %r10, %r13
  movq 72(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vmovdqu %ymm5, 64(%rcx)
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 80(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  ret
  .p2align 4
Lu_open521product0gather0product1onwardsgather1:
  movq -96(%rsp,%r15,1), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm12, %ymm9
  mulxq -96(%r14), %r8, %r11
  mulxq -88(%r14), %r9, %r12
  mulxq -80(%r14), %r10, %r13
  movq -88(%rsp,%r15,1), %rdx
  vmovdqu 0(%rsi), %ymm13
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -80(%rsp,%r15,1), %rdx
  mulxq -96(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -88(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $6, %ymm13, %ymm13
  mulxq -80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -64(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpaddq %ymm13, %ymm9, %ymm9
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq -64(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vmovdqu 64(%rsi), %ymm7
  mulxq -56(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsrlq $6, %ymm7, %ymm7
  mulxq -48(%r14), %r10, %r13
  movq -56(%rsp,%r15,1), %rdx
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 192(%rsi), %rsi
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -48(%rsp,%r15,1), %rdx
  mulxq -64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -56(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu -64(%rsi), %ymm6
  mulxq -48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -32(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsrlq $6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm7, %ymm7
  mulxq -32(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsubq %ymm6, %ymm8, %ymm8
  mulxq -24(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpaddq -32(%rsi), %ymm7, %ymm7
  mulxq -16(%r14), %r10, %r13
  movq -24(%rsp,%r15,1), %rdx
  vpsubq -32(%rsi), %ymm8, %ymm8
  vpsubq -32(%rsi), %ymm9, %ymm9
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vmovdqu 0(%rsi), %ymm13
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq -16(%rsp,%r15,1), %rdx
  mulxq -32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq -24(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $6, %ymm13, %ymm13
  mulxq -16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  movq (%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 0(%r14), %r8, %r11
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  mulxq 8(%r14), %r9, %r12
  vpsubq 32(%rsi), %ymm10, %ymm10
  mulxq 16(%r14), %r10, %r13
  movq 8(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsubq 32(%rsi), %ymm8, %ymm8
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 16(%rsp,%r15,1), %rdx
  mulxq 0(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 8(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 64(%rsi), %ymm13
  mulxq 16(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 32(%rsp,%r15,1), %rdx
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 32(%r14), %r8, %r11
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq %ymm13, %ymm10, %ymm10
  mulxq 40(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsubq %ymm13, %ymm8, %ymm8
  mulxq 48(%r14), %r10, %r13
  movq 40(%rsp,%r15,1), %rdx
  vpaddq 96(%rsi), %ymm14, %ymm11
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpsubq 96(%rsi), %ymm9, %ymm9
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 48(%rsp,%r15,1), %rdx
  mulxq 32(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 40(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq 96(%rsi), %ymm10, %ymm10
  mulxq 48(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 64(%rsp,%r15,1), %rdx
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpermq $0xd2, %ymm9, %ymm9
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  mulxq 64(%r14), %r8, %r11
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpaddq %ymm9, %ymm6, %ymm0
  mulxq 72(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpermq $0xd2, %ymm10, %ymm10
  mulxq 80(%r14), %r10, %r13
  movq 72(%rsp,%r15,1), %rdx
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  vpaddq %ymm10, %ymm7, %ymm1
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  movq 80(%rsp,%r15,1), %rdx
  mulxq 64(%r14), %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  addq %rdx, %rdx
  mulxq 72(%r14), %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpermq $0xd2, %ymm11, %ymm11
  mulxq 80(%r14), %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  ret
  .p2align 4
Lu_open521gather0square0onwardsgather1:
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  mulxq -80(%r14), %r9, %r12
  vpaddq -32(%rsi), %ymm12, %ymm9
  vmovdqu 0(%rsi), %ymm13
  mulxq -96(%r14), %r10, %r13
  vpsrlq $6, %ymm13, %ymm13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  vpaddq %ymm13, %ymm9, %ymm9
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vmovdqu 64(%rsi), %ymm7
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  leaq 192(%rsi), %rsi
  vmovdqu -64(%rsi), %ymm6
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsrlq $6, %ymm6, %ymm6
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpsubq %ymm6, %ymm7, %ymm7
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq -32(%rsi), %ymm8, %ymm8
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  vpsubq 32(%rsi), %ymm10, %ymm10
  vpsubq 32(%rsi), %ymm8, %ymm8
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vmovdqu 64(%rsi), %ymm13
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm9, %ymm9
  vpaddq %ymm13, %ymm10, %ymm10
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq %ymm13, %ymm8, %ymm8
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  vpaddq 96(%rsi), %ymm14, %ymm11
  vpsubq 96(%rsi), %ymm9, %ymm9
  vpsubq 96(%rsi), %ymm10, %ymm10
  vpermq $0xd2, %ymm9, %ymm9
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
  ret
  .p2align 4
Lu_open521carryfactorssquare0:
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vpsrlq $58, %ymm2, %ymm3
  vpand %ymm15, %ymm2, %ymm2
  mulxq -80(%r14), %r9, %r12
  vpsrlq $58, %ymm1, %ymm4
  vpand %ymm15, %ymm1, %ymm1
  mulxq -96(%r14), %r10, %r13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  vpaddq %ymm4, %ymm2, %ymm2
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $58, %ymm0, %ymm4
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpand %ymm15, %ymm0, %ymm0
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpaddq %ymm4, %ymm1, %ymm1
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpermq $0xd2, %ymm3, %ymm3
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpsllvq Lu_constants+1088(%rip), %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsllq $3, %ymm0, %ymm3
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsllq $3, %ymm1, %ymm4
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsllq $3, %ymm2, %ymm5
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpaddq %ymm3, %ymm5, %ymm13
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vmovdqu %ymm13, -96(%rcx)
  vpaddq %ymm4, %ymm5, %ymm13
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu %ymm13, -64(%rcx)
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpaddq %ymm3, %ymm4, %ymm13
  vmovdqu %ymm13, -32(%rcx)
  vmovdqu %ymm3, 0(%rcx)
  vmovdqu %ymm4, 32(%rcx)
  vmovdqu %ymm5, 64(%rcx)
  ret
  .p2align 4
Lu_open521square0gather0square1onwardsgather1:
  rorxq $63, -88(%r14), %rbp
  rorxq $63, -80(%r14), %rdx
  vmovdqu -64(%rsi), %ymm8
  vpsrlq $6, %ymm8, %ymm8
  mulxq -80(%r14), %r9, %r12
  vpaddq -32(%rsi), %ymm12, %ymm9
  mulxq -96(%r14), %r10, %r13
  vmovdqu 0(%rsi), %ymm13
  mulxq %rbp, %r8, %r11
  movq -96(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsrlq $6, %ymm13, %ymm13
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -88(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -56(%r14), %rbp
  rorxq $63, -48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpaddq %ymm13, %ymm9, %ymm9
  mulxq -48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpaddq 32(%rsi), %ymm14, %ymm10
  mulxq -64(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vmovdqu 64(%rsi), %ymm7
  mulxq %rbp, %r8, %r11
  movq -64(%rsp,%r15,1), %rdx
  vpsrlq $6, %ymm7, %ymm7
  vpaddq 96(%rsi), %ymm8, %ymm8
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  leaq 192(%rsi), %rsi
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -56(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, -24(%r14), %rbp
  rorxq $63, -16(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vmovdqu -64(%rsi), %ymm6
  mulxq -16(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpsrlq $6, %ymm6, %ymm6
  mulxq -32(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsubq %ymm6, %ymm7, %ymm7
  mulxq %rbp, %r8, %r11
  movq -32(%rsp,%r15,1), %rdx
  vpsubq %ymm6, %ymm8, %ymm8
  vpaddq -32(%rsi), %ymm7, %ymm7
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq -32(%rsi), %ymm8, %ymm8
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq -24(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  leaq 192(%rdi), %rdi
  rorxq $63, 8(%r14), %rbp
  rorxq $63, 16(%r14), %rdx
  vpsubq -32(%rsi), %ymm9, %ymm9
  vmovdqu 0(%rsi), %ymm13
  vpsrlq $6, %ymm13, %ymm13
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 16(%r14), %r9, %r12
  vpsubq %ymm13, %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq 32(%rsi), %ymm9, %ymm9
  mulxq 0(%r14), %r10, %r13
  vpsubq 32(%rsi), %ymm10, %ymm10
  mulxq %rbp, %r8, %r11
  movq (%rsp,%r15,1), %rdx
  vpsubq 32(%rsi), %ymm8, %ymm8
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vmovdqu 64(%rsi), %ymm13
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 8(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, 40(%r14), %rbp
  rorxq $63, 48(%r14), %rdx
  movq %r9, -56(%rdi)
  movq %r12, -24(%rdi)
  vpsrlq $6, %ymm13, %ymm13
  mulxq 48(%r14), %r9, %r12
  movq %r10, -48(%rdi)
  movq %r13, -16(%rdi)
  vpsubq %ymm13, %ymm9, %ymm9
  mulxq 32(%r14), %r10, %r13
  movq %r8, -64(%rdi)
  movq %r11, -32(%rdi)
  vpaddq %ymm13, %ymm10, %ymm10
  mulxq %rbp, %r8, %r11
  movq 32(%rsp,%r15,1), %rdx
  vpsubq %ymm13, %ymm8, %ymm8
  vpaddq 96(%rsi), %ymm14, %ymm11
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsubq 96(%rsi), %ymm9, %ymm9
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 40(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  rorxq $63, 72(%r14), %rbp
  rorxq $63, 80(%r14), %rdx
  movq %r9, 8(%rdi)
  movq %r12, 40(%rdi)
  vpsubq 96(%rsi), %ymm10, %ymm10
  mulxq 80(%r14), %r9, %r12
  movq %r10, 16(%rdi)
  movq %r13, 48(%rdi)
  vpermq $0xd2, %ymm9, %ymm9
  mulxq 64(%r14), %r10, %r13
  movq %r8, 0(%rdi)
  movq %r11, 32(%rdi)
  vpsllvq Lu_constants+1088(%rip), %ymm9, %ymm9
  mulxq %rbp, %r8, %r11
  movq 64(%rsp,%r15,1), %rdx
  vpaddq %ymm9, %ymm6, %ymm0
  vpermq $0xd2, %ymm10, %ymm10
  mulxq %rdx, %rax, %rbx
  addq %rax, %r8
  adcq %rbx, %r11
  vpsllvq Lu_constants+1088(%rip), %ymm10, %ymm10
  mulxq %rbp, %rax, %rbx
  addq %rax, %r9
  adcq %rbx, %r12
  movq 72(%rsp,%r15,1), %rdx
  mulxq %rdx, %rax, %rbx
  addq %rax, %r10
  adcq %rbx, %r13
  movq %r8, 64(%rdi)
  movq %r11, 96(%rdi)
  movq %r9, 72(%rdi)
  movq %r12, 104(%rdi)
  movq %r10, 80(%rdi)
  movq %r13, 112(%rdi)
  vpaddq %ymm10, %ymm7, %ymm1
  vpermq $0xd2, %ymm11, %ymm11
  vpsllvq Lu_constants+1088(%rip), %ymm11, %ymm11
  vpaddq %ymm11, %ymm8, %ymm2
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
