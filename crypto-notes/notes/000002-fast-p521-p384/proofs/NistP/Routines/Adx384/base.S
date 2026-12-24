#include "fastp_asm.h"
FASTP_TEXT cut_text
  .p2align 4
Lfastp384_base_adx:
#@ stack 7744
  endbr64
  subq $7704, %rsp
  movq %r15, 1616(%rsp)
  movq %r14, 1624(%rsp)
  movq %r13, 1632(%rsp)
  movq %r12, 1640(%rsp)
  movq %rbp, 1648(%rsp)
  movq %rbx, 1656(%rsp)
  movq %rdi, 1664(%rsp)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  movq $0xecec196accc52973, %r14
  movq $0x581a0db248b0a77a, %r15
  movq $0xc7634d81f4372ddf, %rbx
  movq $0xffffffffffffffff, %rbp
  movq $0xffffffffffffffff, %rax
  movq $0xffffffffffffffff, %rcx
  subq %r8, %r14
  sbbq %r9, %r15
  sbbq %r10, %rbx
  sbbq %r11, %rbp
  sbbq %r12, %rax
  sbbq %r13, %rcx
  movl %r8d, %edi
  andl $1, %edi
  subq $1, %rdi
  movq %r8, %rdx
  cmovc %r14, %r8
  cmovc %rdx, %r14
  movq %r9, %rdx
  cmovc %r15, %r9
  cmovc %rdx, %r15
  movq %r10, %rdx
  cmovc %rbx, %r10
  cmovc %rdx, %rbx
  movq %r11, %rdx
  cmovc %rbp, %r11
  cmovc %rdx, %rbp
  movq %r12, %rdx
  cmovc %rax, %r12
  cmovc %rdx, %rax
  movq %r13, %rdx
  cmovc %rcx, %r13
  cmovc %rdx, %rcx
  movl $1, %edx
  shrdq $1, %r9, %r8
  movq %r8, 1680(%rsp)
  shrdq $1, %r10, %r9
  movq %r9, 1688(%rsp)
  shrdq $1, %r11, %r10
  movq %r10, 1696(%rsp)
  shrdq $1, %r12, %r11
  movq %r11, 1704(%rsp)
  shrdq $1, %r13, %r12
  movq %r12, 1712(%rsp)
  shrdq $1, %rdx, %r13
  movq %r13, 1720(%rsp)
  xorl %r8d, %r8d
  xorl %r9d, %r9d
  xorl %r10d, %r10d
  xorl %r11d, %r11d
  xorl %r12d, %r12d
  xorl %r13d, %r13d
  xorl %r14d, %r14d
  xorl %r15d, %r15d
  xorl %ebx, %ebx
  xorl %ebp, %ebp
  xorl %eax, %eax
  xorl %ecx, %ecx
  vpxor %xmm0, %xmm0, %xmm0
  vmovdqu %xmm0, 1728(%rsp)
  vmovq %rdi, %xmm15
  vpunpcklqdq %xmm15, %xmm15, %xmm15
  vpxor Lu_constants+2080(%rip), %xmm15, %xmm15
Lfastp384_base_adx_digits:
  vmovdqu 1680(%rsp), %xmm14
  vpshufb Lu_constants+2096(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2112(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vmovdqu %xmm0, %xmm12
  vpandn Lu_constants+2128(%rip), %xmm12, %xmm13
  vpshufb Lu_constants+2144(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2160(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2176(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2192(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2208(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2224(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2240(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2112(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2256(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2272(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2288(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2304(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2320(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2160(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+1040(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2336(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2208(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2352(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vmovdqu %xmm13, 1744(%rsp)
  vpxor %xmm15, %xmm12, %xmm12
  vpshufb Lu_constants+2144(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 1808(%rsp)
  vpshufb Lu_constants+2368(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 1824(%rsp)
  vpshufb Lu_constants+2384(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 1840(%rsp)
  vpshufb Lu_constants+2400(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 1856(%rsp)
  vpshufb Lu_constants+2416(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 1872(%rsp)
  vpshufb Lu_constants+2432(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 1888(%rsp)
  vpshufb Lu_constants+2448(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 1904(%rsp)
  vmovdqu 1692(%rsp), %xmm14
  vpshufb Lu_constants+2464(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2480(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vmovdqu %xmm0, %xmm12
  vpandn Lu_constants+2496(%rip), %xmm12, %xmm13
  vpshufb Lu_constants+2512(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2288(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2176(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2528(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2544(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2224(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2240(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2112(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2256(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2560(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2576(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2304(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2592(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2208(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+1040(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2608(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2624(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2352(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2432(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2160(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2640(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vmovdqu %xmm13, 1760(%rsp)
  vpxor %xmm15, %xmm12, %xmm12
  vpshufb Lu_constants+2144(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 1936(%rsp)
  vpshufb Lu_constants+2368(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 1952(%rsp)
  vpshufb Lu_constants+2384(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 1968(%rsp)
  vpshufb Lu_constants+2400(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 1984(%rsp)
  vpshufb Lu_constants+2416(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 2000(%rsp)
  vpshufb Lu_constants+2432(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 2016(%rsp)
  vpshufb Lu_constants+2448(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 2032(%rsp)
  vmovdqu 1705(%rsp), %xmm14
  vpshufb Lu_constants+2432(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2160(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vmovdqu %xmm0, %xmm12
  vpandn Lu_constants+2128(%rip), %xmm12, %xmm13
  vpshufb Lu_constants+2512(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2288(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2176(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2528(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2544(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2224(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2240(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2112(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2256(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2560(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2576(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2304(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2592(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2208(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+1040(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2608(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2624(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2352(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vmovdqu %xmm13, 1776(%rsp)
  vpxor %xmm15, %xmm12, %xmm12
  vpshufb Lu_constants+2144(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 2064(%rsp)
  vpshufb Lu_constants+2368(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 2080(%rsp)
  vpshufb Lu_constants+2384(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 2096(%rsp)
  vpshufb Lu_constants+2400(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 2112(%rsp)
  vpshufb Lu_constants+2416(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 2128(%rsp)
  vpshufb Lu_constants+2432(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 2144(%rsp)
  vpshufb Lu_constants+2448(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 2160(%rsp)
  vmovdqu 1716(%rsp), %xmm14
  vpshufb Lu_constants+2656(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2624(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vmovdqu %xmm0, %xmm12
  vpandn Lu_constants+2128(%rip), %xmm12, %xmm13
  vpshufb Lu_constants+2672(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2480(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2176(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2688(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2288(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2224(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2704(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2544(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2256(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2720(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2112(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2304(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2736(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2576(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+1040(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vpshufb Lu_constants+2336(%rip), %xmm14, %xmm0
  vmovdqu Lu_constants+2208(%rip), %xmm1
  vpand %xmm1, %xmm0, %xmm0
  vpcmpeqb %xmm1, %xmm0, %xmm0
  vpand Lu_constants+2352(%rip), %xmm0, %xmm0
  vpxor %xmm0, %xmm13, %xmm13
  vmovdqu %xmm13, 1792(%rsp)
  vpxor %xmm15, %xmm12, %xmm12
  vpshufb Lu_constants+2144(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 2192(%rsp)
  vpshufb Lu_constants+2368(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 2208(%rsp)
  vpshufb Lu_constants+2384(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 2224(%rsp)
  vpshufb Lu_constants+2400(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 2240(%rsp)
  vpshufb Lu_constants+2416(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 2256(%rsp)
  vpshufb Lu_constants+2432(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 2272(%rsp)
  vpshufb Lu_constants+2448(%rip), %xmm12, %xmm2
  vmovdqu %xmm2, 2288(%rsp)
Lfastp384_base_adx_rows:
  vmovdqu 1744(%rsp), %xmm0
  leaq Lu_base384x_table+0(%rip), %rdi
  leaq 2608(%rsp), %rsi
  leaq 1808(%rsp), %rdx
  call Lu_full384look4x14x384
  vmovdqu 1760(%rsp), %xmm0
  leaq Lu_base384x_table+6144(%rip), %rdi
  leaq 2512(%rsp), %rsi
  leaq 1936(%rsp), %rdx
  call Lu_full384look8x14x384
  vmovdqu 1776(%rsp), %xmm0
  leaq Lu_base384x_table+18432(%rip), %rdi
  leaq 2320(%rsp), %rsi
  leaq 2064(%rsp), %rdx
  call Lu_full384look4x14x384
  vmovdqu 1792(%rsp), %xmm0
  leaq Lu_base384x_table+24576(%rip), %rdi
  leaq 2416(%rsp), %rsi
  leaq 2192(%rsp), %rdx
  call Lu_full384look4x14x384
  leaq 2704(%rsp), %rax
  vmovq %rax, %xmm13
Lfastp384_base_adx_first:
  vmovq %xmm13, %rsi
  leaq 96(%rsi), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  vmovq %xmm13, %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 464(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  vmovq %xmm13, %rcx
  addq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  leaq 512(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  vmovq %xmm13, %rsi
  leaq 288(%rsi), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  vmovq %xmm13, %rcx
  leaq 192(%rcx), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 560(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  vmovq %xmm13, %rcx
  leaq 192(%rcx), %rcx
  addq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  leaq 608(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 464(%rsp), %rsi
  leaq 560(%rsp), %rcx
  call Lu_full384mul
  leaq 320(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  vmovq %xmm13, %rsi
  leaq 144(%rsi), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  vmovq %xmm13, %rcx
  leaq 48(%rcx), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 656(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  vmovq %xmm13, %rcx
  leaq 48(%rcx), %rcx
  movq $-1, %rdx
  stc
  adcq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  adcq $0, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 704(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 560(%rsp), %rsi
  leaq 656(%rsp), %rcx
  call Lu_full384mul
  leaq 560(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 320(%rsp), %rsi
  call Lu_full384sqr
  leaq 656(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  vmovq %xmm13, %rsi
  leaq 336(%rsi), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  vmovq %xmm13, %rcx
  leaq 240(%rcx), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 752(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  vmovq %xmm13, %rcx
  leaq 240(%rcx), %rcx
  movq $-1, %rdx
  stc
  adcq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  adcq $0, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 800(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 464(%rsp), %rsi
  leaq 752(%rsp), %rcx
  call Lu_full384mul
  leaq 464(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 320(%rsp), %rsi
  leaq 656(%rsp), %rcx
  call Lu_full384mul
  leaq 752(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 512(%rsp), %rsi
  leaq 656(%rsp), %rcx
  call Lu_full384mul
  leaq 512(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 608(%rsp), %rsi
  leaq 656(%rsp), %rcx
  call Lu_full384mul
  leaq 608(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 560(%rsp), %rsi
  leaq 512(%rsp), %r15
  call Lu_full384sqrless
  leaq 848(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 512(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 512(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 464(%rsp), %rsi
  leaq 608(%rsp), %r15
  call Lu_full384sqrless
  leaq 896(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 608(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 608(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 704(%rsp), %rsi
  leaq 752(%rsp), %rcx
  call Lu_full384mulwaits
  leaq 560(%rsp), %rsi
  leaq 512(%rsp), %rcx
  call Lu_full384mulwide
  leaq 512(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 800(%rsp), %rsi
  leaq 752(%rsp), %rcx
  call Lu_full384mulwaits
  leaq 464(%rsp), %rsi
  leaq 608(%rsp), %rcx
  call Lu_full384mulwide
  leaq 464(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  vmovq %xmm13, %rsi
  leaq -96(%rsi), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  addq %r8, %r8
  adcq %r9, %r9
  adcq %r10, %r10
  adcq %r11, %r11
  adcq %r12, %r12
  adcq %r13, %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  leaq 368(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  vmovq %xmm13, %rsi
  leaq -48(%rsi), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  movq $-1, %rdx
  stc
  adcq %r8, %r8
  adcq %r9, %r9
  adcq %r10, %r10
  adcq %r11, %r11
  adcq %r12, %r12
  adcq %r13, %r13
  adcq $0, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 416(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 368(%rsp), %rsi
  leaq 656(%rsp), %rcx
  call Lu_full384mul
  leaq 368(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 416(%rsp), %rsi
  leaq 752(%rsp), %rcx
  call Lu_full384mul
  leaq 416(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 848(%rsp), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 368(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 560(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 368(%rsp), %rcx
  addq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  leaq 608(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 896(%rsp), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 368(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 656(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 368(%rsp), %rcx
  addq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  leaq 704(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 560(%rsp), %rsi
  leaq 656(%rsp), %rcx
  call Lu_full384mul
  leaq 752(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 512(%rsp), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 416(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 800(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 416(%rsp), %rcx
  addq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  leaq 512(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 656(%rsp), %rsi
  leaq 800(%rsp), %rcx
  call Lu_full384mul
  leaq 656(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 752(%rsp), %rsi
  call Lu_full384sqr
  movl %r8d, %edx
  andl $1, %edx
  negq %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  sbbq %rdx, %rdx
  shrdq $1, %r9, %r8
  shrdq $1, %r10, %r9
  shrdq $1, %r11, %r10
  shrdq $1, %r12, %r11
  shrdq $1, %r13, %r12
  shrdq $1, %rdx, %r13
  leaq 800(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 320(%rsp), %rsi
  leaq 752(%rsp), %rcx
  call Lu_full384mul
  leaq 320(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 752(%rsp), %rsi
  leaq 800(%rsp), %rcx
  call Lu_full384mul
  leaq 752(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 608(%rsp), %rsi
  leaq 800(%rsp), %rcx
  call Lu_full384mul
  leaq 608(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 464(%rsp), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 416(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 848(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 416(%rsp), %rcx
  addq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  leaq 464(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 560(%rsp), %rsi
  leaq 848(%rsp), %rcx
  call Lu_full384mul
  leaq 560(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 656(%rsp), %rsi
  leaq 608(%rsp), %r15
  call Lu_full384sqrless
  leaq 128(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 608(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 608(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 704(%rsp), %rsi
  leaq 800(%rsp), %rcx
  call Lu_full384mul
  leaq 704(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 512(%rsp), %rsi
  leaq 752(%rsp), %rcx
  call Lu_full384mulwaits
  leaq 656(%rsp), %rsi
  leaq 608(%rsp), %rcx
  call Lu_full384mulwide
  leaq 176(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 560(%rsp), %rsi
  leaq 704(%rsp), %r15
  call Lu_full384sqrless
  leaq 224(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 704(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 512(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 464(%rsp), %rsi
  leaq 752(%rsp), %rcx
  call Lu_full384mulwaits
  leaq 560(%rsp), %rsi
  leaq 512(%rsp), %rcx
  call Lu_full384mulwide
  leaq 272(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movl $12, %eax
Lfastp384_base_adx_next:
  vmovq %rax, %xmm14
  vmovq %xmm13, %rax
  addq $384, %rax
  vmovq %rax, %xmm13
Lfastp384_base_adx_column:
  vmovq %xmm13, %rsi
  leaq 96(%rsi), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  vmovq %xmm13, %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 464(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  vmovq %xmm13, %rcx
  addq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  leaq 512(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  vmovq %xmm13, %rsi
  leaq 288(%rsi), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  vmovq %xmm13, %rcx
  leaq 192(%rcx), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 560(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  vmovq %xmm13, %rcx
  leaq 192(%rcx), %rcx
  addq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  leaq 608(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 224(%rsp), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 128(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 656(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 128(%rsp), %rcx
  addq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  leaq 704(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 464(%rsp), %rsi
  leaq 560(%rsp), %rcx
  call Lu_full384mul
  leaq 752(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 320(%rsp), %rsi
  leaq 656(%rsp), %rcx
  call Lu_full384mul
  leaq 800(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 752(%rsp), %rsi
  leaq 656(%rsp), %rcx
  call Lu_full384mul
  leaq 656(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 560(%rsp), %rsi
  leaq 800(%rsp), %rcx
  call Lu_full384mul
  leaq 560(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 464(%rsp), %rsi
  leaq 800(%rsp), %rcx
  call Lu_full384mul
  leaq 464(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 800(%rsp), %rsi
  leaq 752(%rsp), %rcx
  call Lu_full384mul
  leaq 320(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 656(%rsp), %rsi
  call Lu_full384sqr
  movl %r8d, %edx
  andl $1, %edx
  negq %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  sbbq %rdx, %rdx
  shrdq $1, %r9, %r8
  shrdq $1, %r10, %r9
  shrdq $1, %r11, %r10
  shrdq $1, %r12, %r11
  shrdq $1, %r13, %r12
  shrdq $1, %rdx, %r13
  leaq 800(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 272(%rsp), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 176(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 848(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 176(%rsp), %rcx
  addq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  leaq 896(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 752(%rsp), %rsi
  leaq 848(%rsp), %rcx
  call Lu_full384mul
  leaq 752(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 656(%rsp), %rsi
  leaq 800(%rsp), %rcx
  call Lu_full384mul
  leaq 656(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 704(%rsp), %rsi
  leaq 800(%rsp), %rcx
  call Lu_full384mul
  leaq 704(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 320(%rsp), %rsi
  call Lu_full384sqr
  leaq 800(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 752(%rsp), %rsi
  leaq 704(%rsp), %r15
  call Lu_full384sqrless
  leaq 368(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 704(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 704(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 320(%rsp), %rsi
  leaq 800(%rsp), %rcx
  call Lu_full384mul
  leaq 848(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 896(%rsp), %rsi
  leaq 656(%rsp), %rcx
  call Lu_full384mulwaits
  leaq 752(%rsp), %rsi
  leaq 704(%rsp), %rcx
  call Lu_full384mulwide
  leaq 416(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  vmovq %xmm13, %rsi
  leaq 144(%rsi), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  vmovq %xmm13, %rcx
  leaq 48(%rcx), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 656(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  vmovq %xmm13, %rcx
  leaq 48(%rcx), %rcx
  movq $-1, %rdx
  stc
  adcq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  adcq $0, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 704(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 560(%rsp), %rsi
  leaq 656(%rsp), %rcx
  call Lu_full384mul
  leaq 560(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 512(%rsp), %rsi
  leaq 800(%rsp), %rcx
  call Lu_full384mul
  leaq 512(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  vmovq %xmm13, %rsi
  leaq 336(%rsi), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  vmovq %xmm13, %rcx
  leaq 240(%rcx), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 656(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  vmovq %xmm13, %rcx
  leaq 240(%rcx), %rcx
  movq $-1, %rdx
  stc
  adcq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  adcq $0, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 752(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 464(%rsp), %rsi
  leaq 656(%rsp), %rcx
  call Lu_full384mul
  leaq 464(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 560(%rsp), %rsi
  leaq 512(%rsp), %r15
  call Lu_full384sqrless
  leaq 656(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 512(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 512(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 608(%rsp), %rsi
  leaq 800(%rsp), %rcx
  call Lu_full384mul
  leaq 608(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 704(%rsp), %rsi
  leaq 848(%rsp), %rcx
  call Lu_full384mulwaits
  leaq 560(%rsp), %rsi
  leaq 512(%rsp), %rcx
  call Lu_full384mulwide
  leaq 512(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 416(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 560(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 464(%rsp), %rsi
  leaq 608(%rsp), %r15
  call Lu_full384sqrless
  leaq 704(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 608(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 608(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 656(%rsp), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 368(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 800(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 368(%rsp), %rcx
  addq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  leaq 656(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 752(%rsp), %rsi
  leaq 848(%rsp), %rcx
  call Lu_full384mulwaits
  leaq 464(%rsp), %rsi
  leaq 608(%rsp), %rcx
  call Lu_full384mulwide
  leaq 464(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 416(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 608(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 704(%rsp), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 368(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 752(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 368(%rsp), %rcx
  addq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  leaq 704(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 800(%rsp), %rsi
  leaq 752(%rsp), %rcx
  call Lu_full384mul
  leaq 848(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 512(%rsp), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 416(%rsp), %rcx
  addq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  leaq 512(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 752(%rsp), %rsi
  leaq 560(%rsp), %rcx
  call Lu_full384mul
  leaq 560(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 848(%rsp), %rsi
  call Lu_full384sqr
  movl %r8d, %edx
  andl $1, %edx
  negq %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  sbbq %rdx, %rdx
  shrdq $1, %r9, %r8
  shrdq $1, %r10, %r9
  shrdq $1, %r11, %r10
  shrdq $1, %r12, %r11
  shrdq $1, %r13, %r12
  shrdq $1, %rdx, %r13
  leaq 752(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 320(%rsp), %rsi
  leaq 848(%rsp), %rcx
  call Lu_full384mul
  leaq 320(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 848(%rsp), %rsi
  leaq 752(%rsp), %rcx
  call Lu_full384mul
  leaq 848(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 656(%rsp), %rsi
  leaq 752(%rsp), %rcx
  call Lu_full384mul
  leaq 656(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 464(%rsp), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 416(%rsp), %rcx
  addq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  leaq 464(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 800(%rsp), %rsi
  leaq 608(%rsp), %rcx
  call Lu_full384mul
  leaq 608(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 560(%rsp), %rsi
  leaq 656(%rsp), %r15
  call Lu_full384sqrless
  leaq 128(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 656(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 656(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 704(%rsp), %rsi
  leaq 752(%rsp), %rcx
  call Lu_full384mul
  leaq 704(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 512(%rsp), %rsi
  leaq 848(%rsp), %rcx
  call Lu_full384mulwaits
  leaq 560(%rsp), %rsi
  leaq 656(%rsp), %rcx
  call Lu_full384mulwide
  leaq 176(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 608(%rsp), %rsi
  leaq 704(%rsp), %r15
  call Lu_full384sqrless
  leaq 224(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 704(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 512(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 464(%rsp), %rsi
  leaq 848(%rsp), %rcx
  call Lu_full384mulwaits
  leaq 608(%rsp), %rsi
  leaq 512(%rsp), %rcx
  call Lu_full384mulwide
  leaq 272(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  vmovq %xmm14, %rax
  decl %eax
  jne Lfastp384_base_adx_next
Lfastp384_base_adx_end:
  leaq 224(%rsp), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 128(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 464(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 128(%rsp), %rcx
  addq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  leaq 512(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 464(%rsp), %rsi
  call Lu_full384sqr
  movl %r8d, %edx
  andl $1, %edx
  negq %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  sbbq %rdx, %rdx
  shrdq $1, %r9, %r8
  shrdq $1, %r10, %r9
  shrdq $1, %r11, %r10
  shrdq $1, %r12, %r11
  shrdq $1, %r13, %r12
  shrdq $1, %rdx, %r13
  leaq 560(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 320(%rsp), %rsi
  leaq 464(%rsp), %rcx
  call Lu_full384mul
  leaq 320(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 464(%rsp), %rsi
  leaq 560(%rsp), %rcx
  call Lu_full384mul
  leaq 464(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 272(%rsp), %rsi
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 176(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 608(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  movq 0(,%rsi,1), %r8
  movq 8(,%rsi,1), %r9
  movq 16(,%rsi,1), %r10
  movq 24(,%rsi,1), %r11
  movq 32(,%rsi,1), %r12
  movq 40(,%rsi,1), %r13
  leaq 176(%rsp), %rcx
  addq 0(%rcx), %r8
  adcq 8(%rcx), %r9
  adcq 16(%rcx), %r10
  adcq 24(%rcx), %r11
  adcq 32(%rcx), %r12
  adcq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  movq %rdx, %rcx
  negq %rcx
  andq Lu_constants+832(%rip), %rdx
  addq %rdx, %r8
  adcq %rax, %r9
  adcq %rcx, %r10
  adcq $0, %r11
  adcq $0, %r12
  adcq $0, %r13
  leaq 656(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 512(%rsp), %rsi
  leaq 560(%rsp), %rcx
  call Lu_full384mul
  leaq 512(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 608(%rsp), %rsi
  leaq 512(%rsp), %r15
  call Lu_full384sqrless
  leaq 368(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 512(%rsp), %rcx
  subq 0(%rcx), %r8
  sbbq 8(%rcx), %r9
  sbbq 16(%rcx), %r10
  sbbq 24(%rcx), %r11
  sbbq 32(%rcx), %r12
  sbbq 40(%rcx), %r13
  sbbq %rdx, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  leaq (%rdx,%rdx,1), %rdi
  adcq %rax, %r8
  adcq %rcx, %r9
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  leaq 512(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  leaq 656(%rsp), %rsi
  leaq 464(%rsp), %rcx
  call Lu_full384mulwaits
  leaq 608(%rsp), %rsi
  leaq 512(%rsp), %rcx
  call Lu_full384mulwide
  leaq 416(%rsp), %rdi
  movq %r8, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  vmovq 1664(%rsp), %xmm0
  vmovq %xmm0, %rdi
  vmovdqu 368(%rsp), %xmm0
  vmovdqu %xmm0, (%rdi)
  vmovdqu 384(%rsp), %xmm0
  vmovdqu %xmm0, 16(%rdi)
  vmovdqu 400(%rsp), %xmm0
  vmovdqu %xmm0, 32(%rdi)
  vmovdqu 416(%rsp), %xmm0
  vmovdqu %xmm0, 48(%rdi)
  vmovdqu 432(%rsp), %xmm0
  vmovdqu %xmm0, 64(%rdi)
  vmovdqu 448(%rsp), %xmm0
  vmovdqu %xmm0, 80(%rdi)
  vmovdqu 320(%rsp), %xmm0
  vmovdqu %xmm0, 96(%rdi)
  vmovdqu 336(%rsp), %xmm0
  vmovdqu %xmm0, 112(%rdi)
  vmovdqu 352(%rsp), %xmm0
  vmovdqu %xmm0, 128(%rdi)
  vmovq 1616(%rsp), %xmm0
  vmovq %xmm0, %r15
  vmovq 1624(%rsp), %xmm0
  vmovq %xmm0, %r14
  vmovq 1632(%rsp), %xmm0
  vmovq %xmm0, %r13
  vmovq 1640(%rsp), %xmm0
  vmovq %xmm0, %r12
  vmovq 1648(%rsp), %xmm0
  vmovq %xmm0, %rbp
  vmovq 1656(%rsp), %xmm0
  vmovq %xmm0, %rbx
  addq $7704, %rsp
  ret
  .p2align 4
  .p2align 4
Lu_full384look4x14x384:
  vpxor Lu_constants+1096(%rip), %xmm0, %xmm1
  vpaddb Lu_constants+1024(%rip), %xmm1, %xmm1
  vmovdqu %xmm1, %xmm11
  vpxor Lu_constants+1040(%rip), %xmm0, %xmm1
  vpaddb Lu_constants+1024(%rip), %xmm1, %xmm1
  vmovdqu %xmm1, %xmm12
  vpxor Lu_constants+2352(%rip), %xmm0, %xmm1
  vpaddb Lu_constants+1024(%rip), %xmm1, %xmm1
  vmovdqu %xmm1, %xmm13
  vpxor Lu_constants+2752(%rip), %xmm0, %xmm1
  vpaddb Lu_constants+1024(%rip), %xmm1, %xmm1
  vmovdqu %xmm1, %xmm14
  leaq Lu_constants+2768(%rip), %rax
  movl $2, %r8d
Lu_full384look4x14x384_half:
  movl $6, %ecx
Lu_full384look4x14x384_word:
  vmovdqu 0(%rdi), %xmm0
  vpshufb %xmm11, %xmm0, %xmm0
  vmovdqu 128(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm0, %xmm0
  vmovdqu 256(%rdi), %xmm8
  vpshufb %xmm13, %xmm8, %xmm8
  vpor %xmm8, %xmm0, %xmm0
  vmovdqu 384(%rdi), %xmm8
  vpshufb %xmm14, %xmm8, %xmm8
  vpor %xmm8, %xmm0, %xmm0
  vmovdqu 16(%rdi), %xmm1
  vpshufb %xmm11, %xmm1, %xmm1
  vmovdqu 144(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm1, %xmm1
  vmovdqu 272(%rdi), %xmm8
  vpshufb %xmm13, %xmm8, %xmm8
  vpor %xmm8, %xmm1, %xmm1
  vmovdqu 400(%rdi), %xmm8
  vpshufb %xmm14, %xmm8, %xmm8
  vpor %xmm8, %xmm1, %xmm1
  vmovdqu 32(%rdi), %xmm2
  vpshufb %xmm11, %xmm2, %xmm2
  vmovdqu 160(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm2, %xmm2
  vmovdqu 288(%rdi), %xmm8
  vpshufb %xmm13, %xmm8, %xmm8
  vpor %xmm8, %xmm2, %xmm2
  vmovdqu 416(%rdi), %xmm8
  vpshufb %xmm14, %xmm8, %xmm8
  vpor %xmm8, %xmm2, %xmm2
  vmovdqu 48(%rdi), %xmm3
  vpshufb %xmm11, %xmm3, %xmm3
  vmovdqu 176(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm3, %xmm3
  vmovdqu 304(%rdi), %xmm8
  vpshufb %xmm13, %xmm8, %xmm8
  vpor %xmm8, %xmm3, %xmm3
  vmovdqu 432(%rdi), %xmm8
  vpshufb %xmm14, %xmm8, %xmm8
  vpor %xmm8, %xmm3, %xmm3
  vmovdqu 64(%rdi), %xmm4
  vpshufb %xmm11, %xmm4, %xmm4
  vmovdqu 192(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm4, %xmm4
  vmovdqu 320(%rdi), %xmm8
  vpshufb %xmm13, %xmm8, %xmm8
  vpor %xmm8, %xmm4, %xmm4
  vmovdqu 448(%rdi), %xmm8
  vpshufb %xmm14, %xmm8, %xmm8
  vpor %xmm8, %xmm4, %xmm4
  vmovdqu 80(%rdi), %xmm5
  vpshufb %xmm11, %xmm5, %xmm5
  vmovdqu 208(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm5, %xmm5
  vmovdqu 336(%rdi), %xmm8
  vpshufb %xmm13, %xmm8, %xmm8
  vpor %xmm8, %xmm5, %xmm5
  vmovdqu 464(%rdi), %xmm8
  vpshufb %xmm14, %xmm8, %xmm8
  vpor %xmm8, %xmm5, %xmm5
  vmovdqu 96(%rdi), %xmm6
  vpshufb %xmm11, %xmm6, %xmm6
  vmovdqu 224(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm6, %xmm6
  vmovdqu 352(%rdi), %xmm8
  vpshufb %xmm13, %xmm8, %xmm8
  vpor %xmm8, %xmm6, %xmm6
  vmovdqu 480(%rdi), %xmm8
  vpshufb %xmm14, %xmm8, %xmm8
  vpor %xmm8, %xmm6, %xmm6
  vmovdqu 112(%rdi), %xmm7
  vpshufb %xmm11, %xmm7, %xmm7
  vmovdqu 240(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm7, %xmm7
  vmovdqu 368(%rdi), %xmm8
  vpshufb %xmm13, %xmm8, %xmm8
  vpor %xmm8, %xmm7, %xmm7
  vmovdqu 496(%rdi), %xmm8
  vpshufb %xmm14, %xmm8, %xmm8
  vpor %xmm8, %xmm7, %xmm7
  vpunpckhbw %xmm1, %xmm0, %xmm8
  vpunpcklbw %xmm1, %xmm0, %xmm0
  vpunpckhbw %xmm3, %xmm2, %xmm1
  vpunpcklbw %xmm3, %xmm2, %xmm2
  vpunpckhbw %xmm5, %xmm4, %xmm3
  vpunpcklbw %xmm5, %xmm4, %xmm4
  vpunpckhbw %xmm7, %xmm6, %xmm5
  vpunpcklbw %xmm7, %xmm6, %xmm6
  vpunpckhwd %xmm2, %xmm0, %xmm9
  vpunpcklwd %xmm2, %xmm0, %xmm0
  vpunpckhwd %xmm6, %xmm4, %xmm2
  vpunpcklwd %xmm6, %xmm4, %xmm4
  vpunpckhwd %xmm1, %xmm8, %xmm6
  vpunpcklwd %xmm1, %xmm8, %xmm8
  vpunpckhwd %xmm5, %xmm3, %xmm1
  vpunpcklwd %xmm5, %xmm3, %xmm3
  vpunpckhdq %xmm4, %xmm0, %xmm10
  vpunpckldq %xmm4, %xmm0, %xmm0
  vpunpckhdq %xmm2, %xmm9, %xmm4
  vpunpckldq %xmm2, %xmm9, %xmm9
  vpunpckhdq %xmm3, %xmm8, %xmm2
  vpunpckldq %xmm3, %xmm8, %xmm8
  vpunpckhdq %xmm1, %xmm6, %xmm3
  vpunpckldq %xmm1, %xmm6, %xmm6
  vpxor 0(%rax), %xmm0, %xmm0
  vmovq %xmm0, 4992(%rsi)
  vmovhps %xmm0, 4608(%rsi)
  vpxor 16(%rax), %xmm10, %xmm10
  vmovq %xmm10, 4224(%rsi)
  vmovhps %xmm10, 3840(%rsi)
  vpxor 32(%rax), %xmm9, %xmm9
  vmovq %xmm9, 3456(%rsi)
  vmovhps %xmm9, 3072(%rsi)
  vpxor 48(%rax), %xmm4, %xmm4
  vmovq %xmm4, 2688(%rsi)
  vmovhps %xmm4, 2304(%rsi)
  vpxor 64(%rax), %xmm8, %xmm8
  vmovq %xmm8, 1920(%rsi)
  vmovhps %xmm8, 1536(%rsi)
  vpxor 80(%rax), %xmm2, %xmm2
  vmovq %xmm2, 1152(%rsi)
  vmovhps %xmm2, 768(%rsi)
  vpxor 96(%rax), %xmm6, %xmm6
  vmovq %xmm6, 384(%rsi)
  vmovhps %xmm6, 0(%rsi)
  addq $512, %rdi
  addq $8, %rsi
  decl %ecx
  jne Lu_full384look4x14x384_word
  movq %rdx, %rax
  decl %r8d
  jne Lu_full384look4x14x384_half
  ret
  .p2align 4
Lu_full384look8x14x384:
  vpxor Lu_constants+1096(%rip), %xmm0, %xmm1
  vpaddb Lu_constants+1024(%rip), %xmm1, %xmm1
  vmovdqu %xmm1, %xmm11
  vpxor Lu_constants+1040(%rip), %xmm0, %xmm1
  vpaddb Lu_constants+1024(%rip), %xmm1, %xmm1
  vmovdqu %xmm1, %xmm12
  vpxor Lu_constants+2352(%rip), %xmm0, %xmm1
  vpaddb Lu_constants+1024(%rip), %xmm1, %xmm1
  vmovdqu %xmm1, %xmm13
  vpxor Lu_constants+2752(%rip), %xmm0, %xmm1
  vpaddb Lu_constants+1024(%rip), %xmm1, %xmm1
  vmovdqu %xmm1, %xmm14
  vpxor Lu_constants+2640(%rip), %xmm0, %xmm1
  vpaddb Lu_constants+1024(%rip), %xmm1, %xmm1
  vmovdqu %xmm1, %xmm15
  vpxor Lu_constants+2896(%rip), %xmm0, %xmm1
  vpaddb Lu_constants+1024(%rip), %xmm1, %xmm1
  vmovdqu %xmm1, 8(%rsp)
  vpxor Lu_constants+2912(%rip), %xmm0, %xmm1
  vpaddb Lu_constants+1024(%rip), %xmm1, %xmm1
  vmovdqu %xmm1, 24(%rsp)
  vpxor Lu_constants+1024(%rip), %xmm0, %xmm1
  vpaddb Lu_constants+1024(%rip), %xmm1, %xmm1
  vmovdqu %xmm1, 40(%rsp)
  leaq Lu_constants+2768(%rip), %rax
  movl $2, %r8d
Lu_full384look8x14x384_half:
  movl $6, %ecx
Lu_full384look8x14x384_word:
  vmovdqu 0(%rdi), %xmm0
  vpshufb %xmm11, %xmm0, %xmm0
  vmovdqu 128(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm0, %xmm0
  vmovdqu 256(%rdi), %xmm8
  vpshufb %xmm13, %xmm8, %xmm8
  vpor %xmm8, %xmm0, %xmm0
  vmovdqu 384(%rdi), %xmm8
  vpshufb %xmm14, %xmm8, %xmm8
  vpor %xmm8, %xmm0, %xmm0
  vmovdqu 512(%rdi), %xmm8
  vpshufb %xmm15, %xmm8, %xmm8
  vpor %xmm8, %xmm0, %xmm0
  vmovdqu 640(%rdi), %xmm8
  vpshufb 8(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm0, %xmm0
  vmovdqu 768(%rdi), %xmm8
  vpshufb 24(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm0, %xmm0
  vmovdqu 896(%rdi), %xmm8
  vpshufb 40(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm0, %xmm0
  vmovdqu 16(%rdi), %xmm1
  vpshufb %xmm11, %xmm1, %xmm1
  vmovdqu 144(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm1, %xmm1
  vmovdqu 272(%rdi), %xmm8
  vpshufb %xmm13, %xmm8, %xmm8
  vpor %xmm8, %xmm1, %xmm1
  vmovdqu 400(%rdi), %xmm8
  vpshufb %xmm14, %xmm8, %xmm8
  vpor %xmm8, %xmm1, %xmm1
  vmovdqu 528(%rdi), %xmm8
  vpshufb %xmm15, %xmm8, %xmm8
  vpor %xmm8, %xmm1, %xmm1
  vmovdqu 656(%rdi), %xmm8
  vpshufb 8(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm1, %xmm1
  vmovdqu 784(%rdi), %xmm8
  vpshufb 24(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm1, %xmm1
  vmovdqu 912(%rdi), %xmm8
  vpshufb 40(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm1, %xmm1
  vmovdqu 32(%rdi), %xmm2
  vpshufb %xmm11, %xmm2, %xmm2
  vmovdqu 160(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm2, %xmm2
  vmovdqu 288(%rdi), %xmm8
  vpshufb %xmm13, %xmm8, %xmm8
  vpor %xmm8, %xmm2, %xmm2
  vmovdqu 416(%rdi), %xmm8
  vpshufb %xmm14, %xmm8, %xmm8
  vpor %xmm8, %xmm2, %xmm2
  vmovdqu 544(%rdi), %xmm8
  vpshufb %xmm15, %xmm8, %xmm8
  vpor %xmm8, %xmm2, %xmm2
  vmovdqu 672(%rdi), %xmm8
  vpshufb 8(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm2, %xmm2
  vmovdqu 800(%rdi), %xmm8
  vpshufb 24(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm2, %xmm2
  vmovdqu 928(%rdi), %xmm8
  vpshufb 40(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm2, %xmm2
  vmovdqu 48(%rdi), %xmm3
  vpshufb %xmm11, %xmm3, %xmm3
  vmovdqu 176(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm3, %xmm3
  vmovdqu 304(%rdi), %xmm8
  vpshufb %xmm13, %xmm8, %xmm8
  vpor %xmm8, %xmm3, %xmm3
  vmovdqu 432(%rdi), %xmm8
  vpshufb %xmm14, %xmm8, %xmm8
  vpor %xmm8, %xmm3, %xmm3
  vmovdqu 560(%rdi), %xmm8
  vpshufb %xmm15, %xmm8, %xmm8
  vpor %xmm8, %xmm3, %xmm3
  vmovdqu 688(%rdi), %xmm8
  vpshufb 8(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm3, %xmm3
  vmovdqu 816(%rdi), %xmm8
  vpshufb 24(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm3, %xmm3
  vmovdqu 944(%rdi), %xmm8
  vpshufb 40(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm3, %xmm3
  vmovdqu 64(%rdi), %xmm4
  vpshufb %xmm11, %xmm4, %xmm4
  vmovdqu 192(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm4, %xmm4
  vmovdqu 320(%rdi), %xmm8
  vpshufb %xmm13, %xmm8, %xmm8
  vpor %xmm8, %xmm4, %xmm4
  vmovdqu 448(%rdi), %xmm8
  vpshufb %xmm14, %xmm8, %xmm8
  vpor %xmm8, %xmm4, %xmm4
  vmovdqu 576(%rdi), %xmm8
  vpshufb %xmm15, %xmm8, %xmm8
  vpor %xmm8, %xmm4, %xmm4
  vmovdqu 704(%rdi), %xmm8
  vpshufb 8(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm4, %xmm4
  vmovdqu 832(%rdi), %xmm8
  vpshufb 24(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm4, %xmm4
  vmovdqu 960(%rdi), %xmm8
  vpshufb 40(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm4, %xmm4
  vmovdqu 80(%rdi), %xmm5
  vpshufb %xmm11, %xmm5, %xmm5
  vmovdqu 208(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm5, %xmm5
  vmovdqu 336(%rdi), %xmm8
  vpshufb %xmm13, %xmm8, %xmm8
  vpor %xmm8, %xmm5, %xmm5
  vmovdqu 464(%rdi), %xmm8
  vpshufb %xmm14, %xmm8, %xmm8
  vpor %xmm8, %xmm5, %xmm5
  vmovdqu 592(%rdi), %xmm8
  vpshufb %xmm15, %xmm8, %xmm8
  vpor %xmm8, %xmm5, %xmm5
  vmovdqu 720(%rdi), %xmm8
  vpshufb 8(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm5, %xmm5
  vmovdqu 848(%rdi), %xmm8
  vpshufb 24(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm5, %xmm5
  vmovdqu 976(%rdi), %xmm8
  vpshufb 40(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm5, %xmm5
  vmovdqu 96(%rdi), %xmm6
  vpshufb %xmm11, %xmm6, %xmm6
  vmovdqu 224(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm6, %xmm6
  vmovdqu 352(%rdi), %xmm8
  vpshufb %xmm13, %xmm8, %xmm8
  vpor %xmm8, %xmm6, %xmm6
  vmovdqu 480(%rdi), %xmm8
  vpshufb %xmm14, %xmm8, %xmm8
  vpor %xmm8, %xmm6, %xmm6
  vmovdqu 608(%rdi), %xmm8
  vpshufb %xmm15, %xmm8, %xmm8
  vpor %xmm8, %xmm6, %xmm6
  vmovdqu 736(%rdi), %xmm8
  vpshufb 8(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm6, %xmm6
  vmovdqu 864(%rdi), %xmm8
  vpshufb 24(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm6, %xmm6
  vmovdqu 992(%rdi), %xmm8
  vpshufb 40(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm6, %xmm6
  vmovdqu 112(%rdi), %xmm7
  vpshufb %xmm11, %xmm7, %xmm7
  vmovdqu 240(%rdi), %xmm8
  vpshufb %xmm12, %xmm8, %xmm8
  vpor %xmm8, %xmm7, %xmm7
  vmovdqu 368(%rdi), %xmm8
  vpshufb %xmm13, %xmm8, %xmm8
  vpor %xmm8, %xmm7, %xmm7
  vmovdqu 496(%rdi), %xmm8
  vpshufb %xmm14, %xmm8, %xmm8
  vpor %xmm8, %xmm7, %xmm7
  vmovdqu 624(%rdi), %xmm8
  vpshufb %xmm15, %xmm8, %xmm8
  vpor %xmm8, %xmm7, %xmm7
  vmovdqu 752(%rdi), %xmm8
  vpshufb 8(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm7, %xmm7
  vmovdqu 880(%rdi), %xmm8
  vpshufb 24(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm7, %xmm7
  vmovdqu 1008(%rdi), %xmm8
  vpshufb 40(%rsp), %xmm8, %xmm8
  vpor %xmm8, %xmm7, %xmm7
  vpunpckhbw %xmm1, %xmm0, %xmm8
  vpunpcklbw %xmm1, %xmm0, %xmm0
  vpunpckhbw %xmm3, %xmm2, %xmm1
  vpunpcklbw %xmm3, %xmm2, %xmm2
  vpunpckhbw %xmm5, %xmm4, %xmm3
  vpunpcklbw %xmm5, %xmm4, %xmm4
  vpunpckhbw %xmm7, %xmm6, %xmm5
  vpunpcklbw %xmm7, %xmm6, %xmm6
  vpunpckhwd %xmm2, %xmm0, %xmm9
  vpunpcklwd %xmm2, %xmm0, %xmm0
  vpunpckhwd %xmm6, %xmm4, %xmm2
  vpunpcklwd %xmm6, %xmm4, %xmm4
  vpunpckhwd %xmm1, %xmm8, %xmm6
  vpunpcklwd %xmm1, %xmm8, %xmm8
  vpunpckhwd %xmm5, %xmm3, %xmm1
  vpunpcklwd %xmm5, %xmm3, %xmm3
  vpunpckhdq %xmm4, %xmm0, %xmm10
  vpunpckldq %xmm4, %xmm0, %xmm0
  vpunpckhdq %xmm2, %xmm9, %xmm4
  vpunpckldq %xmm2, %xmm9, %xmm9
  vpunpckhdq %xmm3, %xmm8, %xmm2
  vpunpckldq %xmm3, %xmm8, %xmm8
  vpunpckhdq %xmm1, %xmm6, %xmm3
  vpunpckldq %xmm1, %xmm6, %xmm6
  vpxor 0(%rax), %xmm0, %xmm0
  vmovq %xmm0, 4992(%rsi)
  vmovhps %xmm0, 4608(%rsi)
  vpxor 16(%rax), %xmm10, %xmm10
  vmovq %xmm10, 4224(%rsi)
  vmovhps %xmm10, 3840(%rsi)
  vpxor 32(%rax), %xmm9, %xmm9
  vmovq %xmm9, 3456(%rsi)
  vmovhps %xmm9, 3072(%rsi)
  vpxor 48(%rax), %xmm4, %xmm4
  vmovq %xmm4, 2688(%rsi)
  vmovhps %xmm4, 2304(%rsi)
  vpxor 64(%rax), %xmm8, %xmm8
  vmovq %xmm8, 1920(%rsi)
  vmovhps %xmm8, 1536(%rsi)
  vpxor 80(%rax), %xmm2, %xmm2
  vmovq %xmm2, 1152(%rsi)
  vmovhps %xmm2, 768(%rsi)
  vpxor 96(%rax), %xmm6, %xmm6
  vmovq %xmm6, 384(%rsi)
  vmovhps %xmm6, 0(%rsi)
  addq $1024, %rdi
  addq $8, %rsi
  decl %ecx
  jne Lu_full384look8x14x384_word
  movq %rdx, %rax
  decl %r8d
  jne Lu_full384look8x14x384_half
  ret
  .p2align 4
Lu_full384mul:
  movq 0(,%rcx,1), %rdx
  mulxq 0(%rsi), %r8, %r9
  mulxq 16(%rsi), %rax, %r11
  xorl %ebp, %ebp
  mulxq 8(%rsi), %rbx, %r10
  adcq %rbx, %r9
  mulxq 32(%rsi), %rbx, %r13
  adcq %rax, %r10
  mulxq 24(%rsi), %rdi, %r12
  adcq %rdi, %r11
  movq %r8, 8(%rsp)
  adcq %rbx, %r12
  mulxq 40(%rsi), %rax, %r14
  adcq %rax, %r13
  adcq %rbp, %r14
  movq 8(%rcx,%rbp,1), %rdx
  mulxq 0(%rsi), %rdi, %rbx
  xorl %ebp, %ebp
  adcxq %rdi, %r9
  mulxq 8(%rsi), %r8, %rax
  adoxq %rbx, %r8
  mulxq 16(%rsi), %rdi, %rbx
  adcxq %r8, %r10
  adoxq %rax, %rdi
  adcxq %rdi, %r11
  movq %r9, 16(%rsp)
  mulxq 24(%rsi), %r8, %rax
  adoxq %rbx, %r8
  mulxq 32(%rsi), %rdi, %rbx
  adcxq %r8, %r12
  adoxq %rax, %rdi
  mulxq 40(%rsi), %r8, %r15
  adoxq %rbx, %r8
  adcxq %rdi, %r13
  adoxq %rbp, %r15
  adcq %r8, %r14
  adcq %rbp, %r15
  movq 16(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 8(%rsi), %r8, %rax
  mulxq 0(%rsi), %rdi, %r9
  adoxq %r9, %r8
  adcxq %rdi, %r10
  mulxq 16(%rsi), %rdi, %r9
  adcxq %r8, %r11
  adoxq %rax, %rdi
  adcxq %rdi, %r12
  mulxq 24(%rsi), %r8, %rax
  adoxq %r9, %r8
  movq %r10, 24(%rsp)
  adcxq %r8, %r13
  mulxq 32(%rsi), %rdi, %r9
  adoxq %rax, %rdi
  adcxq %rdi, %r14
  mulxq 40(%rsi), %r8, %rbx
  adoxq %r9, %r8
  adoxq %rbp, %rbx
  adcq %r8, %r15
  adcq %rbp, %rbx
  movq 24(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 8(%rsi), %r9, %rax
  mulxq 0(%rsi), %rdi, %r10
  adoxq %r10, %r9
  adcxq %rdi, %r11
  mulxq 16(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %r9, %r12
  mulxq 24(%rsi), %r9, %rax
  adoxq %r10, %r9
  adcxq %rdi, %r13
  mulxq 32(%rsi), %rdi, %r10
  adcxq %r9, %r14
  mulxq 40(%rsi), %r9, %r8
  adoxq %rax, %rdi
  adoxq %r10, %r9
  adoxq %rbp, %r8
  adcxq %rdi, %r15
  adcq %r9, %rbx
  adcq %rbp, %r8
  movq 32(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %r10
  adcxq %rdi, %r12
  mulxq 8(%rsi), %rax, %rdi
  adoxq %r10, %rax
  adcxq %rax, %r13
  mulxq 16(%rsi), %r10, %rax
  adoxq %rdi, %r10
  adcxq %r10, %r14
  mulxq 24(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %rdi, %r15
  mulxq 32(%rsi), %rax, %rdi
  adoxq %r10, %rax
  mulxq 40(%rsi), %r10, %r9
  adoxq %rdi, %r10
  adoxq %rbp, %r9
  movq 40(%rcx,%rbp,1), %rdx
  adcxq %rax, %rbx
  adcq %r10, %r8
  adcq %rbp, %r9
  mulxq 0(%rsi), %rdi, %rcx
  xorl %ebp, %ebp
  adcxq %rdi, %r13
  mulxq 8(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r14
  mulxq 16(%rsi), %rcx, %rax
  adoxq %rdi, %rcx
  adcxq %rcx, %r15
  mulxq 24(%rsi), %rdi, %rcx
  adoxq %rax, %rdi
  adcxq %rdi, %rbx
  mulxq 32(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  mulxq 40(%rsi), %rcx, %r10
  adoxq %rdi, %rcx
  adcxq %rax, %r8
  adoxq %rbp, %r10
  adcq %rcx, %r9
  leaq 1(%rbp), %rdi
  adcq %rbp, %r10
  jmp Lu_full384reduce
  .p2align 4
Lu_full384mulwaits:
  movq 0(,%rcx,1), %rdx
  xorl %ebp, %ebp
  mulxq 8(%rsi), %rbx, %r10
  mulxq 0(%rsi), %r8, %r9
  adcq %rbx, %r9
  mulxq 16(%rsi), %rax, %r11
  adcq %rax, %r10
  mulxq 24(%rsi), %rdi, %r12
  adcq %rdi, %r11
  mulxq 32(%rsi), %rbx, %r13
  adcq %rbx, %r12
  mulxq 40(%rsi), %rax, %r14
  movq %r8, 32(%rsp)
  movq 8(%rcx,%rbp,1), %rdx
  adcq %rax, %r13
  adcq %rbp, %r14
  mulxq 8(%rsi), %r8, %rax
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %rbx
  adoxq %rbx, %r8
  adcxq %rdi, %r9
  mulxq 16(%rsi), %rdi, %rbx
  adoxq %rax, %rdi
  adcxq %r8, %r10
  mulxq 24(%rsi), %r8, %rax
  adoxq %rbx, %r8
  movq %r9, 40(%rsp)
  adcxq %rdi, %r11
  mulxq 32(%rsi), %rdi, %rbx
  adoxq %rax, %rdi
  adcxq %r8, %r12
  mulxq 40(%rsi), %r8, %r15
  adcxq %rdi, %r13
  adoxq %rbx, %r8
  adoxq %rbp, %r15
  adcq %r8, %r14
  adcq %rbp, %r15
  movq 16(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %r9
  mulxq 8(%rsi), %r8, %rax
  adoxq %r9, %r8
  adcxq %rdi, %r10
  adcxq %r8, %r11
  mulxq 16(%rsi), %rdi, %r9
  adoxq %rax, %rdi
  adcxq %rdi, %r12
  mulxq 24(%rsi), %r8, %rax
  adoxq %r9, %r8
  mulxq 32(%rsi), %rdi, %r9
  adcxq %r8, %r13
  adoxq %rax, %rdi
  mulxq 40(%rsi), %r8, %rbx
  adoxq %r9, %r8
  adcxq %rdi, %r14
  movq 24(%rcx,%rbp,1), %rdx
  adoxq %rbp, %rbx
  adcq %r8, %r15
  mulxq 8(%rsi), %r9, %rax
  adcq %rbp, %rbx
  xorl %ebp, %ebp
  movq %r10, 48(%rsp)
  mulxq 0(%rsi), %rdi, %r10
  adoxq %r10, %r9
  adcxq %rdi, %r11
  adcxq %r9, %r12
  mulxq 16(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  mulxq 24(%rsi), %r9, %rax
  adcxq %rdi, %r13
  adoxq %r10, %r9
  adcxq %r9, %r14
  mulxq 40(%rsi), %r9, %r8
  mulxq 32(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adoxq %r10, %r9
  movq 32(%rcx,%rbp,1), %rdx
  adcxq %rdi, %r15
  adoxq %rbp, %r8
  adcq %r9, %rbx
  adcq %rbp, %r8
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %r10
  adcxq %rdi, %r12
  mulxq 8(%rsi), %rax, %rdi
  adoxq %r10, %rax
  adcxq %rax, %r13
  mulxq 16(%rsi), %r10, %rax
  adoxq %rdi, %r10
  adcxq %r10, %r14
  mulxq 24(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %rdi, %r15
  mulxq 32(%rsi), %rax, %rdi
  adoxq %r10, %rax
  adcxq %rax, %rbx
  mulxq 40(%rsi), %r10, %r9
  adoxq %rdi, %r10
  movq 40(%rcx,%rbp,1), %rdx
  adoxq %rbp, %r9
  adcq %r10, %r8
  adcq %rbp, %r9
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %rcx
  adcxq %rdi, %r13
  mulxq 8(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r14
  mulxq 16(%rsi), %rcx, %rax
  adoxq %rdi, %rcx
  adcxq %rcx, %r15
  movq %r13, 72(%rsp)
  mulxq 24(%rsi), %rdi, %rcx
  movq %r15, 88(%rsp)
  adoxq %rax, %rdi
  adcxq %rdi, %rbx
  mulxq 32(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  movq %rbx, 96(%rsp)
  mulxq 40(%rsi), %rcx, %r10
  movq %r14, 80(%rsp)
  adoxq %rdi, %rcx
  movq %r12, 64(%rsp)
  movq %r11, 56(%rsp)
  adoxq %rbp, %r10
  adcxq %rax, %r8
  movq %r8, 104(%rsp)
  adcq %rcx, %r9
  movq %r9, 112(%rsp)
  adcq %rbp, %r10
  movq %r10, 120(%rsp)
  ret
  .p2align 4
Lu_full384mulwide:
  xorl %ebp, %ebp
  movq 0(,%rcx,1), %rdx
  mulxq 0(%rsi), %r8, %r9
  mulxq 8(%rsi), %rbx, %r10
  adcxq %rbx, %r9
  adoxq 32(%rsp), %r8
  mulxq 16(%rsi), %rax, %r11
  adcxq %rax, %r10
  adoxq 40(%rsp), %r9
  mulxq 24(%rsi), %rdi, %r12
  movq %r8, 8(%rsp)
  mulxq 32(%rsi), %rbx, %r13
  adoxq 48(%rsp), %r10
  adcxq %rdi, %r11
  adoxq 56(%rsp), %r11
  adcxq %rbx, %r12
  mulxq 40(%rsi), %rax, %r14
  adoxq 64(%rsp), %r12
  adcxq %rax, %r13
  movq 8(%rcx,%rbp,1), %rdx
  mulxq 0(%rsi), %rdi, %rbx
  adoxq 72(%rsp), %r13
  mulxq 8(%rsi), %r8, %rax
  adoxq %rbp, %r14
  adcq %rbp, %r14
  xorl %ebp, %ebp
  adoxq %rbx, %r8
  adcxq %rdi, %r9
  adcxq %r8, %r10
  mulxq 16(%rsi), %rdi, %rbx
  adoxq %rax, %rdi
  adcxq %rdi, %r11
  mulxq 24(%rsi), %r8, %rax
  adoxq %rbx, %r8
  mulxq 32(%rsi), %rdi, %rbx
  adoxq %rax, %rdi
  movq %r9, 16(%rsp)
  adcxq %r8, %r12
  mulxq 40(%rsi), %r8, %r15
  adoxq %rbx, %r8
  adoxq %rbp, %r15
  adcxq %rdi, %r13
  adcq %r8, %r14
  adcq %rbp, %r15
  movq 16(%rcx,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %r9
  mulxq 8(%rsi), %r8, %rax
  adoxq %r9, %r8
  adcxq %rdi, %r10
  adcxq %r8, %r11
  mulxq 16(%rsi), %rdi, %r9
  adoxq %rax, %rdi
  mulxq 24(%rsi), %r8, %rax
  adcxq %rdi, %r12
  adoxq %r9, %r8
  mulxq 32(%rsi), %rdi, %r9
  adoxq %rax, %rdi
  adcxq %r8, %r13
  mulxq 40(%rsi), %r8, %rbx
  adoxq %r9, %r8
  adcxq %rdi, %r14
  adoxq %rbp, %rbx
  adcq %r8, %r15
  movq 24(%rcx,%rbp,1), %rdx
  adcq %rbp, %rbx
  xorl %ebp, %ebp
  movq %r10, 24(%rsp)
  mulxq 0(%rsi), %rdi, %r10
  mulxq 8(%rsi), %r9, %rax
  adoxq %r10, %r9
  adcxq %rdi, %r11
  mulxq 16(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %r9, %r12
  adcxq %rdi, %r13
  mulxq 24(%rsi), %r9, %rax
  adoxq %r10, %r9
  mulxq 32(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %r9, %r14
  mulxq 40(%rsi), %r9, %r8
  adoxq %r10, %r9
  adoxq %rbp, %r8
  adcxq %rdi, %r15
  movq 32(%rcx,%rbp,1), %rdx
  adcq %r9, %rbx
  adcq %rbp, %r8
  xorl %ebp, %ebp
  mulxq 0(%rsi), %rdi, %r10
  adcxq %rdi, %r12
  mulxq 8(%rsi), %rax, %rdi
  adoxq %r10, %rax
  adcxq %rax, %r13
  mulxq 16(%rsi), %r10, %rax
  adoxq %rdi, %r10
  adcxq %r10, %r14
  mulxq 24(%rsi), %rdi, %r10
  adoxq %rax, %rdi
  adcxq %rdi, %r15
  mulxq 32(%rsi), %rax, %rdi
  adoxq %r10, %rax
  mulxq 40(%rsi), %r10, %r9
  adoxq %rdi, %r10
  adcxq %rax, %rbx
  adoxq %rbp, %r9
  adcq %r10, %r8
  adcq %rbp, %r9
  movq 40(%rcx,%rbp,1), %rdx
  mulxq 0(%rsi), %rdi, %rcx
  xorl %ebp, %ebp
  adcxq %rdi, %r13
  mulxq 8(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r14
  mulxq 16(%rsi), %rcx, %rax
  adoxq %rdi, %rcx
  adcxq %rcx, %r15
  mulxq 24(%rsi), %rdi, %rcx
  adoxq %rax, %rdi
  adcxq %rdi, %rbx
  mulxq 32(%rsi), %rax, %rdi
  adoxq %rcx, %rax
  adcxq %rax, %r8
  mulxq 40(%rsi), %rcx, %r10
  adoxq %rdi, %rcx
  adoxq %rbp, %r10
  adcq %rcx, %r9
  adcq %rbp, %r10
  addq 80(%rsp), %r14
  adcq 88(%rsp), %r15
  adcq 96(%rsp), %rbx
  adcq 104(%rsp), %r8
  adcq 112(%rsp), %r9
  adcq 120(%rsp), %r10
  adcq %rbp, %rbp
  leaq 1(%rbp), %rdi
  jmp Lu_full384reduce
  .p2align 4
Lu_full384sqr:
  movq 0(,%rsi,1), %rdx
  mulxq 8(%rsi), %rcx, %rdi
  mulxq 24(%rsi), %r9, %r12
  xorl %ebp, %ebp
  mulxq 32(%rsi), %r8, %r13
  mulxq 40(%rsi), %rax, %r14
  mulxq 16(%rsi), %r10, %r11
  adcq %r10, %rdi
  movq 8(%rsi,%rbp,1), %rdx
  mulxq 16(%rsi), %rbx, %r10
  adcq %r9, %r11
  adcq %r8, %r12
  mulxq 24(%rsi), %r9, %r8
  adcq %rax, %r13
  adcq %rbp, %r14
  xorl %ebp, %ebp
  adcxq %rbx, %r11
  adoxq %r10, %r9
  adcxq %r9, %r12
  mulxq 32(%rsi), %rax, %rbx
  adoxq %r8, %rax
  mulxq 40(%rsi), %r10, %r15
  adoxq %rbx, %r10
  adoxq %rbp, %r15
  adcxq %rax, %r13
  adcq %r10, %r14
  adcq %rbp, %r15
  movq 16(%rsi,%rbp,1), %rdx
  xorl %ebp, %ebp
  mulxq 24(%rsi), %r10, %r9
  mulxq 32(%rsi), %r8, %rax
  adoxq %r9, %r8
  adcxq %r10, %r13
  mulxq 40(%rsi), %r10, %rbx
  adoxq %rax, %r10
  adcxq %r8, %r14
  adoxq %rbp, %rbx
  adcq %r10, %r15
  adcq %rbp, %rbx
  movq 24(%rsi,%rbp,1), %rdx
  mulxq 32(%rsi), %r10, %r9
  xorl %ebp, %ebp
  adcxq %r10, %r15
  mulxq 40(%rsi), %rax, %r8
  adoxq %r9, %rax
  adoxq %rbp, %r8
  adcq %rax, %rbx
  movq 32(%rsi,%rbp,1), %rdx
  adcq %rbp, %r8
  xorl %ebp, %ebp
  mulxq 40(%rsi), %r10, %r9
  adcq %r10, %r8
  adcq %rbp, %r9
  xorl %r10d, %r10d
  xorl %eax, %eax
  movq (%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  movq %rax, 8(%rsp)
  adcxq %rcx, %rcx
  adoxq %rbp, %rcx
  adcxq %rdi, %rdi
  adcxq %r11, %r11
  adcxq %r12, %r12
  adcxq %r13, %r13
  movq %rcx, 16(%rsp)
  movq 8(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %rdi
  adoxq %rbp, %r11
  movq 16(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  movq 24(%rsi,%r10,1), %rdx
  adoxq %rax, %r12
  adoxq %rbp, %r13
  mulxq %rdx, %rax, %rbp
  adcxq %r14, %r14
  adoxq %rax, %r14
  adcxq %r15, %r15
  movq 32(%rsi,%r10,1), %rdx
  adcxq %rbx, %rbx
  adoxq %rbp, %r15
  movq %rdi, 24(%rsp)
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %rbx
  movq 40(%rsi,%r10,1), %rdx
  adcxq %r8, %r8
  adoxq %rbp, %r8
  adcxq %r9, %r9
  adcxq %r10, %r10
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %r9
  adoxq %rbp, %r10
  xorl %ebp, %ebp
  leaq 1(%rbp), %rdi
  jmp Lu_full384reduce
  .p2align 4
Lu_full384sqrless:
  movq 0(,%rsi,1), %rdx
  movl $0xffffffff, %eax
  mulxq 8(%rsi), %rbx, %r10
  subq 0(%r15), %rax
  movq %rax, 8(%rsp)
  movq $-1, %r11
  movq $-1, %r13
  mulxq 16(%rsi), %r9, %r8
  movq Lu_constants+1000(%rip), %rcx
  sbbq 8(%r15), %rcx
  movq $-2, %rdi
  movq $-1, %r12
  sbbq 16(%r15), %rdi
  sbbq 24(%r15), %r11
  sbbq 32(%r15), %r12
  sbbq 40(%r15), %r13
  xorl %ebp, %ebp
  adcxq %rbx, %rcx
  adoxq %r10, %r9
  adcxq %r9, %rdi
  mulxq 24(%rsi), %rax, %rbx
  adoxq %r8, %rax
  adcxq %rax, %r11
  mulxq 40(%rsi), %r8, %r14
  mulxq 32(%rsi), %r10, %r9
  adoxq %rbx, %r10
  adcxq %r10, %r12
  adoxq %r9, %r8
  adoxq %rbp, %r14
  adcq %r8, %r13
  movq 8(%rsi,%rbp,1), %rdx
  adcq %rbp, %r14
  mulxq 16(%rsi), %rbx, %r10
  xorl %ebp, %ebp
  mulxq 24(%rsi), %r9, %r8
  adoxq %r10, %r9
  adcxq %rbx, %r11
  mulxq 32(%rsi), %rax, %rbx
  adoxq %r8, %rax
  adcxq %r9, %r12
  adcxq %rax, %r13
  mulxq 40(%rsi), %r10, %r15
  adoxq %rbx, %r10
  adoxq %rbp, %r15
  adcq %r10, %r14
  movq 16(%rsi,%rbp,1), %rdx
  adcq %rbp, %r15
  xorl %ebp, %ebp
  mulxq 24(%rsi), %r10, %r9
  adcxq %r10, %r13
  mulxq 32(%rsi), %r8, %rax
  adoxq %r9, %r8
  mulxq 40(%rsi), %r10, %rbx
  adoxq %rax, %r10
  adcxq %r8, %r14
  adoxq %rbp, %rbx
  adcq %r10, %r15
  movq 24(%rsi,%rbp,1), %rdx
  adcq %rbp, %rbx
  mulxq 32(%rsi), %r10, %r9
  xorl %ebp, %ebp
  mulxq 40(%rsi), %rax, %r8
  adoxq %r9, %rax
  movq 32(%rsi,%rbp,1), %rdx
  adcxq %r10, %r15
  adoxq %rbp, %r8
  adcq %rax, %rbx
  adcq %rbp, %r8
  xorl %ebp, %ebp
  mulxq 40(%rsi), %r10, %r9
  adcq %r10, %r8
  adcq %rbp, %r9
  xorl %r10d, %r10d
  movq (%rsi,%r10,1), %rdx
  xorl %eax, %eax
  mulxq %rdx, %rax, %rbp
  adcxq 8(%rsp), %rax
  adoxq 8(%rsp), %rax
  adcxq %rcx, %rcx
  adoxq %rbp, %rcx
  movq %rcx, 16(%rsp)
  movq %rax, 8(%rsp)
  adcxq %rdi, %rdi
  adcxq %r11, %r11
  adcxq %r12, %r12
  adcxq %r13, %r13
  adcxq %r14, %r14
  adcxq %r15, %r15
  adcxq %rbx, %rbx
  adcxq %r8, %r8
  movq 8(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  movq 16(%rsi,%r10,1), %rdx
  adoxq %rax, %rdi
  adoxq %rbp, %r11
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %r12
  adoxq %rbp, %r13
  movq 24(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %r14
  adoxq %rbp, %r15
  movq %rdi, 24(%rsp)
  movq 32(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  adoxq %rax, %rbx
  adoxq %rbp, %r8
  movq 40(%rsi,%r10,1), %rdx
  mulxq %rdx, %rax, %rbp
  adcxq %r9, %r9
  adcxq %r10, %r10
  adoxq %rax, %r9
  adoxq %rbp, %r10
  xorl %ebp, %ebp
  leaq 1(%rbp), %rdi
  jmp Lu_full384reduce
  .p2align 4
Lu_full384reduce:
  addq %r8, %r11
  movq %rbp, %rcx
  adcq %r9, %r12
  adcq %r10, %r13
  adcq %r9, %r14
  adcq %r10, %r15
  adcq $0, %rcx
  movq %r8, %rax
  shlq $32, %rax
  shldq $32, %r10, %rbp
  shldq $32, %r9, %r10
  shldq $32, %r8, %r9
  subq %rax, %r11
  sbbq %r9, %rax
  sbbq %r10, %r9
  sbbq %rbp, %r10
  sbbq $0, %rbp
  addq %r8, %r9
  adcq %rdi, %r10
  adcq $0, %rbp
  addq %rax, %r12
  adcq %r9, %r13
  adcq %r10, %r14
  movq %r14, %rax
  adcq %rbp, %r15
  movl $0, %ebp
  movq %r14, %r8
  movq %r15, %r9
  adcq %rcx, %rbx
  adcq $0, %rbp
  movq %rbx, %r10
  addq 8(%rsp), %r8
  adcq 16(%rsp), %r9
  adcq 24(%rsp), %r10
  movq $-1, %rdx
  movq %rbp, %rcx
  adcq %r15, %r11
  adcq %rbx, %r12
  adcq $0, %rcx
  shlq $32, %rax
  movq %rbp, %rdi
  shldq $32, %rbx, %rbp
  shldq $32, %r15, %rbx
  shldq $32, %r14, %r15
  subq %rax, %r8
  sbbq %r15, %rax
  sbbq %rbx, %r15
  sbbq %rbp, %rbx
  sbbq $0, %rbp
  addq %r14, %r15
  adcq %rdi, %rbx
  adcq $0, %rbp
  addq %rax, %r9
  adcq %r15, %r10
  adcq %rbx, %r11
  adcq %rbp, %r12
  adcq %rcx, %r13
  adcq $0, %rdx
  movl %edx, %eax
  andnq %rdx, %rax, %rcx
  adcq %rax, %r8
  adcq %rcx, %r9
  leaq (%rdx,%rdx,1), %rdi
  adcq %rdi, %r10
  adcq %rdx, %r11
  adcq %rdx, %r12
  adcq %rdx, %r13
  ret
FASTP_RODATA small_data3361
  .p2align 6, 0x0
Lu_base384x_table:
  .quad 0x2978a3ebb5c4d3c0, 0xd6d67fc73a428bb8
  .quad 0x53bcbb1325bdbe48, 0xf87c5a180e0c3eca
  .quad 0x94ad25f0a950a037, 0x42b3c83631f5754b
  .quad 0x3043288cadd59d8e, 0x538ee74d6da491de
  .quad 0x31016c29061ff129, 0xe237bb693f608c51
  .quad 0x71f5d8e1b05ef8cf, 0xce42ee1a7ab88090
  .quad 0xfa0c5f8013870bb5, 0xc0e76b9941a2de0a
  .quad 0xafa0415c798953e6, 0x1e25426db6edd86d
  .quad 0x4148229bbad87388, 0x6707a91a4eb579e1
  .quad 0x7173988aee40233e, 0xdb304c94f3252fbe
  .quad 0x7573bce9c0b3cc0d, 0x1f523bdef6deeb64
  .quad 0x67967fadaa4d652c, 0x5c1692ab0e6ae803
  .quad 0x55c4fa83f8f76273, 0x42fa156d51ed6da0
  .quad 0x7c4dcc431173ae39, 0xf4abdbacf8a502fa
  .quad 0x167455bc587e12dc, 0xeedd19e93612d77c
  .quad 0x3b2ad8139ab18f4e, 0x311167babd8bf0d
  .quad 0xfa72e9f336c85838, 0x2617d5325b99584d
  .quad 0xb465e7d5b43d86b9, 0x789c0a14c2f5fc4d
  .quad 0xfef50a79a4b96727, 0x9f216e02b51565cf
  .quad 0x42fdc66cae55340, 0x86be8e0704288091
  .quad 0x4db27f6dc8fd2c57, 0xe945e7bd579b7b02
  .quad 0x5e0f88eb00968052, 0x70b78d83ed41d678
  .quad 0xa81891e97932a218, 0xee39230b43c44380
  .quad 0x160c4f9c47ef447a, 0xb426439281fd1268
  .quad 0xa678e396d6724496, 0x2bb200b688c696ed
  .quad 0xade210b7d8f72a2b, 0x6bf3a913995f09b6
  .quad 0x67ce01327d48d5d0, 0xb97f0eb68dc7c992
  .quad 0x717e40609c36c55e, 0x66a02c213867aa01
  .quad 0x8f5e9f48c86ef8d0, 0xa6ab05b4488e7a19
  .quad 0x68d92cf1139b71a9, 0xd34deb7244c495a7
  .quad 0x7fb5d6801219005, 0x347c9f182e2b57ea
  .quad 0xaf79f18d34300358, 0xbafc56588c4e6989
  .quad 0x45d2eb1919a9fa51, 0xcad2aa88cdf7fcd3
  .quad 0x18b597a03f3dd456, 0x6f43f694bc2944c2
  .quad 0x870648b2df064b9, 0x1358d8c9274135c5
  .quad 0x758449e3b5e8ba00, 0x456f68724dcc2cb5
  .quad 0x4aa9e4675891e960, 0xa8a710c5acfb6e1c
  .quad 0x5245d7643c940c62, 0x1be44a7883e997de
  .quad 0x599e3ad1a8023af7, 0x844d8273017ff38c
  .quad 0xc3898341c8cb67eb, 0x166c51da93e512a
  .quad 0xb30517bfd5c94189, 0xe0d188109e837e1b
  .quad 0x54713977ff00bf35, 0xf783c4d869459f01
  .quad 0x9295c973bcefb582, 0xf756e672b12cc69c
  .quad 0x1e66cd944f54dcaa, 0x9dfbda362e5e5b9b
  .quad 0x25edf806a0115329, 0x691dc8749b211191
  .quad 0xea6952d70d1ba934, 0x2285664d28a7100a
  .quad 0xbc277f93b463cdbc, 0x54ee041bb4ede360
  .quad 0xd859d916f505d3e9, 0xe670b31c9fa2667a
  .quad 0xb8e3445e79e6a03b, 0xe5647c27fe907b54
  .quad 0x403313d28d8a3ce1, 0x4656d1d41c915e3f
  .quad 0x888177b49b05d528, 0x539a293ec1f9ad44
  .quad 0xd2b71ceb787b5c16, 0x1bf66894202b0e35
  .quad 0xb3cd93fe123aafbc, 0x4a05d93831d4c206
  .quad 0xeca490ce1fec19f8, 0xa5d4f23419b4e69e
  .quad 0xd869768c9b5c0a6e, 0xe10238678ccde58a
  .quad 0xd5eb6274aa69ab76, 0xc00e504e89ca7cc7
  .quad 0x46242953207d39ec, 0x296123fe37920c0b
  .quad 0x4238fc5b99e033c3, 0x8bea60e50631030d
  .quad 0x551fb84d7b0d6964, 0xd1b22d4c85fbde1c
  .quad 0x33710127260cbb94, 0x6a95edf662c5be85
  .quad 0x7f3ce4633cdef5ec, 0xe6f244e66b177d02
  .quad 0x8080d0db4e274271, 0xad6433567736aac3
  .quad 0x96bed9e214bca251, 0x493dbfc99f88ee2b
  .quad 0x79082d54d1c4bbc0, 0x2598f9d780310c8e
  .quad 0xb7d11785d016852a, 0x31631e9d65759921
  .quad 0xed19cd02030f6dff, 0x7efaf18d36f2f87
  .quad 0x4ec05c5e52ca576c, 0xa18358c3080c54a3
  .quad 0xf4ea8233b551512, 0xa7cd3860317170b2
  .quad 0x6565d4a2e24855ca, 0xbab95e6ad63ed994
  .quad 0x75f53efdea5ec106, 0x17f891df9a3a4ec5
  .quad 0x62233aa25fb31f68, 0xfae3d2ca4c579fe3
  .quad 0x200e8c57ba0445ef, 0x6b5c8610b9962215
  .quad 0xd9fdaa2102b21664, 0x2dad20f1e5e241e0
  .quad 0xb6a814997bda7395, 0x95c91fa28f664e11
  .quad 0x8b1534b298fbf1d2, 0xf18861ab7739bd79
  .quad 0x5fb011eb0d2cf0e7, 0xef9f832831635a95
  .quad 0x3a07fe4e26e5af49, 0x61935e9352722913
  .quad 0x495c91bfdd61cbc7, 0x6dcd681d239f074f
  .quad 0xe170ffdfbfbc964f, 0xcecd1bb4f4a808cf
  .quad 0x8c193077f8f70805, 0xab11ca019714cd02
  .quad 0x9e05d9798ffcb0a9, 0x17124a637ad08ace
  .quad 0x28e3a29a436cd6ae, 0x68e484263aedaf01
  .quad 0xc7434bdf85864dc9, 0x58afc47121f877b9
  .quad 0xaa4073f4acd87402, 0x79446682c6ae8153
  .quad 0x4f214997df7b58f, 0xa69f807c3f6ba7ec
  .quad 0xe90ab8e2d56189a8, 0xb46a15e84d446d0e
  .quad 0xec15cfc23deea70b, 0x740dfe7b94b5a450
  .quad 0x732f499bcf124fc7, 0xc66a8fbe3e8f5a80
  .quad 0x973973736b360107, 0xb7ca5f8b0ff65094
  .quad 0xee3ca3a2e47d4319, 0xd538cb93afdcb599
  .quad 0x53aa5d74ff038b4a, 0x16cede300eebcb6f
  .quad 0xdc8d35db861df5c0, 0xa1f0cc488004fbc4
  .quad 0xda4e4d8c74f709f2, 0x7b95c911f11502fb
  .quad 0x6cf5570ba8e591cd, 0xbc03e63533acd0fd
  .quad 0x99021969d940250c, 0xf142764705d74c2f
  .quad 0xd7e81d10410bc53d, 0x7ae69bad575ea166
  .quad 0x2d00cf444bd65010, 0x9daab7be6919daa4
  .quad 0x6a2e19d201024be3, 0x68d42d0785d2f9c7
  .quad 0x66490f6a611e06e0, 0xeec6f21c1f22cd79
  .quad 0xd67c7da72cf9401d, 0x971f4549563e19c4
  .quad 0x7639f094c78b75a3, 0x5440010a4a86eb2d
  .quad 0xd61b8480dc6d45d8, 0xfb46777c42cf7995
  .quad 0x6a0c3fd991c15cdd, 0xc6320ba6e4546618
  .quad 0x58dc2172319f4fd2, 0xf323002b412469b1
  .quad 0x217a05fed94a0e0e, 0x9867e18a0aaa3c04
  .quad 0xdfb8a5f8c7c7390e, 0xb5e6cb3ce05b863a
  .quad 0xabd4c486fa5b7cfa, 0x52e2d63a3f1c792d
  .quad 0xfcacb9b0f000b9a4, 0xbec21cbef18c4602
  .quad 0xcb5894000e4a2d10, 0x50799793502a96f9
  .quad 0x89b02428bbafe162, 0x7fce3ab5f9c803f9
  .quad 0xc5e3b5d44c7f8f8a, 0xac449f34cce5e08e
  .quad 0x92f6b0d1be8d8ee4, 0xd9ac288afc4feb3c
  .quad 0x6c3686642cafe8b7, 0x96c4320f3d5cfefb
  .quad 0x5ed7eaf632a4983b, 0x5867caeb2c1ba178
  .quad 0x9acb8ff03ae3f3cd, 0x8ed944196e3b020e
  .quad 0xde88ad23b9a40e6d, 0x4ce74ab32671e147
  .quad 0xe3ad41aa68175b81, 0x2997ed7ab9681ab1
  .quad 0xdc0d725aff4d5fb, 0xa303c6a4f1bfe59a
  .quad 0xc44c5a12f82da9fb, 0xbe1bc47229f1ed42
  .quad 0xeeb2b9c26748771, 0xd2e339ccc806819d
  .quad 0xed3cdecd33f07d07, 0x1ed1c6d2e32c71f8
  .quad 0xf71ea4ba8be79040, 0xba0fc6d7268ece40
  .quad 0x6fa47434786f1a68, 0xe9eee03c6f579911
  .quad 0x6c21b3653d93aa33, 0x5430fe2f8fee4bb9
  .quad 0xdb4d07c18927f9f9, 0xca67d3456f19c750
  .quad 0x929e6922ab0ea8e5, 0x290a54a3a0797e16
  .quad 0x2c7ff016f52540a0, 0xc51b38490742518
  .quad 0xd536e8ad8b616953, 0xc303ee0f58e24470
  .quad 0x9995505573277436, 0xb7933bf275f70ca8
  .quad 0xff4403e9514bb1c1, 0x224d133efafb2fe3
  .quad 0x130c952ad748e260, 0x221afa6f57d48cff
  .quad 0x7a51dd5fc5d6381c, 0xa63d3413b5c69d2
  .quad 0xc307be65f2bbfbf9, 0xdac9f3fafc8f9050
  .quad 0x3a511be27df1b82, 0x5452d46869cad371
  .quad 0x988550c2b037e30f, 0xd2cdac3c0a710526
  .quad 0xafc9b7ef692e3b9e, 0xa771330bb73c0bee
  .quad 0xd0cea8e31744e4c, 0xa08cbd2751471cc4
  .quad 0x838fd04965a083f1, 0x2b907e0066befcba
  .quad 0xb7ea297db7c5ade5, 0x871b02769e8bf917
  .quad 0xf9a431ff50766c3d, 0xdee634d14a1f72c2
  .quad 0x60c1cd0b61a483fc, 0x26eb40e6506ac449
  .quad 0xda9a7a2c317c014, 0xd83e5612f32cec3
  .quad 0x887c74c485333aa9, 0x8064c558b8161378
  .quad 0xcb1d12301da1a5fa, 0x9b3c4234581e8ced
  .quad 0xd9970ae7dbcff7e0, 0xe4a382e96df28635
  .quad 0xfb54cd7c6ea4fd10, 0x2a0a456a179e8168
  .quad 0xf449e2b1dcf3c0bd, 0xae501a55f3ac6cd3
  .quad 0x150a9d4bdb15acff, 0x8e46835352cb0596
  .quad 0xaea381f476fb9315, 0xcc515a5af4b6a62f
  .quad 0x4d21b47ff8442169, 0xdabce63265c4788b
  .quad 0x90b7a09dc76d684f, 0x106eb5d78cb45376
  .quad 0x35fd4da621ec2bc2, 0xa58e129926af5fe9
  .quad 0x130ee6d3de46831c, 0xeb26dc50df0905e8
  .quad 0x687f6fa98bb4e412, 0xf89bc54db8d1786b
  .quad 0x8a31487c6e6a392, 0xa085ec0e07e35953
  .quad 0xfaeadc7f2bf56875, 0x8c4d9d60a49ae52b
  .quad 0xbeae0b3fd03f2b3, 0x1ee1295f82e937d3
  .quad 0xad7c4f76629f3f72, 0xbee751310b30a94a
  .quad 0x9fc495127060707e, 0xdbc8bb7ec82544b
  .quad 0x55d8625026165fce, 0x3e2030913684d8b7
  .quad 0x3e2061eff551acef, 0x2558fa9adfa9e2c5
  .quad 0xd4449a49b406d02b, 0x5b562bce46d155b8
  .quad 0x5a6c3928d60aed60, 0x48fafb635b187948
  .quad 0xfd4aacb8e7f88ec5, 0xb16b5fc0857f8e9
  .quad 0xd6a4064431c3ee39, 0xdc17616ae192c445
  .quad 0x57aa54af8c40a9de, 0xf93410edf7e49e55
  .quad 0x6e6f8dcc1206ecc4, 0xc0c34adcca67e0b3
  .quad 0xf85cb887b6264a0f, 0xf599e3a630b260b5
  .quad 0x25b30efee726c802, 0x15b1c78015823742
  .quad 0xdd40499ae6fd70a, 0xc3ca9e15d70a8f94
  .quad 0xe73b771429411dd6, 0xcea9e1585279a2a3
  .quad 0x48c7b38eecec8c03, 0x3307dc5048ef5685
  .quad 0xcfca4e11daf64651, 0x1268fe78a9a2d3db
  .quad 0x48c0f83fec79026, 0xc289ff21b3dac70
  .quad 0x1d2f49318646b9ec, 0x2b00ad7b8406a04f
  .quad 0xdc58d450a75fcc2b, 0xca64e65b8ededcc
  .quad 0x3b61df27beeb99cb, 0x1beeab3de1b52857
  .quad 0xc37ed803d5daffd, 0x1cd94e700c527331
  .quad 0x8d1205e3acf998cf, 0xa3975ff5e15fff60
  .quad 0x3b4850d98c4f88b1, 0x784d7952f7b5b956
  .quad 0xf6d5868ca2f825b5, 0x55c1aa4af8d8103b
  .quad 0xa4a4e3b4eb60f314, 0x3fdb771584c59921
  .quad 0x86c0f51dc4421be8, 0xf5f2d3529aad3182
  .quad 0xbf56aca720406716, 0x8521da1c104262f0
  .quad 0xf0c2ddd6eab18f2d, 0x67a5fa4141d4c94b
  .quad 0x1f97cc8efada09e6, 0xdd18712740c70b21
  .quad 0x9e989b76b4330357, 0x6e87b931b63c9eee
  .quad 0x70099299614f4718, 0x9910afac2b21c06b
  .quad 0x78567cbf05ac3a1c, 0x5a52b4d51f3484b9
  .quad 0xabc6387dc0733630, 0xb8cd66e81e073678
  .quad 0x56848cf535eec412, 0xe9dcd7be4f808035
  .quad 0xb5d22bdcfd47578, 0x669b436833eb4433
  .quad 0xea3a23eb3e72c5ee, 0x3dc3e5e2b5a9160c
  .quad 0x6c857bb993cc28d3, 0x1b52ef9b00d6a41a
  .quad 0x30cc7eb26904d19b, 0x34dad1061947cff9
  .quad 0xa5432480b7ee1c0d, 0x2b19f513d7eaa0
  .quad 0x33987cdd9a4f456b, 0xcd4ec37c10118991
  .quad 0xd78078ed55b1046, 0x3dd9736d529151e2
  .quad 0xeab8d25d9e2d8c63, 0x984b3ca7bdc1c342
  .quad 0xcdb8f296bb89fec1, 0x127f26d6d46ac9f5
  .quad 0x823c849cfdaae4f5, 0xab2c150d5b5e0cae
  .quad 0xdeb426f07b4adcc4, 0x44385bb9ace4c905
  .quad 0xc414b354d0db47d6, 0x1155f5eeb61dbf80
  .quad 0x12d567eaaa4e2fc2, 0x8ce197992e94b0e9
  .quad 0xe8473a758e65c05, 0x46907b6c4d536ff0
  .quad 0xf8843f29d0c9424d, 0xdf23f2a4a2bc0d20
  .quad 0x7f28e762930e5c84, 0x2df1e7a052487d66
  .quad 0x9a534f097c69816d, 0x28e7d1c4111ec43a
  .quad 0x5780c0842b4587fb, 0xeb814081d1500055
  .quad 0x283f00de7de119af, 0x85c840368dc4d095
  .quad 0xeae6b33380388fe5, 0x9491b07af9f49f4f
  .quad 0xc3213e322a310689, 0x514c37db8e9a3209
  .quad 0x826ed835984841d8, 0x440bc8d9aa44c73f
  .quad 0x76b9fd8452e64d9f, 0xe21ec6a6b78c3267
  .quad 0x6f821486efb9d935, 0xca7decc4af45bf4d
  .quad 0x4662dade783073fb, 0x28b1f1d404772efc
  .quad 0xb973e86b058946b4, 0x7ec68868052f0649
  .quad 0x14c0bb6c8d4591d2, 0x335982fe553944ca
  .quad 0xa511d5478d6a399d, 0xe6d21d370ab8a121
  .quad 0xb078eb3cf0481a84, 0x22526083076c1c29
  .quad 0x1401e5fa56b96184, 0xd4ac00c0fd8d8948
  .quad 0xe747d51e33b46517, 0x4b3c1cdc0531d27b
  .quad 0x996924dbac26adde, 0xe7551523ec79ad88
  .quad 0x7e8ca394c9e84b2e, 0xc0bed7a7b787d413
  .quad 0x7c535b1a8af9530a, 0x4617609831179ff8
  .quad 0x4f4f5d3dabc105de, 0x4f1053228327b35f
  .quad 0x955762acbd72025e, 0xa58873146be5c321
  .quad 0x313ca7a46057be7b, 0x36451deb020ea84d
  .quad 0xe60771c3bae03c38, 0xd2ce3f29e64d13a5
  .quad 0x8c473f322ac1d851, 0x30cab6c67d35feb0
  .quad 0xc2bf72eedd713188, 0xdd04aabfd78b0d55
  .quad 0xe82a92018dd11c52, 0xab862e0d77a73dd9
  .quad 0x2c1a8914ab99f593, 0xbd750e2f96b9eabb
  .quad 0xd23a069575f4d7f5, 0xfb989284b8ddaa4a
  .quad 0x99aca8bbd27976ff, 0x251c7e503a430781
  .quad 0xd6d40357a7160ee8, 0xb75460dedaf2deac
  .quad 0xeddad64370ded284, 0xaff1887c381d7a2d
  .quad 0x82870a41f6ed06b1, 0xaeb3b778961dba9b
  .quad 0xabc3c69514d610bd, 0xf77078b69e557496
  .quad 0x80c4b93ba6dd0d89, 0x44c58a015524f131
  .quad 0xca3cfac3b041c4d3, 0x5aa6b76ac5f4f8ce
  .quad 0xd14fa0d0e33389c1, 0xc31767cd2da514ef
  .quad 0xf7945bddfaa7f9f4, 0xd28e621c9b0ddb2f
  .quad 0x5c3e8a88e9d035ed, 0x3b9073dd85fbe75f
  .quad 0x57826dae743bc13c, 0xff8c953d8ab02d83
  .quad 0x29dd523b5d70ea10, 0x7f54964cb9cd1792
  .quad 0x361d801f2f906d85, 0x487f5880e24779a9
  .quad 0x157d5a32db0d4265, 0xa0622b16eda6f9c6
  .quad 0xda78ab54b93fdc19, 0x1d7749b84f26fb2c
  .quad 0x9040b18fe4a27884, 0x4891bed655902a81
  .quad 0x58c2689472a749f7, 0x7c2d7b4b2b76f743
  .quad 0xaa9eb9c662129e9d, 0x1c7a1571da131a2f
  .quad 0xbd00f575801d87e9, 0xa159a6b766554c98
  .quad 0x4bbce4836c41a298, 0xf014633fa025891b
  .quad 0x7daf7c4e3542c070, 0x1c7dfaf997e6f0fa
  .quad 0x60481ee9e00b7663, 0xa0fa94fecfb13583
  .quad 0xe776a5fac73ae9c8, 0x52a253f2c95071f6
  .quad 0x2f5a92a58dcac03d, 0x5a2e0bc511ab6459
  .quad 0xeb4883fedcd0c702, 0x23ff7e9ca6f7dfc1
  .quad 0xe25bb4010b71de84, 0x4de7900512a93afd
  .quad 0x3034c6af9e36e5e1, 0x777e0e051e0554ae
  .quad 0x77c7d408979e15bf, 0xcd1263163500d5d8
  .quad 0x1a2383f1fe8226e2, 0xa2926a9b8b80ba73
  .quad 0xfe1d00a318d7a040, 0xedc41db1eaccfb9
  .quad 0x55b7f97ad369e848, 0xbd21f1ad338539d3
  .quad 0x1c889b30a568436f, 0x5e26e9489f83b312
  .quad 0xd74831cdb7f6bec4, 0x2b6036c1a8cb1960
  .quad 0xd2372adf5d4af91c, 0xda41013a1a89f751
  .quad 0xd7fa9f1c4081d7be, 0x5aa523dc09535238
  .quad 0x31919af7b9a3fbec, 0xf08ea7e807020ac4
  .quad 0x333eb59bd87df108, 0xe01345e158e0d5ce
  .quad 0x1e24d72b6cbe77fc, 0xf7840872022f33e2
  .quad 0x7d1dd14ad4141d67, 0xcc5b38dd6360d2e6
  .quad 0x65b13a3124d9a4, 0x9a0b574f0d1dbc01
  .quad 0x29ba0750238a7318, 0xb526b8075c873b8e
  .quad 0xa5423dfd639551a3, 0x4e41554a75ad4042
  .quad 0xaebe804eb3756a5a, 0xbf704e792582dc9e
  .quad 0x7238738f2311509c, 0x1d20195ed1fd993a
  .quad 0x791b3cb20bc00e76, 0x16ffbada7f162a9e
  .quad 0xa5e54289ef1ecf79, 0x8a885b5995e44060
  .quad 0x47fc16620c23043e, 0xbdac49c39d767b79
  .quad 0x62f1d6d7c8a344e9, 0xcfe6564930d70821
  .quad 0x7ed37a82c9801772, 0xbfff329b2a586dd9
  .quad 0xfb53ff5ec0cf8469, 0x6c19decd5ccf84bb
  .quad 0x733483128ef046a8, 0x3ca41353e8b848f2
  .quad 0x925ba5b1c63ad5f7, 0x72d6eedf4ff2872c
  .quad 0x50d9a5585a443715, 0x8ceb846a79993154
  .quad 0x42f6c9cdfacda3f7, 0x521ea9236371f79
  .quad 0xa5548885e7e690bb, 0xc08feb43abc01d47
  .quad 0x5cc2206091e64df2, 0xd94f0c154da44b53
  .quad 0x2662de345048a7b8, 0x67943800ad9da697
  .quad 0x64ac844c0f3df2cb, 0x5f3a8d76c00014a2
  .quad 0x33e77f7b034d5e4, 0xfe985d7cde4f940a
  .quad 0x13fb69052a5556fc, 0xc31f0ad311c26921
  .quad 0xcb2958bae11d02a, 0xbe1a5db6e178e893
  .quad 0x3379546d89cb13ad, 0xc47b62609a096965
  .quad 0x21890fecd1aa31c, 0xcd8fd961e2738056
  .quad 0xfd42da0384cecf5a, 0xebad3944c0517086
  .quad 0x9dbad3560f1dc6a2, 0x6fda0e5f847068bc
  .quad 0x9452acd6fdddc5d7, 0xd1614f314084e8e
  .quad 0xccd1cf3f04d4b1e0, 0x1668ce5b51b129a3
  .quad 0x36c2e18ce120c0f3, 0xc09ce3a5d8f36580
  .quad 0xe5682c587ded628e, 0x28887067e9873ebc
  .quad 0x153b433fbc6b15d8, 0xf2654b338f7087cd
  .quad 0x18d5fd0de039814e, 0xba1a4530ced6a21a
  .quad 0x26d2888a04007511, 0xdbc8e22510959976
  .quad 0x83eeacddadbbef79, 0xd7050fa7029e2a50
  .quad 0x185694ef24aabe3a, 0xc3bd8bd41f70d335
  .quad 0x2f40359832d7c18a, 0xc36c093de4cbb4a1
  .quad 0xdc24254eef4e560e, 0x18d20594966f5a90
  .quad 0xc06f37b9c9b86c7f, 0x6a2dfdf6dd39e38a
  .quad 0x95bffa73a7f126a3, 0x6b1ad656501cc2ce
  .quad 0x2fc9c9e291c8f65c, 0xe308c0e39daa26ea
  .quad 0x84aeddf77d535d3c, 0x6c6f65dee77990c3
  .quad 0x8b2efc6e0b4f3e2d, 0x2731de36d37aba6f
  .quad 0x2440560e8e19664c, 0x607b7ec25474c592
  .quad 0xb026c108b10d8544, 0x3f26969879b3ae33
  .quad 0xd54676962b69f134, 0xd8fa1662dbca842c
  .quad 0x6fd5ca93b71e2603, 0x58a9b7835665bf71
  .quad 0x3c600d6ccd369e5c, 0xab5a300aa09127c0
  .quad 0x1c4224e154a5978d, 0x78cafadcffa50226
  .quad 0xb6dc282152a6bf98, 0xddf57062c3b84f5e
  .quad 0x60ec97b51373160f, 0x16eb3a0c960ce4ce
  .quad 0x6412cd339fdba486, 0xc66120b431729bb8
  .quad 0x5dadb922d772469, 0xe4a93b142ddf6dd7
  .quad 0xc092d32cc9d59652, 0x23dfe000ce0ec645
  .quad 0xa9e8b1600c8280f0, 0xa073c5d4b0348319
  .quad 0x7e8cded6e2bcdc7d, 0x25a8e6b3d10c8e06
  .quad 0xab06e59008547b0d, 0xb53774402bbe6cfc
  .quad 0x5ce9e1b16f0001a2, 0xccf54bafc7fd86b4
  .quad 0x67a08f048533fd15, 0x3f3f612720bda9
  .quad 0x627f4ee1be8fb655, 0x1cd7220dd4860a1a
  .quad 0x9b87cdc7adde37c8, 0x2f20898f90af2c40
  .quad 0xc65e10d06f54776d, 0xf2c7bec6dac85008
  .quad 0xd2f5105a35923c1b, 0x25e2d402e527fa50
  .quad 0x35261e3198333bc9, 0x880b6e82448d4f54
  .quad 0x1e9888dcf0051660, 0xec0c0e6866a04f72
  .quad 0x2729928d8f135c, 0xbd56572d1ea88fb
  .quad 0xc711401c4d12d443, 0x8b62793b60dd2a0b
  .quad 0xd0ff437636d60f33, 0x9129781c6f040c27
  .quad 0x3611d4b5a3c555b7, 0x64564b327a2c68a5
  .quad 0xbcb44321a91336a3, 0xf6274002b012f3f5
  .quad 0x69813f025d75a8f8, 0xd9be98efcc3064b2
  .quad 0x1f9ef758c1dcf70e, 0x17eb03f03ad0db3b
  .quad 0x68ee2fe2fe0b3077, 0xbdecdb49677870a7
  .quad 0x58c09b7dc335483e, 0xf8859f837fb56fbc
  .quad 0x5e9b2027d1a37b07, 0xb34f6aef2bd5eb78
  .quad 0x9d3c4c44171055c7, 0x9f455a63f6fa87af
  .quad 0x7deed29a8ddc1dfb, 0x9190e5f39c74df37
  .quad 0xf2e5f4ec72b42b7c, 0x3b518fc4e0a1c27b
  .quad 0x36febbd738423d2c, 0xaae2c2ca63e453d9
  .quad 0xefac0f73af0fd89b, 0x26f6c8d76651e5a0
  .quad 0x1ea0617aca1a49f2, 0x1e73eb114fd38871
  .quad 0x9e640b6d5be475ac, 0x62f53ec52a60d8e
  .quad 0xc742e60f9b4bf5b5, 0x8e280076766dd113
  .quad 0x76d016b26fe1106, 0x1298f473282351c3
  .quad 0xf58fb305251894a, 0xe6eadbef839e8d5d
  .quad 0x29f314d70dad2583, 0xd9c8fcf825b1fbb3
  .quad 0xbb1a68cd8e1bf2c8, 0xfb85a259bfb18a5c
  .quad 0x91ebbb789c851f4, 0x8a4b1d4c3f5f0cb8
  .quad 0xcb30ddd0737a1f05, 0xaf2e89b09a3f1de6
  .quad 0xd6f984db90627586, 0x2f3554ef87f8b83c
  .quad 0x2277d8db495bfdaf, 0xb8fb28633f098f5
  .quad 0xf089bc6a6feacbca, 0x96374a026da0e9d0
  .quad 0x4f6721c1c28bf8d7, 0xebb40022c54ff1d5
  .quad 0x718aae05ca2065c9, 0xb2841368644a19b4
  .quad 0x975601340fa2c8ce, 0x93eeafcfe06e9fbc
  .quad 0xb06480ff1af706e3, 0x3aeb9a77aa55a48d
  .quad 0x9cbf8b2322eec6f, 0x262c85d07b021c09
  .quad 0x912d96c632b4a3a7, 0x86c0f860389a3a32
  .quad 0x2ee47f75c2889797, 0xe15b6b9293739b71
  .quad 0x63ddb178861d0624, 0x884316bf90ffaf38
  .quad 0xf3a7eb25896503fc, 0xd208e4da8bc2d8b9
  .quad 0xe79e081fcbfed275, 0x347df492a65ba575
  .quad 0x537195f7fb577954, 0x7e40de9fba83e32
  .quad 0x175cd478b1609b27, 0xe05bc4123593f559
  .quad 0xa1447db51da5d97, 0xff41f9babd6c6385
  .quad 0xf81c74b1574d6c98, 0x1e5b66ad56e0ba4b
  .quad 0x5e3ff506f65522ec, 0x9f283abc33734be1
  .quad 0xdc9205b840c477c6, 0x63ed97bf27b40f3b
  .quad 0x302039ba3d7925e0, 0xa710a75794df8d32
  .quad 0x2bb77d069a682fcd, 0x507d4bd2f6cefdd1
  .quad 0x18664ddf51af9291, 0x621e409b8c8262b7
  .quad 0xc1df86d8a0e0a869, 0x7aabf57cfa4bbab1
  .quad 0x25f61c599db531c8, 0xbbf61fe509a7aa2b
  .quad 0x3062f36934b5d0a1, 0x7d88e0af280f55f
  .quad 0x242ea94ba65bc95b, 0x1a47a6118665d5b2
  .quad 0x9a70ec2567d9c33e, 0xf53c4e4af017ba43
  .quad 0xc3482f1ddd720c8f, 0xa2b44b4313429683
  .quad 0xaba5d2c779dd2545, 0x12356c0ef997a815
  .quad 0x5a7945f5a06c3c9d, 0xb09831f7d49a5f41
  .quad 0x13b05512a36cdb4e, 0x2d6178ee9451d94c
  .quad 0x310685dea04229cd, 0x6403e43fc012942f
  .quad 0x7872e46ae97397eb, 0x75f7c308af2022b5
  .quad 0xefaeeb14dac63e2f, 0xe833713129ece3ed
  .quad 0xabbabc2356e39db8, 0xc429db744c89e421
  .quad 0x3dd096b7aa147818, 0x2e7a16de85b73adf
  .quad 0x4be88828547dec15, 0x8b88abaaa53ba040
  .quad 0x3053477830c0455c, 0x5b91f668c1c987ea
  .quad 0xc6d34fb51845ad53, 0x20bebd35a310d163
  .quad 0x49e3a370640f7534, 0xb74e6f988a98b95e
  .quad 0xf041f7a9e7809f52, 0xa333551d21e3464
  .quad 0x7afeeb61d62f9b3b, 0xca21e9a078ed39ea
  .quad 0xd816914097cb074b, 0xdac6d963d6db4c32
  .quad 0xe32b8848eb8a4fd, 0xce518278b6177d9c
  .quad 0x7792d9765cfff407, 0x66130a491ca9d3b3
  .quad 0x21e2ff51b668f7d6, 0xd4155b69e9b47fb3
  .quad 0x4dbc1458b23f4018, 0x28933daef2efa736
  .quad 0x19e3d9287013a50c, 0xc6d8105d24547241
  .quad 0x9e76e3268020d4cd, 0x718d10a3a378de58
  .quad 0x41b1d9b0bda78514, 0x25a3271032c19433
  .quad 0x7cf48afe2384199e, 0x60d9caca2f14bdd2
  .quad 0xea36e3d7ee52f71d, 0x32c5882fab0446b5
  .quad 0xb71aaef80568e0bf, 0x6e21f62d46e63c06
  .quad 0x6a50de9182e7bfac, 0x803f690441ad8872
  .quad 0x72a838c0cba4fb0e, 0xf0c54867ba24c382
  .quad 0xf9e3d6769ff41d8a, 0x58f0efff778c75f3
  .quad 0xaf2316644d5cc024, 0xddb5a64ba2f8495c
  .quad 0x45198124b3ecd21e, 0x5aa523b0de9b21bd
  .quad 0x12cb8c6deb519966, 0xa060c47b726cf448
  .quad 0xcabce00ceabbae56, 0xe3cf8bed5f7c8f63
  .quad 0x27c64354ae6f0b3e, 0x3ae019d1471c599c
  .quad 0xdf0dbedadaca7d3d, 0x6eb3afc4a2206ea
  .quad 0x6c9e649782ce683, 0xb641f78f0cc9c506
  .quad 0xecd7d52c53bac08c, 0x2e326d0cfb37ca0
  .quad 0xad36044afff517e3, 0x28b05559c812e027
  .quad 0xe7030d2c1d419121, 0xb17ccc58c93a9cb7
  .quad 0xfb5831a3847931f7, 0xec2807fdfd3d73a9
  .quad 0x66a9bfaf691e1d61, 0x76f6c8cf57759c52
  .quad 0xc42642839b70d8e5, 0x52834c8eb1e36971
  .quad 0x490b083567c4fbbe, 0x3d65d67f819f39f2
  .quad 0x9d4a58389464c0c3, 0x99cb49b209eaddf2
  .quad 0xbcb588523f7dc878, 0xb07c706b971d4ff0
  .quad 0x41718fa40aa5cedb, 0x400b2c5abfd0c006
  .quad 0x2b2dc584ef89c7b8, 0x51f8d06a4d9efa9b
  .quad 0xe905563f6d5c82a4, 0xdc609c1e8de75355
  .quad 0x7c8c32fad6e04fdd, 0xeb43de439a3d3b9d
  .quad 0x903b339278052f40, 0x6e8cdfe13165dc2f
  .quad 0x513bbf4d7d05842a, 0x8aa87019daae7be
  .quad 0xbc2ce709b9982aa9, 0xaea25ce9edc527dc
  .quad 0x8e4392bfee825644, 0xce31f3c680295d94
  .quad 0xe6e34b91e7a54fd4, 0x5b3aa90510a0dc2f
  .quad 0xe4c54eaa92910a46, 0xe8758ee7e643424b
  .quad 0x7263e88472e21f2e, 0xb58495961d579a2
  .quad 0x6bf4abb25251bd52, 0x2430c7d52ec8ee9d
  .quad 0xacd9aaf68e7cbe19, 0xafb85d1d4a1f592a
  .quad 0xd32befcdbd3bd867, 0xf0fe36f000f59fd0
  .quad 0xebe61b2fc83a6d10, 0xca760615ba6b0f6d
  .quad 0x5c0c5ab8bc349ffc, 0xc23a3c1c99cd51e0
  .quad 0xd845939a904f3294, 0x49013f5a1b1749c3
  .quad 0xc9b3620cd124af25, 0x5daf322c8e102c6c
  .quad 0x82e0f3a147ff39f, 0xb7a2f796d897b505
  .quad 0x2074441fe64d4cab, 0x8dc08b2779741695
  .quad 0xb663ea878f846e5c, 0x8486b30c1606d84
  .quad 0x5d17ae98da99ffdd, 0x6eb058aa7eabe58a
  .quad 0x43902bcf571f78ef, 0xd17ddab479ff8ccc
  .quad 0x7c2538a9db75eac2, 0xb336fc43324a603e
  .quad 0x3f1bca87ca8116a, 0x500a6b4fa693f7ce
  .quad 0x76f86557c2901047, 0xb20b6ebe4362426a
  .quad 0xf0e20c64eba3417b, 0xf27f3c0ef3bdcdd2
  .quad 0x3487e10b71472acc, 0xae968ceb67b36e36
  .quad 0x4ad8a53e7b118392, 0xac77474718245a97
  .quad 0x8d847949ffcc609, 0x42cac2190ab476ea
  .quad 0xf9419c099154a54f, 0xd3a8c54fce1aa8f7
  .quad 0x203d9b9059bea456, 0x1ddeb4965131acaf
  .quad 0xc0531212c777a0f, 0xddb39ff8dde14e35
  .quad 0xcb629672b331045b, 0xf74a534611f9e39b
  .quad 0x86e76d7fa10a340f, 0xf5843ce548ef6241
  .quad 0xa00a4c75c809f7b8, 0x65074af668cf2b70
  .quad 0xdf7ebc2203f99c94, 0x1806620b9e5d34eb
  .quad 0x41bbc8af0684a906, 0xc90edc9b1d546f0
  .quad 0xac701fa975da6d3b, 0x917b95cf7b35d2ac
  .quad 0xf6de2277404d993c, 0x96291c70b8426780
  .quad 0xeb94421d0fec029d, 0x91762894506d6f25
  .quad 0x46cb9ee4b5211f3d, 0xfa54773719793398
  .quad 0xcfc0f2be937980d9, 0x16040f2d9c8ac40b
  .quad 0xdc8538f5f74a372a, 0x9aed3832b7ba545
  .quad 0xac82787497a4cdc2, 0x4c870e8c719cb398
  .quad 0x26a0261bcaeb8b25, 0x6e5b5c7bf01d9883
  .quad 0xe9c749c5d5c326d1, 0xb5bc698c3bfae19d
  .quad 0x7f76f62508e5a9ed, 0x1227e7177dc3148c
  .quad 0xced3e3d5dfeaef1c, 0x2d9db61acbd0f08d
  .quad 0xe242c60e03885eed, 0xc5aaac52d31d6ee7
  .quad 0x2d46b74560561420, 0xa925cf180ecc9823
  .quad 0x6135c9b7c97d2f9, 0xdc4a3122a4640230
  .quad 0x3bd614255468353c, 0x517210065c3329ca
  .quad 0x8d4b871e3e9227dc, 0x6f5774bc3e660eda
  .quad 0x8ea085a9597e5cf8, 0x893cae674b186946
  .quad 0x5fb24c846bab4e9d, 0x68ec66da807e67
  .quad 0xabf0f6dd927947e8, 0x3be0156cdbf0e21e
  .quad 0x7c45eb762acd3064, 0x1c63d7575cc4d2f2
  .quad 0xe5fd1e67aaac4ce3, 0x31ca7ce9a413ee71
  .quad 0x83ff8ba9a23c57aa, 0x475615ffac42e4b5
  .quad 0x60ae98f3004da25f, 0x43dae4168d82edae
  .quad 0xb7a53c7bff7549ea, 0xb9d5a56bcebfa653
  .quad 0xb95590da7484334a, 0xbc7c8a96b34c14cc
  .quad 0xf8eca7bffc00d74a, 0x17d5452134272b9
  .quad 0xfd2794fdad4b3e8f, 0xaf2adca9c5c8a0fd
  .quad 0xa45bb69e3c4798cc, 0x5cacd5851ffaeb6d
  .quad 0x7886977bdbd0ce0a, 0x613fbbfda99ec050
  .quad 0x1c429aef619a92ff, 0x6f3857a825a81929
  .quad 0x1c4401df4d35611e, 0xcced7f2464b5089a
  .quad 0x57d9c95e2792efae, 0xb226312b614341f5
  .quad 0x2506802c28464833, 0x145ae93fb21fb66d
  .quad 0x1a63afe7b0833a81, 0xc207f6d8cf9eef9d
  .quad 0xe692a9c47b0855b1, 0x2d5003676a36d242
  .quad 0x1af41154645c8dbd, 0x625d5c81f94f3bc3
  .quad 0xe17765248ceb046, 0xa2b11970ea50ff13
  .quad 0xf219156a8e0860b2, 0x1f79594ccc38b604
  .quad 0x726c94e59ba0bfe3, 0xc3ec742d94cf3f94
  .quad 0xe993a1df8b12538e, 0x341b4416109451a8
  .quad 0x102b0d8eed33d5ef, 0x55f81e070010ede
  .quad 0xbb6f1f2e176c2770, 0xe3ae8ad2edd83da
  .quad 0x1e9f7a86bba8a6d1, 0xefe49c64fef35bd4
  .quad 0xc45a1625121908ef, 0xe017b5d9542c6ef2
  .quad 0x842bb86c3bd85588, 0xa997019565eb66c2
  .quad 0x92c9dea1c7efa532, 0xfe0297731fbff703
  .quad 0x9ef3e7dbe08322d5, 0x444eaab66ccd6241
  .quad 0x8bbce13855eaf63b, 0x433ee673d24376a4
  .quad 0x3ddda881edd07120, 0x8413ef47c8918ba9
  .quad 0x1869ba655deee053, 0x3ff0136cfad2dccd
  .quad 0x921b3cee07634d9a, 0xcdbc99d9b4d2a33a
  .quad 0xb1669a1bed330578, 0x26e2f0d3ce6568cd
  .quad 0xdabdf6ef0de99e04, 0x1592b7dcb0424911
  .quad 0x413a48da6e3fa351, 0xb7b0c8d8e80def30
  .quad 0x1bd57189a5b311ca, 0x3c793dcf71d5d8a6
  .quad 0x896b292f90a16a96, 0xc3144658cbda1602
  .quad 0x2adcbbc7e32e2f6f, 0xfbab11c95b97c7a9
  .quad 0x126e96d5af524612, 0x63e6fc53fe772b38
  .quad 0x745c00d90ff416a2, 0x587479092f657f
  .quad 0xaeb85264fea19501, 0x77f53b07679e8e1a
  .quad 0xc8fa012eda3b0fc7, 0xfdb14d8949c911b7
  .quad 0xc123e92a07da21b7, 0x348d90ea2096fe4b
  .quad 0x3d988461f55fd5ec, 0x1068a6e709c5b04c
  .quad 0x2ba03b445431cb36, 0x50b8e54e9a37c6fb
  .quad 0x56f3f534606d2256, 0x565b24f6f287238
  .quad 0x6cc90ce8e9b6a78f, 0x3c4a9ab881441ec5
  .quad 0x3b89f5cdbf716fc2, 0x93e125238daeb284
  .quad 0xd118db7eb4dfa5fd, 0x7a1dc0b1cfa4905f
  .quad 0xbf945d88632ef381, 0xf42ea37821d24151
  .quad 0x5ecca83ed029d988, 0x359fef404f59b9eb
  .quad 0x2674e7f53120ac1d, 0x810685f23521616c
  .quad 0xf10d76716407eaa8, 0xf1f08ab5908d816a
  .quad 0xbaed4967f36f81a0, 0x90840ce383189641
  .quad 0x55b734d69a5c7b39, 0x6f3ed4fec4a57687
  .quad 0xf36f7c10fd4e2055, 0x1640f301884b7eb8
  .quad 0x2f89e0604a184e23, 0xc3051e4d7bc58464
  .quad 0x20012043b3e86620, 0x3ef8c423956e4e4d
  .quad 0xc69ac8ba337148ee, 0x302fe944807e5e23
  .quad 0xc6cf8954fa064b3a, 0x479a52745cfd837e
  .quad 0x88640778bfd114e5, 0x71b3aa8db5dd5136
  .quad 0x8e57e98e7db703, 0x3512cc4c392cd649
  .quad 0x3e7eef65f8abad90, 0xd84451cb76c0c24d
  .quad 0x7d7ab94513088910, 0x20735d32ed2f6175
  .quad 0x283d64eae2df88cd, 0x26c7cecbc1aa150f
  .quad 0x1a6162d6e25add7c, 0x21f8e677df7ba7da
  .quad 0xf486e6ca513777cb, 0x1be8ce40968ca540
  .quad 0x244478e1ea679c0a, 0xec0429fd1a1d056e
  .quad 0x6327256c2cf81182, 0xc75115a2dd191b61
  .quad 0xa30503f4108e490c, 0x8abd987a986eb2c
  .quad 0x35db1fe10fb406c, 0xfb03019d3e372004
  .quad 0xfdc31d8428975754, 0x756773e31956fab5
  .quad 0xb311d8639b1577fe, 0xaef559c55c5e1800
  .quad 0x86edf1fe199d08e0, 0xd48956e959655fc0
  .quad 0x8b56a0a70f4f62f4, 0x7b821eb98a91e31a
  .quad 0xb3f3e6cc5fed2c8b, 0x28a2138d957a7b11
  .quad 0xfbc8bdc74368a4e0, 0xf9bc365f3ef8d5db
  .quad 0x994e71fc9828da, 0x56846c354e8fc97c
  .quad 0xfffb8780cd020311, 0xbb044b888bef92f8
  .quad 0x859049f52e5cd857, 0xf9bbb904129bb47c
  .quad 0x79e96410bdc08fbd, 0x71ff2b9b9231b852
  .quad 0xe6e83887396cc526, 0x58f46fc6355147a2
  .quad 0xffb7c6059d228bd1, 0x973f956cc89b1ace
  .quad 0x85820eb51d3ccc50, 0xd13c2758c49cbc3a
  .quad 0x5b9093e1736370a2, 0x7f8bd447e0abb1ba
  .quad 0x1e361d18451c563b, 0xcdf642298c55f53
  .quad 0x487c1f691101937b, 0xecb0e26ebfb201f1
  .quad 0x518452e81c0cfb92, 0xbacc1c8d75e9c4be
  .quad 0x596f2ecc96db0df4, 0x1894c2cf9e919779
  .quad 0xcc0ee9875ae9198b, 0xb5ae90744d689766
  .quad 0x13f30baee9ff623f, 0xddef7e64af64a2f2
  .quad 0xce55d2fe1f8e1cf9, 0x9c3bebd32336e7bf
  .quad 0x572a739d1fb7e78d, 0xbe05388c023b51c0
  .quad 0x3c366a3fc85d4cc4, 0xb37cf9c5ba0174ac
  .quad 0xd1c8cb08af92e360, 0xc78180697bb334bf
  .quad 0xdd80d0d73a866861, 0x10c1777aad2de772
  .quad 0x476ffd12027d6dab, 0x33c8f5ba722b39ab
  .quad 0x1ec14338ca106cef, 0x49fcb7778f902d10
  .quad 0xfa5a318c646b6356, 0xd4e35b12c4654b66
  .quad 0x69e89bcfc75c2bde, 0x3577d48b61f474e0
  .quad 0x4e638ba78d326c9e, 0x3116a3e466a7b534
  .quad 0xe194b66b1d68704c, 0x38c2b45968ccd59
  .quad 0xb67e5e47fe85bb32, 0x2995c10fe56b31dc
  .quad 0xd1324e061da81142, 0xfee9e4a1276c27b5
  .quad 0x7d72d50151902e59, 0x36dbb5ff9f71fb24
  .quad 0x22a50310bc06c5fd, 0x558a30b5cdbe0e8b
  .quad 0x75fabb1925aa6d4d, 0x1a398c9ffb26162e
  .quad 0x4a1671b0b4142284, 0x9bdd35df0e7928aa
  .quad 0xd0091255b6e4473c, 0x643a4ab159807b59
  .quad 0xf732115375cf0bc2, 0xbf572a3b150879bf
  .quad 0xdb42efa6c443347a, 0x1eb2389a9a9e00c6
  .quad 0xbeb06b007a50627e, 0x55e4c694a539066a
  .quad 0x25d3dd71b9898905, 0x96b91dc5191e62d2
  .quad 0xc1b8b4092a02e6a6, 0x5f3f1eeb746c9b41
  .quad 0x17bbeff764c81da9, 0x760469bee297eaab
  .quad 0x14af86612d811321, 0x7c23d2ec507b96b9
  .quad 0x88555f601956b04d, 0x38fad163934b57e8
  .quad 0x2d9adff35ceccb12, 0x86509758ca8bbbba
  .quad 0xf0bb46b30943a310, 0x6e292ce602f07a4e
  .quad 0x4540958c52a23141, 0xc1ef7581f5d11d62
  .quad 0xa9c2fd2a55f27a36, 0xc7707467a3169502
  .quad 0x1e271712159ab9, 0x25d33999f1ea6045
  .quad 0x11cf6c29acb90caf, 0x2a2b1d6512524f59
  .quad 0x883baca14ce3d8e0, 0x692862b89c41ee0e
  .quad 0x956364df8a58a302, 0x3a76359735e488ed
  .quad 0x3adda5de64e1c233, 0xf094668b370965a4
  .quad 0xa3e6f1ed11a2f0b5, 0xcaa4c4e255a3737a
  .quad 0xf262cbe22039729f, 0xa52a4a22f058822b
  .quad 0xc6877af4e652e19, 0x2e8834f4fed73833
  .quad 0xd878fc5d6ec9540f, 0xe6403e21bf02c58a
  .quad 0xdfeca4bf927ef565, 0xce885ec3a3ac9a0f
  .quad 0xb6dfd4a495116be8, 0x3603ee2a7505678
  .quad 0xba0d28070c90854b, 0x1d02f306908adea8
  .quad 0x1c41ca87ced8a416, 0x8d8cf9d686f1339b
  .quad 0x80d4e83ffa6e56e6, 0xd83c8889ede5dbaa
  .quad 0x98f809e695e625ec, 0xa44dd2d0334c76d2
  .quad 0x4bb68229c637b333, 0x4e082f91e450eec5
  .quad 0xd1764205677b914c, 0xf4e158285812cd04
  .quad 0x8ac4b4e8591fd8e6, 0x50a4b49828dce498
  .quad 0xc8632c389d6da083, 0xa418d07a67352fea
  .quad 0xa2b1614784e16583, 0x1b496ba7e2fbb2e6
  .quad 0x978309a4004be3e6, 0x8ea05c7a1c0748c1
  .quad 0x65b442e2b730b926, 0x3961d34392316ece
  .quad 0x47fe8d1add3d34a4, 0xa3caea18eaf8daec
  .quad 0x55a88b4540619cf7, 0xa9f0a2cb88d688ac
  .quad 0x27bf054854508c17, 0x99716d47fa636c53
  .quad 0x3d27999386a4b517, 0x3f55c12eb299af1f
  .quad 0x214a915f5c3c9ccf, 0x5e00699ea71c4b83
  .quad 0xaaf6fdaabda695a7, 0xb5a38837f202cd1f
  .quad 0x6c99170df0c58939, 0xa3143de0d20c56fe
  .quad 0x16abafc44ad53e0a, 0xf535ef04b41bba5a
  .quad 0x30de82fb658c0e87, 0x7497ac980cb209fa
  .quad 0x8857690688607ce8, 0x5169384d4493785a
  .quad 0xb99639573d686a03, 0xe7ba4781414a55a8
  .quad 0xfb54bb03b7663137, 0xa1d355ed0109c67b
  .quad 0xc11c99e332105178, 0x2949a1933c12e240
  .quad 0x745df036301de9ba, 0x653b03913a06e885
  .quad 0xe1bca2ac906c6898, 0x653e1b93374cd276
  .quad 0xbc6f1599941fbfa9, 0xae09b9307c3a9b7
  .quad 0xef541556cc6d598a, 0x887df7b775583c2
  .quad 0x2f6557485afc79df, 0x6c065472aa2c8ede
  .quad 0x4861a7f7cc1bbbcf, 0x5d676dff51ac632e
  .quad 0xc464602f269f96c3, 0x384730365a523852
  .quad 0x7bb84c7599191f, 0x68e7d0819bddefbc
  .quad 0x39a269ea7487731, 0x10f6c905471aa6cd
  .quad 0xdef176944e6c29f4, 0x5a42d8217df9db8
  .quad 0xaf7e0d9e08a45b94, 0xb903be0c3d05acf5
  .quad 0xe7b089f862c4b461, 0x72c2a575d1dd1d20
  .quad 0xccda70314ab3ddc4, 0xa009294aaa83e20c
  .quad 0xa61efc8b74bc7907, 0x2deea2232fc5cca7
  .quad 0xc304aeeae9db2f64, 0x73d82d76b85aba01
  .quad 0x5962b2811a86c8c9, 0x3f5c9e73c2e7a11c
  .quad 0xf6df10752a65529c, 0x658efb665d846317
  .quad 0xde4c61e89cc10585, 0xf2c80595ff5a1659
  .quad 0x3196a1e671664b7e, 0xb7b56e6abaad26d0
  .quad 0xa448e42cbf125a68, 0x1a389c74657b8d71
  .quad 0x59ea00213c21b224, 0xd0e64a8287fba792
  .quad 0x51572f6ceecd3a61, 0x2268fbb66e7ba53b
  .quad 0xdaeeafd1130d606a, 0x49946b96a337ae46
  .quad 0x34bff4908d2a7e93, 0xabac1c64efe5221e
  .quad 0x7b49737b52f45a88, 0x7fc80e791e668b66
  .quad 0x78c007c6f24ff0, 0x1f72ec3169961da7
  .quad 0x801cb11dda065c40, 0xaa463f0b020e3948
  .quad 0x5ae0a5c66e49c344, 0xb66658694c52b3c4
  .quad 0x147a6d7922361f07, 0xc2ede1a476b1f65a
  .quad 0x862cc8f8b8dd51e8, 0xfd234ce3bdd904b6
  .quad 0x202820d67a3ff715, 0x46610363312ce526
  .quad 0x1d786cbfa382c682, 0xfa26d85a5f20d592
  .quad 0xfacef53f6aac30ff, 0x5370285cd6dc0333
  .quad 0xa04a4fa0a2d225ec, 0x1d58f29caaa75c15
  .quad 0x995ba804cf80df6, 0x3ccc7184af0d616e
  .quad 0x4c4d7b291050ffbf, 0x45b05a0b70becd1e
  .quad 0xcaf3dd140595a35f, 0xe413e369c4cac13
  .quad 0x14d2e321b3ebd0df, 0x33662e3e5ccfaa8
  .quad 0x4c2c609f47a36334, 0xe25278048b5bdd93
  .quad 0xefb49572d582400e, 0x4945268ac996badd
  .quad 0xdff4f6e7af92d65e, 0xaf8a29d1dc0da8de
  .quad 0x3be301f90204b535, 0xbd48a9b8520549a8
  .quad 0xd72ebc4d4dccc6e8, 0x87dc5765c300d755
  .quad 0xe88ecfb61868d359, 0xe38001083cff26b9
  .quad 0x39b65df563504e8e, 0xc6cc28b039909198
  .quad 0x4d5ccc7bb6fd77ae, 0xa1e6670fd535c77e
  .quad 0x4a48700c65c05f09, 0xcfcc0b2caa86adc4
  .quad 0x1ed96cc2b215b6c2, 0xbf629fc42db581cb
  .quad 0xac1cba3269b32ce9, 0x34cd9182e20348b6
  .quad 0xdfcaa75f97075964, 0xa212ce8f141242c1
  .quad 0xd30a4814dacf0e2a, 0xef90c46cbb1a4b50
  .quad 0xa64988e04e9ddff4, 0xa47d7f9c7a901639
  .quad 0xbfaab96c17875084, 0x82f80edbce2609e
  .quad 0xd3a769216e647f32, 0x4509f16d42221233
  .quad 0xbac0552692c7c3e1, 0x4d358a9492067438
  .quad 0x4e7a7d80258f57bf, 0x7eb5c9009c8ab708
  .quad 0x12fb93a151204555, 0xe9dccdb5bf3773b7
  .quad 0xdb83d7ee8ec01bcd, 0xa679e1b5ae182a99
  .quad 0x405c000192f86d62, 0x92323c9d90d817d6
  .quad 0x3f2ff232deb9d054, 0x799bc60e3dd40e84
  .quad 0x25b626abd75cfb62, 0x34a071a9bba081ab
  .quad 0xd88a769e51e48c5d, 0x5951b111c5c1fcc4
  .quad 0x5db75bf2be07a230, 0x956606fc10abb566
  .quad 0x2e3943c07c4c1e28, 0xa351f4b950d955e3
  .quad 0x91c44401932f2843, 0xc648ef9db187ba79
  .quad 0x4eae6f0c32e36197, 0xc9ae38230036eefb
  .quad 0x5688fd75cfa53c54, 0x46b90ce5d04c7e0c
  .quad 0xb67192efc62b49b4, 0x95f5510cd10caacd
  .quad 0xb34667bdd9903e57, 0x1621391c19a398e3
  .quad 0xedb5bd836d0a23cb, 0xdefa71c6f6ff8b10
  .quad 0x78afeb6c482a5db8, 0x4c909b9c39ae0a8f
  .quad 0xdc34558258fd0c86, 0xb8a0dcf7e106cfa6
  .quad 0xd70c552cd0450b25, 0x621959fb049fa7ec
  .quad 0xb186485cbd0bf603, 0xb96daf69927787ba
  .quad 0xbd664f148a7c9e5e, 0xa3acfb93a01d44e1
  .quad 0x564e9f530f5c9f20, 0x5e49bb95e87191d2
  .quad 0x34f2842a09d08bfd, 0x26809d5fd0c3bb2
  .quad 0xaa9ea0fb82ef26fc, 0x703bbe69a3a64ae9
  .quad 0x9053a19e6d00ae7f, 0xe74cae213107f7e3
  .quad 0x3759fb08c69308a0, 0xab9ec1cf3233bcb9
  .quad 0xeafd58d3c3703bd, 0xd9b7eae54272406a
  .quad 0x25abe0d9307d925e, 0x4c3ec3f98c6f109c
  .quad 0x33b330dd6629efc6, 0xc3a8007f3a02df09
  .quad 0x96b6f26a2921e029, 0x9afb78f5c664a3ec
  .quad 0xa4c09c973bdfc8ba, 0x1a93d5aff3840271
  .quad 0x28563cde8f289ebe, 0x6ea327872fde1b80
  .quad 0x4b850319b09cda19, 0xf5a4de9f0b814c6f
  .quad 0x89257204ab064f0f, 0x3797bf1beb55d58f
  .quad 0x1609efaad7d96aad, 0xb80118253f9a29a0
  .quad 0x69a1c332d6c19a37, 0xbed4aab27c8f7b94
  .quad 0xecec71dd4d39af52, 0x4ccca01ccbdbfed7
  .quad 0x31df61ce9dc57431, 0xaa9552bcf0386dba
  .quad 0x93c0f2a527e0299e, 0xce9532800edede20
  .quad 0xc50f9bbd91e753de, 0x370ef82089ff24aa
  .quad 0xda4c901e4f507792, 0xa81c3caaf95faa89
  .quad 0xa59178002ce5fd97, 0x30720a090e6a0067
  .quad 0x30b18de485e04e4, 0xe001baebd1f6e34b
  .quad 0xa97562ff3d9733c7, 0xd7590f74e9c1e13e
  .quad 0x782de66495dd19bd, 0x46390f510fd4b47c
  .quad 0x93a23370bbd2cc3b, 0x3eb2629f459718da
  .quad 0x2fa4426978ac29b3, 0x3a54a1487f83c663
  .quad 0xb84e16f524863d5e, 0xdbe1d68b3ce0bac2
  .quad 0x54488e36edce6c2d, 0x7bc95cc237c40822
  .quad 0xfa7a2275a02eb15, 0xe5b77cfb86204bbd
  .quad 0x454f7e3973d1be8e, 0x4dade98f2a3ad69
  .quad 0x7675c4e398ff2a71, 0x5be875aadd4745c6
  .quad 0xfe002a6c150e968c, 0x8db31fb07f897b84
  .quad 0x82f03e2343a057cc, 0x7cff98e8c4ef16e6
  .quad 0xd50b240ced6956c, 0x5e8cb2e21a9a358e
  .quad 0x889756ae08432e5b, 0xa3a5032eb235643e
  .quad 0x2c7b9277ac0c43a, 0x94841d70623e4d18
  .quad 0xf5d92ccf525e8b85, 0xe781ed09b7c4ff8f
  .quad 0x94d7155e59a427e3, 0x50f06dd865dd1451
  .quad 0x79ee1a6d16492023, 0xbdf4b17c4f5483a6
  .quad 0x1bcc55a39c514400, 0x679f39db32597f64
  .quad 0xc8a0ce252d5c95ad, 0x7d2c0722b33e037e
  .quad 0x915e1ad67f167949, 0x60874cacbcb5c0b9
  .quad 0x8eb48561eb92b026, 0xb0ba9d22a7ba7003
  .quad 0xff6d590afb1d7ec1, 0x794be7985e0e3f8b
  .quad 0x4bad7b6b0b3cfa57, 0x78e97f6b41ee4645
  .quad 0x285711823377b740, 0x3db3c24f1db33a94
  .quad 0xf79ff3ca8e5caddf, 0x7e12a27caebcdacf
  .quad 0x2606009d1a1167f, 0x2d7b1747f1733c8
  .quad 0xcb1a634bbca23b9e, 0x4b5c22a409658f18
  .quad 0x2b1361429a8f4ced, 0x5a1e06d5acc65f23
  .quad 0x5f4ab91b14fa185c, 0xe8dc54caefa53f16
  .quad 0x5a3e7bafa2b3680e, 0x98e594807da72b87
  .quad 0x2ba8e1e683cdaf32, 0x4c1e31a33b7b2a04
  .quad 0xdec64642d704959c, 0x184081b899cc8ef7
  .quad 0xf8f89e5384c9aef, 0xc8e427eae25e440
  .quad 0x5b0f97521dcb515f, 0x66c7bce232d7f58b
  .quad 0xe3d4af91518689f2, 0x87e011c3a4a2dc1c
  .quad 0xe4196189c4f0cbe, 0x36ea784e638d2170
  .quad 0x25801d3d456b932d, 0xc028b753d0ceb154
  .quad 0xd21107347cb4cb43, 0xa4f9bfc48e0352c8
  .quad 0xef9a8523a114bd51, 0x61e2e83d86997bcd
  .quad 0x71cfa29825795ee, 0x89d9f422c27fd5df
  .quad 0xbfee12a7319f0726, 0x2f16e58760cf9d52
  .quad 0x9270ec852f6560b5, 0x13b08c1735ee504b
  .quad 0x5434f3c32f334c97, 0xd67b60af4b1dfe4b
  .quad 0x863696949740bee6, 0xee710c55bf4fcc5d
  .quad 0x7b8d53bdbab85b63, 0x70e97d53d1d62147
  .quad 0x6505149cd11ddb13, 0xdc2b22773d372244
  .quad 0xdc1389dd18081104, 0xe7f2a22f1fcdcfe9
  .quad 0x91d2da195cc331c4, 0x622153df3a397a57
  .quad 0x1f0d4bb8ca534a67, 0xaaf23f650ed223e1
  .quad 0xd664921bda3dbe01, 0x839ec14ffc87b108
  .quad 0xdb1c72d91c46c268, 0xb54eb9d909e6aff2
  .quad 0x3f6a0c1f9320a3f6, 0xb08258b1021139a9
  .quad 0x715467375af366c5, 0x8dad3014c47b4647
  .quad 0xd5e593b9a0d70071, 0x473d3e8f674149e1
  .quad 0xd67febc399683575, 0xcab153c6b1649cfc
  .quad 0x1bc4accce0ea6153, 0xfd1135a131fd0f56
  .quad 0xb7a234af46168406, 0x4861ac3b70dd43e
  .quad 0x4172d0ce326c3be0, 0x139271661439e392
  .quad 0xf241cd596db9120d, 0x40045d9676a45ba1
  .quad 0xad5cb160c89bd586, 0xe1f2b783a573b88b
  .quad 0x1c8f5317cabe1592, 0xd9d1cdfd045f83dd
  .quad 0x56ac01a27218d33d, 0xb0525bf4a8387424
  .quad 0xa0ae14da8baa93d7, 0xa24751cd32fae44b
  .quad 0x9fa88b8fbaf421a, 0xa3dcfdb5321981b1
  .quad 0xeb08d3678ea18506, 0xb1ad3cf3c2cd7dd7
  .quad 0xa82971eea9bb9087, 0xc8fb98dc889496fc
  .quad 0x7d6eaded0869564f, 0x15adb249a3052a08
  .quad 0x9cd06964205decc9, 0x5ada2823efeb6d20
  .quad 0xc8267616235f0f8a, 0x490cc400cf49e7ea
  .quad 0xd14e492c743b7150, 0xc348f30ee53b8751
  .quad 0xd67fbcbfced1d79f, 0xf46f4cebced30cc9
  .quad 0x857e2f64c77c31e, 0xb0be42405dccd588
  .quad 0x1ee8493bcc15d61d, 0xf6af6c5adfb7795a
  .quad 0xb674befc6f708414, 0x9eea7e1e955fb913
  .quad 0x58172ad5fad9016, 0x292d7a5bc2f72972
  .quad 0xb4f587b832671ade, 0x4bd11cea84b8be26
  .quad 0xc89babd80b5b5582, 0xb9cb714371f39b6
  .quad 0xe8e726eb006eeb68, 0x2c91fa216f8b741c
  .quad 0x8a0a05aa59c4121c, 0xa1e5e9f6f2cd831e
  .quad 0xba79e28c92855817, 0x2243184d2381971c
  .quad 0x60c64a66926de049, 0x8ec744ddde45a9e0
  .quad 0xed593d194c5f1e6, 0x21b9e7b831fe157a
  .quad 0x5583400afb4a7b18, 0x49136233c27d07ff
  .quad 0xc7a8d4c729c52020, 0xa69f5f13168f5399
  .quad 0x5e23e8eee91b13d5, 0x69382b8a8db5f4ce
  .quad 0x95c21dde71550b1f, 0x268902061f12d372
  .quad 0x7674e6d9e983d863, 0x5a46a770bd73a8ae
  .quad 0xc54b6179bfbb916c, 0x1f19a0f475512dc1
  .quad 0xd524db981ac0fd01, 0xffd4c3da3b9b7d4a
  .quad 0x99be7a7402177e7, 0x9107a68759dec56c
  .quad 0xaf30cbbba69083c0, 0x298afd4713a93796
  .quad 0x1b5eda69d43f78c5, 0x1523fce8d4e5a09a
  .quad 0x3ce28d0a0e648b1a, 0x64159f1e963feee2
  .quad 0xc8503e3aaa347ccf, 0x3ee428375fc6b94e
  .quad 0x27ab4c24208b2a42, 0xfa9f68cca1a0ae04
  .quad 0xc07d3cfc0a9782aa, 0x853d99b3d562de45
  .quad 0xd3f2c9e72daa3ca2, 0xa536fd06a1ee0265
  .quad 0xb616d2b27846bd30, 0x8dfde78ea35ff52e
  .quad 0x99b92cb2eb409515, 0x303d663fb4ad43b8
  .quad 0xfeb1800ecde6c013, 0xa433d1c317b0062f
  .quad 0x438df02bf2c0ce84, 0x1b12116ebcc1c1fa
  .quad 0x43673fca8aa7f51a, 0xa04832c2e2232c6c
  .quad 0xa06ad9f60a18e07c, 0x7f4482ae931af539
  .quad 0x8a5423a48a76098, 0x374f52489d516e57
  .quad 0x80ce08a5e0d0f7b2, 0x438e8d75c1ede111
  .quad 0xd5ad3dea675187f3, 0xf7142860170783e6
  .quad 0xb593c1a429aeaa53, 0x80ef4663c94e7278
  .quad 0x551f3b1e6d98f99b, 0xed71961b4a82ae1e
  .quad 0x2a653321ea570f42, 0x85486612fcf42eac
  .quad 0x8b75053489cbc36f, 0x750a3aa55682ed60
  .quad 0x623c1739a6c6db6d, 0x64bdeb709ed8f946
  .quad 0x6fcd0bf61a0a7341, 0xdc90e3cfb2c06aef
  .quad 0xbbdbca46778256c0, 0x19718d43c6f11a2f
  .quad 0xf08224bb7fd415fd, 0xacb8c47ec7826055
  .quad 0xdf621be34fd9501e, 0xc4d1f4d63954cd64
  .quad 0xed08d7dc1c937323, 0x328128d5ebd37496
  .quad 0xeae89a5311111f4f, 0x6a0b8d9f896a667d
  .quad 0xe3f9e29f78d6b25c, 0x3bca822eaab93446
  .quad 0x73b321a7143d02a0, 0x7cd76759c4e53686
  .quad 0x4a9f661ddf06d275, 0x4a1b054e1d61431d
  .quad 0x64c457737b3ae350, 0x45395ca1525998b5
  .quad 0x1a62db3408fdc698, 0xe5cd5a04fbf4e951
  .quad 0x6ea2851d243c92f6, 0x230defd30c4fa0e0
  .quad 0xd8f7e02632d19a9, 0x379782d0fcdd8188
  .quad 0x826613255d8f85a7, 0xcb1b107f7beb4f77
  .quad 0xf8ac537d6bbbcbef, 0x9e9336ec119f5d28
  .quad 0xe66dacff51f56086, 0xc6bfb4c4da418f69
  .quad 0xfe96fb6ad1e83aef, 0x1675f5fe6e868f96
  .quad 0x24b18dde4ae3d482, 0x930c6281b94a6897
  .quad 0x9c34cdd8e706a81e, 0x3d557948d2bc619
  .quad 0xa3f02c261ba2de20, 0xa6d909de1d9a3345
  .quad 0x46afb7c2e4a5930a, 0x276887984c614355
  .quad 0x8a0becb786c557fa, 0xfc5539fc12073811
  .quad 0x1e635498683e5ff0, 0xe7ec7f10438d37ba
  .quad 0xca3d6e0d88a1f16c, 0x16e5ae9e3c23d101
  .quad 0xf7115185a9380ff5, 0xeca844472be64546
  .quad 0x1fca87bdbe6f53ae, 0xcbd6a24dc25e2347
  .quad 0x3b9441b228698cbc, 0x1b60accddac9213b
  .quad 0x21eda61251cb6e2b, 0x806527e3efeab86c
  .quad 0x53cf4c65e669884b, 0xb58e0ec97a35252f
  .quad 0xb99e7b9804dc3329, 0x8db901ac2ee94727
  .quad 0x4bac2ff54f21652a, 0xfa534c82ac63078b
  .quad 0xad021ef3356d8167, 0x336b76432325d627
  .quad 0x43a0da3596d43b3b, 0x58a29e19afc4b637
  .quad 0xa95cc28797f2508d, 0x105447a210e3f713
  .quad 0x2b418695d8766c2a, 0x120a03c0b37e589f
  .quad 0x291567819f17afdb, 0x4d93ca8e5c77b05d
  .quad 0x1caf7590deeb34a2, 0x3d9805e913c520e4
  .quad 0x3449628a8a4d9810, 0xc1f943b3c6310e51
  .quad 0xffa8f68f95e0944e, 0x438955f6e3d3f05e
  .quad 0xda964cf3add5a5ff, 0x58cbe48dba18bd8c
  .quad 0xa4f4c95e3cde0a44, 0xffcacff6fd78dffb
  .quad 0xb861168e6ec22a49, 0xb3e53beb935624e9
  .quad 0x3e056710fc296ce8, 0xb8e4f796cbbd4bb2
  .quad 0xe19cdd6fe63503d2, 0x3ec7cc9ff0d33fb8
  .quad 0x7994a0332a7bac4f, 0x1bacb8dd219aa88d
  .quad 0xdb1db733a3e1ed6e, 0x1e23e53ef4f97070
  .quad 0xc42cfde54d7394de, 0x5af2642cf3a17223
  .quad 0xce123880d2540402, 0xe4148285d4a15fef
  .quad 0x8751cc75fb42a59b, 0x54f88d79eb5e29a6
  .quad 0x4918c0422f5f0909, 0xa9ec25ca2f47af2d
  .quad 0x828a73f7909e32d, 0xd4102d9d7b93cd78
  .quad 0x67b581672642692e, 0x467e8f9bfd606362
  .quad 0xefe449a300eb6202, 0x8fdf7c95a67d987d
  .quad 0x70d1e4a0efb54556, 0x929131422bd8ee42
  .quad 0x4b406f88f1555706, 0x2e99db10e48fed96
  .quad 0xa52fcf20fc33a6c3, 0xcba2ac8fffda319b
  .quad 0xef592d9089733ac0, 0x1336683bf5b4d116
  .quad 0xea76edf317ec2785, 0x47226f572f8bdd28
  .quad 0x543c67b6a8629928, 0xc27865f96adc5ea1
  .quad 0xbde41d55506dcea7, 0x6b8188118270ea45
  .quad 0x9ce1446a8084ca70, 0xc3f608ff3ae9fc83
  .quad 0xc3d3aa51ad93d6ea, 0xd973617c257d32d3
  .quad 0x17f7bc5050a8e94a, 0x1259e689d78a4043
  .quad 0xfc1c6854bd5aeb6f, 0x1f297ad774bb5c8c
  .quad 0x3385266f5c157c0a, 0x9c764989a2f86070
  .quad 0x35ccb259e8bd6a2c, 0x21c1c613eec04fce
  .quad 0x39380d8ef32f3e3e, 0xfcef03a61b3ca73c
  .quad 0x18753738a7f8d16f, 0xfe18d78b2c34602e
  .quad 0x54d2f4825eae47b8, 0x6af640919d4d6789
  .quad 0x1f8bb644e7b8e392, 0x1c7358579df45bb9
  .quad 0x261a13dcc43437af, 0x9ce03b11805dc9c
  .quad 0x87a9a043046c1398, 0xe2fc302eb444af4a
  .quad 0x237a5282e9223c35, 0xf427929e6c59400b
  .quad 0xe81e4389a1c3e59b, 0xf76f2ba59dacc012
  .quad 0x245c4d8a89b5dfd8, 0xdde65b900ebd99ec
  .quad 0x77f254d39dba1ef3, 0xeba604b44f45f1d8
  .quad 0x7db00e4142df8a75, 0x4f1a81954621c4ff
  .quad 0xa86d1f174575edd5, 0x765eb71e6252dc6c
  .quad 0x92e42b96438f81b8, 0x58af57439e1c51da
  .quad 0x51e1e98d125872b7, 0x8bde5e28d54adc23
  .quad 0x4bdaae75fd28c7c5, 0x90cdc1b03e41a625
  .quad 0x359bd6f2ccee49c, 0xf01ece7986c6a9ba
  .quad 0xa5b20e1fde774dbd, 0x78d91695d95714e8
  .quad 0x84229ff9d05055d9, 0x3ecc497ceb03e3b5
  .quad 0x2d4c3d6274ae5420, 0xb5af1065206c42d5
  .quad 0x62ba514aa8493473, 0x308a52fa5032bce1
  .quad 0xeba7e8c90cb08cba, 0xa0749c84aa3e88b0
  .quad 0x1339f7a08948a6e7, 0x132b9245b5997ac3
  .quad 0x98c5b976370c8d94, 0x26b8268f26a4e29c
  .quad 0xa577c1c889422d27, 0xbd4ac7642b502015
  .quad 0xcd051b0d3bcece5e, 0x1f0bd341d5ca2200
  .quad 0x2e7b5d14de8c187c, 0x72a7b30fff0cf2f5
  .quad 0x648e2a76ed1fb580, 0x3d4b397b9936d112
  .quad 0x764a0c0cb9ebe51c, 0x4232d0afb4529e91
  .quad 0x7ff189505cb5e61f, 0xd015a50000ddd19b
  .quad 0xdc6602e8b902738f, 0x8881d0ce91f8f930
  .quad 0x57eadbd019ccd058, 0x799bc10ace67f062
  .quad 0xcc92e3d7ebdd0be1, 0xa2cfc5ba6ac08bcd
  .quad 0x44a1ce127f5ef2a2, 0xf0ffc02452516f82
  .quad 0xd3a4187f358d0e25, 0x16c443f732ae535f
  .quad 0xa2589f257da4a189, 0xdc245eb98aa3e43a
  .quad 0x62aad88d0c658f05, 0x871b97205486e4b3
  .quad 0x9bbf6738b9103684, 0x682b40473b7988c2
  .quad 0x36832fdf09b682ac, 0x9b4da28c44a66b33
  .quad 0xb4aefff9beb0a635, 0xb1765421c662614b
  .quad 0x986210e7d7b3f1a4, 0xb5d1debc81d3a12
  .quad 0x7083521ba4c4908f, 0x86ec6fba9cebd2cd
  .quad 0x2ab53506f4951723, 0xc02457b6d4d49acf
  .quad 0x28d4bad869e8cc51, 0xb2cb4e77769e62a1
  .quad 0x3123d37298a28b60, 0xba5d2771e7123bb4
  .quad 0x57984854aa5f4d4f, 0x127c158d2e899fce
  .quad 0x270fdb74d64577a6, 0xed2e265b5cef0521
  .quad 0x18733b2ecbbb75c4, 0xca68f56bb2bb7700
  .quad 0x6cadb98772da425e, 0x633cb6d0d56a62b5
  .quad 0xb685a0a5fe53aee2, 0x88c0d5f619dad60
  .quad 0x66b1a3657130f7c, 0xcc547985d6926af8
  .quad 0x2cd9027bdfef3ba4, 0xf3ac6affe2c89425
  .quad 0x8760401e0db5ee4d, 0x18be9ac08839da51
  .quad 0x75da4dfa1c051477, 0xa006c0eec41280ce
  .quad 0x77f868ce2e4312ee, 0x1a7046946346c855
  .quad 0x6d7dbf583cc53a0f, 0xd3d89e60fce16369
  .quad 0xc9f58267d8b07443, 0xecbfc29c263192e8
  .quad 0xcfeabd156c68e458, 0xe396b78a6aff76ef
  .quad 0x68ecdd497001c802, 0x717738f68ca646a7
  .quad 0xfb18fc9f4351c0c9, 0x22931eba8c1d2e24
  .quad 0x817d110e2f0fa7c3, 0x64b717053ea33c5a
  .quad 0xd9dcdced15c8fbfc, 0xfa74162f59a490b5
  .quad 0x58c45371335ed983, 0x5241e987b61a4ae
  .quad 0x866a1b362d236b7b, 0x18c97ad430429006
  .quad 0x6b772019ed409b85, 0x80d4a68ec11872ee
  .quad 0x6de257b63d085ab0, 0xf4b9826176385c57
  .quad 0x1aa19fd430e24872, 0x6f580580f68ef18c
  .quad 0x136df0e8603d15a9, 0x135409d1021a3fef
  .quad 0x9bbf72857a10148d, 0xbe1410411c27ff5a
  .quad 0x188d22041aaee16c, 0xfb3d692cf41bd359
  .quad 0xebe5805f6ec23053, 0x85f127d8f2d59710
  .quad 0xc714f1ed0676467c, 0xb7172ed710635cf2
  .quad 0x39a215ebeb5185de, 0x5c6e3173f3c05d8
  .quad 0x266a03759233c43, 0x1b2f7c045b72e36f
  .quad 0xb3d34f30ddec530a, 0xcdb8ed26d43e9e5a
  .quad 0xb952870f00471e7a, 0xb7ca10ae7375f2ed
  .quad 0xc89ec7553c2f7bf9, 0xd00e3d8101f35bba
  .quad 0x9a610fd7394dae16, 0x3fcadc12ef73fd3b
  .quad 0xaba8b5f84e25fe68, 0x5dc8e5305e524bf1
  .quad 0x7870095822acc0d3, 0xeccd645ef2d70f5d
  .quad 0x9be323ee00430673, 0x37a673efd244cf14
  .quad 0xe7865f4ae2e9fee8, 0xa1a82189256334f4
  .quad 0x74599097578c4aa7, 0xa2949fd73149c59a
  .quad 0x7467791c68bc6e85, 0xbf386ab1ea39c01e
  .quad 0x34bb12b58c4f7b66, 0x7541f632267942de
  .quad 0xd33b29241f5062b2, 0x7df5474a58503023
  .quad 0xc7c57dad059eb76b, 0x5628dfc72e7cb547
  .quad 0x5b6f969ce052bc65, 0x98087fa5856caac1
  .quad 0xfc02838548a485b7, 0x424068edf9df7596
  .quad 0x4e93c0b732a27af5, 0xd4dac488d4454104
  .quad 0xa52fbb350c86ad03, 0xa7da63fdb280500
  .quad 0x33e6d0cc79724d02, 0x87d9f927b24d81f6
  .quad 0x152038c0f91a705, 0x6774b3e594c6185f
  .quad 0xf5c703b57e0652df, 0xb77fbc2c850f4341
  .quad 0x5a52e752439a0013, 0xaf450bf7d81e5c02
  .quad 0xf9d54d4a6ba3c036, 0x112f83fd12d1878a
  .quad 0x27a557892cbfff90, 0x49a1f4dc02ea5373
  .quad 0x551e4a67e741efc8, 0x7ce3fdbb68e50531
  .quad 0x3cdfbfff6f99307b, 0x76ab6426e4e83c92
  .quad 0xd39b237cc77f0bd0, 0xfc67c911b8ee670d
  .quad 0xb91da3b5e0e7e4b, 0xce7f0be21923600
  .quad 0x84ea58a20c32c83a, 0xb7923b153402df84
  .quad 0x5df6cb87b3910c4e, 0x223c1412aff863bb
  .quad 0xbfb5005a9aeb0a97, 0x9bd5397d9ea9a49e
  .quad 0xe1530f0d1c82046b, 0x8daa05fdc96da916
  .quad 0xdcef579a0a0d8082, 0x17eecd5d74d61425
  .quad 0x65bcdebbfd2a6870, 0xbc0df872cf307b76
  .quad 0x88d27b3402be050f, 0x7013e8054aed13b7
  .quad 0x8f66570b89bb108f, 0x67f52ac132b10b2f
  .quad 0xaca6b541e065860e, 0xe954ee7299d9d50e
  .quad 0x6179e9e0739b7153, 0xaab2741c76e4fbc6
  .quad 0x75d8a4800805f950, 0xfea87c2b7286c120
  .quad 0x7e9db43cb32a65a0, 0x13b12e43c6794e9c
  .quad 0xbadb91fc947350a2, 0x20e22ed12ea99a44
  .quad 0x6d95ed01a35be3b6, 0x9cc47f56f593104c
  .quad 0x62ccf489efcfa858, 0x78bbd95076c9c688
  .quad 0xc78e75879d6bf224, 0x68cb688f1dc853d
  .quad 0xbca538ae62b06e3f, 0x1c5ef0b9cc903b76
  .quad 0x1dc3d511ba42156a, 0x5ddfcf062486f949
  .quad 0x6fcd5752d25630e3, 0xf1fd2cda3e9942e6
  .quad 0x8864a879a39b04fe, 0x5052d67e49065c52
  .quad 0xeed1f0a5849c427c, 0xeb4c2c3bcdaf3900
  .quad 0x3290c117a1cb9a2, 0xb3bf2de580a1e2ae
  .quad 0xa7ba1c1c392a25fc, 0xbefdb0badcf40ffe
  .quad 0x6bfcd16643f75559, 0x203d9e118b08afed
  .quad 0x302e8519e9b31a79, 0x8ceaa2b83a48ca91
  .quad 0x2984cf6b7ec59f7d, 0x5645889f127b403d
  .quad 0xd24183ac8b8fc320, 0x20fdc7d811102476
  .quad 0x46efc6311f063a30, 0x4a02dbcb5bcaf03d
  .quad 0x48275d910b8a1629, 0x692639fb986acd5a
  .quad 0xf5567f2d022b1153, 0x18267c7880f1bcfc
  .quad 0x90dd293bc16b8b91, 0x17d21fb6cf9a557a
  .quad 0x4425ee5d745ab314, 0xec81567ed24a2e76
  .quad 0x6f2838815efb96c5, 0x17123791244171e3
  .quad 0x6d8bc3893ee08cde, 0x2fec102cc3868e7a
  .quad 0x1cd40299d8ff1f78, 0xa8f4ba346c6c3fa6
  .quad 0x6df753d2b88cd4bd, 0xd8567a235bc9578f
  .quad 0x75cd4e8bd9bcbb8, 0x43c25ee776d66e48
  .quad 0x7979f156b0447952, 0x38aa143ace0bfb6a
  .quad 0x4ca06f174f4dc364, 0x5a5b87a0321f1add
  .quad 0xfeeb460302348887, 0x6e93691ce02145e8
  .quad 0xa710f8cf2b170215, 0xb51bca2b26202c78
  .quad 0x220aa4999ef32393, 0xbd631bb426b0dffc
  .quad 0xde355674a16f8443, 0xb06fbafeb50f7405
  .quad 0x7673c11134a92976, 0x82538f9e170b2ff
  .quad 0xb27dd26dbd0e9ff1, 0x67742427bf46040f
  .quad 0xdbaa5300bb67e048, 0xac3c44bf73b3b322
  .quad 0x1ad7c8c2d3123476, 0xbeb1cda3bf3279d7
  .quad 0xe18360e7a2e6582b, 0x696b9574539a9dfe
  .quad 0x441c13ce9a4ad08e, 0x3cc0ebceb7c91e8b
  .quad 0xbbb2ace586c35f2b, 0x1fc2c9d058afa52
  .quad 0x7e7c671fbee57497, 0xe93f76269a6e5b88
  .quad 0x8fab87b681223fa9, 0x54689ce60bb5c52f
  .quad 0xc17825c78ff9d1bc, 0x27ad130f73dff27f
  .quad 0x2443c55071319dd8, 0x8ed6146e7a5828eb
  .quad 0x91aa12fa89b4244b, 0x8dfc6a4ad6d81e00
  .quad 0xb155e3d54222c571, 0x1b0078eae27297e
  .quad 0x465d4fd9eb46fb7f, 0x22c7eee0dfccb1d5
  .quad 0x7fb2e38be2780f25, 0xae3718134b21af58
  .quad 0xf05a7296c34d24d6, 0xf6555fe683b25093
  .quad 0xfb50922a89e40b10, 0x4a8ad9ae75a77d74
  .quad 0x9291fa0328c041b5, 0xaed2ec6469311e80
  .quad 0xc835eb894e49f325, 0x6821386d2373b7aa
  .quad 0xcbe40558e7da7570, 0x2f49fca721c4cf77
  .quad 0x366f56dc511dc7e3, 0x5ec6f0dbbbcfd7ad
  .quad 0x8b543a5985834e01, 0xf239e433e9779a1a
  .quad 0xb8184c32f842e400, 0x74a97119b949ee24
  .quad 0x7cae11d6e18d858b, 0x467c606c2c6c164d
  .quad 0xea65884477700a35, 0x83a8e5e3f353553a
  .quad 0x200386f4bcbf09bb, 0x2135ab122dd3553d
  .quad 0xe013c5baa4625938, 0x9b8658ff0246d7ff
  .quad 0xa27d3d1db9c1ab8a, 0xc7023a5394a1cfb9
  .quad 0xcd108aee4ba50d7d, 0xe5e949e55dbe46ce
  .quad 0x3a910620dd6dadf4, 0x9636d292d6b36611
  .quad 0xcf0481faedf6e503, 0x8ba03ba0d3932e31
  .quad 0x8b0a9757fe043edc, 0x71c696ba5c08b7b4
  .quad 0x3423851cd65d6526, 0x3220cd0f68602873
  .quad 0x960314b27c020851, 0x57123a79a328c9e2
  .quad 0xedbdcefb4d29d7a4, 0xeede6f6c728540d0
  .quad 0x71da3be91bea37e8, 0x7858145c3681735a
  .quad 0x422383fcbd26ba31, 0x1d1d8b76cb46de16
  .quad 0x26d3f87b26c83a80, 0xa196d7ae7f7c33b8
  .quad 0xd324b6fcce28c081, 0x97cd18e88c9c395a
  .quad 0xbb64624a107d7e58, 0x4445fd3334e61448
  .quad 0x8cd5a6d10e76f8ef, 0x87b642dd66932949
  .quad 0xb226308c31f98090, 0xb0556369a2c3233b
  .quad 0x3009aab6d42c9738, 0xa67fcaa43130d58b
  .quad 0x4bee43734bbc8ee7, 0x2a361b62e9ab706a
  .quad 0xc912446677829df4, 0x6b36d9802291d7e5
  .quad 0x31a4a19da46a9c80, 0xc888eb75107c4feb
  .quad 0xe32e128df9a517b6, 0x59a6776a770314aa
  .quad 0xd8c5604e767aece, 0x300840f944cc7e6d
  .quad 0x8c756f27b9f149d0, 0xa24751c82cd01688
  .quad 0x72e4d7492cc26090, 0x4f52561854f57f7b
  .quad 0xadb11c912484eafc, 0xa83cc1c9eb0577d1
  .quad 0x1733c598c5566099, 0x1626b6f1a221670
  .quad 0x2ec3178700c2371c, 0x81b24a3a8f65562b
  .quad 0xef865e03b743c68d, 0x51847beae029da6d
  .quad 0xf8bab2cd5cca951e, 0xa7a0c9dc96b12485
  .quad 0x42bbf3ef621e8ad5, 0x602d94213e73f606
  .quad 0x438744ae44db0dfe, 0xbf16574221265f1d
  .quad 0xa58d1e79ee45142c, 0xe2ef7c24c09df34f
  .quad 0xd2217e175ce3a165, 0xc837f387f8543115
  .quad 0x6bf78da07f436170, 0x440aae67b235f2b4
  .quad 0x6d8043767232744d, 0x71c24be60fc03fc0
  .quad 0x2e40dbf518f123e0, 0x84de6452e16faa9b
  .quad 0x5b9975382a36d1f4, 0x39bddf87952c15cb
  .quad 0x338bb94db8f5465c, 0x8ab14faa0646423d
  .quad 0xea3bdadef77a6377, 0x914a6111a207cda1
  .quad 0x760d28c92f62d92a, 0x70672507872a8fa4
  .quad 0xf4788ea54e532ff0, 0x9bdc5c9a8ce3c504
  .quad 0xaf103c1351ace880, 0xc6251d9210b91709
  .quad 0x2f282e53a3d59808, 0x842ff1cb4728b8f7
  .quad 0x9f87c9d73f4a5065, 0x1f6fd00a3476e2c1
  .quad 0xbbb2230c061092db, 0x24c9204d8f649976
  .quad 0x74c4337bc4847f13, 0x10b9c2ebd9c9b528
  .quad 0xf75d3ee4df88b932, 0x5035d174d96f2a0f
  .quad 0x2f73c82d5a360adc, 0xc36680f23db5a103
  .quad 0xdd0b59fdca0d1f25, 0xaf60f64753db8bf3
  .quad 0xafee7eac80c828d0, 0x165ffa72ec976c7b
  .quad 0xb703f76e0a2be921, 0x1f935eff489da765
  .quad 0x4bbed8e52d0db22, 0xee2d8c6b80c19ad6
  .quad 0x8b6d0daa08dd07f1, 0x70a6eb13b173ab37
  .quad 0x2394bdab6e522e81, 0xfb042bae05184d8d
  .quad 0x46e69966d496151f, 0xa7ae41fac3178684
  .quad 0x7fb48a69958e28b0, 0x4b8d24cae7bf2423
  .quad 0xd85eae13020e3710, 0x15e7039d255251c9
  .quad 0x7fc32daba03afe94, 0x3a3b5659df75d2a7
  .quad 0x1e688747d74c9319, 0x29809d149cd8ad6b
  .quad 0x1b2b0c259fa37f08, 0x931c5d9240acfbb9
  .quad 0xa22007fc4159c572, 0xc5067fe12eb9495d
  .quad 0xd3924fb860013b7e, 0x621d87ef284f7e2a
  .quad 0x64117c23ef481289, 0x4580da0b594211dc
  .quad 0x63f319596e6cd7c8, 0xa820cd4af4c38528
  .quad 0xafdd7a94b968ae9a, 0x41ef06cb730ba5ec
  .quad 0x1d5c55a278401b89, 0xc3d7bb71be6e0561
  .quad 0x167f185bfbd7aa7b, 0x8a2286479f15823a
  .quad 0x7cff387e50183fb, 0xcc4f71a63f8d39d8
  .quad 0x3d88d90b6ce8f83d, 0x626d1afd0c6bf19d
  .quad 0xe92dec05eb3d825e, 0x19436cb15390c857
  .quad 0x74c425be50cca1fa, 0x1e1d1fe6ff93387f
  .quad 0x85f55a2a451ac4f1, 0xb8e427f5d1ed7307
  .quad 0xb9aff5d286b22fd6, 0x7d41cbc8c27182ff
  .quad 0x564b720b82acb8b8, 0xd71ce8452884df85
  .quad 0x42a9dd24edb80e5d, 0x9569b6d65974a1b9
  .quad 0xb73eb2f8fd80e487, 0x44795bc23ddb6991
  .quad 0xbf26afca2bf3ada8, 0xcc58845ddc5c44da
  .quad 0xbea9fc9f8129012e, 0x3d7536437270ac20
  .quad 0xd02512bff7dc456e, 0x1e8f43a9a03374d2
  .quad 0xb331c9288017da1f, 0xbacc152c7a2600b4
  .quad 0xaf379d0e9a5cac4b, 0x7196e8c14d1061f0
  .quad 0x3cc3c9c7ca63526, 0xaa74f212da4a51cd
  .quad 0xae4b02d6f3eda934, 0xdbb245922f8e2530
  .quad 0x6f0672007e5ca722, 0xd048f97a1e4e8f83
  .quad 0xd8270e940ff4803d, 0x29d748c5d528622e
  .quad 0x7f1ab2c75e165784, 0x7f5e9f90dc5945a4
  .quad 0xf48e04903701d002, 0xe2bd94c923108069
  .quad 0xbc5c78f07d05bab9, 0xc0cb9f4e7a41866d
  .quad 0x1032b6fd362bccad, 0xd0e9c5f4b6472e69
  .quad 0x354dfdd55bdd4734, 0x74c8a86b2678cc4d
  .quad 0x53242378fa3fe144, 0xd89fe8df508ce464
  .quad 0xe66cb4a882f2e1a, 0x9f3e79c8f237234e
  .quad 0x3bd390ac2da227d, 0x63abc637ab9861de
  .quad 0x48c9d11a06306f88, 0x7cfa746de531e928
  .quad 0x652af32008495db3, 0x675a38dc57e8712f
  .quad 0x4b4847bbae48b1fd, 0xaa2360b0956f83f7
  .quad 0x8aff4008460952b8, 0xb26236ca94d81a0a
  .quad 0x99117f1a5927a428, 0x656a519282ba489e
  .quad 0x4900dc8b38c83e68, 0xd9bfd4cf76204bc2
  .quad 0x727eecf4f685bbd9, 0x7e4455edb768d8fc
  .quad 0x9079301eb602f1ea, 0x1a139e44e4ff9cec
  .quad 0x648a1517dd620f88, 0xeb6346cf30b80a92
  .quad 0xdcbd9a4e71c605d3, 0x690b52b42855d8c9
  .quad 0xdd585cef27d2d7af, 0x705be7716d26fb98
  .quad 0x7e3adcae61c3aa79, 0x41f07bffb183c975
  .quad 0x92ae62d145760b33, 0x3fdfd073f1050eef
  .quad 0x852e15aec30b7efb, 0x7c1b357361724bf0
  .quad 0xab444eace687a80, 0xcfc6e00ac4f5ee83
  .quad 0x5db929a227c63252, 0xf5279427fa1f9b8c
  .quad 0x2859a5e95245b9c, 0xed21da656892f06a
  .quad 0xe04318731291f2d9, 0xb616091986328e9e
  .quad 0xe87efb67cf710399, 0xfff89072f7e8408d
  .quad 0xb344242cfd108e70, 0xa3a82a8870e10512
  .quad 0x73a55d19d6e424c, 0x5a89c512cba2d1fc
  .quad 0xb629c1e252a9e375, 0x8010126c76322e60
  .quad 0x965f1c16535a21c6, 0xdb9fa4b05861eb7a
  .quad 0xd4b48096d131eab9, 0xf807d9b7eb599a26
  .quad 0x1afe9da388bdebf0, 0x1b373973837ccf46
  .quad 0x234ec6c18469b38b, 0x92d985b34bd317b5
  .quad 0x14a4d14993c0b9e0, 0xef0ad3f52bce05b8
  .quad 0x78b28480b2991cba, 0xc94a59b85180c30b
  .quad 0x718b7694ae59b8d7, 0x922799cea4c34492
  .quad 0xc3e0dd23d3a1a11e, 0xb337e744200d9997
  .quad 0x3e5e88589d7d1c63, 0xfacf3e2879117e0d
  .quad 0x4aa751dbd0691ae1, 0xbfb62a241dfc7c4
  .quad 0x2c61ffcd1e76f26b, 0xe33c50cd2b2a3b41
  .quad 0xab1d1e9244c58fa8, 0x5a896c0be896bead
  .quad 0xc337609e3ccb9361, 0x9039dd49f96fd6d5
  .quad 0xf584a152673b7700, 0x6dd76fd59fd3eab7
  .quad 0x106b0d2fa465adfe, 0x22bcd38231a36084
  .quad 0x5246fc6163bf5cde, 0xd414696dda9586f6
  .quad 0x5b5c680d2958b9b, 0x47b4fbeac3568186
  .quad 0x1c2d311fa611d191, 0x600a85c3de992043
  .quad 0xd8ed65c8686320e3, 0xdf28f7e17c2dafd9
  .quad 0x24dabed5782d5879, 0xee02705eaca87def
  .quad 0x8e25ae0de63c3cd, 0xfdf5438bb6cb3695
  .quad 0xb0bd5fd48218ef41, 0x4169982802a1dea6
  .quad 0xddc63a76cd2c4a75, 0x529655ff090854d2
  .quad 0x89db0a15e11633b9, 0xd091e3836c152402
  .quad 0x664d1f9f9bf0d9e1, 0x5c2296bcef27982f
  .quad 0x3735b724a54cdb7e, 0x1858cd774e876f7e
  .quad 0x6c1bdf45b2eacd68, 0xe46f9b92e34c5d9a
  .quad 0xbfb51416aa32cafd, 0x15f18818cf17db4e
  .quad 0xe095727cee25dd97, 0x831cc187a17db3b7
  .quad 0xe6543fbc3fa0612d, 0x540ec5fac986262a
  .quad 0x88c0751c433471e3, 0x6a2636a6de56e3af
  .quad 0xfb97643872ca66c4, 0xa70766b44465e755
  .quad 0xa878a1228040c964, 0x3a36e47e2c509aaf
  .quad 0x33cf2f40569c07a, 0x137451b124c6e6d1
  .quad 0x42e22a33e4a05340, 0x918db9dbcb9547c1
  .quad 0x1206ed674569d233, 0x17f41840aa9782fd
  .quad 0x6816d930eb2ce181, 0xc59a7648307fd739
  .quad 0x93544055b7991d68, 0xefaeb1e7a4ae9df7
  .quad 0x44942e274728b960, 0xd62977ec993ccbe0
  .quad 0xd2d23c64ef49833d, 0xe8c0e02752c3a5b4
  .quad 0xd196e653cea3446f, 0xfdaa04aaf1c9f586
  .quad 0x27374e496beca74, 0x2393b0f896ced3cc
  .quad 0xccdd2fe2ccc8650b, 0xf73de147063571d1
  .quad 0x4d474282c8643464, 0x460a6e2808b74289
  .quad 0x17b94824476626f3, 0x195a23f1e7819a1
  .quad 0xe4b1ac2a9aab826f, 0x118ec4b65c4be03f
  .quad 0x615042851d99f104, 0x6ffb5426ef613447
  .quad 0x4218041de4d65ca3, 0xf7d7d41df0f1d318
  .quad 0xcc00e529235ac2aa, 0xd481fe3e54791479
  .quad 0x770dab45db207368, 0x34aff23e78cdfab0
  .quad 0xef88c2b3870ac42a, 0x12803d9bf6613b60
  .quad 0xd465de9cb58ef1b6, 0xf2479b33be8d34c1
  .quad 0xd30ee182d1f592f, 0x4760f0a042bb350d
  .quad 0x6e7de228df9b2d9f, 0x9633b562d5f2800d
  .quad 0x4e4e4c812092902f, 0xd160dea148908efe
  .quad 0xff87c702f3e9abed, 0x6cc9334731459b3a
  .quad 0x4bd734d93f1b0b93, 0x7845577d8f12835c
  .quad 0xf02bbd153a465dce, 0x6af3c79ff1e234e1
  .quad 0xe8cb9eeded365bf5, 0x7346d94e2010c30d
  .quad 0x79a591d42505a0a1, 0x56aae22ed8ea8e88
  .quad 0x744023eedf9dadf8, 0x12ac6643a0095329
  .quad 0x152bb43a1fee8651, 0x7ce1e45dce6c6c4a
  .quad 0xe753796b61a964e7, 0xc0c291fb2e526ad5
  .quad 0x7d7c0bb93b2f6776, 0xdeed4900a0653153
  .quad 0x665ab148dbf65c2f, 0x80b463800b1cd08c
  .quad 0x2d0ef60ce81a1414, 0xfbd182e5fe135a53
  .quad 0xa6cb41cf787084fd, 0x36643dcb50037344
  .quad 0x755c9c7b99ea1c60, 0x5ee23d2f129e30e8
  .quad 0xfffe9473c2caffbc, 0x368a693311ece22c
  .quad 0xa9b1d0113daf42d8, 0xfed088d0c4853291
  .quad 0xc8e0b5828eea1777, 0xbe6bbbe11584d4d8
  .quad 0x6bdcde1211238c47, 0xe838b90213f982ae
  .quad 0xb590833e2c563803, 0xe0cf513b4995dd0
  .quad 0xe3739c1403b59f7b, 0xb95fc61caa0e9e21
  .quad 0x72abe76cd1cfd035, 0x2a802edbdfa44ea8
  .quad 0xe01b78187685ed35, 0xf25fad90abcd504
  .quad 0x1e244c336dd2361e, 0x8a2ba43d59730261
  .quad 0x34c5dd542db5f06c, 0xdd11b0e07b5a23d7
  .quad 0xbba522b73312a833, 0x46b67c20345d4e14
  .quad 0x3071d9c35e511bc, 0x119151f56b311ce2
  .quad 0x7a23007b8eb5fda3, 0xa4d846c58f96c10
  .quad 0x9f631e9d9f35c8c9, 0x11f4e096e6bbd6df
  .quad 0xb3c5d5341d95a24c, 0x7748fef3512c065f
  .quad 0x9595a3cf080710cb, 0xacba9b088eda0405
  .quad 0x5973f52195f963d2, 0x674a896326be13fe
  .quad 0x3c61ef02c9c90250, 0xcf24459a59a6f514
  .quad 0x4b856af8145e9902, 0xbacfbdeed5f74ae8
  .quad 0x9cd655657af3f484, 0xd82b2cfaf9624a87
  .quad 0x6432b1253552fd07, 0xc8f78f640177267b
  .quad 0xeb5b3772aa4d5d2a, 0xa77176006f0d4579
  .quad 0xd146f2d7a4a8b0f6, 0x96ee842be5c285ae
  .quad 0xf596e29342adbc7, 0x2436dbdbfb84db3b
  .quad 0x812a3f6abf142626, 0x14c6bd1c64d9cc81
  .quad 0x83f939bd9cd6a523, 0x78369458d1fd01f6
  .quad 0x84523eafb44bdd7e, 0x7845abd840fecc64
  .quad 0xc6cd7b6ddeffd772, 0x9bc54425442f5f4b
  .quad 0xbbccaddeb6bc65fc, 0x53819cbd347fbcfd
  .quad 0xf6cef5aa8e9792f2, 0xe5abaaff2956b633
  .quad 0x92fd0c00c3f5b84d, 0x44772d10d9eb0c48
  .quad 0x8af54d7631bd7df5, 0x772042d77cb926c7
  .quad 0xeb471de6809fdee1, 0x41867506f22be4f7
  .quad 0xf568399139d83d6b, 0x8e157e85a96cfca9
  .quad 0x6a63048eeffac6b1, 0xb03522c842cf64d7
  .quad 0x6b555add812b997, 0xa93bd22c3ece3d04
  .quad 0xf0e6218247fe5bfd, 0x28202a6eed64ccd0
  .quad 0xffab1f1100f0ba58, 0xa94111f22161ad1
  .quad 0x9b0877092cdc0878, 0x67f3613e5765d3aa
  .quad 0xc8409c1c6f0c8bb, 0x188b98d6d0b3a245
  .quad 0x23b7429adeec8ee, 0x9da170244a99c547
  .quad 0x1e78752781334ce2, 0x91142433be7f48ae
  .quad 0xcfd77f6fbd070f95, 0xf5037150d37e1d89
  .quad 0x9f6c30afcab4a2b0, 0x14f24c3eb77118f8
  .quad 0x37f0035eff2bf5cf, 0xd2d2e2a0efa7618e
  .quad 0x1302cdfac935a2b4, 0xf4df008c0b8b3b95
  .quad 0x96e7e7a928e86fb7, 0xdad7a0377bd4df90
  .quad 0x6e8609ba726d4636, 0xb5413d7ca7f01f78
  .quad 0x989dcf9e58f65cc9, 0xb4976ae49bf2be94
  .quad 0xeb26a3e7c67ccfc1, 0x9b22b21ffd67bbee
  .quad 0xce8146c74fd43784, 0x4fb8f726dbc66eae
  .quad 0x3573054a18221f9e, 0x119a593912593ce1
  .quad 0xfab04f27e9da87cb, 0xb23783cf6d3bc1e5
  .quad 0x3f79d57d9eba849e, 0xdb3f18d1410cd3c1
  .quad 0xfa4c1d14ffa9a4d7, 0xa21aab0984f9460d
  .quad 0xd35cf9e44d6e67, 0x350b2bc6e1be7822
  .quad 0xa42fd3171a93bab1, 0xcc8079dafdaed179
  .quad 0x85e00200c0a06a9d, 0x9b99592bda016d76
  .quad 0x94b996413e8c06a7, 0xde06b62b78bff2e0
  .quad 0xb74acd6b583505fb, 0x1090177b1e8df04e
  .quad 0x328b2664ff990e4b, 0xc87a45d2bf1d9e69
  .quad 0xeae18b125acd671c, 0xb5607b4cd4ec5968
  .quad 0xc9cd6caf6c505ca9, 0xd7b1f31ae61ea673
  .quad 0x808ae66a1b29b5bc, 0xd3b44fff34ebae9b
  .quad 0xbbb20a5bc09a0f94, 0x4914e2093a6ad052
  .quad 0x5c6c81ddff80f373, 0x2e16bc3bdc1577c3
  .quad 0x9d254e79e7b1414, 0xc0bff7b6a0ecf8d8
  .quad 0xa9218734665b1084, 0xd6cb22aa674910af
  .quad 0xe0b087064c2be0c6, 0x90cf640281c3d456
  .quad 0x6f88b31f2d3fa428, 0x288b570e2eb219e9
  .quad 0xea918c38add812df, 0x2b8a61f2b86fb582
  .quad 0xb0b5b73399a93aab, 0x1b4a13a4b9b0e9b3
  .quad 0x6c65023a5fc2c05c, 0x30aca42aa3377788
  .quad 0xcaa04871d6a6def5, 0x4e1c7e93e43f7c6d
  .quad 0x6bd958118d22494e, 0xebc6b39b8986ec01
  .quad 0x4b2128dc88d9a059, 0x450c58166bca768a
  .quad 0xfd7acb932c53dbf7, 0x2ff9029f7ba52a79
  .quad 0x6ab38d0a63623305, 0x296d5fb73d784c0b
  .quad 0x41ed6d1ee9470a05, 0x27d60d4282737cae
  .quad 0xac39e351f34b42c5, 0x98a1e4e968a1fcf7
  .quad 0x73fcac504fddc1e9, 0xe207be3585674c0b
  .quad 0x4a761a4fe4cd09a6, 0xa8a208e53d3f5f85
  .quad 0x11dc6a2de8ba2bb9, 0x5e3c0a5f4c5d8367
  .quad 0xbf1fd8841e2d770f, 0x1c1a2a8ef63626c1
  .quad 0x165d932493bc8cd3, 0x63b1f963ecb3ac22
  .quad 0x7a7ad8f7db9b80ad, 0xfb5a08ec60009bae
  .quad 0xab2893bbfcbc43d, 0x442c36b844aeab36
  .quad 0x6d428629b7431dc1, 0xa3c6111a117e148
  .quad 0x11e0ba74db07a531, 0xf834940915ec1100
  .quad 0xd864343b4d7442bc, 0xd00341a12af1993e
  .quad 0x2cb7845ea81561b3, 0x925536fa7bdba798
  .quad 0x4232c7906894c599, 0x8f8e93aaeed6612f
  .quad 0xd4a3ece08c59bab1, 0xc4f8c5b3f233f809
  .quad 0xefc2efef7a2dfd8, 0x9876b062b9aace26
  .quad 0x291edf06ea6c0f37, 0x945093c99393960c
  .quad 0xaf27e94fbc3d2bcb, 0xf09a1101f86ee497
  .quad 0xd9dcfcd955a52ffd, 0xefb37bb45f2687cd
  .quad 0xd1d79dd5c187b022, 0xaf07f96be5f2a273
  .quad 0xa6c7854aa7e0b7f6, 0xe01838b42e47c864
  .quad 0x9bc649a872b0963d, 0x7eefe9884678ed49
  .quad 0x9d96da987905adb4, 0x95c52d601be4cfe4
  .quad 0xe0d557056d570038, 0x3376a6bbea83880a
  .quad 0x67c5b91ba0fc7ced, 0x8f07bd2ad9df1ded
  .quad 0x8c62f6a5a28e885a, 0x2140284de14df44c
  .quad 0x2ca784eee80542f3, 0x3486dc14442e7ca5
  .quad 0x6ace89b17e862c25, 0xbda3ad8a3c5e7c24
  .quad 0x7dcd2b2ec1f4df25, 0xb0da6a043b81f0dc
  .quad 0xc1057b8499e95ed7, 0x78be8b92dc8ca841
  .quad 0x639895bf7e090be8, 0xbf2697bffa3aa911
  .quad 0x8bc4e0327d57ad04, 0xa8e6030b621e82a7
  .quad 0x491ecdfc09c958da, 0x6bb78aa9fc74366e
  .quad 0x88d979346feb5007, 0xf84f8ddd8d38dd6e
  .quad 0x1eda136b04e218ab, 0xb317df67e9338c05
  .quad 0xe77951f583560b89, 0xd249196b8bf32fb0
  .quad 0xed059051c4f73b2d, 0x96068a93490adfa0
  .quad 0x9146912be6b5503f, 0x5513bd70fb64985a
  .quad 0xa6db6ce12de73eed, 0x8b5fd3c6e7a041a5
  .quad 0x3c074748c8d49cf6, 0x9477df5425183539
  .quad 0x5ca2ceb4ecbcc8ee, 0xc63ea9293e4127bc
  .quad 0x40296d621252d249, 0x8701f62587fd183b
  .quad 0xbe4a727a4486cb91, 0xfd8358bce0ba7bd2
  .quad 0xf1a50c64aa50d9ad, 0x59f488897a31545e
  .quad 0xd74da675256fb133, 0x6a4414026f2a6be4
  .quad 0x95aa69ccbeeb2e49, 0xdb274674806f3358
  .quad 0x7e301a30362fd4a3, 0xac02deb1e9b935ba
  .quad 0x9bbbe3066a169519, 0x1ea1d4854b5458e6
  .quad 0xcdf3b67619d80971, 0xa7be59bde9428002
  .quad 0xa078ac17a8e21b4a, 0x12e9fee6a9c7d848
  .quad 0xe28287216f637e38, 0x82398d308d977c58
  .quad 0xf6e73f7f03f2fa5a, 0x2c8135a22da5bfd9
  .quad 0xea097806c54af698, 0x60c45967f9e8c5ba
  .quad 0x20e0fb56e7ff42ed, 0xefc21dfec6f278c6
  .quad 0xd89bc0f0e5fb2e3d, 0x639737fff2187159
  .quad 0x25eeeefb621d36c7, 0x3917173a84950493
  .quad 0x5d8225ffc9157ce6, 0x62808f97d118558d
  .quad 0x894624d6f4793731, 0xceab777cc1e48b18
  .quad 0x21ef86ba927557f8, 0xb4432a395cf7ab68
  .quad 0x6f48c3059ebf9133, 0x38b25c1b772d1aca
  .quad 0x26bccd2d1ec3aec5, 0x63c450a21bab7729
  .quad 0x292a9dbc4a36981d, 0xf6a434a2d97137a
  .quad 0xdec90939cd664806, 0x902077d807fddb4f
  .quad 0x46475af7281ebacc, 0x9e53badd9396626e
  .quad 0xc2189bc7075ebf54, 0x9e5ed9f448da60ab
  .quad 0xabab382801def9ab, 0xf69d6275fda8bb5f
  .quad 0x31bdb8aa62a96f3a, 0x52481e91e51baec7
  .quad 0xea1dc1a07b279516, 0x96a68f11c4d0ce0b
  .quad 0xda106a288b102409, 0xc78e7ebf330e3a02
  .quad 0x54a734e1b1662514, 0xa2b0f792ad69f1cd
  .quad 0x2779ff864e0fb4b1, 0xb93e8616c3154212
  .quad 0xb4fe95dc429aa57f, 0x31b89be9477f44e3
  .quad 0x58b9b0239069cfe7, 0x2d8d7bf4080e8470
  .quad 0xaeeb9f0f8f33858c, 0x1e045823e80af6cb
  .quad 0x6894d0f2c38ddbe, 0xa70f7449f50e8854
  .quad 0x9b90f57d0b338d3b, 0x4f988f913b7ebc6e
  .quad 0x7857564d2b6a08c1, 0x8498daf57e059b2f
  .quad 0xb09cf3ea669a8d2c, 0x9377e3f87a120a4c
  .quad 0xab376ef4af4f9923, 0x428335a2363fb1c7
  .quad 0xa700b18ca67f1695, 0x61b595dd16a3a002
  .quad 0xb10b27b059937938, 0x7dfba5176302db6e
  .quad 0x7e87122b49df8b19, 0xb0a3b02bb28a13cc
  .quad 0x4d0db65ea163daf1, 0xe107ac8a2f222c1f
  .quad 0x223eef97a3da657a, 0x36436ab83ecf8403
  .quad 0xb7ed420d00642a64, 0x4d8e05d5f3d2f5c4
  .quad 0xb8b3e73162196f1, 0x8cf1a5f67bad3a9
  .quad 0x6a424468587f8462, 0x83b10f855fd00b94
  .quad 0x58e65b19f01d22e9, 0x6b263b293cb3bb1c
  .quad 0x305df7b3ae9f8d35, 0xb7c0d5033bc6b182
  .quad 0x6dbc5352448c0e07, 0x21d39351bf342db3
  .quad 0x5a9692d744e67868, 0xd043da022b627739
  .quad 0x910986dc1d2f1dab, 0x76b706b8edbadde7
  .quad 0x5693d8c1b601ca01, 0xdfb6b2df9062eac0
  .quad 0xff9422c412d234e4, 0xe224dce144cc3ad5
  .quad 0x8cd27315e5a03724, 0xd51d65ff45c6b2ea
  .quad 0x4805024c8c6acae6, 0xb4f28d12572e14ff
  .quad 0x1f0b8260dff6e5b5, 0x67eb492b0bd5ac66
  .quad 0x108b852e194b6a51, 0xbb074c1946c1e63a
  .quad 0x96b2487ebd6a5cdc, 0x626f1ad2783f9eb7
  .quad 0xa2adb3ce1e3bce7, 0x2b6bc44e51bf4910
  .quad 0xf54e7d5ec79d5a75, 0x726fea971151bb2
  .quad 0xa31fc4d7315674b3, 0x21805fc7cbef2e06
  .quad 0x22316d1f676ffef5, 0x7c79589258f3114b
  .quad 0x7a3ae6779b4187f0, 0x76b818017a9ef5df
  .quad 0xb9f1ed90da10c1de, 0x4e2cb55ee838d103
  .quad 0x8b999be251bcb3a6, 0xf7c277292a9bc949
  .quad 0x52cfb87921a76aaa, 0xc5349f01c33f29dd
  .quad 0x90e5149ecf3b7a6d, 0xe0a028747c4f6197
  .quad 0x7acb3e8ddd768803, 0x29e4f1f1fc1df2d5
  .quad 0x1dda10efcb65728e, 0xb0bdf85e773b54ed
  .quad 0xc49052b20ed6d957, 0xa452f8deadd56f8b
  .quad 0x38edadfb6465fd5e, 0xe7ca037ff7975361
  .quad 0x3b5143b860fb10bc, 0x4115de2e6f3dd2df
  .quad 0x45e3a9e717e6b396, 0xe1b4ce09b421abb
  .quad 0xa285213e1588fbdd, 0xf48c78fdc31686d3
  .quad 0xdbf6e1f62d15976c, 0x8bc24ba1a92a5d82
  .quad 0xac0bcf335ce62f9d, 0x31959ace51505ecd
  .quad 0x6bd4ff1762188c6b, 0xe02800971cc54d61
  .quad 0x4f2cab0c2aeaf5ff, 0x936fd3ba163efcc1
  .quad 0x47a0ccd9fd58656b, 0xb26764b63189e9d7
  .quad 0x92128692a8023b2f, 0xe3b5d2e20f14d3d1
  .quad 0xc56ed631cc602ada, 0x3d5178ff0e9341c4
  .quad 0xc7dc41c493f48112, 0xabb9f5466f4091a7
  .quad 0x40f0e80a5479e3db, 0x299dcc00004d10ff
  .quad 0xd7b0086cbf5e7c12, 0x34c2cf0bea8670b4
  .quad 0xd419588ec96708cd, 0x324331afa64af914
  .quad 0xd3244f0de1585f31, 0xf04d13fe13938d9e
  .quad 0xa5c970a0466f2218, 0xbabb979d9d0be615
  .quad 0xb9ea641e8f7796ef, 0x5ebfc0816f4a69af
  .quad 0x368db340e02c1110, 0x54da12f32c2afa5b
  .quad 0xc590cf19cce6e1d8, 0x9bee181b9e7f58
  .quad 0xfc8a95d7c4234d35, 0xa4bbbdaaab3111a8
  .quad 0x36f62d4e93daa0b7, 0x894c233a942acd4f
  .quad 0xcfe184f8fcc0dc6e, 0xad8fcc0759dee4cf
  .quad 0x2a85ccca19cccc9a, 0x842b329a1da7d545
  .quad 0xe4d1f8ed4d2d75c5, 0x73709bf5f2c905f9
  .quad 0xe996e9e957969e92, 0xca90b70a82c7ddc3
  .quad 0x9fa19c9c2d7d48ab, 0x6b99b31987f07ff7
  .quad 0xf252755c74344ff1, 0xdfd08637fcaa44fe
  .quad 0x17bb0fb92eb1bfab, 0xf082abdc44b1ef5a
  .quad 0x4ad7e2cd1a66a069, 0x7f673262d33a8d2
  .quad 0x471e0ee75f3b5a9d, 0xd18d0f7c17773b7f
  .quad 0x3888e625d3e7aefe, 0x1355184756afe166
  .quad 0xab7b1cf76d78d1b1, 0xab21d1cbadad68e9
  .quad 0x27629589adcad144, 0x4f68e801fdad0e07
  .quad 0x2ffcbcf3e4bbed, 0x25ab83ab49adcaa0
  .quad 0x88a71ace4c5cdb79, 0xc79a2b84bda0a928
  .quad 0x86e63b2b484b25e7, 0xdf2c25f0d249222b
  .quad 0x79ff680743d8e35e, 0x9a885afc31716066
  .quad 0x221891c30fa0e33e, 0xc9b0c7a58b94bcc0
  .quad 0xa48003b27c0f9561, 0x7fce1a749def80ec
  .quad 0x849cc147541c4e22, 0x3379f2629b7f33d2
  .quad 0xc6b007accbf55c8b, 0x69fbc57d28b19430
  .quad 0xc6496a71de1056aa, 0x563290914a9018d0
  .quad 0xd07848d59ce95aa0, 0x647ae2e1c8c6e408
  .quad 0x36b8adbd7c97515b, 0xefc205e95049af42
  .quad 0x3bcc1681ceaaaeeb, 0xcd96009608d18504
  .quad 0x2c25429c141bf1df, 0x4c404d4f6ae021f9
  .quad 0x6cfa2317299883f6, 0xff44b4ae86157290
  .quad 0xab0e0bce287ad32a, 0x6b452f978e01a096
  .quad 0x5766767079396449, 0x154ddcb7be8b7174
  .quad 0x504c11da178eb565, 0x14f64501a3aeae89
  .quad 0x382d97d1536257ac, 0xbe228ea27190b723
  .quad 0xa7c46dfdf34f013a, 0xa5b3d198aaceb937
  .quad 0x6f5e08d784520cc3, 0x2c0e082981ac5183
  .quad 0x23671a7669aebc42, 0x50b0d62809e3a3ca
  .quad 0x2fdab1886dc1da4, 0x762cd60903a0f08d
  .quad 0x9e2372adf08734c6, 0x8cb8011ed16c149e
  .quad 0xccbc20a06a908850, 0x3810a35f5a57743e
  .quad 0xa171a568f99dc35b, 0xb9e71db2c54b54f7
  .quad 0x278f999cad96ff61, 0xafa54ce24ccacd6
  .quad 0x5e1d437ea7018227, 0xcd4c7fe50283fedd
  .quad 0xaafb0ad6b67f8d51, 0xfb349a9b0d37a447
  .quad 0x253da0a69fd0811b, 0x3da67683038f5c81
  .quad 0xd74e17eae75ef169, 0xce84ee55100a494d
  .quad 0xa218d83c186cf1bf, 0xe6d43d893506bfb1
  .quad 0x655adaa2a6521cda, 0xb814dbeb098016c2
  .quad 0xd5b6368f23407b7b, 0x5899647e0258f34f
  .quad 0xbe2aeb1eba60cafa, 0xfd6232a48b04a773
  .quad 0x51b30aceb554d5db, 0x3a44e99355875a22
  .quad 0x4c449237aef68bdb, 0xf47839ae3ad261b8
  .quad 0xa2fb3323e250f4be, 0xfd5fcd830a15fe1c
  .quad 0x98cb0b8d0fcdae82, 0x79195a483a8dfe
  .quad 0x9fc7e0c232bf4da0, 0x8b478b658b38f330
  .quad 0x89588d2951a013b, 0x9a5b872e85948e2f
  .quad 0xa1b3c90ebde38ece, 0x42c8bae870f89b5c
  .quad 0x12787855430d3e0a, 0x2aecef702a771553
  .quad 0xd966c22dba2a6546, 0x31c97c5487078bd8
  .quad 0x111689edba9969a6, 0x33626f77ee81c303
  .quad 0xfd43831ce1571a99, 0xf7363c72676ffcfe
  .quad 0x8a7cd8e6274002f1, 0xfc6b64c3d7df8356
  .quad 0xeb0280742d7ec0ad, 0xf0b7dcbf753e22d8
  .quad 0x969eaa09c81df6f5, 0x6e42bad3753a6934
  .quad 0xe738b4da63527ce3, 0x75b8e9f604c1a1f5
  .quad 0x11b8ca0baf958031, 0x3e572bd4d1249dac
  .quad 0x8c66a0912b4ac30, 0x3a953b647f2da3bf
  .quad 0xcd6f4f4614b17ff8, 0x97a9ac5b4f099811
  .quad 0x84147a35d7012822, 0x7c25ab9db373979a
  .quad 0x7791750a70562e96, 0x582d85399f5630f2
  .quad 0xf4713146642b6755, 0x5ea7b3603819a3fb
  .quad 0x6374601d768c5dcd, 0x6e5f699bed5d9822
  .quad 0x238a26067790f733, 0x1d98679d8043f424
  .quad 0x8637f4f97e37d4dc, 0x2923cadad57afb3a
  .quad 0xb69754318425953c, 0xe3dc3af0dff8ddec
  .quad 0xdd08bbbdacb25978, 0x406191e469954786
  .quad 0xee1075a2cf21d890, 0x19b8be0ff387928
  .quad 0x18559721dafe154d, 0x4ce91379bb3f7879
  .quad 0xd156d33c17723a37, 0x734ea95a25a59f82
  .quad 0xcf99bf4e9fc4c8f9, 0xfd9c04cb418f7c61
  .quad 0xf717e6228b903f23, 0xaa76054a64f54f6f
  .quad 0xf29dfabc172a9de9, 0x2b7ff0eaed41da0b
  .quad 0xd888e89350b208f7, 0x88b3cd178779668e
  .quad 0xff070e123525b76a, 0xf5d939fda4dc4870
  .quad 0x1cc3e478b9573c1e, 0x5ae45926dc71481f
  .quad 0x5ff9c4cf93787a94, 0x8ff4652b71e591b
  .quad 0x2782ac192cc79a5d, 0xd6f0f308acccb2fa
  .quad 0x230c6fb15368ebb9, 0xb8cd3b4dbecd8221
  .quad 0x6c864abf3b987306, 0x57c9197802e59de7
  .quad 0xc93dcb58e54a35c9, 0x108d459557f42dae
  .quad 0x6a5881671f802776, 0xdd64d7760aa7c395
  .quad 0x7da7df0c39787585, 0x6e54219682c45046
  .quad 0xa38499aab991d5c6, 0x48216ac9d5878266
  .quad 0x3c77e535c7f0b15, 0xeaa5743d8df53627
  .quad 0x45cad44818cba072, 0x1217716c9087c4fd
  .quad 0xc22e28e28379949a, 0x70cd4fbf34d06e0e
  .quad 0x36e50f5d950cbe26, 0xae4ce6fa33e83782
  .quad 0x6709fac7084b3ea3, 0x716ec5268d71bb67
  .quad 0xcf5e92dd42f58e4c, 0xa64073d3ba8d66f9
  .quad 0xf54b097d270f3d56, 0xc262c0a05ce957f1
  .quad 0x5a33403547bf1f29, 0xae795561934736e1
  .quad 0xd6b898133abc108b, 0xa7981b4b4052a1ac
  .quad 0x8011ed02014f1c30, 0x16163a56c248f0d8
  .quad 0x68bf1e8dcb12d92a, 0xe0d75f8d0fc2ee73
  .quad 0x45f11b244e0b37b3, 0x36bd6c097ff8e07e
  .quad 0xf2d5e0cda0a002ed, 0xc425904dabe4249a
  .quad 0x8591508f36c29e78, 0xf5f5f25b2eb11f8a
  .quad 0x237ab892c2444696, 0x5e8a9d287c24fd93
  .quad 0x8f2c3f8dedc12cf5, 0xb3d7b22218f1f75b
  .quad 0xadd57ef9d4c2735d, 0xe20eb8856417aacd
  .quad 0xc92ea6e618bc92c1, 0x8fcde96e6b68161b
  .quad 0xecf3d0fe19bfeb82, 0xf63533e4a6ef5f
  .quad 0xeaf522d70d3c258d, 0x13dc071978b326cc
  .quad 0x50fc98358c923eee, 0x3768527f7f4dc78b
  .quad 0xe239de1644a5156a, 0x16079d1346dabf3e
  .quad 0xe04c487d191d0788, 0xa81d8e82008ab30a
  .quad 0xc00166cef4ce7b24, 0x91d7a9268ebd563f
  .quad 0x58a993dd3f5ee4b7, 0x9e9fbb038ae10beb
  .quad 0x4009124516466110, 0x608789117a0f3d24
  .quad 0xf33ecad708b07454, 0x170ddf61653d46d4
  .quad 0x962bcd1a0d943019, 0x9e07d2f3f2754617
  .quad 0x114c9679dc66e9bb, 0x61764d3366742135
  .quad 0x31a6c509fe4d416a, 0x5d568ee24619c1a5
  .quad 0xc760b2b1878f1d79, 0x11ddb210a728dde8
  .quad 0x853442ddf2fe15dd, 0xf7d199b5e085d291
  .quad 0x4df5054a3c396d34, 0xa45dd04cc8d1bf4d
  .quad 0x683166546c330683, 0x2fdc819d43482bb9
  .quad 0xde0096868a8c59ae, 0x9f89c6281189e1ce
  .quad 0xd71f0a995ab51943, 0xff04e8595efb091c
  .quad 0x7a1069c00f610f8b, 0x1d74860d30498fd2
  .quad 0xcdde83d02a7b396e, 0x37be0cfdfdb91feb
  .quad 0x923009d1c2dd0190, 0x15c4e438d15c030d
  .quad 0x12b4e260accfd43e, 0xaa84d3f57a242498
  .quad 0xf8629aeecc0a277e, 0x57a5da164c0fd23d
  .quad 0x55edf7349d4c6b39, 0xec2ebd9a30674d6
  .quad 0x10c751cd6c012165, 0x75152414d71d176d
  .quad 0x3c6babd2067d99fe, 0x26d19c50e7688cd3
  .quad 0x52223f18dcf3450a, 0x2ee2391d89967b56
  .quad 0x89f296c3f042a5b2, 0xd29eb8f52bdc8730
  .quad 0x51d527c4cbd38e08, 0xdd5929d2e697cfea
  .quad 0xc7d9a250c165d005, 0x136b237516956cae
  .quad 0x896fc316e5b884bc, 0x41f24028ffd9885c
  .quad 0xe2d254cc7b458149, 0xd11f085a0b19236a
  .quad 0xc21d69e33b8c524d, 0x428167b37a13a256
  .quad 0xc695c08a36e978e7, 0x72ad1a381ed90bf5
  .quad 0xfc59bf8fa279d562, 0x663aa195b8a010f0
  .quad 0x79c595c5018274d0, 0x750d5d122ebab174
  .quad 0xcbef94e27487a47f, 0x4c35e39d49b9750f
  .quad 0x71b3db8bc59669a, 0xb13aa9672527997
  .quad 0x8b9db1c046563fc9, 0x761d29af36682db8
  .quad 0x4bca084f180f69ae, 0x4a8efc53c296cb85
  .quad 0x1a5664696ef5baa1, 0xaeaaec490b05f128
  .quad 0xb7f7a37fbb284a2, 0x4786ac726cf3a9a5
  .quad 0xa780a79131f4fb77, 0x4e7da44f2c218fc5
  .quad 0xa3ffd56a890a1228, 0xda0254c5cbf8efb1
  .quad 0x33c8f8a6c737bffd, 0x9dcaff1741dd79f0
  .quad 0x6a7372e9bfdbb15c, 0xad560c56d7c74ad9
  .quad 0xf0d03017bf6e6bca, 0x69a363162dc4cb2
  .quad 0x61aef54337ac5821, 0xb980bf4040653c3d
  .quad 0x523627557c237086, 0xde6e70b5cdbad191
  .quad 0xc2e7fcdea203ca9f, 0x631072674df47475
  .quad 0x39217e76baa2cf93, 0xc2c9e673503d6d30
  .quad 0x408e077c6683fa94, 0xe4fb6ae1e6f9a79b
  .quad 0x9f43079a82ec074a, 0xc4aa39fb6117a12d
  .quad 0x29280052766b6b46, 0xf7c7b038487c00d4
  .quad 0x3d4339abcf55252c, 0x2a54c7b2960ab7a0
  .quad 0xa6323e32577ec503, 0x65eb21e8c1058aea
  .quad 0xe560ad99485c2b80, 0x58ede6a90e1027c8
  .quad 0xa66bf2e5b143cb97, 0x165da8b4e2b0b63d
  .quad 0xdc7a8cf6454f40bd, 0xe2b56159aba4010c
  .quad 0x74a10d36841c865c, 0x269d84726379538d
  .quad 0xebadd07c424b0d6d, 0x9064ebb3884e85c7
  .quad 0x43256bd0c10e408b, 0xa27907812b74add2
  .quad 0x91cea9f306ca6a4, 0x32e991c8cc19e460
  .quad 0x3ce3ac6c14203231, 0xa0bbb859bde610e6
  .quad 0xb49ad3128e9f410f, 0xc93a1bb222ee41cb
  .quad 0x1731ef1103b21eeb, 0x1ccd39384fcfeccf
  .quad 0x5ee33c7b3e42d741, 0x8c919ab74a866cd3
  .quad 0xbbad1f8c996980b7, 0x76936526766bacc4
  .quad 0xec105046c61d51db, 0xaed5498c87ec500
  .quad 0xb1219c71d64061b2, 0xedcddddee6eb1106
  .quad 0x39e4f79374927cf8, 0x9e11149477c06110
  .quad 0x6879131a08ce5bf3, 0xde63260f0bc73378
  .quad 0xab30738916782448, 0x49a1c63ea67367b0
  .quad 0xe564e11619dade25, 0x465ba4fd9dba0063
  .quad 0x4c2a0b39d0dc7211, 0x479daeeb564b07b2
  .quad 0xeb8fa2c66e150718, 0x43d37a41c411b328
  .quad 0xc72084577441892b, 0xd3eb14a8c4ec8d4d
  .quad 0xa2c2c43f03d1ef67, 0x8710c70ecadc8401
  .quad 0x3cdbe84c6c947171, 0x18351f376f805a85
  .quad 0x3b49fa669264c0f0, 0x10c8c8446233656c
  .quad 0xeff12ee7ea36c6de, 0xcdca79a3839ffaaf
  .quad 0xd1d8c06905f1578f, 0x194923295468cd32
  .quad 0xb94e71ebc8486924, 0x79358fa30f2433e8
  .quad 0x8e768333470f3b71, 0x9c03228897effbb2
  .quad 0xb8b0d2947edf1859, 0x5c1d09df89aafd6c
  .quad 0xc247eabd3af944a4, 0x3edd5e322e52703d
  .quad 0xfd506698dcc88ebe, 0xdbe1856314afe3b1
  .quad 0xe7425f430eb4ecc4, 0x6188d53c4ca5b3c8
  .quad 0x9e114184ca2941de, 0xf689c5a0c8ba37cd
  .quad 0xa2a2bc3d46bcdd7e, 0x372b126142c19b32
  .quad 0x703deff5be234c18, 0x435bb33f0a451845
  .quad 0x5a3e3624f1cf3f1d, 0x801d8588760d79c1
  .quad 0xd5bf0fd4b350cb8f, 0xaafb224c9a34c7e0
  .quad 0x197283153c729784, 0x84e79cf032cfcbca
  .quad 0x56f7196174c44480, 0x9cb825f865b995c2
  .quad 0x62c8abd857977388, 0xd6fbeaefb3c7d095
  .quad 0x51be4084e6619e54, 0xaa5e8e456dc7fbb0
  .quad 0x4893486ee7e5043a, 0xaa846ab2e6aabb58
  .quad 0x229605203107b7ac, 0x4cd69b8408bee8b0
  .quad 0x639bd902cc9246df, 0x13923064715c4f58
  .quad 0xe33589f3dee540d2, 0x6671fd0ac2c8b6bd
  .quad 0xd219d4a3c3e40ea0, 0x7fd18ac7e09db7c2
  .quad 0x57b1ad8339c07d9b, 0x45deab1e366c94b1
  .quad 0x22181a3dc2d34be0, 0x99f8c4b21d4e5bd8
  .quad 0x4f63a8fba47c7aca, 0x3d4d4259bb39f0e9
  .quad 0xcecc984afe33cf68, 0x68ccbac1c1bef7af
  .quad 0xdeaeb3fdd2fa60fe, 0x829cddaf089f9baf
  .quad 0xcabeb3d745b95245, 0xee05c9305525262e
  .quad 0x2ce6e3b99a912783, 0xab4db8e93fc574fc
  .quad 0x7eb53d18cbd0f777, 0x19e93dc81235a210
  .quad 0xef00504cd5edd376, 0xf2214d25b335c0af
  .quad 0x5a61b75909c0a984, 0x9af039720bec4fce
  .quad 0x6b6d7703a905fa19, 0xf3cfa8441592cf0a
  .quad 0x776e39717848a906, 0x14d03a7fb9149b54
  .quad 0x137e751c03c1bd45, 0xd8bd9c1cb7639115
  .quad 0xc12267b356192798, 0xd143a23acd043818
  .quad 0x5e60cf1177048ba8, 0x361fc22200e66f4b
  .quad 0x2b2e0a212156ff3e, 0xd181629762292ca0
  .quad 0xf5e527fcc74ce816, 0x47d9e24cdf91e405
  .quad 0xff80a50248522daa, 0xf7863862ad80b21e
  .quad 0x8e5faaaca9eb3214, 0xaf2cb2c2037ba824
  .quad 0xb8a0f2cf9315bca5, 0xfe7227476529d75d
  .quad 0x152b69c4be32258f, 0x7208a0fc74158058
  .quad 0x9fed5e37a61f2c08, 0xaec57a28278a9972
  .quad 0x3ed4c71e1eaae6ab, 0x7e6df0a2e647b3e7
  .quad 0xde93185a1a7073bc, 0x58f357b59e5bb570
  .quad 0x3f759533321c858a, 0xcdf677221f8b977c
  .quad 0x4cbf8981af5d7e85, 0xb9441fe2433899f1
  .quad 0x6fa94039a5c2eaa4, 0x64fe6e9b53cb6e4f
  .quad 0x53ff765ac68e7a3c, 0x69abbc80cf7f97d6
  .quad 0x39348f2295ebbf45, 0x4ca81674d030d3cb
  .quad 0x710b0764f5e9b03e, 0x23dafeb7a2abad74
  .quad 0x5da0093a77b33844, 0x577421739885dc31
  .quad 0x5ca67ef2eed71be1, 0x972e6286684d7d11
  .quad 0x87463d44615ff080, 0x5feccaa2fd371bf3
  .quad 0xdbea375c3dd5e3bf, 0x69c6b1211a750444
  .quad 0xa49984f0a0fa6170, 0xf83be8bbc99cad4a
  .quad 0xeb61ec9f804e59ce, 0xedc76e15066e4565
  .quad 0xc843ab49333c8e2, 0xa0096566a5f07f56
  .quad 0x200c89c776e67ab2, 0xc2284d6428405bec
  .quad 0xa6e17f374007888, 0x9adae06a9e4b8ae7
  .quad 0x5f4a4d72a20da587, 0xb98a1fb1acdca83b
  .quad 0x846c903a1c2ecff8, 0x420a2aec9021bd6
  .quad 0x246d5890795924e0, 0x4c53e41e528d89ab
  .quad 0xe63f4c507688361e, 0xf137eedd6be5f6f1
  .quad 0x1184051051e79af0, 0x3bbf7f950cf18fbd
  .quad 0xca39e862af79bf0f, 0xfe9b1e9705953a17
  .quad 0x90172c5c82bd78f6, 0x49e23a8be1643e40
  .quad 0x832d0b3b95c1ceb0, 0xc10f1a07d14b329b
  .quad 0x169b26cf43b944a3, 0x5cdebb45d80838b9
  .quad 0x239bcdeabca52c95, 0xae6cef08eb028f26
  .quad 0x89e0bbebc541c79a, 0x232bb228eadc0db
  .quad 0x9e517bdc95ef2d31, 0x3fa1f5c4fb6ecc94
  .quad 0x9d0b8d357ce01b17, 0x4c41847eceef7388
  .quad 0x989f93e73d3fec4f, 0xc7359dbe7edf89bd
  .quad 0xab01bf3e3a055a43, 0x8623516f77dada8b
  .quad 0xf9661a6aefef7ca6, 0x87119a145a1798c0
  .quad 0x84d01be145e71143, 0x8ff495e87f5cce34
  .quad 0x65f5c94beed07b79, 0xc056238525c0032
  .quad 0xa7a02fe983597fc7, 0xc06fbad9397d32ac
  .quad 0x671365fd55f7dfe1, 0x9ad823b8ba0ff93e
  .quad 0x36c4b4204d3ee0b6, 0xcb542dd4aa24ad8a
  .quad 0x2c020ecb66b6d2fd, 0x35c659eb09341ddf
  .quad 0x7f6db4af8ac0e7f2, 0xe0ecb5f5aa28bd4c
  .quad 0x56b500760837225e, 0xe5c23eb6a9e5f14e
  .quad 0xa134885931230e95, 0xf3d2b30208570db9
  .quad 0x7cc524d6ac69b6d4, 0x81573dd399f42f1f
  .quad 0x7d264c3a73411e25, 0xc90ec3476528a74d
  .quad 0xece1a87f4746a550, 0x85b65c5c2b1c83fc
  .quad 0x7850f1cf27e1e564, 0x15039aa4b6f38a56
  .quad 0xf83dbc68faed5385, 0xf3213c0606034037
  .quad 0x7dbeefed7f1b84bd, 0x4a59ee2ec8c760a3
  .quad 0x41eee26504a7e8b4, 0xae25218450c5cf07
  .quad 0x40521e70e1716a93, 0xdd5beb72e3dc60ec
  .quad 0xe6b26d00bd258d74, 0xf95ba5aec4921c2d
  .quad 0x3406c29ee14adfa9, 0xb8a2f6a6d21e12f6
  .quad 0xd798d4ec1868d6a4, 0xb8667515e89a90f9
  .quad 0xa91605dba5aa31b0, 0x99b1a87401f6f8fc
  .quad 0xed3843e25dc88fe2, 0xb4128eabf752cb3d
  .quad 0x655d80a63d2488dc, 0x81d5d3c23ffa28ca
  .quad 0x921728fc90280bee, 0x600b7613a25743a3
  .quad 0x6ce34425c24a3713, 0x3f2e947356e29185
  .quad 0x34480a9ae67966bb, 0x3d8b16b2bd680fbe
  .quad 0x65e9e32bde29d478, 0x18c848ac88e0200a
  .quad 0xda04ab41f1ccf8ba, 0xc7f3f3cccf0795fb
  .quad 0xe291b4edaf66fab0, 0xf044083e1203e168
  .quad 0x2e72f5a7233c2aa9, 0xbcb5dfb549a5a976
  .quad 0xe7fef3d78fbaccc0, 0xa7c7104b8e23e772
  .quad 0xb8824ef1b912ca3b, 0x8d1af69e4c7cfd6f
  .quad 0xb12d8d1621297224, 0x29fe6109098760df
  .quad 0x88d7c7d06eaa3bd6, 0x3d2091a99ef69caa
  .quad 0x8fdcbd22bf70e6eb, 0x26753288f4bcb89c
  .quad 0xd16fe34662156e2f, 0x911c4370809ad184
  .quad 0x1208b09a488c7507, 0x9ff7f1382543afa9
  .quad 0xf32596805b7fb9b0, 0x8af880fe323847d3
  .quad 0xc06590c7be21c12e, 0x4919452d865a0220
  .quad 0x38c6d6d880a08e78, 0x4b9bd58db5af0041
  .quad 0x31a1eafc1f1e7bff, 0x815937e3173d710
  .quad 0x7361437292a036f2, 0x843748f663201857
  .quad 0xbd3c70cb63ba04f8, 0x8b6161f83cdcb7a6
  .quad 0x6b1cf7fcccdbab0e, 0x6563e274e0f26ec6
  .quad 0xa3a6c27ec9e5c48c, 0x4f1d170ab2ee91f0
  .quad 0xd1f7d2a825d541c, 0x8b180367371d380f
  .quad 0xd090134d71ecdf27, 0xe879cd30ba54fbea
  .quad 0xb023db532845075f, 0x97a9f0a970a995a6
  .quad 0x94f1dde38d5633a3, 0x45af29bb383afbe
  .quad 0x36c5f8d52d5e72a4, 0x6e1b264f83b3340c
  .quad 0x86937a507444fbbe, 0x93d4468fbda962c4
  .quad 0xc7c07bcd662028a, 0xd50112aacca76334
  .quad 0xe9c50425469000da, 0x99dab87d00ec6c54
  .quad 0x9a26641c6866b4db, 0x8e3a8837e18529cb
  .quad 0x7b2842e1c16a8fd, 0x13ef68e5902b9fc
  .quad 0x7af80a0b80fabe0e, 0x4b4696e73e6f6941
  .quad 0x422888452b2ed351, 0x4c31384f9d309589
  .quad 0x56eff2bade906707, 0x3b847b2540bf1dae
  .quad 0x6fb78a62a3624eea, 0xb212fcc1b285b7ae
  .quad 0xe34ad9744707fea1, 0x9fb41fcef2a69f3b
  .quad 0x99f621c34ce3fe84, 0x9eeb5895ef7c4608
  .quad 0x2eebe3b371c12a18, 0xa9658057452122f4
  .quad 0x45733beb3a929637, 0x7d6e6f9b0947a618
  .quad 0x1a794e3a5bac4872, 0x8661a08688e74387
  .quad 0x26e6cc481b5004a5, 0xe2589e3db462b3e5
  .quad 0x60d3070b1a79a054, 0xc0409701821e6df1
  .quad 0x47c36e13babbe300, 0x385abda5f0e620b2
  .quad 0x510292d1d482bb6c, 0xe5352803ca0c40b4
  .quad 0x265aba6e30cce999, 0x50c7925c309ab296
  .quad 0x9bae43973942d432, 0x4b397bd672c94360
  .quad 0x401e07974646c729, 0x9eb37190ba60dd85
  .quad 0xa5a93d084088861f, 0x5d7ef2e633b13dca
  .quad 0x101478a8341551cd, 0x1deabd7dd7eb6111
  .quad 0xf09dac5a122b9c44, 0x22b1758badf9c875
  .quad 0xb40d1ccd830bb4d4, 0x9e064715212ee35f
  .quad 0x90fd07e1e1763e8b, 0x14608f5607a687b4
  .quad 0x31f51dcf68e46cd6, 0x80ec7a60b02f3cac
  .quad 0xed60b2621e4696ff, 0x3ec2e2698dc8fb0
  .quad 0x7ac636685228f6ef, 0x5d6fe36aa770c8a
  .quad 0x48cb1e5bdb1578f, 0x847c1b988065bfb8
  .quad 0x7e7f161c634da74d, 0x95e2d4cd2c0c9ed3
  .quad 0x4f305d7646d2be9f, 0xb580d6c04bf90e99
  .quad 0x43f73beb6b51cbcd, 0x3147f7c772d06233
  .quad 0x94ac33bb6a28c18c, 0x1b71208952c6a0a2
  .quad 0x2cf764237720381c, 0x110673a123ba5100
  .quad 0xe510e65dfcf8cb0d, 0x3da6e9fe6cb0a322
  .quad 0x27a76b0600984af6, 0x22275b3ae9d9de9b
  .quad 0x51f67d0161921b5f, 0xbe516d518cfc0b74
  .quad 0xe6f65822eed514d3, 0x12b5725e81805140
  .quad 0xb954a715463934ce, 0x16ecdd2ab2c94704
  .quad 0x9299a066aea92701, 0x9c30aef7e58aed0
  .quad 0x2a308cdda2c2696f, 0x98cbabb5ab3a2244
  .quad 0x7baca6b6c5ca195a, 0xe9691a2740e6ff0f
  .quad 0xf3b6b088f72118a8, 0xb3bce1ce2597f454
  .quad 0x1a1967d6b05b8a7c, 0x9aca88522e668b2d
  .quad 0xa7df626d8f1bb5c5, 0x4b0664fba5c411b1
  .quad 0xf789dd2b26775e89, 0x3731317f0948bea2
  .quad 0xb4e9bacea775c9fc, 0x6f52edc646a6e37f
  .quad 0x11e29104cfdc671e, 0x2c474f2761c3b1da
  .quad 0xe89304c1506bfd29, 0xde22ac01ac38b319
  .quad 0xafb04e67cb6a43a8, 0x6a8ec48f83648ff
  .quad 0xa844f8be11853b31, 0xf8c35c4295a82635
  .quad 0xfbfdef1587529b80, 0x39c7a4c4713a2770
  .quad 0x6a0d47f2870337e4, 0x141c2c103700e5ae
  .quad 0x9b25d8aa5fd356cc, 0x9e922f2f60c67802
  .quad 0x3d6c9b80186ff00, 0x63735540e41060bd
  .quad 0xdb6d52fa7f6950f9, 0xd88e0648aa9188d9
  .quad 0x91357d48feb5cc36, 0x847aeffb544ab850
  .quad 0x4109e130fa64399e, 0x1685d880ec139c0e
  .quad 0xa5a299a0abcf9850, 0x3dec4a0092762437
  .quad 0x912e70adca1604e4, 0x7333b4a064a3ec03
  .quad 0xe154260a350b73a4, 0xf49af31629ad1f76
  .quad 0xc384f06573a6da6a, 0xe0545d0bdfed6b2e
  .quad 0x4f74f7807adda188, 0x37745bd135a5388c
  .quad 0x2f5d696704b3e1db, 0x899ae46bc1fbb9c6
  .quad 0xeb723bce9d8a1c43, 0xb734828ee5ee6d93
  .quad 0xfeba95cb3a4497bf, 0x31d9b11a5538f1d
  .quad 0xb255059507841840, 0xbc06d0abd6131b52
  .quad 0xc02e07b8f2317bcd, 0xdbc66401083d4db1
  .quad 0x28b8411144c4af91, 0x39954ca91b3485b7
  .quad 0xe07c4748fa833825, 0x2fd52ea38b2578cb
  .quad 0x76b41aa662eab686, 0x8ec4790617a94c39
  .quad 0xd8486b49abc14b1d, 0xa9467ddfeda7eecb
  .quad 0x8be41ee730abbf40, 0x570669f7f351de7
  .quad 0x434f8f6fc40b8cf1, 0x2befcb3280bd9ff8
  .quad 0x226a03028d4774ff, 0xb86612a1efa4bfc5
  .quad 0x7d9a5a8c6049a6bd, 0xdf0d757d23fd570a
  .quad 0x99fc89dcb249c01f, 0x7f9da85bea3d5930
  .quad 0x6af08508a4fd8ee4, 0xc40c4e80e249f97
  .quad 0x3c87a87c9d696436, 0x58cf08f98d8e3d3e
  .quad 0xa03877ed781c717b, 0x7df880311e17efa0
  .quad 0x2e52e7e1e729db0a, 0x692509feddf77adb
  .quad 0x5a9dcc9e39f89839, 0xeefc6efa220d897e
  .quad 0x21f586d8fa1f2fb4, 0x1a18af7018183d34
  .quad 0x63784feaeeb29b71, 0xe7df880f423d185f
  .quad 0xd20f4a297d03bc2d, 0x3ab3e358510e7b33
  .quad 0x670ff34f1c95a855, 0xf9f1a7af35f157d4
  .quad 0x60cd6eec4d7e56ed, 0x102bbf12b9f7516
  .quad 0x1377c14981f21773, 0xb3489d53d687aace
  .quad 0x3ed1a04386ecb21c, 0xc52991f8442cbe4
  .quad 0x76680923c869e320, 0xdf9c28e458f66aa2
  .quad 0xb8670d2463c936b4, 0x8bc84e9159197a46
  .quad 0xa8c82f4a12fa187c, 0x23f2e715b53259e4
  .quad 0xbef31895a34710ca, 0x63b3c635010000f6
  .quad 0x6dce9bd4668235fe, 0xe8745ec8546b5eb3
  .quad 0x1b91e9de8846d7fc, 0x6e60783557a526e0
  .quad 0x99deb2b99c1b99b4, 0xd2c5eae86252d71c
  .quad 0x7812d45317379f62, 0x183b05d2f694d0a5
  .quad 0x460d624a200a2955, 0xabbfcc8258b557a1
  .quad 0x1ecb0bcbd8932069, 0xfe97e61f24984a2
  .quad 0x4d80e1e616cceac4, 0xbaef264d2510ae7f
  .quad 0xe0e6878e7448af24, 0xc8b12ea2aafd8514
  .quad 0xb617b5651669345f, 0x9bc630d58a06ec4
  .quad 0xaca80b0dcb59581c, 0x4da563c395f5e1a5
  .quad 0xe8bb566644991edb, 0xee758f8cbc0a72e3
  .quad 0x1187279803ab9a30, 0xb2d4f6d96e377dda
  .quad 0x1a00b6f3b5738b24, 0x12b21cf6a6d1b493
  .quad 0x57732fe5a29124bb, 0xe868e013b340343e
  .quad 0x73fec96dc84f9349, 0x6f74cc24d96bc6bf
  .quad 0xc4225dcbc421d2d4, 0x3d5b2469f60ba06
  .quad 0xbced5b0fa53ab57c, 0x777b28e859b13717
  .quad 0x20fa320f1d20ba80, 0xd240177348cee2bb
  .quad 0x792f3aaa24ba34b1, 0x3f569d1c0a2e674b
  .quad 0xdd50ac4137d17251, 0x97a95d039a521b74
  .quad 0xb66df27fa1b41023, 0x794865992822c1e2
  .quad 0xe158a58ab72cc397, 0x4803d9ba80d7a44f
  .quad 0x21bbc8a3a16df16, 0x4f01a5229685cce8
  .quad 0x22957a5140cf8037, 0xc0cd2ba8584e934a
  .quad 0x5b7e7f19d32d276, 0xf6447a78ff907640
  .quad 0xd7cf45e4a8006147, 0xd924b8c0e1272fca
  .quad 0x9467cdf6f2099ac0, 0x51fe7650d70f253b
  .quad 0x30a97432c1b60a12, 0x45abd99555424ba8
  .quad 0xc6f5553e17568cc7, 0xa150893aa5c533ae
Lu_base384x_table_to:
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
