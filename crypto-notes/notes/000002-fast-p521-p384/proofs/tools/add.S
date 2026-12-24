#include "fastp_asm.h"
/* a + b mod n on P-384, on bytes: the subject of sysv_faults.py and strict_faults.py */

FASTP_TEXT fastp384_sc_from_bytes_x86
/* r = b mod n, for any bytes b of the length of a scalar. */
  .p2align 6
FASTP_LOCAL fastp384_sc_from_bytes_x86
#@ stack 56
  leaq -56(%rsp), %rsp
  movbeq 40(%rsi), %rax
  movbeq 32(%rsi), %rcx
  movbeq 24(%rsi), %r8
  movbeq 16(%rsi), %r9
  movbeq 8(%rsi), %r10
  movbeq (%rsi), %rsi
  movq %rax, (%rsp)
  movq %rcx, 8(%rsp)
  movq %r8, 16(%rsp)
  movq %r9, 24(%rsp)
  movq %r10, 32(%rsp)
  movq %rsi, 40(%rsp)
  movq $0, 48(%rsp)
  movl $0, %eax
  movq (%rsp,%rax,1), %rax
  subq Lp384_shell_cecec196accc52973(%rip), %rax
  movl $0, %ecx
  movq 8(%rsp,%rcx,1), %rcx
  sbbq Lp384_shell_c581a0db248b0a77a(%rip), %rcx
  movl $0, %esi
  movq 16(%rsp,%rsi,1), %rsi
  sbbq Lp384_shell_cc7634d81f4372ddf(%rip), %rsi
  movl $0, %r8d
  movq 24(%rsp,%r8,1), %r8
  sbbq $-1, %r8
  movl $0, %r9d
  movq 32(%rsp,%r9,1), %r9
  sbbq $-1, %r9
  movl $0, %r10d
  movq 40(%rsp,%r10,1), %r10
  sbbq $-1, %r10
  movl $0, %r11d
  movq 48(%rsp,%r11,1), %r11
  sbbq $0, %r11
  sbbq %r11, %r11
  testq %r11, %r11
  cmovneq (%rsp), %rax
  cmovneq 8(%rsp), %rcx
  cmovneq 16(%rsp), %rsi
  cmovneq 24(%rsp), %r8
  cmovneq 32(%rsp), %r9
  cmovneq 40(%rsp), %r10
  movq %rax, (%rdi)
  movq %rcx, 8(%rdi)
  movq %rsi, 16(%rdi)
  movq %r8, 24(%rdi)
  movq %r9, 32(%rdi)
  movq %r10, 40(%rdi)
  leaq 56(%rsp), %rsp
  retq
FASTP_END fastp384_sc_from_bytes_x86

FASTP_TEXT fastp384_sc_add_x86
/* r = a + b mod n, all below n. */
  .p2align 6
FASTP_LOCAL fastp384_sc_add_x86
#@ stack 56
  leaq -56(%rsp), %rsp
  movq %rdx, %r10
  movq 0(,%rsi,1), %rax
  addq (%r10), %rax
  movq 8(,%rsi,1), %rcx
  adcq 8(%r10), %rcx
  movq 16(,%rsi,1), %r8
  adcq 16(%r10), %r8
  movq 24(,%rsi,1), %r9
  adcq 24(%r10), %r9
  movq 32(,%rsi,1), %r11
  adcq 32(%r10), %r11
  movq 40(,%rsi,1), %rsi
  adcq 40(%r10), %rsi
  movl $0, %r10d
  setb %r10b
  movq %rax, (%rsp)
  movq %rcx, 8(%rsp)
  movq %r8, 16(%rsp)
  movq %r9, 24(%rsp)
  movq %r11, 32(%rsp)
  movq %rsi, 40(%rsp)
  movq %r10, 48(%rsp)
  movl $0, %eax
  movq (%rsp,%rax,1), %rax
  subq Lp384_shell_cecec196accc52973(%rip), %rax
  movl $0, %ecx
  movq 8(%rsp,%rcx,1), %rcx
  sbbq Lp384_shell_c581a0db248b0a77a(%rip), %rcx
  movl $0, %esi
  movq 16(%rsp,%rsi,1), %rsi
  sbbq Lp384_shell_cc7634d81f4372ddf(%rip), %rsi
  movl $0, %r8d
  movq 24(%rsp,%r8,1), %r8
  sbbq $-1, %r8
  movl $0, %r9d
  movq 32(%rsp,%r9,1), %r9
  sbbq $-1, %r9
  movl $0, %r10d
  movq 40(%rsp,%r10,1), %r10
  sbbq $-1, %r10
  movl $0, %r11d
  movq 48(%rsp,%r11,1), %r11
  sbbq $0, %r11
  sbbq %r11, %r11
  testq %r11, %r11
  cmovneq (%rsp), %rax
  cmovneq 8(%rsp), %rcx
  cmovneq 16(%rsp), %rsi
  cmovneq 24(%rsp), %r8
  cmovneq 32(%rsp), %r9
  cmovneq 40(%rsp), %r10
  movq %rax, (%rdi)
  movq %rcx, 8(%rdi)
  movq %rsi, 16(%rdi)
  movq %r8, 24(%rdi)
  movq %r9, 32(%rdi)
  movq %r10, 40(%rdi)
  leaq 56(%rsp), %rsp
  retq
FASTP_END fastp384_sc_add_x86

FASTP_TEXT fastp384_words_to_bytes_x86
/* b = w as big-endian bytes where keep, else zeros; w fits the length of b. */
  .p2align 6
FASTP_LOCAL fastp384_words_to_bytes_x86
#@ stack 0
  movq 0(,%rsi,1), %rax
  andq %rdx, %rax
  movq 8(,%rsi,1), %rcx
  andq %rdx, %rcx
  movq 16(,%rsi,1), %r8
  andq %rdx, %r8
  movq 24(,%rsi,1), %r9
  andq %rdx, %r9
  movq 32(,%rsi,1), %r10
  andq %rdx, %r10
  movq 40(,%rsi,1), %rsi
  andq %rdx, %rsi
  movbeq %rax, 40(%rdi)
  movbeq %rcx, 32(%rdi)
  movbeq %r8, 24(%rdi)
  movbeq %r9, 16(%rdi)
  movbeq %r10, 8(%rdi)
  movbeq %rsi, (%rdi)
  retq
FASTP_END fastp384_words_to_bytes_x86

FASTP_TEXT fastp384_scalar_add_x86_body
/* a + b mod n */
  .p2align 6
FASTP_STATIC fastp384_scalar_add_x86_body
  pushq %rbx
  vmovq %rbx, %xmm15
  pushq %rbp
  vpinsrq $1, %rbp, %xmm15, %xmm15
  pushq %r12
  vmovq %r12, %xmm14
  leaq -96(%rsp), %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  leaq (%rsp), %rdi
  leaq (%rbp), %rsi
  callq fastp384_sc_from_bytes_x86
  leaq 48(%rsp), %rdi
  leaq (%r12), %rsi
  callq fastp384_sc_from_bytes_x86
  leaq (%rsp), %rdi
  leaq (%rsp), %rsi
  leaq 48(%rsp), %rdx
  callq fastp384_sc_add_x86
  leaq (%rbx), %rdi
  leaq (%rsp), %rsi
  movq $-1, %rdx
  callq fastp384_words_to_bytes_x86
  leaq 96(%rsp), %rsp
  vmovq %xmm14, %r12
  vpextrq $1, %xmm15, %rbp
  vmovq %xmm15, %rbx
  leaq 24(%rsp), %rsp
  retq
FASTP_END fastp384_scalar_add_x86_body

FASTP_TEXT fastp384_scalar_add_x86
/* a + b mod n
 * void fastp384_scalar_add_x86(uint8_t r[48], const uint8_t a[48], const uint8_t b[48]); */
  .p2align 6
FASTP_FUNC fastp384_scalar_add_x86
#@ stack 12552
  pushq %rbp
  movq %rsp, %rbp
  leaq -16(%rsp), %rsp
  andq $-64, %rsp
/* 12480 bytes of stack below here; every page is touched on the way down */
  movq %rbp, (%rsp)
  leaq -4096(%rsp), %rsp
  movq $0, (%rsp)
  leaq -4096(%rsp), %rsp
  movq $0, (%rsp)
  leaq -4096(%rsp), %rsp
  movq $0, (%rsp)
  leaq 12288(%rsp), %rsp
  callq fastp384_scalar_add_x86_body
#@ cut clear
  xorl %r8d, %r8d
  xorl %r9d, %r9d
  xorl %r10d, %r10d
  xorl %r11d, %r11d
  xorl %edi, %edi
  xorl %edx, %edx
  xorl %esi, %esi
  vpxor %xmm14, %xmm14, %xmm14
  vpxor %xmm15, %xmm15, %xmm15
  xorl %eax, %eax
  xorl %ecx, %ecx
  vpxor %xmm0, %xmm0, %xmm0
  leaq -12480(%rsp), %rsp
/* 4288 to 8448 bytes below the aligned place are not used, and a signal's frame puts no register of the call there */
  movl %eax, %edx
  xorl %eax, %eax
  movq %rsp, %rdi
  movl $504, %ecx
  rep stosq
  leaq 8192(%rsp), %rdi
  movl $536, %ecx
  rep stosq
  movl %edx, %eax
  xorl %edi, %edi
  xorl %edx, %edx
  xorl %eax, %eax
  xorl %ecx, %ecx
  movq %rbp, %rsp
  vmovq (%rsp), %xmm0
  vmovq %xmm0, %rbp
  leaq 8(%rsp), %rsp
  vpxor %xmm0, %xmm0, %xmm0
  retq
FASTP_END fastp384_scalar_add_x86

FASTP_RODATA d_add
  .p2align 3, 0x0
Lp384_shell_c581a0db248b0a77a:
  .quad 0x581a0db248b0a77a
  .p2align 3, 0x0
Lp384_shell_cc7634d81f4372ddf:
  .quad 0xc7634d81f4372ddf
  .p2align 3, 0x0
Lp384_shell_cecec196accc52973:
  .quad 0xecec196accc52973
FASTP_TEXT
