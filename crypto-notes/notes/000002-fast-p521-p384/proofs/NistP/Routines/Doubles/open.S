#include "fastp_asm.h"
FASTP_TEXT open_text
Lfastp384_open_base:
  movq %rsp, %r13
  subq $23808, %rsp
  andq $-32, %rsp
  leaq 128(%rsp), %rbx
  movq %rdi, 9664(%rbx)
  vmovupd Lu_doubles+0(%rip), %ymm0
  vmovupd %ymm0, 9344(%rbx)
  vmovupd %ymm0, 9088(%rbx)
  vxorpd %xmm0, %xmm0, %xmm0
  vmovupd %ymm0, 9376(%rbx)
  vmovupd %ymm0, 9120(%rbx)
  vxorpd %xmm0, %xmm0, %xmm0
  vmovupd %ymm0, 9408(%rbx)
  vmovupd %ymm0, 9152(%rbx)
  vxorpd %xmm0, %xmm0, %xmm0
  vmovupd %ymm0, 9440(%rbx)
  vmovupd %ymm0, 9184(%rbx)
  vxorpd %xmm0, %xmm0, %xmm0
  vmovupd %ymm0, 9472(%rbx)
  vmovupd %ymm0, 9216(%rbx)
  vxorpd %xmm0, %xmm0, %xmm0
  vmovupd %ymm0, 9504(%rbx)
  vmovupd %ymm0, 9248(%rbx)
  vxorpd %xmm0, %xmm0, %xmm0
  vmovupd %ymm0, 9536(%rbx)
  vmovupd %ymm0, 9280(%rbx)
  vxorpd %xmm0, %xmm0, %xmm0
  vmovupd %ymm0, 9568(%rbx)
  vmovupd %ymm0, 9312(%rbx)
  vxorpd %xmm0, %xmm0, %xmm0
  vmovq %xmm0, 9648(%rbx)
Lfastp384_open_base_signs:
  movq $0x8989f34a999d6b46, %r8
  addq 0(%rsi), %r8
  movq %r8, 9600(%rbx)
  movq $0x53f2f926dba7ac42, %r9
  adcq 8(%rsi), %r9
  movq %r9, 9608(%rbx)
  movq $0x1c4e593f05e46910, %r10
  adcq 16(%rsi), %r10
  movq %r10, 9616(%rbx)
  movq $0x00, %r11
  adcq 24(%rsi), %r11
  movq %r11, 9624(%rbx)
  movq $0x00, %rax
  adcq 32(%rsi), %rax
  movq %rax, 9632(%rbx)
  movq $0x00, %rcx
  adcq 40(%rsi), %rcx
  movq %rcx, 9640(%rbx)
Lfastp384_open_base_leaves:
  leaq 11136(%rbx), %rdi
  xorl %r10d, %r10d
Lfastp384_open_base_column:
  leaq 9600(%rbx), %rbp
  leaq Lu_open384table(%rip), %rdx
Lfastp384_open_base_leaf:
  call Lu_open384leaf
  addq $512, %rdi
  addq $4096, %rdx
  addq $6, %rbp
  leaq 9648(%rbx), %rax
  cmpq %rax, %rbp
  jne Lfastp384_open_base_leaf
  xorl $1, %r10d
  jne Lfastp384_open_base_column
Lfastp384_open_base_plan1:
  movq $-256, %rax
Lfastp384_open_base_limb2:
  vmovupd 11392(%rbx,%rax,1), %ymm0
  vsubpd 11904(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb2
  movq $-256, %rax
Lfastp384_open_base_limb3:
  vmovupd 12416(%rbx,%rax,1), %ymm0
  vsubpd 12928(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb3
  leaq 1024(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 1536(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb4:
  vmovupd 13440(%rbx,%rax,1), %ymm0
  vsubpd 13952(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1920(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb4
  movq $-256, %rax
Lfastp384_open_base_limb5:
  vmovupd 14464(%rbx,%rax,1), %ymm0
  vsubpd 14976(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2176(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb5
  leaq 1792(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  leaq 1280(%rbx), %rsi
  leaq 2304(%rbx), %rdx
  leaq 2560(%rbx), %rdi
  call Lu_open384mul
  leaq 1024(%rbx), %rsi
  leaq 2304(%rbx), %rdx
  leaq 1280(%rbx), %rdi
  call Lu_open384mul
  leaq 2048(%rbx), %rsi
  leaq 1536(%rbx), %rdx
  leaq 1024(%rbx), %rdi
  call Lu_open384mul
  leaq 1792(%rbx), %rsi
  leaq 1536(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  leaq 2304(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 1536(%rbx), %rdi
  call Lu_open384mul
  leaq 1536(%rbx), %rsi
  leaq 1536(%rbx), %rdx
  leaq 1792(%rbx), %rdi
  call Lu_open384mul
  leaq 1792(%rbx), %rsi
  leaq 1536(%rbx), %rdx
  leaq 2048(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb6:
  vmovupd 11648(%rbx,%rax,1), %ymm0
  vsubpd 12160(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb6
  leaq 2816(%rbx), %rsi
  leaq 2560(%rbx), %rdx
  leaq 3072(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb7:
  vmovupd 11392(%rbx,%rax,1), %ymm0
  vaddpd 11904(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2688(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb7
  leaq 2560(%rbx), %rsi
  leaq 1792(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  leaq 3072(%rbx), %rsi
  leaq 3072(%rbx), %rdx
  leaq 2560(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb8:
  vmovupd 2688(%rbx,%rax,1), %ymm0
  vsubpd 2944(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3456(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb8
  leaq 3328(%rbx), %rsi
  leaq 2560(%rbx), %rdi
  call Lu_open384carry
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb9:
  vmulpd 2688(%rbx,%rax,1), %ymm2, %ymm0
  vsubpd 2944(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3456(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb9
  leaq 3072(%rbx), %rsi
  leaq 3328(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb10:
  vmovupd 11648(%rbx,%rax,1), %ymm0
  vaddpd 12160(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3200(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb10
  leaq 3072(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 3328(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb11:
  vmovupd 2944(%rbx,%rax,1), %ymm0
  vaddpd 3456(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3200(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb11
  movq $-256, %rax
Lfastp384_open_base_limb12:
  vmovupd 12672(%rbx,%rax,1), %ymm0
  vsubpd 13184(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb12
  leaq 2816(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 3328(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb13:
  vmovupd 12416(%rbx,%rax,1), %ymm0
  vaddpd 12928(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb13
  leaq 1280(%rbx), %rsi
  leaq 1792(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  leaq 3328(%rbx), %rsi
  leaq 3328(%rbx), %rdx
  leaq 1280(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb14:
  vmovupd 1408(%rbx,%rax,1), %ymm0
  vsubpd 2944(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3712(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb14
  leaq 3584(%rbx), %rsi
  leaq 1280(%rbx), %rdi
  call Lu_open384carry
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb15:
  vmulpd 1408(%rbx,%rax,1), %ymm2, %ymm0
  vsubpd 2944(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3712(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb15
  leaq 3328(%rbx), %rsi
  leaq 3584(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb16:
  vmovupd 12672(%rbx,%rax,1), %ymm0
  vaddpd 13184(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3456(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb16
  leaq 3328(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 3584(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb17:
  vmovupd 2944(%rbx,%rax,1), %ymm0
  vaddpd 3712(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3456(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb17
  movq $-256, %rax
Lfastp384_open_base_limb18:
  vmovupd 13696(%rbx,%rax,1), %ymm0
  vsubpd 14208(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb18
  leaq 2816(%rbx), %rsi
  leaq 1024(%rbx), %rdx
  leaq 3584(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb19:
  vmovupd 13440(%rbx,%rax,1), %ymm0
  vaddpd 13952(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb19
  leaq 1024(%rbx), %rsi
  leaq 1792(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  leaq 3584(%rbx), %rsi
  leaq 3584(%rbx), %rdx
  leaq 1024(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb20:
  vmovupd 1152(%rbx,%rax,1), %ymm0
  vsubpd 2944(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3968(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb20
  leaq 3840(%rbx), %rsi
  leaq 1024(%rbx), %rdi
  call Lu_open384carry
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb21:
  vmulpd 1152(%rbx,%rax,1), %ymm2, %ymm0
  vsubpd 2944(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3968(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb21
  leaq 3584(%rbx), %rsi
  leaq 3840(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb22:
  vmovupd 13696(%rbx,%rax,1), %ymm0
  vaddpd 14208(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3712(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb22
  leaq 3584(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 3840(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb23:
  vmovupd 2944(%rbx,%rax,1), %ymm0
  vaddpd 3968(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3712(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb23
  movq $-256, %rax
Lfastp384_open_base_limb24:
  vmovupd 14720(%rbx,%rax,1), %ymm0
  vsubpd 15232(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb24
  leaq 2816(%rbx), %rsi
  leaq 2304(%rbx), %rdx
  leaq 3840(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb25:
  vmovupd 14464(%rbx,%rax,1), %ymm0
  vaddpd 14976(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb25
  leaq 2304(%rbx), %rsi
  leaq 1792(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  leaq 3840(%rbx), %rsi
  leaq 3840(%rbx), %rdx
  leaq 1792(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb26:
  vmovupd 1920(%rbx,%rax,1), %ymm0
  vsubpd 2944(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb26
  leaq 2304(%rbx), %rsi
  leaq 1792(%rbx), %rdi
  call Lu_open384carry
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb27:
  vmulpd 1920(%rbx,%rax,1), %ymm2, %ymm0
  vsubpd 2944(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb27
  leaq 3840(%rbx), %rsi
  leaq 2304(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb28:
  vmovupd 14720(%rbx,%rax,1), %ymm0
  vaddpd 15232(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb28
  leaq 2304(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 3840(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb29:
  vmovupd 2944(%rbx,%rax,1), %ymm0
  vaddpd 3968(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2176(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb29
  movq $-256, %rax
Lfastp384_open_base_limb30:
  vmovupd 15488(%rbx,%rax,1), %ymm0
  vsubpd 16000(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb30
  movq $-256, %rax
Lfastp384_open_base_limb31:
  vmovupd 16512(%rbx,%rax,1), %ymm0
  vsubpd 17024(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb31
  leaq 2304(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 3840(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb32:
  vmovupd 17536(%rbx,%rax,1), %ymm0
  vsubpd 18048(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4224(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb32
  movq $-256, %rax
Lfastp384_open_base_limb33:
  vmovupd 18560(%rbx,%rax,1), %ymm0
  vsubpd 19072(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4480(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb33
  leaq 4096(%rbx), %rsi
  leaq 4352(%rbx), %rdx
  leaq 4608(%rbx), %rdi
  call Lu_open384mul
  leaq 2816(%rbx), %rsi
  leaq 4608(%rbx), %rdx
  leaq 4864(%rbx), %rdi
  call Lu_open384mul
  leaq 2304(%rbx), %rsi
  leaq 4608(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  leaq 4352(%rbx), %rsi
  leaq 3840(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  leaq 4096(%rbx), %rsi
  leaq 3840(%rbx), %rdx
  leaq 4608(%rbx), %rdi
  call Lu_open384mul
  leaq 4608(%rbx), %rsi
  leaq 4352(%rbx), %rdx
  leaq 3840(%rbx), %rdi
  call Lu_open384mul
  leaq 3840(%rbx), %rsi
  leaq 3840(%rbx), %rdx
  leaq 4096(%rbx), %rdi
  call Lu_open384mul
  leaq 4096(%rbx), %rsi
  leaq 3840(%rbx), %rdx
  leaq 4352(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+64(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb34:
  vmulpd 15744(%rbx,%rax,1), %ymm2, %ymm0
  vaddpd 16256(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 5248(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb34
  leaq 5120(%rbx), %rsi
  leaq 4864(%rbx), %rdx
  leaq 5376(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb35:
  vmovupd 15488(%rbx,%rax,1), %ymm0
  vaddpd 16000(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4992(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb35
  leaq 4864(%rbx), %rsi
  leaq 4096(%rbx), %rdx
  leaq 5120(%rbx), %rdi
  call Lu_open384mul
  leaq 5376(%rbx), %rsi
  leaq 5376(%rbx), %rdx
  leaq 4864(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb36:
  vmovupd 4992(%rbx,%rax,1), %ymm0
  vsubpd 5248(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 5760(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb36
  leaq 5632(%rbx), %rsi
  leaq 4864(%rbx), %rdi
  call Lu_open384carry
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb37:
  vmulpd 4992(%rbx,%rax,1), %ymm2, %ymm0
  vsubpd 5248(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 5760(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb37
  leaq 5376(%rbx), %rsi
  leaq 5632(%rbx), %rdx
  leaq 5120(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+64(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb38:
  vmulpd 15744(%rbx,%rax,1), %ymm2, %ymm0
  vsubpd 16256(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 5504(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb38
  leaq 5376(%rbx), %rsi
  leaq 4352(%rbx), %rdx
  leaq 5632(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb39:
  vmovupd 5248(%rbx,%rax,1), %ymm0
  vaddpd 5760(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 5504(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb39
  vmovupd Lu_doubles+64(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb40:
  vmulpd 16768(%rbx,%rax,1), %ymm2, %ymm0
  vaddpd 17280(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 5248(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb40
  leaq 5120(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 5632(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb41:
  vmovupd 16512(%rbx,%rax,1), %ymm0
  vaddpd 17024(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb41
  leaq 2816(%rbx), %rsi
  leaq 4096(%rbx), %rdx
  leaq 5120(%rbx), %rdi
  call Lu_open384mul
  leaq 5632(%rbx), %rsi
  leaq 5632(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb42:
  vmovupd 2944(%rbx,%rax,1), %ymm0
  vsubpd 5248(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 6016(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb42
  leaq 5888(%rbx), %rsi
  leaq 2816(%rbx), %rdi
  call Lu_open384carry
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb43:
  vmulpd 2944(%rbx,%rax,1), %ymm2, %ymm0
  vsubpd 5248(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 6016(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb43
  leaq 5632(%rbx), %rsi
  leaq 5888(%rbx), %rdx
  leaq 5120(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+64(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb44:
  vmulpd 16768(%rbx,%rax,1), %ymm2, %ymm0
  vsubpd 17280(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 5760(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb44
  leaq 5632(%rbx), %rsi
  leaq 4352(%rbx), %rdx
  leaq 5888(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb45:
  vmovupd 5248(%rbx,%rax,1), %ymm0
  vaddpd 6016(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 5760(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb45
  vmovupd Lu_doubles+64(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb46:
  vmulpd 17792(%rbx,%rax,1), %ymm2, %ymm0
  vaddpd 18304(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 5248(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb46
  leaq 5120(%rbx), %rsi
  leaq 2304(%rbx), %rdx
  leaq 5888(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb47:
  vmovupd 17536(%rbx,%rax,1), %ymm0
  vaddpd 18048(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb47
  leaq 2304(%rbx), %rsi
  leaq 4096(%rbx), %rdx
  leaq 5120(%rbx), %rdi
  call Lu_open384mul
  leaq 5888(%rbx), %rsi
  leaq 5888(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb48:
  vmovupd 2432(%rbx,%rax,1), %ymm0
  vsubpd 5248(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 6272(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb48
  leaq 6144(%rbx), %rsi
  leaq 2304(%rbx), %rdi
  call Lu_open384carry
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb49:
  vmulpd 2432(%rbx,%rax,1), %ymm2, %ymm0
  vsubpd 5248(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 6272(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb49
  leaq 5888(%rbx), %rsi
  leaq 6144(%rbx), %rdx
  leaq 5120(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+64(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb50:
  vmulpd 17792(%rbx,%rax,1), %ymm2, %ymm0
  vsubpd 18304(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 6016(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb50
  leaq 5888(%rbx), %rsi
  leaq 4352(%rbx), %rdx
  leaq 6144(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb51:
  vmovupd 5248(%rbx,%rax,1), %ymm0
  vaddpd 6272(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 6016(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb51
  vmovupd Lu_doubles+64(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb52:
  vmulpd 18816(%rbx,%rax,1), %ymm2, %ymm0
  vaddpd 19328(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 5248(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb52
  leaq 5120(%rbx), %rsi
  leaq 4608(%rbx), %rdx
  leaq 6144(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb53:
  vmovupd 18560(%rbx,%rax,1), %ymm0
  vaddpd 19072(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4736(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb53
  leaq 4608(%rbx), %rsi
  leaq 4096(%rbx), %rdx
  leaq 5120(%rbx), %rdi
  call Lu_open384mul
  leaq 6144(%rbx), %rsi
  leaq 6144(%rbx), %rdx
  leaq 4096(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb54:
  vmovupd 4224(%rbx,%rax,1), %ymm0
  vsubpd 5248(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4736(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb54
  leaq 4608(%rbx), %rsi
  leaq 4096(%rbx), %rdi
  call Lu_open384carry
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb55:
  vmulpd 4224(%rbx,%rax,1), %ymm2, %ymm0
  vsubpd 5248(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4736(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb55
  leaq 6144(%rbx), %rsi
  leaq 4608(%rbx), %rdx
  leaq 5120(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+64(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb56:
  vmulpd 18816(%rbx,%rax,1), %ymm2, %ymm0
  vsubpd 19328(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4736(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb56
  leaq 4608(%rbx), %rsi
  leaq 4352(%rbx), %rdx
  leaq 6144(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb57:
  vmovupd 5248(%rbx,%rax,1), %ymm0
  vaddpd 6272(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4480(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb57
  movq $-256, %rax
Lfastp384_open_base_limb58:
  vmovupd 4992(%rbx,%rax,1), %ymm0
  vsubpd 2944(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4736(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb58
  movq $-256, %rax
Lfastp384_open_base_limb59:
  vmovupd 2432(%rbx,%rax,1), %ymm0
  vsubpd 4224(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 5248(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb59
  leaq 4608(%rbx), %rsi
  leaq 5120(%rbx), %rdx
  leaq 6144(%rbx), %rdi
  call Lu_open384mul
  leaq 6144(%rbx), %rsi
  leaq 6144(%rbx), %rdx
  leaq 6400(%rbx), %rdi
  call Lu_open384mul
  leaq 6400(%rbx), %rsi
  leaq 6144(%rbx), %rdx
  leaq 6656(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb60:
  vmovupd 5504(%rbx,%rax,1), %ymm0
  vsubpd 5760(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 7040(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb60
  leaq 6912(%rbx), %rsi
  leaq 5120(%rbx), %rdx
  leaq 7168(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb61:
  vmovupd 4992(%rbx,%rax,1), %ymm0
  vaddpd 2944(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 5248(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb61
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb62:
  vmulpd 6528(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb62
  leaq 5120(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 4864(%rbx), %rdi
  call Lu_open384mul
  leaq 7168(%rbx), %rsi
  leaq 7168(%rbx), %rdx
  leaq 5120(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+96(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb63:
  vmovupd 5248(%rbx,%rax,1), %ymm0
  vfmadd231pd 4992(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 6528(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb63
  leaq 6400(%rbx), %rsi
  leaq 5120(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_base_limb64:
  vmovupd 5248(%rbx,%rax,1), %ymm0
  vsubpd 4992(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 6528(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb64
  leaq 7168(%rbx), %rsi
  leaq 6400(%rbx), %rdx
  leaq 4864(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb65:
  vmovupd 5504(%rbx,%rax,1), %ymm0
  vaddpd 5760(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 6528(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb65
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb66:
  vmulpd 6784(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 5504(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb66
  leaq 6400(%rbx), %rsi
  leaq 5376(%rbx), %rdx
  leaq 5632(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb67:
  vmovupd 4992(%rbx,%rax,1), %ymm0
  vaddpd 5760(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 6528(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb67
  movq $-256, %rax
Lfastp384_open_base_limb68:
  vmovupd 6016(%rbx,%rax,1), %ymm0
  vsubpd 4480(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4992(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb68
  leaq 4864(%rbx), %rsi
  leaq 4608(%rbx), %rdx
  leaq 5632(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb69:
  vmovupd 2432(%rbx,%rax,1), %ymm0
  vaddpd 4224(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4736(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb69
  leaq 4608(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  leaq 5632(%rbx), %rsi
  leaq 5632(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+96(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb70:
  vmovupd 2944(%rbx,%rax,1), %ymm0
  vfmadd231pd 2432(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 4224(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb70
  leaq 4096(%rbx), %rsi
  leaq 2816(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_base_limb71:
  vmovupd 2944(%rbx,%rax,1), %ymm0
  vsubpd 2432(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4224(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb71
  leaq 5632(%rbx), %rsi
  leaq 4096(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb72:
  vmovupd 6016(%rbx,%rax,1), %ymm0
  vaddpd 4480(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4224(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb72
  leaq 4096(%rbx), %rsi
  leaq 5376(%rbx), %rdx
  leaq 4352(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb73:
  vmovupd 2432(%rbx,%rax,1), %ymm0
  vaddpd 4480(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4224(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb73
  leaq 6144(%rbx), %rsi
  leaq 3840(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb74:
  vmulpd 2432(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 3968(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb74
  movq $-256, %rax
Lfastp384_open_base_limb75:
  vmovupd 5248(%rbx,%rax,1), %ymm0
  vsubpd 2944(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb75
  leaq 3840(%rbx), %rsi
  leaq 2304(%rbx), %rdx
  leaq 4352(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb76:
  vmovupd 2688(%rbx,%rax,1), %ymm0
  vsubpd 1408(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3968(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb76
  movq $-256, %rax
Lfastp384_open_base_limb77:
  vmovupd 1152(%rbx,%rax,1), %ymm0
  vsubpd 1920(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4736(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb77
  leaq 3840(%rbx), %rsi
  leaq 4608(%rbx), %rdx
  leaq 4864(%rbx), %rdi
  call Lu_open384mul
  leaq 1536(%rbx), %rsi
  leaq 4864(%rbx), %rdx
  leaq 5376(%rbx), %rdi
  call Lu_open384mul
  leaq 2304(%rbx), %rsi
  leaq 5376(%rbx), %rdx
  leaq 1536(%rbx), %rdi
  call Lu_open384mul
  leaq 1536(%rbx), %rsi
  leaq 1536(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  leaq 2304(%rbx), %rsi
  leaq 1536(%rbx), %rdx
  leaq 4864(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+32(%rip), %ymm2
  vmovupd Lu_doubles+96(%rip), %ymm3
  movq $-256, %rax
Lfastp384_open_base_limb78:
  vmulpd 6528(%rbx,%rax,1), %ymm2, %ymm0
  vfmadd231pd 4224(%rbx,%rax,1), %ymm3, %ymm0
  vmovupd %ymm0, 1664(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb78
  leaq 1536(%rbx), %rsi
  leaq 5376(%rbx), %rdx
  leaq 5632(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb79:
  vmovupd 5248(%rbx,%rax,1), %ymm0
  vaddpd 2944(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1664(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb79
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb80:
  vmulpd 2432(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb80
  leaq 1536(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  leaq 5632(%rbx), %rsi
  leaq 5632(%rbx), %rdx
  leaq 1536(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+96(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb81:
  vmovupd 1664(%rbx,%rax,1), %ymm0
  vfmadd231pd 2432(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb81
  leaq 2816(%rbx), %rsi
  leaq 1536(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_base_limb82:
  vmovupd 1664(%rbx,%rax,1), %ymm0
  vsubpd 2432(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb82
  leaq 5632(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb83:
  vmulpd 6528(%rbx,%rax,1), %ymm2, %ymm0
  vfmadd231pd 4224(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb83
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb84:
  vmulpd 4992(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 4224(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb84
  leaq 2816(%rbx), %rsi
  leaq 4864(%rbx), %rdi
  call Lu_open384carry
  leaq 4864(%rbx), %rsi
  leaq 4096(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb85:
  vmovupd 2432(%rbx,%rax,1), %ymm0
  vaddpd 2944(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4224(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb85
  leaq 4608(%rbx), %rsi
  leaq 4352(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  leaq 3840(%rbx), %rsi
  leaq 4352(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  leaq 4608(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 3840(%rbx), %rdi
  call Lu_open384mul
  leaq 3840(%rbx), %rsi
  leaq 3840(%rbx), %rdx
  leaq 4608(%rbx), %rdi
  call Lu_open384mul
  leaq 4608(%rbx), %rsi
  leaq 3840(%rbx), %rdx
  leaq 4864(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb86:
  vmovupd 3200(%rbx,%rax,1), %ymm0
  vsubpd 3456(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3968(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb86
  leaq 3840(%rbx), %rsi
  leaq 2304(%rbx), %rdx
  leaq 5120(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb87:
  vmovupd 2688(%rbx,%rax,1), %ymm0
  vaddpd 1408(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb87
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb88:
  vmulpd 4736(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb88
  leaq 2304(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 2560(%rbx), %rdi
  call Lu_open384mul
  leaq 5120(%rbx), %rsi
  leaq 5120(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+96(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb89:
  vmovupd 2432(%rbx,%rax,1), %ymm0
  vfmadd231pd 2688(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 3968(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb89
  leaq 3840(%rbx), %rsi
  leaq 2304(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_base_limb90:
  vmovupd 2432(%rbx,%rax,1), %ymm0
  vsubpd 2688(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3968(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb90
  leaq 5120(%rbx), %rsi
  leaq 3840(%rbx), %rdx
  leaq 2560(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb91:
  vmovupd 3200(%rbx,%rax,1), %ymm0
  vaddpd 3456(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3968(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb91
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb92:
  vmulpd 4992(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 3200(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb92
  leaq 3840(%rbx), %rsi
  leaq 3072(%rbx), %rdx
  leaq 3328(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb93:
  vmovupd 2688(%rbx,%rax,1), %ymm0
  vaddpd 3456(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3968(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb93
  movq $-256, %rax
Lfastp384_open_base_limb94:
  vmovupd 3712(%rbx,%rax,1), %ymm0
  vsubpd 2176(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2688(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb94
  leaq 2560(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 3328(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb95:
  vmovupd 1152(%rbx,%rax,1), %ymm0
  vaddpd 1920(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2688(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb95
  leaq 2560(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 1024(%rbx), %rdi
  call Lu_open384mul
  leaq 3328(%rbx), %rsi
  leaq 3328(%rbx), %rdx
  leaq 1280(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+96(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb96:
  vmovupd 1408(%rbx,%rax,1), %ymm0
  vfmadd231pd 1152(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 1920(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb96
  leaq 1792(%rbx), %rsi
  leaq 1280(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_base_limb97:
  vmovupd 1408(%rbx,%rax,1), %ymm0
  vsubpd 1152(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1920(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb97
  leaq 3328(%rbx), %rsi
  leaq 1792(%rbx), %rdx
  leaq 1024(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb98:
  vmovupd 3712(%rbx,%rax,1), %ymm0
  vaddpd 2176(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1920(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb98
  leaq 1792(%rbx), %rsi
  leaq 3072(%rbx), %rdx
  leaq 2048(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb99:
  vmovupd 1152(%rbx,%rax,1), %ymm0
  vaddpd 2176(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1920(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb99
  movq $-256, %rax
Lfastp384_open_base_limb100:
  vmovupd 1664(%rbx,%rax,1), %ymm0
  vsubpd 2432(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb100
  movq $-256, %rax
Lfastp384_open_base_limb101:
  vmovupd 1664(%rbx,%rax,1), %ymm0
  vsubpd 1408(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2176(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb101
  leaq 1024(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 2560(%rbx), %rdi
  call Lu_open384mul
  leaq 2560(%rbx), %rsi
  leaq 2560(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  leaq 2816(%rbx), %rsi
  leaq 2560(%rbx), %rdx
  leaq 3072(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb102:
  vmovupd 4224(%rbx,%rax,1), %ymm0
  vsubpd 3968(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3456(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb102
  leaq 3328(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 3584(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb103:
  vmovupd 1664(%rbx,%rax,1), %ymm0
  vaddpd 2432(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2176(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb103
  leaq 2048(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  leaq 3584(%rbx), %rsi
  leaq 3584(%rbx), %rdx
  leaq 2048(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb104:
  vmovupd 2176(%rbx,%rax,1), %ymm0
  vsubpd 2432(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3456(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb104
  leaq 3328(%rbx), %rsi
  leaq 2048(%rbx), %rdi
  call Lu_open384carry
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb105:
  vmulpd 2176(%rbx,%rax,1), %ymm2, %ymm0
  vsubpd 2432(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3456(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb105
  leaq 3584(%rbx), %rsi
  leaq 3328(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb106:
  vmovupd 4224(%rbx,%rax,1), %ymm0
  vaddpd 3968(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3456(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb106
  leaq 3328(%rbx), %rsi
  leaq 3072(%rbx), %rdx
  leaq 3584(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb107:
  vmovupd 2432(%rbx,%rax,1), %ymm0
  vaddpd 3712(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3456(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb107
  movq $-256, %rax
Lfastp384_open_base_limb108:
  vmovupd 4224(%rbx,%rax,1), %ymm0
  vsubpd 1920(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb108
  leaq 2304(%rbx), %rsi
  leaq 1024(%rbx), %rdx
  leaq 3584(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb109:
  vmovupd 1664(%rbx,%rax,1), %ymm0
  vaddpd 1408(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb109
  leaq 1024(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 1280(%rbx), %rdi
  call Lu_open384mul
  leaq 3584(%rbx), %rsi
  leaq 3584(%rbx), %rdx
  leaq 1024(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb110:
  vmovupd 1152(%rbx,%rax,1), %ymm0
  vsubpd 1408(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1664(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb110
  leaq 1536(%rbx), %rsi
  leaq 1024(%rbx), %rdi
  call Lu_open384carry
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb111:
  vmulpd 1152(%rbx,%rax,1), %ymm2, %ymm0
  vsubpd 1408(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1664(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb111
  leaq 3584(%rbx), %rsi
  leaq 1536(%rbx), %rdx
  leaq 1280(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb112:
  vmovupd 4224(%rbx,%rax,1), %ymm0
  vaddpd 1920(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1664(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb112
  leaq 1536(%rbx), %rsi
  leaq 3072(%rbx), %rdx
  leaq 1792(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb113:
  vmovupd 1408(%rbx,%rax,1), %ymm0
  vaddpd 1920(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1664(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb113
  movq $-256, %rax
Lfastp384_open_base_limb114:
  vmovupd 2176(%rbx,%rax,1), %ymm0
  vsubpd 1152(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb114
  leaq 1280(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 1792(%rbx), %rdi
  call Lu_open384mul
  leaq 1792(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb115:
  vmovupd 2176(%rbx,%rax,1), %ymm0
  vaddpd 1152(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb115
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb116:
  vmulpd 1920(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb116
  leaq 2816(%rbx), %rsi
  leaq 1024(%rbx), %rdx
  leaq 1792(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb117:
  vmovupd 3456(%rbx,%rax,1), %ymm0
  vsubpd 1664(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb117
  leaq 1024(%rbx), %rsi
  leaq 2048(%rbx), %rdi
  call Lu_open384carry
  leaq 2048(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+96(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb118:
  vmovupd 2944(%rbx,%rax,1), %ymm0
  vfmadd231pd 1920(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 2176(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb118
  leaq 2048(%rbx), %rsi
  leaq 2816(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_base_limb119:
  vmovupd 2944(%rbx,%rax,1), %ymm0
  vsubpd 1920(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2176(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb119
  leaq 1024(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 1792(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb120:
  vmovupd 3456(%rbx,%rax,1), %ymm0
  vaddpd 1664(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb120
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb121:
  vmulpd 2432(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 1664(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb121
  leaq 1024(%rbx), %rsi
  leaq 1536(%rbx), %rdx
  leaq 2048(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_base_limb122:
  vmovupd 1920(%rbx,%rax,1), %ymm0
  vaddpd 2176(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb122
  leaq 4352(%rbx), %rsi
  leaq 5376(%rbx), %rdx
  leaq 1536(%rbx), %rdi
  call Lu_open384mul
  leaq 1536(%rbx), %rsi
  leaq 2560(%rbx), %rdx
  leaq 1792(%rbx), %rdi
  call Lu_open384mul
  leaq 2816(%rbx), %rsi
  leaq 9984(%rbx), %rdi
  call Lu_open384carry
  vmovupd Lu_doubles+96(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb123:
  vmulpd 1152(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 1664(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb123
  leaq 1536(%rbx), %rsi
  leaq 10240(%rbx), %rdi
  call Lu_open384carry
  vmovupd Lu_doubles+128(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_base_limb124:
  vmulpd 1920(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_base_limb124
  leaq 1024(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 10496(%rbx), %rdi
  call Lu_open384mul
  leaq 10496(%rbx), %rsi
  leaq 10496(%rbx), %rdx
  leaq 10752(%rbx), %rdi
  call Lu_open384mul
  leaq 10752(%rbx), %rsi
  leaq 10496(%rbx), %rdx
  leaq 11008(%rbx), %rdi
  call Lu_open384mul
Lfastp384_open_base_end1:
  movl $3, %r10d
  call Lu_open384chain
  movq %r13, %rsp
  ret
  .p2align 4
Lu_open384leaf:
  shrxq %r10, (%rbp), %rsi
  rorxq $0, %rsi, %rax
  andq Lu_doubles+160(%rip), %rax
  imulq Lu_doubles+192(%rip), %rax
  shrq $40, %rax
  andl $63, %eax
  rorxq $5, %rax, %r11
  andl $1, %r11d
  decq %r11
  xorq %r11, %rax
  andl $31, %eax
  imulq $128, %rax, %rax
  shlq $63, %r11
  movq %r11, 9696(%rbx)
  rorxq $2, %rsi, %rcx
  andq Lu_doubles+160(%rip), %rcx
  imulq Lu_doubles+192(%rip), %rcx
  shrq $40, %rcx
  andl $63, %ecx
  rorxq $5, %rcx, %r11
  andl $1, %r11d
  decq %r11
  xorq %r11, %rcx
  andl $31, %ecx
  imulq $128, %rcx, %rcx
  shlq $63, %r11
  movq %r11, 9704(%rbx)
  rorxq $4, %rsi, %r8
  andq Lu_doubles+160(%rip), %r8
  imulq Lu_doubles+192(%rip), %r8
  shrq $40, %r8
  andl $63, %r8d
  rorxq $5, %r8, %r11
  andl $1, %r11d
  decq %r11
  xorq %r11, %r8
  andl $31, %r8d
  imulq $128, %r8, %r8
  shlq $63, %r11
  movq %r11, 9712(%rbx)
  rorxq $6, %rsi, %r9
  andq Lu_doubles+160(%rip), %r9
  imulq Lu_doubles+192(%rip), %r9
  shrq $40, %r9
  andl $63, %r9d
  rorxq $5, %r9, %r11
  andl $1, %r11d
  decq %r11
  xorq %r11, %r9
  andl $31, %r9d
  imulq $128, %r9, %r9
  shlq $63, %r11
  movq %r11, 9720(%rbx)
  vmovupd 9696(%rbx), %ymm2
  vmovsd (%rdx,%rax,1), %xmm0
  vmovhpd (%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd (%rdx,%r8,1), %xmm1
  vmovhpd (%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vmovupd %ymm0, 0(%rdi)
  vmovsd 8(%rdx,%rax,1), %xmm0
  vmovhpd 8(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 8(%rdx,%r8,1), %xmm1
  vmovhpd 8(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vmovupd %ymm0, 32(%rdi)
  vmovsd 16(%rdx,%rax,1), %xmm0
  vmovhpd 16(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 16(%rdx,%r8,1), %xmm1
  vmovhpd 16(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vmovupd %ymm0, 64(%rdi)
  vmovsd 24(%rdx,%rax,1), %xmm0
  vmovhpd 24(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 24(%rdx,%r8,1), %xmm1
  vmovhpd 24(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vmovupd %ymm0, 96(%rdi)
  vmovsd 32(%rdx,%rax,1), %xmm0
  vmovhpd 32(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 32(%rdx,%r8,1), %xmm1
  vmovhpd 32(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vmovupd %ymm0, 128(%rdi)
  vmovsd 40(%rdx,%rax,1), %xmm0
  vmovhpd 40(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 40(%rdx,%r8,1), %xmm1
  vmovhpd 40(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vmovupd %ymm0, 160(%rdi)
  vmovsd 48(%rdx,%rax,1), %xmm0
  vmovhpd 48(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 48(%rdx,%r8,1), %xmm1
  vmovhpd 48(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vmovupd %ymm0, 192(%rdi)
  vmovsd 56(%rdx,%rax,1), %xmm0
  vmovhpd 56(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 56(%rdx,%r8,1), %xmm1
  vmovhpd 56(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vmovupd %ymm0, 224(%rdi)
  vmovsd 64(%rdx,%rax,1), %xmm0
  vmovhpd 64(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 64(%rdx,%r8,1), %xmm1
  vmovhpd 64(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vxorpd %ymm2, %ymm0, %ymm0
  vmovupd %ymm0, 256(%rdi)
  vmovsd 72(%rdx,%rax,1), %xmm0
  vmovhpd 72(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 72(%rdx,%r8,1), %xmm1
  vmovhpd 72(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vxorpd %ymm2, %ymm0, %ymm0
  vmovupd %ymm0, 288(%rdi)
  vmovsd 80(%rdx,%rax,1), %xmm0
  vmovhpd 80(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 80(%rdx,%r8,1), %xmm1
  vmovhpd 80(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vxorpd %ymm2, %ymm0, %ymm0
  vmovupd %ymm0, 320(%rdi)
  vmovsd 88(%rdx,%rax,1), %xmm0
  vmovhpd 88(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 88(%rdx,%r8,1), %xmm1
  vmovhpd 88(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vxorpd %ymm2, %ymm0, %ymm0
  vmovupd %ymm0, 352(%rdi)
  vmovsd 96(%rdx,%rax,1), %xmm0
  vmovhpd 96(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 96(%rdx,%r8,1), %xmm1
  vmovhpd 96(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vxorpd %ymm2, %ymm0, %ymm0
  vmovupd %ymm0, 384(%rdi)
  vmovsd 104(%rdx,%rax,1), %xmm0
  vmovhpd 104(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 104(%rdx,%r8,1), %xmm1
  vmovhpd 104(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vxorpd %ymm2, %ymm0, %ymm0
  vmovupd %ymm0, 416(%rdi)
  vmovsd 112(%rdx,%rax,1), %xmm0
  vmovhpd 112(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 112(%rdx,%r8,1), %xmm1
  vmovhpd 112(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vxorpd %ymm2, %ymm0, %ymm0
  vmovupd %ymm0, 448(%rdi)
  vmovsd 120(%rdx,%rax,1), %xmm0
  vmovhpd 120(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 120(%rdx,%r8,1), %xmm1
  vmovhpd 120(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vxorpd %ymm2, %ymm0, %ymm0
  vmovupd %ymm0, 480(%rdi)
  ret
  .p2align 4
Lu_open384mul:
  vmovupd -32(%rsi), %ymm0
  vmovupd -96(%rdx), %ymm1
  vmovupd -128(%rsi), %ymm2
  vmovupd -64(%rdx), %ymm3
  vmovupd Lu_doubles+224(%rip), %ymm4
  vmovupd -32(%rdx), %ymm5
  vmovupd Lu_doubles+224(%rip), %ymm6
  vmovupd Lu_doubles+224(%rip), %ymm7
  vmovupd -96(%rsi), %ymm8
  vmovupd -128(%rdx), %ymm9
  vmovupd Lu_doubles+224(%rip), %ymm10
  vfmadd231pd %ymm8, %ymm9, %ymm7
  vmovupd Lu_doubles+224(%rip), %ymm11
  vmovupd Lu_doubles+224(%rip), %ymm12
  vmovupd -64(%rsi), %ymm13
  vfmadd231pd %ymm1, %ymm8, %ymm6
  vsubpd Lu_doubles+256(%rip), %ymm6, %ymm14
  vfmadd231pd %ymm9, %ymm2, %ymm11
  vfmadd231pd %ymm1, %ymm2, %ymm12
  vpaddq %ymm7, %ymm12, %ymm15
  vpsllq $0x03, %ymm15, %ymm15
  vsubpd Lu_doubles+256(%rip), %ymm12, %ymm12
  vfmsub231pd %ymm1, %ymm2, %ymm12
  vfmsub231pd %ymm1, %ymm8, %ymm14
  vpaddq %ymm15, %ymm14, %ymm1
  vmovupd Lu_doubles+224(%rip), %ymm14
  vsubpd Lu_doubles+256(%rip), %ymm11, %ymm15
  vfmsub231pd %ymm9, %ymm2, %ymm15
  vpsllq $0x03, %ymm11, %ymm11
  vpaddq %ymm11, %ymm12, %ymm11
  vfmadd231pd %ymm3, %ymm13, %ymm4
  vsubpd Lu_doubles+256(%rip), %ymm4, %ymm12
  vfmadd231pd %ymm0, %ymm3, %ymm10
  vsubpd %ymm13, %ymm2, %ymm2
  vfmadd231pd %ymm5, %ymm13, %ymm14
  vfmsub231pd %ymm3, %ymm13, %ymm12
  {vex3} vpaddq %ymm12, %ymm1, %ymm1
  vsubpd Lu_doubles+256(%rip), %ymm14, %ymm12
  vfmsub231pd %ymm5, %ymm13, %ymm12
  vsubpd Lu_doubles+256(%rip), %ymm7, %ymm7
  vfmsub231pd %ymm9, %ymm8, %ymm7
  vsubpd Lu_doubles+256(%rip), %ymm10, %ymm13
  vpaddq %ymm7, %ymm11, %ymm7
  vmovupd Lu_doubles+224(%rip), %ymm11
  vsubpd %ymm0, %ymm8, %ymm8
  vpaddq %ymm10, %ymm14, %ymm10
  vmovupd %ymm15, 64(%rbx)
  vsubpd %ymm9, %ymm3, %ymm9
  vsubpd -96(%rdx), %ymm5, %ymm14
  vpsllq $0x03, %ymm4, %ymm4
  vfmadd231pd %ymm5, %ymm0, %ymm11
  vfmsub231pd %ymm3, %ymm0, %ymm13
  vpsllq $0x03, %ymm6, %ymm3
  vpaddq %ymm4, %ymm12, %ymm4
  vsubpd Lu_doubles+256(%rip), %ymm11, %ymm6
  {vex3} vpaddq %ymm13, %ymm4, %ymm4
  vpsllq $0x03, %ymm11, %ymm11
  vmovupd Lu_doubles+224(%rip), %ymm12
  vmovupd Lu_doubles+224(%rip), %ymm13
  vfmadd231pd %ymm14, %ymm8, %ymm13
  vfmsub231pd %ymm5, %ymm0, %ymm6
  vfmadd231pd %ymm9, %ymm2, %ymm12
  vpsllq $0x03, %ymm13, %ymm0
  vsubpd Lu_doubles+256(%rip), %ymm12, %ymm5
  vfmsub231pd %ymm9, %ymm2, %ymm5
  vpsllq $0x03, %ymm10, %ymm10
  vsubpd Lu_doubles+256(%rip), %ymm13, %ymm13
  vpaddq %ymm4, %ymm3, %ymm3
  {vex3} vpaddq %ymm10, %ymm6, %ymm4
  vmovupd %ymm4, -32(%rbx)
  vmovupd Lu_doubles+224(%rip), %ymm6
  vmovupd Lu_doubles+224(%rip), %ymm10
  vfmadd231pd %ymm9, %ymm8, %ymm10
  {vex3} vpaddq %ymm15, %ymm1, %ymm15
  vfmadd231pd %ymm14, %ymm2, %ymm6
  vpaddq %ymm4, %ymm1, %ymm1
  vmovupd %ymm7, 0(%rbx)
  vsubpd Lu_doubles+256(%rip), %ymm6, %ymm4
  {vex3} vpaddq %ymm10, %ymm6, %ymm6
  vfmsub231pd %ymm14, %ymm8, %ymm13
  vfmsub231pd %ymm14, %ymm2, %ymm4
  vmovupd 0(%rdx), %ymm2
  vpsllq $0x03, %ymm6, %ymm6
  vmovupd 0(%rsi), %ymm14
  vsubpd Lu_doubles+256(%rip), %ymm10, %ymm10
  vpsllq $0x03, %ymm12, %ymm12
  vpaddq %ymm6, %ymm13, %ymm6
  vpaddq %ymm6, %ymm1, %ymm1
  vmovupd Lu_doubles+224(%rip), %ymm6
  vfmadd231pd %ymm2, %ymm14, %ymm6
  vmovupd Lu_doubles+224(%rip), %ymm13
  vfmsub231pd %ymm9, %ymm8, %ymm10
  {vex3} vpaddq %ymm11, %ymm3, %ymm8
  vmovupd %ymm11, -96(%rbx)
  vmovupd %ymm1, 96(%rbx)
  vmovupd 32(%rsi), %ymm1
  vmovupd 32(%rdx), %ymm9
  vfmadd231pd %ymm1, %ymm2, %ymm13
  vpaddq %ymm5, %ymm15, %ymm5
  vpaddq %ymm0, %ymm8, %ymm0
  vmovupd Lu_doubles+224(%rip), %ymm8
  vmovupd Lu_doubles+224(%rip), %ymm11
  vmovupd %ymm5, -64(%rbx)
  {vex3} vpaddq %ymm12, %ymm4, %ymm4
  vfmadd231pd %ymm9, %ymm14, %ymm8
  vsubpd Lu_doubles+256(%rip), %ymm8, %ymm5
  vfmadd231pd %ymm9, %ymm1, %ymm11
  vfmsub231pd %ymm9, %ymm14, %ymm5
  vpsllq $0x03, %ymm6, %ymm12
  vsubpd Lu_doubles+256(%rip), %ymm13, %ymm15
  {vex3} vpaddq %ymm10, %ymm4, %ymm4
  vfmsub231pd %ymm2, %ymm1, %ymm15
  vmovupd 64(%rsi), %ymm10
  vpaddq %ymm13, %ymm8, %ymm8
  vsubpd Lu_doubles+256(%rip), %ymm6, %ymm6
  vfmsub231pd %ymm2, %ymm14, %ymm6
  {vex3} vpaddq %ymm12, %ymm5, %ymm5
  vpaddq %ymm7, %ymm3, %ymm3
  vmovupd 96(%rdx), %ymm7
  vmovupd Lu_doubles+224(%rip), %ymm12
  vfmadd231pd %ymm7, %ymm10, %ymm12
  vmovupd 64(%rdx), %ymm13
  vsubpd %ymm10, %ymm14, %ymm14
  {vex3} vpaddq %ymm15, %ymm5, %ymm5
  vsubpd Lu_doubles+256(%rip), %ymm11, %ymm15
  vfmsub231pd %ymm9, %ymm1, %ymm15
  vmovupd Lu_doubles+224(%rip), %ymm9
  vfmadd231pd %ymm13, %ymm10, %ymm9
  vpaddq %ymm4, %ymm3, %ymm3
  vsubpd Lu_doubles+256(%rip), %ymm9, %ymm4
  vfmsub231pd %ymm13, %ymm10, %ymm4
  vpsllq $0x03, %ymm8, %ymm8
  vpaddq %ymm8, %ymm15, %ymm8
  vsubpd 32(%rdx), %ymm7, %ymm15
  vpaddq %ymm4, %ymm8, %ymm4
  vmovupd 96(%rsi), %ymm8
  vsubpd %ymm2, %ymm13, %ymm2
  vsubpd %ymm8, %ymm1, %ymm1
  vmovupd %ymm0, 32(%rbx)
  vmovupd Lu_doubles+224(%rip), %ymm0
  vfmadd231pd %ymm8, %ymm13, %ymm0
  vmovupd %ymm3, -128(%rbx)
  vsubpd Lu_doubles+256(%rip), %ymm12, %ymm3
  vfmsub231pd %ymm7, %ymm10, %ymm3
  vpsllq $0x03, %ymm9, %ymm9
  vmovupd Lu_doubles+224(%rip), %ymm10
  {vex3} vpaddq %ymm9, %ymm3, %ymm3
  vsubpd Lu_doubles+256(%rip), %ymm0, %ymm9
  vfmsub231pd %ymm13, %ymm8, %ymm9
  vfmadd231pd %ymm7, %ymm8, %ymm10
  vsubpd Lu_doubles+256(%rip), %ymm10, %ymm13
  vpaddq %ymm0, %ymm12, %ymm0
  vfmsub231pd %ymm7, %ymm8, %ymm13
  vpsllq $0x03, %ymm11, %ymm7
  vmovupd Lu_doubles+224(%rip), %ymm8
  vmovupd Lu_doubles+224(%rip), %ymm11
  {vex3} vpaddq %ymm9, %ymm3, %ymm3
  vfmadd231pd %ymm15, %ymm1, %ymm8
  vsubpd Lu_doubles+256(%rip), %ymm8, %ymm9
  vmovupd Lu_doubles+224(%rip), %ymm12
  vfmadd231pd %ymm15, %ymm14, %ymm12
  vpaddq %ymm3, %ymm7, %ymm3
  vpsllq $0x03, %ymm8, %ymm7
  vsubpd Lu_doubles+256(%rip), %ymm12, %ymm8
  vpsllq $0x03, %ymm10, %ymm10
  vpsllq $0x03, %ymm0, %ymm0
  vpaddq %ymm0, %ymm13, %ymm0
  vmovupd Lu_doubles+224(%rip), %ymm13
  vfmadd231pd %ymm2, %ymm14, %ymm13
  vfmsub231pd %ymm15, %ymm1, %ymm9
  vfmsub231pd %ymm15, %ymm14, %ymm8
  vsubpd Lu_doubles+256(%rip), %ymm13, %ymm15
  vfmadd231pd %ymm2, %ymm1, %ymm11
  vpaddq %ymm11, %ymm12, %ymm12
  vsubpd Lu_doubles+256(%rip), %ymm11, %ymm11
  vfmsub231pd %ymm2, %ymm1, %ymm11
  vmovupd -64(%rsi), %ymm1
  vfmsub231pd %ymm2, %ymm14, %ymm15
  {vex3} vpaddq %ymm10, %ymm3, %ymm2
  vpaddq 96(%rbx), %ymm6, %ymm14
  vpsllq $0x03, %ymm13, %ymm13
  vpaddq %ymm7, %ymm2, %ymm2
  vpaddq %ymm6, %ymm4, %ymm6
  vmovupd 32(%rdx), %ymm7
  vpaddq %ymm5, %ymm3, %ymm3
  vsubpd -96(%rdx), %ymm7, %ymm7
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq %ymm11, %ymm8, %ymm8
  vpaddq 32(%rbx), %ymm5, %ymm5
  vpaddq %ymm0, %ymm4, %ymm4
  {vex3} vpaddq %ymm8, %ymm3, %ymm3
  {vex3} vpaddq %ymm15, %ymm6, %ymm6
  vpaddq -32(%rbx), %ymm6, %ymm6
  vpshufb Lu_doubles+320(%rip), %ymm10, %ymm8
  vpsllq $0x03, %ymm12, %ymm11
  vpaddq %ymm11, %ymm9, %ymm9
  {vex3} vpaddq %ymm9, %ymm4, %ymm4
  vsubpd 64(%rsi), %ymm1, %ymm1
  vpshufb Lu_doubles+320(%rip), %ymm0, %ymm9
  vpaddq %ymm8, %ymm10, %ymm11
  vpaddq -96(%rbx), %ymm3, %ymm3
  vpshufb Lu_doubles+320(%rip), %ymm2, %ymm12
  vpsrlq $0x10, %ymm10, %ymm13
  vmovupd %ymm7, 256(%rbx)
  vpaddq 0(%rbx), %ymm5, %ymm15
  vpsubq %ymm8, %ymm10, %ymm8
  vpaddq %ymm2, %ymm5, %ymm5
  {vex3} vpaddq %ymm11, %ymm5, %ymm5
  vpsubq %ymm12, %ymm2, %ymm11
  {vex3} vpaddq %ymm10, %ymm3, %ymm10
  vmovupd %ymm10, -96(%rbx)
  {vex3} vpaddq %ymm12, %ymm2, %ymm10
  vpaddq %ymm11, %ymm15, %ymm11
  vpsrlq $0x10, %ymm4, %ymm12
  vpsrlq $0x10, %ymm0, %ymm15
  vpaddq -128(%rbx), %ymm3, %ymm3
  {vex3} vpaddq %ymm8, %ymm3, %ymm3
  vpsubq %ymm9, %ymm0, %ymm8
  vpsubq %ymm15, %ymm3, %ymm3
  {vex3} vpaddq %ymm10, %ymm3, %ymm3
  {vex3} vpaddq %ymm12, %ymm3, %ymm3
  vpaddq %ymm4, %ymm14, %ymm10
  vpsubq %ymm13, %ymm10, %ymm10
  {vex3} vpaddq %ymm9, %ymm0, %ymm9
  {vex3} vpaddq %ymm15, %ymm5, %ymm5
  vpaddq %ymm0, %ymm6, %ymm0
  vmovupd 96(%rdx), %ymm15
  vpsubq %ymm12, %ymm11, %ymm11
  vsubpd -32(%rdx), %ymm15, %ymm12
  vpaddq -64(%rbx), %ymm6, %ymm6
  {vex3} vpaddq %ymm8, %ymm6, %ymm6
  vpsrlq $0x10, %ymm2, %ymm2
  vmovupd -128(%rsi), %ymm8
  vmovupd 0(%rdx), %ymm15
  vmovupd %ymm3, 128(%rbx)
  vsubpd 0(%rsi), %ymm8, %ymm3
  vpaddq %ymm9, %ymm10, %ymm8
  vmovupd Lu_doubles+224(%rip), %ymm9
  vsubpd -128(%rdx), %ymm15, %ymm10
  vmovupd -96(%rsi), %ymm15
  {vex3} vpaddq %ymm13, %ymm0, %ymm0
  vsubpd 32(%rsi), %ymm15, %ymm13
  vmovupd 64(%rdx), %ymm15
  vsubpd -64(%rdx), %ymm15, %ymm15
  vmovupd %ymm11, 192(%rbx)
  vmovupd -32(%rsi), %ymm11
  vsubpd 96(%rsi), %ymm11, %ymm11
  vpaddq %ymm2, %ymm8, %ymm8
  vpsubq %ymm2, %ymm6, %ymm2
  vmovupd %ymm5, 32(%rbx)
  vpaddq 64(%rbx), %ymm14, %ymm5
  vmovupd %ymm8, 96(%rbx)
  vfmadd231pd %ymm10, %ymm3, %ymm9
  vpshufb Lu_doubles+320(%rip), %ymm4, %ymm6
  vsubpd Lu_doubles+256(%rip), %ymm9, %ymm8
  vfmsub231pd %ymm10, %ymm3, %ymm8
  vpaddq %ymm6, %ymm4, %ymm14
  {vex3} vpaddq %ymm14, %ymm2, %ymm2
  vmovupd Lu_doubles+224(%rip), %ymm14
  vpsubq %ymm6, %ymm4, %ymm4
  vpaddq %ymm4, %ymm5, %ymm4
  vpsllq $0x03, %ymm9, %ymm5
  vmovupd %ymm0, -32(%rbx)
  vmovupd %ymm2, 160(%rbx)
  vmovupd Lu_doubles+224(%rip), %ymm0
  vfmadd231pd %ymm12, %ymm1, %ymm0
  vfmadd231pd %ymm7, %ymm13, %ymm14
  vsubpd Lu_doubles+256(%rip), %ymm14, %ymm2
  vmovupd Lu_doubles+224(%rip), %ymm6
  vfmadd231pd %ymm7, %ymm3, %ymm6
  vsubpd Lu_doubles+256(%rip), %ymm6, %ymm9
  vfmsub231pd %ymm7, %ymm3, %ymm9
  vsubpd %ymm1, %ymm3, %ymm3
  vfmsub231pd %ymm7, %ymm13, %ymm2
  vmovupd Lu_doubles+224(%rip), %ymm7
  vpaddq %ymm5, %ymm9, %ymm5
  vmovupd Lu_doubles+224(%rip), %ymm9
  vfmadd231pd %ymm10, %ymm13, %ymm9
  {vex3} vpaddq %ymm9, %ymm6, %ymm6
  vsubpd Lu_doubles+256(%rip), %ymm9, %ymm9
  vfmsub231pd %ymm10, %ymm13, %ymm9
  vpsllq $0x03, %ymm6, %ymm6
  vpaddq %ymm6, %ymm2, %ymm2
  vfmadd231pd %ymm15, %ymm1, %ymm7
  vsubpd %ymm10, %ymm15, %ymm6
  vsubpd %ymm11, %ymm13, %ymm10
  vsubpd 256(%rbx), %ymm12, %ymm13
  {vex3} vpaddq %ymm9, %ymm5, %ymm5
  vsubpd Lu_doubles+256(%rip), %ymm7, %ymm9
  vfmsub231pd %ymm15, %ymm1, %ymm9
  {vex3} vpaddq %ymm9, %ymm2, %ymm2
  vsubpd Lu_doubles+256(%rip), %ymm0, %ymm9
  vfmsub231pd %ymm12, %ymm1, %ymm9
  vmovupd Lu_doubles+224(%rip), %ymm1
  vfmadd231pd %ymm15, %ymm11, %ymm1
  vmovupd %ymm4, 224(%rbx)
  vmovupd Lu_doubles+224(%rip), %ymm4
  vfmadd231pd %ymm12, %ymm11, %ymm4
  vpaddq %ymm1, %ymm0, %ymm0
  vsubpd Lu_doubles+256(%rip), %ymm1, %ymm1
  vfmsub231pd %ymm15, %ymm11, %ymm1
  vmovupd Lu_doubles+224(%rip), %ymm15
  vpsllq $0x03, %ymm7, %ymm7
  vpaddq %ymm7, %ymm9, %ymm7
  vpsllq $0x03, %ymm0, %ymm0
  vsubpd Lu_doubles+256(%rip), %ymm4, %ymm9
  vpaddq %ymm1, %ymm7, %ymm1
  vfmsub231pd %ymm12, %ymm11, %ymm9
  vpsllq $0x03, %ymm4, %ymm4
  vpaddq %ymm0, %ymm9, %ymm0
  vmovupd Lu_doubles+224(%rip), %ymm7
  vfmadd231pd %ymm6, %ymm10, %ymm7
  vmovupd Lu_doubles+224(%rip), %ymm9
  vfmadd231pd %ymm13, %ymm10, %ymm9
  vfmadd231pd %ymm6, %ymm3, %ymm15
  vmovupd Lu_doubles+224(%rip), %ymm11
  vsubpd Lu_doubles+256(%rip), %ymm9, %ymm12
  vfmadd231pd %ymm13, %ymm3, %ymm11
  vpsllq $0x03, %ymm14, %ymm14
  vpaddq %ymm1, %ymm14, %ymm1
  vfmsub231pd %ymm13, %ymm10, %ymm12
  vsubpd Lu_doubles+256(%rip), %ymm11, %ymm14
  vfmsub231pd %ymm13, %ymm3, %ymm14
  vpaddq %ymm7, %ymm11, %ymm11
  vpsllq $0x03, %ymm15, %ymm13
  vpaddq %ymm13, %ymm14, %ymm13
  vpsllq $0x03, %ymm11, %ymm11
  vsubpd Lu_doubles+256(%rip), %ymm7, %ymm7
  vfmsub231pd %ymm6, %ymm10, %ymm7
  vpaddq %ymm7, %ymm13, %ymm7
  vpaddq %ymm11, %ymm12, %ymm10
  vpaddq %ymm0, %ymm2, %ymm11
  vpaddq %ymm4, %ymm1, %ymm12
  vpaddq -96(%rbx), %ymm4, %ymm4
  vpaddq %ymm10, %ymm11, %ymm10
  {vex3} vpaddq %ymm8, %ymm2, %ymm2
  vsubpd Lu_doubles+256(%rip), %ymm15, %ymm11
  vpsllq $0x03, %ymm9, %ymm9
  vpaddq %ymm9, %ymm12, %ymm9
  vpaddq 224(%rbx), %ymm8, %ymm8
  vpaddq 192(%rbx), %ymm5, %ymm12
  vpaddq %ymm5, %ymm1, %ymm1
  vpaddq 32(%rbx), %ymm9, %ymm5
  vpaddq 96(%rbx), %ymm10, %ymm9
  vpaddq -32(%rbx), %ymm0, %ymm0
  vpshufb Lu_doubles+320(%rip), %ymm4, %ymm10
  vfmsub231pd %ymm6, %ymm3, %ymm11
  vpsubq %ymm10, %ymm4, %ymm3
  vpshufb Lu_doubles+320(%rip), %ymm0, %ymm6
  vpsubq %ymm6, %ymm0, %ymm13
  vpaddq %ymm7, %ymm1, %ymm1
  vpsrlq $0x10, %ymm4, %ymm7
  {vex3} vpaddq %ymm10, %ymm4, %ymm4
  vpaddq %ymm4, %ymm12, %ymm4
  vpshufb Lu_doubles+320(%rip), %ymm5, %ymm10
  {vex3} vpaddq %ymm10, %ymm5, %ymm12
  vpsubq %ymm10, %ymm5, %ymm10
  vpaddq 128(%rbx), %ymm1, %ymm1
  vpaddq -128(%rbx), %ymm3, %ymm3
  {vex3} vpaddq %ymm11, %ymm2, %ymm2
  vpaddq Lu_doubles+352(%rip), %ymm1, %ymm1
  vpshufb Lu_doubles+320(%rip), %ymm9, %ymm11
  vpsubq %ymm11, %ymm9, %ymm14
  vpaddq -64(%rbx), %ymm13, %ymm13
  vpaddq 64(%rbx), %ymm14, %ymm14
  vpaddq %ymm11, %ymm9, %ymm11
  vpaddq 0(%rbx), %ymm10, %ymm10
  vpsrlq $0x10, %ymm5, %ymm5
  vpsubq %ymm5, %ymm13, %ymm13
  vpsrlq $0x10, %ymm9, %ymm9
  vpsubq %ymm9, %ymm10, %ymm10
  vpaddq Lu_doubles+480(%rip), %ymm10, %ymm10
  vpsrlq $0x10, %ymm0, %ymm15
  {vex3} vpaddq %ymm15, %ymm4, %ymm4
  vpaddq Lu_doubles+416(%rip), %ymm14, %ymm14
  vpaddq %ymm11, %ymm13, %ymm11
  vpaddq Lu_doubles+544(%rip), %ymm11, %ymm11
  vpsubq %ymm15, %ymm3, %ymm3
  vpsrlq $0x30, %ymm14, %ymm13
  vpblendw $0x88, Lu_doubles+384(%rip), %ymm10, %ymm15
  vpaddq %ymm13, %ymm15, %ymm13
  vsubpd Lu_doubles+512(%rip), %ymm13, %ymm13
  {vex3} vpaddq %ymm12, %ymm3, %ymm3
  vmovupd %ymm13, -96(%rdi)
  vpsrlq $0x30, %ymm1, %ymm12
  vpsllq $0x20, %ymm12, %ymm13
  vpaddq %ymm13, %ymm12, %ymm15
  vpsrlq $0x30, %ymm10, %ymm10
  vpaddq %ymm15, %ymm10, %ymm10
  vpblendw $0x88, Lu_doubles+384(%rip), %ymm11, %ymm15
  vpaddq %ymm10, %ymm15, %ymm10
  vpaddq Lu_doubles+672(%rip), %ymm4, %ymm4
  vsubpd Lu_doubles+576(%rip), %ymm10, %ymm10
  vpsubq %ymm13, %ymm12, %ymm12
  vpblendw $0x88, Lu_doubles+384(%rip), %ymm14, %ymm13
  {vex3} vpaddq %ymm9, %ymm3, %ymm3
  vpsrlq $0x30, %ymm11, %ymm9
  vpaddq %ymm12, %ymm13, %ymm11
  vpaddq Lu_doubles+608(%rip), %ymm3, %ymm3
  vpblendw $0x88, Lu_doubles+384(%rip), %ymm3, %ymm12
  vpaddq %ymm9, %ymm12, %ymm9
  vsubpd Lu_doubles+448(%rip), %ymm11, %ymm11
  vmovupd %ymm10, -64(%rdi)
  vpaddq 160(%rbx), %ymm2, %ymm2
  vpaddq %ymm7, %ymm2, %ymm2
  vpaddq Lu_doubles+704(%rip), %ymm2, %ymm2
  vsubpd Lu_doubles+512(%rip), %ymm9, %ymm9
  vpsrlq $0x30, %ymm4, %ymm10
  vmovupd %ymm9, -32(%rdi)
  vpaddq %ymm6, %ymm0, %ymm0
  vpsubq %ymm7, %ymm8, %ymm6
  vpaddq %ymm0, %ymm6, %ymm0
  vpblendw $0x88, Lu_doubles+384(%rip), %ymm4, %ymm4
  vmovupd %ymm11, -128(%rdi)
  vpsrlq $0x30, %ymm3, %ymm3
  vpaddq %ymm5, %ymm0, %ymm0
  vpaddq Lu_doubles+640(%rip), %ymm0, %ymm0
  vpsrlq $0x30, %ymm0, %ymm5
  vpblendw $0x88, Lu_doubles+384(%rip), %ymm0, %ymm0
  vpaddq %ymm5, %ymm4, %ymm4
  vpsrlq $0x30, %ymm2, %ymm5
  vpblendw $0x88, Lu_doubles+384(%rip), %ymm2, %ymm2
  {vex3} vpaddq %ymm10, %ymm2, %ymm2
  vpaddq %ymm3, %ymm0, %ymm0
  vsubpd Lu_doubles+512(%rip), %ymm0, %ymm0
  vpblendw $0x88, Lu_doubles+384(%rip), %ymm1, %ymm1
  vpaddq %ymm5, %ymm1, %ymm1
  vsubpd Lu_doubles+512(%rip), %ymm1, %ymm1
  vmovupd %ymm0, 0(%rdi)
  vsubpd Lu_doubles+512(%rip), %ymm4, %ymm0
  vmovupd %ymm0, 32(%rdi)
  vsubpd Lu_doubles+512(%rip), %ymm2, %ymm0
  vmovupd %ymm1, 96(%rdi)
  vmovupd %ymm0, 64(%rdi)
  ret
  .p2align 4
Lu_open384carry:
  vmovupd 96(%rsi), %ymm0
  vmovupd Lu_doubles+736(%rip), %ymm1
  vaddpd %ymm0, %ymm1, %ymm2
  vsubpd %ymm1, %ymm2, %ymm2
  vsubpd %ymm2, %ymm0, %ymm0
  vmovupd -128(%rsi), %ymm3
  vaddpd %ymm3, %ymm1, %ymm4
  vsubpd %ymm1, %ymm4, %ymm4
  vsubpd %ymm4, %ymm3, %ymm3
  vfmadd231pd Lu_doubles+768(%rip), %ymm2, %ymm3
  vmovupd -96(%rsi), %ymm5
  vaddpd %ymm5, %ymm1, %ymm6
  vsubpd %ymm1, %ymm6, %ymm6
  vsubpd %ymm6, %ymm5, %ymm5
  vfmadd231pd Lu_doubles+800(%rip), %ymm4, %ymm5
  vmovupd -64(%rsi), %ymm4
  vaddpd %ymm4, %ymm1, %ymm7
  vsubpd %ymm1, %ymm7, %ymm7
  vsubpd %ymm7, %ymm4, %ymm4
  vfmadd231pd Lu_doubles+800(%rip), %ymm6, %ymm4
  vfmadd231pd Lu_doubles+832(%rip), %ymm2, %ymm4
  vmovupd -32(%rsi), %ymm2
  vaddpd %ymm2, %ymm1, %ymm6
  vsubpd %ymm1, %ymm6, %ymm6
  vsubpd %ymm6, %ymm2, %ymm2
  vfmadd231pd Lu_doubles+800(%rip), %ymm7, %ymm2
  vmovupd 0(%rsi), %ymm7
  vaddpd %ymm7, %ymm1, %ymm8
  vsubpd %ymm1, %ymm8, %ymm8
  vsubpd %ymm8, %ymm7, %ymm7
  vfmadd231pd Lu_doubles+800(%rip), %ymm6, %ymm7
  vmovupd 32(%rsi), %ymm6
  vaddpd %ymm6, %ymm1, %ymm9
  vsubpd %ymm1, %ymm9, %ymm9
  vsubpd %ymm9, %ymm6, %ymm6
  vfmadd231pd Lu_doubles+800(%rip), %ymm8, %ymm6
  vmovupd 64(%rsi), %ymm8
  {vex3} vaddpd %ymm8, %ymm1, %ymm10
  vsubpd %ymm1, %ymm10, %ymm1
  vsubpd %ymm1, %ymm8, %ymm8
  vfmadd231pd Lu_doubles+800(%rip), %ymm9, %ymm8
  vfmadd231pd Lu_doubles+800(%rip), %ymm1, %ymm0
  vmovupd %ymm3, -128(%rdi)
  vmovupd %ymm5, -96(%rdi)
  vmovupd %ymm4, -64(%rdi)
  vmovupd %ymm2, -32(%rdi)
  vmovupd %ymm7, 0(%rdi)
  vmovupd %ymm6, 32(%rdi)
  vmovupd %ymm8, 64(%rdi)
  vmovupd %ymm0, 96(%rdi)
  ret
  .p2align 4
Lu_open384chain:
  movl %r10d, %eax
  shrl $2, %eax
  imulq $1248, %rax, %rax
  leaq 9856(%rbx,%rax,1), %rbp
  leaq (%rbp,%r10,8), %rbp
Lu_open384chain_plan125:
  leaq 9216(%rbx), %rsi
  leaq 9216(%rbx), %rdx
  leaq 1024(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lu_open384chain_limb126:
  vbroadcastsd 1024(%rbp,%rax,1), %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb126
  leaq 1024(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 1536(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+864(%rip), %ymm2
  vmovupd Lu_doubles+896(%rip), %ymm3
  movq $-256, %rax
Lu_open384chain_limb127:
  vbroadcastsd 256(%rbp,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 1664(%rbx,%rax,1), %ymm3, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb127
  movq $-256, %rax
Lu_open384chain_limb128:
  vbroadcastsd 256(%rbp,%rax,1), %ymm0
  vaddpd 1664(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb128
  leaq 1024(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 1536(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+928(%rip), %ymm2
  vmovupd Lu_doubles+960(%rip), %ymm3
  movq $-256, %rax
Lu_open384chain_limb129:
  vbroadcastsd 1664(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 512(%rbp,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vmovupd %ymm0, 8832(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb129
  vmovupd Lu_doubles+992(%rip), %ymm2
  vmovupd Lu_doubles+1024(%rip), %ymm3
  movq $-256, %rax
Lu_open384chain_limb130:
  vbroadcastsd 256(%rbp,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 768(%rbp,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vmovupd %ymm0, 9088(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb130
Lu_open384chain_end125:
Lu_open384chain_next:
  decl %r10d
  movl %r10d, %eax
  shrl $2, %eax
  imulq $1248, %rax, %rax
  leaq 9856(%rbx,%rax,1), %rbp
  leaq (%rbp,%r10,8), %rbp
Lu_open384chain_plan131:
  vmovupd Lu_doubles+992(%rip), %ymm2
  vmovupd Lu_doubles+1056(%rip), %ymm3
  vmovupd Lu_doubles+1088(%rip), %ymm4
  vmovupd Lu_doubles+1024(%rip), %ymm5
  movq $-256, %rax
Lu_open384chain_limb132:
  vbroadcastsd 8840(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 8856(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vfmadd231pd 8832(%rbx,%rax,1), %ymm4, %ymm0
  vfmadd231pd 9088(%rbx,%rax,1), %ymm5, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb132
  vmovupd Lu_doubles+1024(%rip), %ymm2
  vmovupd Lu_doubles+1120(%rip), %ymm3
  movq $-256, %rax
Lu_open384chain_limb133:
  vbroadcastsd 1152(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 1152(%rbx,%rax,1), %ymm3, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb133
  leaq 1024(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 1536(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+1152(%rip), %ymm2
  vmovupd Lu_doubles+928(%rip), %ymm3
  vmovupd Lu_doubles+992(%rip), %ymm4
  movq $-256, %rax
Lu_open384chain_limb134:
  vbroadcastsd 1672(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1664(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vfmadd231pd 9088(%rbx,%rax,1), %ymm4, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb134
  vmovupd Lu_doubles+928(%rip), %ymm2
  vmovupd Lu_doubles+1184(%rip), %ymm3
  vmovupd Lu_doubles+1216(%rip), %ymm4
  movq $-256, %rax
Lu_open384chain_limb135:
  vbroadcastsd 1664(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 768(%rbp,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vfmadd231pd 1664(%rbx,%rax,1), %ymm4, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb135
  leaq 1024(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 1792(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+992(%rip), %ymm2
  vmovupd Lu_doubles+1248(%rip), %ymm3
  vmovupd Lu_doubles+1024(%rip), %ymm4
  vmovupd Lu_doubles+1280(%rip), %ymm5
  vmovupd Lu_doubles+928(%rip), %ymm6
  vmovupd Lu_doubles+1312(%rip), %ymm7
  movq $-256, %rax
Lu_open384chain_limb136:
  vbroadcastsd 8848(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 8856(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 1680(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vbroadcastsd 1920(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm5, %ymm0
  vbroadcastsd 256(%rbp,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm6, %ymm0
  vbroadcastsd 1672(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm7, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb136
  vmovupd Lu_doubles+992(%rip), %ymm2
  vmovupd Lu_doubles+1024(%rip), %ymm3
  vmovupd Lu_doubles+1344(%rip), %ymm4
  vmovupd Lu_doubles+1376(%rip), %ymm5
  movq $-256, %rax
Lu_open384chain_limb137:
  vbroadcastsd 1680(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1024(%rbp,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 1928(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vfmadd231pd 1920(%rbx,%rax,1), %ymm5, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb137
  leaq 1024(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 1536(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+992(%rip), %ymm2
  vmovupd Lu_doubles+1024(%rip), %ymm3
  vmovupd Lu_doubles+1056(%rip), %ymm4
  vmovupd Lu_doubles+1408(%rip), %ymm5
  vmovupd Lu_doubles+1312(%rip), %ymm6
  movq $-256, %rax
Lu_open384chain_limb138:
  vbroadcastsd 1936(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1688(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 1672(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vfmadd231pd 1664(%rbx,%rax,1), %ymm5, %ymm0
  vfmadd231pd 1920(%rbx,%rax,1), %ymm6, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb138
  vmovupd Lu_doubles+992(%rip), %ymm2
  vmovupd Lu_doubles+1024(%rip), %ymm3
  vmovupd Lu_doubles+1344(%rip), %ymm4
  vmovupd Lu_doubles+1440(%rip), %ymm5
  movq $-256, %rax
Lu_open384chain_limb139:
  vbroadcastsd 1280(%rbp,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 512(%rbp,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 1680(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vbroadcastsd 1672(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm5, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb139
  leaq 1024(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 1792(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+1248(%rip), %ymm2
  vmovupd Lu_doubles+1056(%rip), %ymm3
  vmovupd Lu_doubles+992(%rip), %ymm4
  vmovupd Lu_doubles+1472(%rip), %ymm5
  movq $-256, %rax
Lu_open384chain_limb140:
  vbroadcastsd 1928(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1672(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vfmadd231pd 1920(%rbx,%rax,1), %ymm4, %ymm0
  vfmadd231pd 1664(%rbx,%rax,1), %ymm5, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb140
  vmovupd Lu_doubles+1248(%rip), %ymm2
  vmovupd Lu_doubles+1504(%rip), %ymm3
  vmovupd Lu_doubles+1536(%rip), %ymm4
  movq $-256, %rax
Lu_open384chain_limb141:
  vbroadcastsd 1928(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1936(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vfmadd231pd 1920(%rbx,%rax,1), %ymm4, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb141
  leaq 1024(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 1536(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+1024(%rip), %ymm2
  vmovupd Lu_doubles+928(%rip), %ymm3
  vmovupd Lu_doubles+1568(%rip), %ymm4
  vmovupd Lu_doubles+1600(%rip), %ymm5
  vmovupd Lu_doubles+1056(%rip), %ymm6
  movq $-256, %rax
Lu_open384chain_limb142:
  vbroadcastsd 1920(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1664(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 1672(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vfmadd231pd 1920(%rbx,%rax,1), %ymm5, %ymm0
  vfmadd231pd 1664(%rbx,%rax,1), %ymm6, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb142
  vmovupd Lu_doubles+1632(%rip), %ymm2
  vmovupd Lu_doubles+1664(%rip), %ymm3
  vmovupd Lu_doubles+1696(%rip), %ymm4
  movq $-256, %rax
Lu_open384chain_limb143:
  vbroadcastsd 1680(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1664(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 1672(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb143
  leaq 1024(%rbx), %rsi
  leaq 1792(%rbx), %rdi
  call Lu_open384carry
  leaq 1792(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 1024(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+1728(%rip), %ymm2
  vmovupd Lu_doubles+1760(%rip), %ymm3
  vmovupd Lu_doubles+928(%rip), %ymm4
  vmovupd Lu_doubles+1568(%rip), %ymm5
  vmovupd Lu_doubles+1792(%rip), %ymm6
  movq $-256, %rax
Lu_open384chain_limb144:
  vbroadcastsd 1152(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1160(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 1664(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vbroadcastsd 1672(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm5, %ymm0
  vfmadd231pd 1664(%rbx,%rax,1), %ymm6, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb144
  vmovupd Lu_doubles+1248(%rip), %ymm2
  vmovupd Lu_doubles+1024(%rip), %ymm3
  vmovupd Lu_doubles+1312(%rip), %ymm4
  vmovupd Lu_doubles+1120(%rip), %ymm5
  movq $-256, %rax
Lu_open384chain_limb145:
  vbroadcastsd 1160(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1168(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 1152(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vfmadd231pd 1152(%rbx,%rax,1), %ymm5, %ymm0
  vmovupd %ymm0, 1664(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb145
  leaq 1280(%rbx), %rsi
  leaq 1536(%rbx), %rdx
  leaq 1792(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+1248(%rip), %ymm2
  vmovupd Lu_doubles+1824(%rip), %ymm3
  vmovupd Lu_doubles+1024(%rip), %ymm4
  vmovupd Lu_doubles+992(%rip), %ymm5
  movq $-256, %rax
Lu_open384chain_limb146:
  vbroadcastsd 1936(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1928(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 1176(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vfmadd231pd 1920(%rbx,%rax,1), %ymm5, %ymm0
  vmovupd %ymm0, 9088(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb146
  vmovupd Lu_doubles+1248(%rip), %ymm2
  vmovupd Lu_doubles+1024(%rip), %ymm3
  vmovupd Lu_doubles+928(%rip), %ymm4
  vmovupd Lu_doubles+1568(%rip), %ymm5
  vmovupd Lu_doubles+992(%rip), %ymm6
  vmovupd Lu_doubles+1856(%rip), %ymm7
  movq $-256, %rax
Lu_open384chain_limb147:
  vbroadcastsd 1160(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1936(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 1920(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vbroadcastsd 1928(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm5, %ymm0
  vfmadd231pd 1152(%rbx,%rax,1), %ymm6, %ymm0
  vfmadd231pd 1920(%rbx,%rax,1), %ymm7, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb147
  vmovupd Lu_doubles+1888(%rip), %ymm2
  vmovupd Lu_doubles+1920(%rip), %ymm3
  vmovupd Lu_doubles+1024(%rip), %ymm4
  vmovupd Lu_doubles+1952(%rip), %ymm5
  vmovupd Lu_doubles+1984(%rip), %ymm6
  movq $-256, %rax
Lu_open384chain_limb148:
  vbroadcastsd 1936(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1928(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 1152(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vbroadcastsd 1920(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm5, %ymm0
  vfmadd231pd 1920(%rbx,%rax,1), %ymm6, %ymm0
  vmovupd %ymm0, 1664(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb148
  leaq 1536(%rbx), %rsi
  leaq 1024(%rbx), %rdi
  call Lu_open384carry
  leaq 1024(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 8704(%rbx), %rdi
  call Lu_open384mul
Lu_open384chain_end131:
  testl %r10d, %r10d
  jne Lu_open384chain_next
Lu_open384chain_plan149:
  vmovupd Lu_doubles+1504(%rip), %ymm2
  vmovupd Lu_doubles+928(%rip), %ymm3
  vmovupd Lu_doubles+992(%rip), %ymm4
  vmovupd Lu_doubles+960(%rip), %ymm5
  movq $-256, %rax
Lu_open384chain_limb150:
  vbroadcastsd 8832(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 9096(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vfmadd231pd 9088(%rbx,%rax,1), %ymm4, %ymm0
  vfmadd231pd 8832(%rbx,%rax,1), %ymm5, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb150
  vmovupd Lu_doubles+2016(%rip), %ymm2
  vmovupd Lu_doubles+2048(%rip), %ymm3
  movq $-256, %rax
Lu_open384chain_limb151:
  vbroadcastsd 9600(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 9344(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lu_open384chain_limb151
  leaq 1024(%rbx), %rsi
  leaq 1536(%rbx), %rdi
  call Lu_open384carry
  leaq 1536(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 9984(%rbx), %rdi
  call Lu_open384mul
Lu_open384chain_end149:
Lu_open384chain_words:
  leaq 9856(%rbx), %rsi
  vmovupd Lu_doubles+384(%rip), %ymm1
  vaddpd 0(%rsi), %ymm1, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 0(%rsi)
  vmovupd Lu_doubles+384(%rip), %ymm1
  vaddpd 32(%rsi), %ymm1, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 32(%rsi)
  vmovupd Lu_doubles+384(%rip), %ymm1
  vaddpd 64(%rsi), %ymm1, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 64(%rsi)
  vmovupd Lu_doubles+384(%rip), %ymm1
  vaddpd 96(%rsi), %ymm1, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 96(%rsi)
  vmovupd Lu_doubles+384(%rip), %ymm1
  vaddpd 128(%rsi), %ymm1, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 128(%rsi)
  vmovupd Lu_doubles+384(%rip), %ymm1
  vaddpd 160(%rsi), %ymm1, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 160(%rsi)
  vmovupd Lu_doubles+384(%rip), %ymm1
  vaddpd 192(%rsi), %ymm1, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 192(%rsi)
  vmovupd Lu_doubles+384(%rip), %ymm1
  vaddpd 224(%rsi), %ymm1, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 224(%rsi)
  vmovq 9664(%rbx), %xmm0
  vmovq %xmm0, %rdi
  movl $3, %r9d
Lu_open384chain_coordinate:
  xorl %eax, %eax
  addq 0(%rsi), %rax
  movq %rax, 0(%rdi)
  sarq $48, %rax
  addq 32(%rsi), %rax
  movq %rax, 6(%rdi)
  sarq $48, %rax
  addq 64(%rsi), %rax
  movq %rax, 12(%rdi)
  sarq $48, %rax
  addq 96(%rsi), %rax
  movq %rax, 18(%rdi)
  sarq $48, %rax
  addq 128(%rsi), %rax
  movq %rax, 24(%rdi)
  sarq $48, %rax
  addq 160(%rsi), %rax
  movq %rax, 30(%rdi)
  sarq $48, %rax
  addq 192(%rsi), %rax
  movq %rax, 36(%rdi)
  sarq $48, %rax
  addq 224(%rsi), %rax
  movl %eax, 42(%rdi)
  sarq $32, %rax
  movw %ax, 46(%rdi)
  sarq $16, %rax
  movl %eax, %ecx
  movq %rax, %rdx
  shlq $32, %rdx
  leaq (%rax,%rax,1), %r8
  addq %rcx, 0(%rdi)
  adcq %rdx, 8(%rdi)
  adcq %r8, 16(%rdi)
  adcq %rax, 24(%rdi)
  adcq %rax, 32(%rdi)
  adcq %rax, 40(%rdi)
  addq $8, %rsi
  addq $48, %rdi
  decl %r9d
  jne Lu_open384chain_coordinate
  ret
Lu_open384own:
  .p2align 4
Lfastp384_open_times:
  movq %rsp, %r13
  subq $23808, %rsp
  andq $-32, %rsp
  leaq 128(%rsp), %rbx
  movq %rdi, 9664(%rbx)
  vmovupd Lu_doubles+0(%rip), %ymm0
  vmovupd %ymm0, 9344(%rbx)
  vmovupd %ymm0, 9088(%rbx)
  vxorpd %xmm0, %xmm0, %xmm0
  vmovupd %ymm0, 9376(%rbx)
  vmovupd %ymm0, 9120(%rbx)
  vxorpd %xmm0, %xmm0, %xmm0
  vmovupd %ymm0, 9408(%rbx)
  vmovupd %ymm0, 9152(%rbx)
  vxorpd %xmm0, %xmm0, %xmm0
  vmovupd %ymm0, 9440(%rbx)
  vmovupd %ymm0, 9184(%rbx)
  vxorpd %xmm0, %xmm0, %xmm0
  vmovupd %ymm0, 9472(%rbx)
  vmovupd %ymm0, 9216(%rbx)
  vxorpd %xmm0, %xmm0, %xmm0
  vmovupd %ymm0, 9504(%rbx)
  vmovupd %ymm0, 9248(%rbx)
  vxorpd %xmm0, %xmm0, %xmm0
  vmovupd %ymm0, 9536(%rbx)
  vmovupd %ymm0, 9280(%rbx)
  vxorpd %xmm0, %xmm0, %xmm0
  vmovupd %ymm0, 9568(%rbx)
  vmovupd %ymm0, 9312(%rbx)
  vxorpd %xmm0, %xmm0, %xmm0
  vmovq %xmm0, 9648(%rbx)
Lfastp384_open_times_signs:
  movq (,%rsi,1), %rbp
  andl $1, %ebp
  decq %rbp
  movq $0xecec196accc52973, %r8
  andq %rbp, %r8
  notq %r8
  movq $0x581a0db248b0a77a, %r9
  andq %rbp, %r9
  notq %r9
  movq $0xc7634d81f4372ddf, %r10
  andq %rbp, %r10
  notq %r10
  movq $0xffffffffffffffff, %r11
  andq %rbp, %r11
  notq %r11
  movq $0xffffffffffffffff, %rax
  andq %rbp, %rax
  notq %rax
  movq $0xffffffffffffffff, %rcx
  andq %rbp, %rcx
  notq %rcx
  addq 0(%rsi), %r8
  adcq 8(%rsi), %r9
  adcq 16(%rsi), %r10
  adcq 24(%rsi), %r11
  adcq 32(%rsi), %rax
  adcq 40(%rsi), %rcx
  sbbq %rbp, %rbp
  shrdq $1, %r9, %r8
  movq %r8, 9600(%rbx)
  shrdq $1, %r10, %r9
  movq %r9, 9608(%rbx)
  shrdq $1, %r11, %r10
  movq %r10, 9616(%rbx)
  shrdq $1, %rax, %r11
  movq %r11, 9624(%rbx)
  shrdq $1, %rcx, %rax
  movq %rax, 9632(%rbx)
  shrdq $1, %rbp, %rcx
  movq %rcx, 9640(%rbx)
Lfastp384_open_times_point:
  vmovupd Lu_doubles+2080(%rip), %ymm1
  vmovq 0(%rdx), %xmm0
  vpinsrq $1, 48(%rdx), %xmm0, %xmm0
  vinserti128 $1, %xmm0, %ymm0, %ymm0
  vpblendw $0x88, %ymm1, %ymm0, %ymm0
  vsubpd %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 8832(%rbx)
  vmovq 6(%rdx), %xmm0
  vpinsrq $1, 54(%rdx), %xmm0, %xmm0
  vinserti128 $1, %xmm0, %ymm0, %ymm0
  vpblendw $0x88, %ymm1, %ymm0, %ymm0
  vsubpd %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 8864(%rbx)
  vmovq 12(%rdx), %xmm0
  vpinsrq $1, 60(%rdx), %xmm0, %xmm0
  vinserti128 $1, %xmm0, %ymm0, %ymm0
  vpblendw $0x88, %ymm1, %ymm0, %ymm0
  vsubpd %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 8896(%rbx)
  vmovq 18(%rdx), %xmm0
  vpinsrq $1, 66(%rdx), %xmm0, %xmm0
  vinserti128 $1, %xmm0, %ymm0, %ymm0
  vpblendw $0x88, %ymm1, %ymm0, %ymm0
  vsubpd %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 8928(%rbx)
  vmovq 24(%rdx), %xmm0
  vpinsrq $1, 72(%rdx), %xmm0, %xmm0
  vinserti128 $1, %xmm0, %ymm0, %ymm0
  vpblendw $0x88, %ymm1, %ymm0, %ymm0
  vsubpd %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 8960(%rbx)
  vmovq 30(%rdx), %xmm0
  vpinsrq $1, 78(%rdx), %xmm0, %xmm0
  vinserti128 $1, %xmm0, %ymm0, %ymm0
  vpblendw $0x88, %ymm1, %ymm0, %ymm0
  vsubpd %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 8992(%rbx)
  vmovq 36(%rdx), %xmm0
  vpinsrq $1, 84(%rdx), %xmm0, %xmm0
  vinserti128 $1, %xmm0, %ymm0, %ymm0
  vpblendw $0x88, %ymm1, %ymm0, %ymm0
  vsubpd %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 9024(%rbx)
  vmovq 40(%rdx), %xmm0
  vpinsrq $1, 88(%rdx), %xmm0, %xmm0
  vpsrlq $16, %xmm0, %xmm0
  vinserti128 $1, %xmm0, %ymm0, %ymm0
  vpblendw $0x88, %ymm1, %ymm0, %ymm0
  vsubpd %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 9056(%rbx)
  leaq 9856(%rbx), %rbp
Lfastp384_open_times_plan152:
  leaq 8960(%rbx), %rsi
  leaq 1024(%rbx), %rdi
  call Lu_open384carry
  leaq 1024(%rbx), %rsi
  leaq 1024(%rbx), %rdx
  leaq 1280(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+2112(%rip), %ymm2
  vmovupd Lu_doubles+2144(%rip), %ymm3
  vmovupd Lu_doubles+2176(%rip), %ymm4
  vmovupd Lu_doubles+2208(%rip), %ymm5
  movq $-256, %rax
Lfastp384_open_times_limb153:
  vbroadcastsd 1408(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 9600(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 1416(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vfmadd231pd 9088(%rbx,%rax,1), %ymm5, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb153
  vmovupd Lu_doubles+992(%rip), %ymm2
  vmovupd Lu_doubles+2240(%rip), %ymm3
  movq $-256, %rax
Lfastp384_open_times_limb154:
  vbroadcastsd 1168(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 1152(%rbx,%rax,1), %ymm3, %ymm0
  vmovupd %ymm0, 1664(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb154
  leaq 1024(%rbx), %rsi
  leaq 1792(%rbx), %rdi
  call Lu_open384carry
  leaq 1792(%rbx), %rsi
  leaq 1536(%rbx), %rdx
  leaq 1024(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+1024(%rip), %ymm2
  vmovupd Lu_doubles+2208(%rip), %ymm3
  vmovupd Lu_doubles+1376(%rip), %ymm4
  vmovupd Lu_doubles+960(%rip), %ymm5
  movq $-256, %rax
Lfastp384_open_times_limb155:
  vbroadcastsd 1152(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 1408(%rbx,%rax,1), %ymm3, %ymm0
  vfmadd231pd 9600(%rbx,%rax,1), %ymm4, %ymm0
  vfmadd231pd 1152(%rbx,%rax,1), %ymm5, %ymm0
  vmovupd %ymm0, 1664(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb155
  movq $-256, %rax
Lfastp384_open_times_limb156:
  vbroadcastsd 1672(%rbx,%rax,1), %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb156
  leaq 1536(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 1792(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+2272(%rip), %ymm2
  vmovupd Lu_doubles+1248(%rip), %ymm3
  vmovupd Lu_doubles+928(%rip), %ymm4
  vmovupd Lu_doubles+1184(%rip), %ymm5
  movq $-256, %rax
Lfastp384_open_times_limb157:
  vbroadcastsd 1920(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1168(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 1928(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vbroadcastsd 9096(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm5, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb157
  vmovupd Lu_doubles+2304(%rip), %ymm2
  vmovupd Lu_doubles+2336(%rip), %ymm3
  vmovupd Lu_doubles+928(%rip), %ymm4
  vmovupd Lu_doubles+1056(%rip), %ymm5
  movq $-256, %rax
Lfastp384_open_times_limb158:
  vbroadcastsd 1920(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1168(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 1152(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vbroadcastsd 1160(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm5, %ymm0
  vmovupd %ymm0, 1664(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb158
  leaq 1280(%rbx), %rsi
  leaq 1024(%rbx), %rdi
  call Lu_open384carry
  leaq 1024(%rbx), %rsi
  leaq 1536(%rbx), %rdx
  leaq 1280(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+1824(%rip), %ymm2
  vmovupd Lu_doubles+1024(%rip), %ymm3
  vmovupd Lu_doubles+2368(%rip), %ymm4
  movq $-256, %rax
Lfastp384_open_times_limb159:
  vbroadcastsd 1416(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1408(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vfmadd231pd 1408(%rbx,%rax,1), %ymm4, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb159
  leaq 1024(%rbx), %rsi
  leaq 128(%rbp), %rdi
  call Lu_open384carry
Lfastp384_open_times_end152:
  movl $7, %r10d
Lfastp384_open_times_state:
  vmovupd 0(%rbp), %ymm0
  vmovupd %ymm0, 256(%rbp)
  vmovupd 32(%rbp), %ymm0
  vmovupd %ymm0, 288(%rbp)
  vmovupd 64(%rbp), %ymm0
  vmovupd %ymm0, 320(%rbp)
  vmovupd 96(%rbp), %ymm0
  vmovupd %ymm0, 352(%rbp)
  vmovupd 128(%rbp), %ymm0
  vmovupd %ymm0, 384(%rbp)
  vmovupd 160(%rbp), %ymm0
  vmovupd %ymm0, 416(%rbp)
  vmovupd 192(%rbp), %ymm0
  vmovupd %ymm0, 448(%rbp)
  vmovupd 224(%rbp), %ymm0
  vmovupd %ymm0, 480(%rbp)
  addq $256, %rbp
  movl $48, %r11d
Lfastp384_open_times_double:
Lfastp384_open_times_plan160:
  vmovupd Lu_doubles+1120(%rip), %ymm2
  vmovupd Lu_doubles+2240(%rip), %ymm3
  vmovupd Lu_doubles+2400(%rip), %ymm4
  vbroadcastsd 8(%rbp), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 0(%rbp), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 16(%rbp), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vmovupd %ymm0, 896(%rbx)
  vbroadcastsd 40(%rbp), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 32(%rbp), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 48(%rbp), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vmovupd %ymm0, 928(%rbx)
  vbroadcastsd 72(%rbp), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 64(%rbp), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 80(%rbp), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vmovupd %ymm0, 960(%rbx)
  vbroadcastsd 104(%rbp), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 96(%rbp), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 112(%rbp), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vmovupd %ymm0, 992(%rbx)
  vbroadcastsd 136(%rbp), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 128(%rbp), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 144(%rbp), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vmovupd %ymm0, 1024(%rbx)
  vbroadcastsd 168(%rbp), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 160(%rbp), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 176(%rbp), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vmovupd %ymm0, 1056(%rbx)
  vbroadcastsd 200(%rbp), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 192(%rbp), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 208(%rbp), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vmovupd %ymm0, 1088(%rbx)
  vbroadcastsd 232(%rbp), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 224(%rbp), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 240(%rbp), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vmovupd %ymm0, 1120(%rbx)
  vmovupd Lu_doubles+1312(%rip), %ymm2
  vmovupd Lu_doubles+2432(%rip), %ymm3
  vbroadcastsd 912(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 896(%rbx), %ymm3, %ymm0
  vmovupd %ymm0, 1152(%rbx)
  vbroadcastsd 944(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 928(%rbx), %ymm3, %ymm0
  vmovupd %ymm0, 1184(%rbx)
  vbroadcastsd 976(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 960(%rbx), %ymm3, %ymm0
  vmovupd %ymm0, 1216(%rbx)
  vbroadcastsd 1008(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 992(%rbx), %ymm3, %ymm0
  vmovupd %ymm0, 1248(%rbx)
  vbroadcastsd 1040(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 1024(%rbx), %ymm3, %ymm0
  vmovupd %ymm0, 1280(%rbx)
  vbroadcastsd 1072(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 1056(%rbx), %ymm3, %ymm0
  vmovupd %ymm0, 1312(%rbx)
  vbroadcastsd 1104(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 1088(%rbx), %ymm3, %ymm0
  vmovupd %ymm0, 1344(%rbx)
  vbroadcastsd 1136(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 1120(%rbx), %ymm3, %ymm0
  vmovupd %ymm0, 1376(%rbx)
  leaq 1024(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 1536(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+960(%rip), %ymm2
  vmovupd Lu_doubles+2432(%rip), %ymm3
  vmovupd Lu_doubles+1312(%rip), %ymm4
  vbroadcastsd 1432(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 1408(%rbx), %ymm3, %ymm0
  vfmadd231pd 0(%rbp), %ymm4, %ymm0
  vmovupd %ymm0, 896(%rbx)
  vbroadcastsd 1464(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 1440(%rbx), %ymm3, %ymm0
  vfmadd231pd 32(%rbp), %ymm4, %ymm0
  vmovupd %ymm0, 928(%rbx)
  vbroadcastsd 1496(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 1472(%rbx), %ymm3, %ymm0
  vfmadd231pd 64(%rbp), %ymm4, %ymm0
  vmovupd %ymm0, 960(%rbx)
  vbroadcastsd 1528(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 1504(%rbx), %ymm3, %ymm0
  vfmadd231pd 96(%rbp), %ymm4, %ymm0
  vmovupd %ymm0, 992(%rbx)
  vbroadcastsd 1560(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 1536(%rbx), %ymm3, %ymm0
  vfmadd231pd 128(%rbp), %ymm4, %ymm0
  vmovupd %ymm0, 1024(%rbx)
  vbroadcastsd 1592(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 1568(%rbx), %ymm3, %ymm0
  vfmadd231pd 160(%rbp), %ymm4, %ymm0
  vmovupd %ymm0, 1056(%rbx)
  vbroadcastsd 1624(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 1600(%rbx), %ymm3, %ymm0
  vfmadd231pd 192(%rbp), %ymm4, %ymm0
  vmovupd %ymm0, 1088(%rbx)
  vbroadcastsd 1656(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vfmadd231pd 1632(%rbx), %ymm3, %ymm0
  vfmadd231pd 224(%rbp), %ymm4, %ymm0
  vmovupd %ymm0, 1120(%rbx)
  vmovupd Lu_doubles+2464(%rip), %ymm2
  vbroadcastsd 1416(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1432(%rbx), %ymm1
  vsubpd %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 1152(%rbx)
  vbroadcastsd 1448(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1464(%rbx), %ymm1
  vsubpd %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 1184(%rbx)
  vbroadcastsd 1480(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1496(%rbx), %ymm1
  vsubpd %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 1216(%rbx)
  vbroadcastsd 1512(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1528(%rbx), %ymm1
  vsubpd %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 1248(%rbx)
  vbroadcastsd 1544(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1560(%rbx), %ymm1
  vsubpd %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 1280(%rbx)
  vbroadcastsd 1576(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1592(%rbx), %ymm1
  vsubpd %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 1312(%rbx)
  vbroadcastsd 1608(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1624(%rbx), %ymm1
  vsubpd %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 1344(%rbx)
  vbroadcastsd 1640(%rbx), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 1656(%rbx), %ymm1
  vsubpd %ymm1, %ymm0, %ymm0
  vmovupd %ymm0, 1376(%rbx)
  leaq 1024(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 128(%rbp), %rdi
  call Lu_open384mul
Lfastp384_open_times_end160:
  decl %r11d
  jne Lfastp384_open_times_double
  decl %r10d
  jne Lfastp384_open_times_state
Lfastp384_open_times_plan161:
  vmovupd Lu_doubles+1024(%rip), %ymm2
  vmovupd Lu_doubles+928(%rip), %ymm3
  vmovupd Lu_doubles+1312(%rip), %ymm4
  vmovupd Lu_doubles+992(%rip), %ymm5
  movq $-256, %rax
Lfastp384_open_times_limb162:
  vbroadcastsd 10624(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 11136(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 11648(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vfmadd231pd 10112(%rbx,%rax,1), %ymm5, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb162
  vmovupd Lu_doubles+992(%rip), %ymm2
  vmovupd Lu_doubles+928(%rip), %ymm3
  vmovupd Lu_doubles+1312(%rip), %ymm4
  vmovupd Lu_doubles+1024(%rip), %ymm5
  movq $-256, %rax
Lfastp384_open_times_limb163:
  vbroadcastsd 10120(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 11144(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 11656(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vfmadd231pd 10624(%rbx,%rax,1), %ymm5, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb163
  vmovupd Lu_doubles+992(%rip), %ymm2
  vmovupd Lu_doubles+1024(%rip), %ymm3
  vmovupd Lu_doubles+1312(%rip), %ymm4
  vmovupd Lu_doubles+928(%rip), %ymm5
  movq $-256, %rax
Lfastp384_open_times_limb164:
  vbroadcastsd 10128(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 10640(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 11664(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vfmadd231pd 11136(%rbx,%rax,1), %ymm5, %ymm0
  vmovupd %ymm0, 1664(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb164
  vmovupd Lu_doubles+992(%rip), %ymm2
  vmovupd Lu_doubles+1024(%rip), %ymm3
  vmovupd Lu_doubles+928(%rip), %ymm4
  vmovupd Lu_doubles+1312(%rip), %ymm5
  movq $-256, %rax
Lfastp384_open_times_limb165:
  vbroadcastsd 10136(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 10648(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 11160(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vfmadd231pd 11648(%rbx,%rax,1), %ymm5, %ymm0
  vmovupd %ymm0, 1920(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb165
  vmovupd Lu_doubles+864(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb166:
  vmulpd 1152(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 2176(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb166
  vmovupd Lu_doubles+96(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb167:
  vmulpd 1408(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb167
  leaq 2048(%rbx), %rsi
  leaq 2304(%rbx), %rdx
  leaq 2560(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb168:
  vmovupd 1152(%rbx,%rax,1), %ymm0
  vsubpd 1408(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2176(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb168
  leaq 2048(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+64(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb169:
  vmulpd 1408(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb169
  leaq 1536(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 3072(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+864(%rip), %ymm2
  vmovupd Lu_doubles+2496(%rip), %ymm3
  movq $-256, %rax
Lfastp384_open_times_limb170:
  vmulpd 2432(%rbx,%rax,1), %ymm2, %ymm0
  vfmadd231pd 3200(%rbx,%rax,1), %ymm3, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb170
  leaq 2816(%rbx), %rsi
  leaq 2304(%rbx), %rdi
  call Lu_open384carry
  vmovupd Lu_doubles+2528(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb171:
  vmulpd 2688(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb171
  vmovupd Lu_doubles+864(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb172:
  vmulpd 1664(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 3200(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb172
  leaq 2816(%rbx), %rsi
  leaq 3328(%rbx), %rdi
  call Lu_open384carry
  leaq 3328(%rbx), %rsi
  leaq 3072(%rbx), %rdx
  leaq 3584(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+864(%rip), %ymm2
  vmovupd Lu_doubles+896(%rip), %ymm3
  movq $-256, %rax
Lfastp384_open_times_limb173:
  vmulpd 1152(%rbx,%rax,1), %ymm2, %ymm0
  vfmadd231pd 1408(%rbx,%rax,1), %ymm2, %ymm0
  vfmadd231pd 1664(%rbx,%rax,1), %ymm3, %ymm0
  vmovupd %ymm0, 3200(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb173
  leaq 3072(%rbx), %rsi
  leaq 1024(%rbx), %rdi
  call Lu_open384carry
  leaq 1024(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 1280(%rbx), %rdi
  call Lu_open384mul
  leaq 2304(%rbx), %rsi
  leaq 2304(%rbx), %rdx
  leaq 1024(%rbx), %rdi
  call Lu_open384mul
  leaq 2048(%rbx), %rsi
  leaq 3584(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  leaq 1792(%rbx), %rsi
  leaq 1792(%rbx), %rdx
  leaq 2048(%rbx), %rdi
  call Lu_open384mul
  leaq 2048(%rbx), %rsi
  leaq 1792(%rbx), %rdx
  leaq 3072(%rbx), %rdi
  call Lu_open384mul
  leaq 3072(%rbx), %rsi
  leaq 1536(%rbx), %rdx
  leaq 1792(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+1024(%rip), %ymm2
  vmovupd Lu_doubles+928(%rip), %ymm3
  vmovupd Lu_doubles+1312(%rip), %ymm4
  vmovupd Lu_doubles+992(%rip), %ymm5
  movq $-256, %rax
Lfastp384_open_times_limb174:
  vbroadcastsd 10880(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 11392(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 11904(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vfmadd231pd 10368(%rbx,%rax,1), %ymm5, %ymm0
  vmovupd %ymm0, 1664(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb174
  vmovupd Lu_doubles+992(%rip), %ymm2
  vmovupd Lu_doubles+928(%rip), %ymm3
  vmovupd Lu_doubles+1312(%rip), %ymm4
  vmovupd Lu_doubles+1024(%rip), %ymm5
  movq $-256, %rax
Lfastp384_open_times_limb175:
  vbroadcastsd 10376(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 11400(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 11912(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vfmadd231pd 10880(%rbx,%rax,1), %ymm5, %ymm0
  vmovupd %ymm0, 2176(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb175
  vmovupd Lu_doubles+992(%rip), %ymm2
  vmovupd Lu_doubles+1024(%rip), %ymm3
  vmovupd Lu_doubles+1312(%rip), %ymm4
  vmovupd Lu_doubles+928(%rip), %ymm5
  movq $-256, %rax
Lfastp384_open_times_limb176:
  vbroadcastsd 10384(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 10896(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 11920(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vfmadd231pd 11392(%rbx,%rax,1), %ymm5, %ymm0
  vmovupd %ymm0, 3200(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb176
  vmovupd Lu_doubles+992(%rip), %ymm2
  vmovupd Lu_doubles+1024(%rip), %ymm3
  vmovupd Lu_doubles+928(%rip), %ymm4
  vmovupd Lu_doubles+1312(%rip), %ymm5
  movq $-256, %rax
Lfastp384_open_times_limb177:
  vbroadcastsd 10392(%rbx,%rax,1), %ymm0
  vmulpd %ymm0, %ymm2, %ymm0
  vbroadcastsd 10904(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm3, %ymm0
  vbroadcastsd 11416(%rbx,%rax,1), %ymm1
  vfmadd231pd %ymm1, %ymm4, %ymm0
  vfmadd231pd 11904(%rbx,%rax,1), %ymm5, %ymm0
  vmovupd %ymm0, 3456(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb177
  vmovupd Lu_doubles+864(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb178:
  vmulpd 1664(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 3968(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb178
  vmovupd Lu_doubles+96(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb179:
  vmulpd 2176(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 4224(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb179
  leaq 3840(%rbx), %rsi
  leaq 4096(%rbx), %rdx
  leaq 4352(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb180:
  vmovupd 1664(%rbx,%rax,1), %ymm0
  vsubpd 2176(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3968(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb180
  leaq 3840(%rbx), %rsi
  leaq 3840(%rbx), %rdx
  leaq 4096(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+64(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb181:
  vmulpd 2176(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 4736(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb181
  leaq 3072(%rbx), %rsi
  leaq 4608(%rbx), %rdx
  leaq 4864(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+864(%rip), %ymm2
  vmovupd Lu_doubles+2496(%rip), %ymm3
  movq $-256, %rax
Lfastp384_open_times_limb182:
  vmulpd 4224(%rbx,%rax,1), %ymm2, %ymm0
  vfmadd231pd 4992(%rbx,%rax,1), %ymm3, %ymm0
  vmovupd %ymm0, 4736(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb182
  leaq 4608(%rbx), %rsi
  leaq 4096(%rbx), %rdi
  call Lu_open384carry
  vmovupd Lu_doubles+2528(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb183:
  vmulpd 4480(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 4736(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb183
  vmovupd Lu_doubles+864(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb184:
  vmulpd 3200(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 4992(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb184
  leaq 4608(%rbx), %rsi
  leaq 5120(%rbx), %rdi
  call Lu_open384carry
  leaq 5120(%rbx), %rsi
  leaq 4864(%rbx), %rdx
  leaq 5376(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+864(%rip), %ymm2
  vmovupd Lu_doubles+896(%rip), %ymm3
  movq $-256, %rax
Lfastp384_open_times_limb185:
  vmulpd 1664(%rbx,%rax,1), %ymm2, %ymm0
  vfmadd231pd 2176(%rbx,%rax,1), %ymm2, %ymm0
  vfmadd231pd 3200(%rbx,%rax,1), %ymm3, %ymm0
  vmovupd %ymm0, 4992(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb185
  leaq 4864(%rbx), %rsi
  leaq 1536(%rbx), %rdi
  call Lu_open384carry
  leaq 1536(%rbx), %rsi
  leaq 4608(%rbx), %rdx
  leaq 2048(%rbx), %rdi
  call Lu_open384mul
  leaq 4096(%rbx), %rsi
  leaq 4096(%rbx), %rdx
  leaq 1536(%rbx), %rdi
  call Lu_open384mul
  leaq 3840(%rbx), %rsi
  leaq 5376(%rbx), %rdx
  leaq 4608(%rbx), %rdi
  call Lu_open384mul
  leaq 3328(%rbx), %rsi
  leaq 3328(%rbx), %rdx
  leaq 3840(%rbx), %rdi
  call Lu_open384mul
  leaq 3840(%rbx), %rsi
  leaq 3328(%rbx), %rdx
  leaq 4864(%rbx), %rdi
  call Lu_open384mul
  leaq 4864(%rbx), %rsi
  leaq 3072(%rbx), %rdx
  leaq 3328(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+96(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb186:
  vmovupd 1664(%rbx,%rax,1), %ymm0
  vfmadd231pd 4736(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 3200(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb186
  leaq 1792(%rbx), %rsi
  leaq 3072(%rbx), %rdx
  leaq 1536(%rbx), %rdi
  call Lu_open384mul
  leaq 1536(%rbx), %rsi
  leaq 1536(%rbx), %rdx
  leaq 1792(%rbx), %rdi
  call Lu_open384mul
  leaq 1792(%rbx), %rsi
  leaq 1536(%rbx), %rdx
  leaq 3840(%rbx), %rdi
  call Lu_open384mul
  leaq 2304(%rbx), %rsi
  leaq 1792(%rbx), %rdx
  leaq 1536(%rbx), %rdi
  call Lu_open384mul
  leaq 3584(%rbx), %rsi
  leaq 3840(%rbx), %rdx
  leaq 4608(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+2560(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb187:
  vmovupd 2432(%rbx,%rax,1), %ymm0
  vfmadd231pd 2688(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 3712(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb187
  leaq 3584(%rbx), %rsi
  leaq 1792(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  leaq 1280(%rbx), %rsi
  leaq 3840(%rbx), %rdx
  leaq 1792(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+96(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb188:
  vmovupd 1152(%rbx,%rax,1), %ymm0
  vfmadd231pd 2944(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb188
  leaq 3328(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 1024(%rbx), %rdi
  call Lu_open384mul
  leaq 1024(%rbx), %rsi
  leaq 1024(%rbx), %rdx
  leaq 2560(%rbx), %rdi
  call Lu_open384mul
  leaq 2560(%rbx), %rsi
  leaq 1024(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  leaq 4096(%rbx), %rsi
  leaq 2560(%rbx), %rdx
  leaq 1024(%rbx), %rdi
  call Lu_open384mul
  leaq 5376(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 3328(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+2560(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb189:
  vmovupd 4224(%rbx,%rax,1), %ymm0
  vfmadd231pd 4480(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 3712(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb189
  leaq 3584(%rbx), %rsi
  leaq 2560(%rbx), %rdx
  leaq 3840(%rbx), %rdi
  call Lu_open384mul
  leaq 2048(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 2560(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb190:
  vmovupd 1152(%rbx,%rax,1), %ymm0
  vsubpd 1664(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2176(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb190
  movq $-256, %rax
Lfastp384_open_times_limb191:
  vmovupd 1152(%rbx,%rax,1), %ymm0
  vsubpd 2432(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb191
  leaq 2048(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 3584(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb192:
  vmovupd 3968(%rbx,%rax,1), %ymm0
  vsubpd 1664(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4224(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb192
  movq $-256, %rax
Lfastp384_open_times_limb193:
  vmovupd 3968(%rbx,%rax,1), %ymm0
  vsubpd 2432(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4480(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb193
  leaq 4096(%rbx), %rsi
  leaq 4352(%rbx), %rdx
  leaq 4864(%rbx), %rdi
  call Lu_open384mul
  leaq 3584(%rbx), %rsi
  leaq 4864(%rbx), %rdx
  leaq 5120(%rbx), %rdi
  call Lu_open384mul
  leaq 1280(%rbx), %rsi
  leaq 3072(%rbx), %rdx
  leaq 5376(%rbx), %rdi
  call Lu_open384mul
  leaq 5376(%rbx), %rsi
  leaq 5120(%rbx), %rdx
  leaq 1280(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb194:
  vpermilpd $0x05, 1408(%rbx,%rax,1), %ymm0
  vmovupd %ymm0, 3200(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb194
  leaq 1280(%rbx), %rsi
  leaq 3072(%rbx), %rdx
  leaq 5376(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb195:
  vpermpd $0x4e, 5504(%rbx,%rax,1), %ymm0
  vmovupd %ymm0, 5760(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb195
  leaq 3072(%rbx), %rsi
  leaq 5632(%rbx), %rdx
  leaq 5376(%rbx), %rdi
  call Lu_open384mul
  leaq 1280(%rbx), %rsi
  leaq 5376(%rbx), %rdx
  leaq 3072(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb196:
  vmulpd 3200(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 9344(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb196
  leaq 4864(%rbx), %rsi
  leaq 5376(%rbx), %rdx
  leaq 1280(%rbx), %rdi
  call Lu_open384mul
  leaq 3584(%rbx), %rsi
  leaq 5376(%rbx), %rdx
  leaq 3072(%rbx), %rdi
  call Lu_open384mul
  leaq 5120(%rbx), %rsi
  leaq 5376(%rbx), %rdx
  leaq 3584(%rbx), %rdi
  call Lu_open384mul
  leaq 3584(%rbx), %rsi
  leaq 3584(%rbx), %rdx
  leaq 4864(%rbx), %rdi
  call Lu_open384mul
  leaq 4864(%rbx), %rsi
  leaq 3584(%rbx), %rdx
  leaq 5120(%rbx), %rdi
  call Lu_open384mul
  leaq 1536(%rbx), %rsi
  leaq 4864(%rbx), %rdx
  leaq 3584(%rbx), %rdi
  call Lu_open384mul
  leaq 2304(%rbx), %rsi
  leaq 4864(%rbx), %rdx
  leaq 1536(%rbx), %rdi
  call Lu_open384mul
  leaq 1024(%rbx), %rsi
  leaq 4864(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  leaq 3328(%rbx), %rsi
  leaq 5120(%rbx), %rdx
  leaq 1024(%rbx), %rdi
  call Lu_open384mul
  leaq 2816(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 5376(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb197:
  vmovupd 3456(%rbx,%rax,1), %ymm0
  vaddpd 4736(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb197
  leaq 2816(%rbx), %rsi
  leaq 5376(%rbx), %rdx
  leaq 5632(%rbx), %rdi
  call Lu_open384mul
  leaq 5632(%rbx), %rsi
  leaq 5632(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb198:
  vmovupd 2944(%rbx,%rax,1), %ymm0
  vsubpd 2432(%rbx,%rax,1), %ymm0, %ymm0
  vsubpd 3712(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 6016(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb198
  leaq 5888(%rbx), %rsi
  leaq 18176(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_times_limb199:
  vmovupd 2432(%rbx,%rax,1), %ymm0
  vsubpd 18304(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb199
  leaq 5632(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 5888(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb200:
  vmovupd 6016(%rbx,%rax,1), %ymm0
  vsubpd 1152(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb200
  leaq 2816(%rbx), %rsi
  leaq 18432(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_times_limb201:
  vmovupd 3456(%rbx,%rax,1), %ymm0
  vsubpd 4736(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb201
  leaq 2816(%rbx), %rsi
  leaq 5376(%rbx), %rdx
  leaq 5632(%rbx), %rdi
  call Lu_open384mul
  leaq 5632(%rbx), %rsi
  leaq 5632(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb202:
  vmovupd 2944(%rbx,%rax,1), %ymm0
  vsubpd 2432(%rbx,%rax,1), %ymm0, %ymm0
  vsubpd 3712(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 5504(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb202
  leaq 5376(%rbx), %rsi
  leaq 18688(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_times_limb203:
  vmovupd 2432(%rbx,%rax,1), %ymm0
  vsubpd 18816(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb203
  leaq 5632(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 5376(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb204:
  vmovupd 5504(%rbx,%rax,1), %ymm0
  vsubpd 1152(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb204
  leaq 2816(%rbx), %rsi
  leaq 18944(%rbx), %rdi
  call Lu_open384carry
  leaq 2048(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb205:
  vmovupd 3456(%rbx,%rax,1), %ymm0
  vaddpd 1920(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb205
  leaq 1280(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 2048(%rbx), %rdi
  call Lu_open384mul
  leaq 2048(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 1280(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb206:
  vmovupd 1408(%rbx,%rax,1), %ymm0
  vsubpd 2432(%rbx,%rax,1), %ymm0, %ymm0
  vsubpd 1664(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 5504(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb206
  leaq 5376(%rbx), %rsi
  leaq 17664(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_times_limb207:
  vmovupd 2432(%rbx,%rax,1), %ymm0
  vsubpd 17792(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb207
  leaq 2048(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 5376(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb208:
  vmovupd 5504(%rbx,%rax,1), %ymm0
  vsubpd 1152(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb208
  leaq 1280(%rbx), %rsi
  leaq 17920(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_times_limb209:
  vmovupd 3456(%rbx,%rax,1), %ymm0
  vsubpd 1920(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb209
  leaq 1280(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 2048(%rbx), %rdi
  call Lu_open384mul
  leaq 2048(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 1280(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb210:
  vmovupd 1408(%rbx,%rax,1), %ymm0
  vsubpd 2432(%rbx,%rax,1), %ymm0, %ymm0
  vsubpd 1664(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb210
  leaq 2816(%rbx), %rsi
  leaq 19200(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_times_limb211:
  vmovupd 2432(%rbx,%rax,1), %ymm0
  vsubpd 19328(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb211
  leaq 2048(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb212:
  vmovupd 2432(%rbx,%rax,1), %ymm0
  vsubpd 1152(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb212
  leaq 1280(%rbx), %rsi
  leaq 19456(%rbx), %rdi
  call Lu_open384carry
  leaq 3840(%rbx), %rsi
  leaq 4864(%rbx), %rdx
  leaq 1024(%rbx), %rdi
  call Lu_open384mul
  leaq 2560(%rbx), %rsi
  leaq 5120(%rbx), %rdx
  leaq 1280(%rbx), %rdi
  call Lu_open384mul
  leaq 4352(%rbx), %rsi
  leaq 3072(%rbx), %rdx
  leaq 2048(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb213:
  vmovupd 2688(%rbx,%rax,1), %ymm0
  vaddpd 4736(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb213
  leaq 2304(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  leaq 2816(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb214:
  vmovupd 2432(%rbx,%rax,1), %ymm0
  vsubpd 1152(%rbx,%rax,1), %ymm0, %ymm0
  vsubpd 3712(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3456(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb214
  leaq 3328(%rbx), %rsi
  leaq 20224(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_times_limb215:
  vmovupd 1152(%rbx,%rax,1), %ymm0
  vsubpd 20352(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb215
  leaq 2816(%rbx), %rsi
  leaq 2304(%rbx), %rdx
  leaq 3328(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb216:
  vmovupd 3456(%rbx,%rax,1), %ymm0
  vsubpd 1408(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb216
  leaq 2304(%rbx), %rsi
  leaq 20480(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_times_limb217:
  vmovupd 2688(%rbx,%rax,1), %ymm0
  vsubpd 4736(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb217
  leaq 2304(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  leaq 2816(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 2048(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb218:
  vmovupd 2176(%rbx,%rax,1), %ymm0
  vsubpd 1152(%rbx,%rax,1), %ymm0, %ymm0
  vsubpd 3712(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb218
  leaq 2304(%rbx), %rsi
  leaq 20736(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_times_limb219:
  vmovupd 1152(%rbx,%rax,1), %ymm0
  vsubpd 20864(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2176(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb219
  leaq 2816(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb220:
  vmovupd 2432(%rbx,%rax,1), %ymm0
  vsubpd 1408(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2176(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb220
  leaq 2048(%rbx), %rsi
  leaq 20992(%rbx), %rdi
  call Lu_open384carry
  leaq 4096(%rbx), %rsi
  leaq 3072(%rbx), %rdx
  leaq 2048(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb221:
  vmovupd 2688(%rbx,%rax,1), %ymm0
  vaddpd 1920(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb221
  leaq 2304(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  leaq 2816(%rbx), %rsi
  leaq 2816(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb222:
  vmovupd 2432(%rbx,%rax,1), %ymm0
  vsubpd 1152(%rbx,%rax,1), %ymm0, %ymm0
  vsubpd 1664(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 3200(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb222
  leaq 3072(%rbx), %rsi
  leaq 19712(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_times_limb223:
  vmovupd 1152(%rbx,%rax,1), %ymm0
  vsubpd 19840(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb223
  leaq 2816(%rbx), %rsi
  leaq 2304(%rbx), %rdx
  leaq 3072(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb224:
  vmovupd 3200(%rbx,%rax,1), %ymm0
  vsubpd 1408(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb224
  leaq 2304(%rbx), %rsi
  leaq 19968(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_times_limb225:
  vmovupd 2688(%rbx,%rax,1), %ymm0
  vsubpd 1920(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb225
  leaq 2304(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 1792(%rbx), %rdi
  call Lu_open384mul
  leaq 1792(%rbx), %rsi
  leaq 1792(%rbx), %rdx
  leaq 2048(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb226:
  vmovupd 2176(%rbx,%rax,1), %ymm0
  vsubpd 1152(%rbx,%rax,1), %ymm0, %ymm0
  vsubpd 1664(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb226
  leaq 2304(%rbx), %rsi
  leaq 21248(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_times_limb227:
  vmovupd 1152(%rbx,%rax,1), %ymm0
  vsubpd 21376(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1664(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb227
  leaq 1792(%rbx), %rsi
  leaq 1536(%rbx), %rdx
  leaq 1024(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb228:
  vmovupd 1152(%rbx,%rax,1), %ymm0
  vsubpd 1408(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1664(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb228
  leaq 1536(%rbx), %rsi
  leaq 21504(%rbx), %rdi
  call Lu_open384carry
Lfastp384_open_times_end161:
  leaq 9856(%rbx), %rbp
  xorl %r10d, %r10d
Lfastp384_open_times_four:
  leaq 9600(%rbx,%r10,1), %rsi
  leaq 17536(%rbx), %rdx
  leaq 21632(%rbx), %rdi
  call Lu_open384pick
  leaq 9612(%rbx,%r10,1), %rsi
  leaq 17544(%rbx), %rdx
  leaq 22144(%rbx), %rdi
  call Lu_open384pick
  leaq 9624(%rbx,%r10,1), %rsi
  leaq 17552(%rbx), %rdx
  leaq 22656(%rbx), %rdi
  call Lu_open384pick
  leaq 9636(%rbx,%r10,1), %rsi
  leaq 17560(%rbx), %rdx
  leaq 23168(%rbx), %rdi
  call Lu_open384pick
Lfastp384_open_times_plan229:
  movq $-256, %rax
Lfastp384_open_times_limb230:
  vmovupd 22400(%rbx,%rax,1), %ymm0
  vsubpd 21888(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb230
  movq $-256, %rax
Lfastp384_open_times_limb231:
  vmovupd 23424(%rbx,%rax,1), %ymm0
  vsubpd 22912(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb231
  leaq 1024(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 1536(%rbx), %rdi
  call Lu_open384mul
  leaq 1536(%rbx), %rsi
  leaq 1536(%rbx), %rdx
  leaq 1792(%rbx), %rdi
  call Lu_open384mul
  leaq 1792(%rbx), %rsi
  leaq 1536(%rbx), %rdx
  leaq 2048(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb232:
  vmovupd 22656(%rbx,%rax,1), %ymm0
  vsubpd 22144(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb232
  leaq 2304(%rbx), %rsi
  leaq 1280(%rbx), %rdx
  leaq 2560(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb233:
  vmovupd 21888(%rbx,%rax,1), %ymm0
  vaddpd 22400(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1408(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb233
  leaq 1280(%rbx), %rsi
  leaq 1792(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  leaq 2560(%rbx), %rsi
  leaq 2560(%rbx), %rdx
  leaq 1280(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+864(%rip), %ymm2
  vmovupd Lu_doubles+96(%rip), %ymm3
  movq $-256, %rax
Lfastp384_open_times_limb234:
  vmulpd 2432(%rbx,%rax,1), %ymm2, %ymm0
  vfmadd231pd 1408(%rbx,%rax,1), %ymm3, %ymm0
  vmovupd %ymm0, 2944(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb234
  leaq 2816(%rbx), %rsi
  leaq 2560(%rbx), %rdx
  leaq 3072(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb235:
  vmovupd 22144(%rbx,%rax,1), %ymm0
  vaddpd 22656(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2688(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb235
  leaq 2560(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb236:
  vmovupd 23680(%rbx,%rax,1), %ymm0
  vsubpd 23168(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2688(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb236
  leaq 2560(%rbx), %rsi
  leaq 1024(%rbx), %rdx
  leaq 3328(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb237:
  vmovupd 22912(%rbx,%rax,1), %ymm0
  vaddpd 23424(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb237
  leaq 1024(%rbx), %rsi
  leaq 1792(%rbx), %rdx
  leaq 2560(%rbx), %rdi
  call Lu_open384mul
  leaq 3328(%rbx), %rsi
  leaq 3328(%rbx), %rdx
  leaq 1024(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+864(%rip), %ymm2
  vmovupd Lu_doubles+96(%rip), %ymm3
  movq $-256, %rax
Lfastp384_open_times_limb238:
  vmulpd 2688(%rbx,%rax,1), %ymm2, %ymm0
  vfmadd231pd 1152(%rbx,%rax,1), %ymm3, %ymm0
  vmovupd %ymm0, 1920(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb238
  leaq 1792(%rbx), %rsi
  leaq 3328(%rbx), %rdx
  leaq 3584(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb239:
  vmovupd 23168(%rbx,%rax,1), %ymm0
  vaddpd 23680(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1920(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb239
  leaq 1792(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 3328(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb240:
  vmovupd 1152(%rbx,%rax,1), %ymm0
  vsubpd 2688(%rbx,%rax,1), %ymm0, %ymm0
  vsubpd 1408(%rbx,%rax,1), %ymm0, %ymm0
  vaddpd 2432(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1920(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb240
  leaq 1792(%rbx), %rsi
  leaq 2048(%rbx), %rdi
  call Lu_open384carry
  movq $-256, %rax
Lfastp384_open_times_limb241:
  vmovupd 3712(%rbx,%rax,1), %ymm0
  vsubpd 3456(%rbx,%rax,1), %ymm0, %ymm0
  vsubpd 3200(%rbx,%rax,1), %ymm0, %ymm0
  vaddpd 2944(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1920(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb241
  leaq 1792(%rbx), %rsi
  leaq 3840(%rbx), %rdi
  call Lu_open384carry
  leaq 2048(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 1792(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb242:
  vmovupd 1408(%rbx,%rax,1), %ymm0
  vsubpd 2432(%rbx,%rax,1), %ymm0, %ymm0
  vaddpd 1152(%rbx,%rax,1), %ymm0, %ymm0
  vsubpd 2688(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 4224(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb242
  vmovupd Lu_doubles+32(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb243:
  vmulpd 1920(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb243
  leaq 4096(%rbx), %rsi
  leaq 1024(%rbx), %rdx
  leaq 1280(%rbx), %rdi
  call Lu_open384mul
  leaq 3840(%rbx), %rsi
  leaq 3840(%rbx), %rdx
  leaq 1024(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+864(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb244:
  vmulpd 1408(%rbx,%rax,1), %ymm2, %ymm0
  vsubpd 1152(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 2432(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb244
  leaq 3840(%rbx), %rsi
  leaq 2304(%rbx), %rdx
  leaq 2560(%rbx), %rdi
  call Lu_open384mul
  leaq 1792(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 2304(%rbx), %rdi
  call Lu_open384mul
  movq $-256, %rax
Lfastp384_open_times_limb245:
  vmovupd 3200(%rbx,%rax,1), %ymm0
  vsubpd 2944(%rbx,%rax,1), %ymm0, %ymm0
  vaddpd 3712(%rbx,%rax,1), %ymm0, %ymm0
  vsubpd 3456(%rbx,%rax,1), %ymm0, %ymm0
  vmovupd %ymm0, 1920(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb245
  leaq 1792(%rbx), %rsi
  leaq 2304(%rbx), %rdx
  leaq 2816(%rbx), %rdi
  call Lu_open384mul
  vmovupd Lu_doubles+96(%rip), %ymm2
  movq $-256, %rax
Lfastp384_open_times_limb246:
  vmovupd 1152(%rbx,%rax,1), %ymm0
  vfmadd231pd 1408(%rbx,%rax,1), %ymm2, %ymm0
  vmovupd %ymm0, 1920(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb246
  leaq 1792(%rbx), %rsi
  leaq 128(%rbp), %rdi
  call Lu_open384carry
  vmovupd Lu_doubles+32(%rip), %ymm2
  vmovupd Lu_doubles+2592(%rip), %ymm3
  movq $-256, %rax
Lfastp384_open_times_limb247:
  vmulpd 2688(%rbx,%rax,1), %ymm2, %ymm0
  vfmadd231pd 2944(%rbx,%rax,1), %ymm3, %ymm0
  vmovupd %ymm0, 1152(%rbx,%rax,1)
  addq $32, %rax
  jne Lfastp384_open_times_limb247
  leaq 1024(%rbx), %rsi
  leaq 384(%rbp), %rdi
  call Lu_open384carry
  leaq 1536(%rbx), %rsi
  leaq 2048(%rbx), %rdx
  leaq 640(%rbp), %rdi
  call Lu_open384mul
  leaq 640(%rbp), %rsi
  leaq 640(%rbp), %rdx
  leaq 896(%rbp), %rdi
  call Lu_open384mul
  leaq 896(%rbp), %rsi
  leaq 640(%rbp), %rdx
  leaq 1152(%rbp), %rdi
  call Lu_open384mul
Lfastp384_open_times_end229:
  addq $1280, %rbp
  incl %r10d
  cmpl $6, %r10d
  jne Lfastp384_open_times_four
  movl $23, %r10d
  call Lu_open384chain
  movq %r13, %rsp
  ret
  .p2align 4
Lu_open384pick:
  movzbl (,%rsi,1), %eax
  movzbl 6(,%rsi,1), %r11d
  rorxq $0, %rax, %rax
  rorxq $0, %r11, %r11
  andl $3, %eax
  andl $3, %r11d
  leaq (%rax,%r11,4), %rax
  rorxq $3, %rax, %r11
  andl $1, %r11d
  decq %r11
  xorq %r11, %rax
  andl $7, %eax
  imulq $512, %rax, %rax
  shlq $63, %r11
  movq %r11, 9696(%rbx)
  movzbl (,%rsi,1), %ecx
  movzbl 6(,%rsi,1), %r11d
  rorxq $2, %rcx, %rcx
  rorxq $2, %r11, %r11
  andl $3, %ecx
  andl $3, %r11d
  leaq (%rcx,%r11,4), %rcx
  rorxq $3, %rcx, %r11
  andl $1, %r11d
  decq %r11
  xorq %r11, %rcx
  andl $7, %ecx
  imulq $512, %rcx, %rcx
  shlq $63, %r11
  movq %r11, 9704(%rbx)
  movzbl (,%rsi,1), %r8d
  movzbl 6(,%rsi,1), %r11d
  rorxq $4, %r8, %r8
  rorxq $4, %r11, %r11
  andl $3, %r8d
  andl $3, %r11d
  leaq (%r8,%r11,4), %r8
  rorxq $3, %r8, %r11
  andl $1, %r11d
  decq %r11
  xorq %r11, %r8
  andl $7, %r8d
  imulq $512, %r8, %r8
  shlq $63, %r11
  movq %r11, 9712(%rbx)
  movzbl (,%rsi,1), %r9d
  movzbl 6(,%rsi,1), %r11d
  rorxq $6, %r9, %r9
  rorxq $6, %r11, %r11
  andl $3, %r9d
  andl $3, %r11d
  leaq (%r9,%r11,4), %r9
  rorxq $3, %r9, %r11
  andl $1, %r11d
  decq %r11
  xorq %r11, %r9
  andl $7, %r9d
  imulq $512, %r9, %r9
  shlq $63, %r11
  movq %r11, 9720(%rbx)
  vmovupd 9696(%rbx), %ymm2
  vmovsd (%rdx,%rax,1), %xmm0
  vmovhpd (%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd (%rdx,%r8,1), %xmm1
  vmovhpd (%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vmovupd %ymm0, 0(%rdi)
  vmovsd 32(%rdx,%rax,1), %xmm0
  vmovhpd 32(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 32(%rdx,%r8,1), %xmm1
  vmovhpd 32(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vmovupd %ymm0, 32(%rdi)
  vmovsd 64(%rdx,%rax,1), %xmm0
  vmovhpd 64(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 64(%rdx,%r8,1), %xmm1
  vmovhpd 64(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vmovupd %ymm0, 64(%rdi)
  vmovsd 96(%rdx,%rax,1), %xmm0
  vmovhpd 96(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 96(%rdx,%r8,1), %xmm1
  vmovhpd 96(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vmovupd %ymm0, 96(%rdi)
  vmovsd 128(%rdx,%rax,1), %xmm0
  vmovhpd 128(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 128(%rdx,%r8,1), %xmm1
  vmovhpd 128(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vmovupd %ymm0, 128(%rdi)
  vmovsd 160(%rdx,%rax,1), %xmm0
  vmovhpd 160(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 160(%rdx,%r8,1), %xmm1
  vmovhpd 160(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vmovupd %ymm0, 160(%rdi)
  vmovsd 192(%rdx,%rax,1), %xmm0
  vmovhpd 192(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 192(%rdx,%r8,1), %xmm1
  vmovhpd 192(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vmovupd %ymm0, 192(%rdi)
  vmovsd 224(%rdx,%rax,1), %xmm0
  vmovhpd 224(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 224(%rdx,%r8,1), %xmm1
  vmovhpd 224(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vmovupd %ymm0, 224(%rdi)
  vmovsd 256(%rdx,%rax,1), %xmm0
  vmovhpd 256(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 256(%rdx,%r8,1), %xmm1
  vmovhpd 256(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vxorpd %ymm2, %ymm0, %ymm0
  vmovupd %ymm0, 256(%rdi)
  vmovsd 288(%rdx,%rax,1), %xmm0
  vmovhpd 288(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 288(%rdx,%r8,1), %xmm1
  vmovhpd 288(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vxorpd %ymm2, %ymm0, %ymm0
  vmovupd %ymm0, 288(%rdi)
  vmovsd 320(%rdx,%rax,1), %xmm0
  vmovhpd 320(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 320(%rdx,%r8,1), %xmm1
  vmovhpd 320(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vxorpd %ymm2, %ymm0, %ymm0
  vmovupd %ymm0, 320(%rdi)
  vmovsd 352(%rdx,%rax,1), %xmm0
  vmovhpd 352(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 352(%rdx,%r8,1), %xmm1
  vmovhpd 352(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vxorpd %ymm2, %ymm0, %ymm0
  vmovupd %ymm0, 352(%rdi)
  vmovsd 384(%rdx,%rax,1), %xmm0
  vmovhpd 384(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 384(%rdx,%r8,1), %xmm1
  vmovhpd 384(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vxorpd %ymm2, %ymm0, %ymm0
  vmovupd %ymm0, 384(%rdi)
  vmovsd 416(%rdx,%rax,1), %xmm0
  vmovhpd 416(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 416(%rdx,%r8,1), %xmm1
  vmovhpd 416(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vxorpd %ymm2, %ymm0, %ymm0
  vmovupd %ymm0, 416(%rdi)
  vmovsd 448(%rdx,%rax,1), %xmm0
  vmovhpd 448(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 448(%rdx,%r8,1), %xmm1
  vmovhpd 448(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vxorpd %ymm2, %ymm0, %ymm0
  vmovupd %ymm0, 448(%rdi)
  vmovsd 480(%rdx,%rax,1), %xmm0
  vmovhpd 480(%rdx,%rcx,1), %xmm0, %xmm0
  vmovsd 480(%rdx,%r8,1), %xmm1
  vmovhpd 480(%rdx,%r9,1), %xmm1, %xmm1
  vinsertf128 $1, %xmm1, %ymm0, %ymm0
  vxorpd %ymm2, %ymm0, %ymm0
  vmovupd %ymm0, 480(%rdi)
  ret
FASTP_RODATA open_data
  .p2align 6, 0x0
Lu_open384table:
  .quad 0x42a3c5a7b7397c00, 0xc2d042e0ad014c80, 0xc2c6900049712800, 0xc2bea47b7e3e9500, 0xc2d1d297614ae000, 0x42d5bce98721b1c0, 0xc2d2b762211e61c0, 0xc2d23a5f499a2080
  .quad 0xc2cacb9663068d80, 0xc2ba9c9dbf079000, 0xc2b660a658a3c500, 0x42c905d8554b8180, 0xc2d6e7d12daf44c0, 0xc2b936f114f83d00, 0x42d351e77a0e4b80, 0x429dc4453c14c000
  .quad 0xc2d3ca50e7068b40, 0xc2df37266158b1c0, 0xc2dd1f774e065100, 0x42d9be76d58da680, 0x42d7565700078840, 0xc2dda35765a0a4c0, 0xc2c0fb6046aa4080, 0x42d3629bae8a9340
  .quad 0x42c3f60e5b924f80, 0xc2d78d4e41102440, 0xc2d21d5f341b5c80, 0xc2c4cddfeff95f00, 0x42a410b6c8390e00, 0x42da35a60cd90fc0, 0x42d0b684b5ffd300, 0xc2a0f78de9b40000
  .quad 0xc2d8eeaacc48e8c0, 0x42ded2e343b3b040, 0x42cb8ab59be0cd00, 0x42b278c2e083a700, 0x42d49151657e9580, 0x42dcc575cf18c600, 0x42d4aeb59cde4a40, 0x42db2ef26773b1c0
  .quad 0xc2d0ba162f2807c0, 0xc2ce7493bd04c280, 0x42cc2f4b00c74780, 0x42ca2fbeb2cb7580, 0xc2c3bc37a6b9ca00, 0x42d544d0faa55d80, 0xc2c481c8ba0b7080, 0xc2d7908945318f40
  .quad 0xc2cc9a0c4ae02280, 0x42dc9121109ea700, 0x42db8930ee228ec0, 0x42a1cc509f654c00, 0xc2c3ce47e1d06b00, 0xc2d4fe2b87603580, 0x42b4c50877cfac00, 0x42c1cb51448d9f80
  .quad 0x42da7166a613ce40, 0xc2ce6a6371b6e300, 0xc2dc237f69d86240, 0xc2ccf93446b77500, 0xc2b8b7e5e6a78b00, 0x42a5d9bcde9cbe00, 0x42c1158861f2e380, 0x42c4028e2d4ad280
  .quad 0xc2a57e2aae8cfe00, 0x42d2ecef28fdbb40, 0xc2dcd97879372940, 0x42bef2894f372600, 0x42b970afdf149000, 0xc2be3896a02ed700, 0x42c6d86864d90a00, 0x42d411f7b729d880
  .quad 0x426d658e5f4a4000, 0xc2d595ea07f6a180, 0xc28c396152c8c800, 0xc2c5d12d91fac400, 0x42d53ccd35e9f480, 0xc2dfa6b4c92440c0, 0xc2ad8fac0ec5b600, 0xc2c323abdb8cd280
  .quad 0xc2dcd5dcb9e395c0, 0xc2c8112a06a41b80, 0x42d6f75c9db1f780, 0x42d61fcc2ce74a80, 0x42c000eeca25e780, 0x42d47ff6b55cc340, 0x42db0f8891b06400, 0x42b6ff090fa7a900
  .quad 0xc2d20ff19f7ddd40, 0x42bd9504d7f71300, 0x42b61c9cd3a4ec00, 0xc2d744c30fe2fac0, 0xc2bc8b3de3f8fe00, 0x42ddb62c13f4f8c0, 0x42dcd7e6405b3bc0, 0xc2c2ea398c463080
  .quad 0x42d8e2f53567dec0, 0x42b565102abbb200, 0xc2c5b8af9ee04600, 0xc2c274a40705e180, 0x42dccc6d8d32ea80, 0x42d9778b9ca39a80, 0x42b0b61d48783400, 0x42d4c346b9557c00
  .quad 0xc2c7b020d63dcb00, 0xc2d06158693364c0, 0x42d7deca35654dc0, 0xc2c2f0481abc6100, 0xc2c1b086affdc700, 0xc2c3163516b41580, 0xc2cfe2eb75893600, 0xc2de3f49c2f4ae00
  .quad 0x42cd756cab79a100, 0xc2d8396f5ee06c00, 0xc2ddd5547864e480, 0x42d8331c5d7f1080, 0xc2df997d41d3ed00, 0xc2dcdeecf6a87f00, 0xc2de3b6861391380, 0x42c64a98fd8bc800
  .quad 0x42d74d7340606600, 0x42beef7b23117000, 0x42d729e248e3e500, 0xc2a2ae4d067ae000, 0x42d98e685d92d780, 0xc2d62072b8e65940, 0x42db2268558ee500, 0xc2c402ee74002280
  .quad 0x42dbbd639315ab40, 0xc2c81f74c09e1800, 0x42a1b1b8c854b600, 0xc2d9acf0f28822c0, 0xc2df7801d4cb0700, 0x42c40a3075bc4f80, 0xc2d3679ac9713f00, 0x42dccec019cdd900
  .quad 0xc2904e359a569400, 0x427b2c83b07a8000, 0x4291144a2e890000, 0x42d24c2b7642b080, 0x42d9c13d0eddbb40, 0x42db8da512111180, 0x42cdd7f929affa80, 0xc2bab6ff8a2ffa00
  .quad 0x42d5770fe155cb80, 0x42c2f6e43991de00, 0xc2df73edd53a1100, 0x42da5007dbeafd00, 0xc2da73d652495ec0, 0x42cb706a4c599f00, 0x42d29c5d4548c380, 0xc2d921925b5fbb40
  .quad 0xc2b0a5cce2f71200, 0xc2aa6bf58b7ba400, 0xc28bf1d2e6361800, 0xc2cc1cf17ed5e100, 0x42d5ab823a73d140, 0x42a242f7bd1cec00, 0x428a5d8fab38b800, 0xc2ae95a1352c2600
  .quad 0xc2c7168e823ebe00, 0x42d3fe4e12fe6600, 0x42ce909d87874900, 0xc2bcebd57cbdd000, 0xc2d0dcdf568aed00, 0x4288039a87f52800, 0xc2be6b3085c6aa00, 0xc2d05bd7cb8e0640
  .quad 0x42c5013ec79a0280, 0xc2c3f452bd3d4a80, 0xc2dfc890bef41fc0, 0x42cfa558aa8bdd00, 0x42d6a3c38bab5f00, 0x42df99b433059900, 0xc2d9d2637f866640, 0x42984b649b885c00
  .quad 0xc2dfa95281a33600, 0xc2cea63f2271e980, 0x42865038119e5800, 0xc2d38c583b720640, 0xc2a81da82a3a3000, 0xc2d0b6078d5752c0, 0x42b5bc9940dbca00, 0x42dbc68f8774ba00
  .quad 0xc2c7ed1fdfd7bc00, 0xc2d1a84be87f5040, 0x42bf27e50c5de200, 0xc2d0bd55ca90a340, 0xc2d7f08d63d31900, 0x428a02539fdd2000, 0xc2c6e28987e5e400, 0xc2dee03744b0b100
  .quad 0x42d9bc5ce5781700, 0xc2d68320abf3f640, 0x42c1a9742d3e3e00, 0x42a061f17559f200, 0xc2c9251d7b622d80, 0xc2d7a51a854d3c80, 0xc2dac5511874b580, 0xc2d966e98128b800
  .quad 0xc2d1a1ee208eb280, 0x42cf2232c4d88e00, 0xc2c1e1739cde6280, 0x42a4edd392128a00, 0x42b7355f15babe00, 0xc2bd45a1f000e000, 0x428ebafefaf53800, 0xc2c51b2b6a50c980
  .quad 0xc2d6ebdd04ece900, 0x42d9ff2acbe9b8c0, 0x42d63d5234e424c0, 0xc2de03810372b5c0, 0x42d5069c1472ed00, 0x42d4193c7dc84e40, 0xc2dc4e2e290e3240, 0xc2ac4967f7a90400
  .quad 0xc2d577d30aec3580, 0x42d1c1f12610d100, 0xc2b7950a20114a00, 0xc2c227256ffc9b00, 0x42cd681169efc480, 0x42de7f70da3170c0, 0xc2d55de23ca6f840, 0xc2cfa6028baff280
  .quad 0x429d38911d493000, 0x42d22a39f6002900, 0x42c34f5cd8f7dd80, 0xc2c82b94d422f300, 0x42bafd15f6206e00, 0xc2d980dfc93fcc80, 0xc27471ad8470c000, 0xc2c95a1bc5e47300
  .quad 0x42b52f6674d62500, 0xc2a1ca17373aac00, 0x42dca78b283a6d00, 0xc2a0261374c69e00, 0x42c4a8b7622c2d80, 0xc2cade5a12ab9d00, 0x42d76b5e36f3b100, 0xc2d45d4fd2f78700
  .quad 0xc29107a9c0442800, 0xc2de88f765d754c0, 0xc2af45b5e6ac9600, 0x42dbc5e948906680, 0x42bce9b179bf3100, 0xc2629f8c3c3c2000, 0xc2dd04ab61907800, 0xc2bd87f5552edc00
  .quad 0x42d54ac4e79e8440, 0xc2a637fa2d753400, 0x42d1b8d7d09e5000, 0xc2d58eb709d38e80, 0xc2c0e72a263fa800, 0x42d70cf5f397dc00, 0x42b14c335db92000, 0xc2c7e7e36f623d00
  .quad 0xc2cdd256a8e44b00, 0xc2cac6ad7b47e280, 0x42d575390c7dca00, 0x42cf4ebeb2ef4880, 0x42df9779fbde1000, 0xc2d963165a4a2bc0, 0x42d05efa5e56c380, 0x42d878ddb9cbfe40
  .quad 0x42b10ef23f5df500, 0x42a0011ca8b6c400, 0x4296941bc47e9400, 0xc2b441c7b4b04800, 0xc2ae826e21272a00, 0xc2d9e28737494000, 0xc2c3b82a8105f080, 0xc2d830c937732980
  .quad 0x42cdc8e28cbe3500, 0x42d6a7c62e33c440, 0xc2d7b3bf2f0188c0, 0x42d0745060697440, 0xc2c48ae626661980, 0xc2b441697810f100, 0xc2d053dd127dfc00, 0x42cf4653bd9f5880
  .quad 0x42961c511ac48400, 0xc2dc4dc7983ea100, 0xc2ca63bae81ad980, 0x42a420ee2547ca00, 0xc2d5ee6fb9e9c000, 0x42b0b4082f905f00, 0xc2a3b2fc99235c00, 0x42c5acedc7eb9f80
  .quad 0xc2dcc2d04d7ccf40, 0xc2c4bb2f5ba48480, 0xc2ab74d47137be00, 0x42d7bf464d3fcdc0, 0xc2d6eb9aa13eaec0, 0x42c77104af7f2200, 0xc2a07eb8a47d5a00, 0x42d52711af5fd840
  .quad 0xc2daeb61d6d7eb40, 0x42da5dc4092287c0, 0xc2ddd021634868c0, 0x42c18dca26e83580, 0x42d59a4972e36300, 0xc2a61706a6121600, 0x42732f86d0494000, 0xc2c1b31a27138f00
  .quad 0x42de9241aee4de00, 0xc2cf6c469265dc00, 0xc2d8f8338b0295c0, 0x42d73c63d1731400, 0xc2d452a7063a98c0, 0x42b4f141fae00600, 0x42c04b3ccce40880, 0xc2ddb0a8fdeb3c40
  .quad 0xc2dbe6db148a14c0, 0xc2c104f1df5a3700, 0xc2d5af5dc0407080, 0x42d42dc370b92580, 0x42b6d4d33eefcd00, 0x42d8caa79b288380, 0xc2d5f14751710700, 0x42d2bfbb739ba900
  .quad 0xc2cbf12f856ad800, 0x42d2e48899028dc0, 0x42a3694615246600, 0x42b2dc557c08df00, 0x42c83a70c3717680, 0x42ac3cf8f609e000, 0x42d5d533ee4a8ec0, 0xc2bda94170542500
  .quad 0xc2a39b6cbcbf0800, 0x42d30ea954e92a00, 0x42c593f4fe21a180, 0x42d0713c4df2d100, 0x427165ca02c7f000, 0xc2bdf0d3b4c47b00, 0x42d086c37c06d200, 0x42b4cf032d204a00
  .quad 0xc2b794ee4b26b800, 0x42d3686712f5e140, 0x42d3f80ab2e35a00, 0xc2d2c54a5e8ee3c0, 0xc2bb3ad0333d6900, 0xc2c5594631263180, 0x42dc4d9c94f98d80, 0xc2dba8f9ded90100
  .quad 0xc2ad07e265a52a00, 0xc2b10074b27d2700, 0x42c83275720f1680, 0x42dd5729a70e3c00, 0xc2cf37dc0cbb6600, 0xc2d1f29516673740, 0xc2dab3df0624b000, 0xc2df79bcde7ab340
  .quad 0x42d82a510a95a580, 0xc2def466e66f3ac0, 0x42d71ae2130887c0, 0xc2cb5d2b8ad17900, 0xc2d09df5e41d3c00, 0x42c4876b58284e80, 0x42c1260b3fce3980, 0x42ab553644365e00
  .quad 0x42d2893958147d00, 0x42cc7ace47c48280, 0x42b23582b5a51000, 0xc2d81afd5a522cc0, 0x42c1bccba744eb00, 0xc2d9527d4b7b6a00, 0xc2dc4e85c17c50c0, 0xc2d3adad5ccd9380
  .quad 0xc2c41257dcb34f80, 0x42dd2fce75924f80, 0x42b969fbf3339400, 0x42d76ad94f82c0c0, 0x42c03187db8d5780, 0xc2d65410fe93a4c0, 0xc2dfc52982a59b40, 0x42dafc6c9c7b2c80
  .quad 0xc2da0b9bfe5550c0, 0xc2dba1276b357d80, 0x42b9ddc1630a5f00, 0x42d6dba86bf46e40, 0xc2aedab52fd67800, 0x42d0318042fc8740, 0xc2c8d07f1c7ff380, 0x42d46fb2c5450fc0
  .quad 0xc2da01ebf91e1e40, 0x42c7842828bc4600, 0xc2d2d2d6d98a5580, 0xc2da0654a54d3380, 0xc2d7c5ff4c0aa940, 0x42b7c8b4806d7800, 0xc2cfb788391c4200, 0xc2d791bf6b3437c0
  .quad 0x4258a74b54260000, 0xc2dc2728d02b83c0, 0xc2b33064a831f200, 0x42b9b8588148af00, 0x42d1936175c46c40, 0xc2caa2b65ded7e00, 0x42da0d7ec500d140, 0x42d03446c33958c0
  .quad 0x42d198370af2d740, 0x42dce44ba5d07280, 0xc2d2fe4fd1891fc0, 0x42d2fe41ea510bc0, 0xc281ac46bb4bb000, 0x42a694c04a1c4600, 0x42dc57ea6757ca00, 0x42d50ba6584264c0
  .quad 0x42c111d0b1766880, 0x42c288482b555e00, 0xc2b50ec77c4af200, 0x42d3006d596a4c40, 0xc2cb726e003a9b00, 0xc2c1516c230cb200, 0x42d5713ab90bfd00, 0x42d046abcc920dc0
  .quad 0xc2bd91bfca2b5500, 0x42d014aa275b89c0, 0x42d4e92f7b558f40, 0x42ccb62ef2d6fc00, 0x42d9f38051faac80, 0x42df1bb5dc0342c0, 0x42b4287f4f47ec00, 0x42cd5eb777c3e980
  .quad 0xc2b68636936e0100, 0xc2ce39d2abc8c380, 0xc2c7355df81a1780, 0xc2db950865cd9cc0, 0x42cbfe5dde6a1b00, 0x42ccc26ca5559c00, 0xc2dd446389db8cc0, 0x42bf16c6e4d06e00
  .quad 0xc2cfae961b663b80, 0xc2de8d5016092e40, 0x42d1a4bc445a6b80, 0x42d66af9ba42cec0, 0xc2d672e3debd5940, 0xc2db8d1807887c40, 0x42c9d7d8d3eadb00, 0x42b739d3a728ca00
  .quad 0x42dcf7f9b3e3ba80, 0xc2dfe478ba3335c0, 0x42d186c18c425d40, 0xc2a3c6c8cd352600, 0xc2c90adb056bc700, 0xc2d2f35b6a8f8500, 0x42c8120390760380, 0x42d6f9f23867ac80
  .quad 0xc2daa7f9cd6cf9c0, 0x42d1263549a40400, 0x42d847dd035ac540, 0xc2c8cfcec886b980, 0x42cc2af1c73d1680, 0x42c09417ed27d500, 0xc2d148f3a0791300, 0x42b610780b975a00
  .quad 0x42ddf620f42620c0, 0x42da723187a006c0, 0xc2bf3d197eed8d00, 0xc2cfe86c61ed2c00, 0x42c38d8ed48cc280, 0x42b1afc42c3cf600, 0xc2d84a5f1c0a1fc0, 0xc2bf25324147f100
  .quad 0x42d0cc165105a780, 0xc2a509161ebfb400, 0xc2de4f18333c3980, 0xc2c04db252b13f80, 0x42d270eae9656d40, 0xc2da4f9cbeb1f500, 0xc2d293f6164fa0c0, 0x42d7d4dbac63a700
  .quad 0x42db52ef8082da40, 0xc2ab00ba670bbe00, 0x42dcc8e031296040, 0xc2b840ae107d8f00, 0xc2d98eb266feb900, 0xc2c1fe9485d0fe00, 0xc2dacf5bc980f900, 0xc2b28fc9b23bc800
  .quad 0x42b9a3bf63325000, 0x42da50e8212ff040, 0x42df731042165380, 0xc2d0cea1aeae0bc0, 0x42d1c8ad49045380, 0xc2de510b511fb7c0, 0x42b5a81c887e3a00, 0xc2c37e43fb47cb00
  .quad 0xc2dd988d8b6e8100, 0xc2cf499accb92a80, 0x42d9f75c3fb3bfc0, 0xc2db8a15d245b4c0, 0xc2dd3bd3f04a5e40, 0xc2de8970871ccf40, 0x42a5ca908ccc3200, 0x42dd603f4ba5d780
  .quad 0xc2b9a515d1730c00, 0xc2c534b9c6ad4900, 0x42cc5301247e9680, 0xc2ce32db5bf1d300, 0x42bcaebd9a151d00, 0xc2c06cfa50b85580, 0xc2be01af6765b600, 0x42d4e5f103ce3ac0
  .quad 0xc2b1f6cb90521100, 0x42dc267465869ec0, 0xc2c2647a7fe17080, 0x42d99045e5828100, 0x42ce5c085c87bb00, 0x42bb2c676cddd800, 0xc2d66e2011375d00, 0x42c3643000ba0780
  .quad 0x42db38da0af47780, 0xc2d60db4e381a680, 0x42dad0d8a8a48580, 0xc2d70c41de87a280, 0x42d2c8f912a47440, 0xc2cf9bd4a0cf4a00, 0xc2ddfc8459484140, 0xc2ca80c3cd12db00
  .quad 0x4275d76bbdad2000, 0x42dd3b6e4957e780, 0xc2d1754551c7ac40, 0x42d4358662f91f00, 0xc2d40e69c5e82040, 0x42be8b22d8957900, 0x42ae2f97e6702600, 0xc2c9bbdca6234300
  .quad 0xc28637ab4c98d000, 0x42cd92db6de6ef00, 0x42dfe591553edf80, 0xc2b955b28ad34900, 0x42c1d1322efb5180, 0xc29ebf90e0a4d000, 0xc2dab0a1cd582580, 0xc29aad0849cf7400
  .quad 0xc2d5b7ef69ef5900, 0xc2d18766b34b3e00, 0xc2a09c2a427b5000, 0x42838a36909e4800, 0x42ba51170dc99400, 0xc2d9bc95b09c7d00, 0xc2d3cebed123d140, 0xc2dfea3e3775be00
  .quad 0x42c918385af0dc00, 0x42de7fab39d75100, 0x42c42c6309540d80, 0x42cb5ae5d0076280, 0xc2d951f1e2567100, 0x42d07062dee05fc0, 0x42ad0d47a06f6400, 0x42c6a6414120f680
  .quad 0xc2973a3624049c00, 0x42a4a668376ea800, 0xc2df9dada1cb7a80, 0x42d9103c6411a480, 0x42d05ea00f3e1080, 0xc2d3b8a50751e500, 0x42c6fa31af2ebf80, 0x42dd5f37c97dcc00
  .quad 0x42bc31efcaffb100, 0xc2d69a04ded0ea00, 0x42a53bc886e0fc00, 0xc2d736a8e27f5000, 0x42dbac39c10c9c40, 0xc2c83013c7457400, 0x42ddc9e63d63f940, 0x42a829d762b48200
  .quad 0xc2d96a3bc780b380, 0xc2c5c600f3426e80, 0xc2dfcad9a2248b00, 0x42c6cb7bb7586d00, 0xc2c4db167d983c80, 0x42d35809e4940e80, 0xc2cd000e4668d000, 0x42a43ae07a9d8800
  .quad 0xc27796d9b5dc1000, 0x42c9855ca7c72a80, 0xc2b9fd0d0754c100, 0xc2bbb43b93d02000, 0xc2de524e24019c00, 0x42c8fb2501846600, 0x42d14d17fdaadb40, 0xc2c020eea1cc2980
  .quad 0x42b88358faba5200, 0x42de564824c86300, 0xc2ca5d8c95c51900, 0x42deb64b4b70f740, 0xc2d1abc067df4500, 0xc2c6ef7083be9c80, 0xc2c63dd6bf19d980, 0x42df6a32c3d58640
  .quad 0x42dec1544d195440, 0xc2abddddf1b90800, 0xc2a99a6859049400, 0x42d47127bc2d8c00, 0x42a387ff5ea30800, 0xc2deb3cdc58cc640, 0x42df6124ba20bf00, 0xc2cc8361fc476700
  .quad 0xc2d05c5994209140, 0xc2d4146b0e2d7a80, 0x42ae933478d3d400, 0x42cf0d330de15680, 0xc2d0a36735344140, 0xc2db7b470c085680, 0xc2c128d508594c80, 0xc2d3ee5d9c619f40
  .quad 0xc2cfca371b808000, 0x42ca93ef78d95880, 0xc2c10cc51e904500, 0xc2d884c144632500, 0xc2c3842fe1433300, 0x42d6460d704fe940, 0xc2c900dc1f2f1700, 0x42c4ad31d9da0800
  .quad 0xc2d733ae1be54600, 0x42c2fba824fd4600, 0x42dd9dd0ccce47c0, 0x42d0fb83014c76c0, 0xc2badba12f633500, 0xc2d471d02632dbc0, 0xc2d366c4308e45c0, 0xc2b1d9f864d2a700
  .quad 0x42d04aeb8ca96b40, 0x42a749f92891a600, 0xc276e50a5796b000, 0xc2b2c8f3a68ec400, 0x42cfc46139f8cb00, 0x429129dedb1ef400, 0xc2c01dac4144ce00, 0x42a688dd26bd4200
  .quad 0x42c200a3b753ef00, 0xc2daaf9082e5c480, 0xc2a69e14053d1400, 0xc2dadeef59186f00, 0x42d7b23d35940180, 0xc2d941eb29ecde00, 0x4279ae8a1d201000, 0xc2d05d4894d8a000
  .quad 0x42d78378699b0f40, 0xc2d74eb4f6a10c80, 0xc2d13c72ce56a280, 0x42ce8c270d040100, 0xc2d733130472e6c0, 0x42b31538c1dc6f00, 0xc2b5b31fbdaf3400, 0x42bec0a1ead32100
  .quad 0x42c7deb6c33de680, 0x42c350503853ce00, 0x42bf95fdd844e200, 0xc2c7fcca50f84c00, 0xc2d3b81b3e1ec4c0, 0x42b1ecb6925b4d00, 0x42b361faf18a6e00, 0x42c9b6ab6f41e480
  .quad 0x42b209c62c276600, 0xc2b9af614b074100, 0x429495f4d0f85000, 0xc2df49f404cc58c0, 0x42da44bc8ceaf280, 0x42c55ab3c5025480, 0xc2ddb8ecc037bec0, 0xc2c901f50565ac00
  .quad 0x42daa366f5c7e940, 0x42c3d3df8b81ee80, 0xc2d2dac7afe56440, 0x42d7aa520b8caf80, 0x42d44fad9c083e00, 0x42aa399cdd019600, 0x42de5446aa5aabc0, 0xc2d3befe5b7bc2c0
  .quad 0x42d19acdfcb19b00, 0xc2b274131c3eb000, 0xc2d550457e5e2580, 0x42d26cabfe0d8740, 0x42c44b8a6943d500, 0xc2c746cae768d980, 0xc2dc8d9d72208e80, 0x42ba6a2c458ce800
  .quad 0xc2ddb94d39dfd040, 0xc2d74f1d38005580, 0x42c035d27777aa00, 0xc2c05a0b0f8cb900, 0x42da69f0ff11ab00, 0xc2da5ee15c42b480, 0xc2d2f6d24146af00, 0xc2af9c8f118b0800
  .quad 0x42deaa529b95a580, 0xc2be31c97fbc2500, 0x42db39c9bb7f77c0, 0x42c4a714dbdcc880, 0x42d7f4e926dce340, 0xc2cc9fe193be6800, 0xc2d2b6edd0c2f7c0, 0x42c70a3b164e8380
  .quad 0x42bc4b4461675200, 0x42b6614963eb3900, 0x42a0e8cc62a1e800, 0xc2846fc7fa4f8000, 0xc2be13902e4d3a00, 0x42b92f3c0719ef00, 0xc2c7401e4e494d80, 0x421aea5c90cc0000
  .quad 0x42b5085cc2b4f100, 0x42b1cc8d65b69c00, 0x42d4694a290e2ec0, 0x42d68c55824fee00, 0x42c3651a6bbbcd80, 0xc2c26b784fd5e080, 0x42de66d8f52781c0, 0xc2d1951129b6de40
  .quad 0xc2d56835746537c0, 0xc2d8cfffd800d640, 0x42ce06e0d8bba900, 0xc2dd159ffe94e840, 0x42d911ba8f196c80, 0x42d3307219c49d80, 0x42d529b5ba031440, 0xc2ad0a53a9289c00
  .quad 0xc2d048391f1e2500, 0x42bb15abf7ddf800, 0xc2d132fe2ccd6980, 0x42d8928928ab5180, 0x4293bdef6bb23c00, 0xc2d1808bb9df0780, 0x42b8d5011ee94100, 0xc2dd801dd8be3840
  .quad 0xc2cfc7246f729080, 0xc2d5bd18dd74b900, 0xc2d2d694243c9840, 0x42dab5545b3f1300, 0xc2c6c96c0b852d00, 0xc2d1e80a576b8600, 0x42c08b87a231e780, 0x42c43d62575c3380
  .quad 0xc2dd001c81307d80, 0xc2df855a1d8fc180, 0x42da9e97ea013680, 0x42dc8499222a2cc0, 0xc2daefdb1dd371c0, 0x42c3aaac58f13300, 0x42a0cb73e4cc5a00, 0x429f22448609dc00
  .quad 0xc2dce7fa1c279ac0, 0x42dc96bff4775240, 0x42c197de2406bf00, 0xc2c04a6807a36600, 0x42daaa8d736251c0, 0x42be58ebdbaccc00, 0x42d1f23bd5251b80, 0xc2dc8adb26298b80
  .quad 0xc2cfbd370044ab80, 0x42c848f57c246880, 0x42d5623b9559ad40, 0xc2db868135642e00, 0x429c7c6d32062400, 0xc2cbec1a7ea5d100, 0xc2c02d8c7bf2e380, 0xc2d5b37c9e983540
  .quad 0x42dc6071bf8fe4c0, 0xc2b1b8d494bf7200, 0x42dca9c74340a2c0, 0x42d8c39732b3f6c0, 0xc2b1d46628a78b00, 0xc2d54d7536485740, 0x42bdf4f2626a5f00, 0x42d91ac600d8db40
  .quad 0xc2d7d1bb95037200, 0xc2d7c7e79d606bc0, 0x42c5f0ebe867ca00, 0xc2d15df03c8e7640, 0x42c15f2553911100, 0x42d9f2ae3b8fcd80, 0xc2db73eddb3e5000, 0xc2d5a124051287c0
  .quad 0x42deb6c358de7540, 0xc2deac48a2853280, 0x42bc18fa584df500, 0x42d74ff915a71040, 0xc2c7d2a3a666aa80, 0x42ddd1e833e01940, 0xc2d17c9f31490600, 0x42d4016ec8026cc0
  .quad 0xc2b9afbc7618cc00, 0xc2a3704d2c9cae00, 0xc2c207a5051f7700, 0x42d3afbbd087e1c0, 0xc2ad011cac8b3e00, 0x42d99252a5a03b40, 0xc2d3134396934b80, 0xc28c663b1e076800
  .quad 0xc2d9aa5940f58c00, 0xc2df49e0721fe640, 0x42dac187379a0d80, 0x42d3003e99d6d4c0, 0x42d3339ba6fd1ec0, 0xc2a2643b23645000, 0xc2df430220780680, 0x42ce5d86f28a4780
  .quad 0x42bee3bbeba82500, 0xc2d81465bfe701c0, 0x42b52ae0441f5f00, 0xc2d10f1f57a4e440, 0xc2cdb93e656f0100, 0xc2db6e005c26b1c0, 0xc2d43242f3fc9e00, 0xc2b52f406617d900
  .quad 0xc2d726e9dd82d340, 0x42d66bde95abe680, 0x42b886a369babb00, 0x42d59a6964e55e00, 0xc2cb85138335d780, 0x42d2c41f03e32300, 0xc2d7e0f9fdc2f9c0, 0x42c05b601bebeb80
  .quad 0xc2d767b32fbb85c0, 0xc2d92c2b4809be80, 0xc2db3441d2e27dc0, 0xc2d70925cff9d740, 0x42d094475fc88040, 0x42d8866ae19c2440, 0xc292dc0d86e00400, 0xc2dd926c4e1ee200
  .quad 0xc2aeffb45e21fc00, 0xc2d5a65c0c8f4f40, 0x425d99226b784000, 0xc2dbb1495899f8c0, 0xc2dc142cc6b65d80, 0xc2d1ebeda923a0c0, 0x42d672e543a2f700, 0xc2c45ba418390880
  .quad 0x42dac9b0947e1400, 0x42c6bb44c8ace880, 0x42c04fdd84a71000, 0xc2acd9da795d7000, 0x42def2fb8134e700, 0xc2cda91430170f80, 0x42ccc8aad90a3f00, 0xc29559db86853000
  .quad 0x42bc86fa6b66e200, 0x42b8393d15183000, 0xc2d9b7b09546ebc0, 0x42d554fb62c651c0, 0xc2d0ba4651819300, 0xc2c1d92cbb393800, 0x42cfb215a893bc80, 0xc2c6410db45d5480
  .quad 0xc294f0b9f3a02800, 0x42c4157429d37200, 0x42c8ce9d69d6b400, 0xc2df841ba2cc6040, 0xc2d32e9a5608bc80, 0x429f192991279000, 0x42aa67624ef21400, 0x42cf503658f81a00
  .quad 0x42cdb162dc31b180, 0xc2dfa4d88fb08f80, 0x42d26f5ad63f1100, 0x4270bae859db1000, 0xc2c88394c9b1be00, 0x42d76b29745d9ac0, 0xc2af538bef190600, 0x42b173a3a925f500
  .quad 0x42be97d935f99200, 0xc28f953d1a4bf000, 0x42d6d3d37f7a3600, 0xc2da731c38131180, 0x42ba69fe56ef5300, 0x42db97162281a380, 0xc2cd8d30c25c3680, 0xc2822e020bed0000
  .quad 0xc2da7a467c4e5900, 0x42b8b5d9b31e8200, 0xc2c6696404bfe680, 0xc2a48312cd8b0000, 0x42cbe723cc373f00, 0xc2ba5f577ab7f600, 0xc2c69730045a4400, 0xc2c07021c5a97e80
  .quad 0xc2d6b63a44b8e000, 0xc2d974cb7650b580, 0x42ca001d72440b00, 0x42a7326379b49800, 0x42d251f029620340, 0x42d56dbdfc083480, 0x4274efa6a2c63000, 0x42915d8aa83e3c00
  .quad 0xc2d0fca3c0c9c780, 0x42deb3211afc6a00, 0x42d8e3a17ba8bc40, 0xc2da4b02a30c0a00, 0x42cdea88c5f77000, 0x42db9bf6efbadd40, 0xc2d75f9035f544c0, 0xc2c66213488e8180
  .quad 0x42d08fbdc4914780, 0x42d24b24b324df40, 0x42b62d92c2c88d00, 0xc2d2f7b2bd156740, 0xc2b6b0fe5eadf900, 0x42a1bb3bfb2df600, 0x42d34e7104734000, 0xc2d4d0d5c1ea5d00
  .quad 0xc2d0d3331c030940, 0xc2c79038ab5de500, 0x42c9d52df3189780, 0xc2c10fdbf4e67080, 0x42ca9f73c1f39e80, 0x42cc1c1deaafe580, 0x42b810d3f007b900, 0x42d24159cd9b87c0
  .quad 0xc2c93cf04b594880, 0x42d9c8f0f1b6d880, 0xc2b6125382158e00, 0xc2b6df8194f7db00, 0xc2ddd1493a75c180, 0xc2da4df0c5164fc0, 0x42d6abf9b84ac100, 0xc2cfd8648df97b00
  .quad 0xc2da9ea68e9fe880, 0x42d7308fc83116c0, 0x42c87e90f81bf780, 0x42c41ad06191f400, 0x42b4ad10ef3e3f00, 0x42d45e2e2a9370c0, 0xc2d2acf721c6c200, 0x42d39f480ac778c0
  .quad 0x42b85e9c53eacc00, 0xc2dc62184c04c1c0, 0x42d8a3769ae72080, 0x42ccc10b244d7500, 0xc2ceec197ff70500, 0xc2d5dc0731667d40, 0xc2c80612d9302c00, 0x42d4cd053bda7900
  .quad 0xc2de8b5d711d2d00, 0x42cf2ae4e514c100, 0x42d8e5d41f351ec0, 0x42d5bb87076ae0c0, 0x42dbdc600fbda200, 0x42b315d0298d1400, 0x42d8416363bd3200, 0xc2b1e11c0136e000
  .quad 0xc2afaef97e513400, 0x42c891fa82079580, 0x42bed05bd03e5800, 0xc2d96d69a60a3140, 0x42bb32c4fc443a00, 0x42d365d09f4f23c0, 0xc2c583aeb7ade580, 0xc2c706fdc5257880
  .quad 0x42c0f5093122bf80, 0xc2d058c23689a800, 0xc2d152fed6e9c380, 0x42921b4b55e9bc00, 0x42d32a93a7a892c0, 0xc2d03890bf681840, 0xc2d34bcbae783ac0, 0x42a079e8f5dd5c00
  .quad 0x42de831de222fcc0, 0xc2ddfae95cd21cc0, 0x42def3ecb4ad7840, 0xc2dfa711d5a2ec00, 0x4297278b09a5c000, 0x42d137f38a899a40, 0x42dfd6eae3aeab40, 0x42dee9914673cbc0
  .quad 0xc2a4588496a33000, 0xc2d604c255dd8680, 0xc2d544b3e150bb00, 0x42c0f1205ebf0280, 0xc2cb350af96c4a00, 0xc2ba38facf918c00, 0xc2a7d596ee304000, 0xc2c64f66742eab00
  .quad 0x42c4c9ad3f7cfb00, 0x42c7cb3595a52a00, 0x42df5081a11dac40, 0x42d2b89b26995180, 0xc2d4172a118b3100, 0x42db0539dbc72100, 0xc29803fa82543c00, 0xc2d75461c3371dc0
  .quad 0x42bf887b82b35c00, 0x42d6c9aff216be80, 0xc2b5683d631ed200, 0xc2de96c24d4b8580, 0x42d5b3eaa23f6800, 0x4279b0c7ac3f7000, 0xc2c2b833a2740700, 0xc28ac898a4163000
  .quad 0xc2d37b11161b02c0, 0xc2a4869e502f6200, 0x42d9a67d6601cd40, 0x42b36b72956ffe00, 0x42d0537b7f4f4380, 0xc29fdc0e086e6c00, 0x42b18eca66b24a00, 0xc2c9d2895ddf5c80
  .quad 0xc2d1318875144e00, 0xc2b9402b33a8e900, 0xc2c22d6001460980, 0xc2d76fb45549e540, 0xc2b50983e03bbb00, 0xc2d69647fe701580, 0xc2dfffe1fdfb2ac0, 0x42a98a52acd4c200
  .quad 0xc2cf0c8fe0d18900, 0xc2d32e72d5a316c0, 0xc2ddd7575bdf6040, 0xc2d3644dd8318040, 0x42c34b2d143eaa00, 0x42b49c4fc68dac00, 0x42b68d2b627b5d00, 0x42d8ed29fffc3740
  .quad 0xc2d7e25262a40600, 0x42cae87903c9a400, 0x42d5eb39b62c77c0, 0xc2aa4973d0e10a00, 0x42d434e6ff095980, 0xc2bbd5a4c77a1f00, 0x42cc90ddb04cf800, 0xc2cc6959e21f2e80
  .quad 0xc2d01b8579d64240, 0x42ab45a8c902fa00, 0x42d65cf058f73380, 0xc2d7d1b726cd75c0, 0xc2d14aad6d826e40, 0x42ca6c08d631c400, 0x42d28160139e3100, 0xc2db71c1a1877d80
  .quad 0x42c3a60f819d9480, 0x42d6541e0cc5cbc0, 0xc2dfc2d00cae8580, 0x42b00d176caba800, 0x42d7b79334b2ce80, 0x42b40ae26e116000, 0x42dba4695f44a880, 0xc2d7562938e7e800
  .quad 0xc2d14e6ae0a993c0, 0x42c192a062b58300, 0x42c916a08ab69c80, 0x42b217c843752d00, 0xc2df86a84b605c40, 0xc2c61606006bfa00, 0xc2da6d91ff2f5440, 0xc2bf286c69186800
  .quad 0x42c96eda088b9b00, 0x42dca0bcfc150ec0, 0xc2d9033fc1f85740, 0xc2d887143c12c900, 0xc2ce4e9266e45780, 0x42970f06c56a6800, 0x42c3a90a55453600, 0xc2d9c5776f811cc0
  .quad 0xc2cf38fb6a291b80, 0xc2b79ca839285300, 0xc2d16b04df4ca2c0, 0xc2c3a1b271add700, 0xc2b8cf54839e8b00, 0x42a110b749928c00, 0x42ddfc3337032780, 0xc2c2eb9029ab5800
  .quad 0x42d248b8f1dfc6c0, 0xc2bfed913814e100, 0xc2d9d248b4eb9bc0, 0x42dd1330b6284340, 0x4276b6ce60094000, 0x42daac1633dff200, 0xc2db927b72f03a00, 0xc2dde2921fe73b40
  .quad 0x42a53f28ba279c00, 0xc2b63e8ef3413e00, 0x42c113abb05dd380, 0x42d0bf87b5af8e00, 0xc2d8b391fe14a4c0, 0xc2d76a04ea646bc0, 0xc2d2e13fbb1a4900, 0x42b53769ba323400
  .quad 0x42c67ad52dca8c00, 0xc2b9fdf4972cc100, 0x42d0d43371897f40, 0xc2dd58eb61b3f700, 0x42d014f36481cc40, 0xc2bbfb8fe247a100, 0x42dc8f53c1eeeb80, 0x42c12b410248d000
  .quad 0x42797fa80bc14000, 0x42bca352ef308e00, 0xc2df52ccf0abe0c0, 0xc2b965570e3f0000, 0xc2c2aa6e01004400, 0xc2c9c42602950800, 0x42bb2649a270a000, 0xc2d6276b0fb8e180
  .quad 0x429be319d64fdc00, 0x42d9833a4c2e1280, 0x42caeddc83f09a00, 0x42b4df578c276600, 0x42d7f690a53ea640, 0x42dd1c7bd25e02c0, 0x42dbc3b717602580, 0xc2dc56f1443f5080
  .quad 0xc2ba1038b5ce0c00, 0xc2c72f0b032e1980, 0x42db6240b61a40c0, 0x42d5262f4b7061c0, 0x42bdd07d004e7e00, 0x42c9f243393fcb00, 0xc2c7c871ac834400, 0xc2d369982b9cd380
  .quad 0xc2c3db5b2e613780, 0x429c808ca1956c00, 0x42a3cafc15d37800, 0xc2dd45e294881140, 0xc2de5eca03ff7740, 0xc2c6db1cb6bc0a80, 0x42d5acfa8ddb1680, 0x42d2b4f6ed897a00
  .quad 0x42c2615d913d1f80, 0x42ce5be1996d1b00, 0x42dfaee419d663c0, 0xc2d211f5b3fe6d80, 0xc2c23bf003f69500, 0x429712b4f2b5b800, 0xc2d99cd75ba3f340, 0x42928bbc73d6a800
  .quad 0x42aa092707c3d800, 0x42d19238a237cb80, 0xc2d11d8d792b4200, 0x42bdb95e1d56b500, 0xc2d47cde0865d940, 0x42cd031f86fe1980, 0x42c5eb8c27b03000, 0x42d0da9860ca5c80
  .quad 0xc2d504506890fdc0, 0x42db193f22e19740, 0x42d510b7d5246780, 0x42d60948a8342ec0, 0xc2da02ef6630b600, 0x42c7cdaf6f8ab300, 0xc2d5295b8a609600, 0x42d0cf1267c0c040
  .quad 0xc2d195a4bce7fdc0, 0xc2c20686368f8080, 0x42daf7d1d59c22c0, 0x42a33e4882c00800, 0x42c4a736c35a4300, 0x42c7308740c07380, 0xc2d0b8cb264b4a80, 0xc2ad480991247600
  .quad 0x42deb094b00c7800, 0x42de985bd74c5180, 0xc2dbf5f1df603480, 0x42df580ba591ba00, 0x42c8c291179fb680, 0xc2c10b56f5853280, 0xc2cfe1659a8ca680, 0xc2ab8aed5ddfec00
  .quad 0x42dc8bcdfbcfbac0, 0xc2db75d8d7d98700, 0x42db466ebde31b00, 0x42c18135bbd70c00, 0xc2d4e6afc4100200, 0xc2d94ffe96d6aa40, 0xc2d682b140f18940, 0xc2c5adb8e67f7000
  .quad 0x42d652ca57d424c0, 0xc2daed92c84717c0, 0x42ddaf38e87b3780, 0xc2d2fba7ec977a40, 0xc2a3025bdf73d600, 0xc27cb36e241e7000, 0xc27845f5ceb9b000, 0xc2c9e818389ee980
  .quad 0xc2dffc8f47629400, 0xc2c3beca1d5c4d00, 0x42d03306797a0c80, 0xc2d18f8feff7ac80, 0x42d433ccdfaea440, 0xc2dec268ebbedcc0, 0x42d3b957a3f7f000, 0xc2ddb1ba24914540
  .quad 0x42dde8c40441f3c0, 0x42d11afe7df40340, 0xc2a8447411201e00, 0xc2b3ae70fdd63200, 0x42c30106d121f180, 0x42db869fb91ee440, 0x42d1d75111f414c0, 0x42df77f38e4cec80
  .quad 0xc2dfedd8311762c0, 0xc2dffaa9fb53fc80, 0xc2c6a90265da3700, 0x42b987177cc93e00, 0xc2c945ab5a292300, 0xc2dd986af2eb7840, 0x42d546f054772540, 0xc2dd4ea646ee5a40
  .quad 0x42d70aa4252489c0, 0x42dad1c3810794c0, 0xc2b7704db45c6d00, 0xc2d0474c6f00c9c0, 0x42df15d04b241980, 0xc2c40b5bc3ab1000, 0xc2d6b0781ed26cc0, 0xc2b410d17039e000
  .quad 0x4286ef11e661b800, 0xc2ca29cdb6fd7480, 0xc2da79f06e021880, 0x42d3dd598afe60c0, 0xc2bc3ce115920600, 0xc2db467f11a6d240, 0x4296911adb6e9800, 0x42bca02665f22c00
  .quad 0xc2ce8298ff721a80, 0x42c834fcd8783800, 0x42898de7bc199800, 0x42adc2c316dd3e00, 0x42d1e7734fc83b40, 0x42d3c47c16dfc880, 0xc2c251e758167480, 0x42c6393f2bfc8880
  .quad 0xc2dc6d00ce90e700, 0xc2d982d88b775100, 0xc2d83ae632eae800, 0xc2cdacba037ad900, 0xc2a86d08a07a9200, 0x42c6b9afb13c2380, 0xc2ca118ae6862c80, 0xc2d3e0312c9d4ac0
  .quad 0x42db140dc39fcc80, 0x42d23fbb02c41000, 0x42d1259c162ba2c0, 0x42d4d9fdbadfa200, 0xc2da512c5b743680, 0xc2b63001d9db7100, 0xc2d37df9726f9e80, 0x42c54e8e0059ab00
  .quad 0xc2daa2c442c74100, 0xc2bd7c9638f60f00, 0x42c44a8ce7e2b200, 0x42d4ee1f48f99540, 0xc2c1a877004b8300, 0xc2d8de552fff2580, 0x42daf0b07d7c3880, 0x42b8e43fed320d00
  .quad 0xc2ce4e455ac2b480, 0xc2db30c5508ab900, 0xc2de21d46892c3c0, 0x42dd5ccb7ff13980, 0x42d08e2e81f9fb40, 0x42bab50b6fde8000, 0xc2dea86279a5ffc0, 0xc295047778128800
  .quad 0xc2d003ee80a91080, 0x42ca213862ecb600, 0xc2d24190824a5c00, 0xc2d6a8a78a20a600, 0x42d9cda42949f140, 0x42c52569d82c6b00, 0x42d4dbfa6c590d40, 0xc2c0abdf699da680
  .quad 0xc2b8ee4d47cab100, 0xc2d078498fb42ac0, 0x42c531cd55e0a100, 0x428d928220eba000, 0xc2cb96bdbd317e00, 0x42dad83b5066c3c0, 0xc2a1cd051d43fe00, 0xc2d944087effaa00
  .quad 0x42d047e138b124c0, 0xc2d07d683e768040, 0x42d05df038c1e000, 0xc2ae6c637ea63600, 0xc2cdc6e972449e80, 0x42cd6f00fc3d6c00, 0x42d6246b1f619040, 0xc2b7df7c906d3400
  .quad 0x42aec595365fac00, 0xc2d554cb96611d80, 0x42d2672af7805100, 0xc2b6c84287056f00, 0xc2b4a5aa0a811800, 0xc2b4a6ffe6b2ac00, 0xc2cb12ffc4098200, 0xc2b6915b788cea00
  .quad 0x42ad1952b6045a00, 0xc2d09f71dd427040, 0x42de06f99ce34c00, 0xc27b95b2018ac000, 0x42a02dcd2ff33e00, 0x42d285e24c1653c0, 0xc2c48e7c090d4100, 0xc2d6a5a5b279e640
  .quad 0x42ca6f09ae8e6500, 0x42d33f3c0e4d1840, 0xc2da6723591fd4c0, 0xc2c4121e42124a80, 0x42a2363ee1735000, 0xc2b02d0432f24a00, 0x42c9422e74027680, 0xc2cd634b01088280
  .quad 0xc2d4d5cb86540240, 0x42d27839ee8c4180, 0x42d9b35a89ecc0c0, 0x42c42dfa09fea480, 0xc2ddcfda419fc9c0, 0xc28404a162f93000, 0x42d6dd72cf6bae00, 0x42d18bc825c609c0
  .quad 0x42dd2ecde1bec780, 0xc2dd49f1a4f2a8c0, 0xc2c8f0cacea5ec00, 0x42dc6ab287716540, 0x42c3c98e9fcdf780, 0xc2cf7a3cec106380, 0xc2de75e43fa77840, 0x42d80165ce552580
  .quad 0x42b106e3e4194f00, 0xc2c217dec9f52d00, 0x427ecb03fd124000, 0xc2d849d4ebd0aa00, 0x42807bf57b8b8000, 0xc2b5ecde07a76a00, 0x42cd451d6fc4c780, 0x42c83e4a65615a00
  .quad 0x42d9a3dabdaee800, 0xc2df3fc819cc2140, 0xc2d985f60a4c4c40, 0xc2dc6d74ceaeea80, 0xc2d022428e9cd140, 0xc2daa35d2992e540, 0xc2caabac7412b880, 0xc2d2a50739cb2d80
  .quad 0xc2dc64349d1ea780, 0x42d12c224ab1ce40, 0x429efc877bfa5c00, 0xc2bbea596e97cf00, 0x42d887397a8732c0, 0x42d7b4756d1dd4c0, 0x4299af37d195f000, 0xc2b8e9d0244dce00
  .quad 0x42ae75a7a3f9f600, 0x42ca46b47c9ef580, 0x42ce2852faf22e80, 0xc2c7c26846426f00, 0xc2cd1c11ded0f780, 0xc2c7d0b65a2a6e00, 0xc2de8fdc07d8ca00, 0xc2adb783e54d4200
  .quad 0x42b7586ab4b99800, 0xc2dfa2b46f158c40, 0x42cb4f7b8e214980, 0x42dcccd85bcc7100, 0xc2c5eae027358f00, 0x42b74f30a6244e00, 0x42daa5e05479cf40, 0xc2c08dd691602980
  .quad 0x42c91d105a289680, 0x42bd6540f245ab00, 0x42cc5e5cd6804700, 0x42dc495bf01ede80, 0xc2d45bab0f29e680, 0xc2b855c6c640f500, 0x42c50133e040a700, 0xc2bacaf630e14e00
  .quad 0x42dd3a54f8a3fdc0, 0x42c5fe3794eb9b80, 0x42dbf3fa7f17c680, 0xc2b1696309a86800, 0xc2a3b000402f4a00, 0xc2d892c23c0484c0, 0xc2b8569d0943b700, 0xc2c59f5e19058180
  .quad 0x42d4820472915480, 0xc27ede57fdd68000, 0x429e06ffabbfb000, 0xc2d9e7738cdb41c0, 0xc29d398604bfdc00, 0x42d28317724b2200, 0xc2caebda59d74d00, 0x42d99b847d70d980
  .quad 0xc2dcd3544e982640, 0xc2ded962b9b83440, 0xc2dfa6501c16e340, 0xc2c824e0ebfd9000, 0xc2d3ca174ecec600, 0x42c83481d1313580, 0xc2c1cc9274c64a00, 0xc2d4cbe75f25f940
  .quad 0x42d0ebb787e0f640, 0xc2c504557ef5f280, 0x42d1c58781d854c0, 0x42dfeb5c1f5d0bc0, 0xc2c68551375bf200, 0xc2bc317d7a6d2300, 0xc2df9ed865289a40, 0xc2de59cb60210cc0
  .quad 0xc2dccc9e131396c0, 0x42c5c74daa5f5300, 0xc2745a9a5e07d000, 0x42c61ab92f76c280, 0xc2c5840e66193680, 0x42c3a2cd7ebf9c80, 0x42d2cb5a0f046280, 0x42c698e37eb68c00
  .quad 0x4290b9f25264d400, 0x42c76962d0f0af00, 0x42dc45511ddf4b40, 0x42c6eab83dc87500, 0x42c613243d109200, 0xc2ba8ea7ad85cc00, 0xc2d1179a71d3e5c0, 0x42b923941d6f7200
  .quad 0x42db938d821e7f00, 0xc2da2cf5949b3c80, 0xc287410fca7c3800, 0x42dce7972e28bc80, 0xc2d001539a20d380, 0x42ac2cfb2df70800, 0xc26ff99c6803a000, 0xc2b44c05b00a7c00
  .quad 0x42bd5834df016900, 0x42b41919122a0c00, 0x425a5f2a9d188000, 0x42deb24667ca5440, 0x42c84f61aedd8f00, 0x42d4899331377c40, 0x42d99103ee385b80, 0xc2be65d04a841500
  .quad 0x42c100b557231100, 0x42d33512c849fc40, 0xc2977c8dba690800, 0x42ad865013f3c000, 0x42c7948c0d8d5500, 0xc2d803dca7cd22c0, 0xc2d435d2ba794d00, 0x42decc30ed698080
  .quad 0x42d41730017a6fc0, 0xc2d42fde887ae0c0, 0xc2cc3a611f0e6400, 0xc2cf577bb5026300, 0xc2db0d9e24e402c0, 0x42c512d26995fc00, 0xc2d58ecdd1ce01c0, 0x42deb94f06b779c0
  .quad 0x42bed3eef95eb900, 0x42db75468894e400, 0x42d31650ffe16b80, 0x42d84fe7df03bf40, 0x42be1574b9223e00, 0x42c638c8b4394a00, 0xc2d1ecf19ef55700, 0xc2d4eec6a6411b80
  .quad 0x42d81e1c6fdf4100, 0x42dca6910ba43040, 0x42d0c4545e411140, 0x42d98c7bb2457080, 0x42c2790a68dd3200, 0x42a46cb7de04f800, 0xc2dc196e6cf8d780, 0xc2c408b00539ed80
  .quad 0x42b265671d672300, 0xc2d0bda290067940, 0x42b80f53c5044e00, 0x42d8df4ba37c4880, 0x42b7512a55bbfc00, 0x427f942d9f818000, 0xc2d66604033b7b80, 0x42af1a7e4d170a00
  .quad 0x42d827491bb81a80, 0xc2d2aca074d0a480, 0x42d075b43924f8c0, 0x42d6f12a66a3cc80, 0x42df33064bb5b300, 0x42c94d0302a0ab00, 0xc2c82565af180800, 0xc2b31ea685a69a00
  .quad 0xc2cbf1220e6dcf80, 0xc2d3f8dd77d0fec0, 0xc2a739136fb41800, 0xc2dc8f3f8d5f0a40, 0x42db6516a1a3c780, 0xc2dcc3ce44716640, 0x42da369fa7fddc80, 0x42bb87dd67cbef00
  .quad 0x42c14ea59db6a380, 0xc2d76f08f7570e40, 0x42d450e307ff3340, 0xc2c1b1a615d53880, 0x42cb9ca61c83dc80, 0x42c52021e4b55f80, 0x42cba0dedaedb500, 0x42dc937af20217c0
  .quad 0xc2b61169cf548600, 0x42c8569be3ad9200, 0xc2cad284d212ab80, 0xc2d80b87454c3500, 0xc2d447eff5584e00, 0xc2b2242d74870f00, 0xc2a4c9bea10cda00, 0xc2d10098b228e6c0
  .quad 0xc2c3c3e74a7cb400, 0xc2dcd02594f60200, 0x42d357d8698ff940, 0xc2c8ea8897eb2680, 0x42c86ef4d7ed5c80, 0xc27c3a0f28b03000, 0x42d6e20a0edaff00, 0xc2d61450ee1a3580
  .quad 0x42b5b2d72b5f1400, 0x42dce501714a7f00, 0x42bb38038dee8500, 0xc2c87b98e88d6900, 0xc2da5b6572fcdfc0, 0xc2da6b879105c200, 0x42dd568300e17d80, 0xc2926c6dd27e4800
  .quad 0xc2cc67dc9df8a700, 0xc2c29aa6d1803b00, 0xc298d599b09d3800, 0x42daee413d045880, 0x42c8e1a3a98a8880, 0xc2d78d98b46ea440, 0x42bd70b315fbe800, 0x42cce41db5abdf80
  .quad 0x42da5feab4774f80, 0x425a3874edeac000, 0x42d14a4c9c0d77c0, 0x42b41f5ff186ba00, 0xc2ddb18eef876000, 0x42d0acc583ffd140, 0x428d2dbe4054e000, 0xc2d59ca396ec75c0
  .quad 0x42dd93b238ac0400, 0x42dfd4d017fa8e40, 0xc2df53097bfa2880, 0xc2da4ce39ecf7200, 0xc2d9b4f86f895100, 0xc2d661aa1282ad00, 0xc2b4af2dfd2eb200, 0x42ac1f15d4c57200
  .quad 0xc2d3ffe324166000, 0x42b0c1e7fe3c6c00, 0xc2ce5aa938fdcf80, 0xc2d3db24fcf74bc0, 0xc2b7d55654c74200, 0x42df26160c62ff40, 0xc2d72ababee4d940, 0xc2b3fadb44e96d00
  .quad 0xc2de1d5978b5b180, 0x42410fd964268000, 0x42da3c6a57625000, 0xc2cc8e5948874900, 0x42dbf0d917cba400, 0x42d0b8e7642cf940, 0xc2d58979614374c0, 0x42d3160032872f80
  .quad 0xc2c949ec80a16b80, 0x42b77655ad8e3f00, 0xc2d330ab04611380, 0xc2b054e960f5ef00, 0x42bdc02ad476aa00, 0x42cdcfc155caad00, 0xc2dfbe974e422dc0, 0x42d079876d6fe700
  .quad 0x42c450c01e29a100, 0x42db9cd4f7f6b6c0, 0x42c483d67d28a300, 0xc2cb4acb1770c680, 0x42a96159d5fb8a00, 0x42c92d10f1751280, 0x42ce651f1cc44d00, 0x42d69a475df2cac0
  .quad 0xc2a5d16db7c49800, 0x42c1fe8f359b8380, 0x42d05fb86adf87c0, 0x42d2f9aa0ffe6780, 0x42d9571b73378dc0, 0xc2dfc0133c43f080, 0xc29706eb8a45e000, 0xc2df8fe9c621dec0
  .quad 0xc2d859f887871a00, 0x42939ac86b4b0800, 0x42d176edcd827840, 0xc2d9e2dfd23cb340, 0xc2c5b86fcd479400, 0xc2d63722a6d3bf40, 0x42d691e280a83080, 0x42dd37b5bd160080
  .quad 0xc2d99eb205b97140, 0xc2dfd34e8a82d640, 0x429369c986447800, 0x42ca051b91b45000, 0xc2d009c231927ac0, 0x42cdda3bb5d89c00, 0x42d542ddde4b92c0, 0xc2b1c5a1d6e30000
  .quad 0x42cd93a22189a580, 0xc2d1fb73d9566240, 0x42a1f6ad18a79200, 0x42d15dff8ee6db80, 0xc2dd8ea140cecf40, 0xc2d4f20ffa144940, 0x42cf574b08b86780, 0xc2d3a0af3bda2d00
  .quad 0xc2db2678a21822c0, 0x42c2404c2d047300, 0x42c2f4f49681ac00, 0xc2bada8aa2236800, 0xc2aa9d5f9431a600, 0x4284e413217f7800, 0xc2cdf342b2e55380, 0x42d3fc01e8c86d80
  .quad 0x42dacf2074e2ff80, 0x42dc96f5563b5100, 0xc2950454d616cc00, 0xc2d20c65f63bfa40, 0xc2d037a401374080, 0x42dc25d8879e3f00, 0x42917d017486d000, 0x42c34a78d6b0da00
  .quad 0x4262248a6a476000, 0xc2dfeb5f0c9f3380, 0xc2d263f7b99f2080, 0x42c8913c9c145600, 0xc2d6523ec1f7b6c0, 0x42d455aad706edc0, 0x42dcd24aaf73e1c0, 0xc2df4f484e6b8540
  .quad 0xc2c55d369df39e80, 0x42d7304710988e40, 0xc2cd9f15694b3e00, 0x42c84288ecf82580, 0x42ba0d7e6bd97900, 0xc2d00faf10150b80, 0x42cbc370c1599480, 0xc2da916177882d80
  .quad 0x42d8031285c297c0, 0xc2b67bb2b932e800, 0xc2c37f4963705d80, 0xc2d2ad620a6d9c40, 0xc2dd624d2cbef6c0, 0xc2cddb61b0deb380, 0xc2c30c3534f20080, 0xc2da2575f97cbf00
  .quad 0x42daedb734081c40, 0xc2dc594167f68c00, 0x42b03ce73fc46700, 0xc2d880668ebc2180, 0x42d8ecbed43d8b80, 0x42c7269f5dbcc600, 0x42da496c6559e780, 0xc2d1b4924bbe3380
  .quad 0xc2d7699b79c8dc00, 0xc2c01734b748ba80, 0x42df7de9f2ca1b40, 0xc2ddc4f04d490280, 0xc2b70603b9b8ce00, 0xc2d7b71d41637580, 0x42b46fc47ccc2c00, 0xc2dedeba0c9b05c0
  .quad 0x42d6ff53764497c0, 0x42daa24473c180c0, 0xc2d138d748916e40, 0xc2ddc840e4d25b00, 0x42b1d072a3be1700, 0x42dd1fe7aa776740, 0x42c4ad7ed9622900, 0x42a266cca3a2b400
  .quad 0xc29607b59889cc00, 0x42dabd962c68a8c0, 0x42d9883914a1eb80, 0x42d9661b10323d40, 0xc2c740263f554c00, 0xc2ce6c7cf1968580, 0x42c0c3bb18493900, 0x42cd3b6f9a626f80
  .quad 0x42d38d9c1faee8c0, 0xc2cd664073b64100, 0xc2b41788156a1200, 0xc295fc9868c3c000, 0x42c95da8101f5180, 0xc275fa75df2af000, 0x42b533edb5eb4800, 0x42c169de53815980
  .quad 0xc2dcf7ae7c546180, 0xc2c196ff1cb96500, 0x42cb4657f02fe280, 0x42de7863d5e39d00, 0xc2d35edf9bcba5c0, 0x42b801af53d66b00, 0xc2a38d46f9775000, 0xc2defd6fb261d400
  .quad 0xc2cb3b5360c0bc00, 0x42d4f93b7c575b00, 0xc2a5696378aa7e00, 0xc2df5a840ea617c0, 0xc2d84d94e8eea6c0, 0x42d420bf689e7940, 0x42cf847217490100, 0xc2916c593a425000
  .quad 0x42dc8ffa3bb8d040, 0xc2c3e3ad55ddd380, 0xc290d79a9749e400, 0xc2d32e173c064100, 0x42cf77a647380800, 0xc2dfdb57eaaaafc0, 0x42d1ba8c773bc980, 0x42cf5fb4481c4200
  .quad 0x42cab09900e8b300, 0xc2d216566a6cd940, 0xc2d8de7107955b80, 0xc2da1170b1f4de80, 0xc2d48e2567b16f80, 0x42d25dd9bf9df940, 0x427ccff2feea2000, 0x42bc4e9034619600
  .quad 0x42dc4762b82c1bc0, 0x42b42ae39d6e4d00, 0x42d2a974bf46ce00, 0x42df657ee4f35e40, 0xc2c8e8d0d0f71480, 0x42d0c411792c5f80, 0xc2c062212297a000, 0x42d5735d2d5610c0
  .quad 0xc2ca7508278ef600, 0x42def44f68138740, 0x42a3d55ab88c1600, 0x42c420aafb60c480, 0x42dffd3e911b47c0, 0xc2d23ab64c59e380, 0xc294f19409659000, 0xc2b927ad74839600
  .quad 0x42d0896fce18b180, 0xc2d64c8b0ef6b600, 0xc28baa5b8184a000, 0x42d476e757149940, 0x42d8e3a08913e9c0, 0x42dda3a6b8904600, 0x42c2c8a0d1950f00, 0x42d46582a78c2740
  .quad 0x42d374145ff60cc0, 0xc2c3a5fc02fea080, 0x42d0dfdfcc4a0ac0, 0xc2cb3e40f3596980, 0xc2d3e3f904dbae00, 0xc2d2690ca5cdd7c0, 0x42996ccf1aacfc00, 0xc28f661389d1f000
  .quad 0xc2c60f3784c17800, 0x42a757f511a5f400, 0xc2a5464934bdce00, 0xc2db921fa438f2c0, 0xc2cbd27e603ada80, 0xc2db382c5695d940, 0x42de74060dd68d00, 0x42dd72c4c1b6cbc0
  .quad 0x42d2b1cab4709940, 0xc2c6f45ba4349b80, 0x42d0650cea3edb40, 0xc2d707ab24f6cb00, 0x42dc8294a1de0200, 0xc2b8f887716ff800, 0x42dbddaf78092700, 0x42ba4671d9d26500
  .quad 0xc2d21a69f5978ac0, 0x42d761e829acbd80, 0xc2d2fd3f17edef00, 0x42ceaa5e46fd8f80, 0xc2c14546ea525100, 0xc2d6f92ee73164c0, 0xc2d6228ce1ee4880, 0xc2c836df74951800
  .quad 0xc2b506948c557700, 0xc2dfa44c2105fe80, 0x42a36fdbe4ed8c00, 0xc2c7aa6dd22ed000, 0x42c3ba4cf794bb00, 0x42ca4b4c2f5a4b80, 0x42d1f2b1684d0ec0, 0x429ec3a226b8c000
  .quad 0x42bdfe7aa715a600, 0x42c8417a1a582780, 0xc2b4a03a86579c00, 0x42db53b0af9e4000, 0xc2c5e3d676f19b80, 0xc2dd08a9889571c0, 0x42daf5db197c8dc0, 0xc2dd73054b042b40
  .quad 0xc2d2f5212ca9b280, 0xc2d056ad91c6c600, 0x42bddc6baeae6400, 0x42d3a4ef1d12d0c0, 0xc2af7e13b5453a00, 0xc2972abc330d2800, 0x42df4ce719a6d240, 0xc2da19586124a900
  .quad 0x42d3a9ae30973b00, 0x4265759d85b1a000, 0xc2d61df3a7220300, 0x42abdffbb1a56c00, 0xc25a98979a3c0000, 0xc2d5dd88955b3580, 0xc2d5cba73d66f240, 0x42b7212143a7df00
  .quad 0x42c0597b34803600, 0xc2c8b71621f1b800, 0x42c0829217570b00, 0xc2b2c7f841873200, 0x42bd98ed57745f00, 0x42aae10203e2e200, 0xc2d294f46d1fec80, 0x42c124ff625aef00
  .quad 0x42dcac00a349c700, 0x42a7e5b0bbe01200, 0xc2d87e7869fa7d40, 0x42cac23d7dd81b80, 0x42c5372c17234780, 0xc2dc21d56ae48c00, 0x42c2575b43358e80, 0x42cc090c0dd63680
  .quad 0xc2dc68986fa4df00, 0x42bd77c8054dd000, 0x42d670674ea3e200, 0x42d9f9c41a0c6100, 0xc2d3ccfa53ed6b40, 0x42d0a3779b654340, 0x42df2809ab5b5580, 0xc2ddfa64e3298a00
  .quad 0x42dcf5a5dfc95e80, 0xc2db6471dd4f8a80, 0x42ce450eb2ff5400, 0x42a0b1420e523600, 0xc2aff4e8d56bd000, 0xc2b255fab982b300, 0xc2ba1fe9bca5f800, 0x42c40fd76ebc0600
  .quad 0x42c68f82ebdf1f80, 0xc2ce1a2dd9140480, 0x42ca2dea222be800, 0xc2d960a50f51f180, 0xc2c20787f1c9bd80, 0xc2cc8e05a602cc80, 0x42bf73fb53f37c00, 0xc2b7de1527e12400
  .quad 0x42cfe8bebee4fb00, 0xc2ddf7e247f86d00, 0xc2d833e35aff9000, 0xc2c79bd88528c800, 0x42b0a31fc3edba00, 0x42ab8cec34593800, 0x42d5aeb804cdfc40, 0x42944b6cbde96800
  .quad 0x42de9c2ca93ee9c0, 0x42dcb9c0d6977340, 0x42cfaff4ca4a5d80, 0x42cf32cf2b5d8a00, 0x42b5f6c0eaf94e00, 0x42d8127e467e9a40, 0x42847648442d7000, 0x42d85bfda91defc0
  .quad 0xc2d8e6078c944a40, 0xc2c9ef7f628c7800, 0x42b784382637a000, 0x428f6d17f145b800, 0x4296438307caec00, 0x42b3b7a30d338d00, 0x42d67978dc759ec0, 0xc2c9617100141900
  .quad 0xc2cf3899796efa00, 0xc2b0ea4dafc16900, 0xc2d380f6af5a51c0, 0x42cbdc4e5a4ee600, 0xc2bbad38dda7c000, 0xc2dcc5f91bfdf400, 0xc2d40ed9ffca0380, 0xc2c5d11784f67800
  .quad 0x42d3c4d07eeb2640, 0x42a0dd991af07800, 0xc2d9e95f17ababc0, 0xc2b6e7f9d7d09700, 0x42d73040f5448ac0, 0x42db68d16ea89b40, 0xc2c319bb86131600, 0xc2d8abd55a709140
  .quad 0x42a450b22dc5b600, 0x42a23a5ab857f800, 0xc2b9244eef681000, 0xc2debe8eabaeb380, 0x42d0810720e3dd80, 0x42baf6537e13f800, 0xc2d48b6497da00c0, 0xc2cc74f31fbf0f00
  .quad 0xc2c7ad862e58c900, 0xc2c99bf17c56a880, 0xc2dc4fadab1f1c00, 0x42d47a114819bb00, 0x42d38480c8669640, 0xc2d8a292e4318e40, 0xc2cddd78e4115b00, 0xc2d24fa29f3e4940
  .quad 0x42db2822dcb8fe40, 0x42db2eaeefd35400, 0xc2c0d08dfe10d580, 0xc2dd1f8cac6ba900, 0x42c1d570da246e00, 0xc2d780fe67989f80, 0xc2c9fbc061619a00, 0x42c8accefbdae400
  .quad 0x42c2a5c252f9da00, 0xc2d162c9dc686d00, 0x42a7c4cc0c290e00, 0xc2c8782e2f9d8480, 0xc2de70d724728940, 0xc2df55bb78a79b40, 0x42d7875b1bfbed00, 0x42b3a0f1758d0000
  .quad 0x42d97c76cbbd2180, 0x42d08295381b4940, 0x42defb3b2ca479c0, 0x42d70d7222bce8c0, 0x42b6790683e15800, 0x42defc702fd1b780, 0xc2d1a443eef22880, 0x42bb9465ac46a900
  .quad 0xc2bdee44e439f700, 0x42df3efca679bb00, 0x42b837867ae5f700, 0xc2c1cf025e91a080, 0xc2d5dbee85b0de40, 0xc2dd01aacd7d6500, 0x429896c9f18ad800, 0x42d7b2800a7d52c0
  .quad 0x42db832c50c364c0, 0x42cfd2659528c300, 0xc2d176144ee691c0, 0x42d17afeb3956240, 0x42dd1d88f874ca00, 0xc2acf7ba866dc600, 0x42d69a81a1133480, 0xc2db7a5c0111c740
  .quad 0x42db61cf6cb1a000, 0x427329d59048c000, 0x42d5679adcb91dc0, 0x42d68e42e8776200, 0x42dd5c962c6df100, 0xc2dcf3bba67a9940, 0x42cc0297b9acac80, 0xc2d27f4cb5a5e6c0
  .quad 0x42bcb0677e9ca900, 0x42d0943003972f40, 0xc27eb6f19db19000, 0x42d841ef4d956b80, 0x42dba2dffe47e6c0, 0xc2c72c5a53bed680, 0xc2c8731f1d2c7a00, 0x42dd6b06c7309900
  .quad 0x429abd81b0ff9000, 0xc2d20bce8ac3c300, 0x42c372286a672680, 0xc2b9161fa05e5300, 0xc2a870fbe7882600, 0xc2d03101b7a80d40, 0xc2cfd492edd0e100, 0xc2d96f2abf0eb080
  .quad 0xc2d1cf65fb3b7380, 0x42b03d9bfbc92d00, 0xc2dfc58329d92280, 0x42b5ee8b9ff33f00, 0xc2cb45c94fcbd200, 0xc2daff4a8b414880, 0x42dadc5c53aadf80, 0x42d598c1faeb6880
  .quad 0xc2c811a541755980, 0x42cdf5e111e9ec80, 0xc2cb000730906a80, 0x42d854fc8c07cd40, 0x42cce9604f912680, 0xc2d37b8825936400, 0xc2d66adf3bde4580, 0xc2da8578c1b67d40
  .quad 0xc2da3a5e19d19780, 0x42d0664786d3e1c0, 0xc2dda15ef6e62a00, 0xc2d45f32bfb7c800, 0x42ddbedb7e932ec0, 0xc2cf6601de863900, 0x42b0aba6cf5b3a00, 0xc296264452a88800
  .quad 0xc2d2d1d97c8f8e40, 0x42da207c55645a80, 0xc2b3efd50f0e8a00, 0xc2d8eaa6f8415e80, 0x42da82698f24db00, 0xc2902b6f5513f800, 0x42dd1ce1b534b400, 0xc2ccf5a524cfd480
  .quad 0x42dda0ed011b3700, 0x42d8204ee034de00, 0x42cae26ea418b500, 0x42d954c8370e2f40, 0x42d13f900dbb1400, 0xc2d4afa9d2244f80, 0xc2d9cc0a8aa208c0, 0xc2d3696eea08e100
  .quad 0x42d687a903254780, 0x42d427a770921c00, 0x42d4680ced85ce40, 0x42d505a8be779300, 0x42d35fd4a09a4dc0, 0x42b2e2e367556400, 0xc2b60159de8a3f00, 0xc2d24745c28b07c0
  .quad 0x42dbe01106d24c40, 0xc2c92b34bbfa2c00, 0xc2d490ebf8e45840, 0xc2d2cdcf93e88f80, 0xc2d5a170bf88b600, 0x42d5b1f862c73440, 0xc2c559bebb9d3180, 0x42dadb8406e5e900
  .quad 0xc2b5074e1a2d2400, 0x42b7729f6956a600, 0x428d449fb28ee800, 0xc2bb666da45fb800, 0x42d8a87d71f73240, 0x42bbe902f47a6100, 0x42d29d7475f0fec0, 0x42a9b9b67e111800
  .quad 0xc2c13ea3a0a1cd80, 0x42dd161188ba60c0, 0xc2d632aa302ec580, 0x42c7ba79052a9980, 0x42d7856799213cc0, 0xc2be334b2a773700, 0xc2d52fb1078e1900, 0xc2d9f4e9d0edda40
  .quad 0xc2dbeba268e0b8c0, 0xc2bae27b5217e600, 0xc2d8844244bd1c00, 0x42cb1d217bfc7100, 0xc29c26541b9f8000, 0x42dfbefa0cfaee40, 0x42d33137dddf6e40, 0x42ccd26d816b0800
  .quad 0x42baa1e11a470800, 0x42d47bb0c8671200, 0x42c5f0a98c1d8e80, 0x42de8ccb6e043080, 0xc2db93e216b6bcc0, 0xc2d015ae513f0f40, 0x42849321edc30800, 0x42b13414c05cd600
  .quad 0x42d2ca6c3315ca00, 0xc2b69324750f8d00, 0xc2d4b0d146aafc00, 0x42d5e0375fcaed80, 0xc2be7d632cd25b00, 0x42c01cfb090fcf00, 0x42d10ad62ea53280, 0xc2bd968829286900
  .quad 0xc2d668f0d50e1100, 0xc2bcc516c7bf5600, 0x42d9a95ba8797380, 0xc2d95bf0bdc7c2c0, 0x42d8fa86c4e419c0, 0x42da98a5936e4680, 0xc2d93df9bf788000, 0x42d6af04f51ad900
  .quad 0x429867d39d134c00, 0x42d9b049f6592200, 0x42d5ed1b9af386c0, 0xc2baad57324a1700, 0x42a719eefdf70400, 0x42b77736106c9100, 0x42d810c6e037fb00, 0xc2d08db7f41f0800
  .quad 0x42de67c6979a3680, 0xc2d6360b82674cc0, 0xc2d0e4e7ba9d73c0, 0x42c0cd669469c080, 0xc2c3b2e9c5013180, 0xc2d65b838deab940, 0x42cbc042b0934080, 0x42bcc635b3bdb500
  .quad 0xc2d82483a3d4ca40, 0xc2d689993a1b2500, 0x42afaf96f1452600, 0x4292777a2ff3b000, 0x42d90729956138c0, 0xc2d5400f3c6297c0, 0x42d799401cb01140, 0x42df3821c6189940
  .quad 0x42d1947d57b88e40, 0x42b6358aa1079000, 0xc2d694f0b5e16e80, 0x42d7fc406a5d5780, 0xc2da409ffc2ea980, 0x42d082c241e15dc0, 0x42ca5b93d6c0d480, 0x42b197dbe8acbc00
  .quad 0x42cc4aae848de680, 0x42dabc615b2c2c80, 0x42d2f31a935f58c0, 0xc29af1726efbe400, 0xc2cf0d12b756f000, 0x42bc55f83857cd00, 0x42d0bfe01eda5e80, 0x42db9709a56e3a80
  .quad 0xc2b3aa871021db00, 0xc2d69a75470dc300, 0x42da34f3f31c6280, 0xc27e5e1a2150f000, 0x42d5f9d579332400, 0xc2dbb69fb8d17540, 0xc2c83b39ab153000, 0xc2d2951640579600
  .quad 0x42d1b553f6a5f600, 0x42c17e9082e13800, 0x42d1bb451a92c6c0, 0xc2cfcdee4a184800, 0x42b2d5503dfa5500, 0x42d14de46a75f280, 0xc245fdd5d5950000, 0xc2c1945f8db48a00
  .quad 0xc2bfc1aba0700e00, 0xc2d0c23710f0cac0, 0x42b06abce3e30e00, 0x42b3247ea7bf3900, 0x42dc268dbaebc640, 0x42d59f5c5f4533c0, 0x42da6e0d46c96dc0, 0xc2d0e373eaf60ac0
  .quad 0xc2d0bcc459884a40, 0xc2dc5d6f78ce4b80, 0xc2c9797e4e40b100, 0x42c7ef77c364ff80, 0x42bf3ee96f682e00, 0x42d76cba38202440, 0xc2c76f42bf683300, 0xc2d948e3caeda140
  .quad 0xc2d0b6cd5ed18e80, 0x42c36808484e1d80, 0xc2db964d7717c380, 0xc2d4645541911a80, 0xc2ca87103ce99280, 0x4292beaea3af0c00, 0x42da83d75e1cfe80, 0xc2c3344d9a9e4500
  .quad 0x42be8d30d829e500, 0xc2938320fbc8c000, 0xc2c241b481933580, 0xc2bf40882667ee00, 0x42dc35f1081a08c0, 0xc2bc5f650e793100, 0x42c5dbb68fdca180, 0x42b0fa79a20b3200
  .quad 0xc2bf9771ce762a00, 0xc2ca3ac35d7bce80, 0x42ce26528b5b4180, 0x42ae7dbf5df81a00, 0x42d3093847f88280, 0x42d01699bf607e00, 0xc2d0b9a5a95a0040, 0xc2c14831f91cc180
  .quad 0x42d05c30c99e0dc0, 0x42cee7786edec500, 0xc2c93da18efff780, 0x42cf19e8c9a75000, 0x42b37922ea8a6f00, 0xc2d4bcf8055f9b40, 0x42d4aa78e76e13c0, 0x42b818db56c0e400
  .quad 0xc2cf1a2be63c6b00, 0x42cc754195f0e500, 0x42cdcda66ac70780, 0xc2cf1592114cc280, 0x42d76a3e6cd7b8c0, 0x42cbfd92d663ab00, 0x42d8890286573500, 0x42b18a8f8836e700
  .quad 0xc29cd0eefcc40400, 0xc2d2654955f581c0, 0x42a25243a56ee200, 0x42d50989d4ade2c0, 0x42c3753e9d84be80, 0xc2defd976bae1440, 0xc2d6917173e1bf00, 0xc2d49f9ca628eec0
  .quad 0xc2bba45dc51a6d00, 0x42bb5e01e2ed6900, 0x42c88c5d2d2d0c80, 0x42ac8246e6c2e800, 0x42db73f6b4857d00, 0x42b3b4e0f828ad00, 0x42d135d0eafbe140, 0x42dc69f8a70cbb00
  .quad 0x42d8d2f8f0deb200, 0x42db6ec16e1490c0, 0xc2c250ff2a115b00, 0xc2dab15f80735080, 0x42d575dee269cc40, 0x42d0a34f89bf0140, 0x42de74fec734c8c0, 0x42d9f12df16a8900
  .quad 0x42c19be648b17400, 0xc2ae98474141bc00, 0x42dc6c4e94936f00, 0x42d59ad507cf5300, 0x42c7121b0c267800, 0x42d1bdcbebf10640, 0xc2d80b57a53dad40, 0xc2db6e2abcdb0b00
  .quad 0xc2d5399fda3d6f40, 0xc2c11de66657e400, 0xc2bfbdb61d6ac300, 0xc2a6d1be7b3c2e00, 0xc2db1337fe398480, 0xc2d0e5e5a4b8d180, 0x42a6dc673654ee00, 0xc29f050eb8112800
  .quad 0x42dd827c986ebec0, 0xc2c720313111e000, 0xc2d1617891652bc0, 0x42bc73ed47ba8800, 0x42dc2298ea0f0780, 0x42c505fab5af4f00, 0xc2b8a74211800e00, 0x42d81be548c7b700
  .quad 0xc2b5fa536d190600, 0x42d84d1d1d9e3380, 0x42b2266592986e00, 0x42d08da84a3e5cc0, 0xc2d551216ec3a380, 0xc2d920d3d3172080, 0x42d240cee6f534c0, 0x42c5d1b49ddea980
  .quad 0xc2cea81dde9ba780, 0xc2debccf48b8f180, 0xc2893e0554f12000, 0x42da4bdae3df5dc0, 0xc2cd036a7881f800, 0x42c973dc62db1200, 0x42d3db2217ea4dc0, 0xc2d4a1bef9cf3a40
  .quad 0xc2a293e6b93a5800, 0x42d104029afcf440, 0x42ab6e92566a5600, 0xc2c53c51c4d58480, 0x42b5c6834ba90a00, 0xc2c0e94e5b876700, 0xc2c34d084aff3800, 0x42d1cf80ab594500
  .quad 0xc2d8a9349e192d80, 0x42acc9937db5ba00, 0x42d0d9ea4e968d00, 0x42c88676741a9c80, 0xc2d4b2c2bcae7980, 0xc2dbba971323e400, 0xc2d999021603d8c0, 0xc2d451e095173f00
  .quad 0x42dc308132b2d4c0, 0x42dc019105501e80, 0xc2c953cde15c6600, 0x42d82f409353f2c0, 0x42d0ec2790ee5840, 0x42c39f78ba56be80, 0xc2d05409dd349880, 0x42d314585ac66840
  .quad 0xc2d8805a0c568b80, 0x42d00814de6bd1c0, 0xc2c6210f9dded680, 0xc2dcf101f61e8280, 0xc2ce176386984780, 0xc2c4727eda4e4300, 0x42c3c533a9835b00, 0x42855d1e13c77800
  .quad 0xc2a481729aca9800, 0x42d4bbad23c494c0, 0x42d06b2df2d6ce40, 0x42d2e2f95c54c300, 0xc2d0aa0d8c80fec0, 0xc2df54b004fb4e80, 0xc2cef313d2f74680, 0xc2d0cfb76973a3c0
  .quad 0xc2d4c013faafe7c0, 0x42adf91a2c760200, 0xc293dc476bf05000, 0x42dae69b7df6b8c0, 0xc29fdd065da99400, 0xc2df43a2e19b7900, 0xc2ddfa59ea21c8c0, 0x4282a3a145cd6000
  .quad 0x42dafaf1b3964f80, 0xc2da0d4c70e4df00, 0xc2d0b531bd333880, 0x42dd9319d5f7e300, 0x42afe9bda4371400, 0xc2a81a532bdd3600, 0xc2b8a2c6795b6a00, 0xc2dc6ae7f434ad80
  .quad 0xc2bd3acf4013fe00, 0xc2c1d5c7f6695b00, 0x42dad0d214eed040, 0xc2d62f9a2a700040, 0xc2daf1a86c352940, 0xc27b2cf8ffb22000, 0xc2dfd406d159a500, 0x42bb67d5a1b76e00
  .quad 0x42d1f9c5ffe298c0, 0xc2bcfb618ffbe400, 0xc2dd37b7ac342340, 0xc2c14455a68ef800, 0xc2d0cddef58ad500, 0xc2d95faa43744a80, 0x42879e604f492000, 0x42dcce40367d86c0
  .quad 0x42caaf4400cd0480, 0xc2de144abae15dc0, 0x42d85be526a59c00, 0x42b16dba8ea1cb00, 0x42da6485b0781480, 0xc2dbcb8716c3ae80, 0x42c9713287fd9880, 0xc2de9098a631b2c0
  .quad 0x42d052a510287a00, 0xc2dd3209448a4f40, 0xc2dd72a15aa3e880, 0x42906478bf3ab800, 0xc2cdbbb80740e900, 0xc2de4083eec9fa00, 0xc2b0b518c5a33900, 0x42ad387b45124400
  .quad 0xc2d3314115542340, 0x42cb0c41fddc3180, 0x42bff32587c3e500, 0xc2c9f4bf59195980, 0x42d3ee8775ba9580, 0xc278406671d2a000, 0xc2ca1d94ec251300, 0x42cb4d0644f52180
  .quad 0xc2dc9cee73bf9480, 0x42dd09baa32efb00, 0x42caa8bdeb969000, 0x42bac76517500e00, 0x42d531b39d1d0c40, 0xc2ce9b3e6c3da280, 0x42b0ef74ff808f00, 0x42dc66c293f69b40
  .quad 0xc2df0837afa43740, 0xc2d3cb25269452c0, 0x42df64147631b140, 0xc2bd6d78cfc01f00, 0xc2ddd47b60555ec0, 0x42a648dba8dc6c00, 0x42d9ab518cc892c0, 0xc2d58e1fa6358f40
  .quad 0xc2c4d80f2371cd80, 0x42b40f8da5568b00, 0xc2d5b3a03b6ff880, 0x42b53665f8e77000, 0x42b4294d60302500, 0xc2dbc7cd5431d9c0, 0xc2d769f7888e9040, 0xc2c635e89dbfdc80
  .quad 0xc2df5f0752ddd3c0, 0xc2c8bc4575c19d80, 0x42dfcbe687eec200, 0xc2c0287f9d2e0f00, 0xc2be5f1a03a02300, 0x42c836083e611280, 0x42d93b93cf567d40, 0xc2d674f4dceed580
  .quad 0xc2d889aa33290bc0, 0xc2d16c70740669c0, 0x42bf50b032146600, 0xc2ce46364c4ecc00, 0x42bb25dd1953f600, 0x42b8711776a84000, 0xc2b8bf528c8c4900, 0xc2d93df385695600
  .quad 0x42b7b72ad472d000, 0x42da12c227ce4ec0, 0x42d9d24e34f4b340, 0xc2dcfba1fa609e40, 0xc2ceb836d1dc6300, 0xc2d0472a32be76c0, 0xc2d425b009874ac0, 0x4299270534f4ec00
  .quad 0x42d0b9582ba01140, 0x4292225ed2653000, 0xc2527e437edd8000, 0xc2ddbbed8c3c1d00, 0x42c2ec870fd9f200, 0xc2d4d3efce62b700, 0xc2d3f78c27f6d680, 0xc2c69966e0524200
  .quad 0xc2c9361d31bf2100, 0x4284e50a697c7800, 0x42dbe4aaabe61540, 0x42d674bd77e6f580, 0xc2a9c803afae7200, 0xc2c9d983eced1e00, 0x42ccdee3180ff780, 0x42d2c0735846c740
  .quad 0x42b126c4aefe5e00, 0x42da98b68a699680, 0xc2d09643bb2f4300, 0xc2bcaa2bd5fc3100, 0xc2b43572e8c1d200, 0x42d0c9f56b66b6c0, 0x42dd658873bb1100, 0x42d3c31ff4efb740
  .quad 0xc2ce6bfa3200b800, 0xc29157aaa6d64c00, 0x42db3a6ec6000f00, 0xc2853ae0eab9b000, 0xc2d91512c8501f80, 0x42bbd0f23339ab00, 0xc2dc5cf03caa3100, 0xc2cf292473ca2a80
  .quad 0xc2c10f576b60ce00, 0xc2d1dea64ef3a8c0, 0x42df0c0c2e1c3700, 0x42da026da91bfd80, 0xc2d513cdeeead7c0, 0x42dfb42d859fd780, 0xc2b643ad59387f00, 0x42c571af6663d200
  .quad 0x42dd07bc037d5e80, 0xc2d39cfe9cec2b80, 0x42cba8fd20aad580, 0xc290b3f68fcccc00, 0xc2d021ac27369a00, 0x42c00d9aa2c2d280, 0xc2dec45ca0b43080, 0xc2d9566c6442f000
  .quad 0x42df0e4a55f89440, 0xc2d0157e2f0686c0, 0xc2d2dba28f0c3940, 0xc2bf26a57af29100, 0x42dbca45970819c0, 0x42b3b7b0444b7e00, 0x42b1d6ac43748200, 0x42db5213b05e5d00
  .quad 0x42d31f9237ca9240, 0x429547f9c51fdc00, 0xc2d8d4bdcfb49d00, 0x42cc844aa6afb680, 0x42c4da4eb681fa80, 0xc2d824d2c948ce40, 0xc2cfa53b73e7a600, 0x42ddfa35885407c0
  .quad 0x42b22758f8617700, 0x4298d9f264c1a800, 0xc2c7a80584180080, 0xc2dd4f2ae677f840, 0x42a792fedbcfce00, 0x42bf6a9a7a944500, 0x42c040df18fd3c00, 0xc2d5a8f9d23cee40
  .quad 0xc2d92f0fc41b7bc0, 0x42ddd1c232354000, 0x42df28c2d51c02c0, 0xc2d1e19184529b80, 0xc2c35c224c76e300, 0x4293352b7e6d3400, 0x42bdc1ae94ee4a00, 0x42c81f35bb9b9700
  .quad 0xc2cfc732f8fbb200, 0x428c27c853453800, 0xc2c8b33c8cf8f900, 0x42c764d02de00400, 0xc2cf72ec7d82ca80, 0xc2c5f5cf93906b80, 0xc2def2974be60d40, 0x42d546bc14b50480
  .quad 0xc2d9af1d466aec40, 0x42dcf49f21558ec0, 0xc2cc4b3d56f68c80, 0x42c570c107b2ac00, 0xc2c1585112815b00, 0x42c300b2e4df5700, 0x42c231e906fd0580, 0x42cf8366c26cd100
  .quad 0xc2bd0a9b0b082900, 0xc2dca4edcc78c440, 0x42d41b5bde6ec6c0, 0x42c495214e4afd00, 0x42b3e9a5cbbf2800, 0xc2b842c32ad3c800, 0xc2d2f8793a852f00, 0x42abcd72cfbe9400
  .quad 0x42def582bbc21a00, 0x42d91dc408c323c0, 0x42d0470ad8456e80, 0x42c0b7e6fa23ae80, 0xc2d158007d663900, 0xc2d1ab7b131e7140, 0xc2cfed08cab11480, 0x42b8b1990416b100
  .quad 0x42c2bb099ec00680, 0xc2d0c82d9a4df280, 0x42a977c792ff4200, 0x42c9304834915680, 0xc2be27a7ebb24900, 0x42d067b139b04b40, 0xc2de2ed1b7245380, 0x42d8e489906bff40
  .quad 0xc2d7c48115ff6dc0, 0x42dbd74978c5f100, 0x42c0d9b289f5d400, 0x42bf7882b6a5e800, 0x42dd00d4559ed9c0, 0xc2ca5d1f645b4780, 0x42d10c0b1961cb00, 0xc2dd73c3a8b51400
  .quad 0x42c6446a6f81c700, 0x42d6b9821f99d4c0, 0x42d1be0b10d9bd40, 0x42d9efa00c70ae80, 0xc2d7bda17cd59a80, 0x42d8d18691b587c0, 0x42df9d7ab8e11ec0, 0xc2dda83e0e100480
  .quad 0xc2d32443e0d6af80, 0x42c1858af9d2f980, 0x42d13a62ffc9fd00, 0x42b6083ee889a600, 0x42b7b62a0d8aea00, 0x42b8ed66aebbd700, 0x42dfe840eea6b800, 0x429266b21adf5800
  .quad 0xc2db8545732924c0, 0x42dc91f8af54b340, 0x42d861149891dac0, 0x42c871f2167a8180, 0xc2a43a7bc8f65c00, 0xc2c066d46eca3600, 0xc2af6c5233a6a400, 0x42aa33a6cc6f6a00
  .quad 0xc2d35fef0877e700, 0x42921340209df800, 0x42de6b551351c340, 0x42d4850f8950d8c0, 0xc2d5b2750040be00, 0xc29c46a9916b7000, 0xc2de4e4f2f154d80, 0xc2dc3c9ae4be4480
  .quad 0x42d3ffcd6bb7cb40, 0x42b63299a67bf700, 0xc2c9d3f488909e80, 0x42c646140eba6700, 0x42d318582386ed00, 0xc2b4c45de5810b00, 0x42d3d566f2083a80, 0xc2bd19b94313a800
  .quad 0xc2c73dae9b45c200, 0x42cd262170d33180, 0x42d57757ef975880, 0x42cb44acef175700, 0xc2d8e864771f3240, 0x42da782ed6434240, 0xc2d103f66c870d40, 0x42c968cfabf11700
  .quad 0xc2dc4c33ada24a40, 0xc2d309aee7c349c0, 0x42d5c9a6a816adc0, 0xc2d665c86093a740, 0x42cfd2e8af3b4a80, 0x42dba1712c416200, 0xc2af9c34160ac200, 0x42ba020d65c3a100
  .quad 0x42d364f153387ec0, 0xc2c662b62df60f00, 0xc2bc40b1bb304000, 0x42ca087c4e8f4780, 0x426741a45e490000, 0x42cf3bca471cf280, 0xc2c2e3ae9c4d7080, 0x42c6a4958d2a1a00
  .quad 0x42d85f4ecedd3200, 0x42ce6d0a76ecad80, 0xc2dda7d17e7eb1c0, 0x42d860a5cfebff40, 0x42904daea9954c00, 0x42825f63d4308800, 0xc28cc47e7b8a0800, 0xc2c77f418b748b80
  .quad 0xc2a1488520201e00, 0x42daa400b0570200, 0x42cd7ba01ff6dc00, 0xc2bdd91cf542f700, 0xc2d72c700257ec40, 0x42b0a7a3e75c0900, 0x42c98ed92332fb00, 0x42d14e451ea41e00
  .quad 0x42a90cc0b4f65a00, 0xc2dbadee0d1cef40, 0xc2ca4d8aab734c80, 0xc2cb070a3493ef00, 0x42df4f464f33e9c0, 0xc2a63505c30a6200, 0x42db0524d7153d40, 0x42c1752cb41e6a00
  .quad 0xc2d84d6f1c8f11c0, 0xc2d465cc00e02c80, 0x42c0882e924e2480, 0xc2dc468467907e80, 0xc29b48ae78461800, 0xc2bd8dcb8263eb00, 0xc2c06585ff89f580, 0xc2d025bf70da9740
  .quad 0xc2dc5fc0d71f8200, 0x42a9bd7a6c13e600, 0xc2ceb3d9c2359a80, 0xc2d6cd31c44b3980, 0xc2c1bcd08c874480, 0xc2d76bd1d3db6500, 0xc2b95753a2aff400, 0xc2da0851b79cd380
  .quad 0xc2d475a932abecc0, 0xc2a8a1287b0ae000, 0xc2d85de703e646c0, 0x42d546acecc915c0, 0x42c4e9656d672900, 0xc2d90f7e763de600, 0x42d9ac330f798940, 0xc2d513d6a6dcb780
  .quad 0xc2b4d4e48f379500, 0xc2c021d33a64e780, 0xc2d1bea5c59a3e40, 0xc2ded3814fe088c0, 0xc2d32a42a9c9ba40, 0x42dcbab2a5b24640, 0x42c7930a92d8f080, 0x4293057d0037b800
  .quad 0xc2cac4296a1ad680, 0x42df32561de06ec0, 0x42dcc2a5336f9640, 0xc2d0ce2b38005500, 0x42df89622536b800, 0x42aa48cb55917600, 0xc2cffa0544d96280, 0x42b1f5749c2ebf00
  .quad 0x42df905cab57d340, 0xc2d2c91d66510900, 0xc2d9c883080c8e00, 0xc2977f2ecfb70800, 0xc2dd509706aa5680, 0x42de770f409a9280, 0xc2d80d71d736c000, 0xc2dcb14114c22f80
  .quad 0x42b8c4b7e13e5700, 0xc2c591c29cbe8680, 0xc2cd63e501af9980, 0x42b07be3e2aa5c00, 0x42da7f0fd3ed3a80, 0x42c2392555d59300, 0xc298bd0c83ce3000, 0xc2b91ef255ac4100
  .quad 0xc2d97acecca28e40, 0xc2c0e9bc31e30a00, 0x42d2e17a275b1300, 0xc2d31713452b8f40, 0xc2b1e51b719bbc00, 0xc2d7022e97b77cc0, 0xc2d02aef7259aa80, 0x42d717c395fad1c0
  .quad 0x42a359cd7e6da000, 0x42db90f656600580, 0xc2d9c7b0b7b31c40, 0xc2b263a7fe0ed200, 0x429b44afdfa0e400, 0x42da31ba283aa380, 0xc2c0eaac3ab9c400, 0xc2a94c53bdad5800
  .quad 0xc2d6007d4a99b4c0, 0x42b2ce6b4edac900, 0x4298dce377238400, 0xc2d9c40c3562a9c0, 0x42c2a2527d6b9600, 0x42c82e72b39c9680, 0x42d0affa83dcbbc0, 0x42c759038cdd1680
  .quad 0x42c891a468a7ab00, 0xc2d02126b562eec0, 0x42d7366039fc9440, 0xc2d4946926e3fb00, 0xc2cab3c8eef9fa00, 0x42d4554e93374280, 0x42c647a4ac74eb00, 0xc2cd77ec5a977e80
  .quad 0xc2c8608f833ac280, 0xc2d547424a948e40, 0x42c295d472c17700, 0x42d02be0edfc5180, 0x42d5e10a7f792900, 0xc2d1de8d673cb2c0, 0xc2da88e90d1d8cc0, 0xc2caa7eae69d2c80
  .quad 0xc2d0755051a38b80, 0xc2be75a6d8564b00, 0xc2b3c20504489300, 0x42d87c82f40d2fc0, 0xc2d1a835e5abc380, 0xc2bffc81f2f24100, 0x42d48b05d1b38800, 0x42c32159b40dd600
  .quad 0xc2d42f341d26e780, 0x42caba6d1b745f00, 0x42d3943c6d2f3e00, 0xc2b6efc5ee9a5700, 0xc2d03df69e9ecc80, 0x42d7c4edc7319980, 0x42d6574d8a34a1c0, 0xc2b9598fe831e200
  .quad 0xc2c9dbb9cf6b6800, 0x42dfaeb6d182d980, 0xc2d0bf09a7f39740, 0x42c7b9701f3b1a00, 0x42dac05965f21cc0, 0x42c3bf6ac7d3ca80, 0x42ae5a5c4a3fa200, 0xc2d51d47734a6a40
  .quad 0x42c77f81047b1500, 0xc2db608827033000, 0x429658e50afca400, 0x42d6159bc3e47200, 0x42c4a75a4a6e7c80, 0xc2d5210191a50800, 0x428df2bdf15ba000, 0x42d810de75cd97c0
  .quad 0xc2da792d4e9b7140, 0x42b10115bec6fe00, 0x42d3818df5a71700, 0xc2cf3cfa481a7400, 0x42c9b53292a33880, 0xc2d57c5031bb7e40, 0x42c21a8178ef5080, 0xc2a7ffff33af5a00
  .quad 0x42aa5df9f2a2e200, 0xc2d2375c62549d00, 0xc2d99478ffe94640, 0x42d2ff4b0250d280, 0xc29cd695c0855000, 0x42a705ab29c78c00, 0x42c6a2d358b63e80, 0x42d041d57a4908c0
  .quad 0x42d78927a81239c0, 0xc2d042d7562d5240, 0xc2d7d95f64ca5c80, 0xc2c12fde13e24300, 0xc2df00ffffb3b040, 0xc29fe40d76ba5800, 0xc2bd53e0eb669200, 0xc2de016ac18b4d00
  .quad 0x42d99c791234ab40, 0xc28c43514e4e4000, 0x42d93b8f97053600, 0x42bf779bf49f0100, 0xc2c38ad9059a4d00, 0x42cd5150880fe900, 0x42da6f64a7ffe100, 0xc2c543d9d6ac9100
  .quad 0xc2c7def51857b100, 0xc2b5e7e9aedb2600, 0x42c6e0ec4c4d5280, 0xc2c75c0ec97e8e80, 0x42d3f7e47b612780, 0xc2b9f725ccc7ff00, 0xc2d0f35c566bf080, 0xc2df85ac9448b400
  .quad 0xc2d4bd7ca7a69900, 0xc2cc866b3ef80a00, 0x42dd70f7f0188d00, 0x42df77d837cca500, 0x42caf6c19c5b9400, 0x42d9daeabe9b0fc0, 0xc2b22d2e48eae900, 0xc2d0f2b7091a2e40
  .quad 0xc2bc9e25eaad5000, 0xc2aeda6391e91a00, 0xc2b8d7028a747200, 0xc2a7fab356a76800, 0x42d638c2558e0c00, 0xc2c03d0173ca6980, 0x42c0cb9698fb2e80, 0xc2c48daac53d7a80
  .quad 0x42db5bac9d91bbc0, 0xc2bdd2b3a6acd700, 0x42a527a7997e6e00, 0x42dd56350971a1c0, 0x42c2212bae020480, 0x42c7816905464280, 0xc2df16f137693dc0, 0x42d2ac432c4e6c80
  .quad 0xc2d3a7883d1bdd40, 0xc2dc790877f33b80, 0x42d0036f400a4880, 0xc2d9e3688d0e3400, 0x42d078f9b4737e80, 0xc2d659632d868f80, 0xc2b2cf2c3c598e00, 0xc2d12cd89f3a2100
  .quad 0x42dc31bcb989dec0, 0xc2deceded4286540, 0xc2d9359ed502cc40, 0xc2cda2a00284d200, 0xc2d5edf072f6ca40, 0xc2d83490e6abf180, 0x42d116b41fbd19c0, 0xc256f2d2d10dc000
  .quad 0x42cd0c799f821a00, 0xc2d48367a02abec0, 0xc2a709b6399ce000, 0x42d17dc62c0d08c0, 0xc2d82cf97769e100, 0x426e498fb49b4000, 0xc2c7b22178cb1880, 0x42d3f153140633c0
  .quad 0xc28c78f64bf4b000, 0x42b1b738a8e84900, 0xc2da148eb99e7f00, 0x427d374537d1d000, 0xc2d3d95b55486680, 0x42c3c62e5cd8a800, 0xc2d84db7369b3980, 0xc2c8471aa208e980
  .quad 0x42d3ef3ebe057b40, 0xc2d0952c78774fc0, 0xc2a175f3bb84ca00, 0xc2c9826327c43780, 0x42daddd67a408400, 0xc2d44cea57815fc0, 0xc2c5b5ef8ca18900, 0xc2d48303d74edd00
  .quad 0x42c4b99b14b09f80, 0xc2c233d2466c4e80, 0xc2cb82a0f672ca00, 0x42d0e279b13c7bc0, 0xc2dd26f6db99e9c0, 0xc2d32c093a5c5680, 0x42d16be8fac12fc0, 0x42c3be51a5852780
  .quad 0xc2df770d8425ad80, 0xc295da2bbb751800, 0x42dc3c3fe4adfe80, 0xc27e8916c8c35000, 0x42dd84fb84acc840, 0x42d1f6704b090040, 0xc2b407263c034400, 0x42bf2f4060603200
  .quad 0xc2c12727a866eb00, 0xc2c8978580e96680, 0xc2d7530b69659ac0, 0x42d6ad24a032b540, 0xc2d5dda0ec49a040, 0x42c14b73e5027380, 0xc2b18d02c6bb1000, 0xc2ce6466def9f780
  .quad 0xc2d50c699f010600, 0xc2d0d3aaf09bf500, 0x42d71f73e9d2ed40, 0xc2d187d5bfcd9d80, 0x42d2399ebf6f49c0, 0xc2d0cba856b32d80, 0x42cd39f0a4499000, 0xc2cd8550e38d6e00
  .quad 0xc2dc51e624a9d2c0, 0xc2dad50b6331f880, 0x42cd2ecb20441700, 0xc2dde97864da1740, 0xc2d5b37ddcd11480, 0x428d856e0d846000, 0x42a7aa893a0f6c00, 0xc2b3d5cde754f100
  .quad 0x42d3ec1da9c04ac0, 0xc2dacd49dee45980, 0x42df064c342432c0, 0xc2c86e35c84b9c80, 0x42d3878e48c3ed80, 0xc2d06ee96a24c4c0, 0xc2c273b450ab2200, 0xc2d94a59eda73740
  .quad 0x426926a60d5ce000, 0x42c293d830284580, 0x42dd7243cbf85b80, 0xc2df25be92e59980, 0x42dfa65c4d6d1f00, 0x42ddf0bb4c0a45c0, 0xc2df7bf60f5fbd40, 0x42d666577a6dec80
  .quad 0xc2d4cc86b17ac540, 0xc2b13eaa59f7ec00, 0xc2dc35bb9fc24bc0, 0x42d3e9bb40bf4d80, 0x42c0e16ef4808800, 0x42c337e668173c80, 0xc2ba2bd506fd0e00, 0x42dbf0ca69466c40
  .quad 0x42b5c2b7a5a16f00, 0x42d21f9596df7780, 0xc2cd5adc36d35e00, 0xc2daef7c9c456940, 0x42be39b0857cbb00, 0x42c2869fb9f8c900, 0x42c23e878072cd80, 0xc2d34c91afaff100
  .quad 0xc2da4ffa7f760980, 0xc2ddc2c9b21e6080, 0x42d63973fab37440, 0xc2dea932f637e9c0, 0xc2c16e508a6d5a80, 0xc2b39c54720e9d00, 0x42daa619911b8600, 0x4296211608e4d400
  .quad 0x42ce60b913755300, 0x42b3e18557801100, 0x42b3aa30c37eee00, 0xc2d23518e32f28c0, 0x42cff8b02c5aa880, 0x42d291ec07b40900, 0x42c80623ed5f7a80, 0x429a6a1964356c00
  .quad 0x42c3d7d01deff400, 0xc2da845927df31c0, 0x42bb8fa2f3fcbf00, 0x42bbea3870b2b800, 0x42d85dc21a540e00, 0x42b4638febad5000, 0x42d26cbb972e8f40, 0xc2aec0a019325400
  .quad 0x42a51e036e843200, 0xc2b5ab414d589900, 0x42cff5c5f89b0200, 0x42d8ca1289a4fac0, 0xc2b202ca90ce8000, 0xc25b7ee9be034000, 0xc2a2b4c53841a600, 0xc2d48725ce261d80
  .quad 0x42d357cded3f4b00, 0x42d0451640ae4c00, 0x42dde58ead964080, 0xc2aa55ec57b6da00, 0xc2d9a31388452a80, 0x42ddeef4f868d440, 0xc2d3f1b6337dba40, 0xc2c95f04bd77ba80
  .quad 0x42b3235700ee1600, 0x42dc89ee57cfd300, 0xc2d36eb396fd3c00, 0xc2d0bee5985c3e00, 0xc2d9ecb74bcffe00, 0xc2d9f421b8bdf440, 0x42b7f6150bbc7300, 0x42cf46d397d78000
  .quad 0xc2d37db9cf37c280, 0xc29f2ee19b3be800, 0x42ce53511b782f80, 0xc2d060019d505280, 0xc2cfb80d9d7bdb00, 0xc2dc858420344dc0, 0xc2cad71da558a300, 0xc2de71e5eb463880
  .quad 0x42c8cadc81e7b900, 0xc2c3151bd7314c80, 0xc2b1ef19f7f81800, 0xc2d0ddad52286700, 0xc2bbe09a9118a800, 0xc2b9d002a7211300, 0xc2d509e312890d80, 0xc2d5b64b967b1840
  .quad 0x42d1399e2745a140, 0x42dd0253ec7c0080, 0xc2cc1ddb89b3c880, 0xc2b2729b9a77e500, 0x42de049c22bd1f40, 0xc2c4a1d51bbff180, 0x42d4902827f7fe40, 0xc2d7989b5ea73fc0
  .quad 0x42a499c07252d200, 0xc2ce13fdaea04000, 0xc2d0bc6ca4b66c00, 0xc2b96d9aa4499000, 0xc2b2fbc3b53b7700, 0x42d405991d112f80, 0xc2d05912291cf400, 0xc2de82d3c6ed6e00
  .quad 0xc2d1857b778386c0, 0x42d809f996fef840, 0x42dd219d33c5ccc0, 0x42c3462bfbe3cf80, 0xc2c77f6cdf401680, 0x42d0f6f6f9e3b2c0, 0xc2d42ba4480e0880, 0x42d8311d47eb5ac0
  .quad 0x42d7a59602258ac0, 0xc2ba89eca572d600, 0x42dd0242bb3d8800, 0x42de438c40323980, 0x42dbe34ac8494f40, 0xc28875b9bda44000, 0xc2de91da6f0dc980, 0x42db9e868dda0980
  .quad 0x42d6008f2eccbf00, 0x42cb49df286fd500, 0x42dd03c188e77380, 0xc27c2e53a2df4000, 0x42c3c654f0394f80, 0x42dcfe5f755d0b40, 0x42a13d819db92600, 0x42bbc3646e4b4400
  .quad 0x42dbdc2a41c57bc0, 0xc2a989077a45ea00, 0xc2d9567a474321c0, 0x42c4111779395080, 0x42dfa0a0e4cc8000, 0xc2df1258ef887540, 0xc2bfd6bc71950100, 0xc2c63a59f4136480
  .quad 0x42d0bfee0fcf4140, 0x42d653dde4478780, 0x42d9a731150c45c0, 0xc2ab114c1fe21200, 0x42bc14eace874100, 0xc2608dab416c0000, 0x42dfec2024421e00, 0xc2bfd47298367e00
  .quad 0x42a85114c9ef5200, 0x42cb85e542fa1a00, 0x42db1ad9643d7e00, 0x42af234999b8a800, 0xc2b3d179a82a0200, 0xc2ae04e5dfaf3c00, 0x42bb861a3d0e8b00, 0x42d7dda18db48a00
  .quad 0x42c962a7ac0a5a80, 0xc2b8664b9b1d0d00, 0xc2cece5a92863680, 0xc2d039ab1022f280, 0xc2b90f8411198600, 0xc2c0bd130c36e400, 0x42d82f57fbe005c0, 0xc2dd08c61f326fc0
  .quad 0xc2c075eff59b5f80, 0x42d9dfa12bc490c0, 0x42bf694e874f8100, 0xc2d78d840f9f0fc0, 0xc2d0e373608ab200, 0xc2de7061ca3f0f40, 0x42d26fa8a5f8b740, 0xc2d06db9a003b680
  .quad 0x42d2b6922d6c1c00, 0xc2d873b7380236c0, 0x42dacc060417d540, 0x42db2019ab6ab240, 0xc2d50f98b5ce3dc0, 0x429da39d76440400, 0xc2c40f8e3cdb6100, 0x42d952e6dcd01100
  .quad 0xc2a8c67a6d3eca00, 0xc2ce73fc37826b80, 0x42d1f3f88e699400, 0xc2af37122fc23600, 0x429743acb1f2e400, 0xc2c44e39b1778b00, 0x42d04d6e8d458ac0, 0xc2ba55bf45f22d00
  .quad 0x42d2ad6b77e80140, 0x42cdac1a8531e100, 0xc29e979b22a60800, 0x42c83ec46e2d8a00, 0x42d98b021979c300, 0xc2df7dc800cf5640, 0x42c4372a41396780, 0x42a735f5f6f5a400
  .quad 0xc2d85ee88b38dfc0, 0x42dbb1c62583ef40, 0x4290da1a1e019800, 0xc2d4ffe844f90380, 0x42c2ed37d3642580, 0x42cf4723eaae9400, 0xc290d77fbf5c3000, 0xc2cf78cf51b30000
  .quad 0xc2d79527e1ee0140, 0x42d20b6befd73e80, 0x428dea416514b000, 0xc2d2919faa43b500, 0xc2b729ae736ad000, 0x42d613634d8af0c0, 0xc2d12dab0c985900, 0xc2c9fa42ee7afb00
  .quad 0x42de1edf52299840, 0x42d0a12568c42040, 0xc2d2860fefc94480, 0x42da5d803918d300, 0x42ddbb9c66535c80, 0x42d520a45204a140, 0xc2d712578f38ab00, 0x42d2b9be592c4fc0
  .quad 0xc2d15679874b3140, 0x42df9d87259bb440, 0xc2c399a9e820c980, 0x42cb898ca2688b00, 0x42de0f5df812d940, 0xc2cab52c7d044300, 0xc287be1585405000, 0xc2c7553829fef700
  .quad 0x42def45fb2e79a40, 0x42bebea90626c600, 0x42dcf839b727e980, 0xc2ddd518a5ddf780, 0x42be9c4908b17a00, 0xc2d9f7f2830b5440, 0x42d61fbc2d7f8ac0, 0xc29fd872df175800
  .quad 0xc2da555655f4e040, 0x4298d44d1dd27400, 0x42cbcfcebcce0d80, 0x42dc195e9fc5d700, 0xc2dc924f2d6f6900, 0xc2d89b090bd418c0, 0x42cf201ca1b08400, 0xc2c29ea208fcc300
  .quad 0xc2db9cd6103a1380, 0xc2cb7fb159f20e80, 0x42d9e279f771b780, 0x42d81c2f2f7f0480, 0xc2d4298ea3e437c0, 0x42c0b696221c4c00, 0xc2d958d117ed8fc0, 0xc2d42fe50eddfcc0
  .quad 0xc2cc9073ac9cae00, 0x42dbfa58c16bf440, 0xc2d4d27556b3e000, 0xc2d6afeb0eee2a80, 0xc2cbd1d7e9f3e800, 0x42c8a6e745aeae80, 0x42dde7e1246fe540, 0xc2cb5a72e18aa080
  .quad 0xc2d6f9a1e60159c0, 0xc2cb780c206f4c80, 0x42d0f18a9c6e9680, 0xc2c0ab98fb88d880, 0x42dc751a6bd1c800, 0x42d6914154d55c00, 0xc2865243cb6b6000, 0xc2d2659a5fb7d280
  .quad 0x42d1260d01319fc0, 0xc2db3ecbb1f91680, 0x42a420f62e5c0600, 0xc2d4a233b8844600, 0x42dbd961ea2db4c0, 0xc2c76a89e3205600, 0xc2d2c5a22e23a840, 0x42b5fb8a091ae000
  .quad 0x42d1cab27cbc1780, 0xc2d3a239c8ecaac0, 0xc2b0f7f62396dc00, 0x4288de7d32095800, 0x42c11db331089780, 0x42c632834cb80480, 0xc2cf3aca020f2e00, 0xc2d499fa2acc7780
  .quad 0x42cd312b3b207080, 0x42dc89b5939e1f80, 0x42c4038b7eabe100, 0xc2d37227d0c574c0, 0x42c89ffe594f6100, 0xc2aea23a403c9c00, 0xc2d27b49e0214e80, 0xc2ca6de060fc3980
  .quad 0xc2d9abdb1ceaef80, 0x42db662196c51bc0, 0x42dda7844abadb00, 0x42c54c3096df3280, 0x42d8a552a9500600, 0x42c1ab1cb1a43f80, 0xc2d25ae36b7f4280, 0x42de8261d5387940
  .quad 0x429cad49efca4c00, 0xc2d7d77620b1f040, 0x42d58c3b61ba3d40, 0x42d1a27f7ca19080, 0x42dc9c3cc9d8a200, 0xc281491bab991000, 0x429e121efdda8800, 0x42c4eedef78a6380
  .quad 0x42a9ba6524c8d800, 0x42d533932539dd40, 0xc2c606f92d688900, 0x42c35986a9cfe580, 0xc2b300aacdeebf00, 0xc2a79868c0b61000, 0xc2d8da2fc8f65e00, 0xc2c059b068512680
  .quad 0x42c0355428a4d100, 0x42b04f0c18342300, 0x42a799cc3f1d0c00, 0xc2c95db0817be980, 0x42d965d5addbde00, 0xc2d79cdabf8badc0, 0x42d353a9d4600940, 0x42c116b017769d00
  .quad 0xc2d29f338211c800, 0x42d829f0d4d0adc0, 0x42951c7d253f8400, 0x42df3f4b6bd5bb40, 0xc2db61e566c75700, 0x42d3951833cbb880, 0xc2d6a4b143404a40, 0xc2c8634e27cfa100
  .quad 0x42dd598ccd869b40, 0xc2cc9bc4a9333d00, 0xc2ca6de8b5de1b00, 0xc2d9d4b9fcd17380, 0xc2cb286266354200, 0xc2c83a048f10f980, 0xc2df56d0668c5900, 0xc2c67abb889d8c80
  .quad 0x42dc71b1d38c8180, 0x42c90a0d45c41f00, 0x42d30cda6468ddc0, 0xc2bd20611d1cbd00, 0x42b36f48b7320a00, 0xc2be3c3290992f00, 0xc2d3bfe4bafcfe80, 0x42d466022d3eec80
  .quad 0xc2cac15d45204a80, 0xc2c1b32134c60080, 0xc2d1c1d57c5e63c0, 0x42dc72fd07f3e180, 0x42d927f1e8f30000, 0x42bc3df4bab04800, 0x4288db68ce30b800, 0x42d0d38a5366dfc0
  .quad 0xc2c5a85dda910900, 0x42ca30d26b8da600, 0xc2c5ae213b632b80, 0xc2d967522d4c62c0, 0xc2de0d408d904240, 0x42c73c5b77294580, 0xc2b10a832286b800, 0xc2d390ad17549d00
  .quad 0x42d8bb6e4864fa00, 0xc2d2a12a97382c40, 0x42ba39157c145200, 0xc294adf851835400, 0xc2dfb17b3c9162c0, 0x42ddf1b3adbc6f80, 0x42b6d919e9d82800, 0xc2ab5f42ce7b7000
  .quad 0x42d3c6713f67f200, 0x42dc74c8c5a4f640, 0x42cbdbc5ee0d8f00, 0xc2cbd01acfbc9700, 0x42c31bdd64e44580, 0x42d0247d1cf27a00, 0xc2c2011f00e06c80, 0x42de02ad11436a40
  .quad 0xc2be975ac6a43d00, 0xc2d92251ef69bd80, 0x42b546b39936a200, 0x42d5d9ec63d19580, 0xc2d1246147ae5e00, 0xc2dee95e668ca380, 0x42daea343da68b40, 0xc29ba93064fd8800
  .quad 0xc2a4d317192d5600, 0x42d8827ac0bbba00, 0x42b5530742555600, 0xc2d979e01becba80, 0x42d974216d6efbc0, 0x42d5615fffb49280, 0xc2d8a7a9470aa080, 0xc2c42d12a32f7e80
  .quad 0x42d454a31a573dc0, 0x4297127afd97bc00, 0xc2d8d6d5937c4dc0, 0x42b06924a6ad9900, 0x42a3f516651fbc00, 0xc2b2c68ac4b13800, 0x42c6627511221900, 0x42d10b9055299d40
  .quad 0xc2c2e1ef803bb500, 0xc2ca1c236785d600, 0x42875c10112e4800, 0x42d6b1361ecd4e80, 0x429fd10587139000, 0x42d8ba1fa498d7c0, 0xc2c3e996b0980e00, 0x42d103f45e3d4dc0
  .quad 0x42d1a3004811bdc0, 0xc2cc2ed598067380, 0xc2d619230a059940, 0xc2ab4c2d660eb400, 0x42a9352e07a05c00, 0xc2d5a085fd6de080, 0xc2d2bcf152feecc0, 0xc2d939f09bf02980
  .quad 0xc28f9d99eecce000, 0xc29529bd48797400, 0x42c65f27c0085200, 0xc2c93ad3c5c19280, 0xc2d3288a147bdfc0, 0xc2da9927b8fdce00, 0x42d265901a62f7c0, 0x42c7de5c99b97380
  .quad 0xc2deb65f77471540, 0xc2c1c1a4fc535900, 0x42cca0489c606980, 0x42cf19b606525a00, 0xc2d5e288dd19a640, 0x42a6dc1353348e00, 0x42dc714a25f5d640, 0x42df6586d4665880
  .quad 0xc2c33383e9029800, 0x42d07a0a35293f40, 0xc2d63fd5e4903d00, 0x42d4f309c35508c0, 0x42d028493107e3c0, 0xc2da75764b2529c0, 0xc2d777b512fc25c0, 0x42c3e2b9d8bed380
  .quad 0xc2b2ecefc7f1b800, 0x42cdad40b2fde180, 0xc2d834c8a05dccc0, 0xc2adbe6889397200, 0x42d61ef172febe80, 0xc2dcc5005168e780, 0xc2a23e60f62c4a00, 0xc2cb20aecbd1f080
  .quad 0x42c4c8cdc8ba6600, 0x42bcbdf6efdea300, 0xc2d4fa4fa9fb3980, 0xc2de932e824ab8c0, 0xc2cc8cf9be742480, 0xc2dbf39f5d5b5f80, 0x42cca5f2122f9100, 0xc2ae4b4f3e107200
  .quad 0x42dba7a76e041300, 0x42d9f4fbce625240, 0xc2caebcbf1d6ef00, 0xc2c4d0297e0a2d80, 0x42c39be508e76080, 0xc2dd6bbc4792d340, 0xc2de0de6433834c0, 0x42cc1233ea1ffa80
  .quad 0xc29d37fa2a0df400, 0xc2d859f6809a1900, 0x42dec74666518b00, 0xc2debc36be488b00, 0x42ca5922829e5980, 0x42c0ddfdfcd70200, 0xc2af01569a894800, 0xc2d13b81643c91c0
  .quad 0xc2d42668d3a75e40, 0x42ba47af7c364b00, 0x42d5c1064bae8f00, 0x42ce3db1f7342200, 0x42db81925e940940, 0x42d5d3dab7f94480, 0xc2c9fc284e8a5b00, 0x42d712272e138980
  .quad 0xc2ccd9ff20467100, 0xc2d9b66bb193fa80, 0x42d5967203df1100, 0x4274bf3f8810b000, 0x42d2a68a9da87ec0, 0xc2a42e4d9bc86800, 0x42c13c9b098c4c80, 0xc2d54219d566cc40
  .quad 0x42d00350b5bbbf00, 0xc2d8603942168040, 0xc2d9fe49db067bc0, 0x42ddfe02c007f8c0, 0x42d366f24264b440, 0x42d706118c31b0c0, 0x42d952ea60e98740, 0x42d55e3289027c00
  .quad 0xc2c4e6ba05dd6280, 0xc2dcbdde876f7b00, 0xc2cdf73c45a12180, 0xc2d58d6903cc7c40, 0xc2d92a863ec3ac00, 0x428811a25670e000, 0xc2bbd004a11dec00, 0x42b8baba5cc45d00
  .quad 0xc2d111cb03ae7080, 0xc2c8ebbd9a790100, 0x42a02190d0dffa00, 0x42d71eeb1b51a1c0, 0xc2dd3eb26e9354c0, 0xc2d2ff1887e0be40, 0xc2b88c8c114f8800, 0x42d01d26cae1f300
  .quad 0x42c76aef58f7ad00, 0x42d40c8bc89d28c0, 0xc2a2c574b4c6e400, 0xc2d2ebccd9671600, 0xc2dc51330a9c7ac0, 0x42c41c8b7f360900, 0xc2de975cbe52c000, 0xc2ce0564bfa83780
  .quad 0x4273f0300d5f6000, 0xc2d89f57ec780440, 0xc2dc81a11e067480, 0xc2dfa1cf85e75a40, 0x42cb91ecb842a500, 0xc2d8740dcc4a2040, 0x42d20e640508fc80, 0x42c11ecd2b0ced00
  .quad 0xc2df69c0f3871d80, 0xc2d7a7b272b51580, 0xc2c4fc5515ba1600, 0xc2b73b14b8800000, 0xc2d37a87e15c8c40, 0x42d6d88f761dd100, 0x42d8c5bed0de7e80, 0xc2db6d3e0d32bcc0
  .quad 0x42c2356681fcee00, 0x429212f25af06000, 0xc2a5737b0f993800, 0xc2dab7359173fe00, 0xc2dc57fc9ee7e540, 0xc2dfc73e0d3e8580, 0x42d11f55f777f1c0, 0xc2c5a2ff6ba69c00
  .quad 0x42d9d40ce7504980, 0xc2d93da0fd6ac600, 0x42dbb688b3861000, 0xc265a93526798000, 0x42d6a4fc9cf60c00, 0xc2d1c4745907b240, 0xc2dd6be244be1f40, 0x42b28ff809441d00
  .quad 0x42cfe8076d4ebf00, 0x42ab7371486d7e00, 0xc2c44f698c7b9880, 0xc2d972b9e3d29500, 0x42d56a1b150b5640, 0xc2ab59262e3e4e00, 0x42d23ccddb142040, 0x42b429fe99564c00
  .quad 0xc2d3011e431e8a40, 0xc2b9915d5d951400, 0xc2ca8320257fcc00, 0xc2cc28f1a9b7b200, 0xc2d7708a37ad9d80, 0xc2d6700d0990ecc0, 0x42c8fda12604c180, 0xc2c568be321e6b80
  .quad 0xc2bac6272c5d0d00, 0x42bb374c25a7a400, 0x42d2733d51daea80, 0xc2bf3d56764a1e00, 0xc2da8fa6e6ed2600, 0x4292a76d03543c00, 0x42cdd1aa809bdf00, 0x42bd24a60d660c00
  .quad 0xc2d3743068755040, 0xc298dad4527f2000, 0x42ce46ce18c9bb00, 0xc2bf532d820cca00, 0x42d215e9ee627bc0, 0xc2df867d4440b180, 0xc2bf7035c2990700, 0xc2d8e36111773d40
  .quad 0x42d6f204070bda80, 0xc2d8db91bb3c51c0, 0x42a4a5232d782400, 0x42deac51bbdac540, 0xc2d781c3094c6c40, 0x42be5820a7cab400, 0xc2df70cb67a37b00, 0x42de0bb0236368c0
  .quad 0xc2d16b73bf197380, 0xc2868a19a9086800, 0x42dada91089abe80, 0x42a7f70db7332c00, 0x42bcbd1490cb0b00, 0xc2c5943ac6ad7a80, 0x42d6249d9e701dc0, 0xc2b4e83cb358d400
  .quad 0x42d58dbf1b799a80, 0x42d94df921afd880, 0x42cc66477956d700, 0x42cc14b65bf62080, 0x42dafa8013736e40, 0x42d13c78bac860c0, 0x42a3fda4ab3c9e00, 0x42c381f5d131b200
  .quad 0xc2dec1f3f987a240, 0xc2d9cfeafa1d1d00, 0xc2de9576dd95a500, 0xc29bb55f5c7fec00, 0xc2c9d8395bad8380, 0xc2d5d4bd2c348980, 0x42dab9a502ee7a00, 0xc2d8a5695e5193c0
  .quad 0x42c2b779d4e13c00, 0xc2ab3064ae445800, 0xc2d9587655992d80, 0xc2d46f2f4e3d4b80, 0xc2cf28c29d8b0600, 0x42c11aac81ec5680, 0x42d5352216bf4040, 0x42ac50c2f5ce5200
  .quad 0xc2cc51023c52e180, 0xc2d1af3ae41a2600, 0x42b9757392fb1500, 0x42d0a3de34da3840, 0x429df4a13e187800, 0x429a56d066a00000, 0x42ca9f9d5ba74580, 0xc2da76133f046180
  .quad 0x42ccf22912bdf400, 0x42b750fa3807ab00, 0xc2d897f086d2df00, 0x42cd1583cb983f80, 0xc259073c4da34000, 0xc2c2444c86de9980, 0x42c17beeabdc7580, 0x42b2b87763002c00
  .quad 0x42a2f7530ca57c00, 0xc2d7b54ad3d8dc80, 0x42accf5be24e8e00, 0x42cb7209fee53680, 0xc2a5d699b6d97800, 0xc2db5bab204ce4c0, 0xc2cfa80432ace500, 0xc2d5b62d2b8ee4c0
  .quad 0x42d5d018c7a9c980, 0xc2b9f170dde9ae00, 0x42da671a93183380, 0xc2da66bc356d0800, 0xc2de4d64dfc22c00, 0xc2b880ad4706d900, 0xc2bbb52b62647100, 0xc2c52fd74003ac80
  .quad 0x42849c3bb6f85800, 0xc2db12a21702e380, 0xc2d51820c27bd0c0, 0xc2dbdd2bdddcdec0, 0xc2d5ac0e743ffa40, 0xc2b92a1e86a9a700, 0xc2b201357bd94000, 0x42db6d544bdc8bc0
  .quad 0xc2d1ed9948064c00, 0x42ce3f824b5e4e00, 0x42cf366663e3ba80, 0x42a2f22885ee8400, 0xc2d844e5e66505c0, 0xc2daf12408560e00, 0xc2bf36de9aaa1d00, 0xc2ddda9c48924c00
  .quad 0xc2d16529ce83f480, 0xc28ee3ddacf7d800, 0xc2c329e4c2d71000, 0x42c1b90f8a956b80, 0x42baaabf7cde0800, 0x42d5ce0fae253140, 0xc2bf915bb9f44600, 0x42c39c36aa2a6500
  .quad 0x42b6a4de1ac45300, 0xc2c8665cf3159c00, 0xc2c4f4cd328d1100, 0xc2d1e4e443b6a080, 0xc2bdb6f99c90fb00, 0x42de9e984e8cb0c0, 0x42d54e4033eb4c40, 0xc2cdbd3ea553d600
  .quad 0x42bf907ab144f300, 0x42d5f25dd6b65b80, 0x42d4be834165df40, 0x42b5657eb3649c00, 0xc2d127678f2f2d80, 0x42bf747797d93400, 0x42d82fbd3d690900, 0x42d152a7099ecec0
  .quad 0xc2bc64782ac0a000, 0x42bd59d96fff2d00, 0xc2c7868fc524da80, 0xc2bd06ab6047c100, 0x42d1b5a8c347c5c0, 0xc2d740af1cc61e00, 0x42db9121d7e55f80, 0xc2b62aad56104f00
  .quad 0x42d2b012da17bd00, 0xc2c2fdcc5614e100, 0xc2c9a4bbfe8ed200, 0x42d76f08e044e240, 0x42787a6815394000, 0x42d6fbe2e904b400, 0x42dd3f00d5491040, 0xc2c553b914259800
  .quad 0xc2d33577acb34700, 0xc29e0eae7729b400, 0xc2d5a379a0bf14c0, 0x42bc2d2b4df60400, 0x4253988dd8998000, 0x42d86d3402b9a500, 0xc2d12b9cbedd03c0, 0x42c439ef5e43fa80
  .quad 0xc2b246f1e8ddcd00, 0x42d4ccfa67f8ff80, 0xc2c2a13860f82480, 0xc2cebc7046c72d80, 0x42cffe31e934b300, 0xc2d41fb2a2408f40, 0x42de7440ca54aa80, 0x42903f4dc2137c00
  .quad 0xc2d8c1f037eff840, 0x42ddaca8824486c0, 0xc2d0ec20b97faa40, 0x42d9a59a969cf700, 0x42d33b00c856bf40, 0x42d09d01b387f440, 0xc297c16b3c12bc00, 0xc2dc34f7bab57400
  .quad 0x42c79fee7a346500, 0xc27bb6a5ac659000, 0xc2b7e12fd16fec00, 0xc2dbd157c2870600, 0xc2cbfa097b4e5380, 0xc2d61f92429924c0, 0xc2cfc5037b54c400, 0x42dd8e3bc0a61900
  .quad 0x42d323c437bc5840, 0xc2d037d29a9299c0, 0xc2cf46195c6a0900, 0x4295a633d9ca1800, 0xc2d87b2ba4ce3a00, 0x42c5c39a99765800, 0x42d1723f9151bd40, 0xc2d9962f3846fec0
  .quad 0x42acdc8f6ac81c00, 0xc2d560ecbb260a80, 0xc2da3a4606ea04c0, 0x42d04e05b5d0e940, 0x42dc6f8a9fb15fc0, 0x42d687d7b281f5c0, 0x42ca6a6771ce6800, 0xc2c6d009765af000
  .quad 0x42ddad3ada533700, 0xc2cba2df783db300, 0xc2d3a875fad2d5c0, 0xc2b1b420a39c9100, 0xc2b59ab3b4bdb800, 0x42d722f352d8ec80, 0xc2c04af93b6a8080, 0x42cf391db5c74d80
  .quad 0xc2c9a284e938c980, 0xc2dc22327dad3900, 0x42c632e31cb9ca00, 0x42d5a28ffc5c1f00, 0xc2d54d1765d0c640, 0xc2ce8ff6934a0e80, 0xc2cc4f8de9c2e280, 0xc2d78c2af1455a40
  .quad 0xc2d429165a6a6f40, 0x42998bac919b5c00, 0xc2b9973c6c874800, 0x42da2d3709a4f340, 0x42dcbf05a67f9940, 0xc2a0f519bb561600, 0x42d92d65ea7a3dc0, 0x42d51c23276b9900
  .quad 0x42b2bae6f4ee4600, 0x42d627d07c061280, 0x42c98c298e39f700, 0xc2c5aef4b7126d00, 0x42d4699ae01a7ac0, 0xc2debcb6e71ba000, 0xc2affb0cbfc8d200, 0xc2c1326eb5e7d580
  .quad 0xc2d79e952375d900, 0xc2d77eb0aec75f40, 0xc2d6dd213bab7040, 0xc2cf8b00ec3bd080, 0x42df3559e0284f00, 0xc2d8b0a59fc49040, 0xc2a56c96012a5000, 0x42dfd3d4e52d3600
  .quad 0xc2cf81d628ed6600, 0x42d629c317ec0140, 0x42d6039990235100, 0x42cc44d44d0e7680, 0x42d7a3216b7ed740, 0x42c866138a78e980, 0xc2c95d734e50b700, 0x42d5c79b93521b00
  .quad 0x42d97b5a67119b80, 0x42a3fab15d0d3600, 0x42d4a0fc3e2e5580, 0xc2d7445027b54d00, 0xc2b6faf4cb525800, 0x42bdcc759ce25e00, 0x42cd9d4722103e00, 0xc2975ce8661db000
  .quad 0x42d4a041567c2f40, 0x42d8e6c9b46e13c0, 0x42bfee7ae9e2ad00, 0xc2b4b2567c16d000, 0x42c7d8a72ea19080, 0x42dde5b0e9de1800, 0x42dd8988357cabc0, 0x42cbed65f09ee400
  .quad 0xc2b52420d2d3fd00, 0xc2c1509b4cecca80, 0xc2df1002297152c0, 0xc2cb8797dff1f600, 0xc2d6d0e3a1ebcdc0, 0xc2daa94f56714240, 0xc2a1a28aa26be400, 0xc2d80ee1a0cb9ec0
  .quad 0xc2d1d8c6438a8a00, 0x42cb131f25e13480, 0xc2966c84d2b47c00, 0xc2da4427283abc40, 0x42db6ac4827c5dc0, 0xc2d5625197336b80, 0x42cb2e79ee530d00, 0xc2cd5addfd218000
  .quad 0xc2d1766176cb4f80, 0xc2db4b1494630900, 0x42c6075ca323e400, 0x42d4bfc6517c0180, 0x42dea311651e3f80, 0x42d8c27dc1587d00, 0xc2da726fa15b6380, 0x42c6165a87e7a600
  .quad 0xc2de145f10bcc8c0, 0x42ce46c07802f700, 0x42bda7ab225e3700, 0x42cd06cc72577900, 0xc2cb6ecdcc582900, 0xc2d2f7ccc4b2c280, 0x42da89f8f68da1c0, 0x42d11b0130ca0f80
  .quad 0xc2a5191e7abb4600, 0x42ccddb62e4c5900, 0x42c2201df40f2900, 0xc2c6826af5b9ab80, 0xc2d282659f7d69c0, 0xc2c68e829b665300, 0x42ce2bb168ee2b80, 0x42cc3f3d731e4e00
  .quad 0xc2c788e01906bf80, 0x42d8e532e7a309c0, 0x42d84a43d30bd8c0, 0xc2cf0b6b401fae00, 0x42ba21b7db50ea00, 0x42d53b49393e7a00, 0xc2dd378205007280, 0x42da9ecc05ee2d00
  .quad 0x42d8c305876debc0, 0xc2a7d2a0a8737600, 0x42cdc147a7e82000, 0xc2c70178572d0880, 0xc2d0a1bd1209df80, 0xc2ddca01fa053900, 0x42c8838671375200, 0x42d9cb5c173538c0
  .quad 0xc2b6af3d5f5a4d00, 0x42dd61488e554e00, 0x42d3a2de5d752980, 0xc2d2225c90ad26c0, 0xc2b5fa7312b70e00, 0xc2d23d4a094e0f80, 0x42c848983bd10f00, 0xc2df042ba6fe5280
  .quad 0xc2b17c0c76454700, 0xc2d39e61d77928c0, 0x42d96a2491480400, 0xc2c454b1bc128380, 0x42da9702275067c0, 0x42c9a125cf851700, 0xc2d5112e54e65b00, 0xc2d6ebd603484400
  .quad 0x42bda22cade50600, 0x42ba2ce0f893e300, 0xc2dc2f5b140d1c80, 0xc2b3b00d44b20d00, 0xc2df1628188eba00, 0x42b8d54bd1ab1d00, 0xc2a5e941faced000, 0x428446dd64c6b000
  .quad 0x42d576b475d6c080, 0xc2df88e08f36f300, 0xc2bebb8080a20000, 0x42dd27788e12a080, 0x42d2b24bd0513e00, 0xc2d6025846d2aa00, 0x428450d54448a800, 0xc2dfbf2aa166cc40
  .quad 0x42d9456759448400, 0x42daab54db46eec0, 0xc2c3d7a7deb34d00, 0xc2d597b7d2c5d100, 0xc2d9c0bb2b3f7880, 0xc2da3dba9e4bed80, 0xc2c9be70a9d7a980, 0x42de48ba7fdfe700
  .quad 0x42d052daa9516d00, 0xc2c25f57c1ffa000, 0x42c2950be8c84c00, 0xc2dacf5cae9ff880, 0x42b1128013a36200, 0x42b11206b1954600, 0x429c64bc99fb6000, 0x42c451fde45c6580
  .quad 0x42d721a1a7515140, 0x42dde3573ebea600, 0xc2d60c032ed46fc0, 0x42d89a6ba8ca9d00, 0xc2d0f35b7cbe93c0, 0x42c796a2e5bbfd00, 0xc2b0edd5fe194200, 0x42dc0e078dce42c0
  .quad 0xc2d56c51752c5500, 0x42b5055112fac000, 0xc2d0cfc01cd3e600, 0xc2d98449f4380d40, 0x42d8caccaaf7ae40, 0x42d31ee11236b040, 0x42a8a8ff0dfc4000, 0xc2d3763c4a0fdbc0
  .quad 0xc2d7c03c3d238e80, 0xc2d39034612093c0, 0x42b3ae313479ee00, 0xc2db09b857cd7940, 0x42de5e772d49ec40, 0x42cdd3101fc22680, 0xc2b560a0378c4e00, 0x42dbef8fdfceb740
  .quad 0xc2c6b6c82a973380, 0x42db957ccd326f00, 0xc2caeb15802f5080, 0xc2c36ef169747580, 0x42b716476b42ea00, 0x42cc6c9fcca1f280, 0xc2df8af1c627e400, 0xc2dd5e3a1e217440
  .quad 0x42b4cf345c917900, 0xc2dd2aa9104afe00, 0xc2d8f4fdacf94280, 0xc2db8565b0d579c0, 0x42b47c852d16c400, 0x42d98f5e98120380, 0xc2db4964e968d300, 0x42c21e1aed517d80
  .quad 0x42cf577a674b7380, 0x42d8f607c1514740, 0xc2c9fb6d59b74800, 0x42d1212cf6f69980, 0x42d689a846dff980, 0xc2d0b9fe03fb9c40, 0xc2dbb84f3cbaef00, 0x42b18b2b09f85600
  .quad 0xc2bad68f32c24600, 0x42c1004776ef4880, 0x42b0d009eee27a00, 0xc2c42172767e2b80, 0x42bc196170c76a00, 0x42ccec64e9e60c80, 0x42c4d7e63d698780, 0xc2d28c6b9cbb6700
  .quad 0xc2d91b6c9a568300, 0x42d69fc4330b3280, 0xc2d61b9b414310c0, 0x42dc59f28b55bcc0, 0x42ddb36dfa415980, 0x42c579246590b780, 0x42bf5ab0288fbe00, 0xc2c598b9ca7d7100
  .quad 0x42cb798733c50b80, 0xc2c6ab655a5eb680, 0x42b7531eb87ca900, 0xc2b07394fd200f00, 0xc2c37ee2ba128b00, 0xc2dde87acabbe1c0, 0xc2d008945ec27980, 0xc2acf9862f768400
  .quad 0x42d54fb9a99f3240, 0x427bd6a13bf4b000, 0xc2da4009c30ce300, 0x42beee1d0c8f7c00, 0xc2df99d192aa0180, 0xc2add3ae576cf200, 0xc2dc03de210e2900, 0xc2be14b68bc7f800
  .quad 0x42b84f6324584900, 0x42a828234d2c8e00, 0xc2d49d128d024e40, 0x42cbfee5b0333b80, 0x42c95c369671ca80, 0xc2d890b255f54b80, 0x42ce53606ce56b00, 0x42ded2a0f7da3340
  .quad 0x42dd8b45b5a50480, 0x42989e6d1d32d800, 0x42c56956f7b1ef00, 0x42c9b7d6332af300, 0x42dc2237a1d25200, 0x42d7dcc3a3ba1ec0, 0x42dada769e45e480, 0x42be96ec23d72900
  .quad 0x42c20c1f8eda6500, 0x42b1f32fd5615900, 0x42d3204cc5fd7580, 0xc2def599075f4700, 0x42ce3681799f7d80, 0x42d3cf99350588c0, 0x42c4954b46265080, 0x42c6e8e2eab95800
  .quad 0x42cf5f4c18088200, 0x42d6d05b88b930c0, 0xc2d667596c393b00, 0x42d99a511224b540, 0x42d9b924c867cd00, 0xc2c02bdb43bbde80, 0x42bb29aeb7126a00, 0x42dd5547d1deb340
  .quad 0xc2b15ba78bbf4800, 0xc2d72bdf3c29c300, 0xc2dfbc35624718c0, 0x42cf250752ccb780, 0xc2d80d1cdc281c00, 0xc2d38d15c3d03280, 0x42cad1f1922e7680, 0x429b06182e452800
  .quad 0x42db3759632698c0, 0xc2b6b700dcdb6e00, 0xc2d39245e8ac7500, 0xc2b63ef020b70f00, 0xc2dfcb563c042440, 0xc2d9d4861fc3b9c0, 0xc2d57b6d3cd7f380, 0x4282da6f3fd1a800
  .quad 0x42dbca54f46e6d40, 0x42dfca7b88b61300, 0xc2c3e416df36c900, 0x42c7317a4f414400, 0xc2de1a2d92e0b140, 0x42c6c5de0e828480, 0xc2c9d8532d6fe980, 0xc2dc27284a592640
  .quad 0x42cc4bb3d2481680, 0xc2d706eae46eb080, 0xc2c2c19eae7f9280, 0x42ced98cb1959d80, 0x42d7d97cba5822c0, 0xc2dea5c9bb5ca800, 0xc2b3117aff904e00, 0x42c2a16d53240d80
  .quad 0xc2c11acdfee98680, 0xc2cac2bb751d7100, 0xc2db14969f7a5980, 0xc2df110c768f0000, 0xc2d2b3b981916f00, 0x42d15d1bdddc0480, 0xc2d3edded1457540, 0x42ca881640efef80
  .quad 0x42c61bf68f91d000, 0xc2972be9577f0000, 0x42db0f6888f49700, 0xc2d551e314f58600, 0xc2c46701dcc43d00, 0x429c414c84d68800, 0x42c5afc99431ba80, 0x42c6f9e7178ddb00
  .quad 0x42d882de614c5b80, 0xc2bd9f7d97a1be00, 0x42cb059a03119e00, 0xc2c60c3b9cf15a80, 0xc2d361fb66528680, 0x42d8fcd07ddd7880, 0xc2ba8b2f6201df00, 0xc2dd88ee4b021dc0
  .quad 0xc2d805794c031340, 0xc2c09c1858963200, 0x42da7ee015f13680, 0x42da0542aff99b40, 0xc2a40a8e2151b200, 0x42b14d377f1d6e00, 0x42dab54b7f2dee00, 0xc2d983bc0143a080
  .quad 0xc2c4aa64e10db780, 0x42ad2baa8b83e000, 0x42d25d3086b954c0, 0x42db823d166f84c0, 0x42b5484bd9fab200, 0x42dd4a42a9c1d080, 0xc2b4fa52eb977900, 0xc2b2ab97972d4200
  .quad 0x42df3ee7cd463c40, 0x42ca0d94d150d000, 0xc2c9f38f3df1f580, 0x42a4eb18dd7d3000, 0xc2c8132d130bf700, 0x42d1f778f50c5740, 0xc2d4c6a3914ac100, 0x42c5e396ae9dcb80
  .quad 0xc2ce792b5d914300, 0xc2cab541c238d700, 0x429f8cf90553bc00, 0xc2d0f44807e3a380, 0xc2a77e3908be0a00, 0xc2c74c8df35db700, 0xc29afcc4c0c32800, 0x42a1be4b8e998200
  .quad 0x42cf7c74ce3ebc00, 0xc2db959405fb2040, 0x42d68f15fe20c500, 0x42dabb833c9d2700, 0x42becf4042125c00, 0x42cc5a271f3b4b80, 0xc2ab19facc397400, 0x42ddfca8919f3f40
  .quad 0xc2d94d330c617ac0, 0xc2cee4f37c86e600, 0xc2c9173ded873780, 0xc2be010f6dfe2900, 0xc2caccd593212b00, 0xc2d4e62aa7648240, 0x42d4b206e3021bc0, 0xc2d78ea9b9cdec00
  .quad 0xc2cb5e06b0142e80, 0xc2df3792ee78a800, 0x42da185799fb8880, 0x42d3d3b67db5f500, 0xc2da35659b612dc0, 0xc2d2d427c87174c0, 0x42c481f4baae5f00, 0x42dfe8d1e1a99e80
  .quad 0xc2c05685c2e7fd80, 0xc2d0f8e14f828580, 0x42c5dbe58d042280, 0x42db5aa3e2978a00, 0xc2c54644a3bf1700, 0xc2d9b7256dd00840, 0xc2bc4bb8a046ae00, 0x42c706f23a718600
  .quad 0x42c73bb9f8292180, 0x42ddd67642f79700, 0xc2c8979d70b17e00, 0xc2da72afbfaf6780, 0xc2a8bef6f442e400, 0xc2c77d4a64674600, 0x42da88fb5b23f600, 0x42c4b00e3adf6200
  .quad 0xc2d7236ea81e1400, 0x42bdef9c9da99900, 0x42d1f393c90a0f80, 0x42c2d740fdbf3200, 0x42cac4266fa5a480, 0xc2de7ad6d9993700, 0xc2d2ff187d32c9c0, 0xc2adbe2f9fd7b200
  .quad 0xc2dc9b840df6e680, 0xc2d2b71876b266c0, 0xc2d74c0af08da300, 0xc2b90b3ae4982d00, 0xc2a9a37908dc1600, 0x42ca97eea5e6d900, 0x42c4e2329b6ac280, 0x42be9b2fe801cd00
  .quad 0x42b0e1f234024500, 0x42c82e5dbe40f180, 0xc2b6d5b195015000, 0x42dd0a2e7e8fc100, 0xc2d7ae2b9146acc0, 0x42ad5306df3a2200, 0x42ce0cb60b752c00, 0xc2a6a90f75c43a00
  .quad 0x42d73f06e8d24c00, 0x42bfb046dc2ede00, 0x42cc42d025f82700, 0x42bfe4c49a88e500, 0xc2a48e77771ee400, 0x42cb6941fba01e80, 0x42d178f4532030c0, 0xc2d9aa868f3d7c40
  .quad 0x429cc68b2b125400, 0xc2d5654d9debed80, 0x42cb5d573b256a80, 0x42ce8403b0400a80, 0xc2dec4df52935e40, 0x42c7597ebd62ad80, 0x42d9748a8358a340, 0xc2cb53ec259cfc80
Lu_doubles:
  .quad 0x3ff0000000000000, 0x3ff0000000000000, 0x3ff0000000000000, 0x3ff0000000000000
  .quad 0x4000000000000000, 0x4000000000000000, 0x4000000000000000, 0x4000000000000000
  .quad 0xbff0000000000000, 0xbff0000000000000, 0xbff0000000000000, 0xbff0000000000000
  .quad 0xc000000000000000, 0xc000000000000000, 0xc000000000000000, 0xc000000000000000
  .quad 0x4010000000000000, 0x4010000000000000, 0x4010000000000000, 0x4010000000000000
  .quad 0x10101010101, 0x10101010101, 0x10101010101, 0x10101010101
  .quad 0x10204081020, 0x10204081020, 0x10204081020, 0x10204081020
  .quad 0x4668000000000000, 0x4668000000000000, 0x4668000000000000, 0x4668000000000000
  .quad 0x4668000000000003, 0x4668000000000003, 0x4668000000000003, 0x4668000000000003
  .quad 0x8080010080808080, 0x8080010080808080, 0x8080010080808080, 0x8080010080808080
  .quad 0x8080010080808080, 0x8080090880808080, 0x8080010080808080, 0x8080090880808080
  .quad 0x2d20e95800000000, 0x2d20e95800000000, 0x2d20e95800000000, 0x2d20e95800000000
  .quad 0x4338000000000000, 0x4338000000000000, 0x4338000000000000, 0x4338000000000000
  .quad 0x16b85fd000000000, 0x16b85fd000000000, 0x16b85fd000000000, 0x16b85fd000000000
  .quad 0x4338780000000800, 0x4338780000000800, 0x4338780000000800, 0x4338780000000800
  .quad 0x6710845820300000, 0x6710845820300000, 0x6710845820300000, 0x6710845820300000
  .quad 0x4338800000000800, 0x4338800000000800, 0x4338800000000800, 0x4338800000000800
  .quad 0x760913d0a9b80000, 0x760913d0a9b80000, 0x760913d0a9b80000, 0x760913d0a9b80000
  .quad 0x4338880000001000, 0x4338880000001000, 0x4338880000001000, 0x4338880000001000
  .quad 0xc65f98c013100000, 0xc65f98c013100000, 0xc65f98c013100000, 0xc65f98c013100000
  .quad 0x4d105f8f56480000, 0x4d105f8f56480000, 0x4d105f8f56480000, 0x4d105f8f56480000
  .quad 0x3a004fd7ccc00000, 0x3a004fd7ccc00000, 0x3a004fd7ccc00000, 0x3a004fd7ccc00000
  .quad 0x1a0fd96000000000, 0x1a0fd96000000000, 0x1a0fd96000000000, 0x1a0fd96000000000
  .quad 0x4638000000000000, 0x4638000000000000, 0x4638000000000000, 0x4638000000000000
  .quad 0xbeefffffffe00000, 0xbeefffffffe00000, 0xbeefffffffe00000, 0xbeefffffffe00000
  .quad 0x3cf0000000000000, 0x3cf0000000000000, 0x3cf0000000000000, 0x3cf0000000000000
  .quad 0x3ef0000000100000, 0x3ef0000000100000, 0x3ef0000000100000, 0x3ef0000000100000
  .quad 0x4008000000000000, 0x4008000000000000, 0x4008000000000000, 0x4008000000000000
  .quad 0xc008000000000000, 0xc008000000000000, 0xc008000000000000, 0xc008000000000000
  .quad 0x0, 0x0, 0x3ff0000000000000, 0x0
  .quad 0x0, 0xbff0000000000000, 0x0, 0x0
  .quad 0x3ff0000000000000, 0x0, 0x0, 0x0
  .quad 0x0, 0x3ff0000000000000, 0x0, 0x0
  .quad 0x0, 0x0, 0xbff0000000000000, 0x0
  .quad 0xc000000000000000, 0x0, 0x3ff0000000000000, 0x0
  .quad 0x3ff0000000000000, 0x0, 0x3ff0000000000000, 0x0
  .quad 0x0, 0x3ff0000000000000, 0x0, 0x3ff0000000000000
  .quad 0x0, 0x0, 0x0, 0x4000000000000000
  .quad 0x3ff0000000000000, 0x3ff0000000000000, 0x0, 0x0
  .quad 0xbff0000000000000, 0x0, 0x0, 0x0
  .quad 0x0, 0xc000000000000000, 0x0, 0x0
  .quad 0x0, 0x0, 0x0, 0x3ff0000000000000
  .quad 0x0, 0x0, 0x3ff0000000000000, 0x3ff0000000000000
  .quad 0xc008000000000000, 0x0, 0x0, 0x0
  .quad 0x4000000000000000, 0x0, 0x3ff0000000000000, 0x0
  .quad 0x0, 0x0, 0xbff0000000000000, 0xbff0000000000000
  .quad 0x0, 0x4000000000000000, 0x3ff0000000000000, 0x0
  .quad 0x0, 0x4000000000000000, 0x0, 0x0
  .quad 0x3ff0000000000000, 0x0, 0x4010000000000000, 0x0
  .quad 0x0, 0x0, 0xc008000000000000, 0x0
  .quad 0x4000000000000000, 0xbff0000000000000, 0x0, 0x3ff0000000000000
  .quad 0x3ff0000000000000, 0xbff0000000000000, 0xbff0000000000000, 0xbff0000000000000
  .quad 0x0, 0x3ff0000000000000, 0x3ff0000000000000, 0x3ff0000000000000
  .quad 0x0, 0xc008000000000000, 0xc008000000000000, 0xc008000000000000
  .quad 0x3ff0000000000000, 0x0, 0x0, 0x3ff0000000000000
  .quad 0xbff0000000000000, 0x0, 0x0, 0xbff0000000000000
  .quad 0x0, 0x3ff0000000000000, 0xbff0000000000000, 0x0
  .quad 0xc000000000000000, 0x0, 0x0, 0x0
  .quad 0x0, 0x0, 0xbff0000000000000, 0x3ff0000000000000
  .quad 0xbff0000000000000, 0x0, 0x0, 0x3ff0000000000000
  .quad 0xc008000000000000, 0x0, 0xc008000000000000, 0x0
  .quad 0x0, 0x0, 0x4008000000000000, 0x0
  .quad 0x3ff0000000000000, 0x0, 0xc000000000000000, 0x0
  .quad 0x4010000000000000, 0x4010000000000000, 0x0, 0x0
  .quad 0x0, 0x0, 0x4000000000000000, 0x0
  .quad 0x4330000000000000, 0x4330000000000000, 0x4330000000000000, 0x4330000000000000
  .quad 0x0, 0x4008000000000000, 0x0, 0x0
  .quad 0x0, 0xc008000000000000, 0x0, 0x0
  .quad 0x0, 0x0, 0x4010000000000000, 0x0
  .quad 0x4008000000000000, 0x0, 0x0, 0x0
  .quad 0x0, 0x3ff0000000000000, 0x3ff0000000000000, 0x0
  .quad 0x4000000000000000, 0x3ff0000000000000, 0x0, 0x0
  .quad 0x4000000000000000, 0x4000000000000000, 0x0, 0x4000000000000000
  .quad 0xbff0000000000000, 0xbff0000000000000, 0x0, 0xbff0000000000000
  .quad 0x3ff0000000000000, 0x0, 0xbff0000000000000, 0x4018000000000000
  .quad 0x0, 0xbff0000000000000, 0xbff0000000000000, 0x3ff0000000000000
  .quad 0x3ff0000000000000, 0x3ff0000000000000, 0x3ff0000000000000, 0x0
  .quad 0x3ff0000000000000, 0x3ff0000000000000, 0x0, 0x3ff0000000000000
  .quad 0x4028000000000000, 0x4028000000000000, 0x4028000000000000, 0x4028000000000000
  .quad 0x4018000000000000, 0x4018000000000000, 0x4018000000000000, 0x4018000000000000
  .quad 0xc018000000000000, 0xc018000000000000, 0xc018000000000000, 0xc018000000000000
  .quad 0xc010000000000000, 0xc010000000000000, 0xc010000000000000, 0xc010000000000000
