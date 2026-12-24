#include "fastp_asm.h"
FASTP_TEXT cut_text
  .p2align 4
Lu_avx2lanes521sqr:
  vmovdqu 128(%rsi), %ymm0
  vmovdqu 32(%rsi), %ymm1
  vmovshdup %ymm1, %ymm2
  vmovdqu 224(%rsi), %ymm3
  vpmuldq %ymm3, %ymm3, %ymm4
  vpaddd %ymm0, %ymm0, %ymm5
  vmovshdup %ymm3, %ymm6
  vpmuldq %ymm5, %ymm2, %ymm7
  vpaddd %ymm1, %ymm1, %ymm8
  vpmuldq %ymm0, %ymm0, %ymm9
  vmovshdup %ymm0, %ymm10
  vpmuldq %ymm8, %ymm3, %ymm11
  vpmuldq %ymm8, %ymm6, %ymm12
  vpaddd %ymm3, %ymm3, %ymm13
  vpaddq %ymm9, %ymm11, %ymm9
  vpmuldq %ymm8, %ymm10, %ymm11
  vpmuldq %ymm8, %ymm2, %ymm14
  vpaddq %ymm7, %ymm11, %ymm7
  vpmuldq %ymm1, %ymm1, %ymm1
  vpaddq %ymm4, %ymm7, %ymm4
  vpaddd %ymm6, %ymm6, %ymm7
  vpmuldq %ymm6, %ymm7, %ymm6
  vpaddq %ymm6, %ymm4, %ymm4
  vpmuldq %ymm13, %ymm2, %ymm6
  vpmuldq %ymm5, %ymm3, %ymm3
  vpmuldq %ymm5, %ymm7, %ymm11
  vpmuldq %ymm5, %ymm10, %ymm5
  vpaddq %ymm3, %ymm14, %ymm3
  vpaddq %ymm5, %ymm12, %ymm5
  vpaddq %ymm11, %ymm1, %ymm1
  vmovdqu %ymm4, 3136(%r14)
  vpmuldq %ymm8, %ymm0, %ymm0
  vpaddd %ymm10, %ymm10, %ymm4
  vpaddd %ymm2, %ymm2, %ymm8
  vpmuldq %ymm13, %ymm4, %ymm11
  vmovdqu 96(%rsi), %ymm12
  vpmuldq %ymm10, %ymm4, %ymm10
  vpmuldq %ymm8, %ymm4, %ymm14
  vpmuldq %ymm4, %ymm7, %ymm4
  vpaddq %ymm6, %ymm5, %ymm5
  vpmuldq %ymm2, %ymm8, %ymm2
  vpmuldq %ymm8, %ymm7, %ymm6
  vpaddq %ymm6, %ymm9, %ymm6
  vpaddd %ymm12, %ymm12, %ymm8
  vmovshdup %ymm12, %ymm9
  vpmuldq %ymm8, %ymm9, %ymm15
  vpaddq %ymm10, %ymm6, %ymm6
  vpmuldq %ymm13, %ymm7, %ymm7
  vpaddq %ymm11, %ymm1, %ymm1
  vpaddq %ymm4, %ymm3, %ymm3
  vmovdqu %ymm5, 3232(%r14)
  vpaddq %ymm7, %ymm0, %ymm0
  vmovdqu 0(%rsi), %ymm4
  vpmuldq %ymm4, %ymm4, %ymm5
  vpmuldq %ymm12, %ymm12, %ymm7
  vpaddd %ymm4, %ymm4, %ymm10
  vmovdqu 192(%rsi), %ymm11
  vmovdqu %ymm6, 2944(%r14)
  vmovshdup %ymm4, %ymm4
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq %ymm14, %ymm0, %ymm0
  vmovshdup %ymm11, %ymm2
  vpmuldq %ymm11, %ymm11, %ymm6
  vmovdqu %ymm0, 2848(%r14)
  vpaddd %ymm2, %ymm2, %ymm0
  vpmuldq %ymm10, %ymm9, %ymm13
  vpmuldq %ymm8, %ymm4, %ymm14
  vpaddq %ymm14, %ymm13, %ymm13
  vpmuldq %ymm10, %ymm11, %ymm14
  vpaddq %ymm7, %ymm14, %ymm7
  vpmuldq %ymm8, %ymm11, %ymm14
  vmovdqu %ymm1, 2752(%r14)
  vpmuldq %ymm2, %ymm0, %ymm1
  vpmuldq %ymm10, %ymm2, %ymm2
  vpaddq %ymm15, %ymm2, %ymm2
  vpmuldq %ymm10, %ymm4, %ymm15
  vpaddd %ymm11, %ymm11, %ymm11
  vpmuldq %ymm10, %ymm12, %ymm10
  vpmuldq %ymm8, %ymm0, %ymm8
  vpaddd %ymm4, %ymm4, %ymm12
  vpaddq %ymm14, %ymm15, %ymm14
  vpmuldq %ymm11, %ymm4, %ymm15
  vpaddq %ymm15, %ymm2, %ymm2
  vpaddq %ymm6, %ymm13, %ymm6
  vpaddq %ymm8, %ymm5, %ymm5
  vpaddd %ymm9, %ymm9, %ymm8
  vpmuldq %ymm9, %ymm8, %ymm9
  vpmuldq %ymm12, %ymm0, %ymm13
  vpaddq %ymm13, %ymm7, %ymm7
  vpmuldq %ymm11, %ymm8, %ymm13
  vpbroadcastq Lu_constants+232(%rip), %ymm15
  vpaddq %ymm13, %ymm5, %ymm5
  vpaddq %ymm9, %ymm7, %ymm7
  vmovdqu 160(%rsi), %ymm9
  vpaddq %ymm15, %ymm2, %ymm2
  vpaddq %ymm1, %ymm6, %ymm1
  vpmuldq %ymm11, %ymm0, %ymm6
  vpaddq %ymm6, %ymm10, %ymm6
  vpmuldq %ymm8, %ymm0, %ymm0
  vpaddq %ymm15, %ymm1, %ymm1
  vpaddq 3232(%r14), %ymm2, %ymm10
  vmovdqu 64(%rsi), %ymm11
  vmovdqu %ymm1, 3104(%r14)
  vpaddq %ymm0, %ymm14, %ymm0
  vmovdqu %ymm2, 3200(%r14)
  vpaddq %ymm15, %ymm0, %ymm0
  vmovdqu %ymm10, 3264(%r14)
  vpaddq %ymm15, %ymm7, %ymm2
  vpmuldq %ymm12, %ymm8, %ymm7
  vpaddq %ymm7, %ymm6, %ymm6
  vpmuldq %ymm4, %ymm12, %ymm4
  vpaddd %ymm9, %ymm9, %ymm7
  vmovshdup %ymm9, %ymm8
  vmovshdup %ymm11, %ymm10
  vmovdqu %ymm2, 2912(%r14)
  vpaddd %ymm11, %ymm11, %ymm12
  vpmuldq %ymm9, %ymm9, %ymm13
  vpmuldq %ymm7, %ymm8, %ymm14
  vmovdqu %ymm3, 3040(%r14)
  vpaddq %ymm15, %ymm6, %ymm3
  vpaddq 3040(%r14), %ymm0, %ymm6
  vmovdqu %ymm3, 2816(%r14)
  vpaddq 2848(%r14), %ymm3, %ymm3
  vpaddq 3136(%r14), %ymm1, %ymm1
  vpmuldq %ymm11, %ymm11, %ymm11
  vpaddq %ymm4, %ymm5, %ymm4
  vpaddq %ymm15, %ymm4, %ymm4
  vpmuldq %ymm12, %ymm8, %ymm5
  vpmuldq %ymm12, %ymm9, %ymm9
  vmovdqu 256(%rsi), %ymm15
  vmovdqu %ymm0, 3008(%r14)
  vmovdqu %ymm6, 3072(%r14)
  vmovdqu %ymm1, 3168(%r14)
  vpaddq 2944(%r14), %ymm2, %ymm0
  vpmuldq %ymm7, %ymm10, %ymm1
  vpaddq %ymm1, %ymm5, %ymm1
  vmovdqu %ymm0, 2976(%r14)
  vpmuldq %ymm15, %ymm15, %ymm0
  vpmuldq %ymm12, %ymm15, %ymm2
  vpaddq 2752(%r14), %ymm4, %ymm5
  vmovdqu %ymm5, 2784(%r14)
  vmovshdup %ymm15, %ymm5
  vpmuldq %ymm12, %ymm5, %ymm6
  vmovdqu %ymm4, 2720(%r14)
  vpaddd %ymm5, %ymm5, %ymm4
  vpmuldq %ymm5, %ymm4, %ymm5
  vpaddq %ymm0, %ymm1, %ymm0
  vpaddd %ymm15, %ymm15, %ymm1
  vpaddq %ymm13, %ymm2, %ymm2
  vpmuldq %ymm1, %ymm4, %ymm13
  vpmuldq %ymm7, %ymm15, %ymm15
  vmovdqu %ymm3, 2880(%r14)
  vpaddd %ymm8, %ymm8, %ymm3
  vpmuldq %ymm12, %ymm10, %ymm12
  vpaddq %ymm15, %ymm12, %ymm12
  vpaddq %ymm5, %ymm0, %ymm0
  vpaddq %ymm13, %ymm9, %ymm5
  vpaddq %ymm14, %ymm6, %ymm6
  vpmuldq %ymm1, %ymm10, %ymm9
  vpmuldq %ymm3, %ymm4, %ymm13
  vpaddq %ymm13, %ymm12, %ymm12
  vpmuldq %ymm7, %ymm4, %ymm7
  vpaddd %ymm10, %ymm10, %ymm13
  vpaddq 3136(%r14), %ymm0, %ymm14
  vpmuldq %ymm13, %ymm4, %ymm4
  vmovdqu 32(%rsi), %ymm15
  vpaddq 3200(%r14), %ymm14, %ymm14
  vmovdqu %ymm14, 3200(%r14)
  vpmuldq %ymm1, %ymm3, %ymm1
  vpaddq %ymm9, %ymm6, %ymm6
  vmovdqu 128(%rsi), %ymm9
  vmovdqu 224(%rsi), %ymm14
  vpsubd 64(%rsi), %ymm15, %ymm15
  vpaddq %ymm4, %ymm2, %ymm2
  vpmuldq %ymm8, %ymm3, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpaddq %ymm7, %ymm11, %ymm4
  vpmuldq %ymm13, %ymm3, %ymm3
  vpsubd 160(%rsi), %ymm9, %ymm7
  vpmuldq %ymm10, %ymm13, %ymm8
  vpaddq 3168(%r14), %ymm0, %ymm9
  vpaddq %ymm1, %ymm4, %ymm1
  vpaddq %ymm8, %ymm1, %ymm1
  vmovshdup %ymm15, %ymm4
  vpaddq %ymm6, %ymm6, %ymm8
  vpaddq 2752(%r14), %ymm1, %ymm10
  vpaddq 3232(%r14), %ymm6, %ymm11
  vpaddq 2784(%r14), %ymm8, %ymm8
  vpaddq 3168(%r14), %ymm12, %ymm13
  vmovdqu %ymm9, 3168(%r14)
  vpsubd 256(%rsi), %ymm14, %ymm9
  vpaddq 2944(%r14), %ymm2, %ymm14
  vmovdqu %ymm8, 2752(%r14)
  vpaddq 3008(%r14), %ymm14, %ymm8
  vpaddq 3264(%r14), %ymm0, %ymm0
  vpaddq 3264(%r14), %ymm6, %ymm6
  vmovdqu %ymm8, 3008(%r14)
  vpaddq 3040(%r14), %ymm12, %ymm8
  vpaddq 3072(%r14), %ymm2, %ymm14
  vpaddq 3104(%r14), %ymm8, %ymm8
  vpaddq 2976(%r14), %ymm2, %ymm2
  vmovdqu %ymm8, 3104(%r14)
  vmovdqu %ymm6, 3264(%r14)
  vpaddq 2784(%r14), %ymm1, %ymm6
  vpaddq 2880(%r14), %ymm1, %ymm1
  vmovdqu %ymm0, 3232(%r14)
  vpaddq 2816(%r14), %ymm10, %ymm0
  vpaddd %ymm15, %ymm15, %ymm8
  vpaddq %ymm3, %ymm5, %ymm3
  vpaddq 2848(%r14), %ymm3, %ymm5
  vpaddq 2912(%r14), %ymm5, %ymm5
  vmovdqu %ymm5, 2912(%r14)
  vpaddq 2976(%r14), %ymm3, %ymm5
  vmovdqu %ymm5, 2944(%r14)
  vmovshdup %ymm9, %ymm5
  vpmuldq %ymm7, %ymm7, %ymm10
  vmovdqu %ymm2, 2976(%r14)
  vpaddq 2880(%r14), %ymm3, %ymm2
  vmovdqu %ymm0, 2816(%r14)
  vmovshdup %ymm7, %ymm0
  vpmuldq %ymm8, %ymm0, %ymm3
  vmovdqu %ymm14, 3040(%r14)
  vmovdqu %ymm2, 2880(%r14)
  vmovdqu 3200(%r14), %ymm2
  vmovdqu %ymm6, 2784(%r14)
  vpaddd %ymm7, %ymm7, %ymm6
  vpmuldq %ymm15, %ymm15, %ymm14
  vpmuldq %ymm6, %ymm4, %ymm15
  vpsubq %ymm3, %ymm2, %ymm2
  vpmuldq %ymm8, %ymm7, %ymm3
  vpmuldq %ymm9, %ymm9, %ymm7
  vpsubq %ymm15, %ymm2, %ymm2
  vpaddd %ymm5, %ymm5, %ymm15
  vpsubq %ymm7, %ymm2, %ymm2
  vpmuldq %ymm5, %ymm15, %ymm7
  vpsubq %ymm7, %ymm2, %ymm2
  vmovdqu 3008(%r14), %ymm7
  vmovdqu %ymm2, 3200(%r14)
  vpaddq %ymm11, %ymm11, %ymm2
  vpmuldq %ymm8, %ymm5, %ymm5
  vmovdqu %ymm13, 3136(%r14)
  vmovdqu 3104(%r14), %ymm11
  vpmuldq %ymm8, %ymm9, %ymm13
  vpaddq 2720(%r14), %ymm2, %ymm2
  vpsubq %ymm13, %ymm7, %ymm7
  vpmuldq %ymm6, %ymm0, %ymm13
  vpaddq %ymm13, %ymm5, %ymm5
  vpsubq %ymm10, %ymm7, %ymm7
  vpaddd %ymm9, %ymm9, %ymm10
  vmovdqu 0(%rsi), %ymm13
  vmovdqu %ymm2, 2720(%r14)
  vpmuldq %ymm10, %ymm4, %ymm2
  vpaddq %ymm2, %ymm5, %ymm2
  vpmuldq %ymm8, %ymm4, %ymm5
  vpsubq %ymm5, %ymm11, %ymm5
  vmovdqu 2816(%r14), %ymm8
  vpaddd %ymm0, %ymm0, %ymm11
  vpsubq %ymm14, %ymm8, %ymm8
  vpaddd %ymm4, %ymm4, %ymm14
  vpmuldq %ymm6, %ymm9, %ymm9
  vpsubq %ymm9, %ymm5, %ymm5
  vpmuldq %ymm6, %ymm15, %ymm6
  vpsubq %ymm6, %ymm8, %ymm6
  vpmuldq %ymm4, %ymm14, %ymm4
  vpsubd 32(%rsi), %ymm13, %ymm8
  vpmuldq %ymm14, %ymm15, %ymm9
  vpmuldq %ymm0, %ymm11, %ymm0
  vmovdqu 2720(%r14), %ymm13
  vmovdqu %ymm1, 2848(%r14)
  vmovdqu 192(%rsi), %ymm1
  vpaddq %ymm2, %ymm2, %ymm2
  vpsubq %ymm9, %ymm7, %ymm7
  vpmuldq %ymm10, %ymm15, %ymm9
  vpmuldq %ymm10, %ymm11, %ymm10
  vpsubq %ymm0, %ymm7, %ymm0
  vpsubq %ymm10, %ymm6, %ymm6
  vmovdqu 192(%rsi), %ymm7
  vpmuldq %ymm14, %ymm11, %ymm10
  vpsubd 224(%rsi), %ymm1, %ymm1
  vmovdqu 2912(%r14), %ymm14
  vpsubd 256(%rsi), %ymm7, %ymm7
  vpsubq %ymm2, %ymm13, %ymm2
  vpmuldq %ymm11, %ymm15, %ymm11
  vpsubq %ymm3, %ymm14, %ymm3
  vpsubq %ymm9, %ymm3, %ymm3
  vpsubq %ymm10, %ymm3, %ymm3
  vmovdqu 96(%rsi), %ymm9
  vmovdqu %ymm0, 3008(%r14)
  vpaddd %ymm8, %ymm8, %ymm0
  vpmuldq %ymm0, %ymm1, %ymm10
  vmovdqu 2944(%r14), %ymm13
  vmovdqu 3040(%r14), %ymm14
  vpsubq %ymm10, %ymm13, %ymm10
  vpmuldq %ymm8, %ymm8, %ymm13
  vpsubd 128(%rsi), %ymm9, %ymm9
  vmovdqu %ymm2, 2720(%r14)
  vpmuldq %ymm9, %ymm9, %ymm2
  vpsubq %ymm11, %ymm5, %ymm5
  vpaddd %ymm9, %ymm9, %ymm11
  vmovdqu %ymm5, 3104(%r14)
  vmovdqu %ymm3, 2912(%r14)
  vpmuldq %ymm11, %ymm1, %ymm3
  vpaddq 3072(%r14), %ymm12, %ymm5
  vpsubq %ymm2, %ymm10, %ymm2
  vmovshdup %ymm8, %ymm8
  vmovshdup %ymm9, %ymm10
  vpmuldq %ymm0, %ymm10, %ymm12
  vmovdqu %ymm5, 3072(%r14)
  vpsubq %ymm4, %ymm6, %ymm4
  vpmuldq %ymm11, %ymm8, %ymm5
  vpmuldq %ymm0, %ymm8, %ymm6
  vmovdqu 3232(%r14), %ymm15
  vpsubq %ymm6, %ymm14, %ymm6
  vmovdqu 3136(%r14), %ymm14
  vmovdqu %ymm4, 2816(%r14)
  vmovshdup %ymm1, %ymm4
  vpsubq %ymm12, %ymm14, %ymm12
  vpmuldq %ymm0, %ymm9, %ymm9
  vpsubq %ymm3, %ymm6, %ymm3
  vpmuldq %ymm0, %ymm4, %ymm0
  vpmuldq %ymm11, %ymm10, %ymm6
  vpsubq %ymm0, %ymm15, %ymm0
  vpsubq %ymm5, %ymm12, %ymm5
  vpaddd %ymm1, %ymm1, %ymm12
  vmovdqu 2848(%r14), %ymm14
  vpsubq %ymm6, %ymm0, %ymm0
  vpaddd %ymm4, %ymm4, %ymm6
  vpmuldq %ymm4, %ymm6, %ymm4
  vpmuldq %ymm1, %ymm1, %ymm1
  vpsubq %ymm9, %ymm14, %ymm9
  vmovdqu 2752(%r14), %ymm14
  vpmuldq %ymm12, %ymm6, %ymm15
  vpmuldq %ymm11, %ymm6, %ymm11
  vpsubq %ymm15, %ymm9, %ymm9
  vpmuldq %ymm12, %ymm8, %ymm15
  vpsubq %ymm15, %ymm0, %ymm0
  vpsubq %ymm1, %ymm5, %ymm1
  vpsubq %ymm4, %ymm1, %ymm1
  vmovdqu 0(%rsi), %ymm4
  vpsubd 64(%rsi), %ymm4, %ymm4
  vpaddd %ymm10, %ymm10, %ymm5
  vpsubq %ymm13, %ymm14, %ymm13
  vpmuldq %ymm12, %ymm5, %ymm12
  vpaddd %ymm8, %ymm8, %ymm14
  vpsubq %ymm11, %ymm13, %ymm11
  vmovdqu 96(%rsi), %ymm13
  vmovdqu %ymm1, 3136(%r14)
  vpaddd %ymm4, %ymm4, %ymm1
  vpmuldq %ymm14, %ymm5, %ymm15
  vpsubq %ymm15, %ymm9, %ymm9
  vpmuldq %ymm14, %ymm6, %ymm15
  vpsubq %ymm15, %ymm2, %ymm2
  vmovdqu %ymm0, 3232(%r14)
  vpsubd 160(%rsi), %ymm13, %ymm0
  vmovshdup %ymm7, %ymm13
  vpmuldq %ymm5, %ymm6, %ymm6
  vpmuldq %ymm1, %ymm7, %ymm15
  vpsubq %ymm6, %ymm3, %ymm3
  vmovdqu 2976(%r14), %ymm6
  vpmuldq %ymm8, %ymm14, %ymm8
  vpmuldq %ymm10, %ymm5, %ymm5
  vmovdqu 3264(%r14), %ymm10
  vpaddd %ymm0, %ymm0, %ymm14
  vpsubq %ymm5, %ymm2, %ymm2
  vmovshdup %ymm0, %ymm5
  vpsubq %ymm12, %ymm11, %ymm11
  vpsubq %ymm15, %ymm6, %ymm6
  vpmuldq %ymm1, %ymm13, %ymm12
  vpaddd %ymm7, %ymm7, %ymm15
  vpsubq %ymm12, %ymm10, %ymm10
  vmovdqu %ymm2, 2944(%r14)
  vpsubq %ymm8, %ymm11, %ymm2
  vmovdqu %ymm3, 3040(%r14)
  vpmuldq %ymm0, %ymm0, %ymm3
  vmovdqu %ymm2, 2752(%r14)
  vmovshdup %ymm4, %ymm2
  vpmuldq %ymm4, %ymm4, %ymm4
  vpaddd %ymm2, %ymm2, %ymm8
  vpmuldq %ymm14, %ymm5, %ymm11
  vpsubq %ymm3, %ymm6, %ymm3
  vpsubq %ymm11, %ymm10, %ymm6
  vpmuldq %ymm15, %ymm2, %ymm10
  vpaddd %ymm13, %ymm13, %ymm11
  vpsubq %ymm10, %ymm6, %ymm6
  vmovdqu %ymm6, 3264(%r14)
  vmovdqu 2880(%r14), %ymm6
  vmovdqu %ymm9, 2848(%r14)
  vpmuldq %ymm8, %ymm11, %ymm9
  vpaddd %ymm5, %ymm5, %ymm10
  vpsubq %ymm9, %ymm3, %ymm3
  vpmuldq %ymm5, %ymm10, %ymm9
  vpsubq %ymm9, %ymm3, %ymm3
  vmovdqu %ymm3, 2976(%r14)
  vmovdqu 3072(%r14), %ymm3
  vpmuldq %ymm1, %ymm0, %ymm0
  vpmuldq %ymm1, %ymm5, %ymm5
  vmovdqu 2784(%r14), %ymm9
  vpsubq %ymm4, %ymm9, %ymm4
  vpmuldq %ymm14, %ymm2, %ymm9
  vpmuldq %ymm1, %ymm2, %ymm1
  vpsubq %ymm0, %ymm6, %ymm0
  vpmuldq %ymm14, %ymm11, %ymm6
  vpmuldq %ymm14, %ymm7, %ymm12
  vmovdqu 3168(%r14), %ymm14
  vpsubq %ymm6, %ymm4, %ymm4
  vpsubq %ymm5, %ymm14, %ymm5
  vpmuldq %ymm7, %ymm7, %ymm6
  vpmuldq %ymm15, %ymm10, %ymm7
  vpsubq %ymm1, %ymm3, %ymm1
  vpmuldq %ymm8, %ymm10, %ymm3
  vpmuldq %ymm10, %ymm11, %ymm10
  vpmuldq %ymm2, %ymm8, %ymm2
  vpsubq %ymm7, %ymm4, %ymm4
  vpmuldq %ymm15, %ymm11, %ymm7
  vpsubq %ymm2, %ymm4, %ymm2
  vpmuldq %ymm13, %ymm11, %ymm4
  vpsubq %ymm12, %ymm1, %ymm1
  vpsubq %ymm7, %ymm0, %ymm0
  vmovdqu %ymm2, 2784(%r14)
  vpsubq %ymm3, %ymm0, %ymm0
  vpsubq %ymm10, %ymm1, %ymm1
  vmovdqu %ymm0, 2880(%r14)
  vpsubq %ymm9, %ymm5, %ymm0
  vmovdqu %ymm1, 3072(%r14)
  vpsubq %ymm6, %ymm0, %ymm0
  vpsubq %ymm4, %ymm0, %ymm0
  vmovdqu %ymm0, 3168(%r14)
  jmp Lu_avx2lanes521mul_carries
  .p2align 4
Lu_avx2lanes521mul:
  vmovdqu 128(%rsi), %ymm0
  vmovshdup %ymm0, %ymm1
  vpaddd %ymm0, %ymm1, %ymm1
  vmovdqu 128(%rdx), %ymm2
  vmovdqu 224(%rdx), %ymm3
  vmovdqu 32(%rsi), %ymm4
  vmovshdup %ymm4, %ymm5
  vmovshdup %ymm3, %ymm6
  vpmuldq %ymm2, %ymm1, %ymm7
  vpaddd %ymm6, %ymm6, %ymm8
  vmovdqu 224(%rsi), %ymm9
  vmovshdup %ymm9, %ymm10
  vpaddd %ymm4, %ymm5, %ymm5
  vmovdqu 32(%rdx), %ymm11
  vpmuldq %ymm2, %ymm5, %ymm12
  vpaddd %ymm9, %ymm10, %ymm10
  vpmuldq %ymm8, %ymm10, %ymm13
  vpmuldq %ymm3, %ymm5, %ymm14
  vmovshdup %ymm2, %ymm15
  vpmuldq %ymm8, %ymm1, %ymm8
  vpmuldq %ymm11, %ymm1, %ymm1
  vpsubd %ymm2, %ymm15, %ymm2
  vpaddq %ymm12, %ymm1, %ymm1
  vpaddq %ymm13, %ymm1, %ymm1
  vpmuldq %ymm11, %ymm10, %ymm12
  vpaddq %ymm7, %ymm12, %ymm7
  vpaddq %ymm14, %ymm7, %ymm7
  vpmuldq %ymm2, %ymm0, %ymm12
  vpaddd %ymm15, %ymm15, %ymm13
  vpmuldq %ymm11, %ymm5, %ymm5
  vpmuldq %ymm13, %ymm10, %ymm10
  vpaddq %ymm10, %ymm5, %ymm5
  vmovshdup %ymm11, %ymm10
  vpaddq %ymm8, %ymm5, %ymm5
  vpsubd %ymm11, %ymm10, %ymm8
  vpsubd %ymm3, %ymm6, %ymm3
  vpmuldq %ymm8, %ymm9, %ymm11
  vpmuldq %ymm2, %ymm4, %ymm13
  vpaddd %ymm2, %ymm15, %ymm14
  vpmuldq %ymm8, %ymm4, %ymm15
  vpaddq %ymm5, %ymm15, %ymm15
  vpaddq %ymm7, %ymm11, %ymm11
  vpaddq %ymm12, %ymm11, %ymm11
  vpmuldq %ymm8, %ymm0, %ymm12
  vpaddq %ymm1, %ymm12, %ymm12
  vpaddq %ymm13, %ymm12, %ymm12
  vmovshdup %ymm9, %ymm13
  vpaddd %ymm8, %ymm10, %ymm8
  vpmuldq %ymm14, %ymm9, %ymm10
  vpsubq %ymm10, %ymm15, %ymm10
  vmovshdup %ymm0, %ymm15
  vpaddd %ymm3, %ymm6, %ymm6
  vpmuldq %ymm6, %ymm9, %ymm9
  vpsubq %ymm9, %ymm12, %ymm9
  vpmuldq %ymm3, %ymm4, %ymm12
  vpaddq %ymm12, %ymm11, %ymm11
  vpaddd %ymm13, %ymm13, %ymm12
  vpmuldq %ymm8, %ymm13, %ymm13
  vpaddq %ymm13, %ymm7, %ymm7
  vpmuldq %ymm2, %ymm12, %ymm2
  vpmuldq %ymm6, %ymm0, %ymm0
  vpsubq %ymm0, %ymm10, %ymm0
  vmovshdup %ymm4, %ymm4
  vpmuldq %ymm14, %ymm4, %ymm10
  vpmuldq %ymm8, %ymm15, %ymm13
  vpmuldq %ymm8, %ymm4, %ymm8
  vpaddq %ymm8, %ymm5, %ymm5
  vpaddq %ymm13, %ymm1, %ymm1
  vpaddq %ymm10, %ymm1, %ymm1
  vpaddd %ymm15, %ymm15, %ymm8
  vpmuldq %ymm3, %ymm8, %ymm8
  vpsubq %ymm2, %ymm5, %ymm2
  vpsubq %ymm8, %ymm2, %ymm2
  vmovdqu %ymm2, 2752(%r14)
  vmovdqu 192(%rsi), %ymm2
  vmovdqu %ymm11, 3232(%r14)
  vmovdqu 96(%rdx), %ymm5
  vpmuldq %ymm14, %ymm15, %ymm8
  vpmuldq %ymm3, %ymm12, %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovshdup %ymm2, %ymm3
  vmovdqu 0(%rsi), %ymm10
  vmovdqu 96(%rsi), %ymm11
  vmovshdup %ymm11, %ymm12
  vmovshdup %ymm5, %ymm13
  vmovshdup %ymm10, %ymm14
  vpaddq %ymm8, %ymm7, %ymm7
  vmovdqu %ymm9, 3136(%r14)
  vpmuldq %ymm6, %ymm4, %ymm4
  vpaddd %ymm2, %ymm3, %ymm3
  vpaddq %ymm4, %ymm7, %ymm4
  vmovdqu %ymm1, 2848(%r14)
  vpaddd %ymm13, %ymm13, %ymm1
  vmovdqu %ymm4, 2944(%r14)
  vpaddd %ymm11, %ymm12, %ymm4
  vmovdqu 192(%rdx), %ymm6
  vpmuldq %ymm5, %ymm4, %ymm7
  vpaddd %ymm10, %ymm14, %ymm8
  vpmuldq %ymm5, %ymm8, %ymm9
  vpmuldq %ymm6, %ymm8, %ymm12
  vmovdqu %ymm0, 3040(%r14)
  vpmuldq %ymm1, %ymm3, %ymm0
  vpsubd %ymm5, %ymm13, %ymm1
  vmovdqu 0(%rdx), %ymm5
  vpmuldq %ymm5, %ymm3, %ymm14
  vmovshdup %ymm6, %ymm15
  vpmuldq %ymm5, %ymm8, %ymm8
  vpaddq %ymm7, %ymm14, %ymm7
  vpaddq %ymm0, %ymm8, %ymm0
  vpaddd %ymm15, %ymm15, %ymm8
  vpmuldq %ymm8, %ymm3, %ymm3
  vpmuldq %ymm5, %ymm4, %ymm14
  vpaddq %ymm9, %ymm14, %ymm9
  vpaddd %ymm1, %ymm13, %ymm13
  vpaddq %ymm12, %ymm7, %ymm7
  vmovshdup %ymm5, %ymm12
  vpmuldq %ymm8, %ymm4, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpsubd %ymm5, %ymm12, %ymm4
  vpmuldq %ymm4, %ymm11, %ymm5
  vpaddq %ymm3, %ymm9, %ymm3
  vpmuldq %ymm4, %ymm10, %ymm8
  vpsubd %ymm6, %ymm15, %ymm6
  vpaddd %ymm6, %ymm15, %ymm9
  vpmuldq %ymm1, %ymm11, %ymm14
  vpmuldq %ymm4, %ymm2, %ymm15
  vpaddq %ymm7, %ymm15, %ymm15
  vpaddq %ymm14, %ymm15, %ymm14
  vpaddq %ymm3, %ymm5, %ymm5
  vpaddq %ymm0, %ymm8, %ymm8
  vpaddd %ymm4, %ymm12, %ymm4
  vpmuldq %ymm13, %ymm2, %ymm12
  vpsubq %ymm12, %ymm8, %ymm8
  vmovshdup %ymm11, %ymm12
  vpmuldq %ymm9, %ymm11, %ymm11
  vpsubq %ymm11, %ymm8, %ymm8
  vpmuldq %ymm1, %ymm10, %ymm11
  vmovshdup %ymm10, %ymm15
  vpaddq %ymm11, %ymm5, %ymm5
  vmovshdup %ymm2, %ymm11
  vpmuldq %ymm9, %ymm2, %ymm2
  vpsubq %ymm2, %ymm5, %ymm2
  vpmuldq %ymm6, %ymm10, %ymm5
  vpmuldq %ymm4, %ymm11, %ymm10
  vpaddq %ymm10, %ymm7, %ymm7
  vpmuldq %ymm4, %ymm12, %ymm10
  vpaddq %ymm5, %ymm14, %ymm5
  vpaddq %ymm10, %ymm3, %ymm3
  vpmuldq %ymm13, %ymm15, %ymm10
  vpaddq %ymm10, %ymm3, %ymm3
  vpmuldq %ymm13, %ymm12, %ymm10
  vpaddq %ymm10, %ymm7, %ymm7
  vpaddd %ymm11, %ymm11, %ymm10
  vpmuldq %ymm4, %ymm15, %ymm4
  vpaddd %ymm12, %ymm12, %ymm11
  vpaddq %ymm4, %ymm0, %ymm0
  vpbroadcastq Lu_constants+232(%rip), %ymm4
  vpmuldq %ymm9, %ymm15, %ymm9
  vmovdqu 256(%rsi), %ymm12
  vpmuldq %ymm6, %ymm10, %ymm13
  vpaddq %ymm9, %ymm7, %ymm7
  vpaddq %ymm4, %ymm2, %ymm2
  vpaddq %ymm4, %ymm7, %ymm7
  vmovdqu %ymm7, 2912(%r14)
  vpmuldq %ymm6, %ymm11, %ymm6
  vmovdqu 64(%rsi), %ymm9
  vmovshdup %ymm9, %ymm11
  vpmuldq %ymm1, %ymm10, %ymm1
  vmovdqu 160(%rdx), %ymm10
  vpsubq %ymm13, %ymm3, %ymm3
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq 2848(%r14), %ymm3, %ymm13
  vpsubq %ymm1, %ymm0, %ymm0
  vpaddq %ymm4, %ymm5, %ymm1
  vmovdqu %ymm1, 3200(%r14)
  vpsubq %ymm6, %ymm0, %ymm0
  vpaddq 2944(%r14), %ymm7, %ymm5
  vmovdqu 64(%rdx), %ymm6
  vmovdqu 160(%rsi), %ymm7
  vmovdqu %ymm5, 2976(%r14)
  vmovdqu %ymm2, 3104(%r14)
  vmovshdup %ymm12, %ymm5
  vmovdqu %ymm3, 2816(%r14)
  vmovshdup %ymm10, %ymm3
  vmovdqu %ymm13, 2880(%r14)
  vpaddq %ymm4, %ymm0, %ymm0
  vmovshdup %ymm7, %ymm13
  vpaddd %ymm12, %ymm5, %ymm5
  vpaddd %ymm9, %ymm11, %ymm11
  vpaddd %ymm7, %ymm13, %ymm13
  vpmuldq %ymm10, %ymm13, %ymm14
  vpaddq 3136(%r14), %ymm2, %ymm2
  vmovdqu %ymm0, 2720(%r14)
  vpaddq 2752(%r14), %ymm0, %ymm0
  vpaddq %ymm4, %ymm8, %ymm4
  vpmuldq %ymm6, %ymm5, %ymm8
  vpmuldq %ymm10, %ymm11, %ymm15
  vpaddq 3232(%r14), %ymm1, %ymm1
  vmovdqu %ymm0, 2784(%r14)
  vpaddd %ymm3, %ymm3, %ymm0
  vmovdqu %ymm1, 3264(%r14)
  vpmuldq %ymm6, %ymm13, %ymm1
  vpaddq %ymm14, %ymm8, %ymm8
  vpaddq 3040(%r14), %ymm4, %ymm14
  vmovdqu %ymm4, 3008(%r14)
  vmovdqu %ymm14, 3072(%r14)
  vpmuldq %ymm6, %ymm11, %ymm4
  vmovdqu 256(%rdx), %ymm14
  vpmuldq %ymm14, %ymm11, %ymm11
  vpaddq %ymm15, %ymm1, %ymm1
  vmovdqu %ymm2, 3168(%r14)
  vmovshdup %ymm6, %ymm2
  vmovshdup %ymm14, %ymm15
  vpmuldq %ymm0, %ymm5, %ymm0
  vpaddq %ymm0, %ymm4, %ymm0
  vpaddq %ymm11, %ymm8, %ymm4
  vpsubd %ymm6, %ymm2, %ymm6
  vpaddd %ymm15, %ymm15, %ymm8
  vpsubd %ymm10, %ymm3, %ymm10
  vpaddd %ymm10, %ymm3, %ymm3
  vpmuldq %ymm8, %ymm13, %ymm11
  vpsubd %ymm14, %ymm15, %ymm13
  vpmuldq %ymm8, %ymm5, %ymm5
  vpaddq %ymm11, %ymm0, %ymm0
  vpmuldq %ymm10, %ymm7, %ymm8
  vpaddd %ymm6, %ymm2, %ymm2
  vpmuldq %ymm6, %ymm12, %ymm11
  vpaddq %ymm4, %ymm11, %ymm11
  vpaddq %ymm5, %ymm1, %ymm1
  vpmuldq %ymm6, %ymm7, %ymm5
  vpaddq %ymm8, %ymm11, %ymm8
  vpmuldq %ymm10, %ymm9, %ymm11
  vpaddq %ymm1, %ymm5, %ymm5
  vpaddq %ymm11, %ymm5, %ymm5
  vpmuldq %ymm13, %ymm9, %ymm11
  vpaddd %ymm13, %ymm15, %ymm14
  vmovshdup %ymm12, %ymm15
  vpaddq %ymm11, %ymm8, %ymm8
  vpmuldq %ymm2, %ymm15, %ymm11
  vpaddq %ymm11, %ymm4, %ymm4
  vpmuldq %ymm3, %ymm12, %ymm11
  vpmuldq %ymm14, %ymm12, %ymm12
  vpmuldq %ymm6, %ymm9, %ymm6
  vpaddq %ymm0, %ymm6, %ymm6
  vpsubq %ymm11, %ymm6, %ymm6
  vpsubq %ymm12, %ymm5, %ymm5
  vmovshdup %ymm7, %ymm11
  vpmuldq %ymm2, %ymm11, %ymm12
  vmovshdup %ymm9, %ymm9
  vpmuldq %ymm2, %ymm9, %ymm2
  vpaddq %ymm12, %ymm1, %ymm1
  vpmuldq %ymm14, %ymm7, %ymm7
  vpmuldq %ymm3, %ymm9, %ymm12
  vpaddq %ymm2, %ymm0, %ymm0
  vpaddq 3232(%r14), %ymm8, %ymm2
  vpaddq %ymm2, %ymm2, %ymm2
  vpaddq 2720(%r14), %ymm2, %ymm2
  vmovdqu %ymm2, 2720(%r14)
  vmovdqu 32(%rsi), %ymm2
  vpsubd 64(%rsi), %ymm2, %ymm2
  vpmuldq %ymm14, %ymm9, %ymm9
  vmovdqu 128(%rsi), %ymm14
  vpmuldq %ymm3, %ymm11, %ymm3
  vpaddq %ymm3, %ymm4, %ymm3
  vpaddd %ymm11, %ymm11, %ymm4
  vpaddq %ymm9, %ymm3, %ymm3
  vpaddq %ymm12, %ymm1, %ymm1
  vpaddq 3072(%r14), %ymm3, %ymm9
  vpaddq 3264(%r14), %ymm8, %ymm11
  vpaddq 3264(%r14), %ymm5, %ymm12
  vmovdqu %ymm11, 3264(%r14)
  vpsubd 160(%rsi), %ymm14, %ymm11
  vpaddd %ymm15, %ymm15, %ymm14
  vpmuldq %ymm13, %ymm14, %ymm15
  vpmuldq %ymm10, %ymm14, %ymm10
  vpsubq %ymm10, %ymm0, %ymm0
  vpmuldq %ymm13, %ymm4, %ymm4
  vpsubq %ymm4, %ymm0, %ymm0
  vmovdqu %ymm12, 3232(%r14)
  vmovdqu 256(%rdx), %ymm4
  vmovshdup %ymm11, %ymm10
  vpaddq 3168(%r14), %ymm5, %ymm12
  vmovshdup %ymm2, %ymm13
  vpaddq 3136(%r14), %ymm5, %ymm5
  vpsubq %ymm7, %ymm6, %ymm6
  vpaddq 3200(%r14), %ymm5, %ymm5
  vmovdqu %ymm5, 3200(%r14)
  vpaddq 2944(%r14), %ymm3, %ymm5
  vpaddd %ymm2, %ymm13, %ymm7
  vpsubq %ymm15, %ymm1, %ymm1
  vpaddq 3168(%r14), %ymm6, %ymm13
  vmovdqu %ymm13, 3136(%r14)
  vmovdqu 224(%rsi), %ymm13
  vmovdqu 64(%rdx), %ymm14
  vpsubd 32(%rdx), %ymm14, %ymm14
  vpaddq 2976(%r14), %ymm3, %ymm3
  vpaddq 3008(%r14), %ymm5, %ymm5
  vpaddq 2976(%r14), %ymm1, %ymm15
  vpaddd %ymm11, %ymm10, %ymm10
  vmovdqu %ymm15, 2944(%r14)
  vmovdqu %ymm12, 3168(%r14)
  vmovdqu %ymm3, 2976(%r14)
  vpsubd 256(%rsi), %ymm13, %ymm3
  vpsubd 224(%rdx), %ymm4, %ymm4
  vpaddq 2880(%r14), %ymm1, %ymm12
  vpaddq %ymm8, %ymm8, %ymm8
  vpaddq 3040(%r14), %ymm6, %ymm13
  vpaddq 3104(%r14), %ymm13, %ymm13
  vpaddq 2784(%r14), %ymm8, %ymm8
  vmovdqu %ymm5, 3008(%r14)
  vmovdqu 160(%rdx), %ymm5
  vpsubd 128(%rdx), %ymm5, %ymm5
  vpaddq 2880(%r14), %ymm0, %ymm15
  vmovdqu %ymm9, 3040(%r14)
  vmovdqu %ymm12, 2880(%r14)
  vpaddq 2752(%r14), %ymm0, %ymm9
  vpaddq 2848(%r14), %ymm1, %ymm1
  vpaddq 2912(%r14), %ymm1, %ymm1
  vmovdqu %ymm15, 2848(%r14)
  vmovshdup %ymm3, %ymm12
  vpaddd %ymm3, %ymm12, %ymm12
  vpmuldq %ymm14, %ymm7, %ymm15
  vmovdqu %ymm1, 2912(%r14)
  vpaddq 2784(%r14), %ymm0, %ymm0
  vmovdqu %ymm0, 2784(%r14)
  vpmuldq %ymm5, %ymm7, %ymm0
  vpmuldq %ymm14, %ymm10, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu %ymm8, 2752(%r14)
  vmovshdup %ymm4, %ymm1
  vpaddd %ymm1, %ymm1, %ymm8
  vpaddq 3072(%r14), %ymm6, %ymm6
  vpmuldq %ymm4, %ymm7, %ymm7
  vpaddq 2816(%r14), %ymm9, %ymm9
  vmovdqu %ymm9, 2816(%r14)
  vpmuldq %ymm8, %ymm12, %ymm9
  vpaddq %ymm9, %ymm0, %ymm0
  vmovdqu %ymm6, 3072(%r14)
  vpmuldq %ymm14, %ymm12, %ymm6
  vpsubd %ymm4, %ymm1, %ymm4
  vmovdqu %ymm13, 3104(%r14)
  vpmuldq %ymm5, %ymm10, %ymm9
  vmovshdup %ymm5, %ymm13
  vpmuldq %ymm8, %ymm10, %ymm8
  vpaddd %ymm13, %ymm13, %ymm10
  vpsubd %ymm5, %ymm13, %ymm5
  vpaddq %ymm9, %ymm6, %ymm6
  vmovshdup %ymm14, %ymm9
  vpaddq %ymm7, %ymm6, %ymm6
  vpaddd %ymm4, %ymm1, %ymm1
  vpmuldq %ymm10, %ymm12, %ymm7
  vpsubd %ymm14, %ymm9, %ymm10
  vpaddq %ymm7, %ymm15, %ymm7
  vpaddq %ymm8, %ymm7, %ymm7
  vpmuldq %ymm10, %ymm3, %ymm8
  vpaddq %ymm6, %ymm8, %ymm8
  vpmuldq %ymm10, %ymm11, %ymm12
  vpmuldq %ymm10, %ymm2, %ymm14
  vpaddq %ymm0, %ymm12, %ymm12
  vpmuldq %ymm5, %ymm2, %ymm15
  vpaddd %ymm10, %ymm9, %ymm9
  vpmuldq %ymm5, %ymm11, %ymm10
  vpaddq %ymm15, %ymm12, %ymm12
  vpaddq %ymm7, %ymm14, %ymm14
  vpaddq %ymm10, %ymm8, %ymm8
  vpmuldq %ymm1, %ymm3, %ymm10
  vpsubq %ymm10, %ymm12, %ymm10
  vpaddq 3200(%r14), %ymm10, %ymm10
  vmovdqu %ymm10, 3200(%r14)
  vmovshdup %ymm2, %ymm10
  vpaddd %ymm5, %ymm13, %ymm12
  vmovshdup %ymm3, %ymm13
  vpmuldq %ymm12, %ymm3, %ymm3
  vpmuldq %ymm9, %ymm13, %ymm15
  vpaddq %ymm15, %ymm6, %ymm6
  vpsubq %ymm3, %ymm14, %ymm3
  vpmuldq %ymm9, %ymm10, %ymm14
  vpaddq %ymm14, %ymm7, %ymm7
  vpaddd %ymm13, %ymm13, %ymm13
  vpmuldq %ymm4, %ymm2, %ymm2
  vmovshdup %ymm11, %ymm14
  vpmuldq %ymm5, %ymm13, %ymm5
  vpaddq %ymm2, %ymm8, %ymm2
  vpmuldq %ymm1, %ymm11, %ymm8
  vpaddq %ymm2, %ymm2, %ymm2
  vpmuldq %ymm12, %ymm14, %ymm11
  vpaddq %ymm11, %ymm6, %ymm6
  vpaddd %ymm14, %ymm14, %ymm11
  vpmuldq %ymm9, %ymm14, %ymm9
  vmovdqu 128(%rdx), %ymm14
  vpmuldq %ymm12, %ymm10, %ymm12
  vmovdqu 0(%rsi), %ymm15
  vpsubq %ymm8, %ymm3, %ymm3
  vpmuldq %ymm1, %ymm10, %ymm1
  vpmuldq %ymm4, %ymm13, %ymm8
  vpaddq %ymm9, %ymm0, %ymm0
  vpaddq %ymm1, %ymm6, %ymm1
  vpaddq %ymm12, %ymm0, %ymm0
  vpmuldq %ymm4, %ymm11, %ymm4
  vmovdqu 96(%rsi), %ymm6
  vpaddq 3104(%r14), %ymm3, %ymm3
  vpsubd 128(%rsi), %ymm6, %ymm6
  vmovdqu 224(%rdx), %ymm9
  vpsubd 32(%rsi), %ymm15, %ymm10
  vmovshdup %ymm6, %ymm11
  vpsubq %ymm8, %ymm0, %ymm0
  vpsubd 96(%rdx), %ymm14, %ymm8
  vpsubd 192(%rdx), %ymm9, %ymm9
  vmovdqu 32(%rdx), %ymm12
  vmovshdup %ymm10, %ymm13
  vmovdqu 192(%rsi), %ymm14
  vpsubd 224(%rsi), %ymm14, %ymm14
  vpaddd %ymm10, %ymm13, %ymm13
  vmovshdup %ymm14, %ymm15
  vpsubq %ymm5, %ymm7, %ymm5
  vpaddq 2912(%r14), %ymm0, %ymm0
  vmovshdup %ymm8, %ymm7
  vpsubq %ymm4, %ymm5, %ymm4
  vpaddq 2816(%r14), %ymm4, %ymm4
  vpaddd %ymm14, %ymm15, %ymm5
  vpsubd 0(%rdx), %ymm12, %ymm12
  vmovdqu %ymm4, 2816(%r14)
  vpmuldq %ymm12, %ymm5, %ymm4
  vpaddd %ymm6, %ymm11, %ymm11
  vpmuldq %ymm9, %ymm13, %ymm15
  vmovdqu %ymm3, 3104(%r14)
  vpmuldq %ymm8, %ymm11, %ymm3
  vpaddq %ymm3, %ymm4, %ymm3
  vpaddq %ymm15, %ymm3, %ymm3
  vpaddq 3008(%r14), %ymm1, %ymm1
  vpmuldq %ymm8, %ymm13, %ymm4
  vpaddq 2720(%r14), %ymm2, %ymm2
  vmovshdup %ymm12, %ymm15
  vmovdqu %ymm0, 2912(%r14)
  vpaddd %ymm7, %ymm7, %ymm0
  vmovdqu %ymm1, 3008(%r14)
  vpmuldq %ymm12, %ymm13, %ymm1
  vmovdqu %ymm2, 2720(%r14)
  vpmuldq %ymm0, %ymm5, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vpsubd %ymm12, %ymm15, %ymm1
  vpaddd %ymm1, %ymm15, %ymm2
  vmovshdup %ymm9, %ymm13
  vpaddd %ymm13, %ymm13, %ymm15
  vpmuldq %ymm15, %ymm5, %ymm5
  vpmuldq %ymm12, %ymm11, %ymm12
  vpaddq %ymm4, %ymm12, %ymm4
  vpmuldq %ymm15, %ymm11, %ymm11
  vpmuldq %ymm1, %ymm6, %ymm12
  vpaddq %ymm5, %ymm4, %ymm4
  vpsubd %ymm8, %ymm7, %ymm5
  vpaddd %ymm5, %ymm7, %ymm7
  vpaddq %ymm11, %ymm0, %ymm0
  vpmuldq %ymm1, %ymm14, %ymm8
  vpmuldq %ymm5, %ymm6, %ymm11
  vpsubd %ymm9, %ymm13, %ymm9
  vpmuldq %ymm9, %ymm10, %ymm15
  vpaddq %ymm3, %ymm8, %ymm8
  vpaddq %ymm11, %ymm8, %ymm8
  vpaddq %ymm15, %ymm8, %ymm8
  vpaddq %ymm4, %ymm12, %ymm11
  vmovshdup %ymm6, %ymm12
  vpmuldq %ymm2, %ymm12, %ymm15
  vpaddq %ymm15, %ymm4, %ymm4
  vpmuldq %ymm7, %ymm14, %ymm15
  vpaddq 3232(%r14), %ymm8, %ymm8
  vmovdqu %ymm8, 3232(%r14)
  vpmuldq %ymm5, %ymm10, %ymm8
  vpaddd %ymm9, %ymm13, %ymm13
  vpmuldq %ymm13, %ymm6, %ymm6
  vpmuldq %ymm1, %ymm10, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vpsubq %ymm15, %ymm1, %ymm1
  vpsubq %ymm6, %ymm1, %ymm1
  vpaddq 3040(%r14), %ymm1, %ymm1
  vmovshdup %ymm10, %ymm6
  vmovshdup %ymm14, %ymm10
  vpaddq %ymm8, %ymm11, %ymm8
  vmovdqu 256(%rdx), %ymm11
  vmovdqu %ymm1, 3040(%r14)
  vpsubd 192(%rdx), %ymm11, %ymm1
  vpmuldq %ymm13, %ymm14, %ymm11
  vpmuldq %ymm7, %ymm12, %ymm14
  vpmuldq %ymm2, %ymm10, %ymm15
  vpaddd %ymm10, %ymm10, %ymm10
  vpaddq %ymm15, %ymm3, %ymm3
  vpmuldq %ymm2, %ymm6, %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vpmuldq %ymm5, %ymm10, %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vpmuldq %ymm7, %ymm6, %ymm2
  vpsubq %ymm11, %ymm8, %ymm5
  vmovdqu 96(%rsi), %ymm7
  vpmuldq %ymm9, %ymm10, %ymm8
  vpaddd %ymm12, %ymm12, %ymm10
  vpmuldq %ymm9, %ymm10, %ymm9
  vpaddq %ymm14, %ymm3, %ymm3
  vmovdqu 64(%rdx), %ymm10
  vpsubd 0(%rdx), %ymm10, %ymm10
  vmovdqu 0(%rsi), %ymm11
  vpsubd 64(%rsi), %ymm11, %ymm11
  vmovdqu 192(%rsi), %ymm12
  vpsubd 256(%rsi), %ymm12, %ymm12
  vmovshdup %ymm12, %ymm14
  vpmuldq %ymm13, %ymm6, %ymm6
  vpaddq %ymm2, %ymm4, %ymm2
  vpsubq %ymm9, %ymm0, %ymm0
  vpaddq 2752(%r14), %ymm0, %ymm0
  vpsubd 160(%rsi), %ymm7, %ymm4
  vmovshdup %ymm4, %ymm7
  vpaddq 3136(%r14), %ymm5, %ymm5
  vmovdqu 160(%rdx), %ymm9
  vmovshdup %ymm11, %ymm13
  vpsubd 96(%rdx), %ymm9, %ymm9
  vpsubq %ymm8, %ymm2, %ymm2
  vpaddd %ymm4, %ymm7, %ymm7
  vmovdqu %ymm5, 3136(%r14)
  vpaddq 2848(%r14), %ymm2, %ymm2
  vmovdqu %ymm2, 2848(%r14)
  vpaddd %ymm12, %ymm14, %ymm2
  vpaddd %ymm11, %ymm13, %ymm5
  vpmuldq %ymm10, %ymm2, %ymm8
  vpmuldq %ymm9, %ymm7, %ymm13
  vpaddq %ymm13, %ymm8, %ymm8
  vpmuldq %ymm1, %ymm5, %ymm13
  vpaddq %ymm6, %ymm3, %ymm3
  vpaddq 2944(%r14), %ymm3, %ymm3
  vmovshdup %ymm1, %ymm6
  vpaddq %ymm13, %ymm8, %ymm8
  vpmuldq %ymm10, %ymm7, %ymm13
  vmovshdup %ymm9, %ymm14
  vpmuldq %ymm9, %ymm5, %ymm15
  vpaddq %ymm15, %ymm13, %ymm13
  vmovdqu %ymm3, 2944(%r14)
  vmovshdup %ymm10, %ymm3
  vpmuldq %ymm10, %ymm5, %ymm5
  vmovdqu %ymm0, 2752(%r14)
  vpsubd %ymm10, %ymm3, %ymm0
  vpsubd %ymm9, %ymm14, %ymm9
  vpmuldq %ymm0, %ymm12, %ymm10
  vpaddq %ymm8, %ymm10, %ymm10
  vpmuldq %ymm9, %ymm4, %ymm15
  vpaddq %ymm15, %ymm10, %ymm10
  vpaddd %ymm14, %ymm14, %ymm15
  vpmuldq %ymm15, %ymm2, %ymm15
  vpaddq %ymm15, %ymm5, %ymm5
  vpaddd %ymm6, %ymm6, %ymm15
  vpmuldq %ymm15, %ymm2, %ymm2
  vpsubd %ymm1, %ymm6, %ymm1
  vpmuldq %ymm15, %ymm7, %ymm7
  vpaddq %ymm7, %ymm5, %ymm5
  vpmuldq %ymm1, %ymm11, %ymm7
  vpaddd %ymm0, %ymm3, %ymm3
  vpaddq %ymm7, %ymm10, %ymm7
  vmovshdup %ymm12, %ymm10
  vpaddq 3264(%r14), %ymm7, %ymm7
  vpmuldq %ymm0, %ymm11, %ymm15
  vpaddq %ymm2, %ymm13, %ymm2
  vpaddq %ymm5, %ymm15, %ymm13
  vpaddd %ymm1, %ymm6, %ymm6
  vpmuldq %ymm0, %ymm4, %ymm0
  vpaddd %ymm9, %ymm14, %ymm14
  vpmuldq %ymm14, %ymm12, %ymm15
  vpsubq %ymm15, %ymm13, %ymm13
  vpmuldq %ymm3, %ymm10, %ymm15
  vmovdqu %ymm7, 3264(%r14)
  vpaddq %ymm15, %ymm8, %ymm7
  vpmuldq %ymm6, %ymm4, %ymm8
  vpsubq %ymm8, %ymm13, %ymm8
  vmovshdup %ymm11, %ymm13
  vmovshdup %ymm4, %ymm4
  vpmuldq %ymm14, %ymm4, %ymm15
  vpaddq %ymm15, %ymm7, %ymm7
  vpmuldq %ymm6, %ymm13, %ymm15
  vpaddq %ymm2, %ymm0, %ymm0
  vpaddd %ymm10, %ymm10, %ymm10
  vpmuldq %ymm6, %ymm12, %ymm6
  vpaddq %ymm15, %ymm7, %ymm7
  vpmuldq %ymm1, %ymm10, %ymm12
  vpmuldq %ymm9, %ymm11, %ymm11
  vpaddq %ymm11, %ymm0, %ymm0
  vpsubq %ymm6, %ymm0, %ymm0
  vpaddq 3168(%r14), %ymm0, %ymm0
  vpaddd %ymm4, %ymm4, %ymm6
  vpmuldq %ymm3, %ymm13, %ymm11
  vpmuldq %ymm1, %ymm6, %ymm1
  vpmuldq %ymm3, %ymm4, %ymm3
  vmovdqu %ymm0, 3168(%r14)
  vpmuldq %ymm9, %ymm10, %ymm0
  vpaddq %ymm11, %ymm5, %ymm4
  vpaddq 2976(%r14), %ymm7, %ymm5
  vmovdqu %ymm5, 2976(%r14)
  vpaddq %ymm3, %ymm2, %ymm2
  vpaddq 3072(%r14), %ymm8, %ymm3
  vpmuldq %ymm14, %ymm13, %ymm5
  vpsubq %ymm0, %ymm4, %ymm0
  vmovdqu %ymm3, 3072(%r14)
  vpaddq %ymm5, %ymm2, %ymm2
  vpsubq %ymm1, %ymm0, %ymm0
  vpaddq 2784(%r14), %ymm0, %ymm0
  vmovdqu %ymm0, 2784(%r14)
  vpsubq %ymm12, %ymm2, %ymm0
  vpaddq 2880(%r14), %ymm0, %ymm0
  vmovdqu %ymm0, 2880(%r14)
Lu_avx2lanes521mul_carries:
  vpbroadcastq Lu_constants+240(%rip), %ymm0
  vmovdqu 3264(%r14), %ymm1
  vpsrlq $29, %ymm1, %ymm2
  vmovdqu 2976(%r14), %ymm3
  vpaddq %ymm2, %ymm2, %ymm2
  vpsubq %ymm0, %ymm2, %ymm0
  vpbroadcastq Lu_constants+192(%rip), %ymm5
  vpsrlq $29, %ymm3, %ymm2
  vpaddq 3008(%r14), %ymm2, %ymm2
  vpsrlq $29, %ymm2, %ymm4
  vpaddq 3040(%r14), %ymm4, %ymm4
  vpsrlq $29, %ymm4, %ymm6
  vpaddq 2720(%r14), %ymm0, %ymm0
  vpsrlq $29, %ymm0, %ymm7
  vpaddq 2752(%r14), %ymm7, %ymm7
  vpsrlq $29, %ymm7, %ymm8
  vpaddq 3072(%r14), %ymm6, %ymm6
  vpsllq $35, %ymm1, %ymm1
  vpsrlq $29, %ymm6, %ymm9
  vpaddq 2784(%r14), %ymm8, %ymm8
  vpsrlq $29, %ymm8, %ymm10
  vpsllq $35, %ymm3, %ymm3
  vpshufd $0xa0, %ymm6, %ymm6
  vpaddq 3104(%r14), %ymm9, %ymm9
  vpsrlq $29, %ymm9, %ymm11
  vpblendd $0xaa, %ymm6, %ymm8, %ymm6
  vpshufd $0xa0, %ymm4, %ymm4
  vpsrlq $35, %ymm1, %ymm1
  vpaddq 2816(%r14), %ymm10, %ymm8
  vpsrlq $29, %ymm8, %ymm10
  vpaddq 2848(%r14), %ymm10, %ymm10
  vpsrlq $29, %ymm10, %ymm12
  vpaddq 3136(%r14), %ymm11, %ymm11
  vpsrlq $29, %ymm11, %ymm13
  vpaddq 3168(%r14), %ymm13, %ymm13
  vpaddq 2880(%r14), %ymm12, %ymm12
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpsrlq $29, %ymm13, %ymm15
  vpaddq 3200(%r14), %ymm15, %ymm15
  vpshufd $0xa0, %ymm9, %ymm9
  vpshufd $0xa0, %ymm2, %ymm2
  vpblendd $0xaa, %ymm2, %ymm0, %ymm0
  vpsrlq $29, %ymm12, %ymm2
  vpblendd $0xaa, %ymm4, %ymm7, %ymm4
  vpsrlq $35, %ymm3, %ymm3
  vpshufd $0xa0, %ymm11, %ymm7
  vpaddq 2912(%r14), %ymm2, %ymm2
  vpblendd $0xaa, %ymm7, %ymm10, %ymm7
  vpsrlq $29, %ymm2, %ymm10
  vpaddq 2944(%r14), %ymm10, %ymm10
  vpblendd $0xaa, %ymm9, %ymm8, %ymm8
  vpand %ymm5, %ymm6, %ymm6
  vpsrlq $29, %ymm15, %ymm9
  vpaddq 3232(%r14), %ymm9, %ymm9
  vpsrlq $29, %ymm9, %ymm11
  vpaddq %ymm1, %ymm11, %ymm11
  vpshufd $0xa0, %ymm13, %ymm1
  vpblendd $0xaa, %ymm1, %ymm12, %ymm12
  vpand %ymm5, %ymm0, %ymm0
  vpsrlq $29, %ymm10, %ymm1
  vpand %ymm5, %ymm8, %ymm8
  vpaddq %ymm3, %ymm1, %ymm13
  vpsrlq $29, %ymm11, %ymm1
  vpsrlq $29, %ymm13, %ymm3
  vpshufd $0xa0, %ymm15, %ymm15
  vpand %ymm5, %ymm4, %ymm4
  vpsllq $32, %ymm3, %ymm3
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm1, %ymm0, %ymm0
  vpaddd %ymm1, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vpand %ymm5, %ymm7, %ymm7
  vpsubd %ymm14, %ymm8, %ymm3
  vpsubd %ymm14, %ymm4, %ymm1
  vpblendd $0xaa, %ymm15, %ymm2, %ymm2
  vpshufd $0xa0, %ymm9, %ymm4
  vpshufd $0xa0, %ymm11, %ymm8
  vpblendd $0xaa, %ymm8, %ymm13, %ymm8
  vpand %ymm5, %ymm8, %ymm8
  vpblendd $0xaa, %ymm4, %ymm10, %ymm9
  vpand %ymm5, %ymm2, %ymm10
  vpsubd %ymm14, %ymm8, %ymm8
  vpsubd %ymm14, %ymm7, %ymm4
  vpsubd %ymm14, %ymm6, %ymm2
  vpand %ymm5, %ymm9, %ymm6
  vpsubd %ymm14, %ymm6, %ymm7
  vpsubd %ymm14, %ymm10, %ymm6
  vpand %ymm5, %ymm12, %ymm5
  vpsubd %ymm14, %ymm5, %ymm5
  vmovdqu %ymm0, 0(%rdi)
  vmovdqu %ymm1, 32(%rdi)
  vmovdqu %ymm2, 64(%rdi)
  vmovdqu %ymm3, 96(%rdi)
  vmovdqu %ymm4, 128(%rdi)
  vmovdqu %ymm5, 160(%rdi)
  vmovdqu %ymm6, 192(%rdi)
  vmovdqu %ymm7, 224(%rdi)
  vmovdqu %ymm8, 256(%rdi)
  ret
  .p2align 4
Lu_avx2lanes521words0:
  vpxor %xmm0, %xmm0, %xmm0
  vmovdqu 0(%rsi), %ymm1
  vpsubd 0(%rdx), %ymm1, %ymm2
  vpaddd Lu_wide+36672(%rip), %ymm2, %ymm3
  vpblendd $170, %ymm0, %ymm3, %ymm4
  vpsrlq $32, %ymm3, %ymm5
  vmovdqu 32(%rsi), %ymm6
  vpsubd 32(%rdx), %ymm6, %ymm7
  vpaddd Lu_wide+36704(%rip), %ymm7, %ymm8
  vpblendd $170, %ymm0, %ymm8, %ymm9
  vpsrlq $32, %ymm8, %ymm10
  vpsllq $29, %ymm9, %ymm11
  vpaddq %ymm4, %ymm11, %ymm12
  vmovdqu 64(%rsi), %ymm13
  vpsubd 64(%rdx), %ymm13, %ymm14
  vpaddd Lu_wide+36704(%rip), %ymm14, %ymm15
  vpblendd $170, %ymm0, %ymm15, %ymm1
  vpsrlq $32, %ymm15, %ymm2
  vpsllq $29, %ymm2, %ymm3
  vpaddq %ymm10, %ymm3, %ymm6
  vmovdqu 96(%rsi), %ymm7
  vpsubd 96(%rdx), %ymm7, %ymm8
  vpaddd Lu_wide+36704(%rip), %ymm8, %ymm9
  vpblendd $170, %ymm0, %ymm9, %ymm4
  vpsrlq $32, %ymm9, %ymm11
  vpsllq $29, %ymm4, %ymm13
  vpaddq %ymm1, %ymm13, %ymm14
  vmovdqu 128(%rsi), %ymm15
  vpsubd 128(%rdx), %ymm15, %ymm2
  vpaddd Lu_wide+36704(%rip), %ymm2, %ymm10
  vpblendd $170, %ymm0, %ymm10, %ymm3
  vpsrlq $32, %ymm10, %ymm7
  vpsllq $29, %ymm7, %ymm8
  vpaddq %ymm11, %ymm8, %ymm9
  vmovdqu 160(%rsi), %ymm4
  vpsubd 160(%rdx), %ymm4, %ymm1
  vpaddd Lu_wide+36704(%rip), %ymm1, %ymm13
  vpblendd $170, %ymm0, %ymm13, %ymm15
  vpsrlq $32, %ymm13, %ymm2
  vpsllq $29, %ymm15, %ymm10
  vpaddq %ymm3, %ymm10, %ymm7
  vmovdqu 192(%rsi), %ymm11
  vpsubd 192(%rdx), %ymm11, %ymm8
  vpaddd Lu_wide+36704(%rip), %ymm8, %ymm4
  vpblendd $170, %ymm0, %ymm4, %ymm1
  vpsrlq $32, %ymm4, %ymm13
  vpsllq $29, %ymm13, %ymm15
  vpaddq %ymm2, %ymm15, %ymm3
  vmovdqu 224(%rsi), %ymm10
  vpsubd 224(%rdx), %ymm10, %ymm11
  vpaddd Lu_wide+36704(%rip), %ymm11, %ymm8
  vpblendd $170, %ymm0, %ymm8, %ymm4
  vpsrlq $32, %ymm8, %ymm13
  vpsllq $29, %ymm4, %ymm2
  vpaddq %ymm1, %ymm2, %ymm15
  vmovdqu 256(%rsi), %ymm10
  vpsubd 256(%rdx), %ymm10, %ymm11
  vpaddd Lu_wide+36704(%rip), %ymm11, %ymm8
  vpblendd $170, %ymm0, %ymm8, %ymm4
  vpsrlq $32, %ymm8, %ymm1
  vpsllq $29, %ymm5, %ymm2
  vpaddq %ymm4, %ymm2, %ymm10
  vpsllq $29, %ymm1, %ymm11
  vpaddq %ymm13, %ymm11, %ymm0
  vpunpcklqdq %ymm7, %ymm12, %ymm8
  vpunpcklqdq %ymm9, %ymm10, %ymm5
  vinserti128 $1, %xmm5, %ymm8, %ymm4
  vmovdqu %ymm4, 0(%rdi)
  vperm2i128 $49, %ymm5, %ymm8, %ymm2
  vmovdqu %ymm2, 320(%rdi)
  vpunpckhqdq %ymm7, %ymm12, %ymm1
  vpunpckhqdq %ymm9, %ymm10, %ymm13
  vinserti128 $1, %xmm13, %ymm1, %ymm11
  vmovdqu %ymm11, 160(%rdi)
  vperm2i128 $49, %ymm13, %ymm1, %ymm4
  vmovdqu %ymm4, 480(%rdi)
  vpunpcklqdq %ymm15, %ymm14, %ymm5
  vpunpcklqdq %ymm3, %ymm6, %ymm8
  vinserti128 $1, %xmm8, %ymm5, %ymm2
  vmovdqu %ymm2, 32(%rdi)
  vperm2i128 $49, %ymm8, %ymm5, %ymm7
  vmovdqu %ymm7, 352(%rdi)
  vpunpckhqdq %ymm15, %ymm14, %ymm12
  vpunpckhqdq %ymm3, %ymm6, %ymm9
  vinserti128 $1, %xmm9, %ymm12, %ymm10
  vmovdqu %ymm10, 192(%rdi)
  vperm2i128 $49, %ymm9, %ymm12, %ymm11
  vmovdqu %ymm11, 512(%rdi)
  vpermq $0, %ymm0, %ymm13
  vmovq %xmm13, 64(%rdi)
  vpermq $1, %ymm0, %ymm1
  vmovq %xmm1, 224(%rdi)
  vpermq $2, %ymm0, %ymm4
  vmovq %xmm4, 384(%rdi)
  vpermq $3, %ymm0, %ymm2
  vmovq %xmm2, 544(%rdi)
  ret
  .p2align 4
Lu_avx2lanes521words1:
  vpxor %xmm0, %xmm0, %xmm0
  vmovdqu 0(%rsi), %ymm1
  vpsubd 0(%rdx), %ymm1, %ymm2
  vpaddd %ymm2, %ymm2, %ymm3
  vpaddd Lu_wide+36672(%rip), %ymm3, %ymm4
  vpblendd $170, %ymm0, %ymm4, %ymm5
  vpsrlq $32, %ymm4, %ymm6
  vmovdqu 32(%rsi), %ymm7
  vpsubd 32(%rdx), %ymm7, %ymm8
  vpaddd %ymm8, %ymm8, %ymm9
  vpaddd Lu_wide+36704(%rip), %ymm9, %ymm10
  vpblendd $170, %ymm0, %ymm10, %ymm11
  vpsrlq $32, %ymm10, %ymm12
  vpsllq $29, %ymm11, %ymm13
  vpaddq %ymm5, %ymm13, %ymm14
  vmovdqu 64(%rsi), %ymm15
  vpsubd 64(%rdx), %ymm15, %ymm1
  vpaddd %ymm1, %ymm1, %ymm2
  vpaddd Lu_wide+36704(%rip), %ymm2, %ymm3
  vpblendd $170, %ymm0, %ymm3, %ymm4
  vpsrlq $32, %ymm3, %ymm7
  vpsllq $29, %ymm7, %ymm8
  vpaddq %ymm12, %ymm8, %ymm9
  vmovdqu 96(%rsi), %ymm10
  vpsubd 96(%rdx), %ymm10, %ymm11
  vpaddd %ymm11, %ymm11, %ymm5
  vpaddd Lu_wide+36704(%rip), %ymm5, %ymm13
  vpblendd $170, %ymm0, %ymm13, %ymm15
  vpsrlq $32, %ymm13, %ymm1
  vpsllq $29, %ymm15, %ymm2
  vpaddq %ymm4, %ymm2, %ymm3
  vmovdqu 128(%rsi), %ymm7
  vpsubd 128(%rdx), %ymm7, %ymm12
  vpaddd %ymm12, %ymm12, %ymm8
  vpaddd Lu_wide+36704(%rip), %ymm8, %ymm10
  vpblendd $170, %ymm0, %ymm10, %ymm11
  vpsrlq $32, %ymm10, %ymm5
  vpsllq $29, %ymm5, %ymm13
  vpaddq %ymm1, %ymm13, %ymm15
  vmovdqu 160(%rsi), %ymm4
  vpsubd 160(%rdx), %ymm4, %ymm2
  vpaddd %ymm2, %ymm2, %ymm7
  vpaddd Lu_wide+36704(%rip), %ymm7, %ymm12
  vpblendd $170, %ymm0, %ymm12, %ymm8
  vpsrlq $32, %ymm12, %ymm10
  vpsllq $29, %ymm8, %ymm5
  vpaddq %ymm11, %ymm5, %ymm1
  vmovdqu 192(%rsi), %ymm13
  vpsubd 192(%rdx), %ymm13, %ymm4
  vpaddd %ymm4, %ymm4, %ymm2
  vpaddd Lu_wide+36704(%rip), %ymm2, %ymm7
  vpblendd $170, %ymm0, %ymm7, %ymm12
  vpsrlq $32, %ymm7, %ymm8
  vpsllq $29, %ymm8, %ymm11
  vpaddq %ymm10, %ymm11, %ymm5
  vmovdqu 224(%rsi), %ymm13
  vpsubd 224(%rdx), %ymm13, %ymm4
  vpaddd %ymm4, %ymm4, %ymm2
  vpaddd Lu_wide+36704(%rip), %ymm2, %ymm7
  vpblendd $170, %ymm0, %ymm7, %ymm8
  vpsrlq $32, %ymm7, %ymm10
  vpsllq $29, %ymm8, %ymm11
  vpaddq %ymm12, %ymm11, %ymm13
  vmovdqu 256(%rsi), %ymm4
  vpsubd 256(%rdx), %ymm4, %ymm2
  vpaddd %ymm2, %ymm2, %ymm7
  vpaddd Lu_wide+36704(%rip), %ymm7, %ymm8
  vpblendd $170, %ymm0, %ymm8, %ymm12
  vpsrlq $32, %ymm8, %ymm11
  vpsllq $29, %ymm6, %ymm4
  vpaddq %ymm12, %ymm4, %ymm2
  vpsllq $29, %ymm11, %ymm7
  vpaddq %ymm10, %ymm7, %ymm0
  vpunpcklqdq %ymm1, %ymm14, %ymm8
  vpunpcklqdq %ymm15, %ymm2, %ymm6
  vinserti128 $1, %xmm6, %ymm8, %ymm12
  vmovdqu %ymm12, 0(%rdi)
  vperm2i128 $49, %ymm6, %ymm8, %ymm4
  vmovdqu %ymm4, 320(%rdi)
  vpunpckhqdq %ymm1, %ymm14, %ymm11
  vpunpckhqdq %ymm15, %ymm2, %ymm10
  vinserti128 $1, %xmm10, %ymm11, %ymm7
  vmovdqu %ymm7, 160(%rdi)
  vperm2i128 $49, %ymm10, %ymm11, %ymm12
  vmovdqu %ymm12, 480(%rdi)
  vpunpcklqdq %ymm13, %ymm3, %ymm6
  vpunpcklqdq %ymm5, %ymm9, %ymm8
  vinserti128 $1, %xmm8, %ymm6, %ymm4
  vmovdqu %ymm4, 32(%rdi)
  vperm2i128 $49, %ymm8, %ymm6, %ymm1
  vmovdqu %ymm1, 352(%rdi)
  vpunpckhqdq %ymm13, %ymm3, %ymm14
  vpunpckhqdq %ymm5, %ymm9, %ymm15
  vinserti128 $1, %xmm15, %ymm14, %ymm2
  vmovdqu %ymm2, 192(%rdi)
  vperm2i128 $49, %ymm15, %ymm14, %ymm7
  vmovdqu %ymm7, 512(%rdi)
  vpermq $0, %ymm0, %ymm10
  vmovq %xmm10, 64(%rdi)
  vpermq $1, %ymm0, %ymm11
  vmovq %xmm11, 224(%rdi)
  vpermq $2, %ymm0, %ymm12
  vmovq %xmm12, 384(%rdi)
  vpermq $3, %ymm0, %ymm4
  vmovq %xmm4, 544(%rdi)
  ret
  .p2align 4
Lu_avx2chain521mul:
  movq 48(,%rsi,1), %rdx
  vpbroadcastq -88(%rbx), %ymm0
  vmovdqu -36(%rsi), %ymm1
  vpbroadcastq -96(%rbx), %ymm2
  vmovdqu -92(%rsi), %ymm3
  vpbroadcastd -60(%rbx), %ymm4
  vpbroadcastq -32(%rbx), %ymm5
  vpmuludq -96(%rsi), %ymm5, %ymm6
  vmovdqu -100(%rsi), %ymm7
  vpmuludq %ymm3, %ymm4, %ymm8
  vpaddd %ymm5, %ymm4, %ymm9
  vpbroadcastd -124(%rbx), %ymm10
  vpmuludq %ymm3, %ymm10, %ymm11
  vpmuludq -32(%rsi), %ymm2, %ymm12
  vpmuludq -40(%rsi), %ymm5, %ymm5
  vpmuludq -104(%rsi), %ymm0, %ymm13
  vpaddd -96(%rsi), %ymm3, %ymm3
  vpaddd %ymm2, %ymm10, %ymm14
  vpmuludq %ymm3, %ymm14, %ymm15
  vpaddq %ymm6, %ymm12, %ymm6
  vpmuludq -96(%rsi), %ymm2, %ymm2
  vpaddq %ymm5, %ymm2, %ymm2
  vpmuludq %ymm1, %ymm4, %ymm4
  vpaddq %ymm4, %ymm11, %ymm4
  vpmuludq -40(%rsi), %ymm0, %ymm5
  vpbroadcastd -116(%rbx), %ymm11
  vpaddq %ymm5, %ymm6, %ymm5
  mulxq -128(%rbx), %rax, %rcx
  vpaddd %ymm0, %ymm11, %ymm0
  movq 120(,%rsi,1), %rdx
  vpaddq %ymm13, %ymm2, %ymm2
  vpmuludq %ymm3, %ymm9, %ymm3
  vpbroadcastd -52(%rbx), %ymm6
  vpmuludq %ymm7, %ymm6, %ymm12
  vpmuludq %ymm7, %ymm11, %ymm13
  vpmuludq %ymm1, %ymm11, %ymm11
  vpaddd -40(%rsi), %ymm1, %ymm1
  vpmuludq %ymm1, %ymm9, %ymm9
  vpaddq %ymm9, %ymm15, %ymm9
  vpaddq %ymm13, %ymm4, %ymm4
  vpaddd -104(%rsi), %ymm7, %ymm7
  vmovdqu -28(%rsi), %ymm13
  vpbroadcastq -80(%rbx), %ymm15
  vpmuludq %ymm13, %ymm10, %ymm10
  vpaddd -32(%rsi), %ymm13, %ymm13
  vpmuludq %ymm13, %ymm14, %ymm13
  vpaddq %ymm3, %ymm13, %ymm3
  vpaddq %ymm8, %ymm10, %ymm8
  vpbroadcastq -24(%rbx), %ymm10
  vpmuludq %ymm7, %ymm0, %ymm13
  vpbroadcastd -108(%rbx), %ymm14
  mulxq -64(%rbx), %r8, %r9
  movq 88(,%rsi,1), %rdx
  vpaddq %ymm11, %ymm8, %ymm8
  mulxq -120(%rbx), %r10, %r11
  addq %r8, %rax
  vpaddq %ymm12, %ymm8, %ymm8
  adcq %r9, %rcx
  movq 112(,%rsi,1), %rdx
  vpaddd %ymm10, %ymm6, %ymm11
  vmovdqu -44(%rsi), %ymm12
  mulxq -56(%rbx), %r8, %r9
  addq %r10, %rax
  vpmuludq %ymm1, %ymm0, %ymm0
  vpaddq %ymm0, %ymm3, %ymm0
  adcq %r11, %rcx
  addq %r8, %rax
  adcq %r9, %rcx
  vpmuludq -48(%rsi), %ymm10, %ymm1
  vpaddq %ymm1, %ymm2, %ymm1
  vmovdqu -108(%rsi), %ymm2
  vpaddd -112(%rsi), %ymm2, %ymm3
  vpaddq %ymm13, %ymm9, %ymm9
  vpmuludq %ymm7, %ymm11, %ymm7
  vpaddq %ymm7, %ymm0, %ymm0
  vpmuludq -48(%rsi), %ymm15, %ymm7
  vpmuludq %ymm12, %ymm6, %ymm6
  vpaddd %ymm15, %ymm14, %ymm13
  movq 80(,%rsi,1), %rdx
  vpmuludq -104(%rsi), %ymm10, %ymm10
  vpmuludq -112(%rsi), %ymm15, %ymm15
  mulxq -112(%rbx), %r10, %r11
  movq 104(,%rsi,1), %rdx
  vpaddq %ymm6, %ymm4, %ymm4
  vpaddd -48(%rsi), %ymm12, %ymm6
  vpmuludq %ymm6, %ymm11, %ymm11
  vpaddq %ymm11, %ymm9, %ymm9
  vpbroadcastq -16(%rbx), %ymm11
  vpaddq %ymm10, %ymm5, %ymm5
  vpmuludq %ymm3, %ymm13, %ymm10
  mulxq -48(%rbx), %r8, %r9
  vpaddq %ymm10, %ymm9, %ymm9
  vpmuludq %ymm2, %ymm14, %ymm10
  vpaddq %ymm7, %ymm5, %ymm5
  vpmuludq %ymm6, %ymm13, %ymm6
  vpaddq %ymm15, %ymm1, %ymm1
  vpaddq %ymm6, %ymm0, %ymm0
  vpmuludq %ymm12, %ymm14, %ymm6
  vpmuludq -112(%rsi), %ymm11, %ymm7
  vpaddq %ymm7, %ymm5, %ymm5
  vpbroadcastq -72(%rbx), %ymm7
  vpmuludq -56(%rsi), %ymm11, %ymm12
  vpaddq %ymm12, %ymm1, %ymm1
  vpaddq %ymm6, %ymm8, %ymm6
  vpbroadcastd -44(%rbx), %ymm8
  vpbroadcastd -36(%rbx), %ymm12
  vmovdqu -52(%rsi), %ymm13
  vpmuludq %ymm2, %ymm8, %ymm2
  vpmuludq -56(%rsi), %ymm7, %ymm14
  vmovdqu -60(%rsi), %ymm15
  vpaddq %ymm14, %ymm5, %ymm5
  vpbroadcastd -100(%rbx), %ymm14
  addq %r10, %rax
  vpaddq %ymm10, %ymm4, %ymm4
  vpaddd %ymm11, %ymm8, %ymm10
  vpaddd -56(%rsi), %ymm13, %ymm11
  vpmuludq %ymm3, %ymm10, %ymm3
  adcq %r11, %rcx
  vpaddq %ymm3, %ymm0, %ymm0
  vpmuludq %ymm13, %ymm8, %ymm3
  vpaddq %ymm3, %ymm4, %ymm3
  movq 72(,%rsi,1), %rdx
  vmovdqu -116(%rsi), %ymm4
  vpmuludq %ymm4, %ymm14, %ymm8
  vpaddq %ymm8, %ymm3, %ymm3
  vpmuludq %ymm15, %ymm12, %ymm8
  vpaddq %ymm8, %ymm3, %ymm8
  vpmuludq %ymm11, %ymm10, %ymm3
  vpmuludq %ymm13, %ymm14, %ymm10
  vpaddq %ymm2, %ymm6, %ymm2
  vpmuludq -120(%rsi), %ymm7, %ymm6
  vpaddq %ymm6, %ymm1, %ymm1
  vpaddq %ymm10, %ymm2, %ymm2
  vpbroadcastd 36(%rbx), %ymm6
  vpaddd -120(%rsi), %ymm4, %ymm10
  vpmuludq -128(%rsi), %ymm6, %ymm13
  vpaddd %ymm7, %ymm14, %ymm7
  vpmuludq %ymm11, %ymm7, %ymm11
  mulxq -104(%rbx), %r10, %r11
  addq %r8, %rax
  adcq %r9, %rcx
  movq 96(,%rsi,1), %rdx
  mulxq -40(%rbx), %r8, %r9
  vpmuludq %ymm10, %ymm7, %ymm7
  vpmuludq %ymm4, %ymm12, %ymm4
  vpaddq %ymm11, %ymm0, %ymm0
  vpbroadcastq -8(%rbx), %ymm11
  vpmuludq -120(%rsi), %ymm11, %ymm14
  vpaddq %ymm3, %ymm9, %ymm3
  vpaddq %ymm7, %ymm3, %ymm3
  movq 64(,%rsi,1), %rdx
  vpaddq %ymm14, %ymm5, %ymm5
  vpbroadcastd 44(%rbx), %ymm7
  vpaddd %ymm6, %ymm7, %ymm9
  vpaddq %ymm4, %ymm2, %ymm2
  vpaddd -64(%rsi), %ymm15, %ymm4
  vpmuludq %ymm4, %ymm9, %ymm14
  vpmuludq -64(%rsi), %ymm6, %ymm6
  vpaddd %ymm11, %ymm12, %ymm12
  addq %r10, %rax
  adcq %r11, %rcx
  addq %r8, %rax
  adcq %r9, %rcx
  mulxq 40(%rbx), %r10, %r11
  vpmuludq %ymm10, %ymm12, %ymm10
  vpmuludq -64(%rsi), %ymm11, %ymm11
  vpmuludq %ymm4, %ymm12, %ymm4
  vpmuludq %ymm15, %ymm7, %ymm12
  vpaddq %ymm10, %ymm0, %ymm0
  vpaddq %ymm14, %ymm0, %ymm0
  vpaddq %ymm4, %ymm3, %ymm4
  vpaddq %ymm12, %ymm2, %ymm3
  vmovdqu -124(%rsi), %ymm2
  vpmuludq %ymm2, %ymm7, %ymm7
  vpsubq %ymm3, %ymm0, %ymm0
  vpaddq %ymm6, %ymm5, %ymm6
  vpaddq %ymm7, %ymm8, %ymm7
  vpsubq %ymm6, %ymm0, %ymm5
  vpaddq %ymm11, %ymm1, %ymm0
  vpaddq %ymm6, %ymm7, %ymm1
  vpaddd -128(%rsi), %ymm2, %ymm2
  vpmuludq %ymm2, %ymm9, %ymm2
  vpaddq %ymm13, %ymm0, %ymm0
  addq %r10, %rax
  adcq %r11, %rcx
  vpaddq %ymm2, %ymm4, %ymm2
  vpsubq %ymm7, %ymm2, %ymm2
  vpsubq %ymm0, %ymm2, %ymm4
  ret
  .p2align 4
Lu_avx2chain521sqr:
  vmovdqu -32(%rsi), %ymm0
  vmovdqu -28(%rsi), %ymm1
  vpsubd %ymm1, %ymm0, %ymm2
  vmovdqu -84(%rsi), %ymm3
  vmovdqu -88(%rsi), %ymm4
  vpsubd %ymm3, %ymm4, %ymm5
  vmovdqu -40(%rsi), %ymm6
  vmovdqu -80(%rsi), %ymm7
  vmovdqu -96(%rsi), %ymm8
  vpmuldq %ymm8, %ymm0, %ymm9
  vpmuldq %ymm4, %ymm6, %ymm10
  vpmuldq %ymm7, %ymm6, %ymm11
  movq 32(,%rsi,1), %rax
  vmovdqu -36(%rsi), %ymm12
  vpsubd %ymm12, %ymm6, %ymm6
  vmovdqu -92(%rsi), %ymm13
  vpsubd %ymm13, %ymm8, %ymm8
  vpmuldq %ymm5, %ymm6, %ymm14
  vpmuldq %ymm8, %ymm2, %ymm8
  vpaddq %ymm14, %ymm8, %ymm8
  vpaddq %ymm10, %ymm9, %ymm9
  vpmuldq %ymm13, %ymm1, %ymm10
  vpmuldq %ymm3, %ymm1, %ymm1
  vpmuldq %ymm4, %ymm0, %ymm0
  vpaddq %ymm11, %ymm0, %ymm0
  vpmuldq %ymm3, %ymm12, %ymm3
  vmovdqu -76(%rsi), %ymm4
  vpaddq %ymm3, %ymm10, %ymm3
  vmovdqu -44(%rsi), %ymm10
  vmovdqu -48(%rsi), %ymm11
  vpsubd %ymm4, %ymm7, %ymm13
  vpmuldq %ymm4, %ymm12, %ymm12
  vmovdqu -72(%rsi), %ymm14
  vpmuldq %ymm4, %ymm10, %ymm4
  vpaddq %ymm12, %ymm1, %ymm1
  vpmuldq %ymm13, %ymm6, %ymm6
  vpmuldq %ymm7, %ymm11, %ymm7
  vpaddq %ymm4, %ymm3, %ymm3
  vmovdqu -56(%rsi), %ymm4
  vmovdqu -24(%rsi), %ymm12
  vpmuldq %ymm14, %ymm11, %ymm15
  vpaddq %ymm7, %ymm9, %ymm7
  vpmuldq %ymm14, %ymm4, %ymm9
  vpaddq %ymm9, %ymm7, %ymm7
  vmovdqu -68(%rsi), %ymm9
  vpmuldq %ymm5, %ymm2, %ymm2
  vpaddq %ymm6, %ymm2, %ymm2
  vmovdqu -64(%rsi), %ymm5
  vpmuldq %ymm9, %ymm10, %ymm6
  vpsubd %ymm10, %ymm11, %ymm10
  vpmuldq %ymm13, %ymm10, %ymm11
  vpaddq %ymm11, %ymm8, %ymm8
  vpaddq %ymm15, %ymm0, %ymm0
  vpmuldq %ymm5, %ymm4, %ymm11
  vpaddq %ymm6, %ymm1, %ymm6
  vpsubd %ymm9, %ymm14, %ymm1
  vpaddq %ymm11, %ymm0, %ymm0
  vmovdqu -52(%rsi), %ymm11
  vpmuldq %ymm12, %ymm12, %ymm13
  vpmuldq %ymm9, %ymm11, %ymm9
  vpaddq %ymm9, %ymm3, %ymm3
  vpaddq %ymm0, %ymm13, %ymm9
  vmovdqu -60(%rsi), %ymm13
  vpaddq %ymm9, %ymm3, %ymm9
  vpmuldq %ymm1, %ymm10, %ymm10
  vpaddq %ymm10, %ymm2, %ymm2
  vpsubd %ymm13, %ymm5, %ymm10
  vpsubd %ymm11, %ymm4, %ymm4
  imulq 8(%rsi)
  movq %rdx, %r8
  movq %rax, %rcx
  movq 40(,%rsi,1), %rax
  imulq 120(%rsi)
  addq %rax, %rcx
  movq 48(,%rsi,1), %rax
  vpaddq %ymm9, %ymm9, %ymm9
  vpmuldq %ymm13, %ymm11, %ymm11
  adcq %rdx, %r8
  imulq 112(%rsi)
  addq %rax, %rcx
  movq 56(,%rsi,1), %rax
  vpaddq %ymm7, %ymm7, %ymm14
  adcq %rdx, %r8
  imulq 104(%rsi)
  vpmuldq %ymm1, %ymm4, %ymm1
  addq %rax, %rcx
  adcq %rdx, %r8
  vpmuldq %ymm13, %ymm13, %ymm15
  vpmuldq %ymm10, %ymm4, %ymm4
  vpaddq %ymm1, %ymm8, %ymm8
  vpaddq %ymm4, %ymm2, %ymm2
  vpaddq %ymm7, %ymm3, %ymm3
  vpmuldq %ymm13, %ymm5, %ymm4
  vpaddq %ymm9, %ymm15, %ymm1
  vpaddq %ymm11, %ymm6, %ymm6
  vpaddq %ymm0, %ymm6, %ymm7
  movq 96(,%rsi,1), %rax
  vpmuldq %ymm5, %ymm5, %ymm0
  vpaddq %ymm14, %ymm0, %ymm0
  vpsubq %ymm8, %ymm3, %ymm8
  vmovdqu -20(%rsi), %ymm3
  vpsubq %ymm2, %ymm7, %ymm2
  vpmuldq -92(%rsi), %ymm12, %ymm5
  vpmuldq %ymm3, %ymm3, %ymm3
  vpaddq %ymm6, %ymm3, %ymm3
  addq %rcx, %rcx
  adcq %r8, %r8
  imulq %rax
  vpaddq %ymm3, %ymm3, %ymm3
  vpaddq %ymm2, %ymm5, %ymm5
  addq %rax, %rcx
  adcq %rdx, %r8
  movq %rcx, %rax
  movq %r8, %rcx
  vpaddq %ymm8, %ymm4, %ymm4
  ret
  .p2align 4
Lu_avx2chain521close29f:
  vpsrlq $29, %ymm1, %ymm2
  vpaddq %ymm5, %ymm2, %ymm6
  vpsrlq $29, %ymm6, %ymm7
  vpaddq %ymm3, %ymm7, %ymm8
  addq %rax, %rax
  adcq %rcx, %rcx
  shrq $7, %rax
  vmovq %rcx, %xmm9
  vpermq $147, %ymm8, %ymm10
  vpaddq %ymm9, %ymm0, %ymm11
  vpsrlvq Lu_wide+36736(%rip), %ymm10, %ymm12
  vpaddq %ymm12, %ymm11, %ymm13
  vmovq %xmm10, %rbx
  bzhiq %r14, %rbx, %rsi
  leaq (%rax,%rsi,1), %rax
  vpsllq $29, %ymm4, %ymm14
  vpsllq $29, %ymm5, %ymm15
  vpaddq %ymm15, %ymm1, %ymm2
  vpand Lu_wide+36768(%rip), %ymm2, %ymm6
  vpaddq %ymm14, %ymm13, %ymm3
  vpand Lu_wide+36768(%rip), %ymm3, %ymm0
  vpsrlq $29, %ymm13, %ymm7
  vpaddq %ymm4, %ymm7, %ymm8
  vpsrlq $29, %ymm8, %ymm9
  vpaddq %ymm9, %ymm6, %ymm1
  vpsllq $3, %ymm0, %ymm12
  vpsllq $3, %ymm1, %ymm11
  leaq (,%rax,8), %r8
  vpand Lu_wide+36800(%rip), %ymm0, %ymm10
  vpblendd $170, %ymm12, %ymm10, %ymm5
  vpand Lu_wide+36800(%rip), %ymm1, %ymm15
  vpblendd $170, %ymm11, %ymm15, %ymm2
  vpaddd %ymm5, %ymm5, %ymm14
  vmovdqu %ymm14, -72(%rbp)
  vmovdqu %ymm2, -32(%rbp)
  vmovdqu %ymm5, -96(%rbp)
  vpaddd %ymm2, %ymm2, %ymm3
  vmovdqu %ymm3, -128(%rbp)
  andnq %rax, %r15, %r9
  leaq (%rax,%r9,8), %r10
  subq %r9, %r10
  leaq (%r10,%r10,1), %r11
  movq %r11, -40(%rbp)
  vmovdqu %ymm12, 64(%rbp)
  vmovdqu %ymm11, 96(%rbp)
  movq %r8, 48(%rbp)
  ret
  .p2align 4
Lu_avx2chain521close29:
  vpsrlq $29, %ymm1, %ymm2
  vpaddq %ymm5, %ymm2, %ymm6
  vpsrlq $29, %ymm6, %ymm7
  vpaddq %ymm3, %ymm7, %ymm8
  addq %rax, %rax
  adcq %rcx, %rcx
  shrq $7, %rax
  vmovq %rcx, %xmm9
  vpermq $147, %ymm8, %ymm10
  vpaddq %ymm9, %ymm0, %ymm11
  vpsrlvq Lu_wide+36736(%rip), %ymm10, %ymm12
  vpaddq %ymm12, %ymm11, %ymm13
  vmovq %xmm10, %rbx
  bzhiq %r14, %rbx, %rsi
  leaq (%rax,%rsi,1), %rax
  vpsllq $29, %ymm4, %ymm14
  vpsllq $29, %ymm5, %ymm15
  vpaddq %ymm15, %ymm1, %ymm2
  vpand Lu_wide+36768(%rip), %ymm2, %ymm6
  vpaddq %ymm14, %ymm13, %ymm3
  vpand Lu_wide+36768(%rip), %ymm3, %ymm0
  vpsrlq $29, %ymm13, %ymm7
  vpaddq %ymm4, %ymm7, %ymm8
  vpsrlq $29, %ymm8, %ymm9
  vpaddq %ymm9, %ymm6, %ymm1
  ret
  .p2align 4
Lu_avx2chain521close30f:
  vpsrlq $30, %ymm1, %ymm2
  vpaddq %ymm5, %ymm2, %ymm6
  vpsrlq $28, %ymm6, %ymm7
  vpaddq %ymm3, %ymm7, %ymm8
  addq %rax, %rax
  adcq %rcx, %rcx
  shrq $7, %rax
  vmovq %rcx, %xmm9
  vpermq $147, %ymm8, %ymm10
  vpaddq %ymm9, %ymm0, %ymm11
  vpsrlvq Lu_wide+36736(%rip), %ymm10, %ymm12
  vpaddq %ymm12, %ymm11, %ymm13
  vmovq %xmm10, %rbx
  bzhiq %r14, %rbx, %rsi
  leaq (%rax,%rsi,1), %rax
  vpsllq $30, %ymm4, %ymm14
  vpsllq $30, %ymm5, %ymm15
  vpaddq %ymm15, %ymm1, %ymm2
  vpand Lu_wide+36768(%rip), %ymm2, %ymm6
  vpaddq %ymm14, %ymm13, %ymm3
  vpand Lu_wide+36768(%rip), %ymm3, %ymm0
  vpsrlq $30, %ymm13, %ymm7
  vpaddq %ymm4, %ymm7, %ymm8
  vpsrlq $28, %ymm8, %ymm9
  vpaddq %ymm9, %ymm6, %ymm1
  vpsllq $3, %ymm0, %ymm12
  vpsllq $3, %ymm1, %ymm11
  leaq (,%rax,8), %r8
  vpand Lu_wide+36800(%rip), %ymm0, %ymm10
  vpblendd $170, %ymm12, %ymm10, %ymm5
  vpand Lu_wide+36800(%rip), %ymm1, %ymm15
  vpblendd $170, %ymm11, %ymm15, %ymm2
  vpaddd %ymm5, %ymm5, %ymm14
  vmovdqu %ymm14, -72(%rbp)
  vmovdqu %ymm2, -32(%rbp)
  vmovdqu %ymm5, -96(%rbp)
  vpaddd %ymm2, %ymm2, %ymm3
  vmovdqu %ymm3, -128(%rbp)
  andnq %rax, %r15, %r9
  leaq (%rax,%r9,8), %r10
  subq %r9, %r10
  leaq (%r10,%r10,1), %r11
  movq %r11, -40(%rbp)
  vmovdqu %ymm12, 64(%rbp)
  vmovdqu %ymm11, 96(%rbp)
  movq %r8, 48(%rbp)
  ret
  .p2align 4
Lu_avx2chain521carryf:
  vpsrlq $58, %ymm1, %ymm2
  vpermq $147, %ymm2, %ymm3
  shrxq %r14, %rax, %rbx
  vmovq %rbx, %xmm4
  vpblendd $3, %ymm4, %ymm3, %ymm5
  bzhiq %r14, %rax, %rcx
  vmovq %xmm3, %rsi
  leaq (%rcx,%rsi,1), %rax
  vpand Lu_wide+36768(%rip), %ymm0, %ymm6
  vpaddq %ymm5, %ymm6, %ymm7
  vpand Lu_wide+36768(%rip), %ymm1, %ymm8
  vpsrlq $58, %ymm0, %ymm9
  vpaddq %ymm9, %ymm8, %ymm1
  vpsllq $3, %ymm7, %ymm10
  vpsllq $3, %ymm1, %ymm11
  leaq (,%rax,8), %r8
  vpand Lu_wide+36800(%rip), %ymm7, %ymm12
  vpblendd $170, %ymm10, %ymm12, %ymm13
  vpand Lu_wide+36800(%rip), %ymm1, %ymm14
  vpblendd $170, %ymm11, %ymm14, %ymm15
  vpaddd %ymm13, %ymm13, %ymm2
  vmovdqu %ymm2, -72(%rbp)
  vmovdqu %ymm15, -32(%rbp)
  vmovdqu %ymm13, -96(%rbp)
  vpaddd %ymm15, %ymm15, %ymm4
  vmovdqu %ymm4, -128(%rbp)
  andnq %rax, %r15, %r9
  leaq (%rax,%r9,8), %r10
  subq %r9, %r10
  leaq (%r10,%r10,1), %r11
  movq %r11, -40(%rbp)
  vmovdqu %ymm10, 64(%rbp)
  vmovdqu %ymm11, 96(%rbp)
  movq %r8, 48(%rbp)
  vmovdqa %ymm7, %ymm0
  ret
  .p2align 4
Lu_avx2chain521carrys:
  vpsrlq $58, %ymm1, %ymm2
  vpermq $147, %ymm2, %ymm3
  shrxq %r14, %rax, %rbx
  vmovq %rbx, %xmm4
  vpblendd $3, %ymm4, %ymm3, %ymm5
  bzhiq %r14, %rax, %rcx
  vmovq %xmm3, %rsi
  leaq (%rcx,%rsi,1), %rax
  vpand Lu_wide+36768(%rip), %ymm0, %ymm6
  vpaddq %ymm5, %ymm6, %ymm7
  vpand Lu_wide+36768(%rip), %ymm1, %ymm8
  vpsrlq $58, %ymm0, %ymm9
  vpaddq %ymm9, %ymm8, %ymm1
  vpsllq $3, %ymm7, %ymm10
  vpsllq $3, %ymm1, %ymm11
  leaq (,%rax,8), %r8
  vmovdqu %ymm10, -128(%rbp)
  vpand Lu_wide+36800(%rip), %ymm7, %ymm12
  vmovdqu %ymm12, -96(%rbp)
  vmovdqu %ymm11, -64(%rbp)
  vpand Lu_wide+36800(%rip), %ymm1, %ymm13
  vmovdqu %ymm13, -32(%rbp)
  movq %r8, 40(%rbp)
  rorxl $3, %r8d, %r9d
  movl %r9d, 36(%rbp)
  vmovdqa %ymm7, %ymm0
  ret
  .p2align 4
Lu_avx2chain521keepq:
  vpunpcklqdq %ymm1, %ymm0, %ymm2
  vpunpckhqdq %ymm1, %ymm0, %ymm3
  vinserti128 $1, %xmm3, %ymm2, %ymm4
  vperm2i128 $49, %ymm3, %ymm2, %ymm5
  vpsllq $3, %ymm4, %ymm6
  vpsllq $3, %ymm5, %ymm7
  vpand Lu_wide+36800(%rip), %ymm4, %ymm8
  vpblendd $170, %ymm6, %ymm8, %ymm9
  vpand Lu_wide+36800(%rip), %ymm5, %ymm10
  vpblendd $170, %ymm7, %ymm10, %ymm11
  andnq %rax, %r15, %rbx
  leaq (%rax,%rbx,8), %rcx
  subq %rbx, %rcx
  vpaddd %ymm11, %ymm11, %ymm12
  vmovdqu %ymm12, -104(%rbp)
  vmovdqu %ymm9, -64(%rbp)
  vmovdqu %ymm11, -32(%rbp)
  leaq (%rcx,%rcx,1), %rsi
  movq %rsi, -72(%rbp)
  movq %rcx, (%rbp)
  leaq (,%rax,8), %r8
  movq %r8, 8(%rbp)
  vmovdqu %ymm6, 32(%rbp)
  vmovdqu %ymm7, 96(%rbp)
  ret
  .p2align 4
Lu_avx2chain521head:
  leaq 1152(%rdi), %rsi
  call Lu_avx2chain521sqr
  leaq 1920(%rdi), %rsi
  leaq 2176(%rdi), %rbx
  addq %rax, %rax
  vpbroadcastq -96(%rbx), %ymm2
  vpsllq $30, %ymm5, %ymm6
  vpmuludq -96(%rsi), %ymm2, %ymm7
  vmovdqu 1280(%rdi), %ymm8
  vpbroadcastq -32(%rbx), %ymm9
  vpmuludq -32(%rsi), %ymm2, %ymm10
  vpmuludq -40(%rsi), %ymm9, %ymm11
  vpsrlq $30, %ymm1, %ymm12
  vpaddq %ymm5, %ymm12, %ymm5
  adcq %rcx, %rcx
  vpaddq %ymm11, %ymm7, %ymm7
  vmovq %rcx, %xmm11
  vpsrlq $28, %ymm5, %ymm5
  vpaddq %ymm3, %ymm5, %ymm3
  vpaddq %ymm11, %ymm0, %ymm0
  vpermq $147, %ymm3, %ymm3
  vmovq %xmm3, %r8
  vpaddq %ymm6, %ymm1, %ymm1
  vpaddq Lu_wide+36832(%rip), %ymm8, %ymm5
  vpbroadcastd -124(%rbx), %ymm6
  bzhiq %r14, %r8, %r9
  movq 48(,%rsi,1), %rdx
  vmovdqu -28(%rsi), %ymm8
  shrq $7, %rax
  vpmuludq -96(%rsi), %ymm9, %ymm11
  leaq (%rax,%r9,1), %r10
  leaq (,%r10,8), %r11
  movq %r11, %rcx
  addq 64(%r13), %rcx
  vmovdqu 1312(%rdi), %ymm12
  vpaddq Lu_wide+36864(%rip), %ymm12, %ymm12
  vpaddq %ymm11, %ymm10, %ymm10
  vpaddd -32(%rsi), %ymm8, %ymm11
  vpsrlvq Lu_wide+36736(%rip), %ymm3, %ymm3
  vpsllq $30, %ymm4, %ymm13
  vpaddq %ymm3, %ymm0, %ymm0
  vpaddd %ymm2, %ymm6, %ymm2
  addq 1344(%rdi), %rcx
  addq 1344(%rdi), %rcx
  vpsrlq $30, %ymm0, %ymm3
  vpmuludq %ymm11, %ymm2, %ymm11
  vpaddq %ymm13, %ymm0, %ymm0
  vpand Lu_wide+36768(%rip), %ymm0, %ymm0
  vpmuludq %ymm8, %ymm6, %ymm8
  vpand Lu_wide+36768(%rip), %ymm1, %ymm1
  vpsllq $3, %ymm0, %ymm0
  vpaddq %ymm4, %ymm3, %ymm3
  vpsrlq $28, %ymm3, %ymm3
  vpaddq %ymm3, %ymm1, %ymm1
  movq %rcx, 1472(%rdi)
  movq 1344(,%rdi,1), %r8
  vpbroadcastq -88(%rbx), %ymm3
  vmovdqu -36(%rsi), %ymm4
  vpbroadcastd -60(%rbx), %ymm13
  vpmuludq -40(%rsi), %ymm3, %ymm14
  vpaddq %ymm14, %ymm10, %ymm10
  vpaddd -40(%rsi), %ymm4, %ymm14
  vpsllq $3, %ymm1, %ymm1
  vpsubq %ymm1, %ymm12, %ymm12
  vpsubq %ymm0, %ymm5, %ymm5
  vmovdqu %ymm12, 1568(%rdi)
  mulxq -128(%rbx), %rax, %rcx
  vpaddq 32(%r13), %ymm1, %ymm1
  addq Lu_constants+1368(%rip), %r8
  vmovdqu -92(%rsi), %ymm12
  vpmuludq %ymm12, %ymm6, %ymm6
  subq %r11, %r8
  vmovdqu %ymm5, 1536(%rdi)
  vpmuludq -104(%rsi), %ymm3, %ymm5
  vpaddd %ymm9, %ymm13, %ymm9
  vpmuludq %ymm4, %ymm13, %ymm15
  vpmuludq %ymm12, %ymm13, %ymm13
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddq %ymm5, %ymm7, %ymm5
  vpaddd -96(%rsi), %ymm12, %ymm7
  movq %r8, 1600(%rdi)
  vpmuludq %ymm7, %ymm2, %ymm2
  vpbroadcastd -116(%rbx), %ymm12
  movq 120(,%rsi,1), %rdx
  mulxq -64(%rbx), %r9, %r10
  movq 88(,%rsi,1), %rdx
  vpaddq %ymm15, %ymm6, %ymm6
  vpaddq 1312(%rdi), %ymm1, %ymm1
  vpaddq 1312(%rdi), %ymm1, %ymm1
  vmovdqu %ymm1, 1440(%rdi)
  vpbroadcastq -24(%rbx), %ymm1
  vpmuludq -48(%rsi), %ymm1, %ymm13
  vmovdqu -100(%rsi), %ymm15
  vpaddq %ymm13, %ymm5, %ymm5
  vpmuludq %ymm14, %ymm9, %ymm13
  vpmuludq %ymm7, %ymm9, %ymm7
  mulxq -120(%rbx), %r11, %r8
  addq %r9, %rax
  vpaddq %ymm7, %ymm11, %ymm7
  adcq %r10, %rcx
  vpaddd %ymm3, %ymm12, %ymm3
  vpmuludq %ymm14, %ymm3, %ymm9
  vpbroadcastq -80(%rbx), %ymm11
  movq 112(,%rsi,1), %rdx
  mulxq -56(%rbx), %r9, %r10
  addq %r11, %rax
  adcq %r8, %rcx
  movq 80(,%rsi,1), %rdx
  addq %r9, %rax
  adcq %r10, %rcx
  vpmuludq %ymm4, %ymm12, %ymm4
  vpaddq %ymm4, %ymm8, %ymm4
  vpmuludq -104(%rsi), %ymm1, %ymm8
  mulxq -112(%rbx), %r11, %r8
  movq 104(,%rsi,1), %rdx
  addq %r11, %rax
  adcq %r8, %rcx
  vpaddq %ymm8, %ymm10, %ymm8
  vpaddq %ymm13, %ymm2, %ymm2
  vpmuludq -48(%rsi), %ymm11, %ymm10
  vpaddq %ymm10, %ymm8, %ymm8
  vpmuludq %ymm15, %ymm12, %ymm10
  vpaddd -104(%rsi), %ymm15, %ymm12
  vpaddq %ymm10, %ymm6, %ymm6
  vpmuludq -112(%rsi), %ymm11, %ymm10
  vpaddq %ymm10, %ymm5, %ymm5
  vmovdqu -108(%rsi), %ymm10
  vpbroadcastd -52(%rbx), %ymm13
  vpaddd %ymm1, %ymm13, %ymm1
  vmovdqu -44(%rsi), %ymm14
  vpmuludq %ymm12, %ymm3, %ymm3
  vpaddq (%r13), %ymm0, %ymm0
  vpaddq %ymm3, %ymm2, %ymm2
  vpmuludq %ymm15, %ymm13, %ymm3
  vpmuludq %ymm12, %ymm1, %ymm12
  vpbroadcastq -16(%rbx), %ymm15
  vpaddq %ymm3, %ymm4, %ymm3
  vpbroadcastd -108(%rbx), %ymm4
  vpaddd %ymm11, %ymm4, %ymm11
  vpaddq %ymm9, %ymm7, %ymm7
  vpmuludq %ymm14, %ymm4, %ymm9
  vpaddq 1280(%rdi), %ymm0, %ymm0
  vpaddq 1280(%rdi), %ymm0, %ymm0
  vpmuludq %ymm10, %ymm4, %ymm4
  vpaddq %ymm12, %ymm7, %ymm7
  vpaddd -48(%rsi), %ymm14, %ymm12
  vpmuludq %ymm14, %ymm13, %ymm13
  vpaddq %ymm13, %ymm6, %ymm6
  vpmuludq %ymm12, %ymm1, %ymm1
  vpmuludq %ymm12, %ymm11, %ymm12
  vpbroadcastd -44(%rbx), %ymm13
  vpaddq %ymm9, %ymm3, %ymm3
  vpaddq %ymm1, %ymm2, %ymm1
  vpaddq %ymm12, %ymm7, %ymm2
  vmovdqu -52(%rsi), %ymm7
  vpaddd -112(%rsi), %ymm10, %ymm9
  vpmuludq %ymm9, %ymm11, %ymm11
  vpaddq %ymm11, %ymm1, %ymm1
  vpbroadcastd -100(%rbx), %ymm11
  vpmuludq %ymm10, %ymm13, %ymm10
  vpaddd %ymm15, %ymm13, %ymm12
  vpaddq %ymm10, %ymm3, %ymm3
  vpmuludq -112(%rsi), %ymm15, %ymm10
  vpmuludq %ymm7, %ymm11, %ymm14
  vmovdqu %ymm0, 1408(%rdi)
  vpmuludq %ymm7, %ymm13, %ymm0
  vpmuludq -56(%rsi), %ymm15, %ymm13
  vpaddq %ymm13, %ymm5, %ymm13
  mulxq -48(%rbx), %r9, %r10
  vpbroadcastq -8(%rbx), %ymm5
  vpaddq %ymm14, %ymm3, %ymm3
  vpaddq %ymm4, %ymm6, %ymm4
  vmovdqu -116(%rsi), %ymm6
  vpbroadcastd -36(%rbx), %ymm14
  vpmuludq %ymm6, %ymm14, %ymm15
  vpaddq %ymm15, %ymm3, %ymm3
  vpaddq %ymm0, %ymm4, %ymm0
  vpmuludq %ymm9, %ymm12, %ymm4
  vpbroadcastq -72(%rbx), %ymm9
  vpaddq %ymm4, %ymm2, %ymm2
  vpaddd %ymm9, %ymm11, %ymm4
  vpaddd -56(%rsi), %ymm7, %ymm7
  vpmuludq %ymm7, %ymm4, %ymm15
  vpaddq %ymm15, %ymm2, %ymm2
  movq 72(,%rsi,1), %rdx
  mulxq -104(%rbx), %r11, %r8
  vpmuludq %ymm6, %ymm11, %ymm11
  vpaddq %ymm11, %ymm0, %ymm0
  addq %r9, %rax
  adcq %r10, %rcx
  addq %r11, %rax
  vmovdqu -60(%rsi), %ymm11
  vpaddq %ymm10, %ymm8, %ymm8
  vpmuludq %ymm11, %ymm14, %ymm10
  vpaddq %ymm10, %ymm0, %ymm0
  vpbroadcastd 44(%rbx), %ymm10
  vpmuludq -56(%rsi), %ymm9, %ymm15
  vpmuludq %ymm7, %ymm12, %ymm7
  movq 96(,%rsi,1), %rdx
  vpaddq %ymm7, %ymm1, %ymm1
  vpmuludq -120(%rsi), %ymm5, %ymm7
  mulxq -40(%rbx), %r9, %r10
  movq 64(,%rsi,1), %rdx
  adcq %r8, %rcx
  mulxq 40(%rbx), %r11, %r8
  addq %r9, %rax
  adcq %r10, %rcx
  addq %r11, %rax
  vpaddd -120(%rsi), %ymm6, %ymm6
  vpmuludq -120(%rsi), %ymm9, %ymm9
  vpaddq %ymm15, %ymm8, %ymm8
  vpmuludq -64(%rsi), %ymm5, %ymm12
  vpaddd %ymm5, %ymm14, %ymm14
  vpaddq %ymm7, %ymm8, %ymm5
  vmovdqu -124(%rsi), %ymm7
  vpmuludq %ymm11, %ymm10, %ymm8
  vpmuludq %ymm6, %ymm4, %ymm4
  vpaddq %ymm4, %ymm1, %ymm4
  vpbroadcastd 36(%rbx), %ymm15
  vpmuludq %ymm7, %ymm10, %ymm1
  vpmuludq %ymm6, %ymm14, %ymm6
  vpaddd -64(%rsi), %ymm11, %ymm11
  vpaddd %ymm15, %ymm10, %ymm10
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm6, %ymm2, %ymm2
  vpmuludq -64(%rsi), %ymm15, %ymm1
  vpmuludq %ymm11, %ymm10, %ymm6
  vpaddq %ymm1, %ymm5, %ymm5
  vpaddq %ymm5, %ymm0, %ymm1
  vpmuludq -128(%rsi), %ymm15, %ymm15
  vpaddq %ymm8, %ymm3, %ymm3
  vpaddq %ymm6, %ymm2, %ymm2
  vpsubq %ymm3, %ymm2, %ymm2
  vpsubq %ymm5, %ymm2, %ymm5
  vpaddd -128(%rsi), %ymm7, %ymm2
  vpmuludq %ymm2, %ymm10, %ymm2
  vpmuludq %ymm11, %ymm14, %ymm6
  vpaddq %ymm9, %ymm13, %ymm7
  vpaddq %ymm6, %ymm4, %ymm4
  vpaddq %ymm2, %ymm4, %ymm2
  vpsubq %ymm0, %ymm2, %ymm2
  vpaddq %ymm12, %ymm7, %ymm0
  vpaddq %ymm15, %ymm0, %ymm0
  vpsubq %ymm0, %ymm2, %ymm4
  adcq %r8, %rcx
  ret
  .p2align 4
Lu_avx2chain521half:
  leaq -128(%rbp), %rsi
  call Lu_avx2chain521sqr
  leaq 2432(%rdi), %rsi
  leaq 3200(%rdi), %rbx
  vmovdqu -84(%rsi), %ymm2
  vpsrlq $30, %ymm1, %ymm6
  vpaddq %ymm5, %ymm6, %ymm6
  addq %rax, %rax
  vpsllq $30, %ymm4, %ymm7
  adcq %rcx, %rcx
  vpsrlq $28, %ymm6, %ymm6
  vpaddq %ymm3, %ymm6, %ymm3
  vpermq $147, %ymm3, %ymm3
  vpsrlvq Lu_wide+36736(%rip), %ymm3, %ymm6
  vmovdqu -80(%rsi), %ymm8
  vmovq %rcx, %xmm9
  vpaddq %ymm9, %ymm0, %ymm0
  shrq $7, %rax
  vmovdqu -32(%rsi), %ymm9
  vmovdqu -40(%rsi), %ymm10
  vmovdqu -96(%rsi), %ymm11
  vpaddq %ymm6, %ymm0, %ymm0
  vpsrlq $30, %ymm0, %ymm6
  vpaddq %ymm7, %ymm0, %ymm0
  vpand Lu_wide+36768(%rip), %ymm0, %ymm0
  vmovq %xmm3, %r8
  vpaddq %ymm4, %ymm6, %ymm3
  vmovdqu -88(%rsi), %ymm4
  vpmuldq %ymm4, %ymm10, %ymm6
  vpsllq $30, %ymm5, %ymm5
  vpaddq %ymm5, %ymm1, %ymm1
  vmovdqu -28(%rsi), %ymm5
  vmovdqu -36(%rsi), %ymm7
  bzhiq %r14, %r8, %r9
  vpand Lu_wide+36768(%rip), %ymm1, %ymm1
  vmovdqu -92(%rsi), %ymm12
  vpmuldq %ymm11, %ymm9, %ymm13
  vpaddq %ymm6, %ymm13, %ymm6
  vpmuldq %ymm12, %ymm5, %ymm13
  vpand Lu_wide+36800(%rip), %ymm0, %ymm14
  vpmuldq %ymm2, %ymm7, %ymm15
  leaq (%rax,%r9,1), %r10
  movq 32(,%rsi,1), %rax
  vpaddq %ymm15, %ymm13, %ymm13
  leaq (,%r10,8), %r11
  vpsrlq $28, %ymm3, %ymm3
  vpsllq $3, %ymm0, %ymm15
  vmovdqu %ymm15, 192(%rbp)
  vpaddq %ymm3, %ymm1, %ymm1
  vpaddq 1568(%rdi), %ymm1, %ymm3
  vmovdqu %ymm3, 1696(%rdi)
  andnq %r10, %r15, %rcx
  vpsllq $3, %ymm1, %ymm3
  vpand Lu_wide+36800(%rip), %ymm1, %ymm1
  vpblendd $170, %ymm3, %ymm1, %ymm1
  leaq (%r10,%rcx,8), %r8
  subq %rcx, %r8
  leaq (%r8,%r8,1), %r9
  movq %r9, 88(%rbp)
  vpblendd $170, %ymm15, %ymm14, %ymm14
  vmovdqu %ymm1, 96(%rbp)
  vpaddd %ymm14, %ymm14, %ymm15
  imulq 8(%rsi)
  movq %rdx, %r8
  vmovdqu %ymm15, 56(%rbp)
  vpaddq 1536(%rdi), %ymm0, %ymm0
  vpaddd %ymm1, %ymm1, %ymm1
  vmovdqu -76(%rsi), %ymm15
  vmovdqu %ymm1, 0(%rbp)
  vpsubd %ymm5, %ymm9, %ymm1
  vmovdqu %ymm0, 1664(%rdi)
  vmovdqu %ymm3, 224(%rbp)
  vpsubd %ymm12, %ymm11, %ymm0
  vpmuldq %ymm0, %ymm1, %ymm0
  vpsubd %ymm7, %ymm10, %ymm3
  vmovdqu -48(%rsi), %ymm11
  vpmuldq %ymm2, %ymm5, %ymm5
  vpmuldq %ymm15, %ymm7, %ymm7
  vpaddq %ymm7, %ymm5, %ymm5
  vmovdqu -44(%rsi), %ymm7
  vpsubd %ymm7, %ymm11, %ymm12
  vpmuldq %ymm4, %ymm9, %ymm9
  vmovdqu %ymm14, 32(%rbp)
  vpsubd %ymm2, %ymm4, %ymm2
  vpmuldq %ymm8, %ymm11, %ymm4
  vpmuldq %ymm15, %ymm7, %ymm14
  vpaddq %ymm14, %ymm13, %ymm13
  vpmuldq %ymm8, %ymm10, %ymm10
  vpaddq %ymm10, %ymm9, %ymm9
  vpmuldq %ymm2, %ymm1, %ymm1
  vpmuldq %ymm2, %ymm3, %ymm2
  vmovdqu -56(%rsi), %ymm10
  movq %rax, %rcx
  movq 40(,%rsi,1), %rax
  vpaddq %ymm4, %ymm6, %ymm4
  vmovdqu -68(%rsi), %ymm6
  vpsubd %ymm15, %ymm8, %ymm8
  vpmuldq %ymm8, %ymm3, %ymm3
  vmovdqu -72(%rsi), %ymm14
  vpaddq %ymm2, %ymm0, %ymm0
  vpmuldq %ymm14, %ymm11, %ymm2
  vmovdqu -64(%rsi), %ymm11
  vpmuldq %ymm11, %ymm10, %ymm15
  imulq 120(%rsi)
  vpaddq %ymm2, %ymm9, %ymm2
  vpaddq %ymm3, %ymm1, %ymm1
  vpaddq %ymm15, %ymm2, %ymm2
  movq %r11, 176(%rbp)
  addq 1600(%rdi), %r10
  addq %rax, %rcx
  adcq %rdx, %r8
  vpmuldq %ymm6, %ymm7, %ymm3
  vpaddq %ymm3, %ymm5, %ymm3
  movq 48(,%rsi,1), %rax
  vpmuldq %ymm14, %ymm10, %ymm5
  vpaddq %ymm5, %ymm4, %ymm4
  vpsubd %ymm6, %ymm14, %ymm5
  vpmuldq %ymm5, %ymm12, %ymm7
  vpaddq %ymm7, %ymm1, %ymm1
  vpmuldq %ymm8, %ymm12, %ymm7
  vmovdqu -20(%rsi), %ymm8
  vmovdqu -52(%rsi), %ymm9
  vpmuldq %ymm6, %ymm9, %ymm6
  vpaddq %ymm4, %ymm4, %ymm12
  vmovdqu -60(%rsi), %ymm14
  vpsubd %ymm9, %ymm10, %ymm10
  vpmuldq %ymm5, %ymm10, %ymm5
  imulq 112(%rsi)
  movq %r10, 1728(%rdi)
  vmovdqu -24(%rsi), %ymm15
  vpmuldq %ymm14, %ymm9, %ymm9
  vpaddq %ymm9, %ymm3, %ymm3
  vpaddq %ymm2, %ymm3, %ymm9
  movq 1728(,%rdi,1), %r9
  vpmuldq %ymm8, %ymm8, %ymm8
  vpaddq %ymm6, %ymm13, %ymm6
  vpmuldq %ymm15, %ymm15, %ymm13
  vpaddq %ymm7, %ymm0, %ymm0
  vpaddq %ymm2, %ymm13, %ymm2
  addq %rax, %rcx
  movq 56(,%rsi,1), %rax
  adcq %rdx, %r8
  imulq 104(%rsi)
  addq %rax, %rcx
  vpsubd %ymm14, %ymm11, %ymm7
  vpaddq %ymm2, %ymm6, %ymm2
  vpmuldq %ymm14, %ymm14, %ymm13
  vpaddq %ymm3, %ymm8, %ymm3
  adcq %rdx, %r8
  addq %rcx, %rcx
  vpmuldq -92(%rsi), %ymm15, %ymm8
  vpaddq %ymm5, %ymm0, %ymm0
  vpaddq %ymm3, %ymm3, %ymm3
  vpaddq %ymm2, %ymm2, %ymm2
  vmovdqu 1696(%rdi), %ymm5
  vpmuldq %ymm7, %ymm10, %ymm7
  vpaddq %ymm4, %ymm6, %ymm4
  vpaddq %ymm2, %ymm13, %ymm2
  vmovdqu Lu_wide+36896(%rip), %ymm6
  vpsubq %ymm2, %ymm5, %ymm2
  vpsrlq $30, %ymm2, %ymm5
  vpbroadcastq -96(%rbx), %ymm10
  movq 96(,%rsi,1), %rax
  vpaddq %ymm7, %ymm1, %ymm1
  vpsubq %ymm1, %ymm9, %ymm1
  vpaddq %ymm1, %ymm8, %ymm1
  vpsubq %ymm1, %ymm6, %ymm1
  vpmuldq %ymm11, %ymm11, %ymm7
  vpsubq %ymm0, %ymm4, %ymm0
  adcq %r8, %r8
  imulq %rax
  addq %rax, %rcx
  adcq %rdx, %r8
  shrq $6, %rcx
  subq %rcx, %r9
  shrxq %r14, %r9, %r10
  bzhiq %r14, %r9, %r11
  vpmuldq %ymm14, %ymm11, %ymm4
  vpbroadcastd -60(%rbx), %ymm8
  vpaddq %ymm12, %ymm7, %ymm7
  vpsubq %ymm3, %ymm6, %ymm3
  movq 176(,%rbp,1), %rdx
  vpaddq %ymm1, %ymm5, %ymm5
  vpbroadcastq -32(%rbx), %ymm9
  vpaddd %ymm9, %ymm8, %ymm11
  vpaddq %ymm0, %ymm4, %ymm0
  vmovdqu 100(%rbp), %ymm4
  vpsrlq $28, %ymm5, %ymm5
  vpaddq %ymm3, %ymm5, %ymm3
  vmovdqu 1664(%rdi), %ymm5
  vpsubq %ymm7, %ymm5, %ymm5
  vextracti128 $1, %ymm3, %xmm7
  vpmuludq 32(%rbp), %ymm10, %ymm12
  vpsllq $30, %ymm1, %ymm1
  vpaddq %ymm1, %ymm2, %ymm1
  vpsrldq $8, %xmm7, %xmm2
  vpand Lu_wide+36768(%rip), %ymm1, %ymm1
  vpsubq %ymm0, %ymm6, %ymm0
  vmovq %xmm2, %rcx
  bzhiq %r14, %rcx, %r9
  subq %r8, %r10
  vpmuludq 96(%rbp), %ymm10, %ymm6
  subq %r8, %r10
  leaq (%r11,%r9,1), %r8
  vmovdqu 36(%rbp), %ymm7
  vmovq %r10, %xmm13
  vpsllq $30, %ymm0, %ymm14
  vinserti128 $1, %xmm3, %ymm13, %ymm13
  vshufpd $4, %ymm3, %ymm13, %ymm3
  vpaddq %ymm3, %ymm5, %ymm3
  vpaddq %ymm14, %ymm3, %ymm5
  vpmuludq %ymm7, %ymm8, %ymm13
  vpaddd 32(%rbp), %ymm7, %ymm14
  vmovdqu 92(%rbp), %ymm15
  vpsrlq $30, %ymm3, %ymm3
  leaq (,%r8,8), %r11
  vpaddq %ymm0, %ymm3, %ymm0
  vpsrlq $28, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vpmuludq 88(%rbp), %ymm9, %ymm1
  vpaddq %ymm1, %ymm12, %ymm1
  vpbroadcastd -116(%rbx), %ymm3
  vpbroadcastd -124(%rbx), %ymm12
  vpaddd %ymm10, %ymm12, %ymm10
  vpmuludq %ymm7, %ymm12, %ymm7
  vpmuludq %ymm4, %ymm12, %ymm12
  vmovdqu %ymm0, 2592(%rdi)
  movq %r11, 2952(%rdi)
  movq %r8, 3008(%rdi)
  andnq %r8, %r15, %r10
  leaq (%r8,%r10,8), %rcx
  subq %r10, %rcx
  leaq (%rcx,%rcx,1), %r9
  movq %rcx, 2944(%rdi)
  mulxq -128(%rbx), %rax, %rcx
  movq %r9, 2872(%rdi)
  vpsrlq $57, %ymm2, %ymm2
  vpand Lu_wide+36768(%rip), %ymm5, %ymm5
  movq 248(,%rbp,1), %rdx
  mulxq -64(%rbx), %r10, %r9
  movq 216(,%rbp,1), %rdx
  addq %r10, %rax
  vpaddq %ymm13, %ymm12, %ymm12
  vpaddd 96(%rbp), %ymm4, %ymm4
  adcq %r9, %rcx
  vpmuludq %ymm4, %ymm10, %ymm4
  mulxq -120(%rbx), %r8, %r11
  vpaddq %ymm2, %ymm5, %ymm2
  vpunpcklqdq %ymm0, %ymm2, %ymm5
  vmovdqu %ymm2, 2560(%rdi)
  movq 240(,%rbp,1), %rdx
  vpunpckhqdq %ymm0, %ymm2, %ymm0
  vinserti128 $1, %xmm0, %ymm5, %ymm2
  vpsllq $3, %ymm2, %ymm13
  vmovdqu %ymm13, 2976(%rdi)
  vpand Lu_wide+36800(%rip), %ymm2, %ymm2
  vpmuludq 32(%rbp), %ymm9, %ymm9
  vperm2i128 $49, %ymm0, %ymm5, %ymm0
  vpaddd 88(%rbp), %ymm15, %ymm5
  vpmuludq %ymm14, %ymm10, %ymm10
  vpmuludq %ymm15, %ymm8, %ymm8
  vpmuludq %ymm15, %ymm3, %ymm15
  vpblendd $170, %ymm13, %ymm2, %ymm2
  vpmuludq %ymm5, %ymm11, %ymm13
  vpmuludq %ymm14, %ymm11, %ymm11
  vpand Lu_wide+36800(%rip), %ymm0, %ymm14
  vmovdqu %ymm2, 2880(%rdi)
  mulxq -56(%rbx), %r10, %r9
  vpbroadcastd -108(%rbx), %ymm2
  vpaddq %ymm13, %ymm10, %ymm10
  vpaddq %ymm8, %ymm7, %ymm7
  vpsllq $3, %ymm0, %ymm0
  vpaddq %ymm9, %ymm6, %ymm6
  vpaddq %ymm11, %ymm4, %ymm4
  vpbroadcastq -88(%rbx), %ymm8
  vmovdqu %ymm0, 3040(%rdi)
  addq %r8, %rax
  vpaddd %ymm8, %ymm3, %ymm9
  vpmuludq %ymm5, %ymm9, %ymm5
  vpblendd $170, %ymm0, %ymm14, %ymm0
  vpbroadcastd -52(%rbx), %ymm11
  vpaddq %ymm5, %ymm4, %ymm4
  adcq %r11, %rcx
  vpbroadcastq -80(%rbx), %ymm5
  vmovdqu %ymm0, 2912(%rdi)
  vmovdqu 20(%rbp), %ymm13
  vpaddq %ymm15, %ymm12, %ymm12
  vpaddd %ymm0, %ymm0, %ymm0
  vmovdqu 28(%rbp), %ymm14
  vpmuludq %ymm14, %ymm3, %ymm3
  vpaddq %ymm3, %ymm7, %ymm3
  vpaddd 24(%rbp), %ymm14, %ymm7
  vmovdqu %ymm0, 2840(%rdi)
  vpmuludq 88(%rbp), %ymm8, %ymm0
  vpaddq %ymm0, %ymm6, %ymm0
  movq 208(,%rbp,1), %rdx
  vmovdqu 84(%rbp), %ymm6
  vpmuludq %ymm14, %ymm11, %ymm14
  mulxq -112(%rbx), %r8, %r11
  vpmuludq %ymm7, %ymm9, %ymm9
  vpaddq %ymm9, %ymm10, %ymm9
  movq 232(,%rbp,1), %rdx
  vpaddq %ymm14, %ymm12, %ymm10
  vpbroadcastq -24(%rbx), %ymm12
  vpmuludq 80(%rbp), %ymm5, %ymm14
  vpmuludq 24(%rbp), %ymm12, %ymm15
  vpaddq %ymm15, %ymm0, %ymm0
  vpaddq %ymm14, %ymm0, %ymm0
  vpaddd 80(%rbp), %ymm6, %ymm14
  vpaddd %ymm12, %ymm11, %ymm15
  vpmuludq %ymm7, %ymm15, %ymm7
  vpmuludq %ymm6, %ymm11, %ymm11
  vpmuludq 24(%rbp), %ymm8, %ymm8
  vpaddq %ymm8, %ymm1, %ymm1
  vpmuludq 16(%rbp), %ymm5, %ymm8
  vpmuludq 80(%rbp), %ymm12, %ymm12
  vpaddq %ymm12, %ymm1, %ymm1
  vpbroadcastq -16(%rbx), %ymm12
  addq %r10, %rax
  vpmuludq %ymm14, %ymm15, %ymm15
  adcq %r9, %rcx
  addq %r8, %rax
  vpaddq %ymm8, %ymm1, %ymm1
  vpaddq %ymm15, %ymm9, %ymm8
  vpmuludq %ymm6, %ymm2, %ymm6
  vpaddq %ymm11, %ymm3, %ymm3
  vpmuludq 72(%rbp), %ymm12, %ymm9
  adcq %r11, %rcx
  vpaddd %ymm5, %ymm2, %ymm5
  vpmuludq %ymm13, %ymm2, %ymm2
  vpaddq %ymm2, %ymm3, %ymm2
  vpbroadcastd -44(%rbx), %ymm3
  vpmuludq %ymm13, %ymm3, %ymm11
  vpaddq %ymm7, %ymm4, %ymm4
  vpmuludq %ymm14, %ymm5, %ymm7
  vpaddq %ymm7, %ymm4, %ymm4
  mulxq -48(%rbx), %r10, %r9
  addq %r10, %rax
  adcq %r9, %rcx
  vpaddd 16(%rbp), %ymm13, %ymm7
  vpmuludq %ymm7, %ymm5, %ymm5
  vmovdqu 12(%rbp), %ymm13
  vpbroadcastq -72(%rbx), %ymm14
  vpaddq %ymm9, %ymm1, %ymm1
  vpaddq %ymm6, %ymm10, %ymm6
  vpaddd %ymm12, %ymm3, %ymm9
  vpmuludq 8(%rbp), %ymm14, %ymm10
  vpaddq %ymm10, %ymm1, %ymm1
  vpbroadcastd -100(%rbx), %ymm10
  vpaddd 8(%rbp), %ymm13, %ymm15
  vpmuludq 16(%rbp), %ymm12, %ymm12
  vpaddq %ymm12, %ymm0, %ymm0
  movq 200(,%rbp,1), %rdx
  mulxq -104(%rbx), %r8, %r11
  movq 224(,%rbp,1), %rdx
  vpmuludq %ymm7, %ymm9, %ymm7
  vpaddq %ymm5, %ymm8, %ymm5
  vpmuludq %ymm13, %ymm10, %ymm8
  vpmuludq 72(%rbp), %ymm14, %ymm12
  vpaddq %ymm12, %ymm0, %ymm0
  vpaddq %ymm11, %ymm6, %ymm6
  vpaddd %ymm14, %ymm10, %ymm11
  vpaddq %ymm7, %ymm4, %ymm4
  addq %r8, %rax
  vpmuludq %ymm15, %ymm11, %ymm7
  vmovdqu 76(%rbp), %ymm12
  vpbroadcastd 44(%rbx), %ymm14
  vpmuludq %ymm12, %ymm3, %ymm3
  vpaddq %ymm3, %ymm2, %ymm2
  vpaddd 72(%rbp), %ymm12, %ymm3
  mulxq -40(%rbx), %r10, %r9
  vpmuludq %ymm3, %ymm9, %ymm9
  vpmuludq %ymm12, %ymm10, %ymm10
  vpaddq %ymm9, %ymm5, %ymm5
  adcq %r11, %rcx
  vpaddq %ymm10, %ymm6, %ymm6
  vpbroadcastq -8(%rbx), %ymm9
  movq 192(,%rbp,1), %rdx
  mulxq 40(%rbx), %r8, %r11
  vpmuludq %ymm3, %ymm11, %ymm3
  addq %r10, %rax
  vpaddq %ymm7, %ymm5, %ymm5
  vpbroadcastd -36(%rbx), %ymm7
  vpmuludq 64(%rbp), %ymm9, %ymm10
  vpbroadcastd 36(%rbx), %ymm11
  vpaddq %ymm3, %ymm4, %ymm3
  vpmuludq %ymm13, %ymm7, %ymm4
  vpmuludq 8(%rbp), %ymm9, %ymm12
  vpaddd %ymm9, %ymm7, %ymm9
  vpaddq %ymm8, %ymm2, %ymm2
  vpaddq %ymm10, %ymm1, %ymm8
  vpmuludq %ymm15, %ymm9, %ymm1
  vpaddq %ymm1, %ymm3, %ymm10
  vmovdqu 68(%rbp), %ymm1
  vpmuludq %ymm1, %ymm7, %ymm3
  vpaddq %ymm3, %ymm2, %ymm2
  vpaddd 64(%rbp), %ymm1, %ymm7
  adcq %r9, %rcx
  vpaddd %ymm11, %ymm14, %ymm13
  vpaddq %ymm12, %ymm0, %ymm0
  addq %r8, %rax
  vpaddq %ymm4, %ymm6, %ymm3
  vpmuludq %ymm1, %ymm14, %ymm1
  vpmuludq 64(%rbp), %ymm11, %ymm4
  vpaddq %ymm1, %ymm3, %ymm3
  vpmuludq %ymm7, %ymm9, %ymm1
  vmovdqu 4(%rbp), %ymm6
  vpmuludq %ymm6, %ymm14, %ymm9
  adcq %r11, %rcx
  vpaddq %ymm9, %ymm2, %ymm2
  vpaddq %ymm4, %ymm0, %ymm0
  vpaddq %ymm1, %ymm5, %ymm4
  vpmuludq %ymm7, %ymm13, %ymm5
  vpaddd 0(%rbp), %ymm6, %ymm1
  vpmuludq %ymm1, %ymm13, %ymm6
  vpmuludq 0(%rbp), %ymm11, %ymm7
  vpaddq %ymm0, %ymm2, %ymm1
  vpaddq %ymm5, %ymm10, %ymm5
  vpsubq %ymm3, %ymm5, %ymm5
  vpaddq %ymm6, %ymm4, %ymm4
  vpsubq %ymm2, %ymm4, %ymm2
  vpsubq %ymm0, %ymm5, %ymm5
  vpaddq %ymm7, %ymm8, %ymm0
  vpsubq %ymm0, %ymm2, %ymm4
  leaq Lu_wide+36928(%rip), %r13
  jmp Lu_avx2chain521finish
  .p2align 4
Lu_avx2chain521finish:
  leaq 2944(%rdi), %rsi
  leaq 1152(%rdi), %rbx
  vpsrlq $29, %ymm1, %ymm2
  vpaddq %ymm5, %ymm2, %ymm2
  vpsrlq $29, %ymm2, %ymm2
  vpaddq %ymm3, %ymm2, %ymm2
  vpsllq $29, %ymm5, %ymm3
  addq %rax, %rax
  adcq %rcx, %rcx
  vpaddq %ymm3, %ymm1, %ymm1
  vmovq %rcx, %xmm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpand Lu_wide+36768(%rip), %ymm1, %ymm1
  vmovdqu -28(%rsi), %ymm3
  vmovdqu -84(%rsi), %ymm5
  vpermq $147, %ymm2, %ymm2
  vpsrlvq Lu_wide+36736(%rip), %ymm2, %ymm6
  vpaddq %ymm6, %ymm0, %ymm0
  vpsrlq $29, %ymm0, %ymm6
  vpaddq %ymm4, %ymm6, %ymm6
  vmovq %xmm2, %r8
  vpsrlq $29, %ymm6, %ymm2
  vmovdqu 32(%r13), %ymm6
  vpaddq %ymm2, %ymm1, %ymm1
  vpsllvq 96(%r13), %ymm1, %ymm1
  vpsubq %ymm1, %ymm6, %ymm1
  bzhiq %r14, %r8, %r9
  movq 64(,%r13,1), %r8
  shrq $7, %rax
  movq 96(,%r13,1), %r11
  leaq (%rax,%r9,1), %r10
  shlxq %r11, %r10, %rcx
  subq %rcx, %r8
  vpsllq $29, %ymm4, %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vpand Lu_wide+36768(%rip), %ymm0, %ymm0
  vmovdqu -88(%rsi), %ymm2
  vpsllvq 96(%r13), %ymm0, %ymm0
  vmovdqu -40(%rsi), %ymm4
  vmovdqu -44(%rsi), %ymm6
  vmovdqu -36(%rsi), %ymm7
  vpmuldq %ymm5, %ymm7, %ymm8
  vpmuldq %ymm2, %ymm4, %ymm9
  vmovdqu -48(%rsi), %ymm10
  vmovdqu (%r13), %ymm11
  vmovdqu -96(%rsi), %ymm12
  vpsubq %ymm0, %ymm11, %ymm0
  vpmuldq %ymm5, %ymm3, %ymm11
  movq %r8, 2752(%rdi)
  vmovdqu %ymm0, 2688(%rdi)
  vmovdqu -32(%rsi), %ymm0
  vpsubd %ymm7, %ymm4, %ymm13
  vpmuldq %ymm12, %ymm0, %ymm14
  vmovdqu -76(%rsi), %ymm15
  vmovdqu %ymm1, 2720(%rdi)
  vpsubd %ymm5, %ymm2, %ymm1
  vmovdqu -92(%rsi), %ymm5
  vpsubd %ymm5, %ymm12, %ymm12
  vpmuldq %ymm2, %ymm0, %ymm2
  vpmuldq %ymm15, %ymm7, %ymm7
  vpsubd %ymm3, %ymm0, %ymm0
  vpaddq %ymm9, %ymm14, %ymm9
  vpaddq %ymm7, %ymm11, %ymm7
  vpmuldq %ymm5, %ymm3, %ymm3
  vpmuldq %ymm1, %ymm0, %ymm5
  vpaddq %ymm8, %ymm3, %ymm3
  vmovdqu -80(%rsi), %ymm8
  vpmuldq %ymm12, %ymm0, %ymm0
  vpmuldq %ymm8, %ymm4, %ymm4
  vmovdqu -56(%rsi), %ymm11
  vpmuldq %ymm1, %ymm13, %ymm1
  vmovdqu -72(%rsi), %ymm12
  vpmuldq %ymm8, %ymm10, %ymm14
  vpaddq %ymm1, %ymm0, %ymm0
  vpmuldq %ymm15, %ymm6, %ymm1
  vpsubd %ymm15, %ymm8, %ymm8
  vpmuldq %ymm8, %ymm13, %ymm13
  vpsubd %ymm6, %ymm10, %ymm15
  vpmuldq %ymm8, %ymm15, %ymm8
  vpaddq %ymm8, %ymm0, %ymm0
  vpaddq %ymm4, %ymm2, %ymm2
  movq 32(,%rsi,1), %rax
  vpmuldq %ymm12, %ymm10, %ymm4
  vpaddq %ymm4, %ymm2, %ymm2
  vpaddq %ymm13, %ymm5, %ymm4
  vmovdqu -68(%rsi), %ymm5
  vpsubd %ymm5, %ymm12, %ymm8
  vpmuldq %ymm8, %ymm15, %ymm10
  vpaddq %ymm10, %ymm4, %ymm4
  vmovdqu -64(%rsi), %ymm10
  vmovdqu -60(%rsi), %ymm13
  vpaddq %ymm14, %ymm9, %ymm9
  vpmuldq %ymm10, %ymm11, %ymm14
  vpaddq %ymm14, %ymm2, %ymm2
  vpmuldq %ymm5, %ymm6, %ymm6
  vpmuldq %ymm12, %ymm11, %ymm12
  imulq 8(%rsi)
  movq %rax, %r9
  vpaddq %ymm6, %ymm7, %ymm6
  vmovdqu -52(%rsi), %ymm7
  movq 40(,%rsi,1), %rax
  movq %rdx, %r11
  vpaddq %ymm1, %ymm3, %ymm1
  vmovdqu -24(%rsi), %ymm3
  imulq 120(%rsi)
  addq %rax, %r9
  vpsubd %ymm13, %ymm10, %ymm14
  vmovdqu -20(%rsi), %ymm15
  vpmuldq %ymm5, %ymm7, %ymm5
  vpaddq %ymm5, %ymm1, %ymm1
  vpmuldq %ymm13, %ymm7, %ymm5
  vpaddq %ymm5, %ymm6, %ymm5
  vpaddq %ymm12, %ymm9, %ymm6
  movq 48(,%rsi,1), %rax
  vpaddq %ymm6, %ymm1, %ymm9
  adcq %rdx, %r11
  imulq 112(%rsi)
  addq %rax, %r9
  movq 56(,%rsi,1), %rax
  vpmuldq %ymm3, %ymm3, %ymm12
  vpsubd %ymm7, %ymm11, %ymm7
  adcq %rdx, %r11
  imulq 104(%rsi)
  vpmuldq %ymm14, %ymm7, %ymm11
  vpaddq %ymm11, %ymm4, %ymm4
  addq %rax, %r9
  movq 96(,%rsi,1), %rax
  adcq %rdx, %r11
  vpaddq %ymm2, %ymm5, %ymm11
  vpsubq %ymm4, %ymm11, %ymm4
  vpmuldq %ymm15, %ymm15, %ymm11
  vpaddq %ymm5, %ymm11, %ymm5
  vpaddq %ymm5, %ymm5, %ymm5
  addq %r9, %r9
  vpaddq %ymm2, %ymm12, %ymm2
  adcq %r11, %r11
  imulq %rax
  addq %rax, %r9
  vpaddq %ymm2, %ymm1, %ymm1
  adcq %rdx, %r11
  movq %r9, %r10
  shrq $6, %r10
  addq 2752(%rdi), %r10
  shrxq %r14, %r10, %rcx
  bzhiq %r14, %r10, %r8
  vpmuldq %ymm10, %ymm10, %ymm2
  vpmuldq %ymm13, %ymm10, %ymm10
  vpmuldq -92(%rsi), %ymm3, %ymm3
  vpmuldq %ymm13, %ymm13, %ymm11
  leaq (%rcx,%r11,2), %r10
  vpaddq %ymm4, %ymm3, %ymm3
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq %ymm1, %ymm11, %ymm1
  vpaddq 2720(%rdi), %ymm1, %ymm4
  vpsrlq $30, %ymm4, %ymm11
  vpaddq %ymm3, %ymm11, %ymm11
  vpaddq %ymm6, %ymm6, %ymm6
  vpaddq %ymm6, %ymm2, %ymm2
  vpsrlq $28, %ymm11, %ymm6
  vpaddq %ymm5, %ymm6, %ymm6
  vmovq %r10, %xmm11
  vinserti128 $1, %xmm6, %ymm11, %ymm11
  vpmuldq %ymm8, %ymm7, %ymm7
  vpaddq 2688(%rdi), %ymm2, %ymm8
  vextracti128 $1, %ymm6, %xmm12
  vpsrldq $8, %xmm12, %xmm12
  vmovq %xmm12, %rcx
  vmovdqu 192(%rbp), %ymm13
  bzhiq %r14, %rcx, %r10
  vpaddq %ymm7, %ymm0, %ymm0
  leaq (%r8,%r10,1), %rcx
  andnq %rcx, %r15, %r10
  vpsllq $30, %ymm3, %ymm7
  vpsrlq $30, %ymm1, %ymm14
  vpaddq %ymm3, %ymm14, %ymm3
  vshufpd $4, %ymm6, %ymm11, %ymm6
  vpsubq %ymm0, %ymm9, %ymm0
  vpaddq %ymm0, %ymm10, %ymm0
  vpaddq %ymm6, %ymm8, %ymm6
  vpsrlq $30, %ymm6, %ymm8
  vpaddq %ymm7, %ymm4, %ymm4
  vpaddq %ymm0, %ymm8, %ymm8
  vpsllq $30, %ymm0, %ymm9
  leaq (%rcx,%r10,8), %r8
  vpsrlq $57, %ymm12, %ymm10
  vpsrlq $28, %ymm3, %ymm3
  vpaddq %ymm5, %ymm3, %ymm3
  vpaddq %ymm9, %ymm6, %ymm5
  vpand Lu_wide+36768(%rip), %ymm5, %ymm5
  vpsrlq $28, %ymm8, %ymm6
  subq %r10, %r8
  movq %r8, 0(%rbx)
  vpermq $147, %ymm3, %ymm3
  vpand Lu_wide+36768(%rip), %ymm4, %ymm4
  vpaddq %ymm6, %ymm4, %ymm4
  vpaddq %ymm10, %ymm5, %ymm5
  leaq (%r8,%r8,1), %r10
  vpunpckhqdq %ymm4, %ymm5, %ymm6
  vpunpcklqdq %ymm4, %ymm5, %ymm8
  vinserti128 $1, %xmm6, %ymm8, %ymm10
  vperm2i128 $49, %ymm6, %ymm8, %ymm6
  vpsrlq $2, %ymm13, %ymm8
  vpsllq $3, %ymm6, %ymm11
  vpsllq $3, %ymm10, %ymm12
  vpsrlvq Lu_wide+36736(%rip), %ymm3, %ymm13
  vpand Lu_wide+36800(%rip), %ymm10, %ymm10
  vpblendd $170, %ymm12, %ymm10, %ymm10
  vmovdqu %ymm10, -64(%rbx)
  vmovdqu 224(%rbp), %ymm10
  vpaddq %ymm4, %ymm4, %ymm4
  vpaddq 2592(%rdi), %ymm4, %ymm14
  vpand Lu_wide+36800(%rip), %ymm6, %ymm6
  vpblendd $170, %ymm11, %ymm6, %ymm6
  vmovdqu %ymm6, -32(%rbx)
  vpaddd %ymm6, %ymm6, %ymm6
  addq %r9, %r9
  adcq %r11, %r11
  vmovq %r11, %xmm15
  vpsrlq $2, %ymm10, %ymm10
  vmovdqu %ymm6, -104(%rbx)
  vpaddq Lu_wide+37088(%rip), %ymm10, %ymm6
  vpaddq %ymm14, %ymm10, %ymm10
  movq %r10, -72(%rbx)
  vpaddq %ymm15, %ymm2, %ymm2
  leaq (,%rcx,8), %r10
  vpaddq %ymm13, %ymm2, %ymm2
  vmovq %xmm3, %r8
  movq %r10, 8(%rbx)
  vpsrlq $30, %ymm2, %ymm3
  vpaddq %ymm5, %ymm5, %ymm5
  shrq $7, %r9
  bzhiq %r14, %r8, %r10
  vpaddq 2560(%rdi), %ymm5, %ymm13
  leaq (%rcx,%rcx,1), %r8
  leaq (%r9,%r10,1), %r11
  vmovdqu %ymm11, 96(%rbx)
  movq %r11, 1344(%rdi)
  leaq (%r8,%r11,1), %r10
  leaq (,%r10,8), %r9
  vpsubq %ymm14, %ymm6, %ymm6
  vpaddq %ymm9, %ymm2, %ymm2
  vpaddq %ymm7, %ymm1, %ymm1
  movq 176(,%rbp,1), %r11
  vpaddq %ymm13, %ymm8, %ymm7
  vpsrlq $58, %ymm7, %ymm9
  addq 64(%rsi), %r8
  rorxl $3, %r9d, %ecx
  shrq $2, %r11
  leaq (%r11,%r8,1), %r10
  vpand Lu_wide+36768(%rip), %ymm1, %ymm1
  vpand Lu_wide+36768(%rip), %ymm2, %ymm2
  vpsrlq $58, %ymm6, %ymm11
  vpand Lu_wide+36768(%rip), %ymm10, %ymm14
  vpsrlq $58, %ymm10, %ymm10
  vpermq $147, %ymm10, %ymm10
  vpaddq %ymm2, %ymm5, %ymm5
  vpaddq Lu_wide+37056(%rip), %ymm8, %ymm8
  vpsubq %ymm13, %ymm8, %ymm8
  movq %r9, 3240(%rdi)
  movl %ecx, 3236(%rdi)
  bzhiq %r14, %r10, %rcx
  vpaddq %ymm9, %ymm14, %ymm9
  vpand Lu_wide+36768(%rip), %ymm7, %ymm7
  vpermq $147, %ymm11, %ymm11
  shrxq %r14, %r10, %r9
  vmovq %r9, %xmm13
  vmovq %xmm10, %r9
  leaq (%rcx,%r9,1), %r10
  andnq %r10, %r15, %rcx
  leaq (,%r10,8), %r9
  leaq (%r10,%rcx,8), %r10
  vpblendd $3, %ymm13, %ymm10, %ymm10
  vpaddq %ymm10, %ymm7, %ymm7
  vpsllq $3, %ymm7, %ymm10
  vmovdqu %ymm2, 1280(%rdi)
  vpand Lu_wide+36768(%rip), %ymm6, %ymm2
  vpsllq $3, %ymm9, %ymm6
  subq %rcx, %r10
  vpsrlq $58, %ymm8, %ymm13
  vpand Lu_wide+36800(%rip), %ymm9, %ymm9
  vpaddq %ymm0, %ymm3, %ymm0
  vpsrlq $28, %ymm0, %ymm0
  vmovdqu %ymm12, 32(%rbx)
  vpaddq %ymm13, %ymm2, %ymm2
  vpand Lu_wide+36800(%rip), %ymm7, %ymm3
  vpblendd $170, %ymm10, %ymm3, %ymm3
  vpaddd %ymm3, %ymm3, %ymm7
  vmovdqu %ymm7, 1848(%rdi)
  addq Lu_constants+1384(%rip), %r11
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu %ymm0, 1312(%rdi)
  vpblendd $170, %ymm6, %ymm9, %ymm1
  subq %r8, %r11
  vpsrlq $58, %ymm5, %ymm7
  vpsllq $4, %ymm2, %ymm2
  vpsrld $3, %ymm2, %ymm9
  vmovdqu %ymm2, 2112(%rdi)
  vpaddq %ymm0, %ymm4, %ymm0
  vmovdqu %ymm3, 1824(%rdi)
  leaq (%r10,%r10,1), %rcx
  vmovdqu %ymm1, 1888(%rdi)
  vpaddq %ymm7, %ymm0, %ymm0
  vpsllq $3, %ymm0, %ymm2
  movq %r9, 1968(%rdi)
  vpand Lu_wide+36768(%rip), %ymm5, %ymm3
  shrxq %r14, %r11, %r10
  vmovq %r10, %xmm4
  vpand Lu_wide+36768(%rip), %ymm8, %ymm5
  vpblendd $3, %ymm4, %ymm11, %ymm4
  vpaddq %ymm4, %ymm5, %ymm4
  vpand Lu_wide+36800(%rip), %ymm3, %ymm5
  vmovdqu %ymm5, 3104(%rdi)
  vmovq %xmm11, %r9
  vmovdqu %ymm9, 2144(%rdi)
  movq %rcx, 1880(%rdi)
  vpaddd %ymm1, %ymm1, %ymm1
  vmovdqu %ymm6, 2016(%rdi)
  vmovdqu %ymm1, 1792(%rdi)
  bzhiq %r14, %r11, %rcx
  leaq (%rcx,%r9,1), %r8
  shlq $4, %r8
  vmovdqu %ymm2, 3136(%rdi)
  movq %r8, 2216(%rdi)
  vpsllq $4, %ymm4, %ymm1
  vpsrld $3, %ymm1, %ymm2
  vmovdqu %ymm2, 2080(%rdi)
  vpand Lu_wide+36800(%rip), %ymm0, %ymm0
  vmovdqu %ymm0, 3168(%rdi)
  rorxl $3, %r8d, %r10d
  vpsllq $3, %ymm3, %ymm0
  vmovdqu %ymm0, 3072(%rdi)
  movl %r10d, 2212(%rdi)
  vmovdqu %ymm1, 2048(%rdi)
  vmovdqu %ymm10, 1984(%rdi)
  ret
  .p2align 4
Lu_avx2chain521start:
  vpxor %xmm0, %xmm0, %xmm0
  movq $0x01, %rbx
  vmovq %rbx, %xmm1
  movq $0x00, %rcx
  vpsllq $3, %ymm1, %ymm2
  vpsllq $3, %ymm0, %ymm3
  leaq (,%rcx,8), %rsi
  vpand Lu_wide+36800(%rip), %ymm1, %ymm4
  vpblendd $170, %ymm2, %ymm4, %ymm5
  vpand Lu_wide+36800(%rip), %ymm0, %ymm6
  vpblendd $170, %ymm3, %ymm6, %ymm7
  vpaddd %ymm5, %ymm5, %ymm8
  vmovdqu %ymm8, 3384(%rdi)
  vmovdqu %ymm7, 3424(%rdi)
  vmovdqu %ymm5, 3360(%rdi)
  vpaddd %ymm7, %ymm7, %ymm9
  vmovdqu %ymm9, 3328(%rdi)
  andnq %rcx, %r15, %r8
  leaq (%rcx,%r8,8), %r9
  subq %r8, %r9
  leaq (%r9,%r9,1), %r10
  movq %r10, 3416(%rdi)
  vmovdqu %ymm2, 3520(%rdi)
  vmovdqu %ymm3, 3552(%rdi)
  movq %rsi, 3504(%rdi)
  movq $0x100000000000000, %r11
  vpsllq $3, %ymm0, %ymm10
  vpsllq $3, %ymm0, %ymm11
  leaq (,%r11,8), %rbx
  vmovdqu %ymm10, 3584(%rdi)
  vpand Lu_wide+36800(%rip), %ymm0, %ymm12
  vmovdqu %ymm12, 3616(%rdi)
  vmovdqu %ymm11, 3648(%rdi)
  vpand Lu_wide+36800(%rip), %ymm0, %ymm13
  vmovdqu %ymm13, 3680(%rdi)
  movq %rbx, 3752(%rdi)
  rorxl $3, %ebx, %ecx
  movl %ecx, 3748(%rdi)
  vmovdqu 8480(%r12), %ymm14
  vmovdqu 8512(%r12), %ymm15
  movq 8544(,%r12,1), %r8
  vpsrlq $58, %ymm15, %ymm1
  vpermq $147, %ymm1, %ymm4
  shrxq %r14, %r8, %r9
  vmovq %r9, %xmm6
  vpblendd $3, %ymm6, %ymm4, %ymm8
  bzhiq %r14, %r8, %r10
  vmovq %xmm4, %rsi
  leaq (%r10,%rsi,1), %r11
  vpand Lu_wide+36768(%rip), %ymm14, %ymm5
  vpaddq %ymm8, %ymm5, %ymm7
  vpand Lu_wide+36768(%rip), %ymm15, %ymm9
  vpsrlq $58, %ymm14, %ymm2
  vpaddq %ymm2, %ymm9, %ymm3
  vpsllq $3, %ymm7, %ymm10
  vpsllq $3, %ymm3, %ymm12
  leaq (,%r11,8), %rbx
  vpand Lu_wide+36800(%rip), %ymm7, %ymm11
  vpblendd $170, %ymm10, %ymm11, %ymm0
  vpand Lu_wide+36800(%rip), %ymm3, %ymm13
  vpblendd $170, %ymm12, %ymm13, %ymm1
  vpaddd %ymm0, %ymm0, %ymm6
  vmovdqu %ymm6, 3896(%rdi)
  vmovdqu %ymm1, 3936(%rdi)
  vmovdqu %ymm0, 3872(%rdi)
  vpaddd %ymm1, %ymm1, %ymm4
  vmovdqu %ymm4, 3840(%rdi)
  andnq %r11, %r15, %rcx
  leaq (%r11,%rcx,8), %r9
  subq %rcx, %r9
  leaq (%r9,%r9,1), %r8
  movq %r8, 3928(%rdi)
  vmovdqu %ymm10, 4032(%rdi)
  vmovdqu %ymm12, 4064(%rdi)
  movq %rbx, 4016(%rdi)
  vpunpcklqdq %ymm3, %ymm7, %ymm8
  vpunpckhqdq %ymm3, %ymm7, %ymm5
  vinserti128 $1, %xmm5, %ymm8, %ymm15
  vperm2i128 $49, %ymm5, %ymm8, %ymm14
  vpsllq $3, %ymm15, %ymm2
  vpsllq $3, %ymm14, %ymm9
  vpand Lu_wide+36800(%rip), %ymm15, %ymm11
  vpblendd $170, %ymm2, %ymm11, %ymm13
  vpand Lu_wide+36800(%rip), %ymm14, %ymm6
  vpblendd $170, %ymm9, %ymm6, %ymm0
  andnq %r11, %r15, %rsi
  leaq (%r11,%rsi,8), %r10
  subq %rsi, %r10
  vpaddd %ymm0, %ymm0, %ymm1
  vmovdqu %ymm1, 4120(%rdi)
  vmovdqu %ymm13, 4160(%rdi)
  vmovdqu %ymm0, 4192(%rdi)
  leaq (%r10,%r10,1), %rcx
  movq %rcx, 4152(%rdi)
  movq %r10, 4224(%rdi)
  leaq (,%r11,8), %r9
  movq %r9, 4232(%rdi)
  vmovdqu %ymm2, 4256(%rdi)
  vmovdqu %ymm9, 4320(%rdi)
  vmovdqu 0(%r12), %ymm4
  vmovdqu 32(%r12), %ymm10
  movq 64(,%r12,1), %r8
  vpsrlq $58, %ymm10, %ymm12
  vpermq $147, %ymm12, %ymm3
  shrxq %r14, %r8, %rbx
  vmovq %rbx, %xmm7
  vpblendd $3, %ymm7, %ymm3, %ymm5
  bzhiq %r14, %r8, %rsi
  vmovq %xmm3, %rcx
  leaq (%rsi,%rcx,1), %r10
  vpand Lu_wide+36768(%rip), %ymm4, %ymm8
  vpaddq %ymm5, %ymm8, %ymm15
  vpand Lu_wide+36768(%rip), %ymm10, %ymm11
  vpsrlq $58, %ymm4, %ymm14
  vpaddq %ymm14, %ymm11, %ymm6
  vmovdqu %ymm15, 4352(%rdi)
  vmovdqu %ymm6, 4384(%rdi)
  movq %r10, 4416(%rdi)
  vmovdqu 80(%r12), %ymm1
  vmovdqu 112(%r12), %ymm13
  movq 144(,%r12,1), %r11
  vpsllq $63, %ymm1, %ymm0
  vpsrlq $6, %ymm0, %ymm2
  vpsllq $63, %ymm13, %ymm9
  vpsrlq $6, %ymm9, %ymm12
  movq %r11, %r9
  shlq $63, %r9
  shrq $6, %r9
  vmovq %r9, %xmm7
  vpblendd $3, %ymm7, %ymm2, %ymm3
  vpermq $57, %ymm3, %ymm5
  vpsrlq $1, %ymm1, %ymm8
  vpaddq %ymm12, %ymm8, %ymm10
  vpsrlq $1, %ymm13, %ymm4
  vpaddq %ymm5, %ymm4, %ymm14
  shrq $1, %r11
  vmovq %xmm2, %rbx
  shrq $1, %rbx
  leaq (%r11,%rbx,1), %r8
  vpsrlq $58, %ymm14, %ymm11
  vpermq $147, %ymm11, %ymm15
  shrxq %r14, %r8, %rcx
  vmovq %rcx, %xmm6
  vpblendd $3, %ymm6, %ymm15, %ymm0
  bzhiq %r14, %r8, %rsi
  vmovq %xmm15, %r10
  leaq (%rsi,%r10,1), %r9
  vpaddq %ymm0, %ymm10, %ymm9
  vpand Lu_wide+36768(%rip), %ymm9, %ymm7
  vpand Lu_wide+36768(%rip), %ymm14, %ymm3
  vpsrlq $58, %ymm9, %ymm1
  vpaddq %ymm1, %ymm3, %ymm12
  vmovdqu %ymm7, 4480(%rdi)
  vmovdqu %ymm12, 4512(%rdi)
  movq %r9, 192(%rdi)
  vpunpcklqdq %ymm12, %ymm7, %ymm8
  vpunpckhqdq %ymm12, %ymm7, %ymm13
  vinserti128 $1, %xmm13, %ymm8, %ymm5
  vperm2i128 $49, %ymm13, %ymm8, %ymm4
  vpsllq $3, %ymm5, %ymm2
  vpsllq $3, %ymm4, %ymm11
  vpand Lu_wide+36800(%rip), %ymm5, %ymm6
  vpblendd $170, %ymm2, %ymm6, %ymm15
  vpand Lu_wide+36800(%rip), %ymm4, %ymm0
  vpblendd $170, %ymm11, %ymm0, %ymm10
  andnq %r9, %r15, %rbx
  leaq (%r9,%rbx,8), %r11
  subq %rbx, %r11
  vpaddd %ymm10, %ymm10, %ymm14
  vmovdqu %ymm14, 24(%rdi)
  vmovdqu %ymm15, 64(%rdi)
  vmovdqu %ymm10, 96(%rdi)
  leaq (%r11,%r11,1), %rcx
  movq %rcx, 56(%rdi)
  movq %r11, 128(%rdi)
  leaq (,%r9,8), %r8
  movq %r8, 136(%rdi)
  vmovdqu %ymm2, 160(%rdi)
  vmovdqu %ymm11, 224(%rdi)
  leaq 4224(%rdi), %rsi
  call Lu_avx2chain521sqr
  vpsrlq $30, %ymm1, %ymm2
  vpaddq %ymm5, %ymm2, %ymm6
  vpsrlq $28, %ymm6, %ymm7
  vpaddq %ymm3, %ymm7, %ymm8
  addq %rax, %rax
  adcq %rcx, %rcx
  shrq $7, %rax
  vmovq %rcx, %xmm9
  vpermq $147, %ymm8, %ymm10
  vpaddq %ymm9, %ymm0, %ymm11
  vpsrlvq Lu_wide+36736(%rip), %ymm10, %ymm12
  vpaddq %ymm12, %ymm11, %ymm13
  vmovq %xmm10, %rbx
  bzhiq %r14, %rbx, %rsi
  leaq (%rax,%rsi,1), %r8
  vpsllq $30, %ymm4, %ymm14
  vpsllq $30, %ymm5, %ymm15
  vpaddq %ymm15, %ymm1, %ymm2
  vpand Lu_wide+36768(%rip), %ymm2, %ymm6
  vpaddq %ymm14, %ymm13, %ymm3
  vpand Lu_wide+36768(%rip), %ymm3, %ymm7
  vpsrlq $30, %ymm13, %ymm8
  vpaddq %ymm4, %ymm8, %ymm9
  vpsrlq $28, %ymm9, %ymm0
  vpaddq %ymm0, %ymm6, %ymm12
  vpaddq Lu_wide+37120(%rip), %ymm7, %ymm11
  vpaddq Lu_wide+37120(%rip), %ymm12, %ymm10
  movq %r8, %r9
  addq Lu_constants+1392(%rip), %r9
  vpsubq 4352(%rdi), %ymm11, %ymm5
  vpsubq 4384(%rdi), %ymm10, %ymm15
  subq 4416(%rdi), %r9
  vpsrlq $58, %ymm15, %ymm1
  vpermq $147, %ymm1, %ymm2
  shrxq %r14, %r9, %r10
  vmovq %r10, %xmm14
  vpblendd $3, %ymm14, %ymm2, %ymm3
  bzhiq %r14, %r9, %r11
  vmovq %xmm2, %rcx
  leaq (%r11,%rcx,1), %rbx
  vpand Lu_wide+36768(%rip), %ymm5, %ymm13
  vpaddq %ymm3, %ymm13, %ymm4
  vpand Lu_wide+36768(%rip), %ymm15, %ymm8
  vpsrlq $58, %ymm5, %ymm9
  vpaddq %ymm9, %ymm8, %ymm0
  vpsllq $3, %ymm4, %ymm6
  vpsllq $3, %ymm0, %ymm11
  leaq (,%rbx,8), %rsi
  vmovdqu %ymm6, 4608(%rdi)
  vpand Lu_wide+36800(%rip), %ymm4, %ymm10
  vmovdqu %ymm10, 4640(%rdi)
  vmovdqu %ymm11, 4672(%rdi)
  vpand Lu_wide+36800(%rip), %ymm0, %ymm1
  vmovdqu %ymm1, 4704(%rdi)
  movq %rsi, 4776(%rdi)
  rorxl $3, %esi, %r10d
  movl %r10d, 4772(%rdi)
  vpaddq 4352(%rdi), %ymm7, %ymm14
  vpaddq 4384(%rdi), %ymm12, %ymm2
  addq 4416(%rdi), %r8
  vpaddq %ymm14, %ymm14, %ymm3
  vpaddq %ymm2, %ymm2, %ymm13
  leaq (%r8,%r8,1), %r9
  vpaddq %ymm14, %ymm3, %ymm15
  vpaddq %ymm2, %ymm13, %ymm5
  leaq (%r9,%r8,1), %rcx
  vpsllq $63, %ymm15, %ymm9
  vpsrlq $6, %ymm9, %ymm8
  vpsllq $63, %ymm5, %ymm6
  vpsrlq $6, %ymm6, %ymm4
  movq %rcx, %r11
  shlq $63, %r11
  shrq $6, %r11
  vmovq %r11, %xmm10
  vpblendd $3, %ymm10, %ymm8, %ymm11
  vpermq $57, %ymm11, %ymm0
  vpsrlq $1, %ymm15, %ymm1
  vpaddq %ymm4, %ymm1, %ymm7
  vpsrlq $1, %ymm5, %ymm12
  vpaddq %ymm0, %ymm12, %ymm14
  shrq $1, %rcx
  vmovq %xmm8, %rbx
  shrq $1, %rbx
  leaq (%rcx,%rbx,1), %rsi
  vpsrlq $58, %ymm14, %ymm3
  vpermq $147, %ymm3, %ymm2
  shrxq %r14, %rsi, %r10
  vmovq %r10, %xmm13
  vpblendd $3, %ymm13, %ymm2, %ymm9
  bzhiq %r14, %rsi, %r8
  vmovq %xmm2, %r9
  leaq (%r8,%r9,1), %r11
  vpand Lu_wide+36768(%rip), %ymm7, %ymm6
  vpaddq %ymm9, %ymm6, %ymm10
  vpand Lu_wide+36768(%rip), %ymm14, %ymm11
  vpsrlq $58, %ymm7, %ymm15
  vpaddq %ymm15, %ymm11, %ymm4
  vpsllq $3, %ymm10, %ymm1
  vpsllq $3, %ymm4, %ymm5
  leaq (,%r11,8), %rbx
  vpand Lu_wide+36800(%rip), %ymm10, %ymm0
  vpblendd $170, %ymm1, %ymm0, %ymm12
  vpand Lu_wide+36800(%rip), %ymm4, %ymm8
  vpblendd $170, %ymm5, %ymm8, %ymm3
  vpaddd %ymm12, %ymm12, %ymm13
  vmovdqu %ymm13, 4920(%rdi)
  vmovdqu %ymm3, 4960(%rdi)
  vmovdqu %ymm12, 4896(%rdi)
  vpaddd %ymm3, %ymm3, %ymm2
  vmovdqu %ymm2, 4864(%rdi)
  andnq %r11, %r15, %rcx
  leaq (%r11,%rcx,8), %r10
  subq %rcx, %r10
  leaq (%r10,%r10,1), %rsi
  movq %rsi, 4952(%rdi)
  vmovdqu %ymm1, 5056(%rdi)
  vmovdqu %ymm5, 5088(%rdi)
  movq %rbx, 5040(%rdi)
  leaq 4992(%rdi), %rsi
  leaq 4736(%rdi), %rbx
  call Lu_avx2chain521mul
  vpsrlq $29, %ymm1, %ymm2
  vpaddq %ymm5, %ymm2, %ymm6
  vpsrlq $29, %ymm6, %ymm7
  vpaddq %ymm3, %ymm7, %ymm8
  addq %rax, %rax
  adcq %rcx, %rcx
  shrq $7, %rax
  vmovq %rcx, %xmm9
  vpermq $147, %ymm8, %ymm10
  vpaddq %ymm9, %ymm0, %ymm11
  vpsrlvq Lu_wide+36736(%rip), %ymm10, %ymm12
  vpaddq %ymm12, %ymm11, %ymm13
  vmovq %xmm10, %rbx
  bzhiq %r14, %rbx, %rsi
  leaq (%rax,%rsi,1), %r8
  vpsllq $29, %ymm4, %ymm14
  vpsllq $29, %ymm5, %ymm15
  vpaddq %ymm15, %ymm1, %ymm2
  vpand Lu_wide+36768(%rip), %ymm2, %ymm6
  vpaddq %ymm14, %ymm13, %ymm3
  vpand Lu_wide+36768(%rip), %ymm3, %ymm7
  vpsrlq $29, %ymm13, %ymm8
  vpaddq %ymm4, %ymm8, %ymm9
  vpsrlq $29, %ymm9, %ymm0
  vpaddq %ymm0, %ymm6, %ymm12
  vmovdqu %ymm7, 2560(%rdi)
  vmovdqu %ymm12, 2592(%rdi)
  movq %r8, 3008(%rdi)
  vpunpcklqdq %ymm12, %ymm7, %ymm11
  vpunpckhqdq %ymm12, %ymm7, %ymm10
  vinserti128 $1, %xmm10, %ymm11, %ymm5
  vperm2i128 $49, %ymm10, %ymm11, %ymm15
  vpsllq $3, %ymm5, %ymm1
  vpsllq $3, %ymm15, %ymm2
  vpand Lu_wide+36800(%rip), %ymm5, %ymm14
  vpblendd $170, %ymm1, %ymm14, %ymm3
  vpand Lu_wide+36800(%rip), %ymm15, %ymm13
  vpblendd $170, %ymm2, %ymm13, %ymm4
  andnq %r8, %r15, %r9
  leaq (%r8,%r9,8), %r10
  subq %r9, %r10
  vpaddd %ymm4, %ymm4, %ymm8
  vmovdqu %ymm8, 2840(%rdi)
  vmovdqu %ymm3, 2880(%rdi)
  vmovdqu %ymm4, 2912(%rdi)
  leaq (%r10,%r10,1), %r11
  movq %r11, 2872(%rdi)
  movq %r10, 2944(%rdi)
  leaq (,%r8,8), %rcx
  movq %rcx, 2952(%rdi)
  vmovdqu %ymm1, 2976(%rdi)
  vmovdqu %ymm2, 3040(%rdi)
  leaq 128(%rdi), %rsi
  call Lu_avx2chain521sqr
  vpsrlq $30, %ymm1, %ymm2
  vpaddq %ymm5, %ymm2, %ymm6
  vpsrlq $28, %ymm6, %ymm7
  vpaddq %ymm3, %ymm7, %ymm8
  addq %rax, %rax
  adcq %rcx, %rcx
  shrq $7, %rax
  vmovq %rcx, %xmm9
  vpermq $147, %ymm8, %ymm10
  vpaddq %ymm9, %ymm0, %ymm11
  vpsrlvq Lu_wide+36736(%rip), %ymm10, %ymm12
  vpaddq %ymm12, %ymm11, %ymm13
  vmovq %xmm10, %rbx
  bzhiq %r14, %rbx, %rsi
  leaq (%rax,%rsi,1), %r8
  vpsllq $30, %ymm4, %ymm14
  vpsllq $30, %ymm5, %ymm15
  vpaddq %ymm15, %ymm1, %ymm2
  vpand Lu_wide+36768(%rip), %ymm2, %ymm6
  vpaddq %ymm14, %ymm13, %ymm3
  vpand Lu_wide+36768(%rip), %ymm3, %ymm7
  vpsrlq $30, %ymm13, %ymm8
  vpaddq %ymm4, %ymm8, %ymm9
  vpsrlq $28, %ymm9, %ymm0
  vpaddq %ymm0, %ymm6, %ymm12
  vpsllq $3, %ymm7, %ymm11
  vpsllq $3, %ymm12, %ymm10
  leaq (,%r8,8), %r9
  vpand Lu_wide+36800(%rip), %ymm7, %ymm5
  vpblendd $170, %ymm11, %ymm5, %ymm15
  vpand Lu_wide+36800(%rip), %ymm12, %ymm1
  vpblendd $170, %ymm10, %ymm1, %ymm2
  vpaddd %ymm15, %ymm15, %ymm14
  vmovdqu %ymm14, 312(%rdi)
  vmovdqu %ymm2, 352(%rdi)
  vmovdqu %ymm15, 288(%rdi)
  vpaddd %ymm2, %ymm2, %ymm3
  vmovdqu %ymm3, 256(%rdi)
  andnq %r8, %r15, %r10
  leaq (%r8,%r10,8), %r11
  subq %r10, %r11
  leaq (%r11,%r11,1), %rcx
  movq %rcx, 344(%rdi)
  vmovdqu %ymm11, 448(%rdi)
  vmovdqu %ymm10, 480(%rdi)
  movq %r9, 432(%rdi)
  vmovdqu 4352(%rdi), %ymm13
  vpaddq %ymm13, %ymm13, %ymm4
  vmovdqu 4384(%rdi), %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  movq 4416(,%rdi,1), %rbx
  leaq (%rbx,%rbx,1), %rsi
  vpaddq 4352(%rdi), %ymm4, %ymm0
  vpaddq 4384(%rdi), %ymm9, %ymm6
  addq 4416(%rdi), %rsi
  vpand Lu_wide+36768(%rip), %ymm0, %ymm7
  vpsrlq $58, %ymm0, %ymm5
  vpaddq %ymm5, %ymm6, %ymm12
  vpsllq $3, %ymm7, %ymm1
  vpsllq $3, %ymm12, %ymm14
  leaq (,%rsi,8), %r8
  vmovdqu %ymm1, 3072(%rdi)
  vpand Lu_wide+36800(%rip), %ymm7, %ymm15
  vmovdqu %ymm15, 3104(%rdi)
  vmovdqu %ymm14, 3136(%rdi)
  vpand Lu_wide+36800(%rip), %ymm12, %ymm2
  vmovdqu %ymm2, 3168(%rdi)
  movq %r8, 3240(%rdi)
  rorxl $3, %r8d, %r10d
  movl %r10d, 3236(%rdi)
  leaq 384(%rdi), %rsi
  leaq 3200(%rdi), %rbx
  call Lu_avx2chain521mul
  leaq 256(%rdi), %rbp
  leaq Lu_wide+37152(%rip), %r13
  jmp Lu_avx2chain521finish
  .p2align 4
Lu_avx2chain521add:
  vmovdqu 0(%r12), %ymm0
  vmovdqu 32(%r12), %ymm1
  movq 64(,%r12,1), %rax
  leaq 5248(%rdi), %rbp
  call Lu_avx2chain521carrys
  leaq 5504(%rdi), %rsi
  call Lu_avx2chain521sqr
  vpsrlq $30, %ymm1, %ymm2
  vpaddq %ymm5, %ymm2, %ymm6
  vpsrlq $28, %ymm6, %ymm7
  vpaddq %ymm3, %ymm7, %ymm8
  addq %rax, %rax
  adcq %rcx, %rcx
  shrq $7, %rax
  vmovq %rcx, %xmm9
  vpermq $147, %ymm8, %ymm10
  vpaddq %ymm9, %ymm0, %ymm11
  vpsrlvq Lu_wide+36736(%rip), %ymm10, %ymm12
  vpaddq %ymm12, %ymm11, %ymm13
  vmovq %xmm10, %rbx
  bzhiq %r14, %rbx, %rsi
  leaq (%rax,%rsi,1), %r8
  vpsllq $30, %ymm4, %ymm14
  vpsllq $30, %ymm5, %ymm15
  vpaddq %ymm15, %ymm1, %ymm2
  vpand Lu_wide+36768(%rip), %ymm2, %ymm6
  vpaddq %ymm14, %ymm13, %ymm3
  vpand Lu_wide+36768(%rip), %ymm3, %ymm7
  vpsrlq $30, %ymm13, %ymm8
  vpaddq %ymm4, %ymm8, %ymm9
  vpsrlq $28, %ymm9, %ymm0
  vpaddq %ymm0, %ymm6, %ymm12
  vpsllq $2, %ymm7, %ymm0
  vpsllq $2, %ymm12, %ymm1
  leaq (,%r8,4), %rax
  leaq 5760(%rdi), %rbp
  call Lu_avx2chain521carryf
  vmovdqu 80(%r12), %ymm0
  vmovdqu 112(%r12), %ymm1
  movq 144(,%r12,1), %rax
  leaq 6016(%rdi), %rbp
  call Lu_avx2chain521carrys
  leaq 5760(%rdi), %rsi
  leaq 5248(%rdi), %rbx
  call Lu_avx2chain521mul
  vmovdqu Lu_wide+37120(%rip), %ymm2
  vpsubq 6176(%rdi), %ymm2, %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpsrlq $29, %ymm1, %ymm2
  vpaddq %ymm5, %ymm2, %ymm2
  vpsrlq $29, %ymm2, %ymm2
  vpaddq %ymm3, %ymm2, %ymm2
  vpermq $147, %ymm2, %ymm2
  vmovq %xmm2, %r11
  movq Lu_constants+1392(%rip), %rbx
  subq 6208(%rdi), %rbx
  vmovdqu Lu_wide+37120(%rip), %ymm3
  vpsubq 6144(%rdi), %ymm3, %ymm3
  vpsllq $29, %ymm4, %ymm6
  shrq $6, %rax
  leaq (%rax,%rbx,1), %rsi
  vpsrlvq Lu_wide+36736(%rip), %ymm2, %ymm2
  shrxq %r14, %rsi, %r8
  vpsllq $29, %ymm5, %ymm5
  leaq (%r8,%rcx,2), %r10
  vpaddq %ymm3, %ymm0, %ymm0
  vmovq %r10, %xmm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpaddq %ymm2, %ymm0, %ymm0
  vpaddq %ymm6, %ymm0, %ymm2
  vpand Lu_wide+36768(%rip), %ymm2, %ymm2
  vpand Lu_wide+36800(%rip), %ymm2, %ymm3
  vmovdqu %ymm3, 6688(%rdi)
  vpand Lu_wide+36800(%rip), %ymm2, %ymm3
  vpsllq $3, %ymm2, %ymm6
  vpblendd $170, %ymm6, %ymm3, %ymm3
  bzhiq %r14, %r11, %rbx
  bzhiq %r14, %rsi, %r9
  leaq (%r9,%rbx,1), %rsi
  vpsrlq $29, %ymm0, %ymm0
  vpaddq %ymm4, %ymm0, %ymm0
  vpsrlq $29, %ymm0, %ymm0
  vpaddq %ymm5, %ymm1, %ymm1
  vpand Lu_wide+36768(%rip), %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm0
  andnq %rsi, %r15, %rcx
  leaq (%rsi,%rcx,8), %r8
  leaq (,%rsi,8), %r11
  vpunpckhqdq %ymm0, %ymm2, %ymm1
  leaq (,%rsi,8), %rbx
  vpunpcklqdq %ymm0, %ymm2, %ymm4
  vinserti128 $1, %xmm1, %ymm4, %ymm5
  vperm2i128 $49, %ymm1, %ymm4, %ymm1
  vpsllq $3, %ymm1, %ymm4
  vpsllq $3, %ymm5, %ymm7
  vpand Lu_wide+36800(%rip), %ymm5, %ymm5
  vpblendd $170, %ymm7, %ymm5, %ymm5
  vmovdqu %ymm5, 6464(%rdi)
  subq %rcx, %r8
  movq %rbx, 6824(%rdi)
  movq %r8, 6528(%rdi)
  vpand Lu_wide+36800(%rip), %ymm0, %ymm5
  rorxl $3, %ebx, %r9d
  vpand Lu_wide+36800(%rip), %ymm1, %ymm1
  leaq (,%rsi,8), %rcx
  vpsllq $3, %ymm0, %ymm8
  vpblendd $170, %ymm8, %ymm5, %ymm5
  movq %rcx, 3504(%rdi)
  vpaddd %ymm5, %ymm5, %ymm9
  movl %r9d, 6820(%rdi)
  vmovdqu %ymm5, 3424(%rdi)
  vmovdqu %ymm4, 6624(%rdi)
  vpblendd $170, %ymm4, %ymm1, %ymm1
  movq %r11, 6536(%rdi)
  vpaddd %ymm3, %ymm3, %ymm4
  vpand Lu_wide+36800(%rip), %ymm0, %ymm5
  vmovdqu %ymm7, 6560(%rdi)
  vmovdqu %ymm4, 3384(%rdi)
  vmovdqu %ymm6, 3520(%rdi)
  leaq (%r8,%r8,1), %r10
  movq %r10, 6456(%rdi)
  vmovdqu %ymm1, 6496(%rdi)
  andnq %rsi, %r15, %r10
  leaq (%rsi,%r10,8), %r8
  subq %r10, %r8
  leaq (%r8,%r8,1), %r11
  vmovdqu %ymm5, 6752(%rdi)
  vmovdqu %ymm9, 3328(%rdi)
  vpaddd %ymm1, %ymm1, %ymm1
  movq %r11, 3416(%rdi)
  vmovdqu %ymm1, 6424(%rdi)
  vpsllq $3, %ymm0, %ymm0
  vpsllq $3, %ymm2, %ymm1
  vmovdqu %ymm1, 6656(%rdi)
  vmovdqu %ymm0, 6720(%rdi)
  vmovdqu %ymm8, 3552(%rdi)
  vmovdqu %ymm3, 3360(%rdi)
  leaq 5760(%rdi), %rsi
  leaq 3712(%rdi), %rbx
  call Lu_avx2chain521mul
  leaq 7040(%rdi), %rbp
  call Lu_avx2chain521close29f
  leaq 6528(%rdi), %rsi
  call Lu_avx2chain521sqr
  leaq 7296(%rdi), %rbp
  call Lu_avx2chain521close30f
  leaq 7040(%rdi), %rsi
  leaq 6016(%rdi), %rbx
  call Lu_avx2chain521mul
  vmovdqu Lu_wide+37120(%rip), %ymm2
  vpsubq 6272(%rdi), %ymm2, %ymm6
  vmovdqu Lu_wide+37120(%rip), %ymm7
  vpsubq 6304(%rdi), %ymm7, %ymm8
  movq Lu_constants+1392(%rip), %rbx
  subq 6336(%rdi), %rbx
  vpaddq %ymm6, %ymm0, %ymm9
  vpaddq %ymm8, %ymm1, %ymm10
  vpsrlq $29, %ymm10, %ymm11
  vpaddq %ymm5, %ymm11, %ymm12
  vpsrlq $29, %ymm12, %ymm13
  vpaddq %ymm3, %ymm13, %ymm14
  shrq $6, %rax
  leaq (%rax,%rbx,1), %rsi
  shrxq %r14, %rsi, %r8
  bzhiq %r14, %rsi, %r9
  leaq (%r8,%rcx,2), %r10
  vmovq %r10, %xmm15
  vpermq $147, %ymm14, %ymm2
  vpaddq %ymm15, %ymm9, %ymm7
  vpsrlvq Lu_wide+36736(%rip), %ymm2, %ymm6
  vpaddq %ymm6, %ymm7, %ymm8
  vmovq %xmm2, %r11
  bzhiq %r14, %r11, %rbx
  leaq (%r9,%rbx,1), %rax
  vpsllq $29, %ymm4, %ymm0
  vpsllq $29, %ymm5, %ymm1
  vpaddq %ymm1, %ymm10, %ymm11
  vpand Lu_wide+36768(%rip), %ymm11, %ymm12
  vpaddq %ymm0, %ymm8, %ymm3
  vpand Lu_wide+36768(%rip), %ymm3, %ymm0
  vpsrlq $29, %ymm8, %ymm13
  vpaddq %ymm4, %ymm13, %ymm14
  vpsrlq $29, %ymm14, %ymm15
  vpaddq %ymm15, %ymm12, %ymm1
  vmovdqu %ymm0, 7424(%rdi)
  vmovdqu %ymm1, 7456(%rdi)
  movq %rax, 7488(%rdi)
  leaq 7808(%rdi), %rbp
  call Lu_avx2chain521keepq
  leaq 7296(%rdi), %rsi
  leaq 6784(%rdi), %rbx
  call Lu_avx2chain521mul
  leaq 8064(%rdi), %rbp
  call Lu_avx2chain521close29f
  vmovdqu %ymm0, 7552(%rdi)
  vmovdqu %ymm1, 7584(%rdi)
  movq %rax, 7616(%rdi)
  leaq 7296(%rdi), %rsi
  leaq 8320(%rdi), %rbx
  call Lu_avx2chain521mul
  call Lu_avx2chain521close29
  vmovdqu %ymm0, 8448(%rdi)
  vmovdqu %ymm1, 8480(%rdi)
  movq %rax, 8512(%rdi)
  vpaddq %ymm0, %ymm0, %ymm2
  vpaddq %ymm1, %ymm1, %ymm3
  leaq (%rax,%rax,1), %rbx
  vpaddq %ymm0, %ymm2, %ymm4
  vpaddq %ymm1, %ymm3, %ymm5
  leaq (%rbx,%rax,1), %rcx
  vpaddq 7552(%rdi), %ymm4, %ymm6
  vpaddq 7584(%rdi), %ymm5, %ymm7
  addq 7616(%rdi), %rcx
  vpaddq Lu_wide+37280(%rip), %ymm6, %ymm8
  vpaddq Lu_wide+37312(%rip), %ymm7, %ymm9
  addq Lu_constants+1400(%rip), %rcx
  vmovdqu %ymm8, 8576(%rdi)
  vmovdqu %ymm9, 8608(%rdi)
  movq %rcx, 8640(%rdi)
  leaq 7808(%rdi), %rsi
  call Lu_avx2chain521sqr
  vmovdqu Lu_wide+36896(%rip), %ymm2
  vmovdqu 8576(%rdi), %ymm6
  vpsubq %ymm0, %ymm6, %ymm7
  vmovdqu 8608(%rdi), %ymm8
  vpsubq %ymm1, %ymm8, %ymm9
  vpsubq %ymm3, %ymm2, %ymm10
  vpsubq %ymm4, %ymm2, %ymm11
  vpsubq %ymm5, %ymm2, %ymm12
  vpsrlq $30, %ymm9, %ymm13
  vpaddq %ymm12, %ymm13, %ymm14
  vpsrlq $28, %ymm14, %ymm15
  vpaddq %ymm10, %ymm15, %ymm0
  shrq $6, %rax
  movq 8640(,%rdi,1), %rbx
  subq %rax, %rbx
  bzhiq %r14, %rbx, %rsi
  shrxq %r14, %rbx, %r8
  subq %rcx, %r8
  subq %rcx, %r8
  vmovq %r8, %xmm6
  vpermq $147, %ymm0, %ymm1
  vpaddq %ymm6, %ymm7, %ymm8
  vpsrlvq Lu_wide+36736(%rip), %ymm1, %ymm3
  vpaddq %ymm3, %ymm8, %ymm4
  vmovq %xmm1, %r9
  bzhiq %r14, %r9, %r10
  leaq (%rsi,%r10,1), %r11
  vpsllq $30, %ymm11, %ymm5
  vpsllq $30, %ymm12, %ymm2
  vpaddq %ymm2, %ymm9, %ymm13
  vpand Lu_wide+36768(%rip), %ymm13, %ymm14
  vpaddq %ymm5, %ymm4, %ymm10
  vpand Lu_wide+36768(%rip), %ymm10, %ymm15
  vpsrlq $30, %ymm4, %ymm0
  vpaddq %ymm11, %ymm0, %ymm6
  vpsrlq $28, %ymm6, %ymm7
  vpaddq %ymm7, %ymm14, %ymm3
  vpaddq 6272(%rdi), %ymm15, %ymm8
  vpaddq 6304(%rdi), %ymm3, %ymm1
  movq %r11, %rbx
  addq 6336(%rdi), %rbx
  vpsllq $3, %ymm8, %ymm12
  vpsllq $3, %ymm1, %ymm2
  leaq (,%rbx,8), %rcx
  vmovdqu %ymm12, 8704(%rdi)
  vpand Lu_wide+36800(%rip), %ymm8, %ymm9
  vmovdqu %ymm9, 8736(%rdi)
  vmovdqu %ymm2, 8768(%rdi)
  vpand Lu_wide+36800(%rip), %ymm1, %ymm13
  vmovdqu %ymm13, 8800(%rdi)
  movq %rcx, 8872(%rdi)
  rorxl $3, %ecx, %r8d
  movl %r8d, 8868(%rdi)
  vmovdqu %ymm15, 8960(%rdi)
  vmovdqu %ymm3, 8992(%rdi)
  movq %r11, 9024(%rdi)
  vpsllq $3, %ymm15, %ymm5
  vpsllq $3, %ymm3, %ymm10
  leaq (,%r11,8), %r9
  vpand Lu_wide+36800(%rip), %ymm15, %ymm4
  vpblendd $170, %ymm5, %ymm4, %ymm11
  vpand Lu_wide+36800(%rip), %ymm3, %ymm0
  vpblendd $170, %ymm10, %ymm0, %ymm6
  vpaddd %ymm11, %ymm11, %ymm7
  vmovdqu %ymm7, 9272(%rdi)
  vmovdqu %ymm6, 9312(%rdi)
  vmovdqu %ymm11, 9248(%rdi)
  vpaddd %ymm6, %ymm6, %ymm14
  vmovdqu %ymm14, 9216(%rdi)
  andnq %r11, %r15, %r10
  leaq (%r11,%r10,8), %rsi
  subq %r10, %rsi
  leaq (%rsi,%rsi,1), %rbx
  movq %rbx, 9304(%rdi)
  vmovdqu %ymm5, 9408(%rdi)
  vmovdqu %ymm10, 9440(%rdi)
  movq %r9, 9392(%rdi)
  vmovdqu 7552(%rdi), %ymm12
  vpaddq 7424(%rdi), %ymm12, %ymm8
  vmovdqu 7584(%rdi), %ymm9
  vpaddq 7456(%rdi), %ymm9, %ymm2
  movq 7616(,%rdi,1), %rcx
  addq 7488(%rdi), %rcx
  vpsllq $3, %ymm8, %ymm1
  vpsllq $3, %ymm2, %ymm13
  leaq (,%rcx,8), %r8
  vmovdqu %ymm1, 9472(%rdi)
  vpand Lu_wide+36800(%rip), %ymm8, %ymm4
  vmovdqu %ymm4, 9504(%rdi)
  vmovdqu %ymm13, 9536(%rdi)
  vpand Lu_wide+36800(%rip), %ymm2, %ymm0
  vmovdqu %ymm0, 9568(%rdi)
  movq %r8, 9640(%rdi)
  rorxl $3, %r8d, %r10d
  movl %r10d, 9636(%rdi)
  vmovdqu 8448(%rdi), %ymm7
  vpaddq Lu_wide+37120(%rip), %ymm7, %ymm11
  vmovdqu 8480(%rdi), %ymm6
  vpaddq Lu_wide+37120(%rip), %ymm6, %ymm14
  movq 8512(,%rdi,1), %rsi
  addq Lu_constants+1392(%rip), %rsi
  vpsubq %ymm15, %ymm11, %ymm5
  vpsubq %ymm3, %ymm14, %ymm10
  subq %r11, %rsi
  vpsrlq $58, %ymm10, %ymm12
  vpermq $147, %ymm12, %ymm9
  shrxq %r14, %rsi, %rbx
  vmovq %rbx, %xmm1
  vpblendd $3, %ymm1, %ymm9, %ymm8
  bzhiq %r14, %rsi, %r9
  vmovq %xmm9, %rcx
  leaq (%r9,%rcx,1), %r8
  vpand Lu_wide+36768(%rip), %ymm5, %ymm4
  vpaddq %ymm8, %ymm4, %ymm13
  vpand Lu_wide+36768(%rip), %ymm10, %ymm2
  vpsrlq $58, %ymm5, %ymm0
  vpaddq %ymm0, %ymm2, %ymm7
  vmovdqu %ymm13, 4352(%rdi)
  vmovdqu %ymm7, 4384(%rdi)
  movq %r8, 4416(%rdi)
  leaq 8064(%rdi), %rsi
  leaq 8832(%rdi), %rbx
  call Lu_avx2chain521mul
  call Lu_avx2chain521close29
  vmovdqu %ymm0, 9088(%rdi)
  vmovdqu %ymm1, 9120(%rdi)
  movq %rax, 9152(%rdi)
  leaq 9344(%rdi), %rsi
  leaq 9600(%rdi), %rbx
  call Lu_avx2chain521mul
  vmovdqu Lu_wide+37120(%rip), %ymm2
  vpsubq 9088(%rdi), %ymm2, %ymm6
  vmovdqu Lu_wide+37120(%rip), %ymm7
  vpsubq 9120(%rdi), %ymm7, %ymm8
  movq Lu_constants+1392(%rip), %rbx
  subq 9152(%rdi), %rbx
  vpaddq %ymm6, %ymm0, %ymm9
  vpaddq %ymm8, %ymm1, %ymm10
  vpsrlq $29, %ymm10, %ymm11
  vpaddq %ymm5, %ymm11, %ymm12
  vpsrlq $29, %ymm12, %ymm13
  vpaddq %ymm3, %ymm13, %ymm14
  shrq $6, %rax
  leaq (%rax,%rbx,1), %rsi
  shrxq %r14, %rsi, %r8
  bzhiq %r14, %rsi, %r9
  leaq (%r8,%rcx,2), %r10
  vmovq %r10, %xmm15
  vinserti128 $1, %xmm14, %ymm15, %ymm2
  vshufpd $4, %ymm14, %ymm2, %ymm7
  vpaddq %ymm7, %ymm9, %ymm6
  vextracti128 $1, %ymm14, %xmm0
  vpsrldq $8, %xmm0, %xmm8
  vpsrlq $57, %ymm8, %ymm11
  vmovq %xmm8, %r11
  bzhiq %r14, %r11, %rbx
  leaq (%r9,%rbx,1), %rax
  vpsllq $29, %ymm4, %ymm1
  vpsllq $29, %ymm5, %ymm12
  vpaddq %ymm12, %ymm10, %ymm3
  vpand Lu_wide+36768(%rip), %ymm3, %ymm13
  vpaddq %ymm1, %ymm6, %ymm15
  vpand Lu_wide+36768(%rip), %ymm15, %ymm2
  vpsrlq $29, %ymm6, %ymm7
  vpaddq %ymm4, %ymm7, %ymm9
  vpsrlq $29, %ymm9, %ymm14
  vpaddq %ymm14, %ymm13, %ymm1
  vpaddq %ymm11, %ymm2, %ymm0
  leaq 128(%rdi), %rbp
  call Lu_avx2chain521keepq
  vmovdqu %ymm0, 4480(%rdi)
  vmovdqu %ymm1, 4512(%rdi)
  movq %rax, 192(%rdi)
  ret
  .p2align 4
Lu_avx2chain521resume:
  vmovdqu 4480(%rdi), %ymm0
  vpaddq 4480(%rdi), %ymm0, %ymm1
  vmovdqu 4512(%rdi), %ymm2
  vpaddq 4512(%rdi), %ymm2, %ymm3
  movq 192(,%rdi,1), %rax
  addq 192(%rdi), %rax
  vpaddq 8960(%rdi), %ymm1, %ymm0
  vpaddq 8992(%rdi), %ymm3, %ymm1
  addq 9024(%rdi), %rax
  leaq 9856(%rdi), %rbp
  call Lu_avx2chain521carryf
  vmovdqu 7424(%rdi), %ymm2
  vpaddq Lu_wide+37120(%rip), %ymm2, %ymm3
  vmovdqu 7456(%rdi), %ymm4
  vpaddq Lu_wide+37120(%rip), %ymm4, %ymm5
  movq 7488(,%rdi,1), %rax
  addq Lu_constants+1392(%rip), %rax
  vpaddq 4480(%rdi), %ymm3, %ymm6
  vpaddq 4512(%rdi), %ymm5, %ymm7
  addq 192(%rdi), %rax
  vpaddq 4480(%rdi), %ymm6, %ymm8
  vpaddq 4512(%rdi), %ymm7, %ymm9
  addq 192(%rdi), %rax
  vpsubq 8960(%rdi), %ymm8, %ymm0
  vpsubq 8992(%rdi), %ymm9, %ymm1
  subq 9024(%rdi), %rax
  leaq 10112(%rdi), %rbp
  call Lu_avx2chain521carrys
  leaq 128(%rdi), %rsi
  call Lu_avx2chain521sqr
  leaq 384(%rdi), %rbp
  call Lu_avx2chain521close30f
  vpsllq $2, %ymm0, %ymm2
  vpsllq $2, %ymm1, %ymm3
  leaq (,%rax,4), %rbx
  vmovdqu Lu_wide+37344(%rip), %ymm4
  vpsubq 4480(%rdi), %ymm4, %ymm5
  vmovdqu Lu_wide+37376(%rip), %ymm6
  vpsubq 4512(%rdi), %ymm6, %ymm7
  movq Lu_constants+1408(%rip), %rcx
  subq 192(%rdi), %rcx
  vpsubq 9088(%rdi), %ymm5, %ymm8
  vpsubq 9120(%rdi), %ymm7, %ymm9
  subq 9152(%rdi), %rcx
  vpsubq %ymm2, %ymm8, %ymm10
  vpsubq %ymm3, %ymm9, %ymm11
  subq %rbx, %rcx
  vmovdqu %ymm10, 10240(%rdi)
  vmovdqu %ymm11, 10272(%rdi)
  movq %rcx, 10304(%rdi)
  leaq 9856(%rdi), %rsi
  leaq 10112(%rdi), %rbx
  call Lu_avx2chain521mul
  vpaddq 10240(%rdi), %ymm0, %ymm2
  vpaddq 10272(%rdi), %ymm1, %ymm6
  vpsrlq $29, %ymm6, %ymm7
  vpaddq %ymm5, %ymm7, %ymm8
  vpsrlq $29, %ymm8, %ymm9
  vpaddq %ymm3, %ymm9, %ymm10
  shrq $6, %rax
  addq 10304(%rdi), %rax
  shrxq %r14, %rax, %rbx
  bzhiq %r14, %rax, %rsi
  leaq (%rbx,%rcx,2), %r8
  vmovq %r8, %xmm11
  vinserti128 $1, %xmm10, %ymm11, %ymm12
  vshufpd $4, %ymm10, %ymm12, %ymm13
  vpaddq %ymm13, %ymm2, %ymm14
  vextracti128 $1, %ymm10, %xmm15
  vpsrldq $8, %xmm15, %xmm0
  vpsrlq $57, %ymm0, %ymm1
  vmovq %xmm0, %r9
  bzhiq %r14, %r9, %r10
  leaq (%rsi,%r10,1), %r11
  vpsllq $29, %ymm4, %ymm7
  vpsllq $29, %ymm5, %ymm8
  vpaddq %ymm8, %ymm6, %ymm3
  vpand Lu_wide+36768(%rip), %ymm3, %ymm9
  vpaddq %ymm7, %ymm14, %ymm11
  vpand Lu_wide+36768(%rip), %ymm11, %ymm12
  vpsrlq $29, %ymm14, %ymm13
  vpaddq %ymm4, %ymm13, %ymm2
  vpsrlq $29, %ymm2, %ymm10
  vpaddq %ymm10, %ymm9, %ymm15
  vpaddq %ymm1, %ymm12, %ymm0
  vpsllq $63, %ymm0, %ymm5
  vpsrlq $6, %ymm5, %ymm8
  vpsllq $63, %ymm15, %ymm6
  vpsrlq $6, %ymm6, %ymm3
  movq %r11, %rcx
  shlq $63, %rcx
  shrq $6, %rcx
  vmovq %rcx, %xmm7
  vpblendd $3, %ymm7, %ymm8, %ymm11
  vpermq $57, %ymm11, %ymm14
  vpsrlq $1, %ymm0, %ymm4
  vpaddq %ymm3, %ymm4, %ymm0
  vpsrlq $1, %ymm15, %ymm13
  vpaddq %ymm14, %ymm13, %ymm1
  shrq $1, %r11
  vmovq %xmm8, %rbx
  shrq $1, %rbx
  leaq (%r11,%rbx,1), %rax
  leaq 2944(%rdi), %rbp
  call Lu_avx2chain521keepq
  vmovdqu %ymm0, 2560(%rdi)
  vmovdqu %ymm1, 2592(%rdi)
  movq %rax, 3008(%rdi)
  vmovdqu 4352(%rdi), %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vmovdqu 4384(%rdi), %ymm4
  vpaddq %ymm4, %ymm4, %ymm5
  movq 4416(,%rdi,1), %rbx
  leaq (%rbx,%rbx,1), %rcx
  vpaddq 4352(%rdi), %ymm3, %ymm6
  vpaddq 4384(%rdi), %ymm5, %ymm7
  addq 4416(%rdi), %rcx
  vpand Lu_wide+36768(%rip), %ymm6, %ymm8
  vpsrlq $58, %ymm6, %ymm9
  vpaddq %ymm9, %ymm7, %ymm10
  vpsllq $3, %ymm8, %ymm11
  vpsllq $3, %ymm10, %ymm12
  leaq (,%rcx,8), %rsi
  vmovdqu %ymm11, 3072(%rdi)
  vpand Lu_wide+36800(%rip), %ymm8, %ymm13
  vmovdqu %ymm13, 3104(%rdi)
  vmovdqu %ymm12, 3136(%rdi)
  vpand Lu_wide+36800(%rip), %ymm10, %ymm14
  vmovdqu %ymm14, 3168(%rdi)
  movq %rsi, 3240(%rdi)
  rorxl $3, %esi, %r8d
  movl %r8d, 3236(%rdi)
  leaq 384(%rdi), %rsi
  leaq 3200(%rdi), %rbx
  call Lu_avx2chain521mul
  leaq 256(%rdi), %rbp
  leaq Lu_wide+37152(%rip), %r13
  jmp Lu_avx2chain521finish
  .p2align 4
Lfastp521avx2_times:
#@ stack 21952
  movq %rsp, %rax
  subq $21792, %rsp
  andq $-64, %rsp
  movq %rdi, 21728(%rsp)
  movq %rax, 21736(%rsp)
  movq %r15, 21744(%rsp)
  movq %r14, 21752(%rsp)
  movq %r13, 21760(%rsp)
  movq %r12, 21768(%rsp)
  movq %rbp, 21776(%rsp)
  movq %rbx, 21784(%rsp)
Lfastp521avx2_times_body:
  movq %rsp, %r12
  leaq -2432(%r12), %r14
  movq Lu_constants+1416(%rip), %rax
  subq 0(%rsi), %rax
  movq %rax, 96(%r12)
  movq Lu_constants+1424(%rip), %rax
  sbbq 8(%rsi), %rax
  movq %rax, 104(%r12)
  movq Lu_constants+1432(%rip), %rax
  sbbq 16(%rsi), %rax
  movq %rax, 112(%r12)
  movq Lu_constants+1440(%rip), %rax
  sbbq 24(%rsi), %rax
  movq %rax, 120(%r12)
  movq Lu_constants+896(%rip), %rax
  sbbq 32(%rsi), %rax
  movq %rax, 128(%r12)
  movq Lu_constants+656(%rip), %rax
  sbbq 40(%rsi), %rax
  movq %rax, 136(%r12)
  movq Lu_constants+656(%rip), %rax
  sbbq 48(%rsi), %rax
  movq %rax, 144(%r12)
  movq Lu_constants+656(%rip), %rax
  sbbq 56(%rsi), %rax
  movq %rax, 152(%r12)
  movq Lu_constants+1448(%rip), %rax
  sbbq 64(%rsi), %rax
  movq %rax, 160(%r12)
  vpbroadcastq 64(%rsi), %ymm0
  vpsllq $55, %ymm0, %ymm0
  vmovdqu %ymm0, 21696(%r12)
  vmovdqu 0(%rsi), %ymm1
  vblendvpd %ymm0, 96(%r12), %ymm1, %ymm1
  vmovdqu %ymm1, 0(%r12)
  vmovdqu 32(%rsi), %ymm1
  vblendvpd %ymm0, 128(%r12), %ymm1, %ymm1
  vmovdqu %ymm1, 32(%r12)
  vmovq 64(%rsi), %xmm1
  vmovq 160(%r12), %xmm2
  vblendvpd %xmm0, %xmm2, %xmm1, %xmm1
  vmovq %xmm1, 64(%r12)
  xorl %eax, %eax
  vpbroadcastq 0(%r12), %ymm0
  vpsllq $63, %ymm0, %ymm0
  vmovdqu %ymm0, 21664(%r12)
  movq %rax, 192(%r12)
  vmovdqu 0(%r12), %ymm1
  vpsrlq $1, %ymm1, %ymm1
  vmovdqu 8(%r12), %ymm2
  vpsllq $63, %ymm2, %ymm2
  vpor %ymm1, %ymm2, %ymm1
  vmovdqu %ymm1, 200(%r12)
  vmovdqu 32(%r12), %ymm1
  vpsrlq $1, %ymm1, %ymm1
  vmovdqu 40(%r12), %ymm2
  vpsllq $63, %ymm2, %ymm2
  vpor %ymm1, %ymm2, %ymm1
  vmovdqu %ymm1, 232(%r12)
  vmovq 64(%r12), %xmm1
  vpsrlq $1, %xmm1, %xmm1
  vmovq Lu_constants+1456(%rip), %xmm2
  vpaddq %xmm1, %xmm2, %xmm1
  vmovq %xmm1, 264(%r12)
  leaq 255(%r12), %rax
  leaq 1152(%r12), %rcx
  movl $7, %r8d
  vmovdqu Lu_wide+37408(%rip), %ymm5
Lfastp521avx2_times_digits:
  vbroadcasti128 (%rax), %ymm0
  vpshufb Lu_wide+37440(%rip), %ymm0, %ymm0
  vpsrlvd Lu_wide+37472(%rip), %ymm0, %ymm0
  vpsrld $5, %ymm0, %ymm1
  vpand Lu_wide+37504(%rip), %ymm1, %ymm1
  vpslld $27, %ymm1, %ymm2
  vpsrad $31, %ymm2, %ymm3
  vpxor %ymm3, %ymm1, %ymm1
  vpandn Lu_wide+37536(%rip), %ymm1, %ymm1
  vpslld $24, %ymm1, %ymm3
  vpor %ymm3, %ymm1, %ymm1
  vpshufb %ymm1, %ymm5, %ymm1
  vmovdqu %ymm1, 0(%rcx)
  vpxor Lu_wide+37568(%rip), %ymm2, %ymm2
  vmovdqu %ymm2, 32(%rcx)
  vpsrld $0, %ymm0, %ymm1
  vpand Lu_wide+37504(%rip), %ymm1, %ymm1
  vpslld $27, %ymm1, %ymm2
  vpsrad $31, %ymm2, %ymm3
  vpxor %ymm3, %ymm1, %ymm1
  vpandn Lu_wide+37536(%rip), %ymm1, %ymm1
  vpslld $24, %ymm1, %ymm3
  vpor %ymm3, %ymm1, %ymm1
  vpshufb %ymm1, %ymm5, %ymm1
  vmovdqu %ymm1, 64(%rcx)
  vpxor Lu_wide+37568(%rip), %ymm2, %ymm2
  vmovdqu %ymm2, 96(%rcx)
  subq $10, %rax
  subq $-128, %rcx
  decl %r8d
  jne Lfastp521avx2_times_digits
Lfastp521avx2_times_point:
  vmovq 0(%rdx), %xmm0
  vmovq 72(%rdx), %xmm1
  vpunpcklqdq %xmm1, %xmm0, %xmm0
  vmovq 144(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 0(%r12)
  vmovq 8(%rdx), %xmm0
  vmovq 80(%rdx), %xmm1
  vpunpcklqdq %xmm1, %xmm0, %xmm0
  vmovq 152(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 32(%r12)
  vmovq 16(%rdx), %xmm0
  vmovq 88(%rdx), %xmm1
  vpunpcklqdq %xmm1, %xmm0, %xmm0
  vmovq 160(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 64(%r12)
  vmovq 24(%rdx), %xmm0
  vmovq 96(%rdx), %xmm1
  vpunpcklqdq %xmm1, %xmm0, %xmm0
  vmovq 168(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 96(%r12)
  vmovq 32(%rdx), %xmm0
  vmovq 104(%rdx), %xmm1
  vpunpcklqdq %xmm1, %xmm0, %xmm0
  vmovq 176(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 128(%r12)
  vmovq 40(%rdx), %xmm0
  vmovq 112(%rdx), %xmm1
  vpunpcklqdq %xmm1, %xmm0, %xmm0
  vmovq 184(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 160(%r12)
  vmovq 48(%rdx), %xmm0
  vmovq 120(%rdx), %xmm1
  vpunpcklqdq %xmm1, %xmm0, %xmm0
  vmovq 192(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 192(%r12)
  vmovq 56(%rdx), %xmm0
  vmovq 128(%rdx), %xmm1
  vpunpcklqdq %xmm1, %xmm0, %xmm0
  vmovq 200(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 224(%r12)
  vmovq 64(%rdx), %xmm0
  vmovq 136(%rdx), %xmm1
  vpunpcklqdq %xmm1, %xmm0, %xmm0
  vmovq 208(%rdx), %xmm1
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vmovdqu %ymm0, 256(%r12)
  vmovdqu 0(%r12), %ymm0
  vpsllq $35, %ymm0, %ymm0
  vpsrlq $35, %ymm0, %ymm0
  vmovdqu 128(%r12), %ymm10
  vpsllq $6, %ymm10, %ymm10
  vpsrlq $3, %ymm10, %ymm10
  vpblendd $170, %ymm10, %ymm0, %ymm0
  vmovdqu 0(%r12), %ymm1
  vpsllq $6, %ymm1, %ymm1
  vpsrlq $35, %ymm1, %ymm1
  vmovdqu 160(%r12), %ymm10
  vpsllq $35, %ymm10, %ymm10
  vpsrlq $3, %ymm10, %ymm10
  vpblendd $170, %ymm10, %ymm1, %ymm1
  vmovdqu 32(%r12), %ymm2
  vpsllq $35, %ymm2, %ymm2
  vpsrlq $35, %ymm2, %ymm2
  vmovdqu 160(%r12), %ymm10
  vpsllq $6, %ymm10, %ymm10
  vpsrlq $3, %ymm10, %ymm10
  vpblendd $170, %ymm10, %ymm2, %ymm2
  vmovdqu 32(%r12), %ymm3
  vpsllq $6, %ymm3, %ymm3
  vpsrlq $35, %ymm3, %ymm3
  vmovdqu 192(%r12), %ymm10
  vpsllq $35, %ymm10, %ymm10
  vpsrlq $3, %ymm10, %ymm10
  vpblendd $170, %ymm10, %ymm3, %ymm3
  vmovdqu 64(%r12), %ymm4
  vpsllq $35, %ymm4, %ymm4
  vpsrlq $35, %ymm4, %ymm4
  vmovdqu 192(%r12), %ymm10
  vpsllq $6, %ymm10, %ymm10
  vpsrlq $3, %ymm10, %ymm10
  vpblendd $170, %ymm10, %ymm4, %ymm4
  vmovdqu 64(%r12), %ymm5
  vpsllq $6, %ymm5, %ymm5
  vpsrlq $35, %ymm5, %ymm5
  vmovdqu 224(%r12), %ymm10
  vpsllq $35, %ymm10, %ymm10
  vpsrlq $3, %ymm10, %ymm10
  vpblendd $170, %ymm10, %ymm5, %ymm5
  vmovdqu 96(%r12), %ymm6
  vpsllq $35, %ymm6, %ymm6
  vpsrlq $35, %ymm6, %ymm6
  vmovdqu 224(%r12), %ymm10
  vpsllq $6, %ymm10, %ymm10
  vpsrlq $3, %ymm10, %ymm10
  vpblendd $170, %ymm10, %ymm6, %ymm6
  vmovdqu 96(%r12), %ymm7
  vpsllq $6, %ymm7, %ymm7
  vpsrlq $35, %ymm7, %ymm7
  vmovdqu 256(%r12), %ymm10
  vpsllq $35, %ymm10, %ymm10
  vpsrlq $3, %ymm10, %ymm10
  vpblendd $170, %ymm10, %ymm7, %ymm7
  vmovdqu 128(%r12), %ymm8
  vpsllq $35, %ymm8, %ymm8
  vpsrlq $35, %ymm8, %ymm8
  vmovdqu 256(%r12), %ymm10
  vpsllq $6, %ymm10, %ymm10
  vpsrlq $3, %ymm10, %ymm10
  vpblendd $170, %ymm10, %ymm8, %ymm8
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm10
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm14, %ymm1, %ymm1
  vpsrad $29, %ymm1, %ymm11
  vpand %ymm15, %ymm1, %ymm1
  vpsubd %ymm14, %ymm1, %ymm1
  vpaddd %ymm10, %ymm1, %ymm1
  vpaddd %ymm14, %ymm2, %ymm2
  vpsrad $29, %ymm2, %ymm10
  vpand %ymm15, %ymm2, %ymm2
  vpsubd %ymm14, %ymm2, %ymm2
  vpaddd %ymm11, %ymm2, %ymm2
  vpaddd %ymm14, %ymm3, %ymm3
  vpsrad $29, %ymm3, %ymm11
  vpand %ymm15, %ymm3, %ymm3
  vpsubd %ymm14, %ymm3, %ymm3
  vpaddd %ymm10, %ymm3, %ymm3
  vpaddd %ymm14, %ymm4, %ymm4
  vpsrad $29, %ymm4, %ymm10
  vpand %ymm15, %ymm4, %ymm4
  vpsubd %ymm14, %ymm4, %ymm4
  vpaddd %ymm11, %ymm4, %ymm4
  vpaddd %ymm14, %ymm5, %ymm5
  vpsrad $29, %ymm5, %ymm11
  vpand %ymm15, %ymm5, %ymm5
  vpsubd %ymm14, %ymm5, %ymm5
  vpaddd %ymm10, %ymm5, %ymm5
  vpaddd %ymm14, %ymm6, %ymm6
  vpsrad $29, %ymm6, %ymm10
  vpand %ymm15, %ymm6, %ymm6
  vpsubd %ymm14, %ymm6, %ymm6
  vpaddd %ymm11, %ymm6, %ymm6
  vpaddd %ymm14, %ymm7, %ymm7
  vpsrad $29, %ymm7, %ymm11
  vpand %ymm15, %ymm7, %ymm7
  vpsubd %ymm14, %ymm7, %ymm7
  vpaddd %ymm10, %ymm7, %ymm7
  vpaddd %ymm14, %ymm8, %ymm8
  vpsrad $29, %ymm8, %ymm10
  vpand %ymm15, %ymm8, %ymm8
  vpsubd %ymm14, %ymm8, %ymm8
  vpaddd %ymm11, %ymm8, %ymm8
  vpshufd $0xb1, %ymm10, %ymm10
  vpsllvd %ymm13, %ymm10, %ymm10
  vpaddd %ymm10, %ymm0, %ymm0
  vmovdqu %ymm0, 6656(%r12)
  vmovdqu %ymm1, 6688(%r12)
  vmovdqu %ymm2, 6720(%r12)
  vmovdqu %ymm3, 6752(%r12)
  vmovdqu %ymm4, 6784(%r12)
  vmovdqu %ymm5, 6816(%r12)
  vmovdqu %ymm6, 6848(%r12)
  vmovdqu %ymm7, 6880(%r12)
  vmovdqu %ymm8, 6912(%r12)
Lfastp521avx2_times_windows:
  leaq 6656(%r12), %rax
  call Lu_avx2lanes521loop0
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 6944(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 6656(%r12), %rax
  leaq 6944(%r12), %rcx
  call Lu_avx2lanes521loop1
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7232(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7232(%r12), %rax
  leaq 6944(%r12), %rcx
  call Lu_avx2lanes521loop2
  leaq 6944(%r12), %rsi
  leaq 7520(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 6944(%r12), %rax
  leaq 7520(%r12), %rcx
  leaq 7232(%r12), %rbx
  call Lu_avx2lanes521loop3
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7808(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7808(%r12), %rax
  leaq 7232(%r12), %rcx
  leaq 7520(%r12), %rbx
  leaq 6944(%r12), %rsi
  leaq 6656(%r12), %rdx
  leaq 8096(%r12), %rdi
  call Lu_avx2lanes521loop4
  leaq 8096(%r12), %rax
  call Lu_avx2lanes521loop5
  leaq 8096(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 6944(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 6944(%r12), %rax
  leaq 8096(%r12), %rcx
  leaq 7232(%r12), %rbx
  call Lu_avx2lanes521loop6
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7520(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 6944(%r12), %rax
  leaq 7520(%r12), %rcx
  call Lu_avx2lanes521loop7
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7232(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7232(%r12), %rax
  leaq 7520(%r12), %rcx
  leaq 6944(%r12), %rbx
  leaq 7808(%r12), %rsi
  call Lu_avx2lanes521loop8
  leaq 7808(%r12), %rax
  call Lu_avx2lanes521loop5
  leaq 7808(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 10976(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 10976(%r12), %rax
  leaq 7808(%r12), %rcx
  leaq 7520(%r12), %rbx
  call Lu_avx2lanes521loop9
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 6944(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 10976(%r12), %rax
  leaq 6944(%r12), %rcx
  call Lu_avx2lanes521loop7
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7232(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7232(%r12), %rax
  leaq 6944(%r12), %rcx
  leaq 10976(%r12), %rbx
  leaq 7520(%r12), %rsi
  call Lu_avx2lanes521loop8
  leaq 7520(%r12), %rax
  call Lu_avx2lanes521loop5
  leaq 7520(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7232(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7232(%r12), %rax
  leaq 7520(%r12), %rcx
  leaq 6944(%r12), %rbx
  call Lu_avx2lanes521loop9
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7808(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7232(%r12), %rax
  leaq 7808(%r12), %rcx
  call Lu_avx2lanes521loop7
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8096(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 8096(%r12), %rax
  leaq 7808(%r12), %rcx
  leaq 7232(%r12), %rbx
  leaq 7520(%r12), %rsi
  leaq 8384(%r12), %rdx
  call Lu_avx2lanes521loop10
  leaq 8384(%r12), %rax
  call Lu_avx2lanes521loop5
  leaq 8384(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7232(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7232(%r12), %rax
  leaq 8384(%r12), %rcx
  leaq 7808(%r12), %rbx
  call Lu_avx2lanes521loop9
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8096(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7232(%r12), %rax
  leaq 8096(%r12), %rcx
  call Lu_avx2lanes521loop7
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7808(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7808(%r12), %rax
  leaq 8096(%r12), %rcx
  leaq 7232(%r12), %rbx
  leaq 8384(%r12), %rsi
  call Lu_avx2lanes521loop8
  leaq 8384(%r12), %rax
  call Lu_avx2lanes521loop5
  leaq 8384(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7808(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7808(%r12), %rax
  leaq 8384(%r12), %rcx
  leaq 8096(%r12), %rbx
  call Lu_avx2lanes521loop9
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8672(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7808(%r12), %rax
  leaq 8672(%r12), %rcx
  call Lu_avx2lanes521loop7
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8960(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 8960(%r12), %rax
  leaq 8672(%r12), %rcx
  leaq 7808(%r12), %rbx
  leaq 8384(%r12), %rsi
  leaq 9248(%r12), %rdx
  call Lu_avx2lanes521loop10
  leaq 9248(%r12), %rax
  call Lu_avx2lanes521loop5
  leaq 9248(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7808(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7808(%r12), %rax
  leaq 9248(%r12), %rcx
  leaq 8672(%r12), %rbx
  call Lu_avx2lanes521loop9
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8960(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7808(%r12), %rax
  leaq 8960(%r12), %rcx
  call Lu_avx2lanes521loop7
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8672(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 8672(%r12), %rax
  leaq 8960(%r12), %rcx
  leaq 7808(%r12), %rbx
  leaq 9248(%r12), %rsi
  call Lu_avx2lanes521loop8
  leaq 9248(%r12), %rax
  call Lu_avx2lanes521loop5
  leaq 9248(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7808(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7808(%r12), %rax
  leaq 9248(%r12), %rcx
  leaq 8960(%r12), %rbx
  call Lu_avx2lanes521loop9
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8672(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7808(%r12), %rax
  leaq 8672(%r12), %rcx
  call Lu_avx2lanes521loop7
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8960(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 8960(%r12), %rax
  leaq 8672(%r12), %rcx
  leaq 7808(%r12), %rbx
  leaq 9248(%r12), %rsi
  call Lu_avx2lanes521loop8
  leaq 9248(%r12), %rax
  call Lu_avx2lanes521loop5
  leaq 9248(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8960(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 8960(%r12), %rax
  leaq 9248(%r12), %rcx
  leaq 8672(%r12), %rbx
  call Lu_avx2lanes521loop9
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 9536(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 8960(%r12), %rax
  leaq 9536(%r12), %rcx
  call Lu_avx2lanes521loop7
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 9824(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 9824(%r12), %rax
  leaq 9536(%r12), %rcx
  leaq 8960(%r12), %rbx
  leaq 10112(%r12), %rsi
  call Lu_avx2lanes521loop8
  leaq 10112(%r12), %rax
  leaq 10976(%r12), %rcx
  leaq 7808(%r12), %rbx
  leaq 9248(%r12), %rsi
  leaq 8960(%r12), %rdx
  call Lu_avx2lanes521loop11
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 9824(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 8384(%r12), %rax
  leaq 8096(%r12), %rcx
  leaq 6656(%r12), %rbx
  leaq 9824(%r12), %rsi
  call Lu_avx2lanes521loop12
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8960(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 9248(%r12), %rax
  leaq 8672(%r12), %rcx
  leaq 8960(%r12), %rbx
  leaq 7520(%r12), %rsi
  leaq 6944(%r12), %rdx
  leaq 8384(%r12), %rdi
  call Lu_avx2lanes521loop13
  leaq 8384(%r12), %rax
  leaq 10976(%r12), %rcx
  leaq 7808(%r12), %rbx
  leaq 8960(%r12), %rsi
  call Lu_avx2lanes521loop14
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 10400(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 8384(%r12), %rax
  leaq 10400(%r12), %rcx
  leaq 7232(%r12), %rbx
  leaq 9824(%r12), %rsi
  call Lu_avx2lanes521loop15
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7808(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 10400(%r12), %rax
  leaq 8384(%r12), %rcx
  leaq 7808(%r12), %rbx
  call Lu_avx2lanes521loop16
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7232(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7232(%r12), %rax
  leaq 7808(%r12), %rcx
  leaq 10400(%r12), %rbx
  leaq 9824(%r12), %rsi
  call Lu_avx2lanes521loop17
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8384(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7808(%r12), %rax
  leaq 6944(%r12), %rcx
  leaq 10400(%r12), %rbx
  leaq 7520(%r12), %rsi
  leaq 8384(%r12), %rdx
  call Lu_avx2lanes521loop18
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 11264(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 10112(%r12), %rax
  leaq 8672(%r12), %rcx
  leaq 10400(%r12), %rbx
  leaq 9248(%r12), %rsi
  leaq 7808(%r12), %rdx
  leaq 7232(%r12), %rdi
  call Lu_avx2lanes521loop19
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 9824(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 11264(%r12), %rax
  leaq 9824(%r12), %rcx
  leaq 8384(%r12), %rbx
  call Lu_avx2lanes521loop20
  leaq 864(%r12), %rsi
  leaq 7232(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 10400(%r12), %rax
  leaq 10112(%r12), %rcx
  leaq 8096(%r12), %rbx
  call Lu_avx2lanes521loop21
  leaq 7232(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 10688(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 8960(%r12), %rax
  leaq 10112(%r12), %rcx
  leaq 9536(%r12), %rbx
  leaq 8096(%r12), %rsi
  call Lu_avx2lanes521loop22
  leaq 7232(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 10400(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7232(%r12), %rax
  leaq 9248(%r12), %rcx
  leaq 8672(%r12), %rbx
  leaq 7520(%r12), %rsi
  leaq 6944(%r12), %rdx
  call Lu_avx2lanes521loop23
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8096(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 11264(%r12), %rax
  leaq 9824(%r12), %rcx
  leaq 8384(%r12), %rbx
  call Lu_avx2lanes521loop24
  leaq 10688(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 6944(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 11264(%r12), %rsi
  leaq 7232(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 10400(%r12), %rax
  leaq 7232(%r12), %rcx
  leaq 8096(%r12), %rbx
  leaq 7520(%r12), %rsi
  call Lu_avx2lanes521loop25
  leaq 10112(%r12), %rax
  leaq 9536(%r12), %rcx
  leaq 10400(%r12), %rbx
  leaq 7520(%r12), %rsi
  leaq 7808(%r12), %rdx
  leaq 11264(%r12), %rdi
  call Lu_avx2lanes521loop26
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7232(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7232(%r12), %rax
  leaq 9824(%r12), %rcx
  leaq 7808(%r12), %rbx
  call Lu_avx2lanes521loop27
  leaq 7808(%r12), %rsi
  leaq 8384(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 8384(%r12), %rax
  leaq 8096(%r12), %rcx
  leaq 10400(%r12), %rbx
  leaq 8672(%r12), %rsi
  call Lu_avx2lanes521loop28
  leaq 10400(%r12), %rax
  leaq 8672(%r12), %rcx
  call Lu_avx2lanes521loop29
  leaq 864(%r12), %rsi
  leaq 7808(%r12), %rdx
  leaq 8096(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 10400(%r12), %rax
  leaq 7520(%r12), %rcx
  leaq 7808(%r12), %rbx
  call Lu_avx2lanes521loop30
  leaq 10400(%r12), %rax
  leaq 8672(%r12), %rcx
  leaq 8384(%r12), %rbx
  call Lu_avx2lanes521loop31
  leaq 10400(%r12), %rax
  leaq 7520(%r12), %rcx
  leaq 8960(%r12), %rbx
  call Lu_avx2lanes521loop32
  leaq 8672(%r12), %rax
  leaq 10400(%r12), %rcx
  leaq 9248(%r12), %rbx
  call Lu_avx2lanes521loop33
  leaq 7808(%r12), %rsi
  leaq 8960(%r12), %rdx
  leaq 9536(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 8384(%r12), %rsi
  leaq 9248(%r12), %rdx
  leaq 9824(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 6944(%r12), %rax
  leaq 7232(%r12), %rcx
  leaq 10112(%r12), %rbx
  call Lu_avx2lanes521loop34
  leaq 6944(%r12), %rax
  leaq 8096(%r12), %rcx
  leaq 7232(%r12), %rbx
  call Lu_avx2lanes521loop35
  leaq 9536(%r12), %rsi
  leaq 9824(%r12), %rdx
  leaq 10688(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 10688(%r12), %rax
  leaq 10112(%r12), %rcx
  leaq 6944(%r12), %rbx
  leaq 7808(%r12), %rsi
  call Lu_avx2lanes521loop36
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 11552(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 10112(%r12), %rax
  leaq 6944(%r12), %rcx
  leaq 11552(%r12), %rbx
  leaq 8096(%r12), %rsi
  leaq 7232(%r12), %rdx
  leaq 7808(%r12), %rdi
  leaq 8384(%r12), %r8
  call Lu_avx2lanes521loop37
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 11840(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 10688(%r12), %rax
  leaq 11552(%r12), %rcx
  call Lu_avx2lanes521loop38
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7808(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 11840(%r12), %rax
  call Lu_avx2lanes521loop39
  leaq 864(%r12), %rsi
  leaq 10688(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 8096(%r12), %rax
  leaq 6944(%r12), %rcx
  leaq 7232(%r12), %rbx
  leaq 11840(%r12), %rsi
  leaq 8384(%r12), %rdx
  leaq 10688(%r12), %rdi
  call Lu_avx2lanes521loop40
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 12128(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7808(%r12), %rsi
  leaq 9824(%r12), %rdx
  leaq 8096(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7808(%r12), %rsi
  leaq 9536(%r12), %rdx
  leaq 8384(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 8960(%r12), %rsi
  leaq 8096(%r12), %rdx
  leaq 7808(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 9248(%r12), %rsi
  leaq 8384(%r12), %rdx
  leaq 8960(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 6944(%r12), %rax
  leaq 10112(%r12), %rcx
  call Lu_avx2lanes521loop41
  leaq 7808(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 9248(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 6944(%r12), %rax
  leaq 10112(%r12), %rcx
  call Lu_avx2lanes521loop42
  leaq 7808(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 9536(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 11840(%r12), %rax
  leaq 11552(%r12), %rcx
  call Lu_avx2lanes521loop43
  leaq 864(%r12), %rsi
  leaq 8096(%r12), %rdx
  leaq 7808(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 6944(%r12), %rax
  leaq 7232(%r12), %rcx
  call Lu_avx2lanes521loop44
  leaq 8960(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8096(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 6944(%r12), %rax
  leaq 7232(%r12), %rcx
  call Lu_avx2lanes521loop45
  leaq 8960(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 9824(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 12128(%r12), %rax
  leaq 11840(%r12), %rcx
  call Lu_avx2lanes521loop46
  leaq 864(%r12), %rsi
  leaq 8384(%r12), %rdx
  leaq 6944(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 10400(%r12), %rax
  leaq 8672(%r12), %rcx
  call Lu_avx2lanes521loop47
  leaq 10688(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8384(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 10688(%r12), %rsi
  leaq 7520(%r12), %rdx
  leaq 11552(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 12128(%r12), %rax
  call Lu_avx2lanes521loop48
  leaq 864(%r12), %rsi
  leaq 10112(%r12), %rdx
  leaq 12416(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 9248(%r12), %rsi
  leaq 7520(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 7520(%r12), %rax
  leaq 11552(%r12), %rcx
  leaq 8384(%r12), %rbx
  leaq 12704(%r12), %rsi
  call Lu_avx2lanes521loop49
  leaq 11552(%r12), %rax
  leaq 12704(%r12), %rcx
  call Lu_avx2lanes521loop50
  leaq 9248(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 12992(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 9536(%r12), %rsi
  leaq 7520(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 7520(%r12), %rax
  leaq 11552(%r12), %rcx
  leaq 8384(%r12), %rbx
  leaq 13280(%r12), %rsi
  call Lu_avx2lanes521loop49
  leaq 11552(%r12), %rax
  leaq 13280(%r12), %rcx
  call Lu_avx2lanes521loop50
  leaq 9536(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 13568(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7808(%r12), %rsi
  leaq 7520(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 7520(%r12), %rax
  leaq 11552(%r12), %rcx
  leaq 8384(%r12), %rbx
  leaq 13856(%r12), %rsi
  call Lu_avx2lanes521loop51
  leaq 11552(%r12), %rax
  leaq 13856(%r12), %rcx
  call Lu_avx2lanes521loop50
  leaq 7808(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 14144(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 10400(%r12), %rax
  leaq 8672(%r12), %rcx
  call Lu_avx2lanes521loop52
  leaq 10688(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 14432(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 12128(%r12), %rax
  call Lu_avx2lanes521loop48
  leaq 864(%r12), %rsi
  leaq 7232(%r12), %rdx
  leaq 7520(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 8096(%r12), %rsi
  leaq 7232(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 7232(%r12), %rax
  leaq 14432(%r12), %rcx
  leaq 8384(%r12), %rbx
  leaq 12128(%r12), %rsi
  call Lu_avx2lanes521loop53
  leaq 14432(%r12), %rax
  leaq 12128(%r12), %rcx
  call Lu_avx2lanes521loop50
  leaq 8096(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7232(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 9824(%r12), %rsi
  leaq 7808(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 7808(%r12), %rax
  leaq 14432(%r12), %rcx
  leaq 8384(%r12), %rbx
  leaq 14720(%r12), %rsi
  call Lu_avx2lanes521loop53
  leaq 14432(%r12), %rax
  leaq 14720(%r12), %rcx
  call Lu_avx2lanes521loop50
  leaq 9824(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7808(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 6944(%r12), %rsi
  leaq 8096(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 8096(%r12), %rax
  leaq 14432(%r12), %rcx
  leaq 8384(%r12), %rbx
  leaq 15008(%r12), %rsi
  call Lu_avx2lanes521loop54
  leaq 14432(%r12), %rax
  leaq 15008(%r12), %rcx
  call Lu_avx2lanes521loop50
  leaq 6944(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8096(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 11552(%r12), %rax
  leaq 12704(%r12), %rcx
  leaq 13280(%r12), %rbx
  leaq 13856(%r12), %rsi
  leaq 2048(%r12), %rdx
  call Lu_avx2lanes521loop55
  leaq 14432(%r12), %rax
  leaq 12128(%r12), %rcx
  leaq 14720(%r12), %rbx
  leaq 15008(%r12), %rsi
  leaq 3200(%r12), %rdx
  call Lu_avx2lanes521loop56
  leaq 12416(%r12), %rax
  leaq 12992(%r12), %rcx
  leaq 13568(%r12), %rbx
  leaq 14144(%r12), %rsi
  leaq 4352(%r12), %rdx
  call Lu_avx2lanes521loop57
  leaq 7520(%r12), %rax
  leaq 7232(%r12), %rcx
  leaq 7808(%r12), %rbx
  leaq 8096(%r12), %rsi
  leaq 5504(%r12), %rdx
  call Lu_avx2lanes521loop58
  leaq 1152(%r12), %rax
  leaq 6944(%r12), %rcx
  leaq 10400(%r12), %rbx
  call Lu_avx2lanes521loop59
  leaq 10400(%r12), %rsi
  leaq 6944(%r12), %rdx
  leaq 7232(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 1280(%r12), %rax
  leaq 10112(%r12), %rcx
  leaq 9824(%r12), %rbx
  call Lu_avx2lanes521loop59
  leaq 10112(%r12), %rsi
  leaq 7232(%r12), %rdx
  leaq 9536(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 9824(%r12), %rsi
  leaq 9536(%r12), %rdx
  leaq 9248(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 1408(%r12), %rax
  leaq 10688(%r12), %rcx
  leaq 15296(%r12), %rbx
  call Lu_avx2lanes521loop59
  leaq 10688(%r12), %rsi
  leaq 9248(%r12), %rdx
  leaq 8960(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 15296(%r12), %rsi
  leaq 8960(%r12), %rdx
  leaq 8672(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 1536(%r12), %rax
  leaq 15584(%r12), %rcx
  leaq 15872(%r12), %rbx
  call Lu_avx2lanes521loop59
  leaq 15584(%r12), %rsi
  leaq 8672(%r12), %rdx
  leaq 8384(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 15872(%r12), %rsi
  leaq 8384(%r12), %rdx
  leaq 8096(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 1664(%r12), %rax
  leaq 16160(%r12), %rcx
  leaq 16448(%r12), %rbx
  call Lu_avx2lanes521loop59
  leaq 16160(%r12), %rsi
  leaq 8096(%r12), %rdx
  leaq 7808(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 16448(%r12), %rsi
  leaq 7808(%r12), %rdx
  leaq 7520(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 1792(%r12), %rax
  leaq 16736(%r12), %rcx
  leaq 17024(%r12), %rbx
  call Lu_avx2lanes521loop59
  leaq 16736(%r12), %rsi
  leaq 7520(%r12), %rdx
  leaq 17312(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 17024(%r12), %rsi
  leaq 17312(%r12), %rdx
  leaq 17600(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 1920(%r12), %rax
  leaq 17888(%r12), %rcx
  leaq 18176(%r12), %rbx
  call Lu_avx2lanes521loop59
  leaq 17888(%r12), %rsi
  leaq 17600(%r12), %rdx
  leaq 18176(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 1152(%r12), %rax
  leaq 18464(%r12), %rcx
  leaq 18752(%r12), %rbx
  call Lu_avx2lanes521loop60
  leaq 1280(%r12), %rax
  leaq 19040(%r12), %rcx
  leaq 19328(%r12), %rbx
  call Lu_avx2lanes521loop60
  leaq 18176(%r12), %rax
  leaq 18752(%r12), %rcx
  leaq 6944(%r12), %rbx
  call Lu_avx2lanes521loop61
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 19616(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 18752(%r12), %rax
  leaq 19616(%r12), %rcx
  leaq 19040(%r12), %rbx
  leaq 6944(%r12), %rsi
  leaq 7232(%r12), %rdx
  call Lu_avx2lanes521loop62
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 19904(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 18176(%r12), %rax
  leaq 19616(%r12), %rcx
  call Lu_avx2lanes521loop38
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 18752(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 19904(%r12), %rax
  call Lu_avx2lanes521loop39
  leaq 864(%r12), %rsi
  leaq 18176(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 19040(%r12), %rax
  leaq 19904(%r12), %rcx
  leaq 7232(%r12), %rbx
  leaq 18176(%r12), %rsi
  call Lu_avx2lanes521loop63
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 20192(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 1920(%r12), %rax
  leaq 7232(%r12), %rcx
  leaq 6944(%r12), %rbx
  call Lu_avx2lanes521loop60
  leaq 18752(%r12), %rsi
  leaq 17600(%r12), %rdx
  leaq 19040(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7232(%r12), %rsi
  leaq 19040(%r12), %rdx
  leaq 6944(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 17888(%r12), %rsi
  leaq 18752(%r12), %rdx
  leaq 17600(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 1792(%r12), %rax
  leaq 17888(%r12), %rcx
  leaq 18752(%r12), %rbx
  call Lu_avx2lanes521loop60
  leaq 17600(%r12), %rsi
  leaq 17312(%r12), %rdx
  leaq 19040(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 18752(%r12), %rsi
  leaq 19040(%r12), %rdx
  leaq 7232(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 17024(%r12), %rsi
  leaq 17600(%r12), %rdx
  leaq 17312(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 17312(%r12), %rsi
  leaq 7520(%r12), %rdx
  leaq 17024(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 17888(%r12), %rsi
  leaq 17024(%r12), %rdx
  leaq 7520(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 16736(%r12), %rsi
  leaq 17312(%r12), %rdx
  leaq 17024(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 1664(%r12), %rax
  leaq 16736(%r12), %rcx
  leaq 17312(%r12), %rbx
  call Lu_avx2lanes521loop60
  leaq 17024(%r12), %rsi
  leaq 7808(%r12), %rdx
  leaq 17600(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 17312(%r12), %rsi
  leaq 17600(%r12), %rdx
  leaq 7808(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 16448(%r12), %rsi
  leaq 17024(%r12), %rdx
  leaq 17312(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 17312(%r12), %rsi
  leaq 8096(%r12), %rdx
  leaq 16448(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 16736(%r12), %rsi
  leaq 16448(%r12), %rdx
  leaq 8096(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 16160(%r12), %rsi
  leaq 17312(%r12), %rdx
  leaq 16448(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 1536(%r12), %rax
  leaq 16160(%r12), %rcx
  leaq 16736(%r12), %rbx
  call Lu_avx2lanes521loop60
  leaq 16448(%r12), %rsi
  leaq 8384(%r12), %rdx
  leaq 17024(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 16736(%r12), %rsi
  leaq 17024(%r12), %rdx
  leaq 8384(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 15872(%r12), %rsi
  leaq 16448(%r12), %rdx
  leaq 16736(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 16736(%r12), %rsi
  leaq 8672(%r12), %rdx
  leaq 15872(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 16160(%r12), %rsi
  leaq 15872(%r12), %rdx
  leaq 8672(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 15584(%r12), %rsi
  leaq 16736(%r12), %rdx
  leaq 15872(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 1408(%r12), %rax
  leaq 15584(%r12), %rcx
  leaq 16160(%r12), %rbx
  call Lu_avx2lanes521loop60
  leaq 15872(%r12), %rsi
  leaq 8960(%r12), %rdx
  leaq 16448(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 16160(%r12), %rsi
  leaq 16448(%r12), %rdx
  leaq 8960(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 15296(%r12), %rsi
  leaq 15872(%r12), %rdx
  leaq 16160(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 16160(%r12), %rsi
  leaq 9248(%r12), %rdx
  leaq 15296(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 15584(%r12), %rsi
  leaq 15296(%r12), %rdx
  leaq 9248(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 10688(%r12), %rsi
  leaq 16160(%r12), %rdx
  leaq 15296(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 15296(%r12), %rsi
  leaq 9536(%r12), %rdx
  leaq 10688(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 19328(%r12), %rsi
  leaq 10688(%r12), %rdx
  leaq 9536(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 9824(%r12), %rsi
  leaq 15296(%r12), %rdx
  leaq 10688(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 20192(%r12), %rax
  leaq 19904(%r12), %rcx
  call Lu_avx2lanes521loop46
  leaq 864(%r12), %rsi
  leaq 10688(%r12), %rdx
  leaq 9824(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 10112(%r12), %rsi
  leaq 10688(%r12), %rdx
  leaq 15296(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 19904(%r12), %rax
  leaq 19616(%r12), %rcx
  call Lu_avx2lanes521loop43
  leaq 864(%r12), %rsi
  leaq 15296(%r12), %rdx
  leaq 10112(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 10400(%r12), %rsi
  leaq 15296(%r12), %rdx
  leaq 10688(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 18464(%r12), %rsi
  leaq 10688(%r12), %rdx
  leaq 10400(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 18176(%r12), %rsi
  leaq 11552(%r12), %rdx
  leaq 15296(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 18176(%r12), %rsi
  leaq 14432(%r12), %rdx
  leaq 11552(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 20192(%r12), %rax
  call Lu_avx2lanes521loop48
  leaq 864(%r12), %rsi
  leaq 12416(%r12), %rdx
  leaq 10688(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 18176(%r12), %rsi
  leaq 12704(%r12), %rdx
  leaq 14432(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 18176(%r12), %rsi
  leaq 12128(%r12), %rdx
  leaq 12704(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 20192(%r12), %rax
  leaq 12992(%r12), %rcx
  leaq 12416(%r12), %rbx
  call Lu_avx2lanes521loop64
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 12128(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 18176(%r12), %rsi
  leaq 13280(%r12), %rdx
  leaq 12992(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 18176(%r12), %rsi
  leaq 14720(%r12), %rdx
  leaq 13280(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 20192(%r12), %rax
  leaq 13568(%r12), %rcx
  leaq 12416(%r12), %rbx
  call Lu_avx2lanes521loop65
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 14720(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 18176(%r12), %rsi
  leaq 13856(%r12), %rdx
  leaq 13568(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 15008(%r12), %rax
  call Lu_avx2lanes521loop66
  leaq 18176(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 13856(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 20192(%r12), %rax
  leaq 14144(%r12), %rcx
  leaq 12416(%r12), %rbx
  call Lu_avx2lanes521loop65
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 15008(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 15296(%r12), %rax
  leaq 14432(%r12), %rcx
  leaq 12992(%r12), %rbx
  leaq 13568(%r12), %rsi
  leaq 2048(%r12), %rdx
  call Lu_avx2lanes521loop55
  leaq 11552(%r12), %rax
  leaq 12704(%r12), %rcx
  leaq 13280(%r12), %rbx
  leaq 13856(%r12), %rsi
  leaq 3200(%r12), %rdx
  call Lu_avx2lanes521loop55
  leaq 10688(%r12), %rax
  leaq 12128(%r12), %rcx
  leaq 14720(%r12), %rbx
  leaq 15008(%r12), %rsi
  leaq 4352(%r12), %rdx
  call Lu_avx2lanes521loop55
  leaq 11264(%r12), %rax
  leaq 10976(%r12), %rcx
  leaq 11840(%r12), %rbx
  leaq 6656(%r12), %rsi
  call Lu_avx2lanes521loop67
  leaq 864(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 11552(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 11552(%r12), %rax
  call Lu_avx2lanes521loop68
  leaq 11552(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 6656(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 19904(%r12), %rax
  call Lu_avx2lanes521loop68
  leaq 6656(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 11264(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 19904(%r12), %rax
  leaq 6656(%r12), %rcx
  call Lu_avx2lanes521loop69
  leaq 15296(%r12), %rax
  leaq 11264(%r12), %rcx
  leaq 10976(%r12), %rbx
  call Lu_avx2lanes521loop70
  leaq 10976(%r12), %rsi
  leaq 6656(%r12), %rdx
  leaq 21024(%r12), %rdi
  call Lu_avx2lanes521words0
  leaq 6656(%r12), %rsi
  leaq 10688(%r12), %rdx
  leaq 21104(%r12), %rdi
  call Lu_avx2lanes521words1
  leaq 1152(%r12), %rax
  leaq 6656(%r12), %rcx
  leaq 10688(%r12), %rbx
  leaq 10976(%r12), %rsi
  leaq 11264(%r12), %rdx
  call Lu_avx2lanes521loop71
  leaq 1152(%r12), %rax
  leaq 11552(%r12), %rcx
  leaq 11840(%r12), %rbx
  call Lu_avx2lanes521loop72
  leaq 10400(%r12), %rsi
  leaq 12128(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 10976(%r12), %rax
  leaq 6656(%r12), %rcx
  leaq 12128(%r12), %rbx
  call Lu_avx2lanes521loop73
  leaq 10400(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 12416(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 12128(%r12), %rsi
  leaq 6656(%r12), %rdx
  leaq 12704(%r12), %rdi
  call Lu_avx2lanes521words0
  leaq 12416(%r12), %rsi
  leaq 11552(%r12), %rdx
  leaq 12784(%r12), %rdi
  call Lu_avx2lanes521words1
  leaq 10112(%r12), %rsi
  leaq 6656(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 11264(%r12), %rax
  leaq 10688(%r12), %rcx
  leaq 6656(%r12), %rbx
  call Lu_avx2lanes521loop73
  leaq 10112(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 10400(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 6656(%r12), %rsi
  leaq 10688(%r12), %rdx
  leaq 13344(%r12), %rdi
  call Lu_avx2lanes521words0
  leaq 10400(%r12), %rsi
  leaq 11840(%r12), %rdx
  leaq 13424(%r12), %rdi
  call Lu_avx2lanes521words1
  leaq 1280(%r12), %rax
  leaq 6656(%r12), %rcx
  leaq 10112(%r12), %rbx
  leaq 10400(%r12), %rsi
  leaq 10688(%r12), %rdx
  call Lu_avx2lanes521loop71
  leaq 1280(%r12), %rax
  leaq 10976(%r12), %rcx
  leaq 11264(%r12), %rbx
  call Lu_avx2lanes521loop72
  leaq 9824(%r12), %rsi
  leaq 11552(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 10400(%r12), %rax
  leaq 6656(%r12), %rcx
  leaq 11552(%r12), %rbx
  call Lu_avx2lanes521loop73
  leaq 9824(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 11840(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 11552(%r12), %rsi
  leaq 6656(%r12), %rdx
  leaq 13984(%r12), %rdi
  call Lu_avx2lanes521words0
  leaq 11840(%r12), %rsi
  leaq 10976(%r12), %rdx
  leaq 14064(%r12), %rdi
  call Lu_avx2lanes521words1
  leaq 9536(%r12), %rsi
  leaq 6656(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 10688(%r12), %rax
  leaq 10112(%r12), %rcx
  leaq 6656(%r12), %rbx
  call Lu_avx2lanes521loop73
  leaq 9536(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 9824(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 6656(%r12), %rsi
  leaq 10112(%r12), %rdx
  leaq 14624(%r12), %rdi
  call Lu_avx2lanes521words0
  leaq 9824(%r12), %rsi
  leaq 11264(%r12), %rdx
  leaq 14704(%r12), %rdi
  call Lu_avx2lanes521words1
  leaq 1408(%r12), %rax
  leaq 6656(%r12), %rcx
  leaq 9536(%r12), %rbx
  leaq 9824(%r12), %rsi
  leaq 10112(%r12), %rdx
  call Lu_avx2lanes521loop71
  leaq 1408(%r12), %rax
  leaq 10400(%r12), %rcx
  leaq 10688(%r12), %rbx
  call Lu_avx2lanes521loop72
  leaq 9248(%r12), %rsi
  leaq 10976(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 9824(%r12), %rax
  leaq 6656(%r12), %rcx
  leaq 10976(%r12), %rbx
  call Lu_avx2lanes521loop73
  leaq 9248(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 11264(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 10976(%r12), %rsi
  leaq 6656(%r12), %rdx
  leaq 15264(%r12), %rdi
  call Lu_avx2lanes521words0
  leaq 11264(%r12), %rsi
  leaq 10400(%r12), %rdx
  leaq 15344(%r12), %rdi
  call Lu_avx2lanes521words1
  leaq 8960(%r12), %rsi
  leaq 6656(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 10112(%r12), %rax
  leaq 9536(%r12), %rcx
  leaq 6656(%r12), %rbx
  call Lu_avx2lanes521loop73
  leaq 8960(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 9248(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 6656(%r12), %rsi
  leaq 9536(%r12), %rdx
  leaq 15904(%r12), %rdi
  call Lu_avx2lanes521words0
  leaq 9248(%r12), %rsi
  leaq 10688(%r12), %rdx
  leaq 15984(%r12), %rdi
  call Lu_avx2lanes521words1
  leaq 1536(%r12), %rax
  leaq 6656(%r12), %rcx
  leaq 8960(%r12), %rbx
  leaq 9248(%r12), %rsi
  leaq 9536(%r12), %rdx
  call Lu_avx2lanes521loop71
  leaq 1536(%r12), %rax
  leaq 9824(%r12), %rcx
  leaq 10112(%r12), %rbx
  call Lu_avx2lanes521loop72
  leaq 8672(%r12), %rsi
  leaq 10400(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 9248(%r12), %rax
  leaq 6656(%r12), %rcx
  leaq 10400(%r12), %rbx
  call Lu_avx2lanes521loop73
  leaq 8672(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 10688(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 10400(%r12), %rsi
  leaq 6656(%r12), %rdx
  leaq 16544(%r12), %rdi
  call Lu_avx2lanes521words0
  leaq 10688(%r12), %rsi
  leaq 9824(%r12), %rdx
  leaq 16624(%r12), %rdi
  call Lu_avx2lanes521words1
  leaq 8384(%r12), %rsi
  leaq 6656(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 9536(%r12), %rax
  leaq 8960(%r12), %rcx
  leaq 6656(%r12), %rbx
  call Lu_avx2lanes521loop73
  leaq 8384(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8672(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 6656(%r12), %rsi
  leaq 8960(%r12), %rdx
  leaq 17184(%r12), %rdi
  call Lu_avx2lanes521words0
  leaq 8672(%r12), %rsi
  leaq 10112(%r12), %rdx
  leaq 17264(%r12), %rdi
  call Lu_avx2lanes521words1
  leaq 1664(%r12), %rax
  leaq 6656(%r12), %rcx
  leaq 8384(%r12), %rbx
  leaq 8672(%r12), %rsi
  leaq 8960(%r12), %rdx
  call Lu_avx2lanes521loop71
  leaq 1664(%r12), %rax
  leaq 9248(%r12), %rcx
  leaq 9536(%r12), %rbx
  call Lu_avx2lanes521loop72
  leaq 8096(%r12), %rsi
  leaq 9824(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 8672(%r12), %rax
  leaq 6656(%r12), %rcx
  leaq 9824(%r12), %rbx
  call Lu_avx2lanes521loop73
  leaq 8096(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 10112(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 9824(%r12), %rsi
  leaq 6656(%r12), %rdx
  leaq 17824(%r12), %rdi
  call Lu_avx2lanes521words0
  leaq 10112(%r12), %rsi
  leaq 9248(%r12), %rdx
  leaq 17904(%r12), %rdi
  call Lu_avx2lanes521words1
  leaq 7808(%r12), %rsi
  leaq 6656(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 8960(%r12), %rax
  leaq 8384(%r12), %rcx
  leaq 6656(%r12), %rbx
  call Lu_avx2lanes521loop73
  leaq 7808(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8096(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 6656(%r12), %rsi
  leaq 8384(%r12), %rdx
  leaq 18464(%r12), %rdi
  call Lu_avx2lanes521words0
  leaq 8096(%r12), %rsi
  leaq 9536(%r12), %rdx
  leaq 18544(%r12), %rdi
  call Lu_avx2lanes521words1
  leaq 1792(%r12), %rax
  leaq 6656(%r12), %rcx
  leaq 7808(%r12), %rbx
  leaq 8096(%r12), %rsi
  leaq 8384(%r12), %rdx
  call Lu_avx2lanes521loop71
  leaq 1792(%r12), %rax
  leaq 8672(%r12), %rcx
  leaq 8960(%r12), %rbx
  call Lu_avx2lanes521loop72
  leaq 7520(%r12), %rsi
  leaq 9248(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 8096(%r12), %rax
  leaq 6656(%r12), %rcx
  leaq 9248(%r12), %rbx
  call Lu_avx2lanes521loop73
  leaq 7520(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 9536(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 9248(%r12), %rsi
  leaq 6656(%r12), %rdx
  leaq 19104(%r12), %rdi
  call Lu_avx2lanes521words0
  leaq 9536(%r12), %rsi
  leaq 8672(%r12), %rdx
  leaq 19184(%r12), %rdi
  call Lu_avx2lanes521words1
  leaq 7232(%r12), %rsi
  leaq 6656(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 8384(%r12), %rax
  leaq 7808(%r12), %rcx
  leaq 6656(%r12), %rbx
  call Lu_avx2lanes521loop73
  leaq 7232(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 7520(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 6656(%r12), %rsi
  leaq 7808(%r12), %rdx
  leaq 19744(%r12), %rdi
  call Lu_avx2lanes521words0
  leaq 7520(%r12), %rsi
  leaq 8960(%r12), %rdx
  leaq 19824(%r12), %rdi
  call Lu_avx2lanes521words1
  leaq 1920(%r12), %rax
  leaq 6656(%r12), %rcx
  leaq 7232(%r12), %rbx
  leaq 7520(%r12), %rsi
  leaq 7808(%r12), %rdx
  call Lu_avx2lanes521loop71
  leaq 1920(%r12), %rax
  leaq 7232(%r12), %rcx
  leaq 7808(%r12), %rbx
  call Lu_avx2lanes521loop72
  leaq 6944(%r12), %rsi
  leaq 7808(%r12), %rdi
  call Lu_avx2lanes521sqr
  leaq 7520(%r12), %rax
  leaq 6656(%r12), %rcx
  leaq 7808(%r12), %rbx
  call Lu_avx2lanes521loop73
  leaq 6944(%r12), %rsi
  leaq 0(%r12), %rdx
  leaq 8096(%r12), %rdi
  call Lu_avx2lanes521mul
  leaq 7808(%r12), %rsi
  leaq 6656(%r12), %rdx
  leaq 20384(%r12), %rdi
  call Lu_avx2lanes521words0
  leaq 8096(%r12), %rsi
  leaq 7232(%r12), %rdx
  leaq 20464(%r12), %rdi
  call Lu_avx2lanes521words1
Lfastp521avx2_times_chain:
  movq %r12, %rdi
  leaq 12704(%r12), %r12
  movl $57, %r14d
  movl $536870911, %r15d
  call Lu_avx2chain521clear
  call Lu_avx2chain521start
Lfastp521avx2_times_window:
  movl $1081, %r14d
  jmp Lfastp521avx2_times_twice
  .p2align 6, 0xcc
Lfastp521avx2_times_twice:
  leaq Lu_wide+37600(%rip), %r13
  call Lu_avx2chain521head
  leaq 3456(%rdi), %rsi
  leaq 3712(%rdi), %rbx
  vpaddq 1440(%rdi), %ymm1, %ymm1
  vpsrlq $29, %ymm1, %ymm2
  vpaddq %ymm5, %ymm2, %ymm2
  vmovdqu -28(%rsi), %ymm6
  vpsrlq $29, %ymm2, %ymm2
  vpaddq %ymm3, %ymm2, %ymm2
  shrq $6, %rax
  addq 1472(%rdi), %rax
  shrxq %r14, %rax, %r8
  vpaddd -32(%rsi), %ymm6, %ymm3
  bzhiq %r14, %rax, %r9
  vextracti128 $1, %ymm2, %xmm7
  vpsrldq $8, %xmm7, %xmm7
  leaq (%r8,%rcx,2), %r10
  vmovq %r10, %xmm8
  vinserti128 $1, %xmm2, %ymm8, %ymm8
  vpaddq 1408(%rdi), %ymm0, %ymm0
  vpsllq $29, %ymm4, %ymm9
  vpsllq $29, %ymm5, %ymm5
  vpaddq %ymm5, %ymm1, %ymm1
  vmovq %xmm7, %r11
  bzhiq %r14, %r11, %rcx
  leaq (%r9,%rcx,1), %r8
  andnq %r8, %r15, %r10
  leaq (,%r8,8), %r9
  vpand Lu_wide+36768(%rip), %ymm1, %ymm1
  vshufpd $4, %ymm2, %ymm8, %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vpsrlq $57, %ymm7, %ymm2
  vpsrlq $29, %ymm0, %ymm5
  vpaddq %ymm4, %ymm5, %ymm4
  vpsrlq $29, %ymm4, %ymm4
  vpaddq %ymm9, %ymm0, %ymm0
  vpaddq Lu_wide+37728(%rip), %ymm1, %ymm1
  vpaddq %ymm4, %ymm1, %ymm1
  vpand Lu_wide+36768(%rip), %ymm0, %ymm0
  vpaddq %ymm2, %ymm0, %ymm0
  vpunpcklqdq %ymm1, %ymm0, %ymm2
  vpunpckhqdq %ymm1, %ymm0, %ymm0
  vperm2i128 $49, %ymm0, %ymm2, %ymm1
  vpsllq $3, %ymm1, %ymm4
  vpsubq 224(%rdi), %ymm4, %ymm5
  vinserti128 $1, %xmm0, %ymm2, %ymm0
  vpbroadcastd -124(%rbx), %ymm2
  vpmuludq %ymm6, %ymm2, %ymm6
  vpand Lu_wide+36800(%rip), %ymm1, %ymm1
  vpand Lu_wide+36800(%rip), %ymm0, %ymm7
  vpsllq $3, %ymm0, %ymm0
  vpsubq 2976(%rdi), %ymm0, %ymm8
  vpblendd $170, %ymm4, %ymm1, %ymm1
  leaq (%r8,%r10,8), %r11
  subq %r10, %r11
  leaq (%r11,%r11,1), %rcx
  movq %r8, %r10
  movq %r11, 640(%rdi)
  subq 3008(%rdi), %r10
  vpsrld $3, %ymm5, %ymm9
  vpsrld $3, %ymm8, %ymm10
  vpbroadcastq -32(%rbx), %ymm11
  vpbroadcastq -96(%rbx), %ymm12
  vpsubq 3040(%rdi), %ymm4, %ymm13
  movq %r9, 648(%rdi)
  vpmuludq -96(%rsi), %ymm11, %ymm14
  movq %rcx, 568(%rdi)
  andnq %r10, %r15, %rcx
  leaq (%r10,%rcx,8), %r11
  subq %rcx, %r11
  vmovdqu %ymm0, 672(%rdi)
  vmovdqu %ymm8, 2464(%rdi)
  movq 48(,%rsi,1), %rdx
  vmovdqu %ymm5, 10720(%rdi)
  vpmuludq -96(%rsi), %ymm12, %ymm15
  leaq (%r11,%r11,1), %r9
  vpblendd $170, %ymm5, %ymm9, %ymm5
  leaq (,%r10,8), %rcx
  movq %rcx, 2440(%rdi)
  vpblendd $170, %ymm0, %ymm7, %ymm7
  movq %r9, 2360(%rdi)
  vmovdqu %ymm7, 576(%rdi)
  subq 192(%rdi), %r8
  leaq (,%r8,8), %rcx
  vpbroadcastd -60(%rbx), %ymm7
  movq %r11, 2432(%rdi)
  andnq %r8, %r15, %r9
  vpblendd $170, %ymm8, %ymm10, %ymm8
  vmovdqu %ymm13, 2528(%rdi)
  vmovdqu %ymm8, 2368(%rdi)
  vpaddd %ymm12, %ymm2, %ymm8
  leaq (%r8,%r9,8), %r11
  subq %r9, %r11
  leaq (%r11,%r11,1), %r10
  vpmuludq %ymm3, %ymm8, %ymm3
  vpmuludq -32(%rsi), %ymm12, %ymm9
  vpaddd %ymm1, %ymm1, %ymm10
  vmovdqu -92(%rsi), %ymm12
  vmovdqu %ymm1, 608(%rdi)
  vmovdqu -36(%rsi), %ymm1
  vmovdqu %ymm4, 736(%rdi)
  vpaddd %ymm11, %ymm7, %ymm4
  vmovdqu %ymm5, 10592(%rdi)
  vpaddq %ymm14, %ymm9, %ymm9
  vpmuludq %ymm12, %ymm2, %ymm2
  vpmuludq %ymm12, %ymm7, %ymm14
  vpmuludq %ymm1, %ymm7, %ymm7
  vpaddq %ymm7, %ymm2, %ymm2
  vpsrld $3, %ymm13, %ymm7
  vmovdqu %ymm10, 536(%rdi)
  movq %r10, 10552(%rdi)
  mulxq -128(%rbx), %r9, %r10
  vpmuludq -40(%rsi), %ymm11, %ymm10
  vpaddd %ymm5, %ymm5, %ymm5
  vpaddd -96(%rsi), %ymm12, %ymm11
  vpmuludq %ymm11, %ymm8, %ymm8
  vmovdqu %ymm5, 10520(%rdi)
  vpmuludq %ymm11, %ymm4, %ymm5
  vpbroadcastq -88(%rbx), %ymm11
  vpblendd $170, %ymm13, %ymm7, %ymm7
  vpaddq %ymm10, %ymm15, %ymm10
  vpsubq 160(%rdi), %ymm0, %ymm0
  vpaddq %ymm5, %ymm3, %ymm3
  movq 120(,%rsi,1), %rdx
  vpaddd -40(%rsi), %ymm1, %ymm5
  vpmuludq -104(%rsi), %ymm11, %ymm12
  vpmuludq %ymm5, %ymm4, %ymm4
  vmovdqu -100(%rsi), %ymm13
  vmovdqu %ymm0, 10656(%rdi)
  vmovdqu %ymm7, 2400(%rdi)
  vpmuludq -40(%rsi), %ymm11, %ymm15
  vpaddq %ymm14, %ymm6, %ymm6
  vpaddq %ymm12, %ymm10, %ymm10
  vpaddd %ymm7, %ymm7, %ymm7
  vpbroadcastd -116(%rbx), %ymm12
  vpaddq %ymm4, %ymm8, %ymm4
  movq %r11, 10624(%rdi)
  vpaddd -104(%rsi), %ymm13, %ymm8
  vmovdqu %ymm7, 2328(%rdi)
  vpbroadcastd -52(%rbx), %ymm7
  movq %rcx, 10632(%rdi)
  vpaddd %ymm11, %ymm12, %ymm11
  vpmuludq %ymm5, %ymm11, %ymm5
  vpmuludq %ymm8, %ymm11, %ymm11
  vpaddq %ymm11, %ymm4, %ymm4
  vpmuludq %ymm13, %ymm12, %ymm11
  vpmuludq %ymm1, %ymm12, %ymm1
  vpaddq %ymm11, %ymm2, %ymm2
  mulxq -64(%rbx), %r11, %r8
  movq 88(,%rsi,1), %rdx
  vpaddq %ymm1, %ymm6, %ymm1
  addq %r11, %r9
  mulxq -120(%rbx), %rcx, %r11
  movq 112(,%rsi,1), %rdx
  adcq %r8, %r10
  addq %rcx, %r9
  vpsrld $3, %ymm0, %ymm6
  vpmuludq %ymm13, %ymm7, %ymm11
  vpblendd $170, %ymm0, %ymm6, %ymm0
  vmovdqu %ymm0, 10560(%rdi)
  vpbroadcastd -108(%rbx), %ymm0
  mulxq -56(%rbx), %r8, %rcx
  vpbroadcastq -80(%rbx), %ymm6
  vpaddq %ymm11, %ymm1, %ymm1
  vpbroadcastq -24(%rbx), %ymm11
  vpaddd %ymm11, %ymm7, %ymm12
  vpmuludq %ymm8, %ymm12, %ymm8
  vmovdqu -44(%rsi), %ymm13
  vpaddq %ymm5, %ymm3, %ymm3
  vpmuludq -48(%rsi), %ymm11, %ymm5
  vpaddq %ymm5, %ymm10, %ymm5
  vpmuludq %ymm13, %ymm0, %ymm10
  vpmuludq -48(%rsi), %ymm6, %ymm14
  vpaddq %ymm15, %ymm9, %ymm9
  vpmuludq -112(%rsi), %ymm6, %ymm15
  vpmuludq -104(%rsi), %ymm11, %ymm11
  vpaddq %ymm11, %ymm9, %ymm9
  vpmuludq %ymm13, %ymm7, %ymm7
  vpaddd %ymm6, %ymm0, %ymm6
  adcq %r11, %r10
  vpaddq %ymm10, %ymm1, %ymm1
  movq 80(,%rsi,1), %rdx
  addq %r8, %r9
  vpaddd -48(%rsi), %ymm13, %ymm10
  mulxq -112(%rbx), %r11, %r8
  movq 104(,%rsi,1), %rdx
  adcq %rcx, %r10
  addq %r11, %r9
  mulxq -48(%rbx), %rcx, %r11
  vmovdqu -108(%rsi), %ymm11
  vpaddd -112(%rsi), %ymm11, %ymm13
  vpaddq %ymm7, %ymm2, %ymm2
  vpmuludq %ymm10, %ymm12, %ymm7
  vpmuludq %ymm13, %ymm6, %ymm12
  vpaddq %ymm7, %ymm4, %ymm4
  vpbroadcastq -16(%rbx), %ymm7
  vpaddq %ymm15, %ymm5, %ymm5
  vpaddq %ymm14, %ymm9, %ymm9
  vpmuludq %ymm10, %ymm6, %ymm6
  vpaddq %ymm12, %ymm4, %ymm4
  vpmuludq %ymm11, %ymm0, %ymm0
  vpaddq %ymm8, %ymm3, %ymm3
  vpmuludq -112(%rsi), %ymm7, %ymm8
  vpmuludq -56(%rsi), %ymm7, %ymm10
  vpaddq %ymm8, %ymm9, %ymm8
  vmovdqu -116(%rsi), %ymm9
  vpaddq %ymm10, %ymm5, %ymm5
  vpbroadcastd -44(%rbx), %ymm10
  vpbroadcastd -100(%rbx), %ymm12
  vpaddd %ymm7, %ymm10, %ymm7
  vpaddq %ymm6, %ymm3, %ymm3
  vpmuludq %ymm13, %ymm7, %ymm6
  vpmuludq %ymm11, %ymm10, %ymm11
  vpaddd -120(%rsi), %ymm9, %ymm13
  vpbroadcastq -72(%rbx), %ymm14
  vpaddq %ymm0, %ymm2, %ymm0
  vpmuludq -56(%rsi), %ymm14, %ymm2
  vmovdqu -52(%rsi), %ymm15
  vpaddq %ymm11, %ymm1, %ymm1
  movq 72(,%rsi,1), %rdx
  vpmuludq %ymm9, %ymm12, %ymm11
  vpaddq %ymm2, %ymm8, %ymm2
  vpaddd %ymm14, %ymm12, %ymm8
  adcq %r8, %r10
  vpmuludq %ymm15, %ymm12, %ymm12
  addq %rcx, %r9
  adcq %r11, %r10
  vpaddq %ymm6, %ymm3, %ymm3
  mulxq -104(%rbx), %r8, %rcx
  vpaddd -56(%rsi), %ymm15, %ymm6
  vpmuludq %ymm6, %ymm7, %ymm7
  addq %r8, %r9
  movq 96(,%rsi,1), %rdx
  mulxq -40(%rbx), %r11, %r8
  movq 64(,%rsi,1), %rdx
  adcq %rcx, %r10
  addq %r11, %r9
  mulxq 40(%rbx), %rcx, %r11
  adcq %r8, %r10
  addq %rcx, %r9
  vpmuludq %ymm6, %ymm8, %ymm6
  vpmuludq -120(%rsi), %ymm14, %ymm14
  adcq %r11, %r10
  addq %r9, %r9
  vpaddq %ymm6, %ymm3, %ymm3
  vpaddq %ymm14, %ymm5, %ymm5
  vpaddq %ymm7, %ymm4, %ymm4
  vpbroadcastq -8(%rbx), %ymm6
  adcq %r10, %r10
  vpmuludq %ymm15, %ymm10, %ymm7
  vpmuludq %ymm13, %ymm8, %ymm8
  vpaddq %ymm12, %ymm1, %ymm1
  shrq $7, %r9
  vpbroadcastd -36(%rbx), %ymm10
  vpaddq %ymm8, %ymm4, %ymm4
  vpaddq %ymm7, %ymm0, %ymm0
  vpaddq %ymm11, %ymm0, %ymm0
  vpaddd %ymm6, %ymm10, %ymm7
  vpbroadcastd 44(%rbx), %ymm8
  vmovdqu -60(%rsi), %ymm11
  vpbroadcastd 36(%rbx), %ymm12
  vpmuludq %ymm13, %ymm7, %ymm13
  vpaddd -64(%rsi), %ymm11, %ymm14
  vpaddq %ymm13, %ymm3, %ymm3
  vpaddd %ymm12, %ymm8, %ymm13
  vpmuludq %ymm9, %ymm10, %ymm9
  vpaddq %ymm9, %ymm1, %ymm1
  vpmuludq %ymm14, %ymm13, %ymm9
  vpaddq %ymm9, %ymm3, %ymm3
  vpmuludq -120(%rsi), %ymm6, %ymm9
  vpaddq %ymm9, %ymm2, %ymm2
  vpmuludq %ymm11, %ymm8, %ymm9
  vpaddq %ymm9, %ymm1, %ymm1
  vpmuludq %ymm11, %ymm10, %ymm9
  vmovdqu -124(%rsi), %ymm10
  vpmuludq %ymm10, %ymm8, %ymm8
  vpmuludq %ymm14, %ymm7, %ymm7
  vpsubq %ymm1, %ymm3, %ymm3
  vpmuludq -128(%rsi), %ymm12, %ymm11
  vpmuludq -64(%rsi), %ymm6, %ymm6
  vmovq %r10, %xmm14
  vpaddq %ymm9, %ymm0, %ymm0
  vpaddq %ymm8, %ymm0, %ymm0
  vpaddq %ymm6, %ymm5, %ymm5
  vpmuludq -64(%rsi), %ymm12, %ymm6
  vpaddq %ymm6, %ymm2, %ymm2
  vpaddq %ymm2, %ymm0, %ymm6
  vpsrlq $29, %ymm6, %ymm8
  vpaddq %ymm11, %ymm5, %ymm5
  vpsubq %ymm2, %ymm3, %ymm2
  vpaddq %ymm2, %ymm8, %ymm3
  vpsrlq $29, %ymm3, %ymm3
  vpaddq %ymm1, %ymm3, %ymm1
  vpermq $147, %ymm1, %ymm1
  vpsrlvq Lu_wide+36736(%rip), %ymm1, %ymm3
  vpaddq %ymm14, %ymm5, %ymm8
  vpaddq %ymm7, %ymm4, %ymm4
  vmovq %xmm1, %r8
  bzhiq %r14, %r8, %rcx
  vpsllq $29, %ymm2, %ymm1
  vpaddq %ymm1, %ymm6, %ymm1
  vpaddd -128(%rsi), %ymm10, %ymm2
  vpmuludq %ymm2, %ymm13, %ymm2
  vpaddq %ymm2, %ymm4, %ymm2
  vpand Lu_wide+36768(%rip), %ymm1, %ymm1
  vpaddq %ymm3, %ymm8, %ymm3
  leaq (%r9,%rcx,1), %r11
  shlq $4, %r11
  rorxl $3, %r11d, %r10d
  vpsrlq $29, %ymm3, %ymm4
  vpsubq %ymm0, %ymm2, %ymm0
  vpsubq %ymm5, %ymm0, %ymm0
  vpsllq $29, %ymm0, %ymm2
  vpaddq %ymm2, %ymm3, %ymm2
  vpand Lu_wide+36768(%rip), %ymm2, %ymm2
  vpsllq $4, %ymm2, %ymm2
  vpaddq %ymm0, %ymm4, %ymm0
  vpsrlq $29, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vpsllq $4, %ymm0, %ymm0
  vmovdqu %ymm0, -64(%rbx)
  movq %r11, 40(%rbx)
  vmovdqu %ymm2, -128(%rbx)
  vpsrld $3, %ymm2, %ymm1
  movl %r10d, 36(%rbx)
  vmovdqu %ymm1, -96(%rbx)
  vpsrld $3, %ymm0, %ymm0
  vmovdqu %ymm0, -32(%rbx)
  leaq 768(%rdi), %rbp
  call Lu_avx2chain521half
  subq $256, %r14
  jb Lfastp521avx2_times_tenth
  leaq Lu_wide+37760(%rip), %r13
  call Lu_avx2chain521head
  leaq 10624(%rdi), %rsi
  leaq 128(%rdi), %rbx
  vmovdqu -84(%rsi), %ymm2
  vpsllq $29, %ymm5, %ymm6
  vpaddq 1408(%rdi), %ymm0, %ymm0
  shrq $6, %rax
  addq 1472(%rdi), %rax
  vmovdqu -92(%rsi), %ymm7
  vpaddq 1440(%rdi), %ymm1, %ymm1
  vpsrlq $29, %ymm1, %ymm8
  bzhiq %r14, %rax, %r9
  vpaddq %ymm5, %ymm8, %ymm5
  shrxq %r14, %rax, %r8
  leaq (%r8,%rcx,2), %r10
  vmovq %r10, %xmm8
  vpsrlq $29, %ymm5, %ymm5
  vpaddq %ymm3, %ymm5, %ymm3
  vpaddq %ymm6, %ymm1, %ymm1
  vmovdqu -88(%rsi), %ymm5
  vpsllq $29, %ymm4, %ymm6
  vpand Lu_wide+36768(%rip), %ymm1, %ymm1
  vpaddq Lu_wide+37888(%rip), %ymm1, %ymm1
  vmovdqu -76(%rsi), %ymm9
  vinserti128 $1, %xmm3, %ymm8, %ymm8
  vshufpd $4, %ymm3, %ymm8, %ymm8
  vpaddq %ymm8, %ymm0, %ymm0
  vpaddq %ymm6, %ymm0, %ymm6
  vpsrlq $29, %ymm0, %ymm0
  vpand Lu_wide+36768(%rip), %ymm6, %ymm6
  vmovdqu -28(%rsi), %ymm8
  vextracti128 $1, %ymm3, %xmm3
  vpsrldq $8, %xmm3, %xmm3
  vpsrlq $57, %ymm3, %ymm10
  vpaddq %ymm4, %ymm0, %ymm0
  vpaddq %ymm10, %ymm6, %ymm4
  vpsrlq $29, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vpunpckhqdq %ymm0, %ymm4, %ymm1
  vmovq %xmm3, %r11
  vpunpcklqdq %ymm0, %ymm4, %ymm0
  vperm2i128 $49, %ymm1, %ymm0, %ymm3
  bzhiq %r14, %r11, %rcx
  leaq (%r9,%rcx,1), %r8
  vmovdqu -96(%rsi), %ymm4
  vpmuldq %ymm7, %ymm8, %ymm6
  leaq (,%r8,8), %r9
  vpsubd %ymm7, %ymm4, %ymm7
  vmovdqu -32(%rsi), %ymm10
  vpsubd %ymm8, %ymm10, %ymm11
  andnq %r8, %r15, %r10
  leaq (%r8,%r10,8), %r11
  subq %r10, %r11
  leaq (%r11,%r11,1), %rcx
  vpmuldq %ymm2, %ymm8, %ymm8
  vpmuldq %ymm4, %ymm10, %ymm4
  vinserti128 $1, %xmm1, %ymm0, %ymm0
  vpsllq $3, %ymm0, %ymm1
  vmovdqu -80(%rsi), %ymm12
  vpand Lu_wide+36800(%rip), %ymm0, %ymm0
  vpsubq 2976(%rdi), %ymm1, %ymm13
  vpand Lu_wide+36800(%rip), %ymm3, %ymm14
  vpblendd $170, %ymm1, %ymm0, %ymm0
  vpsrld $3, %ymm13, %ymm15
  vpsllq $3, %ymm3, %ymm3
  vmovdqu %ymm13, 2464(%rdi)
  vpblendd $170, %ymm3, %ymm14, %ymm14
  vmovdqu %ymm0, -64(%rbx)
  movq %r8, %r10
  subq 3008(%rdi), %r10
  movq %r11, 0(%rbx)
  vpaddd %ymm14, %ymm14, %ymm0
  vmovdqu %ymm3, 96(%rbx)
  movq %rcx, -72(%rbx)
  vpsubq 3040(%rdi), %ymm3, %ymm3
  vmovdqu %ymm0, -104(%rbx)
  vmovdqu %ymm14, -32(%rbx)
  andnq %r10, %r15, %rcx
  movq %r8, 64(%rbx)
  vmovdqu %ymm3, 2528(%rdi)
  movq 32(,%rsi,1), %rax
  movq %r9, 8(%rbx)
  leaq (%r10,%rcx,8), %r11
  subq %rcx, %r11
  leaq (%r11,%r11,1), %r9
  vmovdqu -40(%rsi), %ymm0
  imulq 8(%rsi)
  movq %r9, 2360(%rdi)
  vpmuldq %ymm5, %ymm10, %ymm10
  movq %r11, 2432(%rdi)
  vpsrld $3, %ymm3, %ymm14
  vpblendd $170, %ymm13, %ymm15, %ymm13
  vpblendd $170, %ymm3, %ymm14, %ymm3
  vmovdqu -36(%rsi), %ymm14
  vpmuldq %ymm2, %ymm14, %ymm15
  vpsubd %ymm2, %ymm5, %ymm2
  vmovdqu %ymm13, 2368(%rdi)
  vpmuldq %ymm9, %ymm14, %ymm13
  movq %rax, %r9
  vmovdqu %ymm3, 2400(%rdi)
  movq %rdx, %r11
  movq 40(,%rsi,1), %rax
  imulq 120(%rsi)
  vmovdqu %ymm1, 32(%rbx)
  vpmuldq %ymm7, %ymm11, %ymm1
  vpaddq %ymm15, %ymm6, %ymm6
  vmovdqu -64(%rsi), %ymm7
  vpsubd %ymm14, %ymm0, %ymm14
  vpmuldq %ymm5, %ymm0, %ymm5
  vpaddq %ymm13, %ymm8, %ymm8
  vpaddd %ymm3, %ymm3, %ymm3
  vmovdqu %ymm3, 2328(%rdi)
  vmovdqu -48(%rsi), %ymm3
  vpaddq %ymm5, %ymm4, %ymm4
  vmovdqu -44(%rsi), %ymm5
  vpmuldq %ymm2, %ymm14, %ymm13
  vpaddq %ymm13, %ymm1, %ymm1
  vmovdqu -68(%rsi), %ymm13
  vpmuldq %ymm13, %ymm5, %ymm15
  vpaddq %ymm15, %ymm8, %ymm8
  vpsubd %ymm5, %ymm3, %ymm15
  vpmuldq %ymm9, %ymm5, %ymm5
  vpaddq %ymm5, %ymm6, %ymm5
  vpsubd %ymm9, %ymm12, %ymm6
  vpmuldq %ymm12, %ymm0, %ymm0
  addq %rax, %r9
  vpmuldq %ymm12, %ymm3, %ymm9
  vmovdqu -72(%rsi), %ymm12
  leaq (,%r10,8), %rcx
  vpaddq %ymm9, %ymm4, %ymm4
  vpmuldq %ymm2, %ymm11, %ymm2
  vpmuldq %ymm6, %ymm14, %ymm9
  movq %rcx, 2440(%rdi)
  movq 48(,%rsi,1), %rax
  vpmuldq %ymm6, %ymm15, %ymm6
  vpsubd %ymm13, %ymm12, %ymm11
  vmovdqu -56(%rsi), %ymm14
  vpaddq %ymm9, %ymm2, %ymm2
  vpmuldq %ymm11, %ymm15, %ymm9
  vpaddq %ymm0, %ymm10, %ymm0
  vpmuldq %ymm12, %ymm3, %ymm3
  vpmuldq %ymm7, %ymm14, %ymm10
  vpaddq %ymm9, %ymm2, %ymm2
  vmovdqu -60(%rsi), %ymm9
  vpsubd %ymm9, %ymm7, %ymm15
  vpaddq %ymm3, %ymm0, %ymm0
  vpmuldq %ymm12, %ymm14, %ymm3
  vpaddq %ymm3, %ymm4, %ymm3
  vmovdqu -24(%rsi), %ymm4
  vpaddq %ymm10, %ymm0, %ymm0
  vmovdqu -52(%rsi), %ymm10
  vpmuldq %ymm13, %ymm10, %ymm12
  vpsubd %ymm10, %ymm14, %ymm13
  vpmuldq -92(%rsi), %ymm4, %ymm14
  vpmuldq %ymm9, %ymm10, %ymm10
  vpmuldq %ymm15, %ymm13, %ymm15
  vpaddq %ymm15, %ymm2, %ymm2
  vpmuldq %ymm11, %ymm13, %ymm11
  vpaddq %ymm6, %ymm1, %ymm1
  vpaddq %ymm10, %ymm8, %ymm6
  vpaddq %ymm0, %ymm6, %ymm8
  vpsubq %ymm2, %ymm8, %ymm2
  adcq %rdx, %r11
  imulq 112(%rsi)
  vmovdqu Lu_wide+36896(%rip), %ymm8
  vpaddq %ymm2, %ymm14, %ymm2
  vpsubq %ymm2, %ymm8, %ymm2
  addq %rax, %r9
  vpmuldq %ymm9, %ymm9, %ymm10
  vmovdqu -20(%rsi), %ymm13
  vmovdqu 992(%rdi), %ymm14
  adcq %rdx, %r11
  movq 944(,%rdi,1), %r10
  vpaddq %ymm11, %ymm1, %ymm1
  vpaddq 480(%rdi), %ymm14, %ymm11
  vpsrlq $3, %ymm11, %ymm11
  vpaddq Lu_wide+37312(%rip), %ymm11, %ymm11
  vpaddq %ymm12, %ymm5, %ymm5
  movq 56(,%rsi,1), %rax
  vpmuldq %ymm4, %ymm4, %ymm4
  vpaddq %ymm0, %ymm4, %ymm0
  vpaddq %ymm0, %ymm5, %ymm0
  imulq 104(%rsi)
  vmovdqu 960(%rdi), %ymm4
  vpmuldq %ymm13, %ymm13, %ymm12
  vpmuldq %ymm7, %ymm7, %ymm13
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq %ymm0, %ymm10, %ymm0
  vpsubq %ymm0, %ymm11, %ymm0
  vpaddq %ymm6, %ymm12, %ymm6
  vpaddq 448(%rdi), %ymm4, %ymm4
  vpsllq $30, %ymm2, %ymm10
  vpsrlq $30, %ymm0, %ymm11
  vpsrlq $3, %ymm4, %ymm4
  vpaddq Lu_wide+37280(%rip), %ymm4, %ymm4
  vpaddq %ymm3, %ymm3, %ymm12
  vpaddq %ymm6, %ymm6, %ymm6
  vpsubq %ymm6, %ymm8, %ymm6
  vpaddq %ymm2, %ymm11, %ymm2
  vpsrlq $28, %ymm2, %ymm2
  addq %rax, %r9
  vpaddq %ymm12, %ymm13, %ymm11
  vpsubq %ymm11, %ymm4, %ymm4
  vpaddq %ymm6, %ymm2, %ymm2
  vpaddq %ymm3, %ymm5, %ymm3
  vpsubq %ymm1, %ymm3, %ymm1
  adcq %rdx, %r11
  addq %r9, %r9
  adcq %r11, %r11
  movq 96(,%rsi,1), %rax
  imulq %rax
  addq %rax, %r9
  vpermq $147, %ymm2, %ymm2
  vpmuldq %ymm9, %ymm7, %ymm3
  vpaddq %ymm1, %ymm3, %ymm1
  vpsubq %ymm1, %ymm8, %ymm1
  vpsllq $30, %ymm1, %ymm3
  adcq %rdx, %r11
  shrq $6, %r9
  addq 432(%rdi), %r10
  shrq $3, %r10
  addq Lu_constants+1400(%rip), %r10
  subq %r9, %r10
  shrxq %r14, %r10, %r8
  subq %r11, %r8
  subq %r11, %r8
  vmovq %xmm2, %r9
  bzhiq %r14, %r10, %rcx
  bzhiq %r14, %r9, %r10
  leaq (%rcx,%r10,1), %r11
  vpsrlvq Lu_wide+36736(%rip), %ymm2, %ymm2
  vmovq %r8, %xmm5
  vpaddq %ymm5, %ymm4, %ymm4
  vpaddq %ymm2, %ymm4, %ymm2
  vpaddq %ymm10, %ymm0, %ymm0
  vpsrlq $30, %ymm2, %ymm4
  leaq (,%r11,8), %r8
  vpaddq %ymm1, %ymm4, %ymm1
  vpaddq %ymm3, %ymm2, %ymm2
  andnq %r11, %r15, %r9
  vpand Lu_wide+36768(%rip), %ymm0, %ymm0
  vpsrlq $28, %ymm1, %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  leaq (%r11,%r9,8), %r10
  subq %r9, %r10
  leaq (%r10,%r10,1), %rcx
  vpsllq $3, %ymm0, %ymm1
  movq %rcx, 3416(%rdi)
  movq %r8, 3504(%rdi)
  vpand Lu_wide+36768(%rip), %ymm2, %ymm2
  vpand Lu_wide+36800(%rip), %ymm2, %ymm3
  vpsllq $3, %ymm2, %ymm2
  vpblendd $170, %ymm2, %ymm3, %ymm3
  vpaddd %ymm3, %ymm3, %ymm4
  vmovdqu %ymm4, 3384(%rdi)
  vmovdqu %ymm3, 3360(%rdi)
  vmovdqu %ymm2, 3520(%rdi)
  vmovdqu %ymm1, 3552(%rdi)
  vpand Lu_wide+36800(%rip), %ymm0, %ymm0
  vpblendd $170, %ymm1, %ymm0, %ymm0
  vpaddd %ymm0, %ymm0, %ymm1
  vmovdqu %ymm1, 3328(%rdi)
  vmovdqu %ymm0, 3424(%rdi)
  leaq 256(%rdi), %rbp
  call Lu_avx2chain521half
  jmp Lfastp521avx2_times_twice
Lfastp521avx2_times_tenth:
  leaq 10624(%rdi), %rsi
  call Lu_avx2chain521sqr
  vmovdqu 960(%rdi), %ymm2
  vpaddq 448(%rdi), %ymm2, %ymm6
  vmovdqu 992(%rdi), %ymm7
  vpaddq 480(%rdi), %ymm7, %ymm8
  movq 944(,%rdi,1), %rbx
  addq 432(%rdi), %rbx
  vpsrlq $3, %ymm6, %ymm9
  vpsrlq $3, %ymm8, %ymm10
  shrq $3, %rbx
  vpaddq Lu_wide+37280(%rip), %ymm9, %ymm11
  vpaddq Lu_wide+37312(%rip), %ymm10, %ymm12
  addq Lu_constants+1400(%rip), %rbx
  vmovdqu Lu_wide+36896(%rip), %ymm13
  vpsubq %ymm0, %ymm11, %ymm14
  vpsubq %ymm1, %ymm12, %ymm15
  vpsubq %ymm3, %ymm13, %ymm2
  vpsubq %ymm4, %ymm13, %ymm7
  vpsubq %ymm5, %ymm13, %ymm6
  vpsrlq $30, %ymm15, %ymm8
  vpaddq %ymm6, %ymm8, %ymm9
  vpsrlq $28, %ymm9, %ymm10
  vpaddq %ymm2, %ymm10, %ymm0
  shrq $6, %rax
  subq %rax, %rbx
  bzhiq %r14, %rbx, %rsi
  shrxq %r14, %rbx, %r8
  subq %rcx, %r8
  subq %rcx, %r8
  vmovq %r8, %xmm11
  vpermq $147, %ymm0, %ymm1
  vpaddq %ymm11, %ymm14, %ymm12
  vpsrlvq Lu_wide+36736(%rip), %ymm1, %ymm3
  vpaddq %ymm3, %ymm12, %ymm4
  vmovq %xmm1, %r9
  bzhiq %r14, %r9, %r10
  leaq (%rsi,%r10,1), %r11
  vpsllq $30, %ymm7, %ymm5
  vpsllq $30, %ymm6, %ymm13
  vpaddq %ymm13, %ymm15, %ymm8
  vpand Lu_wide+36768(%rip), %ymm8, %ymm9
  vpaddq %ymm5, %ymm4, %ymm2
  vpand Lu_wide+36768(%rip), %ymm2, %ymm10
  vpsrlq $30, %ymm4, %ymm0
  vpaddq %ymm7, %ymm0, %ymm11
  vpsrlq $28, %ymm11, %ymm14
  vpaddq %ymm14, %ymm9, %ymm3
  vpsllq $3, %ymm10, %ymm12
  vpsllq $3, %ymm3, %ymm1
  leaq (,%r11,8), %rbx
  vpand Lu_wide+36800(%rip), %ymm10, %ymm6
  vpblendd $170, %ymm12, %ymm6, %ymm13
  vpand Lu_wide+36800(%rip), %ymm3, %ymm15
  vpblendd $170, %ymm1, %ymm15, %ymm8
  vpaddd %ymm13, %ymm13, %ymm5
  vmovdqu %ymm5, 3384(%rdi)
  vmovdqu %ymm8, 3424(%rdi)
  vmovdqu %ymm13, 3360(%rdi)
  vpaddd %ymm8, %ymm8, %ymm2
  vmovdqu %ymm2, 3328(%rdi)
  andnq %r11, %r15, %rcx
  leaq (%r11,%rcx,8), %r8
  subq %rcx, %r8
  leaq (%r8,%r8,1), %r9
  movq %r9, 3416(%rdi)
  vmovdqu %ymm12, 3520(%rdi)
  vmovdqu %ymm1, 3552(%rdi)
  movq %rbx, 3504(%rdi)
  leaq 1152(%rdi), %rsi
  call Lu_avx2chain521sqr
  vpsrlq $30, %ymm1, %ymm2
  vpaddq %ymm5, %ymm2, %ymm6
  vpsrlq $28, %ymm6, %ymm7
  vpaddq %ymm3, %ymm7, %ymm8
  addq %rax, %rax
  adcq %rcx, %rcx
  shrq $7, %rax
  vmovq %rcx, %xmm9
  vpermq $147, %ymm8, %ymm10
  vpaddq %ymm9, %ymm0, %ymm11
  vpsrlvq Lu_wide+36736(%rip), %ymm10, %ymm12
  vpaddq %ymm12, %ymm11, %ymm13
  vmovq %xmm10, %rbx
  bzhiq %r14, %rbx, %rsi
  leaq (%rax,%rsi,1), %r8
  vpsllq $30, %ymm4, %ymm14
  vpsllq $30, %ymm5, %ymm15
  vpaddq %ymm15, %ymm1, %ymm2
  vpand Lu_wide+36768(%rip), %ymm2, %ymm6
  vpaddq %ymm14, %ymm13, %ymm3
  vpand Lu_wide+36768(%rip), %ymm3, %ymm7
  vpsrlq $30, %ymm13, %ymm8
  vpaddq %ymm4, %ymm8, %ymm9
  vpsrlq $28, %ymm9, %ymm0
  vpaddq %ymm0, %ymm6, %ymm12
  vpsllq $3, %ymm7, %ymm11
  vpsllq $3, %ymm12, %ymm10
  leaq (,%r8,8), %r9
  vpaddq 1280(%rdi), %ymm11, %ymm5
  vpaddq 1312(%rdi), %ymm10, %ymm15
  addq 1344(%rdi), %r9
  vpaddq 1280(%rdi), %ymm5, %ymm1
  vpaddq 1312(%rdi), %ymm15, %ymm2
  addq 1344(%rdi), %r9
  vmovdqu %ymm1, 10368(%rdi)
  vmovdqu %ymm2, 10400(%rdi)
  movq %r9, 10432(%rdi)
  leaq 3456(%rdi), %rsi
  leaq 3712(%rdi), %rbx
  call Lu_avx2chain521mul
  call Lu_avx2chain521close29
  vpaddq %ymm0, %ymm0, %ymm2
  vpaddq %ymm1, %ymm1, %ymm3
  leaq (%rax,%rax,1), %rbx
  vpaddq %ymm0, %ymm2, %ymm0
  vpaddq %ymm1, %ymm3, %ymm1
  leaq (%rbx,%rax,1), %rax
  leaq 3712(%rdi), %rbp
  call Lu_avx2chain521carrys
  leaq 5504(%rdi), %rbp
  call Lu_avx2chain521keepq
  vmovdqu 3072(%rdi), %ymm2
  vmovdqu 3136(%rdi), %ymm3
  movq 3240(,%rdi,1), %rbx
  vpsrlq $1, %ymm2, %ymm4
  vpsrlq $1, %ymm3, %ymm5
  movq %rbx, %rcx
  shrq $1, %rcx
  vpaddq %ymm4, %ymm2, %ymm0
  vpaddq %ymm5, %ymm3, %ymm1
  leaq (%rbx,%rcx,1), %rax
  leaq 8320(%rdi), %rbp
  call Lu_avx2chain521carrys
  vmovdqu %ymm0, 6144(%rdi)
  vmovdqu %ymm1, 6176(%rdi)
  movq %rax, 6208(%rdi)
  leaq 1920(%rdi), %rsi
  leaq 2176(%rdi), %rbx
  call Lu_avx2chain521mul
  vpaddq 10368(%rdi), %ymm0, %ymm2
  vpaddq 10400(%rdi), %ymm1, %ymm6
  vpsrlq $29, %ymm6, %ymm7
  vpaddq %ymm5, %ymm7, %ymm8
  vpsrlq $29, %ymm8, %ymm9
  vpaddq %ymm3, %ymm9, %ymm10
  shrq $6, %rax
  addq 10432(%rdi), %rax
  shrxq %r14, %rax, %rbx
  bzhiq %r14, %rax, %rsi
  leaq (%rbx,%rcx,2), %r8
  vmovq %r8, %xmm11
  vpermq $147, %ymm10, %ymm12
  vpaddq %ymm11, %ymm2, %ymm13
  vpsrlvq Lu_wide+36736(%rip), %ymm12, %ymm14
  vpaddq %ymm14, %ymm13, %ymm15
  vmovq %xmm12, %r9
  bzhiq %r14, %r9, %r10
  leaq (%rsi,%r10,1), %r11
  vpsllq $29, %ymm4, %ymm0
  vpsllq $29, %ymm5, %ymm1
  vpaddq %ymm1, %ymm6, %ymm7
  vpand Lu_wide+36768(%rip), %ymm7, %ymm8
  vpaddq %ymm0, %ymm15, %ymm3
  vpand Lu_wide+36768(%rip), %ymm3, %ymm9
  vpsrlq $29, %ymm15, %ymm10
  vpaddq %ymm4, %ymm10, %ymm11
  vpsrlq $29, %ymm11, %ymm2
  vpaddq %ymm2, %ymm8, %ymm14
  vpaddq %ymm9, %ymm9, %ymm13
  vpaddq %ymm14, %ymm14, %ymm12
  leaq (%r11,%r11,1), %rcx
  vpaddq %ymm9, %ymm13, %ymm5
  vpaddq %ymm14, %ymm12, %ymm1
  leaq (%rcx,%r11,1), %rbx
  vpsllq $3, %ymm5, %ymm6
  vpsllq $3, %ymm1, %ymm7
  leaq (,%rbx,8), %r8
  vpaddq %ymm5, %ymm6, %ymm0
  vpaddq %ymm1, %ymm7, %ymm3
  leaq (%r8,%rbx,1), %r9
  vpsrlq $58, %ymm3, %ymm15
  vpermq $147, %ymm15, %ymm4
  shrxq %r14, %r9, %r10
  vmovq %r10, %xmm10
  vpblendd $3, %ymm10, %ymm4, %ymm11
  bzhiq %r14, %r9, %rsi
  vmovq %xmm4, %r11
  leaq (%rsi,%r11,1), %rcx
  vpand Lu_wide+36768(%rip), %ymm0, %ymm2
  vpaddq %ymm11, %ymm2, %ymm8
  vpand Lu_wide+36768(%rip), %ymm3, %ymm9
  vpsrlq $58, %ymm0, %ymm13
  vpaddq %ymm13, %ymm9, %ymm14
  vmovdqu %ymm8, 6272(%rdi)
  vmovdqu %ymm14, 6304(%rdi)
  movq %rcx, 6336(%rdi)
Lfastp521avx2_times_doubled:
  addq $160, %r12
  call Lu_avx2chain521add
  leaq 20864(%rdi), %rax
  cmpq %rax, %r12
  je Lfastp521avx2_times_ends
  call Lu_avx2chain521resume
  jmp Lfastp521avx2_times_window
Lfastp521avx2_times_ends:
  leaq 3456(%rdi), %rsi
  leaq 3712(%rdi), %rbx
  call Lu_avx2chain521mul
  vpsrlq $29, %ymm1, %ymm2
  vpaddq %ymm5, %ymm2, %ymm6
  vpsrlq $29, %ymm6, %ymm7
  vpaddq %ymm3, %ymm7, %ymm8
  addq %rax, %rax
  adcq %rcx, %rcx
  shrq $7, %rax
  vmovq %rcx, %xmm9
  vpermq $147, %ymm8, %ymm10
  vpaddq %ymm9, %ymm0, %ymm11
  vpsrlvq Lu_wide+36736(%rip), %ymm10, %ymm12
  vpaddq %ymm12, %ymm11, %ymm13
  vmovq %xmm10, %rbx
  bzhiq %r14, %rbx, %rsi
  leaq (%rax,%rsi,1), %r8
  vpsllq $29, %ymm4, %ymm14
  vpsllq $29, %ymm5, %ymm15
  vpaddq %ymm15, %ymm1, %ymm2
  vpand Lu_wide+36768(%rip), %ymm2, %ymm6
  vpaddq %ymm14, %ymm13, %ymm3
  vpand Lu_wide+36768(%rip), %ymm3, %ymm7
  vpsrlq $29, %ymm13, %ymm8
  vpaddq %ymm4, %ymm8, %ymm9
  vpsrlq $29, %ymm9, %ymm0
  vpaddq %ymm0, %ymm6, %ymm12
  vpaddq %ymm7, %ymm7, %ymm11
  vpaddq %ymm12, %ymm12, %ymm10
  leaq (%r8,%r8,1), %r9
  vpsrlq $58, %ymm10, %ymm5
  vpermq $147, %ymm5, %ymm15
  shrxq %r14, %r9, %r10
  vmovq %r10, %xmm1
  vpblendd $3, %ymm1, %ymm15, %ymm2
  bzhiq %r14, %r9, %r11
  vmovq %xmm15, %rcx
  leaq (%r11,%rcx,1), %rbx
  vpand Lu_wide+36768(%rip), %ymm11, %ymm14
  vpaddq %ymm2, %ymm14, %ymm3
  vpand Lu_wide+36768(%rip), %ymm10, %ymm13
  vpsrlq $58, %ymm11, %ymm4
  vpaddq %ymm4, %ymm13, %ymm8
  vmovdqu %ymm3, 10752(%rdi)
  vmovdqu %ymm8, 10784(%rdi)
  movq %rbx, 10816(%rdi)
  vpsllq $63, %ymm3, %ymm9
  vpsrlq $6, %ymm9, %ymm0
  vpsllq $63, %ymm8, %ymm6
  vpsrlq $6, %ymm6, %ymm7
  movq %rbx, %rsi
  shlq $63, %rsi
  shrq $6, %rsi
  vmovq %rsi, %xmm12
  vpblendd $3, %ymm12, %ymm0, %ymm5
  vpermq $57, %ymm5, %ymm1
  vpsrlq $1, %ymm3, %ymm15
  vpaddq %ymm7, %ymm15, %ymm2
  vpsrlq $1, %ymm8, %ymm14
  vpaddq %ymm1, %ymm14, %ymm10
  shrq $1, %rbx
  vmovq %xmm0, %r8
  shrq $1, %r8
  leaq (%rbx,%r8,1), %r10
  vpsrlq $58, %ymm10, %ymm11
  vpermq $147, %ymm11, %ymm4
  shrxq %r14, %r10, %r9
  vmovq %r9, %xmm13
  vpblendd $3, %ymm13, %ymm4, %ymm9
  bzhiq %r14, %r10, %rcx
  vmovq %xmm4, %r11
  leaq (%rcx,%r11,1), %rsi
  vpand Lu_wide+36768(%rip), %ymm2, %ymm6
  vpaddq %ymm9, %ymm6, %ymm12
  vpand Lu_wide+36768(%rip), %ymm10, %ymm5
  vpsrlq $58, %ymm2, %ymm3
  vpaddq %ymm3, %ymm5, %ymm7
  vpsllq $3, %ymm12, %ymm15
  vpsllq $3, %ymm7, %ymm8
  leaq (,%rsi,8), %r8
  vmovdqu %ymm15, 3584(%rdi)
  vpand Lu_wide+36800(%rip), %ymm12, %ymm1
  vmovdqu %ymm1, 3616(%rdi)
  vmovdqu %ymm8, 3648(%rdi)
  vpand Lu_wide+36800(%rip), %ymm7, %ymm14
  vmovdqu %ymm14, 3680(%rdi)
  movq %r8, 3752(%rdi)
  rorxl $3, %r8d, %ebx
  movl %ebx, 3748(%rdi)
  vpunpcklqdq %ymm7, %ymm12, %ymm0
  vpunpckhqdq %ymm7, %ymm12, %ymm11
  vinserti128 $1, %xmm11, %ymm0, %ymm13
  vperm2i128 $49, %ymm11, %ymm0, %ymm4
  vpsllq $3, %ymm13, %ymm9
  vpsllq $3, %ymm4, %ymm6
  vpand Lu_wide+36800(%rip), %ymm13, %ymm10
  vpblendd $170, %ymm9, %ymm10, %ymm2
  vpand Lu_wide+36800(%rip), %ymm4, %ymm3
  vpblendd $170, %ymm6, %ymm3, %ymm5
  andnq %rsi, %r15, %r9
  leaq (%rsi,%r9,8), %r10
  subq %r9, %r10
  vpaddd %ymm5, %ymm5, %ymm15
  vmovdqu %ymm15, 5400(%rdi)
  vmovdqu %ymm2, 5440(%rdi)
  vmovdqu %ymm5, 5472(%rdi)
  leaq (%r10,%r10,1), %r11
  movq %r11, 5432(%rdi)
  movq %r10, 5504(%rdi)
  leaq (,%rsi,8), %rcx
  movq %rcx, 5512(%rdi)
  vmovdqu %ymm9, 5536(%rdi)
  vmovdqu %ymm6, 5600(%rdi)
  vmovdqu 4480(%rdi), %ymm1
  vmovdqu 4512(%rdi), %ymm8
  movq 192(,%rdi,1), %r8
  vmovdqu %ymm1, 10880(%rdi)
  vmovdqu %ymm8, 10912(%rdi)
  movq %r8, 10944(%rdi)
  vmovdqu %ymm1, 6272(%rdi)
  vmovdqu %ymm8, 6304(%rdi)
  movq %r8, 6336(%rdi)
  vmovdqu 4352(%rdi), %ymm14
  vmovdqu 4384(%rdi), %ymm7
  movq 4416(,%rdi,1), %rbx
  vmovdqu %ymm14, 11008(%rdi)
  vmovdqu %ymm7, 11040(%rdi)
  movq %rbx, 11072(%rdi)
  vmovdqu %ymm14, 6144(%rdi)
  vmovdqu %ymm7, 6176(%rdi)
  movq %rbx, 6208(%rdi)
  vpsllq $3, %ymm14, %ymm12
  vpsllq $3, %ymm7, %ymm11
  leaq (,%rbx,8), %r9
  vmovdqu %ymm12, 8192(%rdi)
  vpand Lu_wide+36800(%rip), %ymm14, %ymm0
  vmovdqu %ymm0, 8224(%rdi)
  vmovdqu %ymm11, 8256(%rdi)
  vpand Lu_wide+36800(%rip), %ymm7, %ymm13
  vmovdqu %ymm13, 8288(%rdi)
  movq %r9, 8360(%rdi)
  rorxl $3, %r9d, %r11d
  movl %r11d, 8356(%rdi)
  addq $160, %r12
  call Lu_avx2chain521add
  leaq 3456(%rdi), %rsi
  leaq 3712(%rdi), %rbx
  call Lu_avx2chain521mul
  vpsrlq $29, %ymm1, %ymm2
  vpaddq %ymm5, %ymm2, %ymm6
  vpsrlq $29, %ymm6, %ymm7
  vpaddq %ymm3, %ymm7, %ymm8
  addq %rax, %rax
  adcq %rcx, %rcx
  shrq $7, %rax
  vmovq %rcx, %xmm9
  vpermq $147, %ymm8, %ymm10
  vpaddq %ymm9, %ymm0, %ymm11
  vpsrlvq Lu_wide+36736(%rip), %ymm10, %ymm12
  vpaddq %ymm12, %ymm11, %ymm13
  vmovq %xmm10, %rbx
  bzhiq %r14, %rbx, %rsi
  leaq (%rax,%rsi,1), %r8
  vpsllq $29, %ymm4, %ymm14
  vpsllq $29, %ymm5, %ymm15
  vpaddq %ymm15, %ymm1, %ymm2
  vpand Lu_wide+36768(%rip), %ymm2, %ymm6
  vpaddq %ymm14, %ymm13, %ymm3
  vpand Lu_wide+36768(%rip), %ymm3, %ymm7
  vpsrlq $29, %ymm13, %ymm8
  vpaddq %ymm4, %ymm8, %ymm9
  vpsrlq $29, %ymm9, %ymm0
  vpaddq %ymm0, %ymm6, %ymm12
  vpaddq %ymm7, %ymm7, %ymm11
  vpaddq %ymm12, %ymm12, %ymm10
  leaq (%r8,%r8,1), %r9
  vpsrlq $58, %ymm10, %ymm5
  vpermq $147, %ymm5, %ymm15
  shrxq %r14, %r9, %r10
  vmovq %r10, %xmm1
  vpblendd $3, %ymm1, %ymm15, %ymm2
  bzhiq %r14, %r9, %r11
  vmovq %xmm15, %rcx
  leaq (%r11,%rcx,1), %rbx
  vpand Lu_wide+36768(%rip), %ymm11, %ymm14
  vpaddq %ymm2, %ymm14, %ymm3
  vpand Lu_wide+36768(%rip), %ymm10, %ymm13
  vpsrlq $58, %ymm11, %ymm4
  vpaddq %ymm4, %ymm13, %ymm8
  vmovdqu %ymm3, 11136(%rdi)
  vmovdqu %ymm8, 11168(%rdi)
  movq %rbx, 11200(%rdi)
Lfastp521avx2_times_result:
  vmovq 21728(%rsp), %xmm0
  vmovq %xmm0, %r12
  vmovdqu 21664(%rdi), %ymm0
  vmovdqu 4352(%rdi), %ymm1
  vblendvpd %ymm0, 11008(%rdi), %ymm1, %ymm2
  vmovdqu 4384(%rdi), %ymm3
  vblendvpd %ymm0, 11040(%rdi), %ymm3, %ymm4
  vmovq 11072(%rdi), %xmm5
  vmovq 4416(%rdi), %xmm6
  vblendvpd %ymm0, %ymm5, %ymm6, %ymm7
  vmovq %xmm7, %rbx
  vpunpcklqdq %ymm4, %ymm2, %ymm8
  vpunpckhqdq %ymm4, %ymm2, %ymm9
  vinserti128 $1, %xmm9, %ymm8, %ymm10
  vperm2i128 $49, %ymm9, %ymm8, %ymm11
  vmovdqu %ymm10, 0(%r12)
  vmovdqu %ymm11, 32(%r12)
  movq %rbx, 64(%r12)
  vmovdqu 21664(%rdi), %ymm12
  vmovdqu 4480(%rdi), %ymm13
  vblendvpd %ymm12, 10880(%rdi), %ymm13, %ymm14
  vmovdqu 4512(%rdi), %ymm15
  vblendvpd %ymm12, 10912(%rdi), %ymm15, %ymm1
  vmovq 10944(%rdi), %xmm3
  vmovq 192(%rdi), %xmm0
  vblendvpd %ymm12, %ymm3, %ymm0, %ymm5
  vmovq %xmm5, %rcx
  vmovdqu Lu_wide+37120(%rip), %ymm6
  vpsubq %ymm14, %ymm6, %ymm7
  vmovdqu Lu_wide+37120(%rip), %ymm4
  vpsubq %ymm1, %ymm4, %ymm2
  movq Lu_constants+1392(%rip), %rsi
  subq %rcx, %rsi
  vmovdqu 21696(%rdi), %ymm9
  vblendvpd %ymm9, %ymm7, %ymm14, %ymm8
  vblendvpd %ymm9, %ymm2, %ymm1, %ymm10
  vmovq %rsi, %xmm11
  vmovq %rcx, %xmm13
  vblendvpd %ymm9, %ymm11, %ymm13, %ymm15
  vmovq %xmm15, %r8
  vpunpcklqdq %ymm10, %ymm8, %ymm12
  vpunpckhqdq %ymm10, %ymm8, %ymm3
  vinserti128 $1, %xmm3, %ymm12, %ymm0
  vperm2i128 $49, %ymm3, %ymm12, %ymm5
  vmovdqu %ymm0, 72(%r12)
  vmovdqu %ymm5, 104(%r12)
  movq %r8, 136(%r12)
  vmovdqu 21664(%rdi), %ymm6
  vmovdqu 11136(%rdi), %ymm4
  vblendvpd %ymm6, 10752(%rdi), %ymm4, %ymm7
  vmovdqu 11168(%rdi), %ymm14
  vblendvpd %ymm6, 10784(%rdi), %ymm14, %ymm2
  vmovq 10816(%rdi), %xmm1
  vmovq 11200(%rdi), %xmm9
  vblendvpd %ymm6, %ymm1, %ymm9, %ymm11
  vmovq %xmm11, %r9
  vpsllq $3, %ymm7, %ymm13
  vpsllq $3, %ymm2, %ymm15
  leaq (,%r9,8), %r10
  vmovdqu %ymm13, 3584(%rdi)
  vpand Lu_wide+36800(%rip), %ymm7, %ymm10
  vmovdqu %ymm10, 3616(%rdi)
  vmovdqu %ymm15, 3648(%rdi)
  vpand Lu_wide+36800(%rip), %ymm2, %ymm8
  vmovdqu %ymm8, 3680(%rdi)
  movq %r10, 3752(%rdi)
  rorxl $3, %r10d, %r11d
  movl %r11d, 3748(%rdi)
  leaq 3968(%rdi), %rsi
  leaq 3712(%rdi), %rbx
  call Lu_avx2chain521mul
  vpsrlq $29, %ymm1, %ymm2
  vpaddq %ymm5, %ymm2, %ymm6
  vpsrlq $29, %ymm6, %ymm7
  vpaddq %ymm3, %ymm7, %ymm8
  addq %rax, %rax
  adcq %rcx, %rcx
  shrq $7, %rax
  vmovq %rcx, %xmm9
  vpermq $147, %ymm8, %ymm10
  vpaddq %ymm9, %ymm0, %ymm11
  vpsrlvq Lu_wide+36736(%rip), %ymm10, %ymm12
  vpaddq %ymm12, %ymm11, %ymm13
  vmovq %xmm10, %rbx
  bzhiq %r14, %rbx, %rsi
  leaq (%rax,%rsi,1), %r8
  vpsllq $29, %ymm4, %ymm14
  vpsllq $29, %ymm5, %ymm15
  vpaddq %ymm15, %ymm1, %ymm2
  vpand Lu_wide+36768(%rip), %ymm2, %ymm6
  vpaddq %ymm14, %ymm13, %ymm3
  vpand Lu_wide+36768(%rip), %ymm3, %ymm7
  vpsrlq $29, %ymm13, %ymm8
  vpaddq %ymm4, %ymm8, %ymm9
  vpsrlq $29, %ymm9, %ymm0
  vpaddq %ymm0, %ymm6, %ymm12
  vpunpcklqdq %ymm12, %ymm7, %ymm11
  vpunpckhqdq %ymm12, %ymm7, %ymm10
  vinserti128 $1, %xmm10, %ymm11, %ymm5
  vperm2i128 $49, %ymm10, %ymm11, %ymm15
  vmovdqu %ymm5, 144(%r12)
  vmovdqu %ymm15, 176(%r12)
  movq %r8, 208(%r12)
Lfastp521avx2_times_leave:
  vmovq 21744(%rsp), %xmm0
  vmovq %xmm0, %r15
  vmovq 21752(%rsp), %xmm0
  vmovq %xmm0, %r14
  vmovq 21760(%rsp), %xmm0
  vmovq %xmm0, %r13
  vmovq 21768(%rsp), %xmm0
  vmovq %xmm0, %r12
  vmovq 21776(%rsp), %xmm0
  vmovq %xmm0, %rbp
  vmovq 21784(%rsp), %xmm0
  vmovq %xmm0, %rbx
  vmovq 21736(%rsp), %xmm0
  vmovq %xmm0, %rsp
  ret
  .p2align 4
Lu_avx2lanes521loop0:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  vpxor %xmm4, %xmm4, %xmm4
  movq $-288, %rbp
Lu_avx2lanes521loop0_plane:
  vpermq $6, 288(%rax,%rbp,1), %ymm0
  vpaddd 288(%rax,%rbp,1), %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpermq $6, 288(%rax,%rbp,1), %ymm1
  vpaddd 288(%rax,%rbp,1), %ymm1, %ymm6
  vpblendd $12, %ymm6, %ymm1, %ymm1
  vpaddd %ymm14, %ymm1, %ymm1
  vpsrad $29, %ymm1, %ymm6
  vpand %ymm15, %ymm1, %ymm1
  vpsubd %ymm14, %ymm1, %ymm1
  vpaddd %ymm4, %ymm1, %ymm1
  vmovdqu %ymm6, %ymm4
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop0_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 864(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 864(%r12)
  vpshufd $0xb1, %ymm4, %ymm4
  vpsllvd %ymm13, %ymm4, %ymm4
  vpaddd 0(%r12), %ymm4, %ymm0
  vmovdqu %ymm0, 0(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop1:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  vpxor %xmm4, %xmm4, %xmm4
  movq $-288, %rbp
Lu_avx2lanes521loop1_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpsubd 288(%rcx,%rbp,1), %ymm0, %ymm5
  vpblendd $3, %ymm5, %ymm0, %ymm0
  vpbroadcastq 296(%rcx,%rbp,1), %ymm5
  vpblendd $60, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpbroadcastq 288(%rax,%rbp,1), %ymm1
  vpaddd 288(%rcx,%rbp,1), %ymm1, %ymm6
  vpblendd $3, %ymm6, %ymm1, %ymm1
  vpbroadcastq 296(%rcx,%rbp,1), %ymm6
  vpblendd $48, %ymm6, %ymm1, %ymm1
  vpaddd %ymm14, %ymm1, %ymm1
  vpsrad $29, %ymm1, %ymm6
  vpand %ymm15, %ymm1, %ymm1
  vpsubd %ymm14, %ymm1, %ymm1
  vpaddd %ymm4, %ymm1, %ymm1
  vmovdqu %ymm6, %ymm4
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop1_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 864(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 864(%r12)
  vpshufd $0xb1, %ymm4, %ymm4
  vpsllvd %ymm13, %ymm4, %ymm4
  vpaddd 0(%r12), %ymm4, %ymm0
  vmovdqu %ymm0, 0(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop2:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop2_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpaddd 288(%rax,%rbp,1), %ymm0, %ymm0
  vpaddd 288(%rax,%rbp,1), %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rcx,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop2_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rcx), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rcx)
  ret
  .p2align 4
Lu_avx2lanes521loop3:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  vpxor %xmm4, %xmm4, %xmm4
  movq $-288, %rbp
Lu_avx2lanes521loop3_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpaddd 288(%rax,%rbp,1), %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vmovdqu 288(%rcx,%rbp,1), %ymm1
  vpbroadcastq 296(%rbx,%rbp,1), %ymm6
  vpsubd %ymm6, %ymm1, %ymm1
  vpbroadcastq 296(%rbx,%rbp,1), %ymm6
  vpsubd %ymm6, %ymm1, %ymm1
  vpbroadcastq 296(%rbx,%rbp,1), %ymm6
  vpsubd %ymm6, %ymm1, %ymm1
  vpaddd %ymm14, %ymm1, %ymm1
  vpsrad $29, %ymm1, %ymm6
  vpand %ymm15, %ymm1, %ymm1
  vpsubd %ymm14, %ymm1, %ymm1
  vpaddd %ymm4, %ymm1, %ymm1
  vmovdqu %ymm6, %ymm4
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop3_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 864(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 864(%r12)
  vpshufd $0xb1, %ymm4, %ymm4
  vpsllvd %ymm13, %ymm4, %ymm4
  vpaddd 0(%r12), %ymm4, %ymm0
  vmovdqu %ymm0, 0(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop4:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop4_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpbroadcastq 304(%rcx,%rbp,1), %ymm5
  vpaddd %ymm5, %ymm0, %ymm5
  vpblendd $3, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rbx,%rbp,1), %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpsubd 288(%rcx,%rbp,1), %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpsubd 288(%rcx,%rbp,1), %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpsubd 288(%rcx,%rbp,1), %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rsi,%rbp,1), %ymm5
  vpblendd $48, %ymm5, %ymm0, %ymm0
  vpbroadcastq 296(%rdx,%rbp,1), %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vpbroadcastq 296(%rdx,%rbp,1), %ymm5
  vpaddd %ymm5, %ymm0, %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rdi,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop4_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rdi), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rdi)
  ret
  .p2align 4
Lu_avx2lanes521loop5:
  movq $-288, %rbp
Lu_avx2lanes521loop5_plane:
  vpermq $4, 288(%rax,%rbp,1), %ymm0
  vmovdqu %ymm0, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop5_plane
  ret
  .p2align 4
Lu_avx2lanes521loop6:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  vpxor %xmm4, %xmm4, %xmm4
  movq $-288, %rbp
Lu_avx2lanes521loop6_plane:
  vpermq $8, 288(%rax,%rbp,1), %ymm0
  vpaddd 288(%rax,%rbp,1), %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpbroadcastq 296(%rcx,%rbp,1), %ymm1
  vpbroadcastq 296(%rbx,%rbp,1), %ymm6
  vpaddd %ymm6, %ymm1, %ymm6
  vpblendd $3, %ymm6, %ymm1, %ymm1
  vpermq $8, 288(%rax,%rbp,1), %ymm6
  vpblendd $60, %ymm6, %ymm1, %ymm1
  vpaddd 288(%rax,%rbp,1), %ymm1, %ymm6
  vpblendd $12, %ymm6, %ymm1, %ymm1
  vpaddd %ymm14, %ymm1, %ymm1
  vpsrad $29, %ymm1, %ymm6
  vpand %ymm15, %ymm1, %ymm1
  vpsubd %ymm14, %ymm1, %ymm1
  vpaddd %ymm4, %ymm1, %ymm1
  vmovdqu %ymm6, %ymm4
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop6_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 864(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 864(%r12)
  vpshufd $0xb1, %ymm4, %ymm4
  vpsllvd %ymm13, %ymm4, %ymm4
  vpaddd 0(%r12), %ymm4, %ymm0
  vmovdqu %ymm0, 0(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop7:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  vpxor %xmm4, %xmm4, %xmm4
  movq $-288, %rbp
Lu_avx2lanes521loop7_plane:
  vpbroadcastq 304(%rax,%rbp,1), %ymm0
  vpbroadcastq 296(%rax,%rbp,1), %ymm5
  vpaddd %ymm5, %ymm0, %ymm0
  vpbroadcastq 304(%rax,%rbp,1), %ymm5
  vpaddd %ymm5, %ymm0, %ymm0
  vpbroadcastq 296(%rax,%rbp,1), %ymm5
  vpaddd %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpbroadcastq 296(%rcx,%rbp,1), %ymm1
  vpsubd 288(%rcx,%rbp,1), %ymm1, %ymm1
  vpsubd 288(%rcx,%rbp,1), %ymm1, %ymm1
  vpsubd 288(%rcx,%rbp,1), %ymm1, %ymm1
  vpaddd %ymm14, %ymm1, %ymm1
  vpsrad $29, %ymm1, %ymm6
  vpand %ymm15, %ymm1, %ymm1
  vpsubd %ymm14, %ymm1, %ymm1
  vpaddd %ymm4, %ymm1, %ymm1
  vmovdqu %ymm6, %ymm4
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop7_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 864(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 864(%r12)
  vpshufd $0xb1, %ymm4, %ymm4
  vpsllvd %ymm13, %ymm4, %ymm4
  vpaddd 0(%r12), %ymm4, %ymm0
  vmovdqu %ymm0, 0(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop8:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop8_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpbroadcastq 304(%rcx,%rbp,1), %ymm5
  vpaddd %ymm5, %ymm0, %ymm5
  vpblendd $3, %ymm5, %ymm0, %ymm0
  vmovdqu 288(%rcx,%rbp,1), %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rcx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rcx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rcx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vmovdqu 288(%rbx,%rbp,1), %ymm5
  vpblendd $240, %ymm5, %ymm0, %ymm0
  vpbroadcastq 296(%rbx,%rbp,1), %ymm5
  vpaddd %ymm5, %ymm0, %ymm5
  vpblendd $48, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rsi,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop8_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rsi), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rsi)
  ret
  .p2align 4
Lu_avx2lanes521loop9:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  vpxor %xmm4, %xmm4, %xmm4
  movq $-288, %rbp
Lu_avx2lanes521loop9_plane:
  vpermq $8, 288(%rax,%rbp,1), %ymm0
  vpaddd 288(%rax,%rbp,1), %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpbroadcastq 296(%rcx,%rbp,1), %ymm1
  vpaddd 288(%rbx,%rbp,1), %ymm1, %ymm6
  vpblendd $3, %ymm6, %ymm1, %ymm1
  vpermq $8, 288(%rax,%rbp,1), %ymm6
  vpblendd $60, %ymm6, %ymm1, %ymm1
  vpaddd 288(%rax,%rbp,1), %ymm1, %ymm6
  vpblendd $12, %ymm6, %ymm1, %ymm1
  vpaddd %ymm14, %ymm1, %ymm1
  vpsrad $29, %ymm1, %ymm6
  vpand %ymm15, %ymm1, %ymm1
  vpsubd %ymm14, %ymm1, %ymm1
  vpaddd %ymm4, %ymm1, %ymm1
  vmovdqu %ymm6, %ymm4
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop9_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 864(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 864(%r12)
  vpshufd $0xb1, %ymm4, %ymm4
  vpsllvd %ymm13, %ymm4, %ymm4
  vpaddd 0(%r12), %ymm4, %ymm0
  vmovdqu %ymm0, 0(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop10:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop10_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpbroadcastq 304(%rcx,%rbp,1), %ymm5
  vpaddd %ymm5, %ymm0, %ymm5
  vpblendd $3, %ymm5, %ymm0, %ymm0
  vmovdqu 288(%rcx,%rbp,1), %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rcx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rcx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rcx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vmovdqu 288(%rbx,%rbp,1), %ymm5
  vpblendd $48, %ymm5, %ymm0, %ymm0
  vpbroadcastq 296(%rbx,%rbp,1), %ymm5
  vpaddd %ymm5, %ymm0, %ymm5
  vpblendd $48, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rsi,%rbp,1), %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rdx,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop10_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rdx), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rdx)
  ret
  .p2align 4
Lu_avx2lanes521loop11:
  movq $-288, %rbp
Lu_avx2lanes521loop11_plane:
  vpbroadcastq 296(%rax,%rbp,1), %ymm0
  vpbroadcastq 312(%rcx,%rbp,1), %ymm5
  vpblendd $48, %ymm5, %ymm0, %ymm0
  vmovdqu 288(%rbx,%rbp,1), %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vmovdqu 288(%rsi,%rbp,1), %ymm1
  vpbroadcastq 312(%rdx,%rbp,1), %ymm6
  vpblendd $12, %ymm6, %ymm1, %ymm1
  vpbroadcastq 312(%rcx,%rbp,1), %ymm6
  vpblendd $48, %ymm6, %ymm1, %ymm1
  vmovdqu 288(%rbx,%rbp,1), %ymm6
  vpblendd $192, %ymm6, %ymm1, %ymm1
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop11_plane
  ret
  .p2align 4
Lu_avx2lanes521loop12:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop12_plane:
  vpermq $1, 288(%rax,%rbp,1), %ymm0
  vpaddd 288(%rcx,%rbp,1), %ymm0, %ymm5
  vpblendd $3, %ymm5, %ymm0, %ymm0
  vpermq $16, 288(%rbx,%rbp,1), %ymm5
  vpblendd $60, %ymm5, %ymm0, %ymm0
  vpbroadcastq 296(%rbx,%rbp,1), %ymm5
  vpaddd %ymm5, %ymm0, %ymm5
  vpblendd $48, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpermq $235, 288(%rsi,%rbp,1), %ymm1
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop12_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 864(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 864(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop13:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop13_plane:
  vpbroadcastq 296(%rax,%rbp,1), %ymm0
  vpaddd 288(%rcx,%rbp,1), %ymm0, %ymm5
  vpblendd $3, %ymm5, %ymm0, %ymm0
  vpsubd 288(%rbx,%rbp,1), %ymm0, %ymm5
  vpblendd $3, %ymm5, %ymm0, %ymm0
  vmovdqu 288(%rsi,%rbp,1), %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rdx,%rbp,1), %ymm5
  vpaddd %ymm5, %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpsubd 288(%rbx,%rbp,1), %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rcx,%rbp,1), %ymm5
  vpblendd $48, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rbx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $48, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rdx,%rbp,1), %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vpbroadcastq 296(%rbx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rdi,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop13_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rdi), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rdi)
  ret
  .p2align 4
Lu_avx2lanes521loop14:
  movq $-288, %rbp
Lu_avx2lanes521loop14_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpbroadcastq 312(%rcx,%rbp,1), %ymm5
  vpblendd $48, %ymm5, %ymm0, %ymm0
  vmovdqu 288(%rbx,%rbp,1), %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpermq $14, 288(%rax,%rbp,1), %ymm1
  vmovdqu 288(%rsi,%rbp,1), %ymm6
  vpblendd $240, %ymm6, %ymm1, %ymm1
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop14_plane
  ret
  .p2align 4
Lu_avx2lanes521loop15:
  movq $-288, %rbp
Lu_avx2lanes521loop15_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpbroadcastq 288(%rcx,%rbp,1), %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vmovdqu 288(%rbx,%rbp,1), %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpermq $64, 288(%rsi,%rbp,1), %ymm1
  vmovdqu 288(%rcx,%rbp,1), %ymm6
  vpblendd $12, %ymm6, %ymm1, %ymm1
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop15_plane
  ret
  .p2align 4
Lu_avx2lanes521loop16:
  movq $-288, %rbp
Lu_avx2lanes521loop16_plane:
  vpbroadcastq 296(%rax,%rbp,1), %ymm0
  vmovdqu 288(%rcx,%rbp,1), %ymm5
  vpblendd $204, %ymm5, %ymm0, %ymm0
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpermq $206, 288(%rbx,%rbp,1), %ymm1
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop16_plane
  ret
  .p2align 4
Lu_avx2lanes521loop17:
  movq $-288, %rbp
Lu_avx2lanes521loop17_plane:
  vpermq $7, 288(%rax,%rbp,1), %ymm0
  vpbroadcastq 296(%rcx,%rbp,1), %ymm5
  vpblendd $240, %ymm5, %ymm0, %ymm0
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpbroadcastq 288(%rbx,%rbp,1), %ymm1
  vpermq $16, 288(%rsi,%rbp,1), %ymm6
  vpblendd $240, %ymm6, %ymm1, %ymm1
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop17_plane
  ret
  .p2align 4
Lu_avx2lanes521loop18:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop18_plane:
  vpbroadcastq 312(%rax,%rbp,1), %ymm0
  vpbroadcastq 304(%rcx,%rbp,1), %ymm5
  vpblendd $60, %ymm5, %ymm0, %ymm0
  vpbroadcastq 304(%rbx,%rbp,1), %ymm5
  vpaddd %ymm5, %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpsubd 288(%rbx,%rbp,1), %ymm0, %ymm5
  vpblendd $48, %ymm5, %ymm0, %ymm0
  vpbroadcastq 304(%rbx,%rbp,1), %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rsi,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpbroadcastq 296(%rax,%rbp,1), %ymm1
  vpermq $20, 288(%rdx,%rbp,1), %ymm6
  vpblendd $252, %ymm6, %ymm1, %ymm1
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop18_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 864(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 864(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop19:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop19_plane:
  vpbroadcastq 296(%rax,%rbp,1), %ymm0
  vpbroadcastq 304(%rcx,%rbp,1), %ymm5
  vpblendd $60, %ymm5, %ymm0, %ymm0
  vpbroadcastq 312(%rbx,%rbp,1), %ymm5
  vpaddd %ymm5, %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpbroadcastq 312(%rbx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $48, %ymm5, %ymm0, %ymm0
  vmovdqu 288(%rbx,%rbp,1), %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rsi,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpbroadcastq 296(%rdx,%rbp,1), %ymm1
  vpermq $40, 288(%rdi,%rbp,1), %ymm6
  vpblendd $252, %ymm6, %ymm1, %ymm1
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop19_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 864(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 864(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop20:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop20_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpaddd 288(%rax,%rbp,1), %ymm0, %ymm5
  vpblendd $3, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rcx,%rbp,1), %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rcx,%rbp,1), %ymm5
  vpaddd %ymm5, %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vmovdqu 288(%rbx,%rbp,1), %ymm5
  vpblendd $240, %ymm5, %ymm0, %ymm0
  vpaddd 288(%rbx,%rbp,1), %ymm0, %ymm5
  vpblendd $240, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop20_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 864(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 864(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop21:
  movq $-288, %rbp
Lu_avx2lanes521loop21_plane:
  vpermq $194, 288(%rax,%rbp,1), %ymm0
  vpbroadcastq 288(%rcx,%rbp,1), %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vmovdqu 288(%rbx,%rbp,1), %ymm5
  vpblendd $48, %ymm5, %ymm0, %ymm0
  vmovdqu %ymm0, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop21_plane
  ret
  .p2align 4
Lu_avx2lanes521loop22:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop22_plane:
  vpermq $1, 288(%rax,%rbp,1), %ymm0
  vmovdqu 288(%rcx,%rbp,1), %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rbx,%rbp,1), %ymm5
  vpaddd %ymm5, %ymm0, %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rsi,%rbp,1), %ymm5
  vpblendd $48, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop22_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop23:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm4, %xmm4, %xmm4
  movq $-288, %rbp
Lu_avx2lanes521loop23_plane:
  vpermq $51, 288(%rax,%rbp,1), %ymm0
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpbroadcastq 296(%rcx,%rbp,1), %ymm1
  vpaddd 288(%rbx,%rbp,1), %ymm1, %ymm6
  vpblendd $3, %ymm6, %ymm1, %ymm1
  vmovdqu 288(%rsi,%rbp,1), %ymm6
  vpblendd $12, %ymm6, %ymm1, %ymm1
  vpbroadcastq 288(%rdx,%rbp,1), %ymm6
  vpaddd %ymm6, %ymm1, %ymm6
  vpblendd $12, %ymm6, %ymm1, %ymm1
  vpbroadcastq 288(%rbx,%rbp,1), %ymm6
  vpblendd $48, %ymm6, %ymm1, %ymm1
  vpbroadcastq 288(%rdx,%rbp,1), %ymm6
  vpblendd $192, %ymm6, %ymm1, %ymm1
  vpaddd %ymm14, %ymm1, %ymm1
  vpsrad $29, %ymm1, %ymm6
  vpand %ymm15, %ymm1, %ymm1
  vpsubd %ymm14, %ymm1, %ymm1
  vpaddd %ymm4, %ymm1, %ymm1
  vmovdqu %ymm6, %ymm4
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop23_plane
  vpshufd $0xb1, %ymm4, %ymm4
  vpsllvd %ymm13, %ymm4, %ymm4
  vpaddd 0(%r12), %ymm4, %ymm0
  vmovdqu %ymm0, 0(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop24:
  movq $-288, %rbp
Lu_avx2lanes521loop24_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpbroadcastq 288(%rcx,%rbp,1), %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vmovdqu 288(%rbx,%rbp,1), %ymm5
  vpblendd $240, %ymm5, %ymm0, %ymm0
  vmovdqu %ymm0, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop24_plane
  ret
  .p2align 4
Lu_avx2lanes521loop25:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop25_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vmovdqu 288(%rcx,%rbp,1), %ymm5
  vpblendd $252, %ymm5, %ymm0, %ymm0
  vpermq $124, 288(%rbx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $252, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rax,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $252, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rsi,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop25_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rsi), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rsi)
  ret
  .p2align 4
Lu_avx2lanes521loop26:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop26_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpbroadcastq 304(%rcx,%rbp,1), %ymm5
  vpaddd %ymm5, %ymm0, %ymm5
  vpblendd $3, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rbx,%rbp,1), %ymm5
  vpblendd $252, %ymm5, %ymm0, %ymm0
  vpsubd 288(%rsi,%rbp,1), %ymm0, %ymm5
  vpblendd $252, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpbroadcastq 296(%rdx,%rbp,1), %ymm1
  vmovdqu 288(%rdi,%rbp,1), %ymm6
  vpblendd $252, %ymm6, %ymm1, %ymm1
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop26_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 864(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 864(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop27:
  movq $-288, %rbp
Lu_avx2lanes521loop27_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vmovdqu 288(%rcx,%rbp,1), %ymm5
  vpblendd $252, %ymm5, %ymm0, %ymm0
  vmovdqu %ymm0, 288(%rbx,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop27_plane
  ret
  .p2align 4
Lu_avx2lanes521loop28:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop28_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpermq $40, 288(%rcx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm0
  vpermq $253, 288(%rbx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rsi,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop28_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rsi), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rsi)
  ret
  .p2align 4
Lu_avx2lanes521loop29:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop29_plane:
  vpermq $253, 288(%rax,%rbp,1), %ymm0
  vpsubd 288(%rcx,%rbp,1), %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop29_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 864(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 864(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop30:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop30_plane:
  vpbroadcastq 304(%rax,%rbp,1), %ymm0
  vpsubd 288(%rcx,%rbp,1), %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rbx,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop30_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rbx), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rbx)
  ret
  .p2align 4
Lu_avx2lanes521loop31:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop31_plane:
  vpbroadcastq 296(%rax,%rbp,1), %ymm0
  vpbroadcastq 312(%rax,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $3, %ymm5, %ymm0, %ymm0
  vpsubd 288(%rcx,%rbp,1), %ymm0, %ymm5
  vpblendd $252, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rbx,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop31_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rbx), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rbx)
  ret
  .p2align 4
Lu_avx2lanes521loop32:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop32_plane:
  vpbroadcastq 312(%rax,%rbp,1), %ymm0
  vpsubd 288(%rcx,%rbp,1), %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rbx,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop32_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rbx), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rbx)
  ret
  .p2align 4
Lu_avx2lanes521loop33:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop33_plane:
  vpbroadcastq 288(%rax,%rbp,1), %ymm0
  vpbroadcastq 312(%rcx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $3, %ymm5, %ymm0, %ymm0
  vpsubd 288(%rax,%rbp,1), %ymm0, %ymm5
  vpblendd $252, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rbx,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop33_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rbx), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rbx)
  ret
  .p2align 4
Lu_avx2lanes521loop34:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop34_plane:
  vpbroadcastq 288(%rax,%rbp,1), %ymm0
  vpaddd 288(%rcx,%rbp,1), %ymm0, %ymm5
  vpblendd $204, %ymm5, %ymm0, %ymm0
  vmovdqu 288(%rcx,%rbp,1), %ymm5
  vpblendd $48, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rax,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $48, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rbx,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop34_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rbx), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rbx)
  ret
  .p2align 4
Lu_avx2lanes521loop35:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop35_plane:
  vpbroadcastq 312(%rax,%rbp,1), %ymm0
  vpaddd 288(%rcx,%rbp,1), %ymm0, %ymm5
  vpblendd $204, %ymm5, %ymm0, %ymm0
  vmovdqu 288(%rcx,%rbp,1), %ymm5
  vpblendd $48, %ymm5, %ymm0, %ymm0
  vpbroadcastq 312(%rax,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $48, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rbx,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop35_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rbx), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rbx)
  ret
  .p2align 4
Lu_avx2lanes521loop36:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop36_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vmovdqu 288(%rcx,%rbp,1), %ymm5
  vpblendd $204, %ymm5, %ymm0, %ymm0
  vpbroadcastq 312(%rbx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $204, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpermq $49, 288(%rax,%rbp,1), %ymm1
  vmovdqu 288(%rsi,%rbp,1), %ymm6
  vpblendd $204, %ymm6, %ymm1, %ymm1
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop36_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 864(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 864(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop37:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop37_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpbroadcastq 312(%rcx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $51, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rbx,%rbp,1), %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpbroadcastq 288(%rsi,%rbp,1), %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vpbroadcastq 296(%rcx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vpsubd 288(%rdx,%rbp,1), %ymm0, %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vmovdqu 288(%rdi,%rbp,1), %ymm1
  vpbroadcastq 304(%rbx,%rbp,1), %ymm6
  vpblendd $12, %ymm6, %ymm1, %ymm1
  vmovdqu 288(%r8,%rbp,1), %ymm6
  vpblendd $192, %ymm6, %ymm1, %ymm1
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop37_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 864(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 864(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop38:
  movq $-288, %rbp
Lu_avx2lanes521loop38_plane:
  vpermq $177, 288(%rax,%rbp,1), %ymm0
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpermq $10, 288(%rcx,%rbp,1), %ymm1
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop38_plane
  ret
  .p2align 4
Lu_avx2lanes521loop39:
  movq $-288, %rbp
Lu_avx2lanes521loop39_plane:
  vpbroadcastq 296(%rax,%rbp,1), %ymm0
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop39_plane
  ret
  .p2align 4
Lu_avx2lanes521loop40:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop40_plane:
  vpbroadcastq 288(%rax,%rbp,1), %ymm0
  vpbroadcastq 296(%rcx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm5
  vpblendd $63, %ymm5, %ymm0, %ymm0
  vpsubd 288(%rbx,%rbp,1), %ymm0, %ymm5
  vpblendd $63, %ymm5, %ymm0, %ymm0
  vpbroadcastq 296(%rsi,%rbp,1), %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vmovdqu 288(%rdx,%rbp,1), %ymm1
  vmovdqu 288(%rdi,%rbp,1), %ymm6
  vpblendd $192, %ymm6, %ymm1, %ymm1
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop40_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 864(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 864(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop41:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop41_plane:
  vpbroadcastq 304(%rax,%rbp,1), %ymm0
  vpsubd 288(%rcx,%rbp,1), %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop41_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop42:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop42_plane:
  vpbroadcastq 304(%rax,%rbp,1), %ymm0
  vpaddd 288(%rcx,%rbp,1), %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop42_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop43:
  movq $-288, %rbp
Lu_avx2lanes521loop43_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vmovdqu 288(%rcx,%rbp,1), %ymm5
  vpblendd $204, %ymm5, %ymm0, %ymm0
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop43_plane
  ret
  .p2align 4
Lu_avx2lanes521loop44:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop44_plane:
  vpbroadcastq 296(%rax,%rbp,1), %ymm0
  vpsubd 288(%rcx,%rbp,1), %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop44_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop45:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop45_plane:
  vpbroadcastq 296(%rax,%rbp,1), %ymm0
  vpaddd 288(%rcx,%rbp,1), %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop45_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop46:
  movq $-288, %rbp
Lu_avx2lanes521loop46_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vmovdqu 288(%rcx,%rbp,1), %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop46_plane
  ret
  .p2align 4
Lu_avx2lanes521loop47:
  movq $-288, %rbp
Lu_avx2lanes521loop47_plane:
  vpermq $30, 288(%rax,%rbp,1), %ymm0
  vpbroadcastq 288(%rcx,%rbp,1), %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vmovdqu %ymm0, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop47_plane
  ret
  .p2align 4
Lu_avx2lanes521loop48:
  movq $-288, %rbp
Lu_avx2lanes521loop48_plane:
  vpbroadcastq 312(%rax,%rbp,1), %ymm0
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop48_plane
  ret
  .p2align 4
Lu_avx2lanes521loop49:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop49_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpsubd 288(%rcx,%rbp,1), %ymm0, %ymm0
  vpbroadcastq 288(%rbx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rsi,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop49_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rsi), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rsi)
  ret
  .p2align 4
Lu_avx2lanes521loop50:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop50_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpsubd 288(%rcx,%rbp,1), %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop50_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop51:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop51_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpsubd 288(%rcx,%rbp,1), %ymm0, %ymm0
  vpbroadcastq 296(%rbx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rsi,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop51_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rsi), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rsi)
  ret
  .p2align 4
Lu_avx2lanes521loop52:
  movq $-288, %rbp
Lu_avx2lanes521loop52_plane:
  vpbroadcastq 312(%rax,%rbp,1), %ymm0
  vmovdqu 288(%rcx,%rbp,1), %ymm5
  vpblendd $252, %ymm5, %ymm0, %ymm0
  vmovdqu %ymm0, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop52_plane
  ret
  .p2align 4
Lu_avx2lanes521loop53:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop53_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpsubd 288(%rcx,%rbp,1), %ymm0, %ymm0
  vpbroadcastq 304(%rbx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rsi,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop53_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rsi), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rsi)
  ret
  .p2align 4
Lu_avx2lanes521loop54:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop54_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpsubd 288(%rcx,%rbp,1), %ymm0, %ymm0
  vpbroadcastq 312(%rbx,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rsi,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop54_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rsi), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rsi)
  ret
  .p2align 4
Lu_avx2lanes521loop55:
  movq $-288, %rbp
Lu_avx2lanes521loop55_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vmovdqu 288(%rcx,%rbp,1), %ymm1
  vmovdqu 288(%rbx,%rbp,1), %ymm2
  vmovdqu 288(%rsi,%rbp,1), %ymm3
  vshufps $136, %ymm1, %ymm0, %ymm8
  vmovdqu %ymm8, 1152(%rdx,%rbp,4)
  vshufps $136, %ymm3, %ymm2, %ymm9
  vmovdqu %ymm9, 1184(%rdx,%rbp,4)
  vshufps $221, %ymm1, %ymm0, %ymm8
  vmovdqu %ymm8, 1216(%rdx,%rbp,4)
  vshufps $221, %ymm3, %ymm2, %ymm9
  vmovdqu %ymm9, 1248(%rdx,%rbp,4)
  addq $32, %rbp
  jne Lu_avx2lanes521loop55_plane
  ret
  .p2align 4
Lu_avx2lanes521loop56:
  movq $-288, %rbp
Lu_avx2lanes521loop56_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vmovdqu 288(%rcx,%rbp,1), %ymm1
  vmovdqu 288(%rbx,%rbp,1), %ymm2
  vpermq $27, 288(%rsi,%rbp,1), %ymm3
  vshufps $136, %ymm1, %ymm0, %ymm8
  vmovdqu %ymm8, 1152(%rdx,%rbp,4)
  vshufps $136, %ymm3, %ymm2, %ymm9
  vmovdqu %ymm9, 1184(%rdx,%rbp,4)
  vshufps $221, %ymm1, %ymm0, %ymm8
  vmovdqu %ymm8, 1216(%rdx,%rbp,4)
  vshufps $221, %ymm3, %ymm2, %ymm9
  vmovdqu %ymm9, 1248(%rdx,%rbp,4)
  addq $32, %rbp
  jne Lu_avx2lanes521loop56_plane
  ret
  .p2align 4
Lu_avx2lanes521loop57:
  movq $-288, %rbp
Lu_avx2lanes521loop57_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vmovdqu 288(%rcx,%rbp,1), %ymm1
  vpsubd 288(%rax,%rbp,1), %ymm1, %ymm1
  vmovdqu 288(%rbx,%rbp,1), %ymm2
  vpaddd 288(%rax,%rbp,1), %ymm2, %ymm2
  vmovdqu 288(%rsi,%rbp,1), %ymm3
  vpaddd 288(%rax,%rbp,1), %ymm3, %ymm3
  vshufps $136, %ymm1, %ymm0, %ymm8
  vmovdqu %ymm8, 1152(%rdx,%rbp,4)
  vshufps $136, %ymm3, %ymm2, %ymm9
  vmovdqu %ymm9, 1184(%rdx,%rbp,4)
  vshufps $221, %ymm1, %ymm0, %ymm8
  vmovdqu %ymm8, 1216(%rdx,%rbp,4)
  vshufps $221, %ymm3, %ymm2, %ymm9
  vmovdqu %ymm9, 1248(%rdx,%rbp,4)
  addq $32, %rbp
  jne Lu_avx2lanes521loop57_plane
  ret
  .p2align 4
Lu_avx2lanes521loop58:
  vpxor %xmm12, %xmm12, %xmm12
  movq $-288, %rbp
Lu_avx2lanes521loop58_plane:
  vpsubd 288(%rax,%rbp,1), %ymm12, %ymm0
  vmovdqu 288(%rax,%rbp,1), %ymm1
  vpsubd 288(%rcx,%rbp,1), %ymm1, %ymm1
  vpsubd 288(%rbx,%rbp,1), %ymm12, %ymm2
  vpsubd 288(%rax,%rbp,1), %ymm2, %ymm2
  vpermq $27, 288(%rax,%rbp,1), %ymm3
  vpermq $27, 288(%rsi,%rbp,1), %ymm7
  vpsubd %ymm7, %ymm3, %ymm3
  vshufps $136, %ymm1, %ymm0, %ymm8
  vmovdqu %ymm8, 1152(%rdx,%rbp,4)
  vshufps $136, %ymm3, %ymm2, %ymm9
  vmovdqu %ymm9, 1184(%rdx,%rbp,4)
  vshufps $221, %ymm1, %ymm0, %ymm8
  vmovdqu %ymm8, 1216(%rdx,%rbp,4)
  vshufps $221, %ymm3, %ymm2, %ymm9
  vmovdqu %ymm9, 1248(%rdx,%rbp,4)
  addq $32, %rbp
  jne Lu_avx2lanes521loop58_plane
  ret
  .p2align 4
Lu_avx2lanes521loop59:
  vmovdqu 0(%rax), %ymm8
  vmovdqu 32(%rax), %ymm10
  vmovdqu 64(%rax), %ymm9
  vmovdqu 96(%rax), %ymm11
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm6, %xmm6, %xmm6
  vpxor %xmm7, %xmm7, %xmm7
  movq $-288, %rbp
Lu_avx2lanes521loop59_plane:
  vpermd 4352(%r12,%rbp,4), %ymm8, %ymm0
  vpermd 4384(%r12,%rbp,4), %ymm8, %ymm12
  vblendvps %ymm8, %ymm12, %ymm0, %ymm0
  vpermd 3200(%r12,%rbp,4), %ymm9, %ymm1
  vpermd 3232(%r12,%rbp,4), %ymm9, %ymm12
  vblendvps %ymm9, %ymm12, %ymm1, %ymm1
  vpsubd %ymm1, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm12
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm6, %ymm0, %ymm0
  vmovdqu %ymm12, %ymm6
  vpermd 4416(%r12,%rbp,4), %ymm8, %ymm2
  vpermd 4448(%r12,%rbp,4), %ymm8, %ymm12
  vblendvps %ymm8, %ymm12, %ymm2, %ymm2
  vpermd 3264(%r12,%rbp,4), %ymm9, %ymm3
  vpermd 3296(%r12,%rbp,4), %ymm9, %ymm12
  vblendvps %ymm9, %ymm12, %ymm3, %ymm3
  vpsubd %ymm3, %ymm2, %ymm2
  vpaddd %ymm14, %ymm2, %ymm2
  vpsrad $29, %ymm2, %ymm12
  vpand %ymm15, %ymm2, %ymm2
  vpsubd %ymm14, %ymm2, %ymm2
  vpaddd %ymm7, %ymm2, %ymm2
  vmovdqu %ymm12, %ymm7
  vpunpckldq %ymm2, %ymm0, %ymm4
  vmovdqu %ymm4, 288(%rcx,%rbp,1)
  vpunpckhdq %ymm2, %ymm0, %ymm5
  vmovdqu %ymm5, 288(%rbx,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop59_plane
  vpaddd %ymm7, %ymm7, %ymm7
  vpunpckldq %ymm6, %ymm7, %ymm0
  vpaddd 0(%rcx), %ymm0, %ymm0
  vmovdqu %ymm0, 0(%rcx)
  vpunpckhdq %ymm6, %ymm7, %ymm0
  vpaddd 0(%rbx), %ymm0, %ymm0
  vmovdqu %ymm0, 0(%rbx)
  ret
  .p2align 4
Lu_avx2lanes521loop60:
  vmovdqu 0(%rax), %ymm8
  vmovdqu 32(%rax), %ymm10
  vmovdqu 64(%rax), %ymm9
  vmovdqu 96(%rax), %ymm11
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm6, %xmm6, %xmm6
  vpxor %xmm7, %xmm7, %xmm7
  movq $-288, %rbp
Lu_avx2lanes521loop60_plane:
  vpermd 6656(%r12,%rbp,4), %ymm8, %ymm0
  vpermd 6688(%r12,%rbp,4), %ymm8, %ymm12
  vblendvps %ymm8, %ymm12, %ymm0, %ymm0
  vpsignd %ymm10, %ymm0, %ymm0
  vpermd 5504(%r12,%rbp,4), %ymm9, %ymm1
  vpermd 5536(%r12,%rbp,4), %ymm9, %ymm12
  vblendvps %ymm9, %ymm12, %ymm1, %ymm1
  vpsignd %ymm11, %ymm1, %ymm1
  vpsubd %ymm1, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm12
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm6, %ymm0, %ymm0
  vmovdqu %ymm12, %ymm6
  vpermd 6720(%r12,%rbp,4), %ymm8, %ymm2
  vpermd 6752(%r12,%rbp,4), %ymm8, %ymm12
  vblendvps %ymm8, %ymm12, %ymm2, %ymm2
  vpsignd %ymm10, %ymm2, %ymm2
  vpermd 5568(%r12,%rbp,4), %ymm9, %ymm3
  vpermd 5600(%r12,%rbp,4), %ymm9, %ymm12
  vblendvps %ymm9, %ymm12, %ymm3, %ymm3
  vpsignd %ymm11, %ymm3, %ymm3
  vpsubd %ymm3, %ymm2, %ymm2
  vpaddd %ymm14, %ymm2, %ymm2
  vpsrad $29, %ymm2, %ymm12
  vpand %ymm15, %ymm2, %ymm2
  vpsubd %ymm14, %ymm2, %ymm2
  vpaddd %ymm7, %ymm2, %ymm2
  vmovdqu %ymm12, %ymm7
  vpunpckldq %ymm2, %ymm0, %ymm4
  vmovdqu %ymm4, 288(%rcx,%rbp,1)
  vpunpckhdq %ymm2, %ymm0, %ymm5
  vmovdqu %ymm5, 288(%rbx,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop60_plane
  vpaddd %ymm7, %ymm7, %ymm7
  vpunpckldq %ymm6, %ymm7, %ymm0
  vpaddd 0(%rcx), %ymm0, %ymm0
  vmovdqu %ymm0, 0(%rcx)
  vpunpckhdq %ymm6, %ymm7, %ymm0
  vpaddd 0(%rbx), %ymm0, %ymm0
  vmovdqu %ymm0, 0(%rbx)
  ret
  .p2align 4
Lu_avx2lanes521loop61:
  movq $-288, %rbp
Lu_avx2lanes521loop61_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vmovdqu 288(%rcx,%rbp,1), %ymm5
  vpblendd $204, %ymm5, %ymm0, %ymm0
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpermq $49, 288(%rax,%rbp,1), %ymm1
  vmovdqu 288(%rbx,%rbp,1), %ymm6
  vpblendd $204, %ymm6, %ymm1, %ymm1
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop61_plane
  ret
  .p2align 4
Lu_avx2lanes521loop62:
  movq $-288, %rbp
Lu_avx2lanes521loop62_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpbroadcastq 288(%rcx,%rbp,1), %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vmovdqu 288(%rbx,%rbp,1), %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vmovdqu 288(%rsi,%rbp,1), %ymm1
  vpbroadcastq 304(%rcx,%rbp,1), %ymm6
  vpblendd $12, %ymm6, %ymm1, %ymm1
  vmovdqu 288(%rdx,%rbp,1), %ymm6
  vpblendd $192, %ymm6, %ymm1, %ymm1
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop62_plane
  ret
  .p2align 4
Lu_avx2lanes521loop63:
  movq $-288, %rbp
Lu_avx2lanes521loop63_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpbroadcastq 296(%rcx,%rbp,1), %ymm5
  vpblendd $192, %ymm5, %ymm0, %ymm0
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vmovdqu 288(%rbx,%rbp,1), %ymm1
  vmovdqu 288(%rsi,%rbp,1), %ymm6
  vpblendd $192, %ymm6, %ymm1, %ymm1
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop63_plane
  ret
  .p2align 4
Lu_avx2lanes521loop64:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm4, %xmm4, %xmm4
  movq $-288, %rbp
Lu_avx2lanes521loop64_plane:
  vpbroadcastq 312(%rax,%rbp,1), %ymm0
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vmovdqu 288(%rcx,%rbp,1), %ymm1
  vpsubd 288(%rbx,%rbp,1), %ymm1, %ymm1
  vpaddd %ymm14, %ymm1, %ymm1
  vpsrad $29, %ymm1, %ymm6
  vpand %ymm15, %ymm1, %ymm1
  vpsubd %ymm14, %ymm1, %ymm1
  vpaddd %ymm4, %ymm1, %ymm1
  vmovdqu %ymm6, %ymm4
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop64_plane
  vpshufd $0xb1, %ymm4, %ymm4
  vpsllvd %ymm13, %ymm4, %ymm4
  vpaddd 0(%r12), %ymm4, %ymm0
  vmovdqu %ymm0, 0(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop65:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm4, %xmm4, %xmm4
  movq $-288, %rbp
Lu_avx2lanes521loop65_plane:
  vpbroadcastq 312(%rax,%rbp,1), %ymm0
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vmovdqu 288(%rcx,%rbp,1), %ymm1
  vpaddd 288(%rbx,%rbp,1), %ymm1, %ymm1
  vpaddd %ymm14, %ymm1, %ymm1
  vpsrad $29, %ymm1, %ymm6
  vpand %ymm15, %ymm1, %ymm1
  vpsubd %ymm14, %ymm1, %ymm1
  vpaddd %ymm4, %ymm1, %ymm1
  vmovdqu %ymm6, %ymm4
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop65_plane
  vpshufd $0xb1, %ymm4, %ymm4
  vpsllvd %ymm13, %ymm4, %ymm4
  vpaddd 0(%r12), %ymm4, %ymm0
  vmovdqu %ymm0, 0(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop66:
  movq $-288, %rbp
Lu_avx2lanes521loop66_plane:
  vpermq $27, 288(%rax,%rbp,1), %ymm0
  vmovdqu %ymm0, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop66_plane
  ret
  .p2align 4
Lu_avx2lanes521loop67:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop67_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpaddd 288(%rax,%rbp,1), %ymm0, %ymm5
  vpblendd $3, %ymm5, %ymm0, %ymm0
  vpbroadcastq 312(%rcx,%rbp,1), %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 1152(%r12,%rbp,1)
  vpbroadcastq 296(%rbx,%rbp,1), %ymm1
  vpbroadcastq 304(%rsi,%rbp,1), %ymm6
  vpblendd $12, %ymm6, %ymm1, %ymm1
  vmovdqu %ymm1, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop67_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 864(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 864(%r12)
  ret
  .p2align 4
Lu_avx2lanes521loop68:
  movq $-288, %rbp
Lu_avx2lanes521loop68_plane:
  vpbroadcastq 296(%rax,%rbp,1), %ymm0
  vmovdqu %ymm0, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop68_plane
  ret
  .p2align 4
Lu_avx2lanes521loop69:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop69_plane:
  vpbroadcastq 296(%rax,%rbp,1), %ymm0
  vpbroadcastq 296(%rax,%rbp,1), %ymm5
  vpsubd %ymm5, %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%rcx,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop69_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%rcx), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%rcx)
  ret
  .p2align 4
Lu_avx2lanes521loop70:
  movq $-288, %rbp
Lu_avx2lanes521loop70_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpbroadcastq 288(%rcx,%rbp,1), %ymm5
  vpblendd $12, %ymm5, %ymm0, %ymm0
  vmovdqu %ymm0, 288(%rbx,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop70_plane
  ret
  .p2align 4
Lu_avx2lanes521loop71:
  vmovdqu 0(%rax), %ymm8
  vmovdqu 32(%rax), %ymm10
  vmovdqu 64(%rax), %ymm9
  vmovdqu 96(%rax), %ymm11
  movq $-288, %rbp
Lu_avx2lanes521loop71_plane:
  vpermd 4352(%r12,%rbp,4), %ymm8, %ymm0
  vpermd 4384(%r12,%rbp,4), %ymm8, %ymm12
  vblendvps %ymm8, %ymm12, %ymm0, %ymm0
  vpermd 3200(%r12,%rbp,4), %ymm9, %ymm1
  vpermd 3232(%r12,%rbp,4), %ymm9, %ymm12
  vblendvps %ymm9, %ymm12, %ymm1, %ymm1
  vpaddd %ymm1, %ymm0, %ymm0
  vpermd 4416(%r12,%rbp,4), %ymm8, %ymm2
  vpermd 4448(%r12,%rbp,4), %ymm8, %ymm12
  vblendvps %ymm8, %ymm12, %ymm2, %ymm2
  vpermd 3264(%r12,%rbp,4), %ymm9, %ymm3
  vpermd 3296(%r12,%rbp,4), %ymm9, %ymm12
  vblendvps %ymm9, %ymm12, %ymm3, %ymm3
  vpaddd %ymm3, %ymm2, %ymm2
  vpunpckldq %ymm2, %ymm0, %ymm4
  vmovdqu %ymm4, 288(%rcx,%rbp,1)
  vpunpckhdq %ymm2, %ymm0, %ymm5
  vmovdqu %ymm5, 288(%rbx,%rbp,1)
  vpunpckldq %ymm3, %ymm1, %ymm4
  vmovdqu %ymm4, 288(%rsi,%rbp,1)
  vpunpckhdq %ymm3, %ymm1, %ymm5
  vmovdqu %ymm5, 288(%rdx,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop71_plane
  ret
  .p2align 4
Lu_avx2lanes521loop72:
  vmovdqu 0(%rax), %ymm8
  vmovdqu 32(%rax), %ymm10
  vmovdqu 64(%rax), %ymm9
  vmovdqu 96(%rax), %ymm11
  movq $-288, %rbp
Lu_avx2lanes521loop72_plane:
  vpermd 5504(%r12,%rbp,4), %ymm9, %ymm0
  vpermd 5536(%r12,%rbp,4), %ymm9, %ymm12
  vblendvps %ymm9, %ymm12, %ymm0, %ymm0
  vpsignd %ymm11, %ymm0, %ymm0
  vpermd 5568(%r12,%rbp,4), %ymm9, %ymm1
  vpermd 5600(%r12,%rbp,4), %ymm9, %ymm12
  vblendvps %ymm9, %ymm12, %ymm1, %ymm1
  vpsignd %ymm11, %ymm1, %ymm1
  vpunpckldq %ymm1, %ymm0, %ymm4
  vmovdqu %ymm4, 288(%rcx,%rbp,1)
  vpunpckhdq %ymm1, %ymm0, %ymm5
  vmovdqu %ymm5, 288(%rbx,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop72_plane
  ret
  .p2align 4
Lu_avx2lanes521loop73:
  vpbroadcastq Lu_constants+192(%rip), %ymm15
  vpbroadcastq Lu_constants+200(%rip), %ymm14
  vpbroadcastq Lu_constants+208(%rip), %ymm13
  vpxor %xmm3, %xmm3, %xmm3
  movq $-288, %rbp
Lu_avx2lanes521loop73_plane:
  vmovdqu 288(%rax,%rbp,1), %ymm0
  vpaddd 288(%rcx,%rbp,1), %ymm0, %ymm0
  vpsubd 288(%rbx,%rbp,1), %ymm0, %ymm0
  vpaddd %ymm14, %ymm0, %ymm0
  vpsrad $29, %ymm0, %ymm5
  vpand %ymm15, %ymm0, %ymm0
  vpsubd %ymm14, %ymm0, %ymm0
  vpaddd %ymm3, %ymm0, %ymm0
  vmovdqu %ymm5, %ymm3
  vmovdqu %ymm0, 288(%r12,%rbp,1)
  addq $32, %rbp
  jne Lu_avx2lanes521loop73_plane
  vpshufd $0xb1, %ymm3, %ymm3
  vpsllvd %ymm13, %ymm3, %ymm3
  vpaddd 0(%r12), %ymm3, %ymm0
  vmovdqu %ymm0, 0(%r12)
  ret
  .p2align 4
Lu_avx2chain521clear:
  vpxor %xmm0, %xmm0, %xmm0
  vmovq %xmm0, 9856(%rdi)
  vmovq %xmm0, 9888(%rdi)
  vmovq %xmm0, 10112(%rdi)
  vmovq %xmm0, 10144(%rdi)
  vmovq %xmm0, 6016(%rdi)
  vmovq %xmm0, 6048(%rdi)
  vmovq %xmm0, 4992(%rdi)
  vmovq %xmm0, 5024(%rdi)
  vmovq %xmm0, 5760(%rdi)
  vmovq %xmm0, 5792(%rdi)
  vmovq %xmm0, 7040(%rdi)
  vmovq %xmm0, 7072(%rdi)
  vmovq %xmm0, 3456(%rdi)
  vmovq %xmm0, 3488(%rdi)
  vmovq %xmm0, 2432(%rdi)
  vmovq %xmm0, 2464(%rdi)
  vmovq %xmm0, 10624(%rdi)
  vmovq %xmm0, 10656(%rdi)
  vmovq %xmm0, 3968(%rdi)
  vmovq %xmm0, 4000(%rdi)
  vmovq %xmm0, 4224(%rdi)
  vmovq %xmm0, 4256(%rdi)
  vmovq %xmm0, 4736(%rdi)
  vmovq %xmm0, 4768(%rdi)
  vmovq %xmm0, 6784(%rdi)
  vmovq %xmm0, 6816(%rdi)
  vmovq %xmm0, 6528(%rdi)
  vmovq %xmm0, 6560(%rdi)
  vmovq %xmm0, 384(%rdi)
  vmovq %xmm0, 416(%rdi)
  vmovq %xmm0, 896(%rdi)
  vmovq %xmm0, 928(%rdi)
  vmovq %xmm0, 7296(%rdi)
  vmovq %xmm0, 7328(%rdi)
  vmovq %xmm0, 8064(%rdi)
  vmovq %xmm0, 8096(%rdi)
  vmovq %xmm0, 1920(%rdi)
  vmovq %xmm0, 1952(%rdi)
  vmovq %xmm0, 2176(%rdi)
  vmovq %xmm0, 2208(%rdi)
  vmovq %xmm0, 3200(%rdi)
  vmovq %xmm0, 3232(%rdi)
  vmovq %xmm0, 8320(%rdi)
  vmovq %xmm0, 8352(%rdi)
  vmovq %xmm0, 128(%rdi)
  vmovq %xmm0, 160(%rdi)
  vmovq %xmm0, 640(%rdi)
  vmovq %xmm0, 672(%rdi)
  vmovq %xmm0, 8832(%rdi)
  vmovq %xmm0, 8864(%rdi)
  vmovq %xmm0, 3712(%rdi)
  vmovq %xmm0, 3744(%rdi)
  vmovq %xmm0, 9344(%rdi)
  vmovq %xmm0, 9376(%rdi)
  vmovq %xmm0, 7808(%rdi)
  vmovq %xmm0, 7840(%rdi)
  vmovq %xmm0, 9600(%rdi)
  vmovq %xmm0, 9632(%rdi)
  vmovq %xmm0, 1152(%rdi)
  vmovq %xmm0, 1184(%rdi)
  vmovq %xmm0, 5248(%rdi)
  vmovq %xmm0, 5280(%rdi)
  vmovq %xmm0, 5504(%rdi)
  vmovq %xmm0, 5536(%rdi)
  vmovq %xmm0, 2944(%rdi)
  vmovq %xmm0, 2976(%rdi)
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
