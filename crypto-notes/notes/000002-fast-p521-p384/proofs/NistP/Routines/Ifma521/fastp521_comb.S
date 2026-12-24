#include "fastp_asm.h"
FASTP_TEXT cut_text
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
  int3
  .p2align 4
Lu_ifma521double:
  jmp Lu_ifma521double_loop
  .p2align 6, 0xcc
Lu_ifma521double_loop:
  testl %ebp, %ebp
  je Lu_ifma521double_free0
  lfence
Lu_ifma521double_free0:
  valignq $3, %ymm0, %ymm1, %ymm16
  vpxorq %xmm17, %xmm17, %xmm17
  vpxorq %xmm18, %xmm18, %xmm18
  vpxorq %xmm19, %xmm19, %xmm19
  vpxorq %xmm20, %xmm20, %xmm20
  vmovdqu %ymm1, 2656(%r14)
  vmovdqu64 %ymm16, 2560(%r14)
  vpxorq %xmm21, %xmm21, %xmm21
  vpmadd52luq %ymm16, %ymm16, %ymm21
  vpxorq %xmm22, %xmm22, %xmm22
  valignq $3, %ymm1, %ymm2, %ymm23
  vpbroadcastq Lu_constants+936(%rip), %ymm6
  vpaddq %ymm0, %ymm0, %ymm24
  vpbroadcastq 584(%r9), %ymm25
  valignq $1, %ymm23, %ymm24, %ymm26
  valignq $2, %ymm1, %ymm2, %ymm27
  vpmadd52huq %ymm16, %ymm16, %ymm19
  vpmadd52luq %ymm26, %ymm27, %ymm17
  vpbroadcastq 568(%r9), %ymm28
  vpbroadcastq 528(%r9), %ymm29
  vpxorq %xmm30, %xmm30, %xmm30
  vpmadd52luq %ymm28, %ymm3, %ymm20
  vpmadd52huq %ymm16, %ymm24, %ymm22
  vpxorq %xmm31, %xmm31, %xmm31
  vpmadd52luq %ymm16, %ymm24, %ymm17
  vpmadd52luq %ymm27, %ymm24, %ymm21
  vpxorq %xmm7, %xmm7, %xmm7
  vmovdqu Lu_wide+36288(%rip), %ymm8
  vpmadd52huq %ymm1, %ymm23, %ymm30
  vpxorq %xmm9, %xmm9, %xmm9
  vpbroadcastq 536(%r9), %ymm10
  valignq $3, %ymm23, %ymm24, %ymm11
  vpmadd52huq %ymm27, %ymm24, %ymm19
  vpmadd52huq %ymm11, %ymm1, %ymm22
  valignq $1, %ymm3, %ymm4, %ymm12
  vpmadd52luq %ymm0, %ymm0, %ymm9
  vpmadd52luq %ymm16, %ymm26, %ymm9
  vpmadd52huq %ymm10, %ymm3, %ymm18
  vpmadd52huq %ymm29, %ymm12, %ymm18
  valignq $2, %ymm23, %ymm24, %ymm24
  vpmadd52huq %ymm26, %ymm27, %ymm22
  vpmadd52luq %ymm11, %ymm23, %ymm21
  valignq $1, %ymm1, %ymm2, %ymm2
  vpmadd52huq %ymm2, %ymm27, %ymm30
  vpmadd52luq %ymm2, %ymm27, %ymm9
  vpmadd52luq %ymm24, %ymm26, %ymm21
  vmovdqu64 %ymm23, 2624(%r14)
  vmovdqu64 %ymm26, 2432(%r14)
  valignq $3, %ymm3, %ymm4, %ymm13
  vpsubq 640(%r9), %ymm8, %ymm8
  valignq $2, %ymm0, %ymm1, %ymm14
  vmovdqu64 %ymm24, 2592(%r14)
  vpmadd52huq %ymm14, %ymm24, %ymm30
  vpmadd52huq %ymm16, %ymm26, %ymm30
  vpmadd52huq %ymm11, %ymm23, %ymm19
  vpmadd52huq %ymm24, %ymm2, %ymm22
  vpmadd52luq %ymm24, %ymm2, %ymm17
  vpmadd52huq %ymm24, %ymm26, %ymm19
  valignq $1, %ymm0, %ymm1, %ymm15
  vpaddq %ymm14, %ymm14, %ymm16
  vpmadd52huq %ymm15, %ymm11, %ymm30
  vpmadd52luq %ymm11, %ymm1, %ymm17
  vpmadd52luq %ymm1, %ymm23, %ymm9
  vmovdqu %ymm15, 2720(%r14)
  vmovdqu64 %ymm27, 2464(%r14)
  vpmadd52luq %ymm14, %ymm24, %ymm9
  vmovdqu %ymm11, 2528(%r14)
  vpmadd52luq %ymm10, %ymm4, %ymm20
  vpmadd52luq %ymm1, %ymm16, %ymm21
  vpmadd52luq %ymm10, %ymm3, %ymm31
  vpsubq 608(%r9), %ymm6, %ymm24
  vpxorq %xmm26, %xmm26, %xmm26
  vpaddq %ymm15, %ymm15, %ymm27
  vpmadd52luq %ymm14, %ymm27, %ymm17
  vpmadd52luq %ymm15, %ymm11, %ymm9
  vpmadd52luq %ymm2, %ymm27, %ymm21
  vpmadd52huq %ymm14, %ymm27, %ymm22
  vmovdqu %ymm2, 2496(%r14)
  vpmadd52luq %ymm29, %ymm12, %ymm31
  vpmadd52huq %ymm1, %ymm16, %ymm19
  vpmadd52huq %ymm2, %ymm27, %ymm19
  vpbroadcastq 520(%r9), %ymm16
  valignq $1, %ymm4, %ymm5, %ymm27
  valignq $2, %ymm3, %ymm4, %ymm1
  vpbroadcastq 512(%r9), %ymm2
  vpbroadcastq 552(%r9), %ymm6
  vpbroadcastq 544(%r9), %ymm11
  vpmadd52huq %ymm16, %ymm1, %ymm18
  valignq $3, %ymm4, %ymm5, %ymm15
  vpmadd52huq %ymm28, %ymm3, %ymm26
  vpmadd52huq %ymm2, %ymm13, %ymm18
  vpaddq %ymm18, %ymm18, %ymm18
  vmovdqu %ymm0, 2752(%r14)
  vpmadd52huq %ymm25, %ymm27, %ymm18
  vpaddq %ymm17, %ymm17, %ymm17
  valignq $2, %ymm4, %ymm5, %ymm5
  vpmadd52huq %ymm10, %ymm4, %ymm26
  vpaddq %ymm9, %ymm9, %ymm9
  vpmadd52huq %ymm0, %ymm0, %ymm30
  vpmadd52luq %ymm28, %ymm13, %ymm24
  vpmadd52huq %ymm2, %ymm15, %ymm26
  vpmadd52luq %ymm16, %ymm1, %ymm31
  vpmadd52luq %ymm10, %ymm15, %ymm24
  vpmadd52luq %ymm25, %ymm27, %ymm8
  vpmadd52huq %ymm11, %ymm13, %ymm26
  vpaddq %ymm22, %ymm22, %ymm22
  vpmadd52huq %ymm23, %ymm23, %ymm22
  vpmadd52luq %ymm6, %ymm27, %ymm24
  vpmadd52luq %ymm2, %ymm13, %ymm31
  vpmadd52luq %ymm23, %ymm23, %ymm17
  vpaddq %ymm3, %ymm3, %ymm23
  vpmadd52huq %ymm25, %ymm12, %ymm7
  vpmadd52huq %ymm6, %ymm1, %ymm26
  vpbroadcastq 576(%r9), %ymm0
  vpmadd52luq %ymm0, %ymm1, %ymm24
  vpmadd52luq %ymm29, %ymm27, %ymm20
  vpmadd52luq %ymm11, %ymm13, %ymm20
  vpmadd52luq %ymm28, %ymm15, %ymm8
  vmovdqu %ymm14, 2688(%r14)
  vpmadd52huq %ymm6, %ymm27, %ymm7
  vpmadd52huq %ymm29, %ymm27, %ymm26
  vpmadd52huq %ymm10, %ymm15, %ymm7
  vpmadd52luq %ymm11, %ymm5, %ymm24
  vpaddq %ymm31, %ymm31, %ymm10
  vpmadd52huq %ymm0, %ymm1, %ymm7
  valignq $1, %ymm15, %ymm23, %ymm27
  vmovdqa64 %ymm19, %ymm31
  vmovdqu Lu_wide+36320(%rip), %ymm14
  vpermt2q %ymm22, %ymm14, %ymm31
  vpmadd52huq %ymm28, %ymm13, %ymm7
  vmovdqu Lu_wide+36352(%rip), %ymm13
  vpmadd52luq %ymm29, %ymm27, %ymm24
  vpermt2q %ymm30, %ymm13, %ymm19
  vpmadd52huq %ymm29, %ymm27, %ymm7
  vpmadd52huq %ymm0, %ymm5, %ymm18
  vpmadd52luq %ymm6, %ymm1, %ymm20
  vpmadd52huq %ymm16, %ymm5, %ymm26
  vpmadd52luq %ymm16, %ymm5, %ymm20
  vpbroadcastq 592(%r9), %ymm29
  vpmadd52huq %ymm28, %ymm15, %ymm18
  vpmadd52luq %ymm29, %ymm3, %ymm24
  vpbroadcastq 184(%r9), %ymm28
  vmovdqa64 %ymm17, %ymm1
  vpermt2q %ymm30, %ymm14, %ymm22
  vpmadd52luq %ymm0, %ymm5, %ymm8
  vpmadd52luq %ymm2, %ymm15, %ymm20
  vpaddq %ymm21, %ymm21, %ymm21{%k1}
  vmovdqu64 Lu_wide+36416(%rip), %ymm30
  vpermt2q %ymm21, %ymm30, %ymm1
  vmovdqu64 Lu_wide+36448(%rip), %ymm30
  vpsllvq %ymm30, %ymm22, %ymm22
  vpaddq %ymm22, %ymm1, %ymm22
  valignq $2, %ymm15, %ymm23, %ymm1
  vmovdqa64 %ymm21, %ymm21
  vpermt2q %ymm9, %ymm14, %ymm17
  valignq $3, %ymm15, %ymm23, %ymm23
  vpmadd52huq %ymm16, %ymm1, %ymm7
  vpmadd52luq %ymm2, %ymm23, %ymm24
  vpmadd52huq %ymm29, %ymm3, %ymm7
  vpbroadcastq Lu_constants+384(%rip), %ymm3
  vmovdqu Lu_wide+36480(%rip), %ymm14
  vpmadd52luq %ymm29, %ymm4, %ymm8
  vpermt2q %ymm9, %ymm13, %ymm21
  vmovdqu Lu_wide+36384(%rip), %ymm9
  vpxorq %xmm13, %xmm13, %xmm13
  vpmadd52luq %ymm25, %ymm12, %ymm24
  vpbroadcastq Lu_constants+944(%rip), %ymm15
  vpsllvq %ymm9, %ymm31, %ymm9
  vpsubq 672(%r9), %ymm15, %ymm31
  vpmadd52luq %ymm29, %ymm27, %ymm31
  vpmadd52huq %ymm11, %ymm5, %ymm7
  vpmadd52huq %ymm29, %ymm4, %ymm18
  vpsllvq %ymm30, %ymm19, %ymm5
  vpaddq %ymm5, %ymm17, %ymm5
  vpaddq %ymm9, %ymm21, %ymm9
  vpandq %ymm14, %ymm5, %ymm15
  vpsrlq $47, %ymm9, %ymm17
  vpaddq %ymm17, %ymm15, %ymm17
  vpmadd52luq %ymm0, %ymm23, %ymm31
  vpbroadcastq 136(%r9), %ymm19
  vpxorq %xmm21, %xmm21, %xmm21
  vpmadd52luq %ymm25, %ymm1, %ymm31
  vpbroadcastq 208(%r9), %ymm30
  valignq $3, %ymm5, %ymm22, %ymm15
  vpandq %ymm3, %ymm9, %ymm3
  vpbroadcastq 560(%r9), %ymm9
  vpsrlq $48, %ymm15, %ymm15
  vpaddq %ymm15, %ymm3, %ymm3
  vpmadd52luq %ymm30, %ymm3, %ymm13
  vpmadd52luq %ymm9, %ymm4, %ymm24
  vpsrlq $47, %ymm5, %ymm5
  vpmadd52huq %ymm9, %ymm12, %ymm26
  vpaddq %ymm26, %ymm26, %ymm26
  vpmadd52luq %ymm9, %ymm12, %ymm20
  vpbroadcastq Lu_constants+288(%rip), %ymm12
  vpmadd52huq %ymm9, %ymm4, %ymm7
  vpmadd52huq %ymm0, %ymm23, %ymm26
  vpmadd52huq %ymm29, %ymm27, %ymm26
  vpmadd52huq %ymm25, %ymm1, %ymm26
  vpbroadcastq 176(%r9), %ymm25
  vpbroadcastq 152(%r9), %ymm29
  vpandq %ymm12, %ymm22, %ymm0
  vpmadd52luq %ymm9, %ymm27, %ymm8
  vpxorq %xmm22, %xmm22, %xmm22
  vpaddq %ymm5, %ymm0, %ymm0
  vpmadd52huq %ymm9, %ymm27, %ymm18
  vpaddq %ymm20, %ymm20, %ymm4
  vpmadd52huq %ymm6, %ymm1, %ymm18
  valignq $1, %ymm3, %ymm17, %ymm20
  vpxorq %xmm27, %xmm27, %xmm27
  vpmadd52luq %ymm29, %ymm3, %ymm21
  vmovdqu64 %ymm20, 2816(%r14)
  vpaddq %ymm4, %ymm31, %ymm4
  vpxorq %xmm31, %xmm31, %xmm31
  vpmadd52luq %ymm6, %ymm1, %ymm8
  vpmadd52luq %ymm11, %ymm23, %ymm8
  vpmadd52luq %ymm29, %ymm17, %ymm27
  vpbroadcastq 128(%r9), %ymm5
  vpbroadcastq 192(%r9), %ymm6
  vpaddq %ymm10, %ymm8, %ymm8
  vpmadd52huq %ymm11, %ymm23, %ymm18
  valignq $3, %ymm18, %ymm26, %ymm9
  valignq $2, %ymm17, %ymm0, %ymm26
  vpsllq $5, %ymm18, %ymm10
  vpaddq %ymm10, %ymm4, %ymm4
  vpxorq %xmm18, %xmm18, %xmm18
  vpmadd52huq %ymm2, %ymm23, %ymm7
  vpmadd52huq %ymm29, %ymm3, %ymm22
  vpmadd52huq %ymm25, %ymm17, %ymm18
  vpsllq $4, %ymm9, %ymm2
  vpmadd52luq %ymm25, %ymm20, %ymm27
  vpaddq %ymm0, %ymm4, %ymm23
  vpbroadcastq 144(%r9), %ymm4
  valignq $1, %ymm17, %ymm0, %ymm9
  vpbroadcastq 168(%r9), %ymm10
  vpmadd52luq %ymm10, %ymm9, %ymm13
  vpmadd52luq %ymm16, %ymm1, %ymm24
  vpmadd52luq %ymm25, %ymm17, %ymm13
  vpmadd52huq %ymm30, %ymm3, %ymm18
  vpmadd52huq %ymm29, %ymm17, %ymm31
  vpbroadcastq 200(%r9), %ymm16
  vpsllq $5, %ymm7, %ymm1
  vpaddq %ymm1, %ymm8, %ymm1
  vpmadd52luq %ymm16, %ymm20, %ymm13
  valignq $3, %ymm17, %ymm0, %ymm0
  vpmadd52huq %ymm19, %ymm26, %ymm31
  vpaddq %ymm17, %ymm1, %ymm1
  vpmadd52huq %ymm25, %ymm20, %ymm31
  valignq $3, %ymm3, %ymm17, %ymm7
  vpmadd52huq %ymm28, %ymm7, %ymm18
  vpmadd52luq %ymm28, %ymm7, %ymm13
  vpmadd52luq %ymm5, %ymm7, %ymm21
  vpmadd52huq %ymm4, %ymm20, %ymm22
  valignq $2, %ymm3, %ymm17, %ymm8
  vpmadd52huq %ymm6, %ymm8, %ymm18
  vpmadd52huq %ymm19, %ymm8, %ymm22
  vpmadd52huq %ymm5, %ymm7, %ymm22
  vpaddq %ymm22, %ymm22, %ymm22
  vpmadd52huq %ymm16, %ymm20, %ymm18
  vpmadd52huq %ymm30, %ymm17, %ymm22
  vmovdqu %ymm8, 2784(%r14)
  vpmadd52huq %ymm4, %ymm9, %ymm31
  vpmadd52luq %ymm10, %ymm8, %ymm27
  vpmadd52luq %ymm19, %ymm8, %ymm21
  vpaddq %ymm3, %ymm3, %ymm11
  vpmadd52luq %ymm4, %ymm20, %ymm21
  vpaddq %ymm21, %ymm21, %ymm20
  vpmadd52luq %ymm16, %ymm9, %ymm20
  vpmadd52huq %ymm28, %ymm3, %ymm31
  vpmadd52luq %ymm6, %ymm26, %ymm20
  vpmadd52huq %ymm10, %ymm9, %ymm18
  vpaddq %ymm2, %ymm24, %ymm2
  vpaddq %ymm3, %ymm2, %ymm2
  vpmadd52luq %ymm19, %ymm26, %ymm27
  valignq $1, %ymm0, %ymm11, %ymm21
  vpmadd52luq %ymm5, %ymm0, %ymm27
  vpmadd52huq %ymm10, %ymm8, %ymm31
  vpmadd52huq %ymm25, %ymm21, %ymm22
  vpmadd52luq %ymm29, %ymm0, %ymm13
  vpmadd52luq %ymm6, %ymm8, %ymm13
  vpmadd52luq %ymm25, %ymm21, %ymm20
  vpmadd52huq %ymm6, %ymm26, %ymm22
  vpandq %ymm14, %ymm1, %ymm8
  vpmadd52luq %ymm28, %ymm3, %ymm27
  vpsrlq $47, %ymm1, %ymm15
  vpmadd52luq %ymm30, %ymm17, %ymm20
  vpmadd52luq %ymm4, %ymm21, %ymm13
  valignq $3, %ymm1, %ymm23, %ymm1
  vpsrlq $48, %ymm1, %ymm1
  vpmadd52luq %ymm4, %ymm9, %ymm27
  valignq $3, %ymm0, %ymm11, %ymm24
  vpbroadcastq 160(%r9), %ymm25
  vpmadd52huq %ymm28, %ymm0, %ymm22
  vpmadd52luq %ymm28, %ymm0, %ymm20
  vpmadd52huq %ymm5, %ymm24, %ymm18
  vpmadd52luq %ymm25, %ymm7, %ymm27
  vpaddq %ymm27, %ymm27, %ymm27
  vpmadd52luq %ymm6, %ymm24, %ymm27
  vmovdqu %ymm9, 2848(%r14)
  vpmadd52huq %ymm29, %ymm0, %ymm18
  vpmadd52huq %ymm25, %ymm26, %ymm18
  vpxorq %xmm28, %xmm28, %xmm28
  vmovdqu64 %ymm26, 2880(%r14)
  vpmadd52huq %ymm16, %ymm9, %ymm22
  vpsrlq $47, %ymm2, %ymm9
  vpmadd52huq %ymm5, %ymm0, %ymm31
  vpbroadcastq Lu_constants+384(%rip), %ymm29
  vpandq %ymm29, %ymm2, %ymm2
  vpaddq %ymm9, %ymm8, %ymm8
  vpaddq %ymm1, %ymm2, %ymm1
  valignq $2, %ymm0, %ymm11, %ymm2
  valignq $3, %ymm1, %ymm8, %ymm9
  vpmadd52luq %ymm5, %ymm24, %ymm13
  vpmadd52huq %ymm25, %ymm24, %ymm22
  vpmadd52huq %ymm4, %ymm21, %ymm18
  vpmadd52luq %ymm19, %ymm2, %ymm13
  vpmadd52huq %ymm25, %ymm7, %ymm31
  vpmadd52luq %ymm25, %ymm26, %ymm13
  vpaddq %ymm31, %ymm31, %ymm26
  vpmadd52huq %ymm6, %ymm24, %ymm26
  vpmadd52luq %ymm10, %ymm2, %ymm20
  vpxorq %xmm31, %xmm31, %xmm31
  vpmadd52huq %ymm19, %ymm2, %ymm18
  vpaddq %ymm1, %ymm1, %ymm19
  vpsllq $5, %ymm18, %ymm4
  vpandq %ymm12, %ymm23, %ymm5
  vpmadd52huq %ymm16, %ymm2, %ymm26
  vpmadd52luq %ymm25, %ymm24, %ymm20
  vpxorq %xmm18, %xmm18, %xmm18
  vmovdqu %ymm8, 736(%r9)
  vpxorq %xmm23, %xmm23, %xmm23
  vpmadd52huq %ymm10, %ymm2, %ymm22
  vpmadd52luq %ymm30, %ymm21, %ymm27
  vmovdqu %ymm2, 2912(%r14)
  vpaddq %ymm15, %ymm5, %ymm5
  vpmadd52luq %ymm16, %ymm2, %ymm27
  vmovdqu %ymm5, 768(%r9)
  valignq $3, %ymm8, %ymm5, %ymm16
  valignq $3, %ymm16, %ymm19, %ymm25
  vpmadd52luq %ymm9, %ymm9, %ymm28
  valignq $2, %ymm8, %ymm5, %ymm2
  valignq $1, %ymm16, %ymm19, %ymm6
  vpmadd52huq %ymm6, %ymm2, %ymm18
  vpmadd52luq %ymm2, %ymm19, %ymm28
  vpmadd52huq %ymm30, %ymm21, %ymm26
  vpsllq $5, %ymm22, %ymm10
  vpmadd52luq %ymm9, %ymm19, %ymm31
  vpxorq %xmm30, %xmm30, %xmm30
  vpmadd52luq %ymm25, %ymm8, %ymm31
  vmovdqu %ymm1, 704(%r9)
  valignq $1, %ymm1, %ymm8, %ymm15
  vpmadd52huq %ymm9, %ymm19, %ymm18
  vpmadd52huq %ymm9, %ymm9, %ymm23
  vpaddq %ymm10, %ymm27, %ymm10
  valignq $3, %ymm22, %ymm26, %ymm22
  vpsllq $4, %ymm22, %ymm22
  vpmadd52luq %ymm25, %ymm16, %ymm28
  vpxorq %xmm26, %xmm26, %xmm26
  vpmadd52huq %ymm25, %ymm16, %ymm23
  vpbroadcastq Lu_constants+952(%rip), %ymm27
  vpaddq %ymm4, %ymm20, %ymm4
  vpmadd52huq %ymm25, %ymm8, %ymm18
  vpaddq %ymm22, %ymm13, %ymm13
  vpmadd52luq %ymm1, %ymm1, %ymm30
  valignq $1, %ymm8, %ymm5, %ymm20
  vpmadd52huq %ymm9, %ymm6, %ymm26
  vpmadd52luq %ymm9, %ymm6, %ymm30
  vpmadd52huq %ymm2, %ymm19, %ymm23
  valignq $2, %ymm16, %ymm19, %ymm19
  vpmadd52huq %ymm19, %ymm6, %ymm23
  vpmadd52huq %ymm8, %ymm16, %ymm26
  vpmadd52luq %ymm20, %ymm2, %ymm30
  vpmadd52luq %ymm15, %ymm25, %ymm30
  vmovdqu Lu_wide+36512(%rip), %ymm9
  vpmadd52luq %ymm19, %ymm20, %ymm31
  vpaddq %ymm15, %ymm15, %ymm22
  vpmadd52huq %ymm20, %ymm22, %ymm23
  vpsubq %ymm4, %ymm9, %ymm9
  vpmadd52luq %ymm6, %ymm2, %ymm31
  vpmadd52huq %ymm15, %ymm25, %ymm26
  valignq $2, %ymm1, %ymm8, %ymm25
  vpmadd52huq %ymm25, %ymm22, %ymm18
  vpsubq %ymm10, %ymm27, %ymm15
  vpmadd52huq %ymm19, %ymm20, %ymm18
  vpmadd52luq %ymm20, %ymm22, %ymm28
  vpaddq %ymm18, %ymm18, %ymm18
  vpxorq %xmm27, %xmm27, %xmm27
  vpmadd52huq %ymm3, %ymm3, %ymm27
  vpmadd52luq %ymm25, %ymm22, %ymm31
  vpbroadcastq Lu_constants+960(%rip), %ymm22
  vpsubq %ymm13, %ymm22, %ymm22
  vpmadd52huq %ymm20, %ymm2, %ymm26
  vpaddq %ymm31, %ymm31, %ymm20
  vpmadd52luq %ymm8, %ymm16, %ymm30
  vpmadd52huq %ymm16, %ymm16, %ymm18
  vpmadd52luq %ymm19, %ymm6, %ymm28
  vpmadd52luq %ymm25, %ymm19, %ymm30
  vpaddq %ymm25, %ymm25, %ymm31
  vpmadd52luq %ymm8, %ymm31, %ymm28
  vpmadd52huq %ymm25, %ymm19, %ymm26
  vpaddq %ymm13, %ymm13, %ymm2
  vpmadd52huq %ymm8, %ymm31, %ymm23
  vpxorq %xmm19, %xmm19, %xmm19
  vmovdqu64 Lu_wide+36352(%rip), %ymm25
  vpmadd52luq %ymm16, %ymm16, %ymm20
  vmovdqu64 Lu_wide+36320(%rip), %ymm16
  vpaddq %ymm4, %ymm4, %ymm6
  vpsubq %ymm6, %ymm9, %ymm6
  vmovdqa64 %ymm20, %ymm31
  vmovdqu Lu_wide+36448(%rip), %ymm9
  vpsubq %ymm2, %ymm22, %ymm2
  vpaddq %ymm30, %ymm30, %ymm22
  vmovdqu64 Lu_wide+36416(%rip), %ymm30
  vpermt2q %ymm22, %ymm16, %ymm31
  vpmadd52luq %ymm3, %ymm3, %ymm19
  vpaddq %ymm10, %ymm10, %ymm3
  vpaddq %ymm28, %ymm28, %ymm28{%k1}
  vpsubq %ymm3, %ymm15, %ymm3
  vmovdqa64 %ymm28, %ymm15
  vpermt2q %ymm22, %ymm25, %ymm15
  vmovdqa64 %ymm23, %ymm22
  vpmadd52huq %ymm1, %ymm1, %ymm26
  vpermt2q %ymm26, %ymm25, %ymm23
  vpsllvq %ymm9, %ymm23, %ymm23
  vpaddq %ymm23, %ymm31, %ymm23
  vpaddq %ymm6, %ymm23, %ymm6
  vpermt2q %ymm28, %ymm30, %ymm20
  vmovdqu64 Lu_wide+36384(%rip), %ymm23
  vpermt2q %ymm18, %ymm16, %ymm22
  vpermt2q %ymm26, %ymm16, %ymm18
  vpsllvq %ymm9, %ymm18, %ymm9
  vpaddq %ymm9, %ymm20, %ymm9
  vpaddq %ymm3, %ymm9, %ymm18
  valignq $3, %ymm6, %ymm18, %ymm3
  vpxorq %xmm20, %xmm20, %xmm20
  vpsllvq %ymm23, %ymm22, %ymm9
  vpxorq %xmm22, %xmm22, %xmm22
  vpmadd52luq %ymm24, %ymm0, %ymm20
  vpaddq %ymm9, %ymm15, %ymm9
  vpxorq %xmm23, %xmm23, %xmm23
  vpsrlq $47, %ymm6, %ymm15
  vpandq %ymm12, %ymm18, %ymm18
  vpmadd52huq %ymm24, %ymm0, %ymm22
  vpaddq %ymm15, %ymm18, %ymm18
  vpaddq %ymm2, %ymm9, %ymm2
  vpsrlq $47, %ymm2, %ymm9
  vpandq %ymm29, %ymm2, %ymm2
  vpsrlq $48, %ymm3, %ymm3
  vpxorq %xmm26, %xmm26, %xmm26
  vpaddq %ymm3, %ymm2, %ymm28
  vpmadd52huq %ymm7, %ymm11, %ymm26
  vmovdqu64 2912(%r14), %ymm31
  vpmadd52luq %ymm31, %ymm21, %ymm20
  vmovdqu 2816(%r14), %ymm2
  vpmadd52huq %ymm7, %ymm7, %ymm22
  vpmadd52huq %ymm24, %ymm17, %ymm26
  vmovdqu 2848(%r14), %ymm3
  vpmadd52huq %ymm31, %ymm3, %ymm26
  vpmadd52luq %ymm7, %ymm7, %ymm20
  vmovdqu 2880(%r14), %ymm15
  vpandq %ymm14, %ymm6, %ymm6
  vpmadd52luq %ymm7, %ymm21, %ymm19
  vpmadd52luq %ymm2, %ymm24, %ymm19
  vpmadd52huq %ymm2, %ymm24, %ymm27
  vpmadd52luq %ymm7, %ymm11, %ymm23
  vpmadd52luq %ymm24, %ymm17, %ymm23
  vpmadd52luq %ymm15, %ymm11, %ymm20
  vpmadd52huq %ymm3, %ymm15, %ymm27
  vmovdqu64 2784(%r14), %ymm24
  vpmadd52luq %ymm15, %ymm21, %ymm23
  vpmadd52huq %ymm7, %ymm21, %ymm27
  vpaddq %ymm24, %ymm24, %ymm7
  vpmadd52luq %ymm3, %ymm31, %ymm23
  vpaddq %ymm2, %ymm2, %ymm2
  vpmadd52luq %ymm24, %ymm2, %ymm23
  vpmadd52luq %ymm17, %ymm7, %ymm20
  vpmadd52huq %ymm24, %ymm2, %ymm26
  vpmadd52huq %ymm21, %ymm15, %ymm26
  vpmadd52huq %ymm17, %ymm0, %ymm27
  vpmadd52huq %ymm17, %ymm7, %ymm22
  vpsrlq $47, %ymm4, %ymm7
  vpmadd52huq %ymm15, %ymm11, %ymm22
  vpandq %ymm29, %ymm13, %ymm11
  vpmadd52luq %ymm3, %ymm2, %ymm20
  vpxorq %xmm29, %xmm29, %xmm29
  vpmadd52luq %ymm3, %ymm15, %ymm19
  valignq $3, %ymm4, %ymm10, %ymm15
  vpaddq %ymm26, %ymm26, %ymm26
  vpaddq %ymm23, %ymm23, %ymm23
  vpsrlq $48, %ymm15, %ymm15
  vpmadd52huq %ymm3, %ymm2, %ymm22
  vpxorq %xmm2, %xmm2, %xmm2
  vpbroadcastq 776(%r9), %ymm3
  vpandq %ymm12, %ymm10, %ymm10
  vpaddq %ymm7, %ymm10, %ymm7
  vpaddq %ymm7, %ymm18, %ymm7
  vpaddq %ymm9, %ymm6, %ymm6
  vpbroadcastq 720(%r9), %ymm9
  vpmadd52luq %ymm0, %ymm0, %ymm23
  vpaddq %ymm15, %ymm11, %ymm10
  vpaddq %ymm10, %ymm28, %ymm10
  vmovdqu %ymm10, 128(%r9)
  vpmadd52huq %ymm24, %ymm31, %ymm27
  vpbroadcastq 760(%r9), %ymm10
  vpmadd52luq %ymm17, %ymm0, %ymm19
  valignq $1, %ymm28, %ymm6, %ymm17
  vpxorq %xmm11, %xmm11, %xmm11
  vpaddq %ymm20, %ymm20, %ymm20{%k1}
  vpmadd52huq %ymm31, %ymm21, %ymm22
  vpmadd52luq %ymm24, %ymm31, %ymm19
  vpmadd52huq %ymm10, %ymm28, %ymm11
  vpxorq %xmm21, %xmm21, %xmm21
  vpbroadcastq 752(%r9), %ymm24
  vpxorq %xmm31, %xmm31, %xmm31
  vpbroadcastq 728(%r9), %ymm12
  vpmadd52luq %ymm12, %ymm28, %ymm31
  vpmadd52huq %ymm0, %ymm0, %ymm26
  vpmadd52huq %ymm24, %ymm6, %ymm29
  vpmadd52luq %ymm9, %ymm17, %ymm31
  vpmadd52huq %ymm3, %ymm17, %ymm29
  vpmadd52huq %ymm12, %ymm28, %ymm2
  valignq $3, %ymm28, %ymm6, %ymm0
  vpmadd52huq %ymm9, %ymm17, %ymm2
  vpmadd52luq %ymm10, %ymm28, %ymm21
  vpsrlq $47, %ymm13, %ymm9
  vpmadd52huq %ymm24, %ymm17, %ymm11
  vpxorq %xmm12, %xmm12, %xmm12
  vpmadd52luq %ymm24, %ymm6, %ymm12
  vmovdqa64 %ymm23, %ymm13
  vpermt2q %ymm20, %ymm30, %ymm23
  vpxorq %xmm30, %xmm30, %xmm30
  vpandq %ymm14, %ymm4, %ymm4
  vpaddq %ymm9, %ymm4, %ymm4
  vpmadd52luq %ymm3, %ymm17, %ymm12
  vpbroadcastq 728(%r9), %ymm3
  vmovdqa64 %ymm22, %ymm9
  vpermt2q %ymm26, %ymm16, %ymm9
  vpbroadcastq 704(%r9), %ymm14
  vmovdqu Lu_wide+36448(%rip), %ymm15
  vpermt2q %ymm27, %ymm16, %ymm26
  vpaddq %ymm19, %ymm19, %ymm19
  vpmadd52huq %ymm14, %ymm0, %ymm2
  vpermt2q %ymm19, %ymm16, %ymm13
  vmovdqu %ymm7, 192(%r9)
  vmovdqa64 %ymm20, %ymm16
  vpbroadcastq 712(%r9), %ymm20
  vpmadd52luq %ymm10, %ymm0, %ymm12
  valignq $2, %ymm28, %ymm6, %ymm7
  vpmadd52huq %ymm20, %ymm7, %ymm2
  vpermt2q %ymm27, %ymm25, %ymm22
  vpmadd52luq %ymm14, %ymm0, %ymm31
  valignq $3, %ymm6, %ymm18, %ymm27
  vpmadd52luq %ymm24, %ymm17, %ymm21
  vpmadd52huq %ymm10, %ymm0, %ymm29
  vpaddq %ymm2, %ymm2, %ymm17
  vpsllvq Lu_wide+36384(%rip), %ymm9, %ymm2
  vpaddq %ymm28, %ymm28, %ymm24
  vpermt2q %ymm19, %ymm25, %ymm16
  vpbroadcastq 784(%r9), %ymm19
  vpbroadcastq 760(%r9), %ymm25
  vpmadd52huq %ymm19, %ymm6, %ymm17
  vpmadd52huq %ymm3, %ymm6, %ymm11
  vpsllvq %ymm15, %ymm26, %ymm9
  vpaddq %ymm2, %ymm16, %ymm2
  vpsllvq %ymm15, %ymm22, %ymm10
  vpmadd52huq %ymm19, %ymm28, %ymm29
  vpbroadcastq 704(%r9), %ymm16
  vpmadd52luq %ymm19, %ymm28, %ymm12
  vpbroadcastq 712(%r9), %ymm22
  vpbroadcastq 736(%r9), %ymm26
  valignq $2, %ymm6, %ymm18, %ymm14
  vpmadd52luq %ymm22, %ymm14, %ymm21
  vpaddq Lu_constants+312(%rip){1to4}, %ymm18, %ymm15
  vpmadd52luq %ymm26, %ymm0, %ymm21
  vpmadd52huq %ymm3, %ymm27, %ymm29
  vpaddq %ymm10, %ymm13, %ymm10
  vpmadd52luq %ymm20, %ymm7, %ymm31
  vpaddq %ymm31, %ymm31, %ymm20
  vpmadd52luq %ymm19, %ymm6, %ymm20
  vpbroadcastq 744(%r9), %ymm19
  vpbroadcastq 768(%r9), %ymm31
  vpmadd52luq %ymm31, %ymm7, %ymm12
  vpaddq Lu_constants+464(%rip){1to4}, %ymm28, %ymm13
  vpmadd52huq %ymm26, %ymm0, %ymm11
  vpaddq %ymm9, %ymm23, %ymm0
  vpbroadcastq 720(%r9), %ymm23
  valignq $2, %ymm27, %ymm24, %ymm26
  vpmadd52luq %ymm19, %ymm26, %ymm20
  valignq $1, %ymm6, %ymm18, %ymm9
  vpaddq %ymm5, %ymm15, %ymm5
  vpaddq %ymm1, %ymm13, %ymm1
  vpmadd52huq %ymm23, %ymm9, %ymm11
  vpmadd52huq %ymm16, %ymm27, %ymm11
  vpmadd52luq %ymm19, %ymm7, %ymm21
  vpbroadcastq 752(%r9), %ymm13
  vpmadd52huq %ymm31, %ymm7, %ymm29
  vpmadd52huq %ymm19, %ymm7, %ymm11
  valignq $1, %ymm27, %ymm24, %ymm31
  valignq $3, %ymm27, %ymm24, %ymm24
  vpmadd52huq %ymm23, %ymm31, %ymm29
  vpbroadcastq 768(%r9), %ymm7
  vpmadd52luq %ymm25, %ymm27, %ymm20
  vpmadd52luq %ymm23, %ymm9, %ymm21
  vpmadd52luq %ymm16, %ymm27, %ymm21
  vpmadd52huq %ymm25, %ymm27, %ymm17
  vpmadd52luq %ymm13, %ymm31, %ymm20
  vpmadd52huq %ymm13, %ymm31, %ymm17
  vpmadd52luq %ymm3, %ymm6, %ymm21
  vpmadd52huq %ymm22, %ymm14, %ymm11
  vpmadd52luq %ymm23, %ymm31, %ymm12
  vpmadd52luq %ymm3, %ymm27, %ymm12
  vpmadd52huq %ymm19, %ymm9, %ymm29
  vpaddq %ymm11, %ymm11, %ymm23
  vpxorq %xmm25, %xmm25, %xmm25
  vpmadd52huq %ymm7, %ymm14, %ymm17
  vpbroadcastq 736(%r9), %ymm27
  vpmadd52huq %ymm27, %ymm14, %ymm29
  vpmadd52luq %ymm16, %ymm24, %ymm12
  vpmadd52huq %ymm16, %ymm24, %ymm29
  vpmadd52huq %ymm22, %ymm26, %ymm29
  vpmadd52luq %ymm7, %ymm14, %ymm20
  vmovdqu64 2720(%r14), %ymm16
  vmovdqu 2688(%r14), %ymm3
  vpaddq %ymm21, %ymm21, %ymm21
  vpsllq $5, %ymm29, %ymm11
  vpxorq %xmm29, %xmm29, %xmm29
  vpbroadcastq 392(%r9), %ymm13
  vpmadd52luq %ymm27, %ymm14, %ymm12
  vpmadd52luq %ymm22, %ymm26, %ymm12
  vpmadd52luq %ymm27, %ymm24, %ymm20
  vpbroadcastq 784(%r9), %ymm22
  vpmadd52huq %ymm13, %ymm16, %ymm29
  vpmadd52huq %ymm27, %ymm24, %ymm17
  vpbroadcastq 776(%r9), %ymm27
  vpmadd52huq %ymm27, %ymm9, %ymm17
  vpmadd52luq %ymm22, %ymm31, %ymm21
  vpaddq %ymm4, %ymm6, %ymm4
  vpxorq %xmm14, %xmm14, %xmm14
  vpbroadcastq 368(%r9), %ymm15
  vpmadd52luq %ymm27, %ymm9, %ymm20
  vpaddq %ymm11, %ymm20, %ymm11
  vpmadd52huq %ymm27, %ymm26, %ymm23
  vmovdqu64 2752(%r14), %ymm20
  vpmadd52huq %ymm7, %ymm24, %ymm23
  vpmadd52huq %ymm22, %ymm31, %ymm23
  vpbroadcastq 384(%r9), %ymm22
  vpmadd52luq %ymm27, %ymm26, %ymm21
  vpbroadcastq 336(%r9), %ymm27
  vpmadd52luq %ymm27, %ymm16, %ymm14
  vpxorq %xmm31, %xmm31, %xmm31
  vpmadd52huq %ymm19, %ymm26, %ymm17
  vpmadd52luq %ymm19, %ymm9, %ymm12
  vmovdqu %ymm4, 160(%r9)
  vpbroadcastq 320(%r9), %ymm19
  vmovdqu64 2656(%r14), %ymm26
  vpmadd52luq %ymm15, %ymm16, %ymm25
  vpaddq %ymm11, %ymm10, %ymm4
  vmovdqu %ymm6, 2688(%r14)
  vpmadd52luq %ymm13, %ymm16, %ymm31
  valignq $3, %ymm17, %ymm23, %ymm9
  vpsllq $4, %ymm9, %ymm9
  vpaddq %ymm9, %ymm12, %ymm9
  vpaddq %ymm9, %ymm2, %ymm2
  vpmadd52luq %ymm22, %ymm3, %ymm31
  vpbroadcastq 400(%r9), %ymm23
  vpaddq Lu_wide+36544(%rip), %ymm6, %ymm6
  vmovdqu %ymm11, 640(%r9)
  vpsllq $5, %ymm17, %ymm10
  vpbroadcastq 328(%r9), %ymm17
  vpmadd52huq %ymm27, %ymm16, %ymm30
  vpmadd52luq %ymm17, %ymm3, %ymm14
  vmovdqu 2464(%r14), %ymm12
  vpmadd52luq %ymm7, %ymm24, %ymm21
  vpaddq %ymm11, %ymm4, %ymm4
  vmovdqu64 2560(%r14), %ymm24
  vpaddq %ymm10, %ymm21, %ymm7
  vpxorq %xmm21, %xmm21, %xmm21
  vpmadd52huq %ymm15, %ymm16, %ymm21
  vpbroadcastq 360(%r9), %ymm16
  vpbroadcastq 344(%r9), %ymm10
  vpmadd52luq %ymm10, %ymm20, %ymm14
  vpmadd52huq %ymm23, %ymm20, %ymm29
  vpmadd52huq %ymm19, %ymm24, %ymm30
  vmovdqu 2624(%r14), %ymm11
  vmovdqu %ymm9, 608(%r9)
  vpaddq %ymm7, %ymm0, %ymm0
  vpaddq %ymm9, %ymm2, %ymm2
  vpmadd52huq %ymm10, %ymm20, %ymm30
  vpmadd52huq %ymm10, %ymm26, %ymm21
  vpmadd52luq %ymm10, %ymm26, %ymm25
  vpmadd52luq %ymm19, %ymm24, %ymm14
  vpaddq %ymm8, %ymm6, %ymm6
  vpaddq %ymm14, %ymm14, %ymm8
  vpmadd52huq %ymm19, %ymm11, %ymm21
  vpbroadcastq Lu_constants+384(%rip), %ymm9
  vpmadd52luq %ymm26, %ymm15, %ymm31
  vpmadd52luq %ymm23, %ymm26, %ymm8
  vpmadd52huq %ymm17, %ymm3, %ymm30
  vpmadd52huq %ymm10, %ymm11, %ymm29
  vpmadd52luq %ymm16, %ymm3, %ymm25
  vpmadd52huq %ymm15, %ymm26, %ymm29
  vpbroadcastq 376(%r9), %ymm14
  vpaddq %ymm30, %ymm30, %ymm30
  vpmadd52luq %ymm24, %ymm14, %ymm31
  vpmadd52huq %ymm14, %ymm11, %ymm30
  vpmadd52luq %ymm14, %ymm20, %ymm25
  vpmadd52huq %ymm22, %ymm3, %ymm29
  vmovdqu %ymm7, 672(%r9)
  vpmadd52luq %ymm14, %ymm11, %ymm8
  vpmadd52luq %ymm23, %ymm20, %ymm31
  vpmadd52huq %ymm14, %ymm20, %ymm21
  vpsrlq $47, %ymm2, %ymm20
  vpmadd52luq %ymm11, %ymm10, %ymm31
  vpmadd52huq %ymm16, %ymm3, %ymm21
  vpmadd52luq %ymm19, %ymm11, %ymm25
  vmovdqu 2432(%r14), %ymm3
  vpmadd52huq %ymm17, %ymm12, %ymm21
  vpmadd52huq %ymm15, %ymm3, %ymm30
  vmovdqu 2592(%r14), %ymm10
  vpaddq %ymm7, %ymm0, %ymm0
  valignq $3, %ymm4, %ymm0, %ymm7
  vpbroadcastq 352(%r9), %ymm11
  vpmadd52huq %ymm23, %ymm26, %ymm30
  vpmadd52luq %ymm17, %ymm12, %ymm25
  vpmadd52luq %ymm16, %ymm10, %ymm8
  vpmadd52huq %ymm22, %ymm12, %ymm30
  vpmadd52huq %ymm16, %ymm10, %ymm30
  vpmadd52huq %ymm14, %ymm24, %ymm29
  vpmadd52luq %ymm11, %ymm24, %ymm25
  vmovdqu64 Lu_wide+36480(%rip), %ymm26
  vpmadd52huq %ymm11, %ymm24, %ymm21
  vpandq %ymm9, %ymm2, %ymm2
  vmovdqu64 2496(%r14), %ymm24
  vpandq %ymm26, %ymm4, %ymm14
  vpaddq %ymm20, %ymm14, %ymm14
  vpmadd52huq %ymm16, %ymm24, %ymm29
  vpmadd52luq %ymm22, %ymm12, %ymm8
  vpsrlq $48, %ymm7, %ymm7
  vpaddq %ymm7, %ymm2, %ymm7
  vpmadd52luq %ymm27, %ymm24, %ymm25
  vpmadd52luq %ymm13, %ymm24, %ymm8
  vpsubq %ymm14, %ymm6, %ymm2
  vpsrlq $47, %ymm4, %ymm4
  vpmadd52huq %ymm27, %ymm24, %ymm21
  vpaddq %ymm21, %ymm21, %ymm20
  vpbroadcastq Lu_constants+288(%rip), %ymm21
  vpandq %ymm21, %ymm0, %ymm0
  vpaddq %ymm4, %ymm0, %ymm4
  vmovdqu %ymm14, 256(%r9)
  vmovdqu 2528(%r14), %ymm0
  vpmadd52huq %ymm27, %ymm3, %ymm29
  vpmadd52huq %ymm17, %ymm10, %ymm29
  vpaddq %ymm25, %ymm25, %ymm25
  vpmadd52huq %ymm23, %ymm3, %ymm20
  vpmadd52huq %ymm22, %ymm0, %ymm20
  vpsubq %ymm7, %ymm1, %ymm6
  vpmadd52huq %ymm13, %ymm10, %ymm20
  vmovdqu %ymm4, 288(%r9)
  vmovdqu %ymm2, 544(%r9)
  vpmadd52huq %ymm11, %ymm0, %ymm30
  vmovdqa64 %ymm4, %ymm2
  vpmadd52huq %ymm13, %ymm24, %ymm30
  vpmadd52luq %ymm13, %ymm10, %ymm25
  valignq $3, %ymm30, %ymm20, %ymm1
  vpmadd52luq %ymm15, %ymm3, %ymm8
  vmovdqu %ymm7, 224(%r9)
  vpmadd52luq %ymm24, %ymm16, %ymm31
  vpmadd52luq %ymm3, %ymm27, %ymm31
  vpmadd52luq %ymm11, %ymm0, %ymm8
  vpmadd52luq %ymm12, %ymm11, %ymm31
  vpsubq %ymm4, %ymm5, %ymm5
  vmovdqu %ymm5, 576(%r9)
  vpaddq %ymm7, %ymm28, %ymm5
  vpmadd52luq %ymm10, %ymm17, %ymm31
  vpmadd52luq %ymm23, %ymm3, %ymm25
  vpmadd52luq %ymm22, %ymm0, %ymm25
  vpmadd52huq %ymm19, %ymm0, %ymm29
  vpmadd52luq %ymm0, %ymm19, %ymm31
  vmovdqa64 %ymm7, %ymm0
  vpsllq $4, %ymm1, %ymm1
  vpaddq %ymm1, %ymm31, %ymm1
  vpsllq $5, %ymm30, %ymm3
  vpaddq %ymm4, %ymm18, %ymm4
  vpmadd52huq %ymm11, %ymm12, %ymm29
  vpsllq $5, %ymm29, %ymm7
  vpaddq %ymm7, %ymm8, %ymm7
  vpandq %ymm9, %ymm1, %ymm8
  vpaddq %ymm3, %ymm25, %ymm16
  valignq $3, %ymm7, %ymm16, %ymm9
  vmovdqa64 %ymm5, %ymm3
  vpsrlq $48, %ymm9, %ymm5
  vpaddq %ymm5, %ymm8, %ymm5
  vmovdqu %ymm5, 320(%r9)
  vpsrlq $47, %ymm7, %ymm5
  vpandq %ymm21, %ymm16, %ymm8
  vpsrlq $47, %ymm1, %ymm9
  vpaddq %ymm5, %ymm8, %ymm1
  vpandq %ymm26, %ymm7, %ymm7
  vmovdqu %ymm1, 384(%r9)
  vmovdqa64 %ymm4, %ymm5
  vpaddq 2688(%r14), %ymm14, %ymm1
  vmovdqa64 %ymm1, %ymm4
  vmovdqa64 %ymm14, %ymm1
  vpaddq %ymm9, %ymm7, %ymm7
  vmovdqu %ymm6, 512(%r9)
  vmovdqu %ymm7, 352(%r9)
  decl %ebx
  jne Lu_ifma521double_loop
  ret
  .p2align 4
Lu_ifma521add:
  valignq $2, %ymm0, %ymm1, %ymm16
  valignq $1, %ymm0, %ymm1, %ymm6
  vpaddq %ymm6, %ymm6, %ymm17
  vpxorq %xmm18, %xmm18, %xmm18
  valignq $3, %ymm1, %ymm2, %ymm19
  vpxorq %xmm20, %xmm20, %xmm20
  vpaddq %ymm0, %ymm0, %ymm21
  vpmadd52luq %ymm16, %ymm17, %ymm18
  valignq $1, %ymm19, %ymm21, %ymm22
  vmovdqu64 %ymm16, 2688(%r14)
  valignq $3, %ymm19, %ymm21, %ymm23
  valignq $1, %ymm1, %ymm2, %ymm24
  vpaddq %ymm16, %ymm16, %ymm25
  valignq $2, %ymm19, %ymm21, %ymm26
  vpxorq %xmm27, %xmm27, %xmm27
  vpxorq %xmm28, %xmm28, %xmm28
  vpbroadcastq 536(%r9), %ymm29
  vpxorq %xmm30, %xmm30, %xmm30
  vmovdqu64 %ymm26, 2464(%r14)
  vpmadd52luq %ymm1, %ymm25, %ymm28
  vpxorq %xmm31, %xmm31, %xmm31
  vpmadd52huq %ymm29, %ymm3, %ymm31
  vpmadd52luq %ymm0, %ymm0, %ymm30
  vpxorq %xmm7, %xmm7, %xmm7
  vpbroadcastq Lu_constants+936(%rip), %ymm8
  valignq $2, %ymm1, %ymm2, %ymm2
  vpmadd52luq %ymm26, %ymm24, %ymm18
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52huq %ymm16, %ymm17, %ymm9
  vpmadd52huq %ymm0, %ymm0, %ymm20
  vpmadd52huq %ymm1, %ymm19, %ymm20
  vmovdqu64 %ymm19, 2528(%r14)
  vpsubq 608(%r9), %ymm8, %ymm8
  vpmadd52luq %ymm1, %ymm19, %ymm30
  vpmadd52huq %ymm24, %ymm17, %ymm27
  vpxorq %xmm10, %xmm10, %xmm10
  vpmadd52huq %ymm1, %ymm25, %ymm27
  vmovdqu %ymm1, 2624(%r14)
  vpmadd52luq %ymm23, %ymm1, %ymm18
  vpmadd52luq %ymm22, %ymm2, %ymm18
  valignq $3, %ymm0, %ymm1, %ymm25
  vpmadd52luq %ymm16, %ymm26, %ymm30
  vpmadd52huq %ymm29, %ymm4, %ymm7
  vpmadd52luq %ymm25, %ymm21, %ymm18
  vpbroadcastq 568(%r9), %ymm11
  vpmadd52huq %ymm11, %ymm3, %ymm7
  vpmadd52luq %ymm23, %ymm19, %ymm28
  vpmadd52luq %ymm26, %ymm22, %ymm28
  vpaddq %ymm18, %ymm18, %ymm18
  vpmadd52huq %ymm26, %ymm24, %ymm9
  vpmadd52luq %ymm6, %ymm23, %ymm30
  vpmadd52luq %ymm25, %ymm25, %ymm28
  vpmadd52huq %ymm23, %ymm1, %ymm9
  vpmadd52luq %ymm2, %ymm21, %ymm28
  vpmadd52huq %ymm25, %ymm21, %ymm9
  vpmadd52huq %ymm22, %ymm2, %ymm9
  vmovdqu64 %ymm22, 2496(%r14)
  vpmadd52luq %ymm19, %ymm19, %ymm18
  vpmadd52huq %ymm25, %ymm22, %ymm20
  vpbroadcastq 544(%r9), %ymm1
  vpbroadcastq 584(%r9), %ymm12
  vmovdqu %ymm2, 2560(%r14)
  vpxorq %xmm13, %xmm13, %xmm13
  vpmadd52luq %ymm29, %ymm4, %ymm13
  vmovdqu Lu_wide+36288(%rip), %ymm14
  vpmadd52huq %ymm23, %ymm19, %ymm27
  vpaddq %ymm9, %ymm9, %ymm9
  vpmadd52huq %ymm16, %ymm26, %ymm20
  vpmadd52luq %ymm24, %ymm17, %ymm28
  valignq $1, %ymm3, %ymm4, %ymm16
  vmovdqu64 %ymm25, 2656(%r14)
  vpbroadcastq 520(%r9), %ymm17
  vpmadd52huq %ymm6, %ymm23, %ymm20
  vpmadd52luq %ymm25, %ymm22, %ymm30
  vpmadd52huq %ymm26, %ymm22, %ymm27
  valignq $2, %ymm4, %ymm5, %ymm22
  vpmadd52luq %ymm1, %ymm22, %ymm8
  vpmadd52huq %ymm2, %ymm21, %ymm27
  vmovdqu64 %ymm23, 2432(%r14)
  vpmadd52luq %ymm12, %ymm16, %ymm8
  vpmadd52luq %ymm24, %ymm2, %ymm30
  vpmadd52huq %ymm19, %ymm19, %ymm9
  vpmadd52huq %ymm24, %ymm2, %ymm20
  valignq $3, %ymm3, %ymm4, %ymm19
  vpxorq %xmm21, %xmm21, %xmm21
  vpbroadcastq 528(%r9), %ymm23
  vpmadd52huq %ymm23, %ymm16, %ymm31
  vmovdqu64 %ymm24, 2592(%r14)
  vpmadd52huq %ymm17, %ymm22, %ymm7
  valignq $2, %ymm3, %ymm4, %ymm24
  valignq $3, %ymm4, %ymm5, %ymm26
  valignq $1, %ymm4, %ymm5, %ymm2
  vpbroadcastq 552(%r9), %ymm5
  vpmadd52luq %ymm5, %ymm2, %ymm8
  vpmadd52luq %ymm29, %ymm26, %ymm8
  vpmadd52huq %ymm5, %ymm24, %ymm7
  vpmadd52huq %ymm17, %ymm24, %ymm31
  vpmadd52huq %ymm23, %ymm2, %ymm7
  vpbroadcastq 512(%r9), %ymm15
  vpmadd52luq %ymm15, %ymm19, %ymm10
  vpmadd52huq %ymm15, %ymm19, %ymm31
  vpmadd52luq %ymm17, %ymm22, %ymm13
  vpmadd52luq %ymm29, %ymm3, %ymm10
  vpmadd52huq %ymm1, %ymm19, %ymm7
  vpmadd52huq %ymm1, %ymm22, %ymm21
  vpmadd52huq %ymm15, %ymm26, %ymm7
  vpmadd52huq %ymm29, %ymm26, %ymm21
  vpsubq 640(%r9), %ymm14, %ymm29
  vpmadd52luq %ymm12, %ymm2, %ymm29
  vpmadd52luq %ymm17, %ymm24, %ymm10
  vpmadd52huq %ymm11, %ymm19, %ymm21
  vpmadd52luq %ymm11, %ymm19, %ymm8
  vpmadd52huq %ymm25, %ymm25, %ymm27
  vpmadd52luq %ymm1, %ymm19, %ymm13
  vpaddq %ymm30, %ymm30, %ymm19
  vmovdqu Lu_wide+36416(%rip), %ymm14
  vpbroadcastq 576(%r9), %ymm25
  vpmadd52luq %ymm25, %ymm24, %ymm8
  vpmadd52huq %ymm12, %ymm16, %ymm21
  vpmadd52huq %ymm5, %ymm2, %ymm21
  vpmadd52huq %ymm25, %ymm24, %ymm21
  vpmadd52luq %ymm5, %ymm24, %ymm13
  vpaddq %ymm31, %ymm31, %ymm24
  vpmadd52huq %ymm12, %ymm2, %ymm24
  vmovdqu64 Lu_wide+36352(%rip), %ymm30
  vpmadd52luq %ymm25, %ymm22, %ymm29
  vmovdqu64 Lu_wide+36320(%rip), %ymm31
  vpmadd52huq %ymm25, %ymm22, %ymm24
  vpmadd52luq %ymm11, %ymm3, %ymm13
  vmovdqa64 %ymm27, %ymm22
  vpermt2q %ymm9, %ymm31, %ymm22
  vpermt2q %ymm20, %ymm31, %ymm9
  vpmadd52luq %ymm23, %ymm2, %ymm13
  vmovdqa64 %ymm18, %ymm2
  vpermt2q %ymm19, %ymm31, %ymm2
  vmovdqu64 Lu_wide+36384(%rip), %ymm31
  vpermt2q %ymm20, %ymm30, %ymm27
  vpaddq %ymm28, %ymm28, %ymm28{%k1}
  vpermt2q %ymm28, %ymm14, %ymm18
  vpsllvq %ymm31, %ymm22, %ymm14
  vmovdqa64 %ymm28, %ymm20
  vpermt2q %ymm19, %ymm30, %ymm20
  vpaddq %ymm14, %ymm20, %ymm14
  vmovdqu64 Lu_wide+36448(%rip), %ymm19
  vpbroadcastq Lu_constants+288(%rip), %ymm20
  vpaddq %ymm3, %ymm3, %ymm22
  vpsllvq %ymm19, %ymm9, %ymm9
  valignq $1, %ymm26, %ymm22, %ymm28
  vpxorq %xmm30, %xmm30, %xmm30
  vpbroadcastq Lu_constants+944(%rip), %ymm31
  vpsllvq %ymm19, %ymm27, %ymm19
  valignq $2, %ymm26, %ymm22, %ymm27
  vpmadd52huq %ymm17, %ymm27, %ymm21
  vpaddq %ymm19, %ymm2, %ymm2
  vpaddq %ymm9, %ymm18, %ymm18
  valignq $3, %ymm26, %ymm22, %ymm19
  vpsubq 672(%r9), %ymm31, %ymm22
  valignq $3, %ymm2, %ymm18, %ymm9
  vpsrlq $48, %ymm9, %ymm9
  vpbroadcastq 592(%r9), %ymm31
  vpmadd52luq %ymm31, %ymm4, %ymm29
  vpmadd52luq %ymm31, %ymm3, %ymm8
  vpmadd52luq %ymm17, %ymm27, %ymm8
  vpbroadcastq 560(%r9), %ymm17
  vpmadd52huq %ymm17, %ymm16, %ymm7
  vpmadd52huq %ymm31, %ymm4, %ymm24
  vpmadd52huq %ymm31, %ymm3, %ymm21
  vpmadd52luq %ymm25, %ymm19, %ymm22
  vpmadd52luq %ymm17, %ymm4, %ymm8
  vpmadd52huq %ymm17, %ymm4, %ymm21
  vpmadd52luq %ymm17, %ymm28, %ymm29
  vpaddq %ymm7, %ymm7, %ymm3
  vpmadd52luq %ymm12, %ymm27, %ymm22
  vpsrlq $47, %ymm14, %ymm4
  vpmadd52huq %ymm12, %ymm27, %ymm3
  vpxorq %xmm7, %xmm7, %xmm7
  vpbroadcastq Lu_constants+384(%rip), %ymm12
  vpmadd52huq %ymm5, %ymm27, %ymm24
  vpmadd52luq %ymm5, %ymm27, %ymm29
  vpandq %ymm12, %ymm14, %ymm5
  vpaddq %ymm9, %ymm5, %ymm27
  vpmadd52huq %ymm11, %ymm26, %ymm24
  vpmadd52luq %ymm23, %ymm28, %ymm8
  vpmadd52luq %ymm31, %ymm28, %ymm22
  vpmadd52luq %ymm17, %ymm16, %ymm13
  vpmadd52huq %ymm17, %ymm28, %ymm24
  vpmadd52luq %ymm15, %ymm26, %ymm13
  vpbroadcastq 208(%r9), %ymm17
  vpmadd52luq %ymm23, %ymm16, %ymm10
  vpxorq %xmm16, %xmm16, %xmm16
  vpmadd52luq %ymm15, %ymm19, %ymm8
  vmovdqu Lu_wide+36480(%rip), %ymm5
  vpandq %ymm5, %ymm2, %ymm9
  vpmadd52huq %ymm31, %ymm28, %ymm3
  vpandq %ymm20, %ymm18, %ymm14
  vpaddq %ymm4, %ymm9, %ymm18
  valignq $1, %ymm27, %ymm18, %ymm31
  vpmadd52huq %ymm23, %ymm28, %ymm21
  vpxorq %xmm23, %xmm23, %xmm23
  vpmadd52huq %ymm1, %ymm19, %ymm24
  vpxorq %xmm28, %xmm28, %xmm28
  vpmadd52luq %ymm1, %ymm19, %ymm29
  vpbroadcastq 144(%r9), %ymm1
  vpmadd52luq %ymm1, %ymm31, %ymm30
  vpmadd52huq %ymm15, %ymm19, %ymm21
  vpmadd52huq %ymm25, %ymm19, %ymm3
  valignq $3, %ymm24, %ymm3, %ymm3
  vpsrlq $47, %ymm2, %ymm2
  vpaddq %ymm13, %ymm13, %ymm4
  vpmadd52huq %ymm17, %ymm27, %ymm23
  vpxorq %xmm19, %xmm19, %xmm19
  vpbroadcastq 184(%r9), %ymm25
  vpmadd52huq %ymm25, %ymm27, %ymm16
  vpmadd52luq %ymm25, %ymm27, %ymm19
  vpaddq %ymm4, %ymm22, %ymm4
  vpbroadcastq 192(%r9), %ymm22
  vpaddq %ymm2, %ymm14, %ymm2
  valignq $1, %ymm18, %ymm2, %ymm9
  valignq $2, %ymm27, %ymm18, %ymm13
  vpbroadcastq 200(%r9), %ymm14
  vpmadd52luq %ymm17, %ymm27, %ymm28
  vpaddq %ymm10, %ymm10, %ymm10
  vpmadd52huq %ymm1, %ymm9, %ymm16
  vpsllq $5, %ymm21, %ymm15
  vpmadd52huq %ymm14, %ymm31, %ymm23
  vpsllq $5, %ymm24, %ymm21
  vpmadd52luq %ymm11, %ymm26, %ymm29
  vpmadd52luq %ymm22, %ymm13, %ymm28
  vpsllq $4, %ymm3, %ymm3
  vpaddq %ymm3, %ymm8, %ymm3
  vpaddq %ymm27, %ymm3, %ymm3
  vpmadd52luq %ymm14, %ymm31, %ymm28
  vpmadd52huq %ymm22, %ymm13, %ymm23
  vpmadd52huq %ymm1, %ymm31, %ymm7
  vpaddq %ymm21, %ymm4, %ymm4
  vpaddq %ymm10, %ymm29, %ymm8
  vpbroadcastq 168(%r9), %ymm21
  vpmadd52huq %ymm21, %ymm13, %ymm16
  vpaddq %ymm2, %ymm4, %ymm24
  vpbroadcastq 136(%r9), %ymm26
  vpbroadcastq 176(%r9), %ymm29
  vpmadd52huq %ymm29, %ymm31, %ymm16
  vpmadd52luq %ymm29, %ymm31, %ymm19
  vpmadd52luq %ymm21, %ymm13, %ymm19
  vpmadd52luq %ymm26, %ymm13, %ymm30
  vpandq %ymm20, %ymm24, %ymm4
  valignq $3, %ymm27, %ymm18, %ymm20
  vpmadd52huq %ymm26, %ymm13, %ymm7
  vpaddq %ymm15, %ymm8, %ymm8
  vpaddq %ymm18, %ymm8, %ymm8
  vpsrlq $47, %ymm8, %ymm10
  vmovdqu64 %ymm31, 2720(%r14)
  vpmadd52luq %ymm25, %ymm20, %ymm28
  vpbroadcastq 128(%r9), %ymm31
  vpmadd52huq %ymm25, %ymm20, %ymm23
  vpsrlq $47, %ymm3, %ymm11
  vmovdqu64 %ymm20, 2912(%r14)
  valignq $3, %ymm8, %ymm24, %ymm15
  vpbroadcastq 152(%r9), %ymm24
  vpmadd52huq %ymm24, %ymm27, %ymm7
  vpmadd52huq %ymm31, %ymm20, %ymm7
  vpandq %ymm5, %ymm8, %ymm5
  vpaddq %ymm11, %ymm5, %ymm5
  valignq $3, %ymm18, %ymm2, %ymm8
  vpmadd52huq %ymm24, %ymm8, %ymm23
  vmovdqu %ymm13, 2752(%r14)
  vpmadd52luq %ymm24, %ymm18, %ymm19
  vpmadd52luq %ymm24, %ymm27, %ymm30
  vpsrlq $48, %ymm15, %ymm11
  vpandq %ymm12, %ymm3, %ymm3
  valignq $2, %ymm18, %ymm2, %ymm2
  vpmadd52luq %ymm29, %ymm18, %ymm28
  vpmadd52luq %ymm1, %ymm9, %ymm19
  vpaddq %ymm7, %ymm7, %ymm7
  vpbroadcastq 160(%r9), %ymm12
  vpmadd52huq %ymm26, %ymm2, %ymm16
  vpmadd52luq %ymm12, %ymm20, %ymm19
  vpmadd52luq %ymm21, %ymm9, %ymm28
  vpmadd52huq %ymm21, %ymm9, %ymm23
  vpmadd52huq %ymm24, %ymm18, %ymm16
  vpmadd52huq %ymm17, %ymm18, %ymm7
  vpmadd52huq %ymm12, %ymm20, %ymm16
  vpaddq %ymm10, %ymm4, %ymm4
  vpmadd52huq %ymm14, %ymm9, %ymm7
  vpmadd52luq %ymm31, %ymm20, %ymm30
  vpmadd52huq %ymm12, %ymm2, %ymm23
  vpaddq %ymm30, %ymm30, %ymm20
  vpmadd52luq %ymm17, %ymm18, %ymm20
  vpxorq %xmm30, %xmm30, %xmm30
  valignq $3, %ymm5, %ymm4, %ymm10
  vpmadd52luq %ymm14, %ymm9, %ymm20
  vpaddq %ymm11, %ymm3, %ymm3
  vpaddq %ymm3, %ymm3, %ymm11
  valignq $3, %ymm10, %ymm11, %ymm13
  vpmadd52luq %ymm25, %ymm8, %ymm20
  vpmadd52luq %ymm24, %ymm8, %ymm28
  vmovdqu %ymm9, 2784(%r14)
  vpmadd52luq %ymm12, %ymm2, %ymm28
  vmovdqu64 %ymm27, 2848(%r14)
  vpaddq %ymm27, %ymm27, %ymm24
  vpmadd52luq %ymm26, %ymm2, %ymm19
  vpmadd52huq %ymm29, %ymm18, %ymm23
  valignq $1, %ymm8, %ymm24, %ymm27
  vpmadd52huq %ymm25, %ymm8, %ymm7
  vpmadd52huq %ymm13, %ymm5, %ymm30
  vpmadd52huq %ymm31, %ymm8, %ymm16
  vpmadd52huq %ymm22, %ymm2, %ymm7
  vpmadd52luq %ymm31, %ymm8, %ymm19
  vmovdqu %ymm3, 704(%r9)
  vpmadd52luq %ymm1, %ymm27, %ymm28
  vpmadd52huq %ymm1, %ymm27, %ymm23
  vpxorq %xmm25, %xmm25, %xmm25
  vpmadd52luq %ymm13, %ymm5, %ymm25
  valignq $3, %ymm3, %ymm5, %ymm1
  vpxorq %xmm9, %xmm9, %xmm9
  vpxorq %xmm12, %xmm12, %xmm12
  vpmadd52huq %ymm13, %ymm10, %ymm9
  vmovdqu %ymm2, 2816(%r14)
  vpxorq %xmm15, %xmm15, %xmm15
  vpmadd52luq %ymm22, %ymm2, %ymm20
  vpmadd52luq %ymm1, %ymm11, %ymm25
  vpxorq %xmm22, %xmm22, %xmm22
  vpmadd52luq %ymm5, %ymm10, %ymm15
  vpmadd52huq %ymm3, %ymm3, %ymm22
  vpmadd52luq %ymm3, %ymm3, %ymm15
  valignq $1, %ymm10, %ymm11, %ymm2
  vpmadd52huq %ymm5, %ymm10, %ymm22
  vmovdqu %ymm4, 768(%r9)
  vpmadd52huq %ymm1, %ymm1, %ymm9
  vmovdqu64 %ymm18, 2880(%r14)
  vmovdqu %ymm6, 2944(%r14)
  vpmadd52huq %ymm1, %ymm2, %ymm22
  valignq $2, %ymm5, %ymm4, %ymm18
  vpmadd52luq %ymm2, %ymm18, %ymm25
  vpmadd52luq %ymm1, %ymm1, %ymm12
  vpmadd52huq %ymm18, %ymm11, %ymm9
  valignq $2, %ymm10, %ymm11, %ymm6
  vpmadd52huq %ymm6, %ymm2, %ymm9
  vpmadd52luq %ymm18, %ymm11, %ymm12
  vpmadd52huq %ymm1, %ymm11, %ymm30
  vpmadd52huq %ymm2, %ymm18, %ymm30
  vpmadd52luq %ymm29, %ymm27, %ymm20
  vpmadd52luq %ymm6, %ymm2, %ymm12
  valignq $1, %ymm3, %ymm5, %ymm11
  vpmadd52luq %ymm1, %ymm2, %ymm15
  vpaddq %ymm11, %ymm11, %ymm1
  valignq $2, %ymm3, %ymm5, %ymm2
  vpmadd52huq %ymm2, %ymm1, %ymm30
  valignq $2, %ymm8, %ymm24, %ymm3
  vpmadd52huq %ymm29, %ymm27, %ymm7
  vmovdqu %ymm5, 736(%r9)
  vpaddq %ymm19, %ymm19, %ymm19
  valignq $1, %ymm5, %ymm4, %ymm29
  vpmadd52huq %ymm6, %ymm29, %ymm30
  vpmadd52luq %ymm29, %ymm18, %ymm15
  vpmadd52huq %ymm29, %ymm18, %ymm22
  vpmadd52luq %ymm29, %ymm1, %ymm12
  vpmadd52luq %ymm6, %ymm29, %ymm25
  vpmadd52huq %ymm29, %ymm1, %ymm9
  vpaddq %ymm30, %ymm30, %ymm18
  vpmadd52huq %ymm2, %ymm6, %ymm22
  vpmadd52huq %ymm11, %ymm13, %ymm22
  vpxorq %xmm29, %xmm29, %xmm29
  vpbroadcastq 400(%r9), %ymm30
  vpmadd52huq %ymm30, %ymm0, %ymm29
  vpmadd52luq %ymm11, %ymm13, %ymm15
  vpaddq %ymm2, %ymm2, %ymm4
  vpaddq %ymm16, %ymm16, %ymm16
  vpmadd52huq %ymm5, %ymm4, %ymm9
  vpmadd52luq %ymm2, %ymm6, %ymm15
  vpmadd52huq %ymm26, %ymm3, %ymm23
  vpmadd52luq %ymm2, %ymm1, %ymm25
  vpmadd52huq %ymm17, %ymm27, %ymm16
  vpxorq %xmm1, %xmm1, %xmm1
  vpmadd52luq %ymm21, %ymm3, %ymm20
  vpxorq %xmm2, %xmm2, %xmm2
  vpxorq %xmm6, %xmm6, %xmm6
  vpmadd52huq %ymm21, %ymm3, %ymm7
  vpbroadcastq 160(%r9), %ymm21
  vpmadd52luq %ymm26, %ymm3, %ymm28
  vpmadd52luq %ymm13, %ymm10, %ymm12
  vpbroadcastq 344(%r9), %ymm26
  vpmadd52luq %ymm5, %ymm4, %ymm12
  vpbroadcastq 392(%r9), %ymm4
  vpmadd52luq %ymm30, %ymm0, %ymm1
  vpmadd52huq %ymm26, %ymm0, %ymm6
  vpmadd52luq %ymm17, %ymm27, %ymm19
  vpmadd52luq %ymm26, %ymm0, %ymm2
  vpmadd52luq %ymm14, %ymm3, %ymm19
  valignq $3, %ymm8, %ymm24, %ymm17
  vpmadd52luq %ymm31, %ymm17, %ymm28
  vpmadd52huq %ymm14, %ymm3, %ymm16
  vpxorq %xmm5, %xmm5, %xmm5
  vpbroadcastq 336(%r9), %ymm11
  vpaddq %ymm25, %ymm25, %ymm25
  vpmadd52luq %ymm10, %ymm10, %ymm25
  vpmadd52huq %ymm10, %ymm10, %ymm18
  vpxorq %xmm10, %xmm10, %xmm10
  vpmadd52huq %ymm31, %ymm17, %ymm23
  vpbroadcastq 368(%r9), %ymm31
  vmovdqu 2944(%r14), %ymm13
  vpmadd52luq %ymm11, %ymm13, %ymm2
  vpmadd52huq %ymm11, %ymm13, %ymm6
  vpmadd52huq %ymm4, %ymm13, %ymm29
  vpmadd52luq %ymm4, %ymm13, %ymm1
  vpmadd52luq %ymm31, %ymm13, %ymm5
  vpmadd52luq %ymm21, %ymm17, %ymm20
  vpmadd52huq %ymm21, %ymm17, %ymm7
  vmovdqu %ymm3, 2944(%r14)
  vpbroadcastq 360(%r9), %ymm21
  vpbroadcastq 384(%r9), %ymm3
  vmovdqu 2688(%r14), %ymm14
  vmovdqu64 %ymm27, 2688(%r14)
  vpbroadcastq 192(%r9), %ymm27
  vpmadd52luq %ymm27, %ymm17, %ymm19
  vpmadd52huq %ymm3, %ymm14, %ymm29
  vpmadd52huq %ymm27, %ymm17, %ymm16
  vpmadd52luq %ymm21, %ymm14, %ymm5
  vpbroadcastq 376(%r9), %ymm27
  vpmadd52luq %ymm27, %ymm0, %ymm5
  vpmadd52luq %ymm3, %ymm14, %ymm1
  vpmadd52huq %ymm31, %ymm13, %ymm10
  vpmadd52huq %ymm21, %ymm14, %ymm10
  vmovdqu 2656(%r14), %ymm13
  vmovdqu64 %ymm24, 2976(%r14)
  vpmadd52huq %ymm27, %ymm13, %ymm29
  vpmadd52huq %ymm27, %ymm0, %ymm10
  vpbroadcastq 320(%r9), %ymm24
  vpmadd52luq %ymm24, %ymm13, %ymm2
  vpmadd52luq %ymm13, %ymm27, %ymm1
  vpbroadcastq 328(%r9), %ymm0
  vpmadd52luq %ymm0, %ymm14, %ymm2
  vpmadd52huq %ymm0, %ymm14, %ymm6
  vpbroadcastq 352(%r9), %ymm14
  vpmadd52huq %ymm24, %ymm13, %ymm6
  vpmadd52luq %ymm14, %ymm13, %ymm5
  vpaddq %ymm2, %ymm2, %ymm2
  vpmadd52huq %ymm14, %ymm13, %ymm10
  vmovdqa64 %ymm9, %ymm13
  vpaddq %ymm15, %ymm15, %ymm15
  vmovdqu64 %ymm17, 3008(%r14)
  vmovdqu64 Lu_wide+36320(%rip), %ymm17
  vmovdqu %ymm8, 2656(%r14)
  vpaddq %ymm6, %ymm6, %ymm6
  vmovdqu 2624(%r14), %ymm8
  vpmadd52huq %ymm26, %ymm8, %ymm10
  vpmadd52luq %ymm8, %ymm31, %ymm1
  vpmadd52huq %ymm31, %ymm8, %ymm29
  vpermt2q %ymm18, %ymm17, %ymm13
  vpaddq %ymm12, %ymm12, %ymm12{%k1}
  vmovdqu64 Lu_wide+36416(%rip), %ymm31
  vpmadd52huq %ymm30, %ymm8, %ymm6
  vpmadd52luq %ymm30, %ymm8, %ymm2
  vpermt2q %ymm22, %ymm17, %ymm18
  vpmadd52luq %ymm26, %ymm8, %ymm5
  vmovdqu Lu_wide+36352(%rip), %ymm8
  vpermt2q %ymm22, %ymm8, %ymm9
  vmovdqa64 %ymm25, %ymm22
  vpermt2q %ymm15, %ymm17, %ymm22
  vmovdqa64 %ymm12, %ymm17
  vpermt2q %ymm15, %ymm8, %ymm17
  vmovdqu 2592(%r14), %ymm8
  vpmadd52huq %ymm4, %ymm8, %ymm6
  vpermt2q %ymm12, %ymm31, %ymm25
  vpsllq $5, %ymm7, %ymm12
  vmovdqu64 2560(%r14), %ymm31
  vmovdqu Lu_wide+36448(%rip), %ymm15
  vpsllq $5, %ymm23, %ymm23
  vpmadd52huq %ymm21, %ymm8, %ymm29
  vpmadd52luq %ymm8, %ymm21, %ymm1
  vpmadd52luq %ymm31, %ymm14, %ymm1
  vpmadd52huq %ymm3, %ymm31, %ymm6
  vpsllvq %ymm15, %ymm9, %ymm9
  vpaddq %ymm9, %ymm22, %ymm9
  vpmadd52luq %ymm4, %ymm8, %ymm2
  vpmadd52huq %ymm11, %ymm8, %ymm10
  vmovdqu64 Lu_wide+36384(%rip), %ymm22
  vpsllvq %ymm22, %ymm13, %ymm13
  vpmadd52huq %ymm14, %ymm31, %ymm29
  vmovdqu64 Lu_wide+36512(%rip), %ymm22
  vpaddq %ymm13, %ymm17, %ymm13
  vpaddq %ymm23, %ymm20, %ymm17
  vpmadd52huq %ymm0, %ymm31, %ymm10
  vpmadd52luq %ymm0, %ymm31, %ymm5
  vpmadd52luq %ymm3, %ymm31, %ymm2
  vpaddq %ymm17, %ymm17, %ymm20
  vmovdqu64 2528(%r14), %ymm23
  vpsllvq %ymm15, %ymm18, %ymm15
  vpmadd52huq %ymm26, %ymm23, %ymm29
  vpmadd52luq %ymm23, %ymm26, %ymm1
  vpmadd52huq %ymm24, %ymm23, %ymm10
  vpmadd52huq %ymm27, %ymm23, %ymm6
  vpaddq %ymm15, %ymm25, %ymm15
  valignq $3, %ymm7, %ymm16, %ymm7
  vmovdqu64 2432(%r14), %ymm16
  vpsllq $4, %ymm7, %ymm7
  vpmadd52luq %ymm11, %ymm8, %ymm5
  vpaddq %ymm10, %ymm10, %ymm18
  vmovdqu64 2496(%r14), %ymm25
  vpaddq %ymm7, %ymm28, %ymm7
  vpsubq %ymm17, %ymm22, %ymm8
  vpbroadcastq Lu_constants+952(%rip), %ymm10
  vpmadd52luq %ymm27, %ymm23, %ymm2
  vpsubq %ymm20, %ymm8, %ymm8
  vpaddq %ymm8, %ymm9, %ymm8
  vpmadd52huq %ymm3, %ymm16, %ymm18
  vpmadd52luq %ymm24, %ymm23, %ymm5
  vpaddq %ymm12, %ymm19, %ymm9
  vmovdqu64 2464(%r14), %ymm19
  vpbroadcastq 728(%r9), %ymm20
  vpbroadcastq Lu_constants+960(%rip), %ymm12
  vpsubq %ymm7, %ymm12, %ymm12
  vpbroadcastq 368(%r9), %ymm22
  vpsubq %ymm9, %ymm10, %ymm10
  vpmadd52huq %ymm11, %ymm25, %ymm29
  vpaddq %ymm9, %ymm9, %ymm23
  vpmadd52huq %ymm0, %ymm19, %ymm29
  vpsubq %ymm23, %ymm10, %ymm10
  vpaddq %ymm5, %ymm5, %ymm23
  vpmadd52luq %ymm25, %ymm11, %ymm1
  vpmadd52luq %ymm22, %ymm25, %ymm2
  vpsrlq $47, %ymm8, %ymm5
  vpmadd52huq %ymm21, %ymm19, %ymm6
  vpaddq %ymm7, %ymm7, %ymm11
  vpsubq %ymm11, %ymm12, %ymm11
  vpaddq %ymm11, %ymm13, %ymm11
  vpsrlq $47, %ymm11, %ymm12
  vpbroadcastq Lu_constants+288(%rip), %ymm26
  vmovdqu64 Lu_wide+36480(%rip), %ymm27
  vpbroadcastq Lu_constants+384(%rip), %ymm28
  vpandq %ymm28, %ymm11, %ymm11
  vpmadd52huq %ymm22, %ymm25, %ymm6
  vpxorq %xmm22, %xmm22, %xmm22
  vpaddq %ymm10, %ymm15, %ymm31
  valignq $3, %ymm8, %ymm31, %ymm10
  vpsrlq $48, %ymm10, %ymm10
  vpaddq %ymm10, %ymm11, %ymm10
  vpmadd52luq %ymm21, %ymm19, %ymm2
  vpxorq %xmm21, %xmm21, %xmm21
  vpxorq %xmm11, %xmm11, %xmm11
  vpbroadcastq 776(%r9), %ymm13
  vpandq %ymm27, %ymm8, %ymm8
  vpaddq %ymm12, %ymm8, %ymm8
  vpmadd52luq %ymm20, %ymm8, %ymm22
  valignq $2, %ymm10, %ymm8, %ymm12
  valignq $1, %ymm10, %ymm8, %ymm15
  vpmadd52huq %ymm13, %ymm15, %ymm21
  vpandq %ymm26, %ymm31, %ymm31
  vpaddq %ymm5, %ymm31, %ymm31
  vpmadd52luq %ymm30, %ymm25, %ymm23
  vpmadd52huq %ymm30, %ymm25, %ymm18
  vpxorq %xmm25, %xmm25, %xmm25
  vpmadd52huq %ymm4, %ymm19, %ymm18
  vpmadd52luq %ymm19, %ymm0, %ymm1
  vpbroadcastq 752(%r9), %ymm30
  vpmadd52luq %ymm30, %ymm8, %ymm11
  vpmadd52luq %ymm4, %ymm19, %ymm23
  vpmadd52luq %ymm16, %ymm24, %ymm1
  vpbroadcastq 784(%r9), %ymm19
  vpmadd52luq %ymm19, %ymm10, %ymm11
  vpmadd52luq %ymm14, %ymm16, %ymm2
  vpmadd52luq %ymm3, %ymm16, %ymm23
  vpmadd52huq %ymm24, %ymm16, %ymm29
  vpxorq %xmm24, %xmm24, %xmm24
  vpmadd52huq %ymm14, %ymm16, %ymm6
  vpbroadcastq 768(%r9), %ymm16
  vpmadd52huq %ymm16, %ymm12, %ymm21
  vpbroadcastq 760(%r9), %ymm0
  vpmadd52luq %ymm0, %ymm10, %ymm22
  vpmadd52huq %ymm0, %ymm10, %ymm24
  vpsllq $5, %ymm6, %ymm3
  vpaddq %ymm3, %ymm23, %ymm23
  vpbroadcastq 704(%r9), %ymm3
  vpmadd52huq %ymm30, %ymm15, %ymm24
  vpmadd52luq %ymm16, %ymm12, %ymm11
  vpbroadcastq 720(%r9), %ymm4
  vpxorq %xmm5, %xmm5, %xmm5
  vpmadd52huq %ymm4, %ymm15, %ymm25
  vpmadd52luq %ymm20, %ymm10, %ymm5
  vpmadd52luq %ymm30, %ymm15, %ymm22
  vpbroadcastq 744(%r9), %ymm14
  vpmadd52luq %ymm4, %ymm15, %ymm5
  vpmadd52luq %ymm13, %ymm15, %ymm11
  vpbroadcastq 712(%r9), %ymm15
  vpmadd52huq %ymm19, %ymm10, %ymm21
  vpmadd52luq %ymm14, %ymm12, %ymm22
  vpmadd52huq %ymm15, %ymm12, %ymm25
  vpmadd52huq %ymm14, %ymm12, %ymm24
  vpmadd52luq %ymm15, %ymm12, %ymm5
  valignq $3, %ymm10, %ymm8, %ymm12
  vpmadd52luq %ymm3, %ymm12, %ymm5
  vpaddq %ymm5, %ymm5, %ymm5
  valignq $3, %ymm6, %ymm18, %ymm6
  vpmadd52luq %ymm0, %ymm12, %ymm11
  vpmadd52huq %ymm0, %ymm12, %ymm21
  vpmadd52huq %ymm3, %ymm12, %ymm25
  valignq $1, %ymm8, %ymm31, %ymm18
  vpmadd52huq %ymm4, %ymm18, %ymm24
  vpbroadcastq 736(%r9), %ymm3
  vpmadd52luq %ymm3, %ymm12, %ymm22
  vpmadd52huq %ymm3, %ymm12, %ymm24
  vpmadd52huq %ymm20, %ymm10, %ymm25
  vpmadd52huq %ymm20, %ymm8, %ymm24
  vpaddq %ymm25, %ymm25, %ymm25
  vpmadd52huq %ymm30, %ymm8, %ymm21
  vpmadd52luq %ymm14, %ymm18, %ymm11
  vpmadd52huq %ymm19, %ymm8, %ymm25
  vpmadd52huq %ymm14, %ymm18, %ymm21
  vpmadd52luq %ymm13, %ymm18, %ymm5
  vpmadd52huq %ymm13, %ymm18, %ymm25
  vpmadd52luq %ymm4, %ymm18, %ymm22
  vpandq %ymm28, %ymm7, %ymm12
  vpandq %ymm27, %ymm17, %ymm13
  vpsrlq $47, %ymm7, %ymm7
  vpaddq %ymm7, %ymm13, %ymm7
  vpaddq %ymm7, %ymm8, %ymm7
  vpsllq $2, %ymm7, %ymm13
  vpmadd52luq %ymm19, %ymm8, %ymm5
  valignq $3, %ymm17, %ymm9, %ymm18
  vpsrlq $47, %ymm17, %ymm17
  vpsllq $4, %ymm6, %ymm6
  vpaddq %ymm6, %ymm1, %ymm1
  vpsrlq $47, %ymm1, %ymm6
  vpandq %ymm26, %ymm9, %ymm9
  vpaddq %ymm17, %ymm9, %ymm9
  vpaddq %ymm9, %ymm31, %ymm9
  vmovdqu %ymm9, 2464(%r14)
  vpsrlq $48, %ymm18, %ymm17
  vpaddq %ymm17, %ymm12, %ymm12
  valignq $2, %ymm8, %ymm31, %ymm17
  vpaddq %ymm12, %ymm10, %ymm12
  vpsllq $2, %ymm9, %ymm9
  vpmadd52huq %ymm15, %ymm17, %ymm24
  vmovdqu %ymm13, 448(%r9)
  vpandq %ymm28, %ymm1, %ymm1
  vpxorq %xmm18, %xmm18, %xmm18
  vpsllq $5, %ymm29, %ymm13
  vpaddq %ymm13, %ymm2, %ymm2
  valignq $3, %ymm2, %ymm23, %ymm13
  vpsrlq $48, %ymm13, %ymm13
  vpandq %ymm27, %ymm2, %ymm27
  vpaddq %ymm6, %ymm27, %ymm27
  vpaddq %ymm13, %ymm1, %ymm28
  vpxorq %xmm29, %xmm29, %xmm29
  vpmadd52luq %ymm3, %ymm17, %ymm11
  valignq $3, %ymm28, %ymm27, %ymm1
  vpmadd52luq %ymm1, %ymm1, %ymm18
  vpmadd52huq %ymm3, %ymm17, %ymm21
  vpmadd52huq %ymm1, %ymm1, %ymm29
  vpsrlq $47, %ymm2, %ymm2
  vpxorq %xmm6, %xmm6, %xmm6
  vpaddq %ymm28, %ymm28, %ymm13
  vpandq %ymm26, %ymm23, %ymm23
  vpsllq $2, %ymm12, %ymm26
  vmovdqu64 %ymm26, 416(%r9)
  valignq $3, %ymm8, %ymm31, %ymm26
  vpaddq %ymm2, %ymm23, %ymm23
  valignq $3, %ymm27, %ymm23, %ymm31
  vpxorq %xmm2, %xmm2, %xmm2
  vpmadd52huq %ymm16, %ymm17, %ymm25
  vmovdqu %ymm12, 2432(%r14)
  vmovdqu %ymm9, 480(%r9)
  vpmadd52luq %ymm27, %ymm31, %ymm2
  vmovdqu %ymm7, 2496(%r14)
  valignq $3, %ymm31, %ymm13, %ymm7
  vpmadd52luq %ymm7, %ymm31, %ymm18
  vpmadd52huq %ymm7, %ymm31, %ymm29
  vpxorq %xmm8, %xmm8, %xmm8
  vpmadd52luq %ymm28, %ymm28, %ymm2
  vpmadd52luq %ymm7, %ymm27, %ymm6
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52luq %ymm15, %ymm17, %ymm22
  vpmadd52huq %ymm28, %ymm28, %ymm8
  valignq $1, %ymm31, %ymm13, %ymm12
  vpmadd52luq %ymm16, %ymm17, %ymm5
  vpmadd52huq %ymm1, %ymm13, %ymm9
  vpmadd52huq %ymm7, %ymm27, %ymm9
  vpaddq %ymm10, %ymm10, %ymm17
  vpmadd52huq %ymm20, %ymm26, %ymm21
  vpmadd52luq %ymm20, %ymm26, %ymm11
  vpmadd52huq %ymm27, %ymm31, %ymm8
  valignq $1, %ymm26, %ymm17, %ymm20
  vpmadd52huq %ymm4, %ymm20, %ymm21
  vpmadd52luq %ymm1, %ymm13, %ymm6
  vpbroadcastq 704(%r9), %ymm10
  vpmadd52luq %ymm0, %ymm26, %ymm5
  vpmadd52luq %ymm30, %ymm20, %ymm5
  vpmadd52huq %ymm0, %ymm26, %ymm25
  valignq $2, %ymm31, %ymm13, %ymm0
  vpmadd52luq %ymm0, %ymm12, %ymm18
  vpmadd52huq %ymm0, %ymm12, %ymm29
  vpmadd52luq %ymm10, %ymm26, %ymm22
  vpmadd52luq %ymm4, %ymm20, %ymm11
  vpmadd52huq %ymm30, %ymm20, %ymm25
  valignq $3, %ymm26, %ymm17, %ymm30
  valignq $2, %ymm26, %ymm17, %ymm17
  vpmadd52huq %ymm14, %ymm17, %ymm25
  vpmadd52luq %ymm3, %ymm30, %ymm5
  vpmadd52luq %ymm14, %ymm17, %ymm5
  valignq $2, %ymm27, %ymm23, %ymm4
  vpmadd52huq %ymm10, %ymm26, %ymm24
  vmovdqu64 %ymm23, 2528(%r14)
  vpaddq %ymm22, %ymm22, %ymm22
  vmovdqu %ymm7, 2560(%r14)
  vpmadd52luq %ymm16, %ymm30, %ymm22
  vmovdqu %ymm12, 2592(%r14)
  vpmadd52luq %ymm19, %ymm20, %ymm22
  vpaddq %ymm24, %ymm24, %ymm24
  vpxorq %xmm26, %xmm26, %xmm26
  vpmadd52luq %ymm12, %ymm4, %ymm6
  vpmadd52huq %ymm16, %ymm30, %ymm24
  vmovdqu64 2912(%r14), %ymm16
  vmovdqu 2976(%r14), %ymm14
  vpmadd52huq %ymm3, %ymm30, %ymm25
  vpmadd52luq %ymm15, %ymm17, %ymm11
  vpmadd52luq %ymm14, %ymm16, %ymm26
  vpmadd52huq %ymm10, %ymm30, %ymm21
  vpmadd52huq %ymm4, %ymm13, %ymm29
  vpmadd52huq %ymm15, %ymm17, %ymm21
  vpxorq %xmm3, %xmm3, %xmm3
  vpmadd52luq %ymm4, %ymm13, %ymm18
  vmovdqu64 %ymm31, 2624(%r14)
  vpmadd52huq %ymm19, %ymm20, %ymm24
  vmovdqu64 2688(%r14), %ymm19
  valignq $1, %ymm27, %ymm23, %ymm20
  vpxorq %xmm23, %xmm23, %xmm23
  vpmadd52luq %ymm10, %ymm30, %ymm11
  vpbroadcastq 776(%r9), %ymm30
  vpsllq $5, %ymm25, %ymm10
  vpmadd52huq %ymm20, %ymm4, %ymm8
  vmovdqu 2848(%r14), %ymm13
  vpmadd52huq %ymm16, %ymm16, %ymm3
  vpmadd52huq %ymm0, %ymm20, %ymm9
  vmovdqu 2944(%r14), %ymm15
  vpmadd52huq %ymm30, %ymm17, %ymm24
  valignq $3, %ymm25, %ymm24, %ymm24
  vpxorq %xmm25, %xmm25, %xmm25
  vmovdqu %ymm0, 2848(%r14)
  vpmadd52huq %ymm16, %ymm19, %ymm23
  vpsllq $4, %ymm24, %ymm24
  vpmadd52luq %ymm30, %ymm17, %ymm22
  valignq $2, %ymm28, %ymm27, %ymm17
  vpmadd52luq %ymm17, %ymm0, %ymm2
  vpaddq %ymm24, %ymm11, %ymm11
  vpxorq %xmm24, %xmm24, %xmm24
  vpaddq %ymm10, %ymm22, %ymm10
  vpaddq %ymm17, %ymm17, %ymm22
  vmovdqu %ymm4, 3040(%r14)
  vpmadd52luq %ymm1, %ymm12, %ymm2
  vpmadd52luq %ymm0, %ymm20, %ymm6
  vpmadd52luq %ymm20, %ymm4, %ymm2
  vpxorq %xmm30, %xmm30, %xmm30
  vpmadd52luq %ymm16, %ymm19, %ymm30
  vpmadd52huq %ymm16, %ymm14, %ymm25
  vpmadd52huq %ymm17, %ymm0, %ymm8
  vpmadd52huq %ymm12, %ymm4, %ymm9
  vmovdqu 2880(%r14), %ymm0
  vpmadd52huq %ymm1, %ymm12, %ymm8
  vmovdqu Lu_wide+36352(%rip), %ymm4
  vpmadd52luq %ymm15, %ymm19, %ymm24
  vmovdqu 2784(%r14), %ymm12
  vpmadd52huq %ymm15, %ymm19, %ymm3
  vpsllq $5, %ymm21, %ymm21
  vpmadd52luq %ymm27, %ymm22, %ymm18
  vpmadd52huq %ymm27, %ymm22, %ymm29
  vmovdqu64 2656(%r14), %ymm22
  vpmadd52luq %ymm16, %ymm16, %ymm24
  vpaddq %ymm21, %ymm5, %ymm5
  vmovdqu64 2816(%r14), %ymm16
  valignq $1, %ymm28, %ymm27, %ymm21
  vpmadd52huq %ymm21, %ymm7, %ymm8
  vpmadd52luq %ymm21, %ymm7, %ymm2
  vpaddq %ymm21, %ymm21, %ymm7
  vpmadd52huq %ymm17, %ymm7, %ymm9
  vpmadd52luq %ymm0, %ymm22, %ymm30
  vpmadd52luq %ymm17, %ymm7, %ymm6
  vpmadd52luq %ymm12, %ymm16, %ymm30
  vpmadd52luq %ymm16, %ymm19, %ymm26
  vpmadd52luq %ymm20, %ymm7, %ymm18
  vpaddq %ymm9, %ymm9, %ymm9
  vpmadd52huq %ymm20, %ymm7, %ymm29
  vpmadd52huq %ymm13, %ymm13, %ymm23
  vpmadd52luq %ymm13, %ymm13, %ymm30
  vpmadd52huq %ymm19, %ymm16, %ymm25
  vpaddq %ymm6, %ymm6, %ymm19
  vpmadd52luq %ymm31, %ymm31, %ymm19
  vmovdqu 2752(%r14), %ymm6
  vmovdqu 3008(%r14), %ymm7
  vpmadd52huq %ymm16, %ymm14, %ymm3
  vpmadd52huq %ymm15, %ymm12, %ymm25
  vpmadd52luq %ymm16, %ymm14, %ymm24
  vpmadd52huq %ymm0, %ymm22, %ymm23
  vpmadd52luq %ymm12, %ymm15, %ymm26
  vmovdqa64 %ymm19, %ymm13
  vpmadd52huq %ymm31, %ymm31, %ymm9
  vpmadd52luq %ymm22, %ymm7, %ymm24
  vpmadd52luq %ymm7, %ymm0, %ymm26
  vmovdqu 2720(%r14), %ymm14
  vpaddq %ymm14, %ymm14, %ymm31
  vpmadd52luq %ymm6, %ymm31, %ymm26
  vpmadd52luq %ymm14, %ymm7, %ymm30
  vpmadd52huq %ymm12, %ymm16, %ymm23
  vpmadd52huq %ymm14, %ymm7, %ymm23
  vpmadd52huq %ymm12, %ymm31, %ymm3
  vpmadd52huq %ymm6, %ymm31, %ymm25
  vpmadd52huq %ymm7, %ymm0, %ymm25
  vpaddq %ymm25, %ymm25, %ymm16
  vpmadd52huq %ymm22, %ymm22, %ymm16
  vpmadd52huq %ymm7, %ymm22, %ymm3
  vmovdqu Lu_wide+36448(%rip), %ymm7
  vpmadd52huq %ymm6, %ymm15, %ymm23
  vpaddq %ymm6, %ymm6, %ymm25
  vpaddq %ymm18, %ymm18, %ymm18{%k1}
  vpmadd52luq %ymm6, %ymm15, %ymm30
  vpaddq %ymm26, %ymm26, %ymm26
  vpmadd52luq %ymm22, %ymm22, %ymm26
  vpmadd52luq %ymm0, %ymm25, %ymm24
  vpbroadcastq Lu_constants+384(%rip), %ymm22
  vpaddq %ymm2, %ymm2, %ymm2
  vmovdqa64 %ymm18, %ymm6
  vmovdqa64 %ymm29, %ymm14
  vpmadd52luq %ymm12, %ymm31, %ymm24
  vpermt2q %ymm8, %ymm4, %ymm29
  vmovdqu64 Lu_wide+36320(%rip), %ymm31
  vpermt2q %ymm9, %ymm31, %ymm14
  vpaddq %ymm30, %ymm30, %ymm30
  vpermt2q %ymm8, %ymm31, %ymm9
  vmovdqu Lu_wide+36384(%rip), %ymm8
  vpaddq %ymm24, %ymm24, %ymm24{%k1}
  vmovdqu Lu_wide+36480(%rip), %ymm12
  vpermt2q %ymm2, %ymm31, %ymm13
  vpsllvq %ymm7, %ymm9, %ymm9
  vmovdqu Lu_wide+36416(%rip), %ymm15
  vpermt2q %ymm18, %ymm15, %ymm19
  vpaddq %ymm9, %ymm19, %ymm18
  vpsllvq %ymm7, %ymm29, %ymm9
  vpaddq %ymm9, %ymm13, %ymm9
  vpmadd52huq %ymm0, %ymm25, %ymm3
  vmovdqu64 %ymm28, 2880(%r14)
  vmovdqa64 %ymm3, %ymm19
  vpermt2q %ymm16, %ymm31, %ymm19
  vpxorq %xmm25, %xmm25, %xmm25
  vpermt2q %ymm23, %ymm4, %ymm3
  vpermt2q %ymm23, %ymm31, %ymm16
  valignq $3, %ymm9, %ymm18, %ymm0
  vpermt2q %ymm2, %ymm4, %ymm6
  vpsllvq %ymm7, %ymm3, %ymm2
  vpbroadcastq 1168(%r9), %ymm23
  vmovdqa64 %ymm24, %ymm29
  vpandq %ymm12, %ymm9, %ymm3
  vpermt2q %ymm30, %ymm4, %ymm29
  vpsllvq %ymm8, %ymm19, %ymm4
  vmovdqa64 %ymm26, %ymm19
  vpermt2q %ymm30, %ymm31, %ymm19
  vpaddq %ymm2, %ymm19, %ymm2
  vpaddq %ymm4, %ymm29, %ymm4
  vpaddq %ymm11, %ymm4, %ymm4
  vpxorq %xmm19, %xmm19, %xmm19
  vpsllvq %ymm8, %ymm14, %ymm8
  vpaddq %ymm8, %ymm6, %ymm6
  vpsrlq $47, %ymm6, %ymm8
  vpxorq %xmm29, %xmm29, %xmm29
  vpsllvq %ymm7, %ymm16, %ymm7
  vpaddq %ymm8, %ymm3, %ymm3
  vmovdqu %ymm3, 2944(%r14)
  vpbroadcastq 1008(%r9), %ymm16
  vpermt2q %ymm24, %ymm15, %ymm26
  vpaddq %ymm11, %ymm4, %ymm3
  vpxorq %xmm24, %xmm24, %xmm24
  vpaddq %ymm7, %ymm26, %ymm4
  vpaddq %ymm10, %ymm4, %ymm4
  vpbroadcastq Lu_constants+288(%rip), %ymm26
  vmovdqu64 3040(%r14), %ymm30
  vpbroadcastq 1088(%r9), %ymm31
  vpxorq %xmm7, %xmm7, %xmm7
  vpmadd52huq %ymm31, %ymm21, %ymm7
  vpmadd52luq %ymm31, %ymm21, %ymm25
  vpsrlq $48, %ymm0, %ymm0
  vpxorq %xmm31, %xmm31, %xmm31
  vpaddq %ymm10, %ymm4, %ymm4
  vpandq %ymm22, %ymm6, %ymm6
  vpbroadcastq 1232(%r9), %ymm8
  vpmadd52huq %ymm23, %ymm30, %ymm7
  vpmadd52luq %ymm8, %ymm1, %ymm31
  vpbroadcastq 1104(%r9), %ymm10
  vpaddq %ymm5, %ymm2, %ymm2
  vpbroadcastq 1184(%r9), %ymm11
  vpmadd52huq %ymm10, %ymm17, %ymm7
  vpandq %ymm26, %ymm18, %ymm13
  vpmadd52luq %ymm23, %ymm1, %ymm24
  vmovdqu64 2624(%r14), %ymm18
  vpmadd52luq %ymm8, %ymm18, %ymm24
  vpmadd52huq %ymm11, %ymm28, %ymm19
  vpmadd52luq %ymm11, %ymm27, %ymm24
  vpmadd52luq %ymm30, %ymm23, %ymm25
  vpmadd52huq %ymm8, %ymm18, %ymm29
  vpmadd52luq %ymm18, %ymm11, %ymm25
  vpaddq %ymm0, %ymm6, %ymm0
  vpmadd52luq %ymm11, %ymm28, %ymm31
  vpmadd52luq %ymm10, %ymm17, %ymm25
  vpbroadcastq 1024(%r9), %ymm6
  vpsrlq $47, %ymm9, %ymm9
  vpbroadcastq 1136(%r9), %ymm14
  vpaddq %ymm9, %ymm13, %ymm9
  vmovdqu %ymm9, 2752(%r14)
  vpmadd52huq %ymm8, %ymm1, %ymm19
  vpmadd52huq %ymm11, %ymm27, %ymm29
  vpbroadcastq 1152(%r9), %ymm9
  vpmadd52huq %ymm9, %ymm20, %ymm7
  vpmadd52luq %ymm9, %ymm20, %ymm25
  vpbroadcastq 1120(%r9), %ymm13
  vmovdqu %ymm0, 2656(%r14)
  vpbroadcastq 1216(%r9), %ymm0
  vpbroadcastq 1200(%r9), %ymm15
  vpmadd52huq %ymm11, %ymm18, %ymm7
  vpmadd52huq %ymm15, %ymm21, %ymm19
  vpmadd52luq %ymm13, %ymm1, %ymm25
  vpmadd52huq %ymm0, %ymm17, %ymm19
  vpaddq %ymm19, %ymm19, %ymm19
  vpmadd52huq %ymm10, %ymm30, %ymm19
  vpmadd52luq %ymm14, %ymm27, %ymm25
  vpmadd52luq %ymm14, %ymm21, %ymm24
  vpmadd52huq %ymm23, %ymm1, %ymm29
  vpmadd52luq %ymm0, %ymm17, %ymm31
  vpsrlq $47, %ymm3, %ymm11
  vpmadd52huq %ymm14, %ymm21, %ymm29
  vpmadd52luq %ymm15, %ymm20, %ymm24
  vpmadd52luq %ymm0, %ymm30, %ymm24
  vpmadd52luq %ymm15, %ymm21, %ymm31
  vpaddq %ymm31, %ymm31, %ymm21
  vpbroadcastq 1088(%r9), %ymm31
  vpmadd52huq %ymm13, %ymm18, %ymm19
  vpmadd52huq %ymm13, %ymm1, %ymm7
  vpmadd52luq %ymm13, %ymm18, %ymm21
  vpmadd52huq %ymm13, %ymm28, %ymm29
  vmovdqu64 2592(%r14), %ymm18
  vpaddq %ymm5, %ymm2, %ymm1
  vmovdqu 2560(%r14), %ymm2
  vpmadd52huq %ymm8, %ymm2, %ymm7
  vpmadd52huq %ymm0, %ymm30, %ymm29
  vpmadd52luq %ymm9, %ymm17, %ymm24
  vpbroadcastq 1072(%r9), %ymm5
  vpmadd52luq %ymm5, %ymm27, %ymm21
  vpmadd52huq %ymm5, %ymm28, %ymm7
  vpmadd52huq %ymm9, %ymm17, %ymm29
  vpmadd52huq %ymm14, %ymm18, %ymm19
  vpmadd52luq %ymm31, %ymm20, %ymm21
  vpmadd52luq %ymm5, %ymm28, %ymm25
  vpmadd52luq %ymm2, %ymm8, %ymm25
  vpmadd52luq %ymm13, %ymm28, %ymm24
  valignq $3, %ymm1, %ymm4, %ymm8
  vpsrlq $48, %ymm8, %ymm8
  vpandq %ymm22, %ymm3, %ymm3
  vpmadd52huq %ymm5, %ymm27, %ymm19
  vpmadd52luq %ymm10, %ymm30, %ymm21
  vpmadd52huq %ymm23, %ymm2, %ymm19
  vpaddq %ymm24, %ymm24, %ymm17
  vpbroadcastq 912(%r9), %ymm24
  vmovdqu64 2848(%r14), %ymm28
  vpmadd52huq %ymm9, %ymm28, %ymm19
  vpmadd52huq %ymm14, %ymm27, %ymm7
  vpmadd52huq %ymm15, %ymm20, %ymm29
  vpaddq %ymm29, %ymm29, %ymm29
  vpmadd52luq %ymm5, %ymm18, %ymm17
  vpmadd52huq %ymm15, %ymm18, %ymm7
  vpmadd52luq %ymm28, %ymm0, %ymm25
  vpmadd52luq %ymm23, %ymm2, %ymm21
  vpmadd52luq %ymm9, %ymm28, %ymm21
  vpmadd52luq %ymm31, %ymm28, %ymm17
  vmovdqu64 2944(%r14), %ymm23
  vpsrlq $47, %ymm1, %ymm9
  vpbroadcastq 944(%r9), %ymm30
  vpmadd52huq %ymm10, %ymm2, %ymm29
  vpmadd52huq %ymm5, %ymm18, %ymm29
  vpandq %ymm12, %ymm1, %ymm1
  vpmadd52huq %ymm31, %ymm20, %ymm19
  vpmadd52huq %ymm31, %ymm28, %ymm29
  vpmadd52luq %ymm18, %ymm15, %ymm25
  vpaddq %ymm11, %ymm1, %ymm1
  vpandq %ymm26, %ymm4, %ymm4
  vpbroadcastq 896(%r9), %ymm20
  vmovdqu64 2656(%r14), %ymm31
  vpaddq %ymm9, %ymm4, %ymm4
  vpxorq %xmm5, %xmm5, %xmm5
  vpbroadcastq Lu_constants+464(%rip), %ymm9
  valignq $3, %ymm31, %ymm23, %ymm11
  vpxorq %xmm13, %xmm13, %xmm13
  valignq $3, %ymm19, %ymm29, %ymm15
  vpmadd52luq %ymm10, %ymm2, %ymm17
  vmovdqu %ymm4, 2848(%r14)
  vpmadd52luq %ymm14, %ymm18, %ymm21
  vpsllq $5, %ymm19, %ymm2
  vpaddq %ymm8, %ymm3, %ymm3
  vmovdqu %ymm3, 2624(%r14)
  vpsubq %ymm3, %ymm9, %ymm18
  valignq $1, %ymm31, %ymm23, %ymm19
  vpbroadcastq 960(%r9), %ymm29
  vpxorq %xmm3, %xmm3, %xmm3
  vpsllq $4, %ymm15, %ymm4
  vmovdqu64 %ymm27, 2560(%r14)
  vpaddq %ymm2, %ymm17, %ymm17
  vpandq %ymm26, %ymm17, %ymm2
  vmovdqu64 2752(%r14), %ymm26
  vpbroadcastq 928(%r9), %ymm27
  valignq $2, %ymm31, %ymm23, %ymm8
  vpaddq %ymm4, %ymm25, %ymm4
  vpxorq %xmm25, %xmm25, %xmm25
  vpmadd52huq %ymm0, %ymm28, %ymm7
  vpsrlq $47, %ymm4, %ymm0
  vpbroadcastq 992(%r9), %ymm28
  vpsllq $5, %ymm7, %ymm7
  vpaddq %ymm7, %ymm21, %ymm7
  valignq $3, %ymm7, %ymm17, %ymm9
  vpsrlq $47, %ymm7, %ymm10
  vpmadd52huq %ymm6, %ymm19, %ymm13
  vpmadd52huq %ymm20, %ymm31, %ymm5
  vpandq %ymm22, %ymm4, %ymm4
  vpsrlq $48, %ymm9, %ymm9
  vpaddq %ymm10, %ymm2, %ymm2
  vpmadd52huq %ymm30, %ymm11, %ymm5
  vpxorq %xmm17, %xmm17, %xmm17
  vpaddq %ymm31, %ymm31, %ymm21
  vpandq %ymm12, %ymm7, %ymm7
  vpmadd52huq %ymm30, %ymm31, %ymm3
  vpmadd52luq %ymm30, %ymm31, %ymm17
  vmovdqu %ymm1, 2592(%r14)
  vpaddq %ymm0, %ymm7, %ymm0
  vpmadd52huq %ymm16, %ymm31, %ymm13
  valignq $2, %ymm23, %ymm26, %ymm22
  vpmadd52huq %ymm28, %ymm22, %ymm5
  vpxorq %xmm1, %xmm1, %xmm1
  vpmadd52luq %ymm30, %ymm11, %ymm1
  vmovdqu %ymm2, 576(%r9)
  vpbroadcastq 592(%r9), %ymm2
  vpmadd52luq %ymm16, %ymm31, %ymm25
  valignq $1, %ymm23, %ymm26, %ymm7
  vpmadd52huq %ymm24, %ymm19, %ymm5
  vpaddq %ymm9, %ymm4, %ymm4
  vmovdqu %ymm4, 512(%r9)
  vpbroadcastq 1040(%r9), %ymm4
  vpmadd52luq %ymm4, %ymm8, %ymm25
  vpmadd52luq %ymm6, %ymm19, %ymm25
  vpmadd52huq %ymm27, %ymm8, %ymm5
  vpmadd52luq %ymm28, %ymm11, %ymm17
  vpmadd52huq %ymm28, %ymm11, %ymm3
  valignq $3, %ymm23, %ymm26, %ymm26
  vpbroadcastq 1056(%r9), %ymm9
  valignq $1, %ymm26, %ymm21, %ymm10
  vpmadd52luq %ymm9, %ymm11, %ymm25
  vpaddq %ymm25, %ymm25, %ymm25
  vpmadd52luq %ymm29, %ymm10, %ymm25
  vpmadd52huq %ymm29, %ymm19, %ymm3
  vpmadd52huq %ymm4, %ymm8, %ymm13
  vpmadd52luq %ymm6, %ymm7, %ymm17
  vpmadd52luq %ymm24, %ymm19, %ymm1
  vpmadd52luq %ymm16, %ymm26, %ymm1
  vpmadd52huq %ymm16, %ymm23, %ymm3
  vpmadd52huq %ymm9, %ymm11, %ymm13
  vpmadd52luq %ymm29, %ymm19, %ymm17
  vpbroadcastq 976(%r9), %ymm14
  vpaddq %ymm13, %ymm13, %ymm13
  vpmadd52huq %ymm20, %ymm23, %ymm13
  vpmadd52luq %ymm6, %ymm10, %ymm1
  vmovdqu %ymm0, 544(%r9)
  vpmadd52luq %ymm20, %ymm23, %ymm25
  vpxorq %xmm0, %xmm0, %xmm0
  vpmadd52luq %ymm28, %ymm22, %ymm1
  vpmadd52luq %ymm14, %ymm7, %ymm1
  vpmadd52luq %ymm20, %ymm31, %ymm1
  vpmadd52huq %ymm29, %ymm10, %ymm13
  vpmadd52huq %ymm14, %ymm7, %ymm5
  vpmadd52huq %ymm14, %ymm8, %ymm3
  vpmadd52huq %ymm24, %ymm7, %ymm13
  vpmadd52luq %ymm14, %ymm8, %ymm17
  vpmadd52huq %ymm6, %ymm10, %ymm5
  vpmadd52huq %ymm29, %ymm23, %ymm5
  vpmadd52huq %ymm16, %ymm26, %ymm5
  vpxorq %xmm15, %xmm15, %xmm15
  vpmadd52luq %ymm16, %ymm23, %ymm17
  valignq $3, %ymm26, %ymm21, %ymm16
  valignq $2, %ymm26, %ymm21, %ymm21
  vpmadd52huq %ymm14, %ymm21, %ymm13
  vpmadd52huq %ymm6, %ymm7, %ymm3
  vpmadd52huq %ymm9, %ymm26, %ymm3
  vpmadd52luq %ymm4, %ymm22, %ymm17
  vpbroadcastq 512(%r9), %ymm6
  vpmadd52huq %ymm28, %ymm16, %ymm13
  vpmadd52luq %ymm27, %ymm22, %ymm25
  vpmadd52huq %ymm4, %ymm22, %ymm3
  vpmadd52luq %ymm9, %ymm26, %ymm17
  vpaddq %ymm3, %ymm3, %ymm3
  vpmadd52luq %ymm14, %ymm21, %ymm25
  vpmadd52luq %ymm2, %ymm31, %ymm18
  vpmadd52luq %ymm29, %ymm23, %ymm1
  vpmadd52huq %ymm24, %ymm21, %ymm3
  vpbroadcastq 528(%r9), %ymm29
  vpaddq %ymm17, %ymm17, %ymm17
  vpmadd52huq %ymm27, %ymm16, %ymm3
  vpmadd52luq %ymm20, %ymm10, %ymm17
  vpmadd52huq %ymm9, %ymm16, %ymm5
  vpxorq %xmm14, %xmm14, %xmm14
  vpmadd52luq %ymm28, %ymm16, %ymm25
  vpmadd52luq %ymm27, %ymm8, %ymm1
  vpmadd52huq %ymm20, %ymm10, %ymm3
  vpxorq %xmm20, %xmm20, %xmm20
  vpmadd52luq %ymm4, %ymm21, %ymm1
  vpmadd52luq %ymm24, %ymm7, %ymm25
  vpmadd52huq %ymm30, %ymm26, %ymm13
  vpbroadcastq 544(%r9), %ymm28
  vpmadd52luq %ymm30, %ymm26, %ymm25
  vpmadd52luq %ymm27, %ymm16, %ymm17
  vpbroadcastq 568(%r9), %ymm30
  vpmadd52luq %ymm30, %ymm31, %ymm15
  vpmadd52huq %ymm30, %ymm31, %ymm20
  vpmadd52huq %ymm27, %ymm22, %ymm13
  vpmadd52huq %ymm29, %ymm19, %ymm14
  vpmadd52luq %ymm9, %ymm16, %ymm1
  vpmadd52luq %ymm6, %ymm11, %ymm0
  vpbroadcastq 536(%r9), %ymm27
  vpmadd52huq %ymm27, %ymm31, %ymm14
  vpsllq $5, %ymm13, %ymm9
  valignq $3, %ymm13, %ymm3, %ymm3
  vpmadd52huq %ymm4, %ymm21, %ymm5
  vpbroadcastq 560(%r9), %ymm4
  vpmadd52huq %ymm6, %ymm11, %ymm14
  vpsllq $4, %ymm3, %ymm3
  vpmadd52luq %ymm27, %ymm26, %ymm18
  vpaddq %ymm3, %ymm1, %ymm1
  vpsllq $5, %ymm5, %ymm3
  vpmadd52luq %ymm27, %ymm31, %ymm0
  vpmadd52luq %ymm6, %ymm26, %ymm15
  vpbroadcastq 552(%r9), %ymm5
  vpxorq %xmm13, %xmm13, %xmm13
  vpmadd52huq %ymm2, %ymm31, %ymm13
  vpbroadcastq 520(%r9), %ymm31
  vpmadd52huq %ymm31, %ymm8, %ymm14
  vpmadd52huq %ymm30, %ymm11, %ymm13
  vmovdqu64 %ymm16, 2720(%r14)
  vpaddq %ymm3, %ymm25, %ymm3
  vpmadd52huq %ymm29, %ymm7, %ymm20
  vpmadd52luq %ymm24, %ymm21, %ymm17
  vpaddq %ymm14, %ymm14, %ymm16
  vpmadd52huq %ymm4, %ymm19, %ymm20
  vpbroadcastq 576(%r9), %ymm24
  vpmadd52luq %ymm29, %ymm19, %ymm0
  vpbroadcastq 584(%r9), %ymm25
  vpmadd52luq %ymm31, %ymm22, %ymm15
  vpmadd52huq %ymm29, %ymm10, %ymm13
  vpmadd52huq %ymm4, %ymm23, %ymm13
  vpmadd52huq %ymm28, %ymm22, %ymm13
  vpaddq %ymm9, %ymm17, %ymm9
  vpmadd52luq %ymm27, %ymm23, %ymm15
  vpbroadcastq Lu_constants+456(%rip), %ymm14
  vmovdqu64 Lu_wide+36544(%rip), %ymm17
  vpmadd52huq %ymm27, %ymm23, %ymm20
  vpmadd52huq %ymm2, %ymm23, %ymm16
  vpmadd52huq %ymm25, %ymm19, %ymm13
  vpmadd52huq %ymm6, %ymm26, %ymm20
  vpmadd52huq %ymm27, %ymm26, %ymm13
  vmovdqu64 2592(%r14), %ymm27
  vpsubq %ymm27, %ymm17, %ymm17
  vpmadd52huq %ymm31, %ymm22, %ymm20
  vpmadd52luq %ymm25, %ymm7, %ymm17
  vpmadd52huq %ymm30, %ymm26, %ymm16
  vpsubq 2432(%r14), %ymm14, %ymm14
  vpbroadcastq Lu_constants+288(%rip), %ymm27
  vpaddq %ymm14, %ymm1, %ymm1
  vmovdqu Lu_wide+36576(%rip), %ymm14
  vpmadd52luq %ymm28, %ymm22, %ymm18
  vpmadd52luq %ymm28, %ymm11, %ymm15
  vpmadd52luq %ymm4, %ymm23, %ymm18
  vpmadd52huq %ymm24, %ymm8, %ymm13
  vpsubq 2496(%r14), %ymm14, %ymm14
  vpmadd52luq %ymm25, %ymm19, %ymm18
  vpaddq %ymm14, %ymm3, %ymm3
  vpbroadcastq Lu_constants+328(%rip), %ymm14
  vpsubq 2464(%r14), %ymm14, %ymm14
  vpmadd52luq %ymm2, %ymm23, %ymm17
  vpmadd52luq %ymm31, %ymm8, %ymm0
  vpmadd52luq %ymm30, %ymm11, %ymm18
  vpmadd52huq %ymm5, %ymm21, %ymm16
  vpaddq %ymm14, %ymm9, %ymm23
  vpmadd52huq %ymm5, %ymm8, %ymm20
  vpmadd52luq %ymm29, %ymm10, %ymm18
  vpmadd52luq %ymm5, %ymm7, %ymm18
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52huq %ymm28, %ymm11, %ymm20
  vpandq %ymm12, %ymm3, %ymm11
  vpsrlq $47, %ymm1, %ymm14
  vpmadd52luq %ymm30, %ymm26, %ymm17
  vpaddq %ymm14, %ymm11, %ymm26
  vmovdqu %ymm0, 3040(%r14)
  vpmadd52huq %ymm4, %ymm10, %ymm16
  vpmadd52luq %ymm4, %ymm19, %ymm15
  vpandq %ymm27, %ymm23, %ymm0
  valignq $3, %ymm3, %ymm23, %ymm11
  vpmadd52luq %ymm5, %ymm21, %ymm17
  vpmadd52luq %ymm5, %ymm8, %ymm15
  vpmadd52huq %ymm5, %ymm7, %ymm13
  vmovdqu64 2720(%r14), %ymm19
  vmovdqu 2848(%r14), %ymm5
  vpmadd52luq %ymm4, %ymm10, %ymm17
  vpxorq %xmm23, %xmm23, %xmm23
  vpmadd52luq %ymm24, %ymm22, %ymm17
  vpbroadcastq Lu_constants+312(%rip), %ymm4
  vpmadd52luq %ymm24, %ymm8, %ymm18
  vpmadd52luq %ymm31, %ymm21, %ymm18
  vpsrlq $47, %ymm3, %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  valignq $2, %ymm26, %ymm0, %ymm30
  vpxorq %xmm3, %xmm3, %xmm3
  vpbroadcastq Lu_constants+384(%rip), %ymm8
  vpsrlq $48, %ymm11, %ymm11
  vpaddq %ymm20, %ymm20, %ymm20
  vpsubq %ymm5, %ymm4, %ymm4
  vpmadd52luq %ymm25, %ymm21, %ymm4
  valignq $3, %ymm26, %ymm0, %ymm5
  vpmadd52huq %ymm24, %ymm19, %ymm20
  vpmadd52huq %ymm2, %ymm10, %ymm20
  vpmadd52huq %ymm31, %ymm21, %ymm13
  vpmadd52luq %ymm29, %ymm7, %ymm15
  vpmadd52huq %ymm25, %ymm21, %ymm20
  vpsllq $2, %ymm26, %ymm14
  vpmadd52huq %ymm25, %ymm7, %ymm16
  vpmadd52luq %ymm19, %ymm6, %ymm18
  vpxorq %xmm21, %xmm21, %xmm21
  vpandq %ymm8, %ymm1, %ymm1
  vpxorq %xmm25, %xmm25, %xmm25
  vpaddq %ymm11, %ymm1, %ymm29
  valignq $1, %ymm29, %ymm26, %ymm31
  vpaddq %ymm29, %ymm29, %ymm1
  valignq $3, %ymm5, %ymm1, %ymm7
  vpmadd52huq %ymm31, %ymm7, %ymm21
  vmovdqu %ymm14, 640(%r9)
  vmovdqu 3040(%r14), %ymm11
  vpmadd52luq %ymm28, %ymm19, %ymm17
  valignq $2, %ymm29, %ymm26, %ymm14
  vpmadd52huq %ymm28, %ymm19, %ymm16
  vpsllq $2, %ymm0, %ymm28
  vpaddq %ymm15, %ymm15, %ymm15
  vpmadd52luq %ymm2, %ymm10, %ymm4
  vpmadd52huq %ymm24, %ymm22, %ymm16
  valignq $3, %ymm29, %ymm26, %ymm22
  valignq $1, %ymm26, %ymm0, %ymm2
  valignq $1, %ymm5, %ymm1, %ymm10
  vpmadd52luq %ymm22, %ymm1, %ymm3
  vpaddq %ymm11, %ymm11, %ymm11
  vpmadd52huq %ymm6, %ymm19, %ymm13
  vpsllq $5, %ymm16, %ymm6
  vpsllq $5, %ymm13, %ymm13
  vmovdqu64 %ymm28, 672(%r9)
  vpmadd52luq %ymm30, %ymm1, %ymm25
  vpmadd52huq %ymm2, %ymm30, %ymm21
  vpaddq %ymm11, %ymm17, %ymm11
  vpxorq %xmm17, %xmm17, %xmm17
  vpaddq %ymm13, %ymm11, %ymm11
  valignq $3, %ymm16, %ymm20, %ymm13
  vpandq %ymm12, %ymm11, %ymm16
  vpmadd52luq %ymm10, %ymm30, %ymm3
  vmovdqu64 Lu_wide+36320(%rip), %ymm20
  vpmadd52huq %ymm29, %ymm29, %ymm21
  vpaddq %ymm31, %ymm31, %ymm28
  vpsllq $4, %ymm13, %ymm13
  vpaddq %ymm13, %ymm18, %ymm13
  vpandq %ymm8, %ymm13, %ymm18
  vpmadd52luq %ymm24, %ymm19, %ymm4
  vpsrlq $47, %ymm13, %ymm13
  valignq $2, %ymm5, %ymm1, %ymm19
  vpmadd52luq %ymm2, %ymm28, %ymm25
  vpaddq %ymm13, %ymm16, %ymm16
  vmovdqu Lu_wide+36384(%rip), %ymm13
  vpxorq %xmm24, %xmm24, %xmm24
  vpmadd52luq %ymm26, %ymm5, %ymm24
  vpmadd52huq %ymm30, %ymm1, %ymm17
  vpmadd52huq %ymm22, %ymm1, %ymm9
  vpmadd52luq %ymm29, %ymm29, %ymm24
  vpaddq %ymm15, %ymm4, %ymm1
  vpaddq %ymm6, %ymm1, %ymm1
  vpmadd52huq %ymm22, %ymm22, %ymm17
  vpmadd52huq %ymm14, %ymm28, %ymm9
  valignq $3, %ymm11, %ymm1, %ymm4
  vpsrlq $48, %ymm4, %ymm4
  vpmadd52huq %ymm7, %ymm5, %ymm17
  vpaddq %ymm4, %ymm18, %ymm18
  vpaddq %ymm18, %ymm18, %ymm4
  vpaddq %ymm14, %ymm14, %ymm6
  vpmadd52luq %ymm14, %ymm28, %ymm3
  valignq $3, %ymm18, %ymm16, %ymm15
  vpmadd52huq %ymm14, %ymm19, %ymm21
  vpmadd52luq %ymm14, %ymm19, %ymm24
  vpmadd52luq %ymm19, %ymm10, %ymm25
  vpmadd52luq %ymm19, %ymm2, %ymm3
  vpmadd52huq %ymm19, %ymm2, %ymm9
  vpmadd52luq %ymm22, %ymm22, %ymm25
  vpmadd52luq %ymm7, %ymm26, %ymm3
  vpandq %ymm27, %ymm1, %ymm1
  vpaddq %ymm3, %ymm3, %ymm3
  vpmadd52luq %ymm31, %ymm7, %ymm24
  vpmadd52huq %ymm26, %ymm5, %ymm21
  vpsllq $2, %ymm29, %ymm14
  vpmadd52huq %ymm7, %ymm26, %ymm9
  vpsrlq $47, %ymm11, %ymm11
  vpaddq %ymm11, %ymm1, %ymm31
  vpmadd52huq %ymm2, %ymm28, %ymm17
  vpmadd52luq %ymm2, %ymm30, %ymm24
  vpmadd52huq %ymm10, %ymm30, %ymm9
  vpaddq %ymm9, %ymm9, %ymm28
  vpmadd52huq %ymm5, %ymm5, %ymm28
  vpmadd52luq %ymm26, %ymm6, %ymm25
  valignq $3, %ymm16, %ymm31, %ymm30
  vpmadd52luq %ymm15, %ymm4, %ymm23
  vpmadd52luq %ymm7, %ymm5, %ymm25
  vmovdqu %ymm14, 608(%r9)
  vpmadd52luq %ymm22, %ymm10, %ymm24
  vpmadd52huq %ymm26, %ymm6, %ymm17
  vpmadd52huq %ymm19, %ymm10, %ymm17
  vmovdqa64 %ymm17, %ymm19
  vpaddq %ymm25, %ymm25, %ymm25{%k1}
  vpmadd52huq %ymm22, %ymm10, %ymm21
  vpmadd52luq %ymm5, %ymm5, %ymm3
  vmovdqu Lu_wide+36416(%rip), %ymm1
  vpermt2q %ymm28, %ymm20, %ymm19
  vmovdqu64 Lu_wide+36352(%rip), %ymm22
  vpaddq %ymm24, %ymm24, %ymm24
  vpxorq %xmm2, %xmm2, %xmm2
  valignq $3, %ymm30, %ymm4, %ymm5
  vpermt2q %ymm21, %ymm20, %ymm28
  vpxorq %xmm6, %xmm6, %xmm6
  vmovdqa64 %ymm25, %ymm7
  vpmadd52huq %ymm15, %ymm15, %ymm2
  vpxorq %xmm9, %xmm9, %xmm9
  vpxorq %xmm10, %xmm10, %xmm10
  vmovdqa64 %ymm3, %ymm11
  vpermt2q %ymm21, %ymm22, %ymm17
  vpmadd52luq %ymm15, %ymm15, %ymm9
  vpmadd52huq %ymm5, %ymm30, %ymm2
  vpsllvq %ymm13, %ymm19, %ymm13
  vpxorq %xmm19, %xmm19, %xmm19
  vpxorq %xmm21, %xmm21, %xmm21
  vpermt2q %ymm24, %ymm22, %ymm7
  vmovdqu Lu_wide+36448(%rip), %ymm14
  vpsllvq %ymm14, %ymm28, %ymm28
  vpermt2q %ymm24, %ymm20, %ymm11
  vpmadd52huq %ymm15, %ymm4, %ymm19
  vpmadd52luq %ymm5, %ymm30, %ymm9
  vpmadd52huq %ymm18, %ymm18, %ymm21
  vpmadd52luq %ymm5, %ymm16, %ymm23
  vpaddq %ymm13, %ymm7, %ymm7
  vpmadd52huq %ymm5, %ymm16, %ymm19
  vpmadd52luq %ymm18, %ymm18, %ymm10
  vpermt2q %ymm25, %ymm1, %ymm3
  vpxorq %xmm24, %xmm24, %xmm24
  vpmadd52huq %ymm16, %ymm30, %ymm21
  vpbroadcastq 664(%r9), %ymm25
  vpsllvq %ymm14, %ymm17, %ymm1
  vpaddq %ymm1, %ymm11, %ymm1
  vpaddq %ymm28, %ymm3, %ymm17
  valignq $3, %ymm1, %ymm17, %ymm3
  vpsrlq $48, %ymm3, %ymm3
  valignq $1, %ymm30, %ymm4, %ymm28
  valignq $2, %ymm30, %ymm4, %ymm11
  vmovdqu %ymm0, 3040(%r14)
  vpmadd52luq %ymm11, %ymm28, %ymm9
  vpandq %ymm8, %ymm7, %ymm0
  vpbroadcastq 688(%r9), %ymm8
  vpandq %ymm12, %ymm1, %ymm12
  vpaddq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm29, 2720(%r14)
  vpmadd52luq %ymm16, %ymm30, %ymm10
  vpbroadcastq 632(%r9), %ymm29
  vpmadd52luq %ymm8, %ymm0, %ymm6
  vpandq %ymm27, %ymm17, %ymm3
  vpmadd52huq %ymm8, %ymm0, %ymm24
  vpxorq %xmm17, %xmm17, %xmm17
  vpmadd52huq %ymm11, %ymm28, %ymm2
  vpmadd52huq %ymm15, %ymm28, %ymm21
  vpsrlq $47, %ymm1, %ymm1
  vpsrlq $47, %ymm7, %ymm7
  vmovdqu64 %ymm26, 2432(%r14)
  vpaddq %ymm7, %ymm12, %ymm26
  valignq $1, %ymm0, %ymm26, %ymm27
  vpxorq %xmm7, %xmm7, %xmm7
  vpmadd52luq %ymm15, %ymm28, %ymm10
  vpxorq %xmm12, %xmm12, %xmm12
  vpmadd52luq %ymm29, %ymm0, %ymm12
  valignq $2, %ymm16, %ymm31, %ymm13
  vpmadd52huq %ymm28, %ymm13, %ymm19
  vpxorq %xmm14, %xmm14, %xmm14
  vpmadd52luq %ymm25, %ymm0, %ymm7
  vpaddq %ymm1, %ymm3, %ymm1
  vpmadd52huq %ymm25, %ymm0, %ymm14
  vpmadd52luq %ymm13, %ymm4, %ymm9
  vpmadd52luq %ymm28, %ymm13, %ymm23
  vpmadd52huq %ymm13, %ymm4, %ymm2
  valignq $1, %ymm16, %ymm31, %ymm28
  vpbroadcastq 624(%r9), %ymm3
  vpbroadcastq 656(%r9), %ymm4
  vpmadd52luq %ymm3, %ymm27, %ymm12
  vpmadd52huq %ymm28, %ymm13, %ymm21
  vpmadd52luq %ymm11, %ymm28, %ymm23
  valignq $1, %ymm18, %ymm16, %ymm15
  vmovdqu64 %ymm31, 2464(%r14)
  vpmadd52luq %ymm28, %ymm13, %ymm10
  vpmadd52huq %ymm3, %ymm27, %ymm17
  vpaddq %ymm15, %ymm15, %ymm31
  vpmadd52luq %ymm28, %ymm31, %ymm9
  vpmadd52luq %ymm4, %ymm27, %ymm7
  vpmadd52huq %ymm28, %ymm31, %ymm2
  vpmadd52huq %ymm29, %ymm0, %ymm17
  vpbroadcastq 680(%r9), %ymm13
  vpmadd52luq %ymm13, %ymm27, %ymm6
  vpmadd52huq %ymm13, %ymm27, %ymm24
  vpmadd52huq %ymm11, %ymm28, %ymm19
  valignq $2, %ymm18, %ymm16, %ymm28
  vpmadd52luq %ymm28, %ymm31, %ymm23
  vmovdqu64 %ymm18, 2496(%r14)
  vpmadd52huq %ymm28, %ymm31, %ymm19
  vpmadd52huq %ymm15, %ymm5, %ymm21
  vpmadd52luq %ymm15, %ymm5, %ymm10
  vpbroadcastq 672(%r9), %ymm18
  vpaddq %ymm28, %ymm28, %ymm31
  vpbroadcastq 648(%r9), %ymm5
  vpmadd52luq %ymm16, %ymm31, %ymm9
  valignq $2, %ymm0, %ymm26, %ymm15
  vpmadd52huq %ymm16, %ymm31, %ymm2
  vpmadd52luq %ymm18, %ymm15, %ymm6
  vpaddq %ymm19, %ymm19, %ymm19
  vpmadd52huq %ymm5, %ymm15, %ymm14
  vpbroadcastq 616(%r9), %ymm31
  vpmadd52huq %ymm31, %ymm15, %ymm17
  vpmadd52huq %ymm30, %ymm30, %ymm19
  vpmadd52luq %ymm5, %ymm15, %ymm7
  vpmadd52luq %ymm28, %ymm11, %ymm10
  vpmadd52huq %ymm28, %ymm11, %ymm21
  valignq $3, %ymm0, %ymm26, %ymm28
  vpbroadcastq 608(%r9), %ymm11
  vpmadd52huq %ymm29, %ymm26, %ymm14
  vpmadd52luq %ymm31, %ymm15, %ymm12
  vpmadd52huq %ymm18, %ymm15, %ymm24
  vpmadd52huq %ymm11, %ymm28, %ymm17
  vpmadd52huq %ymm4, %ymm27, %ymm14
  vpmadd52luq %ymm11, %ymm28, %ymm12
  vpaddq %ymm12, %ymm12, %ymm12
  vpmadd52luq %ymm8, %ymm26, %ymm12
  vpaddq %ymm17, %ymm17, %ymm17
  vpmadd52luq %ymm4, %ymm26, %ymm6
  vpmadd52huq %ymm4, %ymm26, %ymm24
  vpaddq %ymm23, %ymm23, %ymm23
  vpmadd52luq %ymm30, %ymm30, %ymm23
  valignq $1, %ymm26, %ymm1, %ymm30
  vmovdqu64 %ymm16, 3008(%r14)
  vpaddq %ymm9, %ymm9, %ymm9{%k1}
  vpbroadcastq 640(%r9), %ymm16
  vpmadd52huq %ymm16, %ymm28, %ymm14
  vpaddq %ymm10, %ymm10, %ymm10
  vpmadd52luq %ymm16, %ymm28, %ymm7
  vpmadd52luq %ymm5, %ymm30, %ymm6
  vpmadd52luq %ymm13, %ymm30, %ymm12
  vpmadd52luq %ymm3, %ymm30, %ymm7
  vpmadd52huq %ymm5, %ymm30, %ymm24
  vmovdqu64 %ymm30, 2784(%r14)
  vpmadd52huq %ymm25, %ymm28, %ymm24
  vpmadd52huq %ymm13, %ymm30, %ymm17
  vpmadd52huq %ymm3, %ymm30, %ymm14
  vmovdqu %ymm1, 2976(%r14)
  valignq $3, %ymm26, %ymm1, %ymm30
  valignq $2, %ymm26, %ymm1, %ymm1
  vmovdqu %ymm1, 2816(%r14)
  vpmadd52huq %ymm11, %ymm30, %ymm14
  vpmadd52luq %ymm29, %ymm26, %ymm7
  vpmadd52luq %ymm16, %ymm1, %ymm6
  vpmadd52luq %ymm18, %ymm1, %ymm12
  vpmadd52huq %ymm29, %ymm30, %ymm24
  vpmadd52huq %ymm31, %ymm1, %ymm14
  vpaddq %ymm14, %ymm14, %ymm14
  vpmadd52luq %ymm29, %ymm30, %ymm6
  vmovdqa64 %ymm2, %ymm29
  vpmadd52huq %ymm8, %ymm26, %ymm17
  vpmadd52huq %ymm18, %ymm1, %ymm17
  vpmadd52huq %ymm16, %ymm1, %ymm24
  vmovdqa64 %ymm23, %ymm16
  vpermt2q %ymm19, %ymm20, %ymm29
  vmovdqu64 Lu_wide+36384(%rip), %ymm18
  vpsllvq %ymm18, %ymm29, %ymm18
  vmovdqu64 Lu_wide+36448(%rip), %ymm29
  vpmadd52huq %ymm25, %ymm30, %ymm17
  vpmadd52luq %ymm31, %ymm1, %ymm7
  vpermt2q %ymm21, %ymm20, %ymm19
  vpsllvq %ymm29, %ymm19, %ymm1
  vmovdqu64 Lu_wide+36416(%rip), %ymm19
  vpermt2q %ymm10, %ymm20, %ymm16
  vmovdqa64 %ymm9, %ymm20
  vpermt2q %ymm9, %ymm19, %ymm23
  vpaddq %ymm1, %ymm23, %ymm1
  vpaddq %ymm0, %ymm0, %ymm19
  valignq $1, %ymm30, %ymm19, %ymm23
  vmovdqu %ymm0, 2912(%r14)
  vpmadd52luq %ymm25, %ymm30, %ymm12
  vpermt2q %ymm21, %ymm22, %ymm2
  vpermt2q %ymm10, %ymm22, %ymm20
  vpbroadcastq 496(%r9), %ymm21
  vpsllvq %ymm29, %ymm2, %ymm2
  vpaddq %ymm18, %ymm20, %ymm9
  vpmadd52huq %ymm3, %ymm23, %ymm24
  vpxorq %xmm18, %xmm18, %xmm18
  vpaddq %ymm2, %ymm16, %ymm2
  vpxorq %xmm16, %xmm16, %xmm16
  vpmadd52luq %ymm25, %ymm28, %ymm6
  vpxorq %xmm20, %xmm20, %xmm20
  vpbroadcastq 440(%r9), %ymm22
  vpmadd52huq %ymm22, %ymm0, %ymm16
  vpmadd52luq %ymm3, %ymm23, %ymm6
  vpxorq %xmm25, %xmm25, %xmm25
  vpbroadcastq 472(%r9), %ymm29
  vpxorq %xmm3, %xmm3, %xmm3
  vpmadd52luq %ymm21, %ymm0, %ymm3
  vpxorq %xmm10, %xmm10, %xmm10
  vpmadd52luq %ymm29, %ymm0, %ymm10
  vpmadd52huq %ymm21, %ymm0, %ymm25
  vpmadd52luq %ymm11, %ymm30, %ymm7
  vpmadd52huq %ymm29, %ymm0, %ymm20
  vpaddq %ymm7, %ymm7, %ymm7
  vpmadd52luq %ymm22, %ymm0, %ymm18
  vpbroadcastq 432(%r9), %ymm0
  vpmadd52luq %ymm0, %ymm27, %ymm18
  vpmadd52luq %ymm4, %ymm23, %ymm12
  vpmadd52huq %ymm4, %ymm23, %ymm17
  vmovdqu %ymm1, 3072(%r14)
  valignq $3, %ymm30, %ymm19, %ymm1
  valignq $2, %ymm30, %ymm19, %ymm19
  vpmadd52huq %ymm29, %ymm28, %ymm25
  vpmadd52huq %ymm11, %ymm1, %ymm24
  vmovdqu %ymm9, 2688(%r14)
  vpmadd52luq %ymm29, %ymm28, %ymm3
  vpmadd52luq %ymm31, %ymm19, %ymm6
  vpmadd52huq %ymm31, %ymm19, %ymm24
  vpmadd52huq %ymm5, %ymm19, %ymm17
  vpbroadcastq 488(%r9), %ymm31
  vpbroadcastq 456(%r9), %ymm4
  vpmadd52huq %ymm0, %ymm27, %ymm16
  vpmadd52huq %ymm31, %ymm27, %ymm25
  vpmadd52luq %ymm8, %ymm23, %ymm7
  vpmadd52huq %ymm4, %ymm15, %ymm20
  vpbroadcastq 424(%r9), %ymm9
  vpmadd52luq %ymm9, %ymm19, %ymm3
  vpmadd52huq %ymm9, %ymm15, %ymm16
  vpmadd52huq %ymm8, %ymm23, %ymm14
  vpmadd52luq %ymm22, %ymm26, %ymm10
  vpbroadcastq 416(%r9), %ymm8
  vpmadd52huq %ymm22, %ymm26, %ymm20
  vpmadd52luq %ymm5, %ymm19, %ymm12
  vpmadd52huq %ymm8, %ymm28, %ymm16
  vpaddq %ymm16, %ymm16, %ymm16
  vpmadd52huq %ymm13, %ymm19, %ymm14
  vpmadd52luq %ymm11, %ymm1, %ymm6
  vmovdqu 2784(%r14), %ymm5
  vpmadd52huq %ymm4, %ymm5, %ymm25
  vpbroadcastq 464(%r9), %ymm11
  vpmadd52huq %ymm11, %ymm27, %ymm20
  vpmadd52luq %ymm4, %ymm15, %ymm10
  vpmadd52huq %ymm21, %ymm26, %ymm16
  vpmadd52luq %ymm13, %ymm19, %ymm7
  vpmadd52luq %ymm31, %ymm27, %ymm3
  vpmadd52luq %ymm11, %ymm27, %ymm10
  vpmadd52luq %ymm9, %ymm15, %ymm18
  vpbroadcastq 448(%r9), %ymm27
  vpmadd52huq %ymm11, %ymm26, %ymm25
  vpmadd52luq %ymm11, %ymm26, %ymm3
  vpmadd52huq %ymm31, %ymm5, %ymm16
  vpmadd52huq %ymm8, %ymm30, %ymm20
  vpmadd52luq %ymm0, %ymm5, %ymm10
  vpmadd52luq %ymm5, %ymm4, %ymm3
  vpmadd52huq %ymm27, %ymm28, %ymm20
  vpmadd52luq %ymm27, %ymm28, %ymm10
  vpmadd52luq %ymm8, %ymm28, %ymm18
  vpmadd52huq %ymm0, %ymm5, %ymm20
  vpmadd52luq %ymm22, %ymm30, %ymm3
  vmovdqu64 2816(%r14), %ymm28
  vpaddq %ymm18, %ymm18, %ymm18
  vpmadd52luq %ymm0, %ymm23, %ymm3
  vpbroadcastq 480(%r9), %ymm13
  vpmadd52huq %ymm13, %ymm28, %ymm16
  vpmadd52luq %ymm29, %ymm30, %ymm18
  vpmadd52luq %ymm31, %ymm5, %ymm18
  vpmadd52luq %ymm21, %ymm26, %ymm18
  vpmadd52luq %ymm11, %ymm23, %ymm18
  vpmadd52luq %ymm8, %ymm30, %ymm10
  vpbroadcastq 640(%r9), %ymm5
  vpmadd52huq %ymm4, %ymm19, %ymm16
  vpmadd52luq %ymm9, %ymm28, %ymm10
  vpmadd52huq %ymm9, %ymm28, %ymm20
  vpaddq %ymm10, %ymm10, %ymm10
  vpmadd52huq %ymm22, %ymm30, %ymm25
  vpmadd52huq %ymm5, %ymm1, %ymm17
  vpaddq %ymm20, %ymm20, %ymm20
  vpmadd52luq %ymm21, %ymm23, %ymm10
  vpmadd52luq %ymm5, %ymm1, %ymm12
  vpmadd52huq %ymm31, %ymm19, %ymm20
  vpsllq $5, %ymm17, %ymm5
  vpmadd52huq %ymm0, %ymm23, %ymm25
  vpmadd52huq %ymm27, %ymm28, %ymm25
  vpsllq $5, %ymm24, %ymm0
  vmovdqu64 Lu_wide+36480(%rip), %ymm22
  vpaddq %ymm0, %ymm12, %ymm0
  vpbroadcastq 672(%r9), %ymm24
  vpmadd52luq %ymm28, %ymm27, %ymm3
  vpmadd52huq %ymm11, %ymm23, %ymm16
  vpmadd52huq %ymm24, %ymm1, %ymm14
  vpmadd52luq %ymm24, %ymm1, %ymm7
  valignq $3, %ymm17, %ymm14, %ymm11
  vpaddq %ymm5, %ymm7, %ymm5
  vpmadd52huq %ymm8, %ymm1, %ymm25
  vpsllq $4, %ymm11, %ymm7
  valignq $3, %ymm0, %ymm5, %ymm11
  vpmadd52luq %ymm13, %ymm15, %ymm3
  vpmadd52luq %ymm13, %ymm1, %ymm10
  vpmadd52huq %ymm13, %ymm15, %ymm25
  vpmadd52luq %ymm27, %ymm1, %ymm18
  vpandq %ymm22, %ymm0, %ymm12
  vmovdqu Lu_wide+36544(%rip), %ymm14
  vmovdqu 2560(%r14), %ymm15
  vpxorq %xmm17, %xmm17, %xmm17
  vpaddq %ymm14, %ymm15, %ymm15
  vmovdqu64 2880(%r14), %ymm24
  vpmadd52huq %ymm21, %ymm23, %ymm20
  vpbroadcastq Lu_constants+464(%rip), %ymm21
  vpxorq %xmm23, %xmm23, %xmm23
  vpmadd52luq %ymm13, %ymm28, %ymm18
  vpaddq %ymm21, %ymm24, %ymm24
  vpsrlq $47, %ymm0, %ymm28
  vpmadd52luq %ymm8, %ymm1, %ymm3
  vpmadd52huq %ymm9, %ymm19, %ymm25
  vpbroadcastq Lu_constants+312(%rip), %ymm8
  vpmadd52huq %ymm27, %ymm1, %ymm16
  vpsubq 2720(%r14), %ymm24, %ymm24
  vpmadd52huq %ymm29, %ymm30, %ymm16
  vpmadd52huq %ymm13, %ymm1, %ymm20
  vpaddq 2528(%r14), %ymm8, %ymm1
  vpsubq 2432(%r14), %ymm15, %ymm27
  vpmadd52luq %ymm24, %ymm24, %ymm17
  valignq $3, %ymm24, %ymm27, %ymm29
  vpaddq %ymm24, %ymm24, %ymm30
  vpbroadcastq Lu_constants+288(%rip), %ymm9
  vpandq %ymm9, %ymm5, %ymm13
  vpxorq %xmm15, %xmm15, %xmm15
  vpmadd52huq %ymm29, %ymm30, %ymm15
  vpmadd52luq %ymm4, %ymm19, %ymm18
  vpsubq 3040(%r14), %ymm1, %ymm1
  vpmadd52huq %ymm29, %ymm29, %ymm23
  vpmadd52luq %ymm31, %ymm19, %ymm10
  vpxorq %xmm19, %xmm19, %xmm19
  valignq $3, %ymm16, %ymm20, %ymm4
  vpaddq %ymm28, %ymm13, %ymm13
  vpbroadcastq Lu_constants+384(%rip), %ymm20
  vmovdqu64 %ymm26, 2528(%r14)
  vpaddq %ymm7, %ymm6, %ymm6
  vpaddq %ymm8, %ymm13, %ymm7
  vpandq %ymm20, %ymm6, %ymm8
  vpsrlq $48, %ymm11, %ymm11
  vpsllq $5, %ymm16, %ymm16
  vpsllq $5, %ymm25, %ymm20
  vpsrlq $47, %ymm6, %ymm25
  vpaddq %ymm25, %ymm12, %ymm12
  vpaddq %ymm14, %ymm12, %ymm25
  valignq $3, %ymm27, %ymm1, %ymm26
  valignq $2, %ymm27, %ymm1, %ymm28
  vmovdqu64 2464(%r14), %ymm31
  vpaddq %ymm20, %ymm18, %ymm18
  vpxorq %xmm20, %xmm20, %xmm20
  vmovdqu %ymm13, 3040(%r14)
  vpsrlq $47, %ymm18, %ymm13
  vpsubq %ymm31, %ymm7, %ymm7
  vmovdqu %ymm7, 768(%r9)
  vpaddq %ymm16, %ymm10, %ymm7
  valignq $3, %ymm26, %ymm30, %ymm16
  vmovdqu 3008(%r14), %ymm10
  vpaddq %ymm11, %ymm8, %ymm8
  vmovdqu %ymm12, 2720(%r14)
  vpsllq $4, %ymm4, %ymm4
  vmovdqu 2496(%r14), %ymm11
  valignq $3, %ymm18, %ymm7, %ymm12
  vpbroadcastq Lu_constants+976(%rip), %ymm31
  vpmadd52huq %ymm16, %ymm27, %ymm15
  vmovdqu %ymm8, 2880(%r14)
  vpsubq %ymm10, %ymm25, %ymm10
  vpbroadcastq Lu_constants+968(%rip), %ymm25
  vpsubq %ymm5, %ymm31, %ymm5
  vpsubq %ymm7, %ymm5, %ymm5
  vpaddq %ymm21, %ymm8, %ymm8
  vpmadd52luq %ymm16, %ymm26, %ymm19
  vpsubq %ymm11, %ymm8, %ymm8
  vmovdqu %ymm8, 704(%r9)
  vpsubq %ymm6, %ymm25, %ymm6
  vpmadd52huq %ymm28, %ymm30, %ymm23
  vpmadd52luq %ymm27, %ymm26, %ymm17
  vmovdqu %ymm10, 736(%r9)
  valignq $1, %ymm26, %ymm30, %ymm25
  vpmadd52luq %ymm16, %ymm27, %ymm20
  vmovdqu Lu_wide+36608(%rip), %ymm8
  vpmadd52huq %ymm16, %ymm26, %ymm23
  vpaddq %ymm18, %ymm18, %ymm10
  vpaddq %ymm7, %ymm7, %ymm31
  vpsubq %ymm0, %ymm8, %ymm0
  vpsubq %ymm18, %ymm0, %ymm0
  valignq $2, %ymm26, %ymm30, %ymm8
  vpaddq %ymm4, %ymm3, %ymm3
  vpsubq %ymm3, %ymm6, %ymm4
  valignq $1, %ymm27, %ymm1, %ymm1
  vpandq %ymm22, %ymm18, %ymm6
  vmovdqu64 %ymm26, 2432(%r14)
  vpxorq %xmm18, %xmm18, %xmm18
  vpmadd52huq %ymm24, %ymm24, %ymm18
  vpmadd52luq %ymm29, %ymm30, %ymm20
  vpmadd52huq %ymm25, %ymm28, %ymm15
  vpmadd52huq %ymm27, %ymm26, %ymm18
  vpmadd52huq %ymm8, %ymm25, %ymm23
  vpsubq %ymm10, %ymm0, %ymm0
  vpandq %ymm9, %ymm7, %ymm7
  vpmadd52huq %ymm8, %ymm1, %ymm15
  vpmadd52luq %ymm29, %ymm29, %ymm19
  vpaddq %ymm13, %ymm7, %ymm7
  vpsubq %ymm31, %ymm5, %ymm5
  vpaddq 3072(%r14), %ymm5, %ymm26
  vpandq %ymm9, %ymm26, %ymm5
  vpmadd52luq %ymm25, %ymm28, %ymm20
  vpaddq %ymm0, %ymm2, %ymm0
  vpsrlq $47, %ymm0, %ymm2
  vpaddq %ymm2, %ymm5, %ymm31
  vpbroadcastq Lu_constants+384(%rip), %ymm2
  vpaddq %ymm3, %ymm3, %ymm5
  vpsubq %ymm5, %ymm4, %ymm4
  vpaddq 2688(%r14), %ymm4, %ymm4
  valignq $3, %ymm0, %ymm26, %ymm5
  vpsrlq $47, %ymm4, %ymm9
  vpandq %ymm22, %ymm0, %ymm0
  valignq $2, %ymm24, %ymm27, %ymm22
  vpsrlq $47, %ymm3, %ymm10
  vpaddq %ymm9, %ymm0, %ymm26
  vpsrlq $48, %ymm5, %ymm0
  vpsrlq $48, %ymm12, %ymm5
  valignq $1, %ymm24, %ymm27, %ymm24
  vpaddq %ymm7, %ymm31, %ymm7
  vpaddq %ymm24, %ymm24, %ymm9
  vpmadd52huq %ymm22, %ymm9, %ymm15
  vpmadd52luq %ymm8, %ymm25, %ymm19
  vpandq %ymm2, %ymm3, %ymm3
  vmovdqu %ymm7, 192(%r9)
  vpandq %ymm2, %ymm4, %ymm2
  vpmadd52huq %ymm1, %ymm28, %ymm18
  vpaddq %ymm5, %ymm3, %ymm3
  vpaddq %ymm0, %ymm2, %ymm0
  vpaddq %ymm21, %ymm0, %ymm2
  vpaddq %ymm15, %ymm15, %ymm21
  vpaddq 2848(%r14), %ymm31, %ymm4
  vpmadd52huq %ymm29, %ymm25, %ymm18
  vpaddq %ymm22, %ymm22, %ymm5
  vpmadd52luq %ymm24, %ymm16, %ymm17
  vpmadd52luq %ymm8, %ymm1, %ymm20
  vpaddq 2624(%r14), %ymm0, %ymm7
  vmovdqu 2432(%r14), %ymm12
  vpmadd52luq %ymm1, %ymm28, %ymm17
  vpaddq 2592(%r14), %ymm26, %ymm13
  vmovdqu %ymm4, 864(%r9)
  vpsubq %ymm11, %ymm2, %ymm4
  vpxorq %xmm11, %xmm11, %xmm11
  vpmadd52luq %ymm29, %ymm25, %ymm17
  vpbroadcastq 784(%r9), %ymm25
  vpmadd52huq %ymm1, %ymm9, %ymm23
  vpxorq %xmm29, %xmm29, %xmm29
  vpmadd52huq %ymm24, %ymm16, %ymm18
  vpxorq %xmm16, %xmm16, %xmm16
  vpmadd52luq %ymm25, %ymm0, %ymm11
  vpaddq %ymm10, %ymm6, %ymm6
  vpmadd52huq %ymm27, %ymm5, %ymm23
  vpmadd52luq %ymm27, %ymm5, %ymm19
  vpxorq %xmm24, %xmm24, %xmm24
  vpxorq %xmm27, %xmm27, %xmm27
  vpmadd52luq %ymm22, %ymm8, %ymm17
  vpaddq Lu_constants+312(%rip){1to4}, %ymm31, %ymm5
  vmovdqu %ymm5, 2624(%r14)
  vpaddq %ymm6, %ymm26, %ymm6
  vpaddq %ymm0, %ymm0, %ymm10
  vpmadd52huq %ymm22, %ymm8, %ymm18
  vpsubq 2464(%r14), %ymm5, %ymm5
  vpmadd52huq %ymm25, %ymm0, %ymm29
  vpmadd52huq %ymm12, %ymm12, %ymm21
  vmovdqu %ymm13, 832(%r9)
  valignq $3, %ymm26, %ymm31, %ymm8
  vpaddq %ymm14, %ymm26, %ymm13
  vpaddq %ymm3, %ymm0, %ymm3
  vmovdqu %ymm6, 160(%r9)
  vpbroadcastq 760(%r9), %ymm6
  vpxorq %xmm14, %xmm14, %xmm14
  vpmadd52luq %ymm28, %ymm30, %ymm19
  vmovdqu %ymm3, 128(%r9)
  vmovdqu %ymm7, 800(%r9)
  vpxorq %xmm28, %xmm28, %xmm28
  vpmadd52luq %ymm22, %ymm9, %ymm20
  vpaddq %ymm20, %ymm20, %ymm20
  vpxorq %xmm22, %xmm22, %xmm22
  valignq $1, %ymm8, %ymm10, %ymm30
  vpbroadcastq 728(%r9), %ymm3
  vpmadd52huq %ymm3, %ymm0, %ymm24
  vpxorq %xmm7, %xmm7, %xmm7
  vpmadd52luq %ymm1, %ymm9, %ymm19
  vpmadd52luq %ymm12, %ymm12, %ymm20
  vmovdqu %ymm4, 2592(%r14)
  vpbroadcastq 720(%r9), %ymm1
  vpxorq %xmm4, %xmm4, %xmm4
  vpsubq 3008(%r14), %ymm13, %ymm9
  vmovdqu %ymm2, 3008(%r14)
  vmovdqu %ymm13, 2432(%r14)
  vmovdqu %ymm9, 2496(%r14)
  vpbroadcastq 752(%r9), %ymm2
  vpmadd52huq %ymm2, %ymm30, %ymm22
  vpmadd52huq %ymm25, %ymm30, %ymm7
  vpmadd52luq %ymm3, %ymm0, %ymm28
  vpmadd52huq %ymm1, %ymm30, %ymm16
  valignq $1, %ymm0, %ymm26, %ymm9
  vpmadd52luq %ymm1, %ymm30, %ymm27
  vpmadd52luq %ymm6, %ymm0, %ymm14
  valignq $2, %ymm8, %ymm10, %ymm12
  vmovdqu %ymm5, 2464(%r14)
  vpbroadcastq 768(%r9), %ymm5
  vpxorq %xmm13, %xmm13, %xmm13
  vpmadd52luq %ymm25, %ymm30, %ymm13
  vpmadd52huq %ymm1, %ymm9, %ymm24
  vpmadd52luq %ymm2, %ymm30, %ymm4
  vpbroadcastq 744(%r9), %ymm30
  vpbroadcastq 712(%r9), %ymm15
  vpmadd52luq %ymm1, %ymm9, %ymm28
  valignq $3, %ymm8, %ymm10, %ymm1
  vpmadd52huq %ymm5, %ymm1, %ymm7
  vpmadd52huq %ymm15, %ymm12, %ymm16
  vmovdqu %ymm8, 2848(%r14)
  vpmadd52luq %ymm15, %ymm12, %ymm27
  vpaddq %ymm19, %ymm19, %ymm19{%k1}
  vpmadd52luq %ymm2, %ymm9, %ymm14
  vpbroadcastq 776(%r9), %ymm8
  vpmadd52huq %ymm8, %ymm12, %ymm7
  vpmadd52huq %ymm8, %ymm9, %ymm29
  vpxorq %xmm10, %xmm10, %xmm10
  vpmadd52huq %ymm6, %ymm0, %ymm10
  vmovdqu %ymm7, 2688(%r14)
  vpmadd52luq %ymm8, %ymm9, %ymm11
  vpmadd52luq %ymm30, %ymm12, %ymm4
  vpmadd52luq %ymm8, %ymm12, %ymm13
  vpmadd52huq %ymm2, %ymm9, %ymm10
  vpmadd52huq %ymm30, %ymm12, %ymm22
  valignq $2, %ymm0, %ymm26, %ymm7
  vpbroadcastq 736(%r9), %ymm9
  vpmadd52huq %ymm30, %ymm7, %ymm10
  vpmadd52huq %ymm5, %ymm7, %ymm29
  vpmadd52luq %ymm5, %ymm7, %ymm11
  vpmadd52luq %ymm30, %ymm7, %ymm14
  vpbroadcastq 704(%r9), %ymm12
  vpmadd52huq %ymm9, %ymm1, %ymm22
  vpmadd52luq %ymm12, %ymm1, %ymm27
  vpmadd52huq %ymm12, %ymm1, %ymm16
  vpmadd52huq %ymm15, %ymm7, %ymm24
  vpmadd52luq %ymm9, %ymm1, %ymm4
  vpmadd52luq %ymm5, %ymm1, %ymm13
  vpmadd52luq %ymm15, %ymm7, %ymm28
  vmovdqu Lu_wide+36352(%rip), %ymm1
  valignq $3, %ymm0, %ymm26, %ymm0
  vpmadd52luq %ymm6, %ymm0, %ymm11
  vmovdqa64 %ymm23, %ymm7
  vpmadd52huq %ymm12, %ymm0, %ymm24
  vpmadd52huq %ymm6, %ymm0, %ymm29
  vpmadd52luq %ymm9, %ymm0, %ymm14
  vpmadd52huq %ymm9, %ymm0, %ymm10
  vpmadd52luq %ymm12, %ymm0, %ymm28
  vpermt2q %ymm18, %ymm1, %ymm23
  vpmadd52luq %ymm2, %ymm26, %ymm27
  vmovdqu Lu_wide+36320(%rip), %ymm0
  vpmadd52luq %ymm3, %ymm26, %ymm14
  vpermt2q %ymm21, %ymm0, %ymm7
  vpermt2q %ymm18, %ymm0, %ymm21
  vmovdqa64 %ymm20, %ymm18
  vpaddq %ymm17, %ymm17, %ymm17
  vpermt2q %ymm17, %ymm0, %ymm18
  vpmadd52huq %ymm25, %ymm26, %ymm22
  vpmadd52huq %ymm2, %ymm26, %ymm16
  vmovdqa64 %ymm19, %ymm0
  vmovdqu Lu_wide+36416(%rip), %ymm2
  vpmadd52huq %ymm3, %ymm26, %ymm10
  vpermt2q %ymm19, %ymm2, %ymm20
  vpmadd52luq %ymm25, %ymm26, %ymm4
  vmovdqu Lu_wide+36448(%rip), %ymm2
  vpsllvq %ymm2, %ymm21, %ymm19
  vpaddq %ymm19, %ymm20, %ymm19
  valignq $1, %ymm26, %ymm31, %ymm20
  vpmadd52luq %ymm30, %ymm20, %ymm11
  vpbroadcastq Lu_constants+328(%rip), %ymm21
  vpsubq 2752(%r14), %ymm21, %ymm21
  vpsubq 2976(%r14), %ymm21, %ymm21
  vpermt2q %ymm17, %ymm1, %ymm0
  vpmadd52luq %ymm8, %ymm20, %ymm4
  vpsllvq %ymm2, %ymm23, %ymm1
  vmovdqu64 2848(%r14), %ymm17
  vpmadd52luq %ymm12, %ymm17, %ymm14
  vpsllvq Lu_wide+36384(%rip), %ymm7, %ymm2
  vpaddq %ymm1, %ymm18, %ymm1
  vmovdqu Lu_wide+36576(%rip), %ymm7
  vpsubq 2944(%r14), %ymm7, %ymm7
  vmovdqu %ymm13, 2944(%r14)
  vpaddq %ymm21, %ymm19, %ymm18
  vpaddq %ymm2, %ymm0, %ymm0
  vpbroadcastq Lu_constants+384(%rip), %ymm2
  valignq $2, %ymm26, %ymm31, %ymm19
  vpmadd52luq %ymm15, %ymm19, %ymm14
  vpbroadcastq 720(%r9), %ymm21
  vpmadd52huq %ymm15, %ymm19, %ymm10
  vpmadd52huq %ymm21, %ymm20, %ymm10
  vpbroadcastq Lu_constants+288(%rip), %ymm13
  vpandq %ymm13, %ymm18, %ymm13
  vpbroadcastq Lu_constants+456(%rip), %ymm15
  vpmadd52luq %ymm21, %ymm20, %ymm14
  vpmadd52huq %ymm9, %ymm19, %ymm16
  vmovdqu64 Lu_wide+36480(%rip), %ymm21
  vpxorq %xmm23, %xmm23, %xmm23
  vpmadd52huq %ymm30, %ymm20, %ymm29
  vpmadd52huq %ymm8, %ymm20, %ymm22
  vmovdqu64 2880(%r14), %ymm20
  vpsubq 2528(%r14), %ymm7, %ymm7
  vpaddq %ymm7, %ymm1, %ymm1
  vpsubq 2656(%r14), %ymm15, %ymm7
  vpsrlq $47, %ymm1, %ymm8
  vpaddq %ymm8, %ymm13, %ymm8
  vpmadd52luq %ymm6, %ymm17, %ymm4
  vpaddq %ymm14, %ymm14, %ymm13
  vpmadd52luq %ymm5, %ymm19, %ymm4
  vpmadd52huq %ymm5, %ymm19, %ymm22
  vpandq %ymm21, %ymm1, %ymm5
  vpbroadcastq 848(%r9), %ymm21
  vmovdqu64 %ymm24, 2656(%r14)
  vpmadd52huq %ymm3, %ymm17, %ymm29
  vpaddq %ymm16, %ymm29, %ymm14
  vpmadd52luq %ymm9, %ymm19, %ymm27
  vpsllq $5, %ymm14, %ymm9
  vpxorq %xmm16, %xmm16, %xmm16
  vmovdqu 3040(%r14), %ymm14
  vpsubq 2912(%r14), %ymm7, %ymm7
  vpmadd52huq %ymm12, %ymm17, %ymm10
  valignq $3, %ymm1, %ymm18, %ymm1
  vpaddq %ymm10, %ymm10, %ymm10
  vpaddq %ymm7, %ymm0, %ymm0
  vpsrlq $47, %ymm0, %ymm7
  vpaddq %ymm7, %ymm5, %ymm5
  vpbroadcastq 880(%r9), %ymm18
  vpxorq %xmm19, %xmm19, %xmm19
  vmovdqu64 2720(%r14), %ymm24
  valignq $1, %ymm20, %ymm24, %ymm25
  vpandq %ymm2, %ymm0, %ymm0
  vpxorq %xmm26, %xmm26, %xmm26
  valignq $3, %ymm24, %ymm14, %ymm29
  vpsrlq $48, %ymm1, %ymm1
  vpaddq %ymm20, %ymm20, %ymm30
  valignq $1, %ymm29, %ymm30, %ymm31
  vpaddq %ymm1, %ymm0, %ymm0
  vpbroadcastq 872(%r9), %ymm1
  vpmadd52luq %ymm18, %ymm20, %ymm23
  vpxorq %xmm2, %xmm2, %xmm2
  vmovdqu %ymm0, 320(%r9)
  vpmadd52huq %ymm21, %ymm25, %ymm26
  vpmadd52huq %ymm6, %ymm17, %ymm22
  vpmadd52luq %ymm17, %ymm3, %ymm11
  vpxorq %xmm17, %xmm17, %xmm17
  vmovdqu %ymm8, 384(%r9)
  vpmadd52huq %ymm18, %ymm20, %ymm16
  vpmadd52luq %ymm1, %ymm25, %ymm23
  vpbroadcastq 856(%r9), %ymm0
  vpxorq %xmm3, %xmm3, %xmm3
  vpmadd52luq %ymm0, %ymm20, %ymm3
  vpxorq %xmm6, %xmm6, %xmm6
  vpxorq %xmm7, %xmm7, %xmm7
  vpbroadcastq 808(%r9), %ymm8
  vpbroadcastq 816(%r9), %ymm12
  vpmadd52huq %ymm12, %ymm31, %ymm19
  vpmadd52luq %ymm12, %ymm31, %ymm6
  vmovdqu %ymm5, 352(%r9)
  vpmadd52luq %ymm12, %ymm25, %ymm17
  vpmadd52luq %ymm18, %ymm31, %ymm7
  vpmadd52huq %ymm12, %ymm25, %ymm2
  vpxorq %xmm5, %xmm5, %xmm5
  vpmadd52luq %ymm21, %ymm31, %ymm5
  vpxorq %xmm12, %xmm12, %xmm12
  vpbroadcastq 824(%r9), %ymm14
  vpmadd52huq %ymm14, %ymm20, %ymm2
  vpmadd52luq %ymm14, %ymm20, %ymm17
  vpaddq 2688(%r14), %ymm10, %ymm10
  vpmadd52huq %ymm0, %ymm20, %ymm26
  vpmadd52huq %ymm1, %ymm25, %ymm16
  vpxorq %xmm14, %xmm14, %xmm14
  vpaddq %ymm27, %ymm11, %ymm11
  vpmadd52huq %ymm18, %ymm31, %ymm12
  vpmadd52huq %ymm21, %ymm31, %ymm14
  valignq $2, %ymm29, %ymm30, %ymm27
  vpmadd52huq %ymm8, %ymm27, %ymm19
  vpmadd52luq %ymm21, %ymm25, %ymm3
  vpbroadcastq 840(%r9), %ymm25
  valignq $2, %ymm20, %ymm24, %ymm31
  vpmadd52huq %ymm25, %ymm27, %ymm14
  vpmadd52luq %ymm1, %ymm27, %ymm7
  vpbroadcastq 864(%r9), %ymm15
  vpmadd52luq %ymm8, %ymm27, %ymm6
  vpmadd52huq %ymm1, %ymm27, %ymm12
  vpaddq 2944(%r14), %ymm13, %ymm1
  vpmadd52luq %ymm18, %ymm24, %ymm5
  vpbroadcastq 800(%r9), %ymm13
  vpmadd52huq %ymm8, %ymm31, %ymm2
  vpmadd52luq %ymm25, %ymm31, %ymm3
  vpaddq %ymm28, %ymm28, %ymm28
  vpmadd52luq %ymm8, %ymm31, %ymm17
  vpaddq %ymm28, %ymm4, %ymm4
  valignq $3, %ymm20, %ymm24, %ymm20
  vpmadd52luq %ymm15, %ymm31, %ymm23
  vpmadd52luq %ymm13, %ymm29, %ymm3
  vmovdqu64 2656(%r14), %ymm28
  vpaddq %ymm9, %ymm4, %ymm4
  vpaddq %ymm28, %ymm28, %ymm9
  vpaddq %ymm9, %ymm22, %ymm9
  vpsllq $5, %ymm9, %ymm22
  vpmadd52huq %ymm25, %ymm31, %ymm26
  vpaddq %ymm22, %ymm1, %ymm1
  valignq $3, %ymm9, %ymm10, %ymm9
  vpsllq $4, %ymm9, %ymm9
  vpaddq %ymm9, %ymm11, %ymm9
  vpmadd52luq %ymm25, %ymm27, %ymm5
  vpbroadcastq Lu_constants+984(%rip), %ymm10
  vmovdqu %ymm1, 672(%r9)
  vpmadd52luq %ymm0, %ymm20, %ymm23
  vpmadd52huq %ymm0, %ymm20, %ymm16
  vpmadd52huq %ymm15, %ymm31, %ymm16
  vpbroadcastq 832(%r9), %ymm22
  vpmadd52huq %ymm21, %ymm24, %ymm19
  vpmadd52luq %ymm22, %ymm20, %ymm3
  vmovdqu Lu_wide+36640(%rip), %ymm11
  valignq $3, %ymm29, %ymm30, %ymm27
  vpmadd52huq %ymm13, %ymm27, %ymm19
  vpmadd52huq %ymm15, %ymm27, %ymm12
  vpmadd52luq %ymm15, %ymm27, %ymm7
  vpmadd52luq %ymm22, %ymm27, %ymm5
  vpmadd52huq %ymm22, %ymm27, %ymm14
  vpmadd52luq %ymm13, %ymm27, %ymm6
  vpbroadcastq Lu_constants+992(%rip), %ymm27
  vpsubq %ymm9, %ymm27, %ymm27
  vmovdqu64 3040(%r14), %ymm28
  vpbroadcastq 824(%r9), %ymm30
  vpmadd52huq %ymm30, %ymm24, %ymm26
  vmovdqu %ymm4, 640(%r9)
  vpsubq %ymm1, %ymm10, %ymm1
  vpmadd52huq %ymm13, %ymm29, %ymm26
  vpmadd52huq %ymm13, %ymm20, %ymm2
  vpmadd52luq %ymm30, %ymm24, %ymm3
  vpbroadcastq 816(%r9), %ymm31
  valignq $2, %ymm24, %ymm28, %ymm10
  vpmadd52huq %ymm22, %ymm10, %ymm19
  vpmadd52luq %ymm15, %ymm10, %ymm5
  vpmadd52luq %ymm21, %ymm24, %ymm6
  vpmadd52huq %ymm22, %ymm20, %ymm26
  vpmadd52huq %ymm15, %ymm10, %ymm14
  vpbroadcastq 872(%r9), %ymm21
  vpmadd52luq %ymm0, %ymm29, %ymm5
  vpmadd52luq %ymm13, %ymm20, %ymm17
  vpmadd52huq %ymm18, %ymm24, %ymm14
  vpaddq %ymm17, %ymm17, %ymm13
  vpmadd52luq %ymm30, %ymm29, %ymm23
  valignq $1, %ymm24, %ymm28, %ymm17
  vpmadd52luq %ymm25, %ymm17, %ymm23
  vpmadd52luq %ymm8, %ymm10, %ymm3
  vpmadd52huq %ymm8, %ymm10, %ymm26
  vpsubq %ymm4, %ymm11, %ymm4
  vpmadd52luq %ymm31, %ymm17, %ymm3
  vpmadd52huq %ymm25, %ymm17, %ymm16
  vpmadd52luq %ymm21, %ymm17, %ymm5
  vpmadd52luq %ymm22, %ymm10, %ymm6
  vpaddq %ymm13, %ymm5, %ymm5
  vpaddq %ymm3, %ymm3, %ymm3
  vpmadd52huq %ymm30, %ymm29, %ymm16
  vpmadd52huq %ymm0, %ymm29, %ymm14
  vpmadd52huq %ymm21, %ymm17, %ymm14
  vpmadd52huq %ymm31, %ymm17, %ymm26
  vmovdqu 2432(%r14), %ymm0
  vmovdqu 2624(%r14), %ymm8
  vpaddq %ymm6, %ymm23, %ymm6
  vpaddq %ymm3, %ymm7, %ymm3
  vpaddq %ymm2, %ymm2, %ymm2
  vpaddq %ymm26, %ymm26, %ymm7
  vpaddq %ymm7, %ymm12, %ymm7
  vpaddq %ymm2, %ymm14, %ymm2
  valignq $3, %ymm2, %ymm7, %ymm7
  vpsllq $4, %ymm7, %ymm7
  vpaddq %ymm7, %ymm6, %ymm6
  vpaddq %ymm27, %ymm6, %ymm6
  vpaddq %ymm19, %ymm16, %ymm7
  vpsllq $5, %ymm2, %ymm2
  vpsllq $5, %ymm7, %ymm7
  vpaddq %ymm7, %ymm5, %ymm5
  vpaddq %ymm4, %ymm5, %ymm4
  vpaddq %ymm6, %ymm6, %ymm5
  vpaddq %ymm2, %ymm3, %ymm2
  vpandq Lu_constants+384(%rip){1to4}, %ymm5, %ymm3
  vmovdqu %ymm9, 608(%r9)
  vpsrlq $47, %ymm5, %ymm5
  vpaddq %ymm1, %ymm2, %ymm1
  vpaddq %ymm1, %ymm1, %ymm16
  vpaddq %ymm4, %ymm4, %ymm1
  valignq $3, %ymm1, %ymm16, %ymm2
  vpsrlq $48, %ymm2, %ymm2
  vpaddq %ymm2, %ymm3, %ymm2
  vpandq Lu_wide+36480(%rip), %ymm1, %ymm3
  vpaddq %ymm5, %ymm3, %ymm3
  vpaddq 2496(%r14), %ymm3, %ymm4
  vpaddq 2592(%r14), %ymm2, %ymm5
  vmovdqa64 %ymm3, %ymm17
  vmovdqu %ymm4, 544(%r9)
  vmovdqu 3008(%r14), %ymm6
  vpsrlq $47, %ymm1, %ymm7
  vpsubq %ymm3, %ymm0, %ymm0
  vmovdqa64 %ymm0, %ymm4
  vmovdqa64 %ymm17, %ymm1
  vpsubq %ymm2, %ymm6, %ymm6
  vpandq Lu_constants+288(%rip){1to4}, %ymm16, %ymm9
  vmovdqa64 %ymm2, %ymm0
  vmovdqu %ymm5, 512(%r9)
  vmovdqu %ymm3, 256(%r9)
  vpaddq %ymm7, %ymm9, %ymm3
  vpsubq %ymm3, %ymm8, %ymm5
  vmovdqu %ymm3, 288(%r9)
  vpaddq 2464(%r14), %ymm3, %ymm7
  vmovdqa64 %ymm5, %ymm5
  vmovdqu %ymm7, 576(%r9)
  vmovdqu %ymm2, 224(%r9)
  vmovdqa64 %ymm3, %ymm2
  vmovdqa64 %ymm6, %ymm3
  ret
  .p2align 4
Lfastp521_comb:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %r14
  movq %rdi, %r12
  movq %rsp, %r13
  subq $16896, %rsp
  andq $-32, %rsp
  leaq 12864(%rsp), %r14
  kmovw %k0, %ebp
  andl $1, %ebp
  leaq Lfastp521_comb(%rip), %rax
  movl $24, %r10d
Lfastp521_comb_calls:
  prefetcht1 (%rax)
  prefetcht1 64(%rax)
  subq $-128, %rax
  decl %r10d
  jne Lfastp521_comb_calls
  leaq Lu_ifma521lanes0(%rip), %rax
  movl $111, %r10d
Lfastp521_comb_texts:
  prefetcht1 (%rax)
  prefetcht1 64(%rax)
  subq $-128, %rax
  decl %r10d
  jne Lfastp521_comb_texts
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
  movq $0x300, %rax
  adcq %rcx, %rax
  movq %rax, 64(%rsp)
  movl $0, %eax
  movq %rax, 72(%rsp)
  xorl %ecx, %ecx
  vpbroadcastq 0(%rsp), %ymm0
  vmovdqu Lu_wide+47040(%rip), %ymm1
  vpsrlvq %ymm1, %ymm0, %ymm2
  vpbroadcastq Lu_constants+2032(%rip), %ymm3
  vpandq %ymm3, %ymm2, %ymm2
  vpxorq %xmm4, %xmm4, %xmm4
  vpbroadcastq Lu_constants+2040(%rip), %ymm5
  vpmadd52luq %ymm5, %ymm2, %ymm4
  vpsrlq $44, %ymm4, %ymm2
  vpbroadcastq 1(%rsp), %ymm4
  vmovdqu Lu_wide+47072(%rip), %ymm6
  vpsrlvq %ymm6, %ymm4, %ymm7
  vpbroadcastq Lu_constants+208(%rip), %ymm8
  vpandq %ymm8, %ymm7, %ymm7
  vpsubq %ymm8, %ymm7, %ymm7
  vpbroadcastq Lu_constants+1496(%rip), %ymm9
  vpternlogq $40, %ymm9, %ymm7, %ymm2
  vmovdqu Lu_wide+47104(%rip), %ymm10
  vpternlogq $60, %ymm10, %ymm10, %ymm7
  vmovdqu64 %ymm7, 832(%rsp)
  vpbroadcastq 9(%rsp), %ymm7
  vpsrlvq %ymm1, %ymm7, %ymm11
  vpandq %ymm3, %ymm11, %ymm11
  vpxorq %xmm12, %xmm12, %xmm12
  vpmadd52luq %ymm5, %ymm11, %ymm12
  vpsrlq $44, %ymm12, %ymm11
  vpbroadcastq 10(%rsp), %ymm12
  vpsrlvq %ymm6, %ymm12, %ymm13
  vpandq %ymm8, %ymm13, %ymm13
  vpsubq %ymm8, %ymm13, %ymm13
  vpternlogq $40, %ymm9, %ymm13, %ymm11
  vpternlogq $60, %ymm10, %ymm10, %ymm13
  vmovdqu64 %ymm13, 864(%rsp)
  vpbroadcastq 18(%rsp), %ymm13
  vpsrlvq %ymm1, %ymm13, %ymm14
  vpandq %ymm3, %ymm14, %ymm14
  vpxorq %xmm15, %xmm15, %xmm15
  vpmadd52luq %ymm5, %ymm14, %ymm15
  vpsrlq $44, %ymm15, %ymm14
  vpbroadcastq 19(%rsp), %ymm15
  vpsrlvq %ymm6, %ymm15, %ymm16
  vpandq %ymm8, %ymm16, %ymm16
  vpsubq %ymm8, %ymm16, %ymm16
  vpternlogq $40, %ymm9, %ymm16, %ymm14
  vpternlogq $60, %ymm10, %ymm10, %ymm16
  vmovdqu64 %ymm16, 896(%rsp)
  vpbroadcastq 27(%rsp), %ymm16
  vpsrlvq %ymm1, %ymm16, %ymm17
  vpandq %ymm3, %ymm17, %ymm17
  vpxorq %xmm18, %xmm18, %xmm18
  vpmadd52luq %ymm5, %ymm17, %ymm18
  vpsrlq $44, %ymm18, %ymm17
  vpbroadcastq 28(%rsp), %ymm18
  vpsrlvq %ymm6, %ymm18, %ymm19
  vpandq %ymm8, %ymm19, %ymm19
  vpsubq %ymm8, %ymm19, %ymm19
  vpternlogq $40, %ymm9, %ymm19, %ymm17
  vpternlogq $60, %ymm10, %ymm10, %ymm19
  vmovdqu64 %ymm19, 928(%rsp)
  vpbroadcastq 36(%rsp), %ymm19
  vpsrlvq %ymm1, %ymm19, %ymm20
  vpandq %ymm3, %ymm20, %ymm20
  vpxorq %xmm21, %xmm21, %xmm21
  vpmadd52luq %ymm5, %ymm20, %ymm21
  vpsrlq $44, %ymm21, %ymm20
  vpbroadcastq 37(%rsp), %ymm21
  vpsrlvq %ymm6, %ymm21, %ymm22
  vpandq %ymm8, %ymm22, %ymm22
  vpsubq %ymm8, %ymm22, %ymm22
  vpternlogq $40, %ymm9, %ymm22, %ymm20
  vpternlogq $60, %ymm10, %ymm10, %ymm22
  vmovdqu64 %ymm22, 960(%rsp)
  vpbroadcastq 45(%rsp), %ymm22
  vpsrlvq %ymm1, %ymm22, %ymm23
  vpandq %ymm3, %ymm23, %ymm23
  vpxorq %xmm24, %xmm24, %xmm24
  vpmadd52luq %ymm5, %ymm23, %ymm24
  vpsrlq $44, %ymm24, %ymm23
  vpbroadcastq 46(%rsp), %ymm24
  vpsrlvq %ymm6, %ymm24, %ymm25
  vpandq %ymm8, %ymm25, %ymm25
  vpsubq %ymm8, %ymm25, %ymm25
  vpternlogq $40, %ymm9, %ymm25, %ymm23
  vpternlogq $60, %ymm10, %ymm10, %ymm25
  vmovdqu64 %ymm25, 992(%rsp)
  vpbroadcastq 54(%rsp), %ymm25
  vpsrlvq %ymm1, %ymm25, %ymm1
  vpandq %ymm3, %ymm1, %ymm1
  vpxorq %xmm26, %xmm26, %xmm26
  vpmadd52luq %ymm5, %ymm1, %ymm26
  vpsrlq $44, %ymm26, %ymm1
  vpbroadcastq 55(%rsp), %ymm26
  vpsrlvq %ymm6, %ymm26, %ymm6
  vpandq %ymm8, %ymm6, %ymm6
  vpsubq %ymm8, %ymm6, %ymm6
  vpternlogq $40, %ymm9, %ymm6, %ymm1
  vpternlogq $60, %ymm10, %ymm10, %ymm6
  vmovdqu64 %ymm6, 1024(%rsp)
  vpbroadcastq 63(%rsp), %ymm6
  vpsrlvq Lu_wide+47136(%rip), %ymm6, %ymm27
  vpandq Lu_wide+47168(%rip), %ymm27, %ymm27
  vpxorq %xmm28, %xmm28, %xmm28
  vpmadd52luq Lu_wide+47200(%rip), %ymm27, %ymm28
  vpsrlq $7, %ymm28, %ymm27
  vpsrlvq Lu_wide+47232(%rip), %ymm6, %ymm6
  vpandq %ymm8, %ymm6, %ymm6
  vpsubq %ymm8, %ymm6, %ymm6
  vpternlogq $40, Lu_wide+47264(%rip), %ymm6, %ymm27
  vpaddq Lu_wide+47296(%rip), %ymm27, %ymm27
  vpternlogq $60, %ymm10, %ymm10, %ymm6
  vmovdqu64 %ymm6, 1056(%rsp)
  vpsllq $32, %ymm27, %ymm6
  vpaddq %ymm6, %ymm27, %ymm6
  vpshufd $216, %ymm6, %ymm6
  vmovdqu64 %ymm6, 352(%rsp)
  vmovdqu Lu_wide+47328(%rip), %ymm6
  vpsrlvq %ymm6, %ymm0, %ymm27
  vpandq %ymm3, %ymm27, %ymm27
  vpxorq %xmm28, %xmm28, %xmm28
  vpmadd52luq %ymm5, %ymm27, %ymm28
  vpsrlq $44, %ymm28, %ymm27
  vmovdqu64 Lu_wide+47360(%rip), %ymm28
  vpsrlvq %ymm28, %ymm4, %ymm29
  vpandq %ymm8, %ymm29, %ymm29
  vpsubq %ymm8, %ymm29, %ymm29
  vpternlogq $40, %ymm9, %ymm29, %ymm27
  vpternlogq $60, %ymm10, %ymm10, %ymm29
  vmovdqu64 %ymm29, 1088(%rsp)
  vpsllq $32, %ymm27, %ymm27
  vpaddq %ymm27, %ymm2, %ymm2
  vpshufd $216, %ymm2, %ymm2
  vmovdqu64 %ymm2, 128(%rsp)
  vpsrlvq %ymm6, %ymm7, %ymm2
  vpandq %ymm3, %ymm2, %ymm2
  vpxorq %xmm27, %xmm27, %xmm27
  vpmadd52luq %ymm5, %ymm2, %ymm27
  vpsrlq $44, %ymm27, %ymm2
  vpsrlvq %ymm28, %ymm12, %ymm27
  vpandq %ymm8, %ymm27, %ymm27
  vpsubq %ymm8, %ymm27, %ymm27
  vpternlogq $40, %ymm9, %ymm27, %ymm2
  vpternlogq $60, %ymm10, %ymm10, %ymm27
  vmovdqu64 %ymm27, 1120(%rsp)
  vpsllq $32, %ymm2, %ymm2
  vpaddq %ymm2, %ymm11, %ymm2
  vpshufd $216, %ymm2, %ymm2
  vmovdqu64 %ymm2, 160(%rsp)
  vpsrlvq %ymm6, %ymm13, %ymm2
  vpandq %ymm3, %ymm2, %ymm2
  vpxorq %xmm11, %xmm11, %xmm11
  vpmadd52luq %ymm5, %ymm2, %ymm11
  vpsrlq $44, %ymm11, %ymm2
  vpsrlvq %ymm28, %ymm15, %ymm11
  vpandq %ymm8, %ymm11, %ymm11
  vpsubq %ymm8, %ymm11, %ymm11
  vpternlogq $40, %ymm9, %ymm11, %ymm2
  vpternlogq $60, %ymm10, %ymm10, %ymm11
  vmovdqu64 %ymm11, 1152(%rsp)
  vpsllq $32, %ymm2, %ymm2
  vpaddq %ymm2, %ymm14, %ymm2
  vpshufd $216, %ymm2, %ymm2
  vmovdqu64 %ymm2, 192(%rsp)
  vpsrlvq %ymm6, %ymm16, %ymm2
  vpandq %ymm3, %ymm2, %ymm2
  vpxorq %xmm11, %xmm11, %xmm11
  vpmadd52luq %ymm5, %ymm2, %ymm11
  vpsrlq $44, %ymm11, %ymm2
  vpsrlvq %ymm28, %ymm18, %ymm11
  vpandq %ymm8, %ymm11, %ymm11
  vpsubq %ymm8, %ymm11, %ymm11
  vpternlogq $40, %ymm9, %ymm11, %ymm2
  vpternlogq $60, %ymm10, %ymm10, %ymm11
  vmovdqu64 %ymm11, 1184(%rsp)
  vpsllq $32, %ymm2, %ymm2
  vpaddq %ymm2, %ymm17, %ymm2
  vpshufd $216, %ymm2, %ymm2
  vmovdqu64 %ymm2, 224(%rsp)
  vpsrlvq %ymm6, %ymm19, %ymm2
  vpandq %ymm3, %ymm2, %ymm2
  vpxorq %xmm11, %xmm11, %xmm11
  vpmadd52luq %ymm5, %ymm2, %ymm11
  vpsrlq $44, %ymm11, %ymm2
  vpsrlvq %ymm28, %ymm21, %ymm11
  vpandq %ymm8, %ymm11, %ymm11
  vpsubq %ymm8, %ymm11, %ymm11
  vpternlogq $40, %ymm9, %ymm11, %ymm2
  vpternlogq $60, %ymm10, %ymm10, %ymm11
  vmovdqu64 %ymm11, 1216(%rsp)
  vpsllq $32, %ymm2, %ymm2
  vpaddq %ymm2, %ymm20, %ymm2
  vpshufd $216, %ymm2, %ymm2
  vmovdqu64 %ymm2, 256(%rsp)
  vpsrlvq %ymm6, %ymm22, %ymm2
  vpandq %ymm3, %ymm2, %ymm2
  vpxorq %xmm11, %xmm11, %xmm11
  vpmadd52luq %ymm5, %ymm2, %ymm11
  vpsrlq $44, %ymm11, %ymm2
  vpsrlvq %ymm28, %ymm24, %ymm11
  vpandq %ymm8, %ymm11, %ymm11
  vpsubq %ymm8, %ymm11, %ymm11
  vpternlogq $40, %ymm9, %ymm11, %ymm2
  vpternlogq $60, %ymm10, %ymm10, %ymm11
  vmovdqu64 %ymm11, 1248(%rsp)
  vpsllq $32, %ymm2, %ymm2
  vpaddq %ymm2, %ymm23, %ymm2
  vpshufd $216, %ymm2, %ymm2
  vmovdqu64 %ymm2, 288(%rsp)
  vpsrlvq %ymm6, %ymm25, %ymm2
  vpandq %ymm3, %ymm2, %ymm2
  vpxorq %xmm6, %xmm6, %xmm6
  vpmadd52luq %ymm5, %ymm2, %ymm6
  vpsrlq $44, %ymm6, %ymm2
  vpsrlvq %ymm28, %ymm26, %ymm6
  vpandq %ymm8, %ymm6, %ymm6
  vpsubq %ymm8, %ymm6, %ymm6
  vpternlogq $40, %ymm9, %ymm6, %ymm2
  vmovdqu Lu_wide+39904(%rip), %ymm11
  vpternlogq $60, %ymm11, %ymm11, %ymm6
  vmovdqu64 %ymm6, 1280(%rsp)
  vpsllq $32, %ymm2, %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpshufd $216, %ymm1, %ymm1
  vmovdqu64 %ymm1, 320(%rsp)
  vmovdqu Lu_wide+47392(%rip), %ymm1
  vpsrlvq %ymm1, %ymm0, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpxorq %xmm2, %xmm2, %xmm2
  vpmadd52luq %ymm5, %ymm0, %ymm2
  vpsrlq $44, %ymm2, %ymm0
  vmovdqu Lu_wide+47424(%rip), %ymm2
  vpsrlvq %ymm2, %ymm4, %ymm4
  vpandq %ymm8, %ymm4, %ymm4
  vpsubq %ymm8, %ymm4, %ymm4
  vpternlogq $40, %ymm9, %ymm4, %ymm0
  vpternlogq $60, %ymm10, %ymm10, %ymm4
  vmovdqu64 %ymm4, 1312(%rsp)
  vpsllq $32, %ymm0, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpshufd $216, %ymm0, %ymm0
  vmovdqu64 %ymm0, 608(%rsp)
  vpsrlvq %ymm1, %ymm7, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpxorq %xmm4, %xmm4, %xmm4
  vpmadd52luq %ymm5, %ymm0, %ymm4
  vpsrlq $44, %ymm4, %ymm0
  vpsrlvq %ymm2, %ymm12, %ymm4
  vpandq %ymm8, %ymm4, %ymm4
  vpsubq %ymm8, %ymm4, %ymm4
  vpternlogq $40, %ymm9, %ymm4, %ymm0
  vpternlogq $60, %ymm10, %ymm10, %ymm4
  vmovdqu64 %ymm4, 1344(%rsp)
  vpsllq $32, %ymm0, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpshufd $216, %ymm0, %ymm0
  vmovdqu64 %ymm0, 640(%rsp)
  vpsrlvq %ymm1, %ymm13, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpxorq %xmm4, %xmm4, %xmm4
  vpmadd52luq %ymm5, %ymm0, %ymm4
  vpsrlq $44, %ymm4, %ymm0
  vpsrlvq %ymm2, %ymm15, %ymm4
  vpandq %ymm8, %ymm4, %ymm4
  vpsubq %ymm8, %ymm4, %ymm4
  vpternlogq $40, %ymm9, %ymm4, %ymm0
  vpternlogq $60, %ymm10, %ymm10, %ymm4
  vmovdqu64 %ymm4, 1376(%rsp)
  vpsllq $32, %ymm0, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpshufd $216, %ymm0, %ymm0
  vmovdqu64 %ymm0, 672(%rsp)
  vpsrlvq %ymm1, %ymm16, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpxorq %xmm4, %xmm4, %xmm4
  vpmadd52luq %ymm5, %ymm0, %ymm4
  vpsrlq $44, %ymm4, %ymm0
  vpsrlvq %ymm2, %ymm18, %ymm4
  vpandq %ymm8, %ymm4, %ymm4
  vpsubq %ymm8, %ymm4, %ymm4
  vpternlogq $40, %ymm9, %ymm4, %ymm0
  vpternlogq $60, %ymm10, %ymm10, %ymm4
  vmovdqu64 %ymm4, 1408(%rsp)
  vpsllq $32, %ymm0, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpshufd $216, %ymm0, %ymm0
  vmovdqu64 %ymm0, 704(%rsp)
  vpsrlvq %ymm1, %ymm19, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpxorq %xmm4, %xmm4, %xmm4
  vpmadd52luq %ymm5, %ymm0, %ymm4
  vpsrlq $44, %ymm4, %ymm0
  vpsrlvq %ymm2, %ymm21, %ymm4
  vpandq %ymm8, %ymm4, %ymm4
  vpsubq %ymm8, %ymm4, %ymm4
  vpternlogq $40, %ymm9, %ymm4, %ymm0
  vpternlogq $60, %ymm10, %ymm10, %ymm4
  vmovdqu64 %ymm4, 1440(%rsp)
  vpsllq $32, %ymm0, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpshufd $216, %ymm0, %ymm0
  vmovdqu64 %ymm0, 736(%rsp)
  vpsrlvq %ymm1, %ymm22, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpxorq %xmm4, %xmm4, %xmm4
  vpmadd52luq %ymm5, %ymm0, %ymm4
  vpsrlq $44, %ymm4, %ymm0
  vpsrlvq %ymm2, %ymm24, %ymm4
  vpandq %ymm8, %ymm4, %ymm4
  vpsubq %ymm8, %ymm4, %ymm4
  vpternlogq $40, %ymm9, %ymm4, %ymm0
  vpternlogq $60, %ymm10, %ymm10, %ymm4
  vmovdqu64 %ymm4, 1472(%rsp)
  vpsllq $32, %ymm0, %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpshufd $216, %ymm0, %ymm0
  vmovdqu64 %ymm0, 768(%rsp)
  vpsrlvq %ymm1, %ymm25, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vpxorq %xmm1, %xmm1, %xmm1
  vpmadd52luq %ymm5, %ymm0, %ymm1
  vpsrlq $44, %ymm1, %ymm0
  vpsrlvq %ymm2, %ymm26, %ymm1
  vpandq %ymm8, %ymm1, %ymm1
  vpsubq %ymm8, %ymm1, %ymm1
  vpternlogq $40, %ymm9, %ymm1, %ymm0
  vpternlogq $60, %ymm11, %ymm11, %ymm1
  vmovdqu64 %ymm1, 1504(%rsp)
  vpsllq $32, %ymm0, %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpshufd $216, %ymm0, %ymm0
  vmovdqu64 %ymm0, 800(%rsp)
Lfastp521_comb_steps:
  leaq 1568(%rsp), %rdi
  leaq Lu_ifma521lanes0_comb+28288(%rip), %rsi
  leaq 800(%rsp), %rdx
  leaq 1504(%rsp), %rcx
  call Lu_ifma521lanes0
  leaq 1920(%rsp), %rdi
  leaq Lu_ifma521lanes0_comb+21760(%rip), %rsi
  leaq 768(%rsp), %rdx
Lu_calls245:
  prefetcht1 Lu_calls245+512(%rip)
  call Lu_ifma521lanes1
  leaq 2272(%rsp), %rdi
  leaq 1568(%rsp), %rsi
  call Lu_ifma521lanes2
  leaq 1568(%rsp), %rdi
  leaq Lu_ifma521lanes0_comb+17408(%rip), %rsi
  leaq 736(%rsp), %rdx
Lu_calls246:
  prefetcht1 Lu_calls246+512(%rip)
  call Lu_ifma521lanes1
  leaq 2624(%rsp), %rdi
  leaq Lu_ifma521lanes0_comb+13056(%rip), %rsi
  leaq 704(%rsp), %rdx
  call Lu_ifma521lanes1
  leaq 2976(%rsp), %rdi
  leaq 3328(%rsp), %rbx
  leaq 1920(%rsp), %rsi
  leaq 1568(%rsp), %rdx
Lu_calls247:
  prefetcht1 Lu_calls247+512(%rip)
  call Lu_ifma521lanes3
  leaq 3680(%rsp), %rdi
  leaq Lu_ifma521lanes0_comb+8704(%rip), %rsi
  leaq 672(%rsp), %rdx
  call Lu_ifma521lanes1
  leaq 4032(%rsp), %rdi
  leaq Lu_ifma521lanes0_comb+4352(%rip), %rsi
  leaq 640(%rsp), %rdx
Lu_calls248:
  prefetcht1 Lu_calls248+512(%rip)
  call Lu_ifma521lanes1
  leaq 4384(%rsp), %rdi
  leaq 4736(%rsp), %rbx
  leaq 2624(%rsp), %rsi
  leaq 3680(%rsp), %rdx
  call Lu_ifma521lanes3
  leaq 2624(%rsp), %rdi
  leaq Lu_ifma521lanes0_comb+0(%rip), %rsi
  leaq 608(%rsp), %rdx
Lu_calls249:
  prefetcht1 Lu_calls249+512(%rip)
  call Lu_ifma521lanes1
  leaq 3680(%rsp), %rdi
  leaq Lu_ifma521lanes0_comb+23936(%rip), %rsi
  leaq 768(%rsp), %rdx
  leaq 1472(%rsp), %rcx
  call Lu_ifma521lanes0
  leaq 5088(%rsp), %rdi
  leaq 5440(%rsp), %rbx
  leaq 4032(%rsp), %rsi
  leaq 2624(%rsp), %rdx
Lu_calls250:
  prefetcht1 Lu_calls250+512(%rip)
  call Lu_ifma521lanes4
  leaq 2624(%rsp), %rdi
  leaq Lu_ifma521lanes0_comb+19584(%rip), %rsi
  leaq 736(%rsp), %rdx
  leaq 1440(%rsp), %rcx
  call Lu_ifma521lanes0
  leaq 4032(%rsp), %rdi
  leaq Lu_ifma521lanes10(%rip), %r10
  leaq 4384(%rsp), %rsi
  leaq 5088(%rsp), %rdx
Lu_calls251:
  prefetcht1 Lu_calls251+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 5792(%rsp), %rdi
  leaq 6144(%rsp), %rbx
  leaq 3680(%rsp), %rsi
  leaq 2624(%rsp), %rdx
  call Lu_ifma521lanes3
  leaq 2624(%rsp), %rdi
  leaq 2976(%rsp), %rsi
  leaq 4032(%rsp), %rdx
Lu_calls252:
  prefetcht1 Lu_calls252+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  lfence
  leaq 3680(%rsp), %rdi
  leaq 5792(%rsp), %rsi
  leaq 4032(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 4032(%rsp), %rdi
  leaq 2624(%rsp), %rsi
Lu_calls253:
  prefetcht1 Lu_calls253+512(%rip)
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  leaq 5792(%rsp), %rdi
  leaq Lu_ifma521lanes0_comb+15232(%rip), %rsi
  leaq 704(%rsp), %rdx
  leaq 1408(%rsp), %rcx
  call Lu_ifma521lanes0
  leaq 6496(%rsp), %rdi
  leaq 2624(%rsp), %rsi
  leaq 4032(%rsp), %rdx
Lu_calls254:
  prefetcht1 Lu_calls254+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 6848(%rsp), %rdi
  leaq 3328(%rsp), %rsi
  leaq 4032(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 3328(%rsp), %rdi
  leaq 2272(%rsp), %rsi
  leaq 6496(%rsp), %rdx
Lu_calls255:
  prefetcht1 Lu_calls255+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 2272(%rsp), %rdi
  leaq 3680(%rsp), %rsi
  leaq 6848(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 7200(%rsp), %rdi
  leaq Lu_ifma521lanes0_comb+10880(%rip), %rsi
  leaq 672(%rsp), %rdx
  leaq 1376(%rsp), %rcx
Lu_calls256:
  prefetcht1 Lu_calls256+512(%rip)
  call Lu_ifma521lanes0
  leaq 7552(%rsp), %rdi
  leaq 2272(%rsp), %rsi
  leaq 6848(%rsp), %rdx
  call Lu_ifma521lanes8
  leaq 6848(%rsp), %rdi
  leaq 7904(%rsp), %rbx
  leaq 5792(%rsp), %rsi
  leaq 7200(%rsp), %rdx
Lu_calls257:
  prefetcht1 Lu_calls257+512(%rip)
  call Lu_ifma521lanes3
  leaq 5792(%rsp), %rdi
  leaq 3680(%rsp), %rsi
  leaq 7552(%rsp), %rdx
  leaq 6144(%rsp), %rcx
  leaq 6496(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 3680(%rsp), %rdi
  leaq 2976(%rsp), %rsi
  leaq 5088(%rsp), %rdx
Lu_calls258:
  prefetcht1 Lu_calls258+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 2976(%rsp), %rdi
  leaq 5088(%rsp), %rbx
  leaq 3328(%rsp), %rsi
  leaq 5792(%rsp), %rdx
  call Lu_ifma521lanes10
  leaq 3328(%rsp), %rdi
  leaq 6848(%rsp), %rsi
  leaq 3680(%rsp), %rdx
Lu_calls259:
  prefetcht1 Lu_calls259+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 3680(%rsp), %rdi
  leaq 4736(%rsp), %rsi
  leaq 4032(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 4736(%rsp), %rdi
  leaq Lu_ifma521lanes0_comb+6528(%rip), %rsi
  leaq 640(%rsp), %rdx
  leaq 1344(%rsp), %rcx
Lu_calls260:
  prefetcht1 Lu_calls260+512(%rip)
  call Lu_ifma521lanes0
  lfence
  leaq 5792(%rsp), %rdi
  leaq 3328(%rsp), %rsi
  leaq 3680(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 6144(%rsp), %rdi
  leaq Lu_ifma521lanes0_comb+2176(%rip), %rsi
  leaq 608(%rsp), %rdx
  leaq 1312(%rsp), %rcx
Lu_calls261:
  prefetcht1 Lu_calls261+512(%rip)
  call Lu_ifma521lanes0
  leaq 6848(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  leaq 1568(%rsp), %rdx
  call Lu_ifma521lanes11
  leaq 1568(%rsp), %rdi
  leaq 1920(%rsp), %rbx
  leaq 4736(%rsp), %rsi
  leaq 6144(%rsp), %rdx
Lu_calls262:
  prefetcht1 Lu_calls262+512(%rip)
  call Lu_ifma521lanes3
  leaq 4736(%rsp), %rdi
  leaq 4384(%rsp), %rsi
  leaq 6848(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 4384(%rsp), %rdi
  leaq 5440(%rsp), %rsi
  leaq 4032(%rsp), %rdx
Lu_calls263:
  prefetcht1 Lu_calls263+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 5440(%rsp), %rdi
  leaq 1568(%rsp), %rsi
  leaq 4736(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1568(%rsp), %rdi
  leaq Lu_ifma521lanes0_comb+26112(%rip), %rsi
  leaq 800(%rsp), %rdx
Lu_calls264:
  prefetcht1 Lu_calls264+512(%rip)
  call Lu_ifma521lanes1
  leaq 4736(%rsp), %rdi
  leaq 5440(%rsp), %rsi
  leaq 4384(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 6144(%rsp), %rdi
  leaq 1568(%rsp), %rsi
  leaq 4032(%rsp), %rdx
Lu_calls265:
  prefetcht1 Lu_calls265+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1568(%rsp), %rdi
  leaq 4032(%rsp), %rbx
  leaq 5792(%rsp), %rsi
  leaq 4736(%rsp), %rdx
  call Lu_ifma521lanes12
  leaq 6848(%rsp), %rdi
  leaq 7200(%rsp), %rbx
  leaq 6144(%rsp), %rsi
  leaq 2272(%rsp), %rdx
Lu_calls266:
  prefetcht1 Lu_calls266+512(%rip)
  call Lu_ifma521lanes10
  leaq 7552(%rsp), %rdi
  leaq 2976(%rsp), %rsi
  leaq 1568(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 2976(%rsp), %rdi
  leaq 6848(%rsp), %rsi
  leaq 1568(%rsp), %rdx
Lu_calls267:
  prefetcht1 Lu_calls267+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1568(%rsp), %rdi
  leaq 5792(%rsp), %rsi
  leaq 3680(%rsp), %rdx
  call Lu_ifma521lanes8
  leaq 3680(%rsp), %rdi
  leaq 2976(%rsp), %rsi
Lu_calls268:
  prefetcht1 Lu_calls268+512(%rip)
  call Lu_ifma521lanes2
  lfence
  leaq 5792(%rsp), %rdi
  leaq 3328(%rsp), %rsi
  leaq 1568(%rsp), %rdx
  leaq 7904(%rsp), %rcx
  leaq 6496(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 1568(%rsp), %rdi
  leaq 3680(%rsp), %rsi
Lu_calls269:
  prefetcht1 Lu_calls269+512(%rip)
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  leaq 3328(%rsp), %rdi
  leaq 4736(%rsp), %rsi
  leaq 4384(%rsp), %rdx
  call Lu_ifma521lanes8
  leaq 3680(%rsp), %rdi
  leaq 7200(%rsp), %rsi
  leaq 1568(%rsp), %rdx
Lu_calls270:
  prefetcht1 Lu_calls270+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 4384(%rsp), %rdi
  leaq 2976(%rsp), %rsi
  leaq 1568(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 4736(%rsp), %rdi
  leaq 7552(%rsp), %rsi
  leaq 3680(%rsp), %rdx
Lu_calls271:
  prefetcht1 Lu_calls271+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 6848(%rsp), %rdi
  leaq 5440(%rsp), %rsi
  leaq 3328(%rsp), %rdx
  leaq 1920(%rsp), %rcx
  leaq 6496(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 1920(%rsp), %rdi
  leaq 4736(%rsp), %rsi
  leaq 3680(%rsp), %rdx
Lu_calls272:
  prefetcht1 Lu_calls272+512(%rip)
  call Lu_ifma521lanes8
  leaq 3328(%rsp), %rdi
  leaq 3680(%rsp), %rbx
  leaq 5792(%rsp), %rsi
  leaq 6848(%rsp), %rdx
  call Lu_ifma521lanes10
  leaq 5440(%rsp), %rdi
  leaq 7552(%rsp), %rsi
  leaq 1920(%rsp), %rdx
  leaq 5088(%rsp), %rcx
  leaq 4384(%rsp), %r8
Lu_calls273:
  prefetcht1 Lu_calls273+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 1920(%rsp), %rdi
  leaq 6144(%rsp), %rsi
  leaq 2272(%rsp), %rdx
  call Lu_ifma521lanes13
  leaq 2272(%rsp), %rdi
  leaq 4032(%rsp), %rsi
  leaq 1568(%rsp), %rdx
Lu_calls274:
  prefetcht1 Lu_calls274+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1568(%rsp), %rdi
  leaq 3328(%rsp), %rsi
  leaq 1920(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1920(%rsp), %rdi
  leaq 3328(%rsp), %rbx
  leaq Lu_ifma521lanes0_comb+28288(%rip), %rsi
  leaq 320(%rsp), %rdx
  leaq 1024(%rsp), %rcx
  leaq 1280(%rsp), %r8
Lu_calls275:
  prefetcht1 Lu_calls275+512(%rip)
  call Lu_ifma521lanes14
  leaq 4032(%rsp), %rdi
  leaq 1568(%rsp), %rsi
  leaq 2272(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 5088(%rsp), %rdi
  leaq 3328(%rsp), %rsi
Lu_calls276:
  prefetcht1 Lu_calls276+512(%rip)
  call Lu_ifma521lanes2
  lfence
  leaq 3328(%rsp), %rdi
  leaq 4032(%rsp), %rsi
  leaq 2272(%rsp), %rdx
  call Lu_ifma521lanes8
  leaq 2272(%rsp), %rdi
  leaq 5792(%rsp), %rbx
  leaq Lu_ifma521lanes0_comb+21760(%rip), %rsi
  leaq 288(%rsp), %rdx
Lu_calls277:
  prefetcht1 Lu_calls277+512(%rip)
  call Lu_ifma521lanes15
  leaq 6144(%rsp), %rdi
  leaq 1568(%rsp), %rsi
  leaq 3328(%rsp), %rdx
  leaq 3680(%rsp), %rcx
  leaq 4384(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 1568(%rsp), %rdi
  leaq 3328(%rsp), %rbx
  leaq Lu_ifma521lanes0_comb+17408(%rip), %rsi
  leaq 256(%rsp), %rdx
Lu_calls278:
  prefetcht1 Lu_calls278+512(%rip)
  call Lu_ifma521lanes15
  leaq 3680(%rsp), %rdi
  leaq 4384(%rsp), %rbx
  leaq 5440(%rsp), %rsi
  leaq 6144(%rsp), %rdx
  call Lu_ifma521lanes10
  leaq 5440(%rsp), %rdi
  leaq 6144(%rsp), %rbx
  leaq 5792(%rsp), %rsi
  leaq 3328(%rsp), %rdx
Lu_calls279:
  prefetcht1 Lu_calls279+512(%rip)
  call Lu_ifma521lanes3
  leaq 6496(%rsp), %rdi
  leaq 6848(%rsp), %rbx
  leaq Lu_ifma521lanes0_comb+13056(%rip), %rsi
  leaq 224(%rsp), %rdx
  call Lu_ifma521lanes15
  leaq 7200(%rsp), %rdi
  leaq 7552(%rsp), %rbx
  leaq Lu_ifma521lanes0_comb+8704(%rip), %rsi
  leaq 192(%rsp), %rdx
Lu_calls280:
  prefetcht1 Lu_calls280+512(%rip)
  call Lu_ifma521lanes15
  leaq 7904(%rsp), %rdi
  leaq 8256(%rsp), %rbx
  leaq Lu_ifma521lanes0_comb+4352(%rip), %rsi
  leaq 160(%rsp), %rdx
  call Lu_ifma521lanes15
  leaq 8608(%rsp), %rdi
  leaq 8960(%rsp), %rbx
  leaq 6848(%rsp), %rsi
  leaq 7552(%rsp), %rdx
Lu_calls281:
  prefetcht1 Lu_calls281+512(%rip)
  call Lu_ifma521lanes3
  leaq 6848(%rsp), %rdi
  leaq 7552(%rsp), %rbx
  leaq Lu_ifma521lanes0_comb+0(%rip), %rsi
  leaq 128(%rsp), %rdx
  call Lu_ifma521lanes15
  leaq 9312(%rsp), %rdi
  leaq 9664(%rsp), %rbx
  leaq Lu_ifma521lanes0_comb+23936(%rip), %rsi
  leaq 288(%rsp), %rdx
  leaq 992(%rsp), %rcx
  leaq 1248(%rsp), %r8
Lu_calls282:
  prefetcht1 Lu_calls282+512(%rip)
  call Lu_ifma521lanes14
  leaq 10016(%rsp), %rdi
  leaq 10368(%rsp), %rbx
  leaq 8256(%rsp), %rsi
  leaq 7552(%rsp), %rdx
  call Lu_ifma521lanes4
  leaq 7552(%rsp), %rdi
  leaq 8256(%rsp), %rbx
  leaq Lu_ifma521lanes0_comb+19584(%rip), %rsi
  leaq 256(%rsp), %rdx
  leaq 960(%rsp), %rcx
  leaq 1216(%rsp), %r8
Lu_calls283:
  prefetcht1 Lu_calls283+512(%rip)
  call Lu_ifma521lanes14
  leaq 10720(%rsp), %rdi
  leaq 8608(%rsp), %rsi
  leaq 10016(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 11072(%rsp), %rdi
  leaq 11424(%rsp), %rbx
  leaq 9664(%rsp), %rsi
  leaq 8256(%rsp), %rdx
Lu_calls284:
  prefetcht1 Lu_calls284+512(%rip)
  call Lu_ifma521lanes3
  lfence
  leaq 8256(%rsp), %rdi
  leaq 5440(%rsp), %rsi
  leaq 10720(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 9664(%rsp), %rdi
  leaq 11072(%rsp), %rsi
  leaq 10720(%rsp), %rdx
Lu_calls285:
  prefetcht1 Lu_calls285+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 10720(%rsp), %rdi
  leaq 8256(%rsp), %rsi
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  leaq 11072(%rsp), %rdi
  leaq 11776(%rsp), %rbx
  leaq Lu_ifma521lanes0_comb+15232(%rip), %rsi
  leaq 224(%rsp), %rdx
  leaq 928(%rsp), %rcx
  leaq 1184(%rsp), %r8
Lu_calls286:
  prefetcht1 Lu_calls286+512(%rip)
  call Lu_ifma521lanes14
  leaq 12128(%rsp), %rdi
  leaq 8256(%rsp), %rsi
  leaq 10720(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 12480(%rsp), %rdi
  leaq 6144(%rsp), %rsi
  leaq 10720(%rsp), %rdx
Lu_calls287:
  prefetcht1 Lu_calls287+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 6144(%rsp), %rdi
  leaq 5088(%rsp), %rsi
  leaq 12128(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 5088(%rsp), %rdi
  leaq Lfastp521_comb_join(%rip), %r10
  leaq 9664(%rsp), %rsi
  leaq 12480(%rsp), %rdx
Lu_calls288:
  prefetcht1 Lu_calls288+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 12832(%rsp), %rdi
  leaq 13184(%rsp), %rbx
  leaq Lu_ifma521lanes0_comb+10880(%rip), %rsi
  leaq 192(%rsp), %rdx
  leaq 896(%rsp), %rcx
  leaq 1152(%rsp), %r8
  call Lu_ifma521lanes14
  leaq 13536(%rsp), %rdi
  leaq 5088(%rsp), %rsi
  leaq 12480(%rsp), %rdx
Lu_calls289:
  prefetcht1 Lu_calls289+512(%rip)
  call Lu_ifma521lanes8
  leaq 12480(%rsp), %rdi
  leaq 13888(%rsp), %rbx
  leaq 11776(%rsp), %rsi
  leaq 13184(%rsp), %rdx
  call Lu_ifma521lanes3
  leaq 11776(%rsp), %rdi
  leaq 9664(%rsp), %rsi
  leaq 13536(%rsp), %rdx
  leaq 11424(%rsp), %rcx
  leaq 12128(%rsp), %r8
Lu_calls290:
  prefetcht1 Lu_calls290+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 9664(%rsp), %rdi
  leaq 5440(%rsp), %rsi
  leaq 10016(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 5440(%rsp), %rdi
  leaq 10016(%rsp), %rbx
  leaq 6144(%rsp), %rsi
  leaq 11776(%rsp), %rdx
Lu_calls291:
  prefetcht1 Lu_calls291+512(%rip)
  call Lu_ifma521lanes10
  leaq 6144(%rsp), %rdi
  leaq 12480(%rsp), %rsi
  leaq 9664(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 9664(%rsp), %rdi
  leaq 8960(%rsp), %rsi
  leaq 10720(%rsp), %rdx
Lu_calls292:
  prefetcht1 Lu_calls292+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  lfence
  leaq 8960(%rsp), %rdi
  leaq 11424(%rsp), %rbx
  leaq Lu_ifma521lanes0_comb+6528(%rip), %rsi
  leaq 160(%rsp), %rdx
  leaq 864(%rsp), %rcx
  leaq 1120(%rsp), %r8
  call Lu_ifma521lanes14
  leaq 11776(%rsp), %rdi
  leaq 6144(%rsp), %rsi
  leaq 9664(%rsp), %rdx
Lu_calls293:
  prefetcht1 Lu_calls293+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 12480(%rsp), %rdi
  leaq 13184(%rsp), %rbx
  leaq Lu_ifma521lanes0_comb+2176(%rip), %rsi
  leaq 128(%rsp), %rdx
  leaq 832(%rsp), %rcx
  leaq 1088(%rsp), %r8
  call Lu_ifma521lanes14
  leaq 13536(%rsp), %rdi
  leaq 5792(%rsp), %rsi
  leaq 3328(%rsp), %rdx
Lu_calls294:
  prefetcht1 Lu_calls294+512(%rip)
  call Lu_ifma521lanes11
  leaq 3328(%rsp), %rdi
  leaq 5792(%rsp), %rbx
  leaq 11424(%rsp), %rsi
  leaq 13184(%rsp), %rdx
  call Lu_ifma521lanes3
  leaq 11424(%rsp), %rdi
  leaq 8608(%rsp), %rsi
  leaq 13536(%rsp), %rdx
Lu_calls295:
  prefetcht1 Lu_calls295+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 8608(%rsp), %rdi
  leaq 10368(%rsp), %rsi
  leaq 10720(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 10368(%rsp), %rdi
  leaq 3328(%rsp), %rsi
  leaq 11424(%rsp), %rdx
Lu_calls296:
  prefetcht1 Lu_calls296+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 3328(%rsp), %rdi
  leaq 11424(%rsp), %rbx
  leaq Lu_ifma521lanes0_comb+26112(%rip), %rsi
  leaq 320(%rsp), %rdx
  call Lu_ifma521lanes15
  leaq 13184(%rsp), %rdi
  leaq 10368(%rsp), %rsi
  leaq 8608(%rsp), %rdx
Lu_calls297:
  prefetcht1 Lu_calls297+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 13536(%rsp), %rdi
  leaq 11424(%rsp), %rsi
  leaq 10720(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 10720(%rsp), %rdi
  leaq 11424(%rsp), %rbx
  leaq 11776(%rsp), %rsi
  leaq 13184(%rsp), %rdx
Lu_calls298:
  prefetcht1 Lu_calls298+512(%rip)
  call Lu_ifma521lanes12
  leaq 14240(%rsp), %rdi
  leaq 14592(%rsp), %rbx
  leaq 13536(%rsp), %rsi
  leaq 5088(%rsp), %rdx
  call Lu_ifma521lanes10
  leaq 14944(%rsp), %rdi
  leaq 5440(%rsp), %rsi
  leaq 10720(%rsp), %rdx
Lu_calls299:
  prefetcht1 Lu_calls299+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 5440(%rsp), %rdi
  leaq 14240(%rsp), %rsi
  leaq 10720(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 10720(%rsp), %rdi
  leaq 11776(%rsp), %rsi
  leaq 9664(%rsp), %rdx
Lu_calls300:
  prefetcht1 Lu_calls300+512(%rip)
  call Lu_ifma521lanes8
  lfence
  leaq 9664(%rsp), %rdi
  leaq 5440(%rsp), %rsi
  call Lu_ifma521lanes2
  leaq 11776(%rsp), %rdi
  leaq 6144(%rsp), %rsi
  leaq 10720(%rsp), %rdx
  leaq 13888(%rsp), %rcx
  leaq 12128(%rsp), %r8
Lu_calls301:
  prefetcht1 Lu_calls301+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 6144(%rsp), %rdi
  leaq 9664(%rsp), %rsi
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  leaq 9664(%rsp), %rdi
  leaq 13184(%rsp), %rsi
  leaq 8608(%rsp), %rdx
Lu_calls302:
  prefetcht1 Lu_calls302+512(%rip)
  call Lu_ifma521lanes8
  leaq 8608(%rsp), %rdi
  leaq 14592(%rsp), %rsi
  leaq 6144(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 10720(%rsp), %rdi
  leaq 5440(%rsp), %rsi
  leaq 6144(%rsp), %rdx
Lu_calls303:
  prefetcht1 Lu_calls303+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 13184(%rsp), %rdi
  leaq 14944(%rsp), %rsi
  leaq 8608(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 13888(%rsp), %rdi
  leaq 10368(%rsp), %rsi
  leaq 9664(%rsp), %rdx
  leaq 5792(%rsp), %rcx
  leaq 12128(%rsp), %r8
Lu_calls304:
  prefetcht1 Lu_calls304+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 5792(%rsp), %rdi
  leaq 13184(%rsp), %rsi
  leaq 8608(%rsp), %rdx
  call Lu_ifma521lanes8
  leaq 8608(%rsp), %rdi
  leaq 9664(%rsp), %rbx
  leaq 11776(%rsp), %rsi
  leaq 13888(%rsp), %rdx
Lu_calls305:
  prefetcht1 Lu_calls305+512(%rip)
  call Lu_ifma521lanes10
  leaq 10368(%rsp), %rdi
  leaq 14944(%rsp), %rsi
  leaq 5792(%rsp), %rdx
  leaq 10016(%rsp), %rcx
  leaq 10720(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 5792(%rsp), %rdi
  leaq 13536(%rsp), %rsi
  leaq 5088(%rsp), %rdx
Lu_calls306:
  prefetcht1 Lu_calls306+512(%rip)
  call Lu_ifma521lanes13
  leaq 5088(%rsp), %rdi
  leaq 11424(%rsp), %rsi
  leaq 6144(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 6144(%rsp), %rdi
  leaq 8608(%rsp), %rsi
  leaq 5792(%rsp), %rdx
Lu_calls307:
  prefetcht1 Lu_calls307+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 5792(%rsp), %rdi
  leaq Lu_ifma521lanes0_comb+32640(%rip), %rsi
  leaq 352(%rsp), %rdx
  leaq 1056(%rsp), %rcx
  call Lu_ifma521lanes0
  leaq 8608(%rsp), %rdi
  leaq 6144(%rsp), %rsi
  leaq 5088(%rsp), %rdx
Lu_calls308:
  prefetcht1 Lu_calls308+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  lfence
  leaq 10016(%rsp), %rdi
  leaq 11424(%rsp), %rbx
  leaq 5792(%rsp), %rsi
  leaq 1920(%rsp), %rdx
  call Lu_ifma521lanes3
  leaq 1920(%rsp), %rdi
  leaq 8608(%rsp), %rsi
  leaq 5088(%rsp), %rdx
Lu_calls309:
  prefetcht1 Lu_calls309+512(%rip)
  call Lu_ifma521lanes8
  leaq 5088(%rsp), %rdi
  leaq 5792(%rsp), %rbx
  leaq 2272(%rsp), %rsi
  leaq 1568(%rsp), %rdx
  call Lu_ifma521lanes3
  leaq 1568(%rsp), %rdi
  leaq 6144(%rsp), %rsi
  leaq 1920(%rsp), %rdx
  leaq 9664(%rsp), %rcx
  leaq 10720(%rsp), %r8
Lu_calls310:
  prefetcht1 Lu_calls310+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 1920(%rsp), %rdi
  leaq 2272(%rsp), %rbx
  leaq 6496(%rsp), %rsi
  leaq 7200(%rsp), %rdx
  call Lu_ifma521lanes16
  leaq 6144(%rsp), %rdi
  leaq 9664(%rsp), %rbx
  leaq 10368(%rsp), %rsi
  leaq 1568(%rsp), %rdx
Lu_calls311:
  prefetcht1 Lu_calls311+512(%rip)
  call Lu_ifma521lanes10
  leaq 1568(%rsp), %rdi
  leaq 10368(%rsp), %rbx
  leaq 7904(%rsp), %rsi
  leaq 6848(%rsp), %rdx
  call Lu_ifma521lanes4
  leaq 6848(%rsp), %rdi
  leaq Lu_ifma521lanes0_comb+30464(%rip), %rsi
  leaq 352(%rsp), %rdx
Lu_calls312:
  prefetcht1 Lu_calls312+512(%rip)
  call Lu_ifma521lanes1
  leaq 7904(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  leaq 1568(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1920(%rsp), %rdi
  leaq 10720(%rsp), %rbx
  leaq 6848(%rsp), %rsi
  leaq 3328(%rsp), %rdx
Lu_calls313:
  prefetcht1 Lu_calls313+512(%rip)
  call Lu_ifma521lanes3
  leaq 11776(%rsp), %rdi
  leaq 5088(%rsp), %rsi
  leaq 7904(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 12128(%rsp), %rdi
  leaq 13536(%rsp), %rbx
  leaq 9312(%rsp), %rsi
  leaq 7552(%rsp), %rdx
Lu_calls314:
  prefetcht1 Lu_calls314+512(%rip)
  call Lu_ifma521lanes3
  leaq 7552(%rsp), %rdi
  leaq Lu_ifma521double(%rip), %r10
  leaq 10016(%rsp), %rsi
  leaq 11776(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 9312(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  leaq 11776(%rsp), %rdx
Lu_calls315:
  prefetcht1 Lu_calls315+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 10016(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  leaq 7904(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1920(%rsp), %rdi
  leaq 9312(%rsp), %rsi
Lu_calls316:
  prefetcht1 Lu_calls316+512(%rip)
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  lfence
  leaq 7904(%rsp), %rdi
  leaq 12128(%rsp), %rsi
  leaq 10016(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 10016(%rsp), %rdi
  leaq 10720(%rsp), %rsi
  leaq 1920(%rsp), %rdx
Lu_calls317:
  prefetcht1 Lu_calls317+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 10720(%rsp), %rdi
  leaq 9312(%rsp), %rsi
  leaq 1920(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 11776(%rsp), %rdi
  leaq 7552(%rsp), %rsi
  leaq 10016(%rsp), %rdx
Lu_calls318:
  prefetcht1 Lu_calls318+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 12128(%rsp), %rdi
  leaq 5792(%rsp), %rsi
  leaq 1920(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 5792(%rsp), %rdi
  leaq 11776(%rsp), %rsi
  leaq 10016(%rsp), %rdx
Lu_calls319:
  prefetcht1 Lu_calls319+512(%rip)
  call Lu_ifma521lanes8
  leaq 10016(%rsp), %rdi
  leaq 7904(%rsp), %rsi
  leaq 12128(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 13888(%rsp), %rdi
  leaq 7552(%rsp), %rsi
  leaq 5792(%rsp), %rdx
  leaq 11424(%rsp), %rcx
  leaq 10720(%rsp), %r8
Lu_calls320:
  prefetcht1 Lu_calls320+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 5792(%rsp), %rdi
  leaq 10016(%rsp), %rsi
  leaq 12128(%rsp), %rdx
  call Lu_ifma521lanes8
  leaq 7552(%rsp), %rdi
  leaq 11424(%rsp), %rbx
  leaq 11072(%rsp), %rsi
  leaq 12832(%rsp), %rdx
Lu_calls321:
  prefetcht1 Lu_calls321+512(%rip)
  call Lu_ifma521lanes3
  leaq 11072(%rsp), %rdi
  leaq 7904(%rsp), %rsi
  leaq 5792(%rsp), %rdx
  leaq 13536(%rsp), %rcx
  leaq 10720(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 5792(%rsp), %rdi
  leaq 6848(%rsp), %rsi
  leaq 3328(%rsp), %rdx
Lu_calls322:
  prefetcht1 Lu_calls322+512(%rip)
  call Lu_ifma521lanes11
  leaq 3328(%rsp), %rdi
  leaq 6848(%rsp), %rbx
  leaq 13888(%rsp), %rsi
  leaq 11072(%rsp), %rdx
  call Lu_ifma521lanes10
  leaq 7904(%rsp), %rdi
  leaq 5088(%rsp), %rsi
  leaq 5792(%rsp), %rdx
Lu_calls323:
  prefetcht1 Lu_calls323+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 5088(%rsp), %rdi
  leaq 7200(%rsp), %rsi
  leaq 6496(%rsp), %rdx
  call Lu_ifma521lanes17
  leaq 5792(%rsp), %rdi
  leaq 7904(%rsp), %rsi
  leaq 1568(%rsp), %rdx
Lu_calls324:
  prefetcht1 Lu_calls324+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  lfence
  leaq 1568(%rsp), %rdi
  leaq 5088(%rsp), %rsi
  leaq 1920(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 5088(%rsp), %rdi
  leaq 7552(%rsp), %rsi
  leaq 5792(%rsp), %rdx
Lu_calls325:
  prefetcht1 Lu_calls325+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 5792(%rsp), %rdi
  leaq 6496(%rsp), %rbx
  leaq 8960(%rsp), %rsi
  leaq 12480(%rsp), %rdx
  call Lu_ifma521lanes3
  leaq 7200(%rsp), %rdi
  leaq 5088(%rsp), %rsi
  leaq 1568(%rsp), %rdx
Lu_calls326:
  prefetcht1 Lu_calls326+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 7552(%rsp), %rdi
  leaq 7904(%rsp), %rsi
  leaq 2272(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 2272(%rsp), %rdi
  leaq 10368(%rsp), %rsi
  leaq 1920(%rsp), %rdx
Lu_calls327:
  prefetcht1 Lu_calls327+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1920(%rsp), %rdi
  leaq 5792(%rsp), %rsi
  leaq 7552(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 5792(%rsp), %rdi
  leaq 7552(%rsp), %rbx
  leaq 11776(%rsp), %rsi
  leaq 10016(%rsp), %rdx
Lu_calls328:
  prefetcht1 Lu_calls328+512(%rip)
  call Lu_ifma521lanes10
  leaq 7904(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  leaq 2272(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 8960(%rsp), %rdi
  leaq 7200(%rsp), %rsi
  leaq 1568(%rsp), %rdx
Lu_calls329:
  prefetcht1 Lu_calls329+512(%rip)
  call Lu_ifma521lanes8
  leaq 1568(%rsp), %rdi
  leaq 10368(%rsp), %rbx
  leaq 7200(%rsp), %rsi
  leaq 7904(%rsp), %rdx
  call Lu_ifma521lanes12
  leaq 7200(%rsp), %rdi
  leaq Lu_ifma521add(%rip), %r10
  leaq 5088(%rsp), %rsi
  leaq 8960(%rsp), %rdx
  leaq 11424(%rsp), %rcx
  leaq 10720(%rsp), %r8
Lu_calls330:
  prefetcht1 Lu_calls330+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 5088(%rsp), %rdi
  leaq 3328(%rsp), %rsi
  leaq 1568(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 3328(%rsp), %rdi
  leaq 5792(%rsp), %rsi
  leaq 1568(%rsp), %rdx
Lu_calls331:
  prefetcht1 Lu_calls331+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1568(%rsp), %rdi
  leaq 7904(%rsp), %rsi
  leaq 2272(%rsp), %rdx
  call Lu_ifma521lanes8
  leaq 2272(%rsp), %rdi
  leaq 3328(%rsp), %rsi
Lu_calls332:
  prefetcht1 Lu_calls332+512(%rip)
  call Lu_ifma521lanes2
  lfence
  leaq 5792(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  leaq 1568(%rsp), %rdx
  leaq 6496(%rsp), %rcx
  leaq 10720(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 1568(%rsp), %rdi
  leaq 2272(%rsp), %rsi
Lu_calls333:
  prefetcht1 Lu_calls333+512(%rip)
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  leaq 1920(%rsp), %rdi
  leaq 2272(%rsp), %rbx
  leaq 7200(%rsp), %rsi
  leaq 5792(%rsp), %rdx
  call Lu_ifma521lanes10
  leaq 5792(%rsp), %rdi
  leaq 7552(%rsp), %rsi
  leaq 1568(%rsp), %rdx
Lu_calls334:
  prefetcht1 Lu_calls334+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 6496(%rsp), %rdi
  leaq 11776(%rsp), %rsi
  leaq 10016(%rsp), %rdx
  call Lu_ifma521lanes13
  leaq 7200(%rsp), %rdi
  leaq 5088(%rsp), %rsi
  leaq 5792(%rsp), %rdx
Lu_calls335:
  prefetcht1 Lu_calls335+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 7552(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  leaq 6496(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1920(%rsp), %rdi
  leaq 10368(%rsp), %rsi
  leaq 1568(%rsp), %rdx
Lu_calls336:
  prefetcht1 Lu_calls336+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 6496(%rsp), %rdi
  leaq 9312(%rsp), %rsi
  call Lu_ifma521lanes18
  leaq 7904(%rsp), %rdi
  leaq 7552(%rsp), %rsi
  leaq 1920(%rsp), %rdx
Lu_calls337:
  prefetcht1 Lu_calls337+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 8960(%rsp), %rdi
  leaq 3328(%rsp), %rsi
  leaq 6496(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 6496(%rsp), %rdi
  leaq 9312(%rsp), %rbx
  leaq 7200(%rsp), %rsi
  leaq 7904(%rsp), %rdx
Lu_calls338:
  prefetcht1 Lu_calls338+512(%rip)
  call Lu_ifma521lanes10
  leaq 10016(%rsp), %rdi
  leaq 10368(%rsp), %rbx
  leaq 13184(%rsp), %rsi
  leaq 8608(%rsp), %rdx
  call Lu_ifma521lanes10
  leaq 8608(%rsp), %rdi
  leaq 6496(%rsp), %rsi
  leaq 8960(%rsp), %rdx
Lu_calls339:
  prefetcht1 Lu_calls339+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 8960(%rsp), %rdi
  leaq 7200(%rsp), %rsi
  leaq 5792(%rsp), %rdx
  call Lu_ifma521lanes8
  leaq 5792(%rsp), %rdi
  leaq 6144(%rsp), %rsi
  leaq 8608(%rsp), %rdx
Lu_calls340:
  prefetcht1 Lu_calls340+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  lfence
  leaq 6144(%rsp), %rdi
  leaq 10016(%rsp), %rsi
  leaq 8608(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 7200(%rsp), %rdi
  leaq 3328(%rsp), %rsi
  leaq 1568(%rsp), %rdx
Lu_calls341:
  prefetcht1 Lu_calls341+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1568(%rsp), %rdi
  leaq 6144(%rsp), %rsi
  call Lu_ifma521lanes2
  leaq 3328(%rsp), %rdi
  leaq 5088(%rsp), %rsi
  leaq 8960(%rsp), %rdx
  leaq 6848(%rsp), %rcx
  leaq 7200(%rsp), %r8
Lu_calls342:
  prefetcht1 Lu_calls342+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 5088(%rsp), %rdi
  leaq 1568(%rsp), %rsi
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  leaq 1568(%rsp), %rdi
  leaq 7904(%rsp), %rsi
  leaq 1920(%rsp), %rdx
Lu_calls343:
  prefetcht1 Lu_calls343+512(%rip)
  call Lu_ifma521lanes8
  leaq 1920(%rsp), %rdi
  leaq 10368(%rsp), %rsi
  leaq 5088(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 6848(%rsp), %rdi
  leaq 6144(%rsp), %rsi
  leaq 5088(%rsp), %rdx
Lu_calls344:
  prefetcht1 Lu_calls344+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 5088(%rsp), %rdi
  leaq 5792(%rsp), %rsi
  leaq 1920(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 6144(%rsp), %rdi
  leaq 7552(%rsp), %rsi
  leaq 1568(%rsp), %rdx
  leaq 2272(%rsp), %rcx
  leaq 7200(%rsp), %r8
Lu_calls345:
  prefetcht1 Lu_calls345+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 1568(%rsp), %rdi
  leaq 5088(%rsp), %rsi
  leaq 1920(%rsp), %rdx
  call Lu_ifma521lanes8
  leaq 1920(%rsp), %rdi
  leaq 2272(%rsp), %rbx
  leaq 3328(%rsp), %rsi
  leaq 6144(%rsp), %rdx
Lu_calls346:
  prefetcht1 Lu_calls346+512(%rip)
  call Lu_ifma521lanes10
  leaq 3328(%rsp), %rdi
  leaq 5792(%rsp), %rsi
  leaq 1568(%rsp), %rdx
  leaq 9664(%rsp), %rcx
  leaq 6848(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 1568(%rsp), %rdi
  leaq 8256(%rsp), %rsi
Lu_calls347:
  prefetcht1 Lu_calls347+512(%rip)
  call Lu_ifma521lanes18
  leaq 5792(%rsp), %rdi
  leaq 5440(%rsp), %rsi
  leaq 1568(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1568(%rsp), %rdi
  leaq 10016(%rsp), %rsi
  leaq 5792(%rsp), %rdx
Lu_calls348:
  prefetcht1 Lu_calls348+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  lfence
  leaq 5440(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  leaq 1568(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1920(%rsp), %rdi
  leaq 6496(%rsp), %rsi
  leaq 1568(%rsp), %rdx
Lu_calls349:
  prefetcht1 Lu_calls349+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 5792(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  call Lu_ifma521lanes2
  leaq 6144(%rsp), %rdi
  leaq 8608(%rsp), %rsi
Lu_calls350:
  prefetcht1 Lu_calls350+512(%rip)
  call Lu_ifma521lanes19
  leaq 6496(%rsp), %rdi
  leaq 5792(%rsp), %rsi
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  leaq 5792(%rsp), %rdi
  leaq 6144(%rsp), %rsi
  leaq 1568(%rsp), %rdx
Lu_calls351:
  prefetcht1 Lu_calls351+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1568(%rsp), %rdi
  leaq 9312(%rsp), %rsi
  leaq 6496(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 6144(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  leaq 6496(%rsp), %rdx
Lu_calls352:
  prefetcht1 Lu_calls352+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1920(%rsp), %rdi
  leaq 5440(%rsp), %rsi
  leaq 1568(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 6496(%rsp), %rdi
  leaq 6848(%rsp), %rbx
  leaq 4736(%rsp), %rsi
  leaq 4032(%rsp), %rdx
Lu_calls353:
  prefetcht1 Lu_calls353+512(%rip)
  call Lu_ifma521lanes10
  leaq 4032(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  leaq 1568(%rsp), %rdx
  call Lu_ifma521lanes8
  leaq 1568(%rsp), %rdi
  leaq 4736(%rsp), %rbx
  leaq 5088(%rsp), %rsi
  leaq 1920(%rsp), %rdx
Lu_calls354:
  prefetcht1 Lu_calls354+512(%rip)
  call Lu_ifma521lanes20
  leaq 7200(%rsp), %rdi
  leaq 5440(%rsp), %rsi
  leaq 4032(%rsp), %rdx
  leaq 2272(%rsp), %rcx
  leaq 6144(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 2272(%rsp), %rdi
  leaq 1568(%rsp), %rsi
Lu_calls355:
  prefetcht1 Lu_calls355+512(%rip)
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  leaq 1568(%rsp), %rdi
  leaq 3328(%rsp), %rsi
  leaq 7200(%rsp), %rdx
  call Lu_ifma521lanes21
  leaq 4032(%rsp), %rdi
  leaq 4736(%rsp), %rsi
  leaq 2272(%rsp), %rdx
Lu_calls356:
  prefetcht1 Lu_calls356+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  lfence
  leaq 4736(%rsp), %rdi
  leaq 2624(%rsp), %rsi
  call Lu_ifma521lanes18
  leaq 2624(%rsp), %rdi
  leaq 1568(%rsp), %rsi
  leaq 4032(%rsp), %rdx
Lu_calls357:
  prefetcht1 Lu_calls357+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 4032(%rsp), %rdi
  leaq 2976(%rsp), %rsi
  leaq 4736(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 2976(%rsp), %rdi
  leaq 2624(%rsp), %rsi
  leaq 5792(%rsp), %rdx
Lu_calls358:
  prefetcht1 Lu_calls358+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 4736(%rsp), %rdi
  leaq 6496(%rsp), %rsi
  leaq 4032(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 4032(%rsp), %rdi
  leaq 3680(%rsp), %rsi
  leaq 2976(%rsp), %rdx
Lu_calls359:
  prefetcht1 Lu_calls359+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 3680(%rsp), %rdi
  leaq 6496(%rsp), %rsi
  leaq 2976(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 5440(%rsp), %rdi
  leaq 2624(%rsp), %rsi
  leaq 4736(%rsp), %rdx
Lu_calls360:
  prefetcht1 Lu_calls360+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 2624(%rsp), %rdi
  leaq 3680(%rsp), %rsi
  call Lu_ifma521lanes2
  leaq 5792(%rsp), %rdi
  leaq 1568(%rsp), %rsi
  leaq 5440(%rsp), %rdx
Lu_calls361:
  prefetcht1 Lu_calls361+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1568(%rsp), %rdi
  leaq 2624(%rsp), %rsi
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  leaq 2624(%rsp), %rdi
  leaq 5088(%rsp), %rsi
  leaq 1920(%rsp), %rdx
Lu_calls362:
  prefetcht1 Lu_calls362+512(%rip)
  call Lu_ifma521lanes21
  leaq 1920(%rsp), %rdi
  leaq 6848(%rsp), %rsi
  leaq 1568(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 6144(%rsp), %rdi
  leaq 3680(%rsp), %rsi
  leaq 1568(%rsp), %rdx
Lu_calls363:
  prefetcht1 Lu_calls363+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1568(%rsp), %rdi
  leaq 4032(%rsp), %rsi
  leaq 1920(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 3680(%rsp), %rdi
  leaq 7200(%rsp), %rsi
  leaq 4736(%rsp), %rdx
Lu_calls364:
  prefetcht1 Lu_calls364+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  lfence
  leaq 6496(%rsp), %rdi
  leaq 1568(%rsp), %rsi
  leaq 1920(%rsp), %rdx
  call Lu_ifma521lanes8
  leaq 1920(%rsp), %rdi
  leaq 3680(%rsp), %rsi
Lu_calls365:
  prefetcht1 Lu_calls365+512(%rip)
  call Lu_ifma521lanes22
  leaq 6848(%rsp), %rdi
  leaq 4032(%rsp), %rsi
  leaq 6496(%rsp), %rdx
  leaq 4384(%rsp), %rcx
  leaq 6144(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 4032(%rsp), %rdi
  leaq 2624(%rsp), %rsi
  leaq 1920(%rsp), %rdx
Lu_calls366:
  prefetcht1 Lu_calls366+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1920(%rsp), %rdi
  leaq 5440(%rsp), %rsi
  call Lu_ifma521lanes19
  leaq 2624(%rsp), %rdi
  leaq 4032(%rsp), %rsi
  leaq 2272(%rsp), %rdx
Lu_calls367:
  prefetcht1 Lu_calls367+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 2272(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  leaq 1920(%rsp), %rdi
  leaq 5792(%rsp), %rsi
  leaq 2624(%rsp), %rdx
Lu_calls368:
  prefetcht1 Lu_calls368+512(%rip)
  call Lu_ifma521lanes23
  leaq 4384(%rsp), %rdi
  leaq 6144(%rsp), %rbx
  leaq 5792(%rsp), %rsi
  leaq 2624(%rsp), %rdx
  call Lu_ifma521lanes24
  leaq 2624(%rsp), %rdi
  leaq 3328(%rsp), %rsi
Lu_calls369:
  prefetcht1 Lu_calls369+512(%rip)
  call Lu_ifma521lanes25
  leaq 3328(%rsp), %rdi
  leaq 3680(%rsp), %rsi
  leaq 4384(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 3680(%rsp), %rdi
  leaq 2272(%rsp), %rsi
Lu_calls370:
  prefetcht1 Lu_calls370+512(%rip)
  call Lu_ifma521lanes19
  leaq 4384(%rsp), %rdi
  leaq 3328(%rsp), %rsi
  leaq 2272(%rsp), %rdx
  call Lu_ifma521lanes26
  leaq 3328(%rsp), %rdi
  leaq 3680(%rsp), %rsi
  leaq 5440(%rsp), %rdx
Lu_calls371:
  prefetcht1 Lu_calls371+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 3680(%rsp), %rdi
  leaq 5088(%rsp), %rsi
  leaq 2272(%rsp), %rdx
  leaq 4032(%rsp), %rcx
  leaq 6144(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 2272(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  leaq 4384(%rsp), %rdx
  leaq 2624(%rsp), %rcx
  leaq 3328(%rsp), %r8
Lu_calls372:
  prefetcht1 Lu_calls372+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  lfence
  leaq 1920(%rsp), %rdi
  leaq 2624(%rsp), %rbx
  leaq 1568(%rsp), %rsi
  leaq 3680(%rsp), %rdx
  call Lu_ifma521lanes20
  leaq 3328(%rsp), %rdi
  leaq 6848(%rsp), %rsi
  leaq 2272(%rsp), %rdx
Lu_calls373:
  prefetcht1 Lu_calls373+512(%rip)
  call Lu_ifma521lanes21
  leaq 4032(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  leaq 1920(%rsp), %rdi
  leaq 4736(%rsp), %rsi
Lu_calls374:
  prefetcht1 Lu_calls374+512(%rip)
  call Lu_ifma521lanes19
  leaq 4384(%rsp), %rdi
  leaq 2624(%rsp), %rsi
  leaq 4032(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 2624(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  leaq 2976(%rsp), %rdx
Lu_calls375:
  prefetcht1 Lu_calls375+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1920(%rsp), %rdi
  leaq 3328(%rsp), %rsi
  leaq 4384(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 2976(%rsp), %rdi
  leaq 1568(%rsp), %rsi
  leaq 3680(%rsp), %rdx
Lu_calls376:
  prefetcht1 Lu_calls376+512(%rip)
  call Lu_ifma521lanes21
  leaq 3680(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  leaq 2624(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 2624(%rsp), %rdi
  leaq 4384(%rsp), %rbx
  leaq 3680(%rsp), %rsi
Lu_calls377:
  prefetcht1 Lu_calls377+512(%rip)
  call Lu_ifma521lanes27
  leaq 4736(%rsp), %rdi
  leaq 3680(%rsp), %rsi
  leaq 2624(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 2624(%rsp), %rdi
  leaq 4736(%rsp), %rsi
Lu_calls378:
  prefetcht1 Lu_calls378+512(%rip)
  call Lu_ifma521lanes28
  leaq 4736(%rsp), %rdi
  leaq 4384(%rsp), %rsi
  leaq 2624(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 2624(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  leaq 4736(%rsp), %rdx
Lu_calls379:
  prefetcht1 Lu_calls379+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1920(%rsp), %rdi
  leaq 2272(%rsp), %rsi
  leaq 4736(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 2272(%rsp), %rdi
  leaq 2624(%rsp), %rsi
Lu_calls380:
  prefetcht1 Lu_calls380+512(%rip)
  call Lu_ifma521lanes19
  lfence
  leaq 4384(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  call Lu_ifma521lanes22
  leaq 5088(%rsp), %rdi
  leaq 2272(%rsp), %rsi
Lu_calls381:
  prefetcht1 Lu_calls381+512(%rip)
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  leaq 2272(%rsp), %rdi
  leaq 2976(%rsp), %rsi
  leaq 4384(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 2976(%rsp), %rdi
  leaq 3328(%rsp), %rsi
  leaq 2624(%rsp), %rdx
Lu_calls382:
  prefetcht1 Lu_calls382+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 3328(%rsp), %rdi
  leaq 2272(%rsp), %rsi
  leaq 4032(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 4032(%rsp), %rdi
  leaq 6848(%rsp), %rsi
Lu_calls383:
  prefetcht1 Lu_calls383+512(%rip)
  call Lu_ifma521lanes25
  leaq 4384(%rsp), %rdi
  leaq 5440(%rsp), %rbx
  leaq 2976(%rsp), %rsi
  leaq 3328(%rsp), %rdx
  call Lu_ifma521lanes24
  leaq 5792(%rsp), %rdi
  leaq 2976(%rsp), %rsi
  leaq 3328(%rsp), %rdx
Lu_calls384:
  prefetcht1 Lu_calls384+512(%rip)
  call Lu_ifma521lanes23
  leaq 2976(%rsp), %rdi
  leaq 1568(%rsp), %rsi
  leaq 5088(%rsp), %rdx
  leaq 2272(%rsp), %rcx
  leaq 5440(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 1568(%rsp), %rdi
  leaq 1920(%rsp), %rsi
  leaq 4384(%rsp), %rdx
Lu_calls385:
  prefetcht1 Lu_calls385+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1920(%rsp), %rdi
  leaq 2976(%rsp), %rsi
  call Lu_ifma521lanes29
  leaq 2272(%rsp), %rdi
  leaq 1568(%rsp), %rsi
  leaq 5088(%rsp), %rdx
Lu_calls386:
  prefetcht1 Lu_calls386+512(%rip)
  call Lu_ifma521lanes26
  leaq 1568(%rsp), %rdi
  leaq 5088(%rsp), %rsi
  call Lu_ifma521lanes19
  leaq 2976(%rsp), %rdi
  leaq 3680(%rsp), %rsi
  leaq 4736(%rsp), %rdx
Lu_calls387:
  prefetcht1 Lu_calls387+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 3328(%rsp), %rdi
  leaq 1568(%rsp), %rsi
  leaq 2624(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 1568(%rsp), %rdi
  leaq 5792(%rsp), %rsi
  leaq 2272(%rsp), %rdx
  leaq 4032(%rsp), %rcx
  leaq 3328(%rsp), %r8
Lu_calls388:
  prefetcht1 Lu_calls388+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  lfence
  leaq 2272(%rsp), %rdi
  leaq 1568(%rsp), %rsi
  call Lu_ifma521lanes29
Lfastp521_comb_join:
  leaq 128(%rsp), %r9
  movl $2, %eax
  kmovw %eax, %k1
  vmovdqu Lu_wide+39648(%rip), %ymm6
  vmovdqu 2240(%rsp), %ymm7
  vpermt2q 2208(%rsp), %ymm6, %ymm7
  vmovdqu 2176(%rsp), %ymm8
  vpermt2q 2144(%rsp), %ymm6, %ymm8
  vmovdqu Lu_wide+39680(%rip), %ymm9
  vpermt2q %ymm8, %ymm9, %ymm7
  vmovdqu 2112(%rsp), %ymm8
  vpermt2q 2080(%rsp), %ymm6, %ymm8
  vmovdqu 2048(%rsp), %ymm10
  vpermt2q 2016(%rsp), %ymm6, %ymm10
  vpermt2q %ymm10, %ymm9, %ymm8
  vmovdqu 1984(%rsp), %ymm10
  vpermt2q 1952(%rsp), %ymm6, %ymm10
  vmovdqu 1920(%rsp), %ymm11
  vpermt2q 1920(%rsp), %ymm6, %ymm11
  vpermt2q %ymm11, %ymm9, %ymm10
  vmovdqu 2592(%rsp), %ymm11
  vpermt2q 2560(%rsp), %ymm6, %ymm11
  vmovdqu 2528(%rsp), %ymm12
  vpermt2q 2496(%rsp), %ymm6, %ymm12
  vpermt2q %ymm12, %ymm9, %ymm11
  vmovdqu 2464(%rsp), %ymm12
  vpermt2q 2432(%rsp), %ymm6, %ymm12
  vmovdqu 2400(%rsp), %ymm13
  vpermt2q 2368(%rsp), %ymm6, %ymm13
  vpermt2q %ymm13, %ymm9, %ymm12
  vmovdqu 2336(%rsp), %ymm13
  vpermt2q 2304(%rsp), %ymm6, %ymm13
  vmovdqu 2272(%rsp), %ymm14
  vpermt2q 2272(%rsp), %ymm6, %ymm14
  vpermt2q %ymm14, %ymm9, %ymm13
  vpbroadcastq Lu_constants+384(%rip), %ymm6
  vpandq %ymm6, %ymm11, %ymm9
  vmovdqu Lu_wide+36480(%rip), %ymm14
  vpandq %ymm14, %ymm12, %ymm15
  vpbroadcastq Lu_constants+288(%rip), %ymm16
  vpandq %ymm16, %ymm13, %ymm17
  valignq $3, %ymm12, %ymm13, %ymm13
  vpsrlq $48, %ymm13, %ymm13
  vpsrlq $47, %ymm11, %ymm11
  vpsrlq $47, %ymm12, %ymm0
  vpaddq %ymm13, %ymm9, %ymm1
  vpaddq %ymm11, %ymm15, %ymm2
  vpaddq %ymm0, %ymm17, %ymm0
  vmovdqu Lu_wide+39584(%rip), %ymm9
  vmovdqu 3296(%rsp), %ymm11
  vpermt2q 3264(%rsp), %ymm9, %ymm11
  vmovdqu 3232(%rsp), %ymm12
  vpermt2q 3200(%rsp), %ymm9, %ymm12
  vmovdqu Lu_wide+39616(%rip), %ymm13
  vpermt2q %ymm12, %ymm13, %ymm11
  vmovdqu 3168(%rsp), %ymm12
  vpermt2q 3136(%rsp), %ymm9, %ymm12
  vmovdqu 3104(%rsp), %ymm15
  vpermt2q 3072(%rsp), %ymm9, %ymm15
  vpermt2q %ymm15, %ymm13, %ymm12
  vmovdqu 3040(%rsp), %ymm15
  vpermt2q 3008(%rsp), %ymm9, %ymm15
  vmovdqu64 2976(%rsp), %ymm17
  vpermt2q 2976(%rsp), %ymm9, %ymm17
  vpermt2q %ymm17, %ymm13, %ymm15
  vpsllq $3, %ymm11, %ymm9
  vpsllq $3, %ymm12, %ymm11
  vpsllq $3, %ymm15, %ymm12
  vpandq %ymm6, %ymm9, %ymm13
  vpandq %ymm14, %ymm11, %ymm15
  vpandq %ymm16, %ymm12, %ymm17
  valignq $3, %ymm11, %ymm12, %ymm12
  vpsrlq $48, %ymm12, %ymm12
  vpsrlq $47, %ymm9, %ymm9
  vpsrlq $47, %ymm11, %ymm11
  vpaddq %ymm12, %ymm13, %ymm12
  vpaddq %ymm9, %ymm15, %ymm9
  vpaddq %ymm11, %ymm17, %ymm11
  vmovdqu64 %ymm12, 1280(%r9)
  vmovdqu64 %ymm9, 1312(%r9)
  vmovdqu64 %ymm11, 1344(%r9)
  vpxorq %xmm13, %xmm13, %xmm13
  vpxorq %xmm15, %xmm15, %xmm15
  valignq $3, %ymm12, %ymm9, %ymm17
  vpmadd52luq %ymm17, %ymm17, %ymm13
  vpmadd52huq %ymm17, %ymm17, %ymm15
  vpxorq %xmm18, %xmm18, %xmm18
  vpxorq %xmm19, %xmm19, %xmm19
  valignq $3, %ymm9, %ymm11, %ymm20
  vpaddq %ymm12, %ymm12, %ymm21
  valignq $3, %ymm20, %ymm21, %ymm22
  vpmadd52luq %ymm22, %ymm9, %ymm18
  vpmadd52huq %ymm22, %ymm9, %ymm19
  vpxorq %xmm23, %xmm23, %xmm23
  vpxorq %xmm24, %xmm24, %xmm24
  vpmadd52luq %ymm12, %ymm12, %ymm23
  vpmadd52huq %ymm12, %ymm12, %ymm24
  vpmadd52luq %ymm22, %ymm20, %ymm13
  vpmadd52huq %ymm22, %ymm20, %ymm15
  vpmadd52luq %ymm17, %ymm21, %ymm18
  vpmadd52huq %ymm17, %ymm21, %ymm19
  vpmadd52luq %ymm9, %ymm20, %ymm23
  vpmadd52huq %ymm9, %ymm20, %ymm24
  valignq $1, %ymm20, %ymm21, %ymm25
  valignq $2, %ymm20, %ymm21, %ymm26
  vpmadd52luq %ymm26, %ymm25, %ymm13
  vpmadd52huq %ymm26, %ymm25, %ymm15
  valignq $2, %ymm9, %ymm11, %ymm27
  vpmadd52luq %ymm25, %ymm27, %ymm18
  vpmadd52huq %ymm25, %ymm27, %ymm19
  vpmadd52luq %ymm17, %ymm25, %ymm23
  vpmadd52huq %ymm17, %ymm25, %ymm24
  vpmadd52luq %ymm27, %ymm21, %ymm13
  vpmadd52huq %ymm27, %ymm21, %ymm15
  valignq $1, %ymm9, %ymm11, %ymm11
  vpmadd52luq %ymm26, %ymm11, %ymm18
  vpmadd52huq %ymm26, %ymm11, %ymm19
  vpmadd52luq %ymm11, %ymm27, %ymm23
  vpmadd52huq %ymm11, %ymm27, %ymm24
  valignq $1, %ymm12, %ymm9, %ymm17
  vpaddq %ymm17, %ymm17, %ymm21
  vpmadd52luq %ymm11, %ymm21, %ymm13
  vpmadd52huq %ymm11, %ymm21, %ymm15
  valignq $2, %ymm12, %ymm9, %ymm11
  vpmadd52luq %ymm11, %ymm21, %ymm18
  vpmadd52huq %ymm11, %ymm21, %ymm19
  vpmadd52luq %ymm17, %ymm22, %ymm23
  vpmadd52huq %ymm17, %ymm22, %ymm24
  vpaddq %ymm11, %ymm11, %ymm12
  vpmadd52luq %ymm9, %ymm12, %ymm13
  vpmadd52huq %ymm9, %ymm12, %ymm15
  vpaddq %ymm18, %ymm18, %ymm9
  vpaddq %ymm19, %ymm19, %ymm12
  vpmadd52luq %ymm20, %ymm20, %ymm9
  vpmadd52huq %ymm20, %ymm20, %ymm12
  vpmadd52luq %ymm11, %ymm26, %ymm23
  vpmadd52huq %ymm11, %ymm26, %ymm24
  vpaddq %ymm13, %ymm13, %ymm13{%k1}
  vpaddq %ymm23, %ymm23, %ymm11
  vmovdqu64 Lu_wide+36352(%rip), %ymm17
  vmovdqa64 %ymm13, %ymm18
  vpermt2q %ymm11, %ymm17, %ymm18
  vmovdqu64 Lu_wide+36320(%rip), %ymm19
  vmovdqa64 %ymm15, %ymm20
  vpermt2q %ymm12, %ymm19, %ymm20
  vmovdqu64 Lu_wide+36384(%rip), %ymm21
  vpsllvq %ymm21, %ymm20, %ymm20
  vpaddq %ymm20, %ymm18, %ymm18
  vmovdqa64 %ymm9, %ymm20
  vpermt2q %ymm11, %ymm19, %ymm20
  vpermt2q %ymm24, %ymm17, %ymm15
  vmovdqu Lu_wide+36448(%rip), %ymm11
  vpsllvq %ymm11, %ymm15, %ymm15
  vpaddq %ymm15, %ymm20, %ymm15
  vmovdqu64 Lu_wide+36416(%rip), %ymm20
  vpermt2q %ymm13, %ymm20, %ymm9
  vpermt2q %ymm24, %ymm19, %ymm12
  vpsllvq %ymm11, %ymm12, %ymm12
  vpaddq %ymm12, %ymm9, %ymm9
  vpandq %ymm6, %ymm18, %ymm12
  vpandq %ymm14, %ymm15, %ymm13
  vpandq %ymm16, %ymm9, %ymm22
  valignq $3, %ymm15, %ymm9, %ymm9
  vpsrlq $48, %ymm9, %ymm9
  vpsrlq $47, %ymm18, %ymm18
  vpsrlq $47, %ymm15, %ymm15
  vpaddq %ymm9, %ymm12, %ymm9
  vpaddq %ymm18, %ymm13, %ymm12
  vpaddq %ymm15, %ymm22, %ymm13
  vpxorq %xmm15, %xmm15, %xmm15
  vpxorq %xmm18, %xmm18, %xmm18
  valignq $3, %ymm9, %ymm12, %ymm22
  vpmadd52luq %ymm22, %ymm22, %ymm15
  vpmadd52huq %ymm22, %ymm22, %ymm18
  vpxorq %xmm23, %xmm23, %xmm23
  vpxorq %xmm24, %xmm24, %xmm24
  valignq $3, %ymm12, %ymm13, %ymm25
  vpaddq %ymm9, %ymm9, %ymm26
  valignq $3, %ymm25, %ymm26, %ymm27
  vpmadd52luq %ymm27, %ymm12, %ymm23
  vpmadd52huq %ymm27, %ymm12, %ymm24
  vpxorq %xmm28, %xmm28, %xmm28
  vpxorq %xmm29, %xmm29, %xmm29
  vpmadd52luq %ymm9, %ymm9, %ymm28
  vpmadd52huq %ymm9, %ymm9, %ymm29
  vpmadd52luq %ymm27, %ymm25, %ymm15
  vpmadd52huq %ymm27, %ymm25, %ymm18
  vpmadd52luq %ymm22, %ymm26, %ymm23
  vpmadd52huq %ymm22, %ymm26, %ymm24
  vpmadd52luq %ymm12, %ymm25, %ymm28
  vpmadd52huq %ymm12, %ymm25, %ymm29
  valignq $1, %ymm25, %ymm26, %ymm30
  valignq $2, %ymm25, %ymm26, %ymm31
  vpmadd52luq %ymm31, %ymm30, %ymm15
  vpmadd52huq %ymm31, %ymm30, %ymm18
  valignq $2, %ymm12, %ymm13, %ymm5
  vpmadd52luq %ymm30, %ymm5, %ymm23
  vpmadd52huq %ymm30, %ymm5, %ymm24
  vpmadd52luq %ymm22, %ymm30, %ymm28
  vpmadd52huq %ymm22, %ymm30, %ymm29
  vpmadd52luq %ymm5, %ymm26, %ymm15
  vpmadd52huq %ymm5, %ymm26, %ymm18
  valignq $1, %ymm12, %ymm13, %ymm13
  vpmadd52luq %ymm31, %ymm13, %ymm23
  vpmadd52huq %ymm31, %ymm13, %ymm24
  vpmadd52luq %ymm13, %ymm5, %ymm28
  vpmadd52huq %ymm13, %ymm5, %ymm29
  valignq $1, %ymm9, %ymm12, %ymm22
  vpaddq %ymm22, %ymm22, %ymm26
  vpmadd52luq %ymm13, %ymm26, %ymm15
  vpmadd52huq %ymm13, %ymm26, %ymm18
  valignq $2, %ymm9, %ymm12, %ymm9
  vpmadd52luq %ymm9, %ymm26, %ymm23
  vpmadd52huq %ymm9, %ymm26, %ymm24
  vpmadd52luq %ymm22, %ymm27, %ymm28
  vpmadd52huq %ymm22, %ymm27, %ymm29
  vpaddq %ymm9, %ymm9, %ymm13
  vpmadd52luq %ymm12, %ymm13, %ymm15
  vpmadd52huq %ymm12, %ymm13, %ymm18
  vpaddq %ymm23, %ymm23, %ymm12
  vpaddq %ymm24, %ymm24, %ymm13
  vpmadd52luq %ymm25, %ymm25, %ymm12
  vpmadd52huq %ymm25, %ymm25, %ymm13
  vpmadd52luq %ymm9, %ymm31, %ymm28
  vpmadd52huq %ymm9, %ymm31, %ymm29
  vpaddq %ymm15, %ymm15, %ymm15{%k1}
  vpaddq %ymm28, %ymm28, %ymm9
  vmovdqa64 %ymm15, %ymm22
  vpermt2q %ymm9, %ymm17, %ymm22
  vmovdqa64 %ymm18, %ymm23
  vpermt2q %ymm13, %ymm19, %ymm23
  vpsllvq %ymm21, %ymm23, %ymm23
  vpaddq %ymm23, %ymm22, %ymm22
  vmovdqa64 %ymm12, %ymm23
  vpermt2q %ymm9, %ymm19, %ymm23
  vpermt2q %ymm29, %ymm17, %ymm18
  vpsllvq %ymm11, %ymm18, %ymm9
  vpaddq %ymm9, %ymm23, %ymm9
  vpermt2q %ymm15, %ymm20, %ymm12
  vpermt2q %ymm29, %ymm19, %ymm13
  vpsllvq %ymm11, %ymm13, %ymm13
  vpaddq %ymm13, %ymm12, %ymm12
  vpandq %ymm6, %ymm22, %ymm6
  vpandq %ymm14, %ymm9, %ymm13
  vpandq %ymm16, %ymm12, %ymm14
  valignq $3, %ymm9, %ymm12, %ymm12
  vpsrlq $48, %ymm12, %ymm12
  vpsrlq $47, %ymm22, %ymm15
  vpsrlq $47, %ymm9, %ymm9
  vpaddq %ymm12, %ymm6, %ymm6
  vpaddq %ymm15, %ymm13, %ymm12
  vpaddq %ymm9, %ymm14, %ymm9
  vmovdqu64 %ymm7, 128(%r9)
  vmovdqu64 %ymm8, 160(%r9)
  vmovdqu64 %ymm10, 192(%r9)
  vmovdqu64 %ymm7, 512(%r9)
  vmovdqu64 %ymm8, 544(%r9)
  vmovdqu64 %ymm10, 576(%r9)
  vmovdqu64 %ymm1, 224(%r9)
  vmovdqu64 %ymm2, 256(%r9)
  vmovdqu64 %ymm0, 288(%r9)
  vpbroadcastq Lu_constants+336(%rip), %ymm13
  vmovdqu64 %ymm13, 320(%r9)
  vmovdqu64 %ymm13, 352(%r9)
  vmovdqu Lu_wide+47456(%rip), %ymm13
  vmovdqu64 %ymm13, 384(%r9)
  vpxorq %xmm13, %xmm13, %xmm13
  vpxorq %xmm14, %xmm14, %xmm14
  valignq $3, %ymm1, %ymm2, %ymm15
  vpmadd52luq %ymm15, %ymm15, %ymm13
  vpmadd52huq %ymm15, %ymm15, %ymm14
  vpxorq %xmm16, %xmm16, %xmm16
  vpxorq %xmm18, %xmm18, %xmm18
  valignq $3, %ymm2, %ymm0, %ymm22
  vpaddq %ymm1, %ymm1, %ymm23
  valignq $3, %ymm22, %ymm23, %ymm24
  vpmadd52luq %ymm24, %ymm2, %ymm16
  vpmadd52huq %ymm24, %ymm2, %ymm18
  vpxorq %xmm25, %xmm25, %xmm25
  vpxorq %xmm26, %xmm26, %xmm26
  vpmadd52luq %ymm1, %ymm1, %ymm25
  vpmadd52huq %ymm1, %ymm1, %ymm26
  vpmadd52luq %ymm24, %ymm22, %ymm13
  vpmadd52huq %ymm24, %ymm22, %ymm14
  vpmadd52luq %ymm15, %ymm23, %ymm16
  vpmadd52huq %ymm15, %ymm23, %ymm18
  vpmadd52luq %ymm2, %ymm22, %ymm25
  vpmadd52huq %ymm2, %ymm22, %ymm26
  valignq $1, %ymm22, %ymm23, %ymm27
  valignq $2, %ymm22, %ymm23, %ymm28
  vpmadd52luq %ymm28, %ymm27, %ymm13
  vpmadd52huq %ymm28, %ymm27, %ymm14
  valignq $2, %ymm2, %ymm0, %ymm29
  vpmadd52luq %ymm27, %ymm29, %ymm16
  vpmadd52huq %ymm27, %ymm29, %ymm18
  vpmadd52luq %ymm15, %ymm27, %ymm25
  vpmadd52huq %ymm15, %ymm27, %ymm26
  vpmadd52luq %ymm29, %ymm23, %ymm13
  vpmadd52huq %ymm29, %ymm23, %ymm14
  valignq $1, %ymm2, %ymm0, %ymm15
  vpmadd52luq %ymm28, %ymm15, %ymm16
  vpmadd52huq %ymm28, %ymm15, %ymm18
  vpmadd52luq %ymm15, %ymm29, %ymm25
  vpmadd52huq %ymm15, %ymm29, %ymm26
  valignq $1, %ymm1, %ymm2, %ymm23
  vpaddq %ymm23, %ymm23, %ymm27
  vpmadd52luq %ymm15, %ymm27, %ymm13
  vpmadd52huq %ymm15, %ymm27, %ymm14
  valignq $2, %ymm1, %ymm2, %ymm15
  vpmadd52luq %ymm15, %ymm27, %ymm16
  vpmadd52huq %ymm15, %ymm27, %ymm18
  vpmadd52luq %ymm23, %ymm24, %ymm25
  vpmadd52huq %ymm23, %ymm24, %ymm26
  vpaddq %ymm15, %ymm15, %ymm23
  vpmadd52luq %ymm2, %ymm23, %ymm13
  vpmadd52huq %ymm2, %ymm23, %ymm14
  vpaddq %ymm16, %ymm16, %ymm16
  vpaddq %ymm18, %ymm18, %ymm18
  vpmadd52luq %ymm22, %ymm22, %ymm16
  vpmadd52huq %ymm22, %ymm22, %ymm18
  vpmadd52luq %ymm15, %ymm28, %ymm25
  vpmadd52huq %ymm15, %ymm28, %ymm26
  vpaddq %ymm13, %ymm13, %ymm13{%k1}
  vpaddq %ymm25, %ymm25, %ymm15
  vmovdqa64 %ymm13, %ymm22
  vpermt2q %ymm15, %ymm17, %ymm22
  vmovdqa64 %ymm14, %ymm23
  vpermt2q %ymm18, %ymm19, %ymm23
  vpsllvq %ymm21, %ymm23, %ymm21
  vpaddq %ymm21, %ymm22, %ymm21
  vmovdqa64 %ymm16, %ymm22
  vpermt2q %ymm15, %ymm19, %ymm22
  vpermt2q %ymm26, %ymm17, %ymm14
  vpsllvq %ymm11, %ymm14, %ymm14
  vpaddq %ymm14, %ymm22, %ymm14
  vpermt2q %ymm13, %ymm20, %ymm16
  vpermt2q %ymm26, %ymm19, %ymm18
  vpsllvq %ymm11, %ymm18, %ymm11
  vpaddq %ymm11, %ymm16, %ymm11
  vpaddq %ymm6, %ymm21, %ymm13
  vpaddq %ymm12, %ymm14, %ymm14
  vpaddq %ymm9, %ymm11, %ymm11
  vpaddq %ymm6, %ymm6, %ymm6
  vpaddq %ymm12, %ymm12, %ymm12
  vpaddq %ymm9, %ymm9, %ymm9
  vpaddq %ymm6, %ymm13, %ymm6
  vpaddq %ymm12, %ymm14, %ymm12
  vpaddq %ymm9, %ymm11, %ymm9
  vmovdqu64 %ymm6, 608(%r9)
  vmovdqu64 %ymm12, 640(%r9)
  vmovdqu64 %ymm9, 672(%r9)
  vpaddq %ymm7, %ymm7, %ymm6
  vpaddq %ymm8, %ymm8, %ymm9
  vpaddq %ymm10, %ymm10, %ymm3
  vpaddq %ymm7, %ymm6, %ymm4
  vpaddq %ymm8, %ymm9, %ymm5
  vpaddq %ymm10, %ymm3, %ymm3
  vmovdqa64 %ymm0, %ymm6
  vmovdqa64 %ymm1, %ymm0
  vmovdqa64 %ymm3, %ymm1
  vmovdqa64 %ymm4, %ymm3
  vmovdqa64 %ymm1, %ymm4
  vmovdqa64 %ymm2, %ymm1
  vmovdqa64 %ymm4, %ymm2
  vmovdqa64 %ymm5, %ymm4
  vmovdqa64 %ymm2, %ymm5
  vmovdqa64 %ymm6, %ymm2
  leaq 1936(%rsp), %rsi
  leaq 2288(%rsp), %rdx
  movl $3, %ecx
Lfastp521_comb_lane:
  movl $2, %ebx
  call Lu_ifma521double
  vmovdqu 0(%rsi), %xmm6
  vmovdqu %xmm6, 896(%r9)
  vmovdqu 32(%rsi), %xmm6
  vmovdqu %xmm6, 912(%r9)
  vmovdqu 64(%rsi), %xmm6
  vmovdqu %xmm6, 928(%r9)
  vmovdqu 96(%rsi), %xmm6
  vmovdqu %xmm6, 944(%r9)
  vmovdqu 128(%rsi), %xmm6
  vmovdqu %xmm6, 960(%r9)
  vmovdqu 160(%rsi), %xmm6
  vmovdqu %xmm6, 976(%r9)
  vmovdqu 192(%rsi), %xmm6
  vmovdqu %xmm6, 992(%r9)
  vmovdqu 224(%rsi), %xmm6
  vmovdqu %xmm6, 1008(%r9)
  vmovdqu 256(%rsi), %xmm6
  vmovdqu %xmm6, 1024(%r9)
  vmovdqu 288(%rsi), %xmm6
  vmovdqu %xmm6, 1040(%r9)
  vmovdqu 320(%rsi), %xmm6
  vmovdqu %xmm6, 1056(%r9)
  vmovdqu 0(%rdx), %xmm6
  vmovdqu %xmm6, 1072(%r9)
  vmovdqu 32(%rdx), %xmm6
  vmovdqu %xmm6, 1088(%r9)
  vmovdqu 64(%rdx), %xmm6
  vmovdqu %xmm6, 1104(%r9)
  vmovdqu 96(%rdx), %xmm6
  vmovdqu %xmm6, 1120(%r9)
  vmovdqu 128(%rdx), %xmm6
  vmovdqu %xmm6, 1136(%r9)
  vmovdqu 160(%rdx), %xmm6
  vmovdqu %xmm6, 1152(%r9)
  vmovdqu 192(%rdx), %xmm6
  vmovdqu %xmm6, 1168(%r9)
  vmovdqu 224(%rdx), %xmm6
  vmovdqu %xmm6, 1184(%r9)
  vmovdqu 256(%rdx), %xmm6
  vmovdqu %xmm6, 1200(%r9)
  vmovdqu 288(%rdx), %xmm6
  vmovdqu %xmm6, 1216(%r9)
  vmovdqu 320(%rdx), %xmm6
  vmovdqu %xmm6, 1232(%r9)
  call Lu_ifma521add
  subq $8, %rsi
  subq $8, %rdx
  decl %ecx
  jne Lfastp521_comb_lane
  vpxorq %xmm3, %xmm3, %xmm3
  vmovdqu 320(%r9), %ymm4
  vpbroadcastq 1360(%r9), %ymm5
  vpmadd52luq %ymm5, %ymm4, %ymm3
  vpxorq %xmm6, %xmm6, %xmm6
  vpmadd52huq %ymm5, %ymm4, %ymm6
  vpxorq %xmm7, %xmm7, %xmm7
  vpbroadcastq 1304(%r9), %ymm8
  vpmadd52luq %ymm8, %ymm4, %ymm7
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52huq %ymm8, %ymm4, %ymm9
  vpxorq %xmm10, %xmm10, %xmm10
  vpbroadcastq 1336(%r9), %ymm11
  vpmadd52luq %ymm11, %ymm4, %ymm10
  vpxorq %xmm12, %xmm12, %xmm12
  vpmadd52huq %ymm11, %ymm4, %ymm12
  vpxorq %xmm13, %xmm13, %xmm13
  vmovdqu 384(%r9), %ymm14
  vmovdqu 352(%r9), %ymm15
  valignq $3, %ymm15, %ymm14, %ymm16
  vpaddq %ymm4, %ymm4, %ymm17
  valignq $1, %ymm16, %ymm17, %ymm18
  vpbroadcastq 1296(%r9), %ymm19
  vpmadd52luq %ymm19, %ymm18, %ymm13
  vpxorq %xmm20, %xmm20, %xmm20
  vpmadd52huq %ymm19, %ymm18, %ymm20
  vpxorq %xmm21, %xmm21, %xmm21
  vpbroadcastq 1328(%r9), %ymm22
  vpmadd52luq %ymm22, %ymm18, %ymm21
  vpxorq %xmm23, %xmm23, %xmm23
  vpmadd52huq %ymm22, %ymm18, %ymm23
  vpxorq %xmm24, %xmm24, %xmm24
  vpmadd52luq %ymm5, %ymm18, %ymm24
  vpxorq %xmm25, %xmm25, %xmm25
  vpmadd52huq %ymm5, %ymm18, %ymm25
  valignq $1, %ymm4, %ymm15, %ymm18
  vpbroadcastq 1352(%r9), %ymm26
  vpmadd52luq %ymm26, %ymm18, %ymm3
  vpmadd52huq %ymm26, %ymm18, %ymm6
  vpmadd52luq %ymm19, %ymm18, %ymm7
  vpmadd52huq %ymm19, %ymm18, %ymm9
  vpmadd52luq %ymm22, %ymm18, %ymm10
  vpmadd52huq %ymm22, %ymm18, %ymm12
  valignq $2, %ymm16, %ymm17, %ymm18
  vpbroadcastq 1288(%r9), %ymm27
  vpmadd52luq %ymm27, %ymm18, %ymm13
  vpmadd52huq %ymm27, %ymm18, %ymm20
  vpbroadcastq 1320(%r9), %ymm28
  vpmadd52luq %ymm28, %ymm18, %ymm21
  vpmadd52huq %ymm28, %ymm18, %ymm23
  vpmadd52luq %ymm26, %ymm18, %ymm24
  vpmadd52huq %ymm26, %ymm18, %ymm25
  valignq $2, %ymm4, %ymm15, %ymm18
  vpbroadcastq 1344(%r9), %ymm29
  vpmadd52luq %ymm29, %ymm18, %ymm3
  vpmadd52huq %ymm29, %ymm18, %ymm6
  vpmadd52luq %ymm27, %ymm18, %ymm7
  vpmadd52huq %ymm27, %ymm18, %ymm9
  vpmadd52luq %ymm28, %ymm18, %ymm10
  vpmadd52huq %ymm28, %ymm18, %ymm12
  valignq $3, %ymm16, %ymm17, %ymm17
  vpbroadcastq 1280(%r9), %ymm18
  vpmadd52luq %ymm18, %ymm17, %ymm13
  vpmadd52huq %ymm18, %ymm17, %ymm20
  vpbroadcastq 1312(%r9), %ymm30
  vpmadd52luq %ymm30, %ymm17, %ymm21
  vpmadd52huq %ymm30, %ymm17, %ymm23
  vpmadd52luq %ymm29, %ymm17, %ymm24
  vpmadd52huq %ymm29, %ymm17, %ymm25
  valignq $3, %ymm4, %ymm15, %ymm4
  vpmadd52luq %ymm11, %ymm4, %ymm3
  vpmadd52huq %ymm11, %ymm4, %ymm6
  vpmadd52luq %ymm18, %ymm4, %ymm7
  vpaddq %ymm7, %ymm7, %ymm7
  vpmadd52huq %ymm18, %ymm4, %ymm9
  vpaddq %ymm9, %ymm9, %ymm9
  vpmadd52luq %ymm30, %ymm4, %ymm10
  vpmadd52huq %ymm30, %ymm4, %ymm12
  vpmadd52luq %ymm22, %ymm15, %ymm13
  vpmadd52huq %ymm22, %ymm15, %ymm20
  vpmadd52luq %ymm5, %ymm15, %ymm21
  vpmadd52huq %ymm5, %ymm15, %ymm23
  vpmadd52luq %ymm8, %ymm15, %ymm10
  vpmadd52huq %ymm8, %ymm15, %ymm12
  valignq $1, %ymm15, %ymm14, %ymm4
  vpmadd52luq %ymm28, %ymm4, %ymm3
  vpmadd52huq %ymm28, %ymm4, %ymm6
  vpmadd52luq %ymm26, %ymm4, %ymm21
  vpmadd52huq %ymm26, %ymm4, %ymm23
  vpmadd52luq %ymm19, %ymm4, %ymm10
  vpmadd52huq %ymm19, %ymm4, %ymm12
  valignq $2, %ymm15, %ymm14, %ymm4
  vpmadd52luq %ymm30, %ymm4, %ymm13
  vpmadd52huq %ymm30, %ymm4, %ymm20
  vpmadd52luq %ymm29, %ymm4, %ymm21
  vpmadd52huq %ymm29, %ymm4, %ymm23
  vpmadd52luq %ymm27, %ymm4, %ymm10
  vpmadd52huq %ymm27, %ymm4, %ymm12
  vpmadd52luq %ymm8, %ymm16, %ymm3
  vpmadd52huq %ymm8, %ymm16, %ymm6
  vpmadd52luq %ymm11, %ymm16, %ymm21
  vpmadd52huq %ymm11, %ymm16, %ymm23
  vpmadd52luq %ymm18, %ymm16, %ymm10
  vpaddq %ymm10, %ymm10, %ymm4
  vpmadd52huq %ymm18, %ymm16, %ymm12
  vpaddq %ymm12, %ymm12, %ymm5
  vpaddq %ymm13, %ymm3, %ymm3
  vpaddq %ymm7, %ymm21, %ymm7
  vpaddq %ymm4, %ymm24, %ymm4
  vpaddq %ymm20, %ymm6, %ymm6
  vpaddq %ymm9, %ymm23, %ymm8
  vpaddq %ymm5, %ymm25, %ymm5
  valignq $3, %ymm8, %ymm5, %ymm5
  vpsllq $4, %ymm5, %ymm5
  vpsllq $5, %ymm6, %ymm6
  vpsllq $5, %ymm8, %ymm8
  vpaddq %ymm5, %ymm3, %ymm3
  vpaddq %ymm6, %ymm7, %ymm5
  vpaddq %ymm8, %ymm4, %ymm4
  vpbroadcastq Lu_constants+384(%rip), %ymm6
  vpandq %ymm6, %ymm3, %ymm7
  vmovdqu Lu_wide+36480(%rip), %ymm8
  vpandq %ymm8, %ymm5, %ymm9
  vpbroadcastq Lu_constants+288(%rip), %ymm10
  vpandq %ymm10, %ymm4, %ymm11
  valignq $3, %ymm5, %ymm4, %ymm4
  vpsrlq $48, %ymm4, %ymm4
  vpsrlq $47, %ymm3, %ymm3
  vpsrlq $47, %ymm5, %ymm5
  vpaddq %ymm4, %ymm7, %ymm4
  vpaddq %ymm3, %ymm9, %ymm3
  vpaddq %ymm5, %ymm11, %ymm5
  vmovdqu64 %ymm4, 704(%r9)
  vmovdqu64 %ymm3, 736(%r9)
  vmovdqu64 %ymm5, 768(%r9)
  vpxorq %xmm7, %xmm7, %xmm7
  vmovdqu 128(%r9), %ymm9
  vpbroadcastq 784(%r9), %ymm11
  vpmadd52luq %ymm11, %ymm9, %ymm7
  vpxorq %xmm12, %xmm12, %xmm12
  vpmadd52huq %ymm11, %ymm9, %ymm12
  vpxorq %xmm13, %xmm13, %xmm13
  vpbroadcastq 728(%r9), %ymm14
  vpmadd52luq %ymm14, %ymm9, %ymm13
  vpxorq %xmm15, %xmm15, %xmm15
  vpmadd52huq %ymm14, %ymm9, %ymm15
  vpxorq %xmm16, %xmm16, %xmm16
  vpbroadcastq 760(%r9), %ymm17
  vpmadd52luq %ymm17, %ymm9, %ymm16
  vpxorq %xmm18, %xmm18, %xmm18
  vpmadd52huq %ymm17, %ymm9, %ymm18
  vpxorq %xmm19, %xmm19, %xmm19
  vmovdqu64 192(%r9), %ymm20
  vmovdqu64 160(%r9), %ymm21
  valignq $3, %ymm21, %ymm20, %ymm22
  vpaddq %ymm9, %ymm9, %ymm23
  valignq $1, %ymm22, %ymm23, %ymm24
  vpbroadcastq 720(%r9), %ymm25
  vpmadd52luq %ymm25, %ymm24, %ymm19
  vpxorq %xmm26, %xmm26, %xmm26
  vpmadd52huq %ymm25, %ymm24, %ymm26
  vpxorq %xmm27, %xmm27, %xmm27
  vpbroadcastq 752(%r9), %ymm28
  vpmadd52luq %ymm28, %ymm24, %ymm27
  vpxorq %xmm29, %xmm29, %xmm29
  vpmadd52huq %ymm28, %ymm24, %ymm29
  vpxorq %xmm30, %xmm30, %xmm30
  vpmadd52luq %ymm11, %ymm24, %ymm30
  vpxorq %xmm31, %xmm31, %xmm31
  vpmadd52huq %ymm11, %ymm24, %ymm31
  valignq $1, %ymm9, %ymm21, %ymm24
  vmovdqu %ymm1, 2432(%r14)
  vpbroadcastq 776(%r9), %ymm1
  vpmadd52luq %ymm1, %ymm24, %ymm7
  vpmadd52huq %ymm1, %ymm24, %ymm12
  vpmadd52luq %ymm25, %ymm24, %ymm13
  vpmadd52huq %ymm25, %ymm24, %ymm15
  vpmadd52luq %ymm28, %ymm24, %ymm16
  vpmadd52huq %ymm28, %ymm24, %ymm18
  valignq $2, %ymm22, %ymm23, %ymm24
  vmovdqu %ymm0, 2464(%r14)
  vpbroadcastq 712(%r9), %ymm0
  vpmadd52luq %ymm0, %ymm24, %ymm19
  vpmadd52huq %ymm0, %ymm24, %ymm26
  vmovdqu %ymm2, 2496(%r14)
  vpbroadcastq 744(%r9), %ymm2
  vpmadd52luq %ymm2, %ymm24, %ymm27
  vpmadd52huq %ymm2, %ymm24, %ymm29
  vpmadd52luq %ymm1, %ymm24, %ymm30
  vpmadd52huq %ymm1, %ymm24, %ymm31
  valignq $2, %ymm9, %ymm21, %ymm24
  vmovdqu %ymm5, 2528(%r14)
  vpbroadcastq 768(%r9), %ymm5
  vpmadd52luq %ymm5, %ymm24, %ymm7
  vpmadd52huq %ymm5, %ymm24, %ymm12
  vpmadd52luq %ymm0, %ymm24, %ymm13
  vpmadd52huq %ymm0, %ymm24, %ymm15
  vpmadd52luq %ymm2, %ymm24, %ymm16
  vpmadd52huq %ymm2, %ymm24, %ymm18
  valignq $3, %ymm22, %ymm23, %ymm23
  vpbroadcastq 704(%r9), %ymm24
  vpmadd52luq %ymm24, %ymm23, %ymm19
  vpmadd52huq %ymm24, %ymm23, %ymm26
  vmovdqu %ymm3, 2560(%r14)
  vpbroadcastq 736(%r9), %ymm3
  vpmadd52luq %ymm3, %ymm23, %ymm27
  vpmadd52huq %ymm3, %ymm23, %ymm29
  vpmadd52luq %ymm5, %ymm23, %ymm30
  vpmadd52huq %ymm5, %ymm23, %ymm31
  valignq $3, %ymm9, %ymm21, %ymm9
  vpmadd52luq %ymm17, %ymm9, %ymm7
  vpmadd52huq %ymm17, %ymm9, %ymm12
  vpmadd52luq %ymm24, %ymm9, %ymm13
  vpaddq %ymm13, %ymm13, %ymm13
  vpmadd52huq %ymm24, %ymm9, %ymm15
  vpaddq %ymm15, %ymm15, %ymm15
  vpmadd52luq %ymm3, %ymm9, %ymm16
  vpmadd52huq %ymm3, %ymm9, %ymm18
  vpmadd52luq %ymm28, %ymm21, %ymm19
  vpmadd52huq %ymm28, %ymm21, %ymm26
  vpmadd52luq %ymm11, %ymm21, %ymm27
  vpmadd52huq %ymm11, %ymm21, %ymm29
  vpmadd52luq %ymm14, %ymm21, %ymm16
  vpmadd52huq %ymm14, %ymm21, %ymm18
  valignq $1, %ymm21, %ymm20, %ymm9
  vpmadd52luq %ymm2, %ymm9, %ymm7
  vpmadd52huq %ymm2, %ymm9, %ymm12
  vpmadd52luq %ymm1, %ymm9, %ymm27
  vpmadd52huq %ymm1, %ymm9, %ymm29
  vpmadd52luq %ymm25, %ymm9, %ymm16
  vpmadd52huq %ymm25, %ymm9, %ymm18
  valignq $2, %ymm21, %ymm20, %ymm9
  vpmadd52luq %ymm3, %ymm9, %ymm19
  vpmadd52huq %ymm3, %ymm9, %ymm26
  vpmadd52luq %ymm5, %ymm9, %ymm27
  vpmadd52huq %ymm5, %ymm9, %ymm29
  vpmadd52luq %ymm0, %ymm9, %ymm16
  vpmadd52huq %ymm0, %ymm9, %ymm18
  vpmadd52luq %ymm14, %ymm22, %ymm7
  vpmadd52huq %ymm14, %ymm22, %ymm12
  vpmadd52luq %ymm17, %ymm22, %ymm27
  vpmadd52huq %ymm17, %ymm22, %ymm29
  vpmadd52luq %ymm24, %ymm22, %ymm16
  vpaddq %ymm16, %ymm16, %ymm9
  vpmadd52huq %ymm24, %ymm22, %ymm18
  vpaddq %ymm18, %ymm18, %ymm16
  vpaddq %ymm19, %ymm7, %ymm7
  vpaddq %ymm13, %ymm27, %ymm13
  vpaddq %ymm9, %ymm30, %ymm9
  vpaddq %ymm26, %ymm12, %ymm12
  vpaddq %ymm15, %ymm29, %ymm15
  vpaddq %ymm16, %ymm31, %ymm16
  valignq $3, %ymm15, %ymm16, %ymm16
  vpsllq $4, %ymm16, %ymm16
  vpsllq $5, %ymm12, %ymm12
  vpsllq $5, %ymm15, %ymm15
  vpaddq %ymm16, %ymm7, %ymm7
  vpaddq %ymm12, %ymm13, %ymm12
  vpaddq %ymm15, %ymm9, %ymm9
  vpaddq %ymm7, %ymm7, %ymm7
  vpaddq %ymm12, %ymm12, %ymm12
  vpaddq %ymm9, %ymm9, %ymm9
  vpandq %ymm6, %ymm7, %ymm13
  vpandq %ymm8, %ymm12, %ymm15
  vpandq %ymm10, %ymm9, %ymm16
  valignq $3, %ymm12, %ymm9, %ymm9
  vpsrlq $48, %ymm9, %ymm9
  vpsrlq $47, %ymm7, %ymm7
  vpsrlq $47, %ymm12, %ymm12
  vpaddq %ymm9, %ymm13, %ymm9
  vpaddq %ymm7, %ymm15, %ymm7
  vpaddq %ymm12, %ymm16, %ymm12
  vpxorq %xmm13, %xmm13, %xmm13
  vpxorq %xmm15, %xmm15, %xmm15
  vmovdqu64 2560(%r14), %ymm16
  valignq $3, %ymm4, %ymm16, %ymm18
  vpmadd52luq %ymm18, %ymm18, %ymm13
  vpmadd52huq %ymm18, %ymm18, %ymm15
  vpxorq %xmm19, %xmm19, %xmm19
  vpxorq %xmm20, %xmm20, %xmm20
  vmovdqu64 2528(%r14), %ymm21
  valignq $3, %ymm16, %ymm21, %ymm22
  vpaddq %ymm4, %ymm4, %ymm23
  valignq $3, %ymm22, %ymm23, %ymm26
  vpmadd52luq %ymm26, %ymm16, %ymm19
  vpmadd52huq %ymm26, %ymm16, %ymm20
  vpxorq %xmm27, %xmm27, %xmm27
  vpxorq %xmm29, %xmm29, %xmm29
  vpmadd52luq %ymm4, %ymm4, %ymm27
  vpmadd52huq %ymm4, %ymm4, %ymm29
  vpmadd52luq %ymm26, %ymm22, %ymm13
  vpmadd52huq %ymm26, %ymm22, %ymm15
  vpmadd52luq %ymm18, %ymm23, %ymm19
  vpmadd52huq %ymm18, %ymm23, %ymm20
  vpmadd52luq %ymm16, %ymm22, %ymm27
  vpmadd52huq %ymm16, %ymm22, %ymm29
  valignq $1, %ymm22, %ymm23, %ymm30
  valignq $2, %ymm22, %ymm23, %ymm31
  vpmadd52luq %ymm31, %ymm30, %ymm13
  vpmadd52huq %ymm31, %ymm30, %ymm15
  vmovdqu %ymm7, 2592(%r14)
  valignq $2, %ymm16, %ymm21, %ymm7
  vpmadd52luq %ymm30, %ymm7, %ymm19
  vpmadd52huq %ymm30, %ymm7, %ymm20
  vpmadd52luq %ymm18, %ymm30, %ymm27
  vpmadd52huq %ymm18, %ymm30, %ymm29
  vpmadd52luq %ymm7, %ymm23, %ymm13
  vpmadd52huq %ymm7, %ymm23, %ymm15
  valignq $1, %ymm16, %ymm21, %ymm18
  vpmadd52luq %ymm31, %ymm18, %ymm19
  vpmadd52huq %ymm31, %ymm18, %ymm20
  vpmadd52luq %ymm18, %ymm7, %ymm27
  vpmadd52huq %ymm18, %ymm7, %ymm29
  valignq $1, %ymm4, %ymm16, %ymm7
  vpaddq %ymm7, %ymm7, %ymm21
  vpmadd52luq %ymm18, %ymm21, %ymm13
  vpmadd52huq %ymm18, %ymm21, %ymm15
  valignq $2, %ymm4, %ymm16, %ymm4
  vpmadd52luq %ymm4, %ymm21, %ymm19
  vpmadd52huq %ymm4, %ymm21, %ymm20
  vpmadd52luq %ymm7, %ymm26, %ymm27
  vpmadd52huq %ymm7, %ymm26, %ymm29
  vpaddq %ymm4, %ymm4, %ymm7
  vpmadd52luq %ymm16, %ymm7, %ymm13
  vpmadd52huq %ymm16, %ymm7, %ymm15
  vpaddq %ymm19, %ymm19, %ymm7
  vpaddq %ymm20, %ymm20, %ymm16
  vpmadd52luq %ymm22, %ymm22, %ymm7
  vpmadd52huq %ymm22, %ymm22, %ymm16
  vpmadd52luq %ymm4, %ymm31, %ymm27
  vpmadd52huq %ymm4, %ymm31, %ymm29
  vpaddq %ymm13, %ymm13, %ymm13{%k1}
  vpaddq %ymm27, %ymm27, %ymm4
  vmovdqu64 Lu_wide+36352(%rip), %ymm18
  vmovdqa64 %ymm13, %ymm19
  vpermt2q %ymm4, %ymm18, %ymm19
  vmovdqu64 Lu_wide+36320(%rip), %ymm20
  vmovdqa64 %ymm15, %ymm21
  vpermt2q %ymm16, %ymm20, %ymm21
  vpsllvq Lu_wide+36384(%rip), %ymm21, %ymm21
  vpaddq %ymm21, %ymm19, %ymm19
  vmovdqa64 %ymm7, %ymm21
  vpermt2q %ymm4, %ymm20, %ymm21
  vpermt2q %ymm29, %ymm18, %ymm15
  vmovdqu Lu_wide+36448(%rip), %ymm4
  vpsllvq %ymm4, %ymm15, %ymm15
  vpaddq %ymm15, %ymm21, %ymm15
  vmovdqu64 Lu_wide+36416(%rip), %ymm18
  vpermt2q %ymm13, %ymm18, %ymm7
  vpermt2q %ymm29, %ymm20, %ymm16
  vpsllvq %ymm4, %ymm16, %ymm4
  vpaddq %ymm4, %ymm7, %ymm4
  vpandq %ymm6, %ymm19, %ymm7
  vpandq %ymm8, %ymm15, %ymm13
  vpandq %ymm10, %ymm4, %ymm16
  valignq $3, %ymm15, %ymm4, %ymm4
  vpsrlq $48, %ymm4, %ymm4
  vpsrlq $47, %ymm19, %ymm18
  vpsrlq $47, %ymm15, %ymm15
  vpaddq %ymm4, %ymm7, %ymm4
  vpaddq %ymm18, %ymm13, %ymm7
  vpaddq %ymm15, %ymm16, %ymm13
  vpxorq %xmm15, %xmm15, %xmm15
  vpmadd52luq %ymm11, %ymm4, %ymm15
  vpxorq %xmm16, %xmm16, %xmm16
  vpmadd52huq %ymm11, %ymm4, %ymm16
  vpxorq %xmm18, %xmm18, %xmm18
  vpmadd52luq %ymm14, %ymm4, %ymm18
  vpxorq %xmm19, %xmm19, %xmm19
  vpmadd52huq %ymm14, %ymm4, %ymm19
  vpxorq %xmm20, %xmm20, %xmm20
  vpmadd52luq %ymm17, %ymm4, %ymm20
  vpxorq %xmm21, %xmm21, %xmm21
  vpmadd52huq %ymm17, %ymm4, %ymm21
  vpxorq %xmm22, %xmm22, %xmm22
  valignq $3, %ymm7, %ymm13, %ymm23
  vpaddq %ymm4, %ymm4, %ymm26
  valignq $1, %ymm23, %ymm26, %ymm27
  vpmadd52luq %ymm25, %ymm27, %ymm22
  vpxorq %xmm29, %xmm29, %xmm29
  vpmadd52huq %ymm25, %ymm27, %ymm29
  vpxorq %xmm30, %xmm30, %xmm30
  vpmadd52luq %ymm28, %ymm27, %ymm30
  vpxorq %xmm31, %xmm31, %xmm31
  vpmadd52huq %ymm28, %ymm27, %ymm31
  vmovdqu %ymm9, 2560(%r14)
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52luq %ymm11, %ymm27, %ymm9
  vmovdqu %ymm12, 2528(%r14)
  vpxorq %xmm12, %xmm12, %xmm12
  vpmadd52huq %ymm11, %ymm27, %ymm12
  valignq $1, %ymm4, %ymm7, %ymm27
  vpmadd52luq %ymm1, %ymm27, %ymm15
  vpmadd52huq %ymm1, %ymm27, %ymm16
  vpmadd52luq %ymm25, %ymm27, %ymm18
  vpmadd52huq %ymm25, %ymm27, %ymm19
  vpmadd52luq %ymm28, %ymm27, %ymm20
  vpmadd52huq %ymm28, %ymm27, %ymm21
  valignq $2, %ymm23, %ymm26, %ymm27
  vpmadd52luq %ymm0, %ymm27, %ymm22
  vpmadd52huq %ymm0, %ymm27, %ymm29
  vpmadd52luq %ymm2, %ymm27, %ymm30
  vpmadd52huq %ymm2, %ymm27, %ymm31
  vpmadd52luq %ymm1, %ymm27, %ymm9
  vpmadd52huq %ymm1, %ymm27, %ymm12
  valignq $2, %ymm4, %ymm7, %ymm27
  vpmadd52luq %ymm5, %ymm27, %ymm15
  vpmadd52huq %ymm5, %ymm27, %ymm16
  vpmadd52luq %ymm0, %ymm27, %ymm18
  vpmadd52huq %ymm0, %ymm27, %ymm19
  vpmadd52luq %ymm2, %ymm27, %ymm20
  vpmadd52huq %ymm2, %ymm27, %ymm21
  valignq $3, %ymm23, %ymm26, %ymm26
  vpmadd52luq %ymm24, %ymm26, %ymm22
  vpmadd52huq %ymm24, %ymm26, %ymm29
  vpmadd52luq %ymm3, %ymm26, %ymm30
  vpmadd52huq %ymm3, %ymm26, %ymm31
  vpmadd52luq %ymm5, %ymm26, %ymm9
  vpmadd52huq %ymm5, %ymm26, %ymm12
  valignq $3, %ymm4, %ymm7, %ymm4
  vpmadd52luq %ymm17, %ymm4, %ymm15
  vpmadd52huq %ymm17, %ymm4, %ymm16
  vpmadd52luq %ymm24, %ymm4, %ymm18
  vpaddq %ymm18, %ymm18, %ymm18
  vpmadd52huq %ymm24, %ymm4, %ymm19
  vpaddq %ymm19, %ymm19, %ymm19
  vpmadd52luq %ymm3, %ymm4, %ymm20
  vpmadd52huq %ymm3, %ymm4, %ymm21
  vpmadd52luq %ymm28, %ymm7, %ymm22
  vpmadd52huq %ymm28, %ymm7, %ymm29
  vpmadd52luq %ymm11, %ymm7, %ymm30
  vpmadd52huq %ymm11, %ymm7, %ymm31
  vpmadd52luq %ymm14, %ymm7, %ymm20
  vpmadd52huq %ymm14, %ymm7, %ymm21
  valignq $1, %ymm7, %ymm13, %ymm4
  vpmadd52luq %ymm2, %ymm4, %ymm15
  vpmadd52huq %ymm2, %ymm4, %ymm16
  vpmadd52luq %ymm1, %ymm4, %ymm30
  vpmadd52huq %ymm1, %ymm4, %ymm31
  vpmadd52luq %ymm25, %ymm4, %ymm20
  vpmadd52huq %ymm25, %ymm4, %ymm21
  valignq $2, %ymm7, %ymm13, %ymm1
  vpmadd52luq %ymm3, %ymm1, %ymm22
  vpmadd52huq %ymm3, %ymm1, %ymm29
  vpmadd52luq %ymm5, %ymm1, %ymm30
  vpmadd52huq %ymm5, %ymm1, %ymm31
  vpmadd52luq %ymm0, %ymm1, %ymm20
  vpmadd52huq %ymm0, %ymm1, %ymm21
  vpmadd52luq %ymm14, %ymm23, %ymm15
  vpmadd52huq %ymm14, %ymm23, %ymm16
  vpmadd52luq %ymm17, %ymm23, %ymm30
  vpmadd52huq %ymm17, %ymm23, %ymm31
  vpmadd52luq %ymm24, %ymm23, %ymm20
  vpaddq %ymm20, %ymm20, %ymm0
  vpmadd52huq %ymm24, %ymm23, %ymm21
  vpaddq %ymm21, %ymm21, %ymm1
  vpaddq %ymm22, %ymm15, %ymm2
  vpaddq %ymm18, %ymm30, %ymm3
  vpaddq %ymm0, %ymm9, %ymm0
  vpaddq %ymm29, %ymm16, %ymm4
  vpaddq %ymm19, %ymm31, %ymm5
  vpaddq %ymm1, %ymm12, %ymm1
  valignq $3, %ymm5, %ymm1, %ymm1
  vpsllq $4, %ymm1, %ymm1
  vpsllq $5, %ymm4, %ymm4
  vpsllq $5, %ymm5, %ymm5
  vpaddq %ymm1, %ymm2, %ymm1
  vpaddq %ymm4, %ymm3, %ymm2
  vpaddq %ymm5, %ymm0, %ymm0
  vpaddq %ymm1, %ymm1, %ymm1
  vpaddq %ymm2, %ymm2, %ymm2
  vpaddq %ymm0, %ymm0, %ymm0
  vpandq %ymm6, %ymm1, %ymm3
  vpandq %ymm8, %ymm2, %ymm4
  vpandq %ymm10, %ymm0, %ymm5
  valignq $3, %ymm2, %ymm0, %ymm0
  vpsrlq $48, %ymm0, %ymm0
  vpsrlq $47, %ymm1, %ymm1
  vpsrlq $47, %ymm2, %ymm2
  vpaddq %ymm0, %ymm3, %ymm0
  vpaddq %ymm1, %ymm4, %ymm1
  vpaddq %ymm2, %ymm5, %ymm2
  vmovdqu Lu_wide+39584(%rip), %ymm3
  vmovdqu 2496(%r14), %ymm4
  vmovdqu 2528(%r14), %ymm5
  vpermt2q %ymm4, %ymm3, %ymm5
  vmovdqa64 %ymm2, %ymm6
  vpermt2q %ymm2, %ymm3, %ymm6
  vmovdqu Lu_wide+39680(%rip), %ymm7
  vmovdqa64 %ymm5, %ymm8
  vpermt2q %ymm6, %ymm7, %ymm8
  vpsllq $0, %ymm8, %ymm8
  vmovdqu Lu_wide+39648(%rip), %ymm9
  vmovdqu 2464(%r14), %ymm10
  vmovdqu 2560(%r14), %ymm11
  vpermt2q %ymm10, %ymm9, %ymm11
  vmovdqa64 %ymm0, %ymm12
  vpermt2q %ymm0, %ymm9, %ymm12
  vmovdqa64 %ymm11, %ymm13
  vpermt2q %ymm12, %ymm7, %ymm13
  vpandq Lu_constants+1888(%rip){1to4}, %ymm13, %ymm14
  vpsllq $48, %ymm14, %ymm14
  vpaddq %ymm14, %ymm8, %ymm8
  vpsrlq $10, %ymm13, %ymm13
  vmovdqu 2432(%r14), %ymm14
  vmovdqu 2592(%r14), %ymm15
  vpermt2q %ymm14, %ymm9, %ymm15
  vmovdqa64 %ymm1, %ymm16
  vpermt2q %ymm1, %ymm9, %ymm16
  vmovdqa64 %ymm15, %ymm17
  vpermt2q %ymm16, %ymm7, %ymm17
  vpandq Lu_constants+1896(%rip){1to4}, %ymm17, %ymm18
  vpsllq $37, %ymm18, %ymm18
  vpaddq %ymm18, %ymm13, %ymm13
  vpsrlq $21, %ymm17, %ymm17
  vmovdqu64 2560(%r14), %ymm18
  vpermt2q %ymm10, %ymm3, %ymm18
  vpermt2q %ymm0, %ymm3, %ymm0
  vmovdqu Lu_wide+39616(%rip), %ymm10
  vmovdqa64 %ymm18, %ymm19
  vpermt2q %ymm0, %ymm10, %ymm19
  vpandq Lu_constants+1904(%rip){1to4}, %ymm19, %ymm20
  vpsllq $27, %ymm20, %ymm20
  vpaddq %ymm20, %ymm17, %ymm17
  vpsrlq $31, %ymm19, %ymm19
  vmovdqu64 2592(%r14), %ymm20
  vpermt2q %ymm14, %ymm3, %ymm20
  vpermt2q %ymm1, %ymm3, %ymm1
  vmovdqa64 %ymm20, %ymm14
  vpermt2q %ymm1, %ymm10, %ymm14
  vpandq Lu_constants+1912(%rip){1to4}, %ymm14, %ymm21
  vpsllq $16, %ymm21, %ymm21
  vpaddq %ymm21, %ymm19, %ymm19
  vpsrlq $42, %ymm14, %ymm14
  vpermt2q %ymm6, %ymm10, %ymm5
  vpsllq $5, %ymm5, %ymm5
  vpaddq %ymm5, %ymm14, %ymm5
  vpermt2q %ymm12, %ymm10, %ymm11
  vpandq Lu_constants+1496(%rip){1to4}, %ymm11, %ymm6
  vpsllq $53, %ymm6, %ymm6
  vpaddq %ymm6, %ymm5, %ymm5
  vpsrlq $5, %ymm11, %ymm6
  vpermt2q %ymm16, %ymm10, %ymm15
  vpandq Lu_constants+1920(%rip){1to4}, %ymm15, %ymm11
  vpsllq $42, %ymm11, %ymm11
  vpaddq %ymm11, %ymm6, %ymm6
  vpsrlq $16, %ymm15, %ymm11
  vmovdqu 2528(%r14), %ymm12
  vpermt2q %ymm4, %ymm9, %ymm12
  vpermt2q %ymm2, %ymm9, %ymm2
  vpermt2q %ymm2, %ymm10, %ymm12
  vpandq Lu_constants+1928(%rip){1to4}, %ymm12, %ymm2
  vpsllq $31, %ymm2, %ymm2
  vpaddq %ymm2, %ymm11, %ymm2
  vpsrlq $27, %ymm12, %ymm4
  vpermt2q %ymm0, %ymm7, %ymm18
  vpandq Lu_constants+1936(%rip){1to4}, %ymm18, %ymm0
  vpsllq $21, %ymm0, %ymm0
  vpaddq %ymm0, %ymm4, %ymm0
  vpsrlq $37, %ymm18, %ymm4
  vpermt2q %ymm1, %ymm7, %ymm20
  vpsllq $10, %ymm20, %ymm1
  vpaddq %ymm1, %ymm4, %ymm1
  vmovdqa64 %ymm6, %ymm4
  vpermt2q %ymm2, %ymm3, %ymm4
  vmovdqa64 %ymm0, %ymm11
  vpermt2q %ymm1, %ymm3, %ymm11
  vmovdqa64 %ymm4, %ymm12
  vpermt2q %ymm11, %ymm10, %ymm12
  vmovdqu64 %ymm12, 40(%r12)
  vmovdqa64 %ymm5, %ymm12
  vpermt2q %ymm6, %ymm3, %ymm12
  vmovdqa64 %ymm2, %ymm14
  vpermt2q %ymm0, %ymm3, %ymm14
  vmovdqa64 %ymm12, %ymm15
  vpermt2q %ymm14, %ymm10, %ymm15
  vmovdqu64 %ymm15, 32(%r12)
  vmovdqa64 %ymm8, %ymm15
  vpermt2q %ymm13, %ymm3, %ymm15
  vmovdqa64 %ymm17, %ymm16
  vpermt2q %ymm19, %ymm3, %ymm16
  vmovdqa64 %ymm15, %ymm3
  vpermt2q %ymm16, %ymm10, %ymm3
  vmovdqu64 %ymm3, 0(%r12)
  vmovdqa64 %ymm6, %ymm3
  vpermt2q %ymm2, %ymm9, %ymm3
  vmovdqa64 %ymm0, %ymm18
  vpermt2q %ymm1, %ymm9, %ymm18
  vpermt2q %ymm18, %ymm10, %ymm3
  vmovdqu64 %ymm3, 112(%r12)
  vpermt2q %ymm6, %ymm9, %ymm5
  vpermt2q %ymm0, %ymm9, %ymm2
  vpermt2q %ymm2, %ymm10, %ymm5
  vmovdqu64 %ymm5, 104(%r12)
  vpermt2q %ymm13, %ymm9, %ymm8
  vpermt2q %ymm19, %ymm9, %ymm17
  vpermt2q %ymm17, %ymm10, %ymm8
  vmovdqu64 %ymm8, 72(%r12)
  vpermt2q %ymm11, %ymm7, %ymm4
  vmovdqu64 %ymm4, 184(%r12)
  vpermt2q %ymm14, %ymm7, %ymm12
  vmovdqu64 %ymm12, 176(%r12)
  vpermt2q %ymm16, %ymm7, %ymm15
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
Lu_ifma521lanes0:
  vmovdqu 0(%rdx), %ymm15
  vptestmd Lu_wide+37920(%rip), %ymm15, %k1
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
  vpunpckldq %ymm1, %ymm0, %ymm0
  vmovdqu 0(%rcx), %ymm1
  vpbroadcastq Lu_constants+288(%rip), %ymm2
  vmovdqa64 %ymm0, %ymm3
  vpternlogq $40, %ymm2, %ymm1, %ymm3
  vmovdqu64 %ymm3, 0(%rdi)
  vmovdqu 256(%rsi), %ymm3
  vpermt2d 288(%rsi), %ymm15, %ymm3
  vmovdqu 320(%rsi), %ymm4
  vpermt2d 352(%rsi), %ymm15, %ymm4
  vmovdqa32 %ymm4, %ymm3{%k1}
  vmovdqu 384(%rsi), %ymm4
  vpermt2d 416(%rsi), %ymm15, %ymm4
  vmovdqu 448(%rsi), %ymm5
  vpermt2d 480(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm4{%k1}
  vpunpckldq %ymm4, %ymm3, %ymm3
  vpshrdq $48, %ymm3, %ymm0, %ymm0
  vpbroadcastq Lu_constants+384(%rip), %ymm4
  vpternlogq $40, %ymm4, %ymm1, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 512(%rsi), %ymm0
  vpermt2d 544(%rsi), %ymm15, %ymm0
  vmovdqu 576(%rsi), %ymm5
  vpermt2d 608(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm0{%k1}
  vmovdqu 640(%rsi), %ymm5
  vpermt2d 672(%rsi), %ymm15, %ymm5
  vmovdqu 704(%rsi), %ymm6
  vpermt2d 736(%rsi), %ymm15, %ymm6
  vmovdqa32 %ymm6, %ymm5{%k1}
  vpunpckldq %ymm5, %ymm0, %ymm0
  vpshrdq $31, %ymm0, %ymm3, %ymm3
  vpternlogq $40, %ymm2, %ymm1, %ymm3
  vmovdqu64 %ymm3, 96(%rdi)
  vpsrlq $15, %ymm0, %ymm3
  vpternlogq $40, %ymm4, %ymm1, %ymm3
  vmovdqu64 %ymm3, 320(%rdi)
  vmovdqu 768(%rsi), %ymm3
  vpermt2d 800(%rsi), %ymm15, %ymm3
  vmovdqu 832(%rsi), %ymm5
  vpermt2d 864(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm3{%k1}
  vmovdqu 896(%rsi), %ymm5
  vpermt2d 928(%rsi), %ymm15, %ymm5
  vmovdqu 960(%rsi), %ymm6
  vpermt2d 992(%rsi), %ymm15, %ymm6
  vmovdqa32 %ymm6, %ymm5{%k1}
  vpunpckldq %ymm5, %ymm3, %ymm3
  vpshrdq $62, %ymm3, %ymm0, %ymm0
  vpternlogq $40, %ymm4, %ymm1, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 1024(%rsi), %ymm0
  vpermt2d 1056(%rsi), %ymm15, %ymm0
  vmovdqu 1088(%rsi), %ymm5
  vpermt2d 1120(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm0{%k1}
  vmovdqu 1152(%rsi), %ymm5
  vpermt2d 1184(%rsi), %ymm15, %ymm5
  vmovdqu 1216(%rsi), %ymm6
  vpermt2d 1248(%rsi), %ymm15, %ymm6
  vmovdqa32 %ymm6, %ymm5{%k1}
  vpunpckldq %ymm5, %ymm0, %ymm0
  vpshrdq $45, %ymm0, %ymm3, %ymm3
  vpternlogq $40, %ymm2, %ymm1, %ymm3
  vmovdqu64 %ymm3, 64(%rdi)
  vmovdqu 1280(%rsi), %ymm3
  vpermt2d 1312(%rsi), %ymm15, %ymm3
  vmovdqu 1344(%rsi), %ymm5
  vpermt2d 1376(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm3{%k1}
  vmovdqu 1408(%rsi), %ymm5
  vpermt2d 1440(%rsi), %ymm15, %ymm5
  vmovdqu 1472(%rsi), %ymm6
  vpermt2d 1504(%rsi), %ymm15, %ymm6
  vmovdqa32 %ymm6, %ymm5{%k1}
  vpunpckldq %ymm5, %ymm3, %ymm3
  vpshrdq $29, %ymm3, %ymm0, %ymm0
  vpternlogq $40, %ymm4, %ymm1, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vpsrlq $12, %ymm3, %ymm0
  vpternlogq $40, %ymm4, %ymm1, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 1536(%rsi), %ymm0
  vpermt2d 1568(%rsi), %ymm15, %ymm0
  vmovdqu 1600(%rsi), %ymm5
  vpermt2d 1632(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm0{%k1}
  vmovdqu 1664(%rsi), %ymm5
  vpermt2d 1696(%rsi), %ymm15, %ymm5
  vmovdqu 1728(%rsi), %ymm6
  vpermt2d 1760(%rsi), %ymm15, %ymm6
  vmovdqa32 %ymm6, %ymm5{%k1}
  vpunpckldq %ymm5, %ymm0, %ymm0
  vpshrdq $59, %ymm0, %ymm3, %ymm3
  vpternlogq $40, %ymm2, %ymm1, %ymm3
  vmovdqu64 %ymm3, 32(%rdi)
  vmovdqu 1792(%rsi), %ymm2
  vpermt2d 1824(%rsi), %ymm15, %ymm2
  vmovdqu 1856(%rsi), %ymm3
  vpermt2d 1888(%rsi), %ymm15, %ymm3
  vmovdqa32 %ymm3, %ymm2{%k1}
  vmovdqu 1920(%rsi), %ymm3
  vpermt2d 1952(%rsi), %ymm15, %ymm3
  vmovdqu 1984(%rsi), %ymm5
  vpermt2d 2016(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm3{%k1}
  vpunpckldq %ymm3, %ymm2, %ymm2
  vpshrdq $43, %ymm2, %ymm0, %ymm0
  vpternlogq $40, %ymm4, %ymm1, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vmovdqu 2048(%rsi), %ymm0
  vpermt2d 2080(%rsi), %ymm15, %ymm0
  vmovdqu 2112(%rsi), %ymm3
  vpermt2d 2144(%rsi), %ymm15, %ymm3
  vmovdqa32 %ymm3, %ymm0{%k1}
  vpunpckldq %ymm0, %ymm0, %ymm0
  vpshrdq $26, %ymm0, %ymm2, %ymm0
  vpternlogq $40, %ymm4, %ymm1, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  ret
  .p2align 4
Lu_ifma521lanes1:
  vmovdqu 0(%rdx), %ymm15
  vptestmd Lu_wide+37920(%rip), %ymm15, %k1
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
  vpunpckldq %ymm1, %ymm0, %ymm0
  vpbroadcastq Lu_constants+288(%rip), %ymm1
  vpandq %ymm1, %ymm0, %ymm2
  vmovdqu64 %ymm2, 0(%rdi)
  vmovdqu 256(%rsi), %ymm2
  vpermt2d 288(%rsi), %ymm15, %ymm2
  vmovdqu 320(%rsi), %ymm3
  vpermt2d 352(%rsi), %ymm15, %ymm3
  vmovdqa32 %ymm3, %ymm2{%k1}
  vmovdqu 384(%rsi), %ymm3
  vpermt2d 416(%rsi), %ymm15, %ymm3
  vmovdqu 448(%rsi), %ymm4
  vpermt2d 480(%rsi), %ymm15, %ymm4
  vmovdqa32 %ymm4, %ymm3{%k1}
  vpunpckldq %ymm3, %ymm2, %ymm2
  vpshrdq $48, %ymm2, %ymm0, %ymm0
  vpbroadcastq Lu_constants+384(%rip), %ymm3
  vpandq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 512(%rsi), %ymm0
  vpermt2d 544(%rsi), %ymm15, %ymm0
  vmovdqu 576(%rsi), %ymm4
  vpermt2d 608(%rsi), %ymm15, %ymm4
  vmovdqa32 %ymm4, %ymm0{%k1}
  vmovdqu 640(%rsi), %ymm4
  vpermt2d 672(%rsi), %ymm15, %ymm4
  vmovdqu 704(%rsi), %ymm5
  vpermt2d 736(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm4{%k1}
  vpunpckldq %ymm4, %ymm0, %ymm0
  vpshrdq $31, %ymm0, %ymm2, %ymm2
  vpandq %ymm1, %ymm2, %ymm2
  vmovdqu64 %ymm2, 96(%rdi)
  vpsrlq $15, %ymm0, %ymm2
  vpandq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 320(%rdi)
  vmovdqu 768(%rsi), %ymm2
  vpermt2d 800(%rsi), %ymm15, %ymm2
  vmovdqu 832(%rsi), %ymm4
  vpermt2d 864(%rsi), %ymm15, %ymm4
  vmovdqa32 %ymm4, %ymm2{%k1}
  vmovdqu 896(%rsi), %ymm4
  vpermt2d 928(%rsi), %ymm15, %ymm4
  vmovdqu 960(%rsi), %ymm5
  vpermt2d 992(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm4{%k1}
  vpunpckldq %ymm4, %ymm2, %ymm2
  vpshrdq $62, %ymm2, %ymm0, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 1024(%rsi), %ymm0
  vpermt2d 1056(%rsi), %ymm15, %ymm0
  vmovdqu 1088(%rsi), %ymm4
  vpermt2d 1120(%rsi), %ymm15, %ymm4
  vmovdqa32 %ymm4, %ymm0{%k1}
  vmovdqu 1152(%rsi), %ymm4
  vpermt2d 1184(%rsi), %ymm15, %ymm4
  vmovdqu 1216(%rsi), %ymm5
  vpermt2d 1248(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm4{%k1}
  vpunpckldq %ymm4, %ymm0, %ymm0
  vpshrdq $45, %ymm0, %ymm2, %ymm2
  vpandq %ymm1, %ymm2, %ymm2
  vmovdqu64 %ymm2, 64(%rdi)
  vmovdqu 1280(%rsi), %ymm2
  vpermt2d 1312(%rsi), %ymm15, %ymm2
  vmovdqu 1344(%rsi), %ymm4
  vpermt2d 1376(%rsi), %ymm15, %ymm4
  vmovdqa32 %ymm4, %ymm2{%k1}
  vmovdqu 1408(%rsi), %ymm4
  vpermt2d 1440(%rsi), %ymm15, %ymm4
  vmovdqu 1472(%rsi), %ymm5
  vpermt2d 1504(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm4{%k1}
  vpunpckldq %ymm4, %ymm2, %ymm2
  vpshrdq $29, %ymm2, %ymm0, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vpsrlq $12, %ymm2, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 1536(%rsi), %ymm0
  vpermt2d 1568(%rsi), %ymm15, %ymm0
  vmovdqu 1600(%rsi), %ymm4
  vpermt2d 1632(%rsi), %ymm15, %ymm4
  vmovdqa32 %ymm4, %ymm0{%k1}
  vmovdqu 1664(%rsi), %ymm4
  vpermt2d 1696(%rsi), %ymm15, %ymm4
  vmovdqu 1728(%rsi), %ymm5
  vpermt2d 1760(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm4{%k1}
  vpunpckldq %ymm4, %ymm0, %ymm0
  vpshrdq $59, %ymm0, %ymm2, %ymm2
  vpandq %ymm1, %ymm2, %ymm1
  vmovdqu64 %ymm1, 32(%rdi)
  vmovdqu 1792(%rsi), %ymm1
  vpermt2d 1824(%rsi), %ymm15, %ymm1
  vmovdqu 1856(%rsi), %ymm2
  vpermt2d 1888(%rsi), %ymm15, %ymm2
  vmovdqa32 %ymm2, %ymm1{%k1}
  vmovdqu 1920(%rsi), %ymm2
  vpermt2d 1952(%rsi), %ymm15, %ymm2
  vmovdqu 1984(%rsi), %ymm4
  vpermt2d 2016(%rsi), %ymm15, %ymm4
  vmovdqa32 %ymm4, %ymm2{%k1}
  vpunpckldq %ymm2, %ymm1, %ymm1
  vpshrdq $43, %ymm1, %ymm0, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vmovdqu 2048(%rsi), %ymm0
  vpermt2d 2080(%rsi), %ymm15, %ymm0
  vmovdqu 2112(%rsi), %ymm2
  vpermt2d 2144(%rsi), %ymm15, %ymm2
  vmovdqa32 %ymm2, %ymm0{%k1}
  vpunpckldq %ymm0, %ymm0, %ymm0
  vpshrdq $26, %ymm0, %ymm1, %ymm0
  vpandq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  nop
  nop
  nop
  ret
  .p2align 4
Lu_ifma521lanes2:
  vmovdqu 256(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  vmovdqu 224(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 320(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 320(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 288(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  nop
  nop
  ret
  .p2align 4
Lu_ifma521lanes3:
  vpbroadcastq Lu_constants+384(%rip), %ymm0
  vmovdqu 256(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu 256(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 256(%rdi)
  vpaddq %ymm1, %ymm3, %ymm1
  vmovdqu64 %ymm1, 256(%rbx)
  vmovdqu 128(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu 128(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 128(%rdi)
  vpaddq %ymm1, %ymm3, %ymm1
  vmovdqu64 %ymm1, 128(%rbx)
  vpbroadcastq Lu_constants+288(%rip), %ymm1
  vmovdqu 0(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm3
  vmovdqu 0(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 0(%rdi)
  vpaddq %ymm2, %ymm4, %ymm2
  vmovdqu64 %ymm2, 0(%rbx)
  vmovdqu 224(%rsi), %ymm2
  vpaddq %ymm2, %ymm0, %ymm3
  vmovdqu 224(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 224(%rdi)
  vpaddq %ymm2, %ymm4, %ymm2
  vmovdqu64 %ymm2, 224(%rbx)
  vmovdqu 96(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm3
  vmovdqu 96(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 96(%rdi)
  vpaddq %ymm2, %ymm4, %ymm2
  vmovdqu64 %ymm2, 96(%rbx)
  vmovdqu 320(%rsi), %ymm2
  vpaddq %ymm2, %ymm0, %ymm3
  vmovdqu 320(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 320(%rdi)
  vpaddq %ymm2, %ymm4, %ymm2
  vmovdqu64 %ymm2, 320(%rbx)
  vmovdqu 192(%rsi), %ymm2
  vpaddq %ymm2, %ymm0, %ymm3
  vmovdqu 192(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 192(%rdi)
  vpaddq %ymm2, %ymm4, %ymm2
  vmovdqu64 %ymm2, 192(%rbx)
  vmovdqu 64(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm3
  vmovdqu 64(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 64(%rdi)
  vpaddq %ymm2, %ymm4, %ymm2
  vmovdqu64 %ymm2, 64(%rbx)
  vmovdqu 288(%rsi), %ymm2
  vpaddq %ymm2, %ymm0, %ymm3
  vmovdqu 288(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 288(%rdi)
  vpaddq %ymm2, %ymm4, %ymm2
  vmovdqu64 %ymm2, 288(%rbx)
  vmovdqu 160(%rsi), %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqu 160(%rdx), %ymm3
  vpsubq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpaddq %ymm2, %ymm3, %ymm0
  vmovdqu64 %ymm0, 160(%rbx)
  vmovdqu 32(%rsi), %ymm0
  vpaddq %ymm0, %ymm1, %ymm1
  vmovdqu 32(%rdx), %ymm2
  vpsubq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 32(%rdi)
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 32(%rbx)
  ret
  .p2align 4
Lu_ifma521lanes4:
  vpbroadcastq Lu_constants+792(%rip), %ymm0
  vmovdqu 256(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 256(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vpaddq %ymm1, %ymm2, %ymm0
  vmovdqu64 %ymm0, 256(%rbx)
  vpbroadcastq Lu_constants+312(%rip), %ymm0
  vmovdqu 128(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu 128(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 128(%rdi)
  vpaddq %ymm1, %ymm3, %ymm1
  vmovdqu64 %ymm1, 128(%rbx)
  vpbroadcastq Lu_constants+688(%rip), %ymm1
  vmovdqu 0(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu 0(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 0(%rdi)
  vpaddq %ymm2, %ymm3, %ymm1
  vmovdqu64 %ymm1, 0(%rbx)
  vpbroadcastq Lu_constants+1816(%rip), %ymm1
  vmovdqu 224(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu 224(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpaddq %ymm2, %ymm3, %ymm1
  vmovdqu64 %ymm1, 224(%rbx)
  vpbroadcastq Lu_constants+880(%rip), %ymm1
  vmovdqu 96(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu 96(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 96(%rdi)
  vpaddq %ymm2, %ymm3, %ymm1
  vmovdqu64 %ymm1, 96(%rbx)
  vpbroadcastq Lu_constants+1824(%rip), %ymm1
  vmovdqu 320(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu 320(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 320(%rdi)
  vpaddq %ymm2, %ymm3, %ymm1
  vmovdqu64 %ymm1, 320(%rbx)
  vmovdqu 192(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 192(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpaddq %ymm1, %ymm2, %ymm0
  vmovdqu64 %ymm0, 192(%rbx)
  vpbroadcastq Lu_constants+264(%rip), %ymm0
  vmovdqu 64(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 64(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpaddq %ymm1, %ymm2, %ymm0
  vmovdqu64 %ymm0, 64(%rbx)
  vpbroadcastq Lu_constants+648(%rip), %ymm0
  vmovdqu 288(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 288(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vpaddq %ymm1, %ymm2, %ymm0
  vmovdqu64 %ymm0, 288(%rbx)
  vpbroadcastq Lu_constants+464(%rip), %ymm0
  vmovdqu 160(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 160(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpaddq %ymm1, %ymm2, %ymm0
  vmovdqu64 %ymm0, 160(%rbx)
  vpbroadcastq Lu_constants+1832(%rip), %ymm0
  vmovdqu 32(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 32(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vpaddq %ymm1, %ymm2, %ymm0
  vmovdqu64 %ymm0, 32(%rbx)
  ret
  .p2align 4
Lu_ifma521lanes5:
  prefetcht1 0(%r10)
  prefetcht1 64(%r10)
  prefetcht1 128(%r10)
  prefetcht1 192(%r10)
  addq $256, %r10
  vmovdqu 320(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vmovdqu 32(%rsi), %ymm2
  vmovdqu 224(%rsi), %ymm3
  vpaddq %ymm3, %ymm3, %ymm4
  vmovdqu 64(%rsi), %ymm5
  vmovdqu 128(%rdx), %ymm6
  vmovdqu 96(%rdx), %ymm7
  vpaddq %ymm4, %ymm1, %ymm16
  vmovdqu 0(%rdx), %ymm8
  vmovdqu 320(%rdx), %ymm9
  vmovdqu64 0(%rax), %ymm17
  vpxorq %xmm18, %xmm18, %xmm18
  vpaddq %ymm2, %ymm3, %ymm19
  vmovdqu64 128(%rax), %ymm20
  vpxorq %xmm21, %xmm21, %xmm21
  vpsubq %ymm9, %ymm6, %ymm22
  vmovdqu 256(%rsi), %ymm3
  vpmadd52luq %ymm22, %ymm16, %ymm17
  vmovdqu %ymm4, 2592(%r14)
  vmovdqu64 %ymm19, 2432(%r14)
  vmovdqu64 192(%rax), %ymm23
  vmovdqu 288(%rsi), %ymm4
  vpaddq %ymm4, %ymm4, %ymm9
  vmovdqu 192(%rsi), %ymm10
  vpsubq %ymm7, %ymm8, %ymm24
  vmovdqu64 0(%rsi), %ymm25
  vpmadd52luq %ymm24, %ymm19, %ymm20
  vmovdqu64 32(%rax), %ymm26
  vpxorq %xmm27, %xmm27, %xmm27
  vpaddq %ymm5, %ymm3, %ymm11
  vmovdqu64 160(%rdx), %ymm28
  vmovdqu64 64(%rax), %ymm29
  vpmadd52luq %ymm28, %ymm16, %ymm26
  vmovdqu64 224(%rax), %ymm30
  vpmadd52huq %ymm28, %ymm16, %ymm18
  vpxorq %xmm31, %xmm31, %xmm31
  vpaddq %ymm2, %ymm9, %ymm12
  vmovdqu 160(%rax), %ymm13
  vpaddq %ymm3, %ymm3, %ymm3
  vpmadd52huq %ymm22, %ymm16, %ymm31
  vmovdqu 288(%rdx), %ymm14
  vpaddq %ymm25, %ymm3, %ymm16
  vpmadd52huq %ymm22, %ymm16, %ymm18
  vpsubq %ymm14, %ymm7, %ymm7
  vpmadd52luq %ymm7, %ymm12, %ymm26
  vmovdqu %ymm11, 2464(%r14)
  vpmadd52huq %ymm7, %ymm12, %ymm18
  vpmadd52luq %ymm24, %ymm11, %ymm23
  vmovdqu 64(%rdx), %ymm14
  vpmadd52huq %ymm22, %ymm12, %ymm21
  vpmadd52huq %ymm24, %ymm11, %ymm30
  vpmadd52huq %ymm24, %ymm19, %ymm13
  vpmadd52luq %ymm22, %ymm12, %ymm29
  vpmadd52huq %ymm28, %ymm16, %ymm21
  vmovdqu 96(%rax), %ymm11
  vpmadd52luq %ymm22, %ymm16, %ymm26
  vpmadd52luq %ymm28, %ymm16, %ymm29
  vpaddq %ymm10, %ymm25, %ymm15
  vpaddq %ymm10, %ymm10, %ymm10
  vmovdqu %ymm12, 2528(%r14)
  vpmadd52huq %ymm24, %ymm15, %ymm27
  vmovdqu 32(%rdx), %ymm12
  vmovdqu %ymm3, 2496(%r14)
  vpsubq %ymm6, %ymm12, %ymm3
  vpmadd52luq %ymm3, %ymm15, %ymm20
  vmovdqu 128(%rsi), %ymm6
  vpmadd52huq %ymm7, %ymm16, %ymm31
  vpmadd52luq %ymm7, %ymm16, %ymm17
  vpmadd52luq %ymm3, %ymm19, %ymm23
  vmovdqu64 160(%rsi), %ymm16
  vpaddq %ymm16, %ymm1, %ymm16
  vpmadd52huq %ymm3, %ymm19, %ymm30
  vmovdqu64 %ymm16, 2624(%r14)
  vpsubq %ymm28, %ymm14, %ymm19
  vpmadd52huq %ymm19, %ymm15, %ymm30
  vpmadd52luq %ymm24, %ymm15, %ymm11
  vmovdqu64 256(%rdx), %ymm24
  vmovdqu %ymm15, 2560(%r14)
  vpmadd52huq %ymm3, %ymm15, %ymm13
  vpmadd52luq %ymm19, %ymm15, %ymm23
  vpaddq %ymm10, %ymm9, %ymm15
  vpmadd52huq %ymm28, %ymm15, %ymm31
  vpmadd52luq %ymm28, %ymm15, %ymm17
  vpaddq %ymm1, %ymm5, %ymm15
  vpmadd52luq %ymm3, %ymm16, %ymm11
  vpmadd52huq %ymm3, %ymm16, %ymm27
  vmovdqu 192(%rdx), %ymm3
  vpsubq %ymm24, %ymm14, %ymm14
  vpsubq %ymm3, %ymm8, %ymm3
  vmovdqu %ymm15, 2720(%r14)
  vpmadd52luq %ymm7, %ymm15, %ymm29
  vpmadd52huq %ymm7, %ymm15, %ymm21
  vmovdqa64 %ymm17, %ymm8
  vpsubq %ymm28, %ymm14, %ymm28
  vmovdqu %ymm10, 2656(%r14)
  vpmadd52huq %ymm19, %ymm16, %ymm13
  vpmadd52luq %ymm19, %ymm16, %ymm20
  vmovdqa64 %ymm18, %ymm16
  vpmadd52huq %ymm28, %ymm1, %ymm16
  vpmadd52luq %ymm28, %ymm9, %ymm8
  vmovdqa64 %ymm26, %ymm10
  vpmadd52luq %ymm28, %ymm1, %ymm10
  vpaddq %ymm6, %ymm9, %ymm15
  vpmadd52huq %ymm19, %ymm15, %ymm27
  vpmadd52luq %ymm19, %ymm15, %ymm11
  vmovdqa64 %ymm31, %ymm19
  vpmadd52huq %ymm28, %ymm9, %ymm19
  vmovdqu 224(%rdx), %ymm9
  vpsubq %ymm9, %ymm12, %ymm12
  vpsubq %ymm22, %ymm12, %ymm22
  vpmadd52huq %ymm22, %ymm1, %ymm19
  vpmadd52luq %ymm22, %ymm25, %ymm10
  vpsubq %ymm7, %ymm3, %ymm7
  vpmadd52luq %ymm7, %ymm2, %ymm10
  vpmadd52huq %ymm7, %ymm25, %ymm19
  vpsubq %ymm19, %ymm27, %ymm27
  vpmadd52huq %ymm7, %ymm2, %ymm16
  vmovdqu64 %ymm27, 2752(%r14)
  vpmadd52luq %ymm22, %ymm1, %ymm8
  vpmadd52luq %ymm7, %ymm25, %ymm8
  vmovdqa64 %ymm21, %ymm27
  vpmadd52huq %ymm28, %ymm25, %ymm27
  vmovdqu %ymm15, 2688(%r14)
  vpmadd52huq %ymm22, %ymm2, %ymm27
  vpmadd52huq %ymm22, %ymm25, %ymm16
  vpsubq %ymm8, %ymm11, %ymm1
  vpaddq %ymm6, %ymm0, %ymm0
  vmovdqu 96(%rsi), %ymm11
  vmovdqa64 %ymm29, %ymm15
  vpmadd52luq %ymm22, %ymm2, %ymm15
  vpmadd52huq %ymm7, %ymm5, %ymm27
  vpsubq %ymm16, %ymm13, %ymm13
  vpaddq %ymm25, %ymm11, %ymm22
  vpmadd52luq %ymm3, %ymm22, %ymm17
  vmovdqu %ymm1, 2784(%r14)
  vpsubq %ymm10, %ymm20, %ymm1
  vmovdqu %ymm0, 2912(%r14)
  vpsubq %ymm27, %ymm30, %ymm20
  vpmadd52luq %ymm7, %ymm5, %ymm15
  vpaddq %ymm0, %ymm0, %ymm30
  vpmadd52huq %ymm24, %ymm30, %ymm16
  vmovdqu 288(%rdx), %ymm0
  vmovdqu %ymm13, 2848(%r14)
  vmovdqu 2720(%r14), %ymm7
  vpmadd52huq %ymm14, %ymm7, %ymm18
  vpaddq %ymm2, %ymm6, %ymm6
  vpmadd52huq %ymm12, %ymm6, %ymm21
  vmovdqu %ymm1, 2880(%r14)
  vpmadd52luq %ymm28, %ymm25, %ymm15
  vpmadd52luq %ymm24, %ymm30, %ymm10
  vpaddq %ymm11, %ymm4, %ymm1
  vpaddq %ymm1, %ymm1, %ymm4
  vpmadd52luq %ymm12, %ymm22, %ymm26
  vmovdqu64 192(%rdx), %ymm28
  vpmadd52luq %ymm3, %ymm6, %ymm26
  vpmadd52huq %ymm14, %ymm22, %ymm21
  vpmadd52huq %ymm12, %ymm7, %ymm31
  vpmadd52luq %ymm7, %ymm12, %ymm17
  vpmadd52huq %ymm24, %ymm4, %ymm19
  vpmadd52luq %ymm12, %ymm6, %ymm29
  vpmadd52huq %ymm12, %ymm22, %ymm18
  vmovdqu 160(%rsi), %ymm12
  vpmadd52luq %ymm14, %ymm22, %ymm29
  vpaddq 2656(%r14), %ymm2, %ymm2
  vmovdqu 320(%rdx), %ymm13
  vpmadd52huq %ymm3, %ymm22, %ymm31
  vpaddq %ymm4, %ymm2, %ymm22
  vpmadd52luq %ymm24, %ymm4, %ymm8
  vmovdqu %ymm1, 2816(%r14)
  vpaddq 2592(%r14), %ymm5, %ymm1
  vpaddq %ymm5, %ymm12, %ymm4
  vpsubq %ymm0, %ymm28, %ymm5
  vpmadd52huq %ymm5, %ymm2, %ymm16
  vpmadd52luq %ymm14, %ymm7, %ymm26
  vpmadd52huq %ymm3, %ymm6, %ymm18
  vpmadd52huq %ymm3, %ymm4, %ymm21
  vpmadd52huq %ymm5, %ymm1, %ymm27
  vpmadd52luq %ymm5, %ymm2, %ymm10
  vmovdqu 2624(%r14), %ymm6
  vmovdqu 2528(%r14), %ymm7
  vpmadd52luq %ymm3, %ymm4, %ymm29
  vpaddq %ymm12, %ymm12, %ymm3
  vpsubq %ymm13, %ymm9, %ymm4
  vpmadd52huq %ymm4, %ymm2, %ymm27
  vpaddq %ymm3, %ymm25, %ymm25
  vpmadd52huq %ymm24, %ymm25, %ymm27
  vpmadd52luq %ymm4, %ymm25, %ymm10
  vpmadd52luq %ymm4, %ymm30, %ymm8
  vpmadd52huq %ymm4, %ymm25, %ymm16
  vpmadd52huq %ymm4, %ymm30, %ymm19
  vpsubq %ymm27, %ymm21, %ymm21
  vpsubq %ymm15, %ymm23, %ymm23
  vpmadd52luq %ymm24, %ymm25, %ymm15
  vpmadd52luq %ymm5, %ymm25, %ymm8
  vpmadd52luq %ymm7, %ymm14, %ymm17
  vpmadd52huq %ymm14, %ymm7, %ymm31
  vpmadd52luq %ymm4, %ymm2, %ymm15
  vpmadd52huq %ymm5, %ymm25, %ymm19
  vmovdqa64 %ymm10, %ymm3
  vmovdqu 2464(%r14), %ymm4
  vpaddq %ymm4, %ymm4, %ymm7
  vmovdqu 2688(%r14), %ymm12
  vpaddq %ymm12, %ymm2, %ymm2
  vpaddq %ymm6, %ymm1, %ymm14
  vpaddq %ymm6, %ymm4, %ymm4
  vpmadd52luq %ymm5, %ymm1, %ymm15
  vpsubq %ymm15, %ymm29, %ymm29
  vpmadd52luq %ymm28, %ymm14, %ymm29
  vmovdqa64 %ymm16, %ymm5
  vpmadd52luq %ymm0, %ymm22, %ymm3
  vpmadd52luq %ymm9, %ymm2, %ymm29
  vpaddq %ymm7, %ymm25, %ymm6
  vpmadd52huq %ymm13, %ymm6, %ymm5
  vpaddq 2496(%r14), %ymm11, %ymm7
  vpaddq %ymm25, %ymm7, %ymm25
  vpmadd52huq %ymm24, %ymm25, %ymm21
  vmovdqu 96(%rdx), %ymm11
  vpmadd52huq %ymm0, %ymm22, %ymm5
  vpmadd52huq %ymm9, %ymm2, %ymm21
  vpmadd52huq %ymm11, %ymm4, %ymm20
  vpsubq %ymm10, %ymm26, %ymm10
  vpmadd52luq %ymm11, %ymm4, %ymm23
  vpaddq %ymm30, %ymm1, %ymm30
  vmovdqu 320(%rax), %ymm1
  vpmadd52luq %ymm28, %ymm2, %ymm10
  vpmadd52luq %ymm13, %ymm6, %ymm3
  vpsubq %ymm26, %ymm1, %ymm1
  vmovdqu64 128(%rdx), %ymm26
  vpsubq %ymm16, %ymm18, %ymm16
  vpmadd52huq %ymm24, %ymm30, %ymm16
  vmovdqu64 %ymm27, 2624(%r14)
  vpmadd52huq %ymm28, %ymm14, %ymm21
  vmovdqu64 2560(%r14), %ymm27
  vpmadd52luq %ymm24, %ymm25, %ymm29
  vmovdqu64 %ymm29, 2496(%r14)
  vpsllq $5, %ymm21, %ymm21
  vpaddq %ymm27, %ymm7, %ymm29
  vmovdqu 160(%rdx), %ymm7
  vpmadd52huq %ymm7, %ymm29, %ymm20
  vpaddq %ymm21, %ymm3, %ymm3
  vmovdqu %ymm3, 2688(%r14)
  vmovdqu 2432(%r14), %ymm3
  vpmadd52luq %ymm9, %ymm25, %ymm10
  vpmadd52huq %ymm28, %ymm2, %ymm16
  vpaddq %ymm3, %ymm12, %ymm21
  vmovdqa64 %ymm19, %ymm12
  vpmadd52huq %ymm0, %ymm6, %ymm12
  vpmadd52luq %ymm26, %ymm21, %ymm23
  vpaddq 2912(%r14), %ymm3, %ymm3
  vpmadd52luq %ymm24, %ymm30, %ymm10
  vpsllq $4, %ymm5, %ymm5
  vpmadd52huq %ymm9, %ymm25, %ymm16
  vpmadd52luq %ymm7, %ymm29, %ymm23
  vpaddq %ymm5, %ymm23, %ymm5
  vmovdqa64 %ymm8, %ymm23
  vpmadd52luq %ymm0, %ymm6, %ymm23
  vpsubq %ymm8, %ymm17, %ymm6
  vmovdqu 2880(%r14), %ymm8
  vpsubq %ymm8, %ymm1, %ymm1
  vpmadd52luq %ymm7, %ymm14, %ymm8
  vpmadd52luq %ymm11, %ymm21, %ymm8
  vpmadd52huq %ymm26, %ymm21, %ymm20
  vpsllq $5, %ymm20, %ymm20
  vpaddq %ymm20, %ymm10, %ymm10
  vpaddq %ymm3, %ymm3, %ymm20
  vpmadd52huq %ymm13, %ymm20, %ymm12
  vpmadd52luq %ymm13, %ymm20, %ymm23
  vpbroadcastq Lu_constants+384(%rip), %ymm20
  vpsllq $5, %ymm16, %ymm16
  vpaddq %ymm16, %ymm23, %ymm16
  vpmadd52luq %ymm26, %ymm29, %ymm8
  vpsllq $4, %ymm12, %ymm12
  vmovdqu64 352(%rax), %ymm23
  vpmadd52luq %ymm24, %ymm22, %ymm6
  vpsubq %ymm18, %ymm23, %ymm18
  vpsubq %ymm19, %ymm31, %ymm19
  vpmadd52huq %ymm9, %ymm30, %ymm19
  vpmadd52huq %ymm28, %ymm25, %ymm19
  vmovdqu64 2848(%r14), %ymm23
  vpmadd52huq %ymm24, %ymm22, %ymm19
  vpsllq $4, %ymm19, %ymm19
  vmovdqu64 64(%rdx), %ymm24
  vpaddq %ymm12, %ymm8, %ymm8
  vpsrlq $48, %ymm16, %ymm12
  vpmadd52luq %ymm28, %ymm25, %ymm6
  vmovdqu64 32(%rdx), %ymm25
  vpsubq %ymm23, %ymm18, %ymm18
  vpmadd52huq %ymm7, %ymm14, %ymm23
  vmovdqu64 0(%rdx), %ymm28
  vpmadd52luq %ymm28, %ymm3, %ymm1
  vpmadd52luq %ymm24, %ymm4, %ymm1
  vpaddq 2816(%r14), %ymm27, %ymm27
  vpmadd52luq %ymm25, %ymm27, %ymm1
  vpmadd52huq %ymm28, %ymm3, %ymm18
  vpmadd52huq %ymm26, %ymm29, %ymm23
  vpaddq %ymm19, %ymm1, %ymm1
  vpsrlq $47, %ymm8, %ymm3
  vpternlogq $234, 480(%rax), %ymm20, %ymm8
  vpmadd52huq %ymm24, %ymm4, %ymm18
  vpaddq %ymm12, %ymm8, %ymm8
  vmovdqu 288(%rax), %ymm12
  vpsubq %ymm31, %ymm12, %ymm12
  vmovdqu64 2752(%r14), %ymm19
  vpsubq %ymm19, %ymm12, %ymm31
  vpmadd52huq %ymm11, %ymm29, %ymm19
  vpmadd52huq %ymm11, %ymm21, %ymm23
  vpsllq $5, %ymm23, %ymm12
  vpmadd52huq %ymm25, %ymm27, %ymm18
  vpmadd52luq %ymm9, %ymm30, %ymm6
  vpsrlq $47, %ymm5, %ymm9
  vpaddq %ymm12, %ymm6, %ymm6
  vpsrlq $47, %ymm10, %ymm12
  vpmadd52huq %ymm26, %ymm14, %ymm19
  vpternlogq $234, 416(%rax), %ymm20, %ymm10
  vmovdqu64 2624(%r14), %ymm23
  vpmadd52luq %ymm0, %ymm30, %ymm15
  vpmadd52luq %ymm13, %ymm22, %ymm15
  vpmadd52huq %ymm0, %ymm30, %ymm23
  vpsrlq $48, %ymm6, %ymm0
  vpmadd52huq %ymm28, %ymm27, %ymm31
  vmovdqu64 256(%rax), %ymm30
  vpsubq %ymm17, %ymm30, %ymm17
  vpbroadcastq Lu_constants+288(%rip), %ymm30
  vpmadd52huq %ymm24, %ymm21, %ymm31
  vpmadd52huq %ymm25, %ymm4, %ymm31
  vpaddq %ymm9, %ymm10, %ymm9
  vmovdqu 2784(%r14), %ymm10
  vpmadd52huq %ymm7, %ymm2, %ymm19
  vpsubq %ymm10, %ymm17, %ymm17
  vpternlogq $234, 384(%rax), %ymm20, %ymm5
  vpmadd52luq %ymm25, %ymm4, %ymm17
  vpmadd52luq %ymm24, %ymm21, %ymm17
  vpternlogq $234, 448(%rax), %ymm30, %ymm16
  vpsrlq $47, %ymm1, %ymm4
  vpmadd52luq %ymm26, %ymm14, %ymm10
  vmovdqu 2688(%r14), %ymm14
  vpsllq $5, %ymm31, %ymm21
  vpaddq 2496(%r14), %ymm21, %ymm21
  vpsrlq $47, %ymm21, %ymm24
  vpmadd52luq %ymm28, %ymm27, %ymm17
  vpternlogq $234, 544(%rax), %ymm20, %ymm1
  vpsrlq $48, %ymm14, %ymm25
  vpaddq %ymm25, %ymm5, %ymm5
  vpmadd52luq %ymm11, %ymm29, %ymm10
  vpmadd52huq %ymm13, %ymm22, %ymm23
  vpsllq $4, %ymm23, %ymm11
  vpaddq %ymm11, %ymm17, %ymm11
  vpsrlq $47, %ymm11, %ymm13
  vpternlogq $234, 672(%rax), %ymm20, %ymm21
  vpaddq %ymm13, %ymm21, %ymm13
  vmovdqu %ymm5, 256(%rdi)
  vpternlogq $234, 704(%rax), %ymm30, %ymm14
  vpsllq $5, %ymm19, %ymm5
  vmovdqu %ymm8, 224(%rdi)
  vpaddq %ymm0, %ymm1, %ymm0
  vpaddq %ymm5, %ymm15, %ymm1
  vpaddq %ymm12, %ymm16, %ymm5
  vpmadd52luq %ymm7, %ymm2, %ymm10
  vmovdqu %ymm5, 0(%rdi)
  vpternlogq $234, 512(%rax), %ymm30, %ymm6
  vpaddq %ymm3, %ymm6, %ymm2
  vpternlogq $234, 640(%rax), %ymm20, %ymm11
  vmovdqu %ymm9, 128(%rdi)
  vpaddq %ymm24, %ymm14, %ymm3
  vmovdqu %ymm2, 96(%rdi)
  vmovdqu %ymm13, 160(%rdi)
  vmovdqu %ymm0, 320(%rdi)
  vmovdqu %ymm3, 32(%rdi)
  vpsrlq $48, %ymm1, %ymm0
  vpsllq $5, %ymm18, %ymm2
  vpaddq %ymm2, %ymm10, %ymm2
  vpsrlq $47, %ymm2, %ymm3
  vpternlogq $234, 576(%rax), %ymm20, %ymm2
  vpaddq %ymm0, %ymm11, %ymm0
  vpternlogq $234, 608(%rax), %ymm30, %ymm1
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu %ymm1, 64(%rdi)
  vpaddq %ymm4, %ymm2, %ymm1
  vmovdqu %ymm0, 288(%rdi)
  vmovdqu %ymm1, 192(%rdi)
  testl %ebp, %ebp
  je Lu_ifma521lanes5_free0
  lfence
Lu_ifma521lanes5_free0:
  ret
  .p2align 4
Lu_ifma521lanes6:
  prefetcht1 0(%r10)
  prefetcht1 64(%r10)
  prefetcht1 128(%r10)
  prefetcht1 192(%r10)
  addq $256, %r10
  vmovdqu64 64(%rsi), %ymm16
  vmovdqu64 256(%rsi), %ymm17
  vmovdqu64 96(%rax), %ymm18
  vpmadd52luq %ymm16, %ymm16, %ymm18
  vpxorq %xmm19, %xmm19, %xmm19
  vpaddq %ymm17, %ymm17, %ymm20
  vpxorq %xmm21, %xmm21, %xmm21
  vmovdqu64 128(%rsi), %ymm22
  vmovdqu64 288(%rsi), %ymm23
  vpaddq %ymm23, %ymm23, %ymm24
  vmovdqu64 64(%rax), %ymm25
  vpmadd52huq %ymm20, %ymm17, %ymm19
  vpmadd52huq %ymm22, %ymm22, %ymm21
  vpxorq %xmm26, %xmm26, %xmm26
  vpxorq %xmm27, %xmm27, %xmm27
  vmovdqu64 160(%rsi), %ymm28
  vmovdqu64 0(%rax), %ymm29
  vmovdqu64 192(%rsi), %ymm30
  vmovdqu64 0(%rsi), %ymm31
  vpmadd52luq %ymm31, %ymm20, %ymm25
  vpaddq %ymm30, %ymm30, %ymm0
  vmovdqu 224(%rsi), %ymm1
  vmovdqu 32(%rax), %ymm2
  vpaddq %ymm1, %ymm1, %ymm3
  vpmadd52luq %ymm22, %ymm22, %ymm25
  vpaddq %ymm31, %ymm31, %ymm4
  vpmadd52huq %ymm16, %ymm16, %ymm26
  vpmadd52luq %ymm20, %ymm17, %ymm29
  vpmadd52luq %ymm3, %ymm24, %ymm29
  vpmadd52luq %ymm0, %ymm30, %ymm2
  vpaddq %ymm22, %ymm22, %ymm5
  vmovdqu 96(%rsi), %ymm6
  vpmadd52luq %ymm31, %ymm5, %ymm18
  vpmadd52huq %ymm0, %ymm30, %ymm27
  vmovdqu 32(%rsi), %ymm7
  vmovdqu 160(%rax), %ymm8
  vpaddq %ymm28, %ymm28, %ymm9
  vpmadd52huq %ymm3, %ymm24, %ymm19
  vpmadd52huq %ymm6, %ymm9, %ymm21
  vpmadd52huq %ymm9, %ymm3, %ymm27
  vpmadd52luq %ymm16, %ymm0, %ymm25
  vpmadd52huq %ymm5, %ymm20, %ymm27
  vmovdqu 320(%rsi), %ymm10
  vpaddq %ymm10, %ymm10, %ymm11
  vpmadd52luq %ymm20, %ymm11, %ymm8
  vpmadd52luq %ymm28, %ymm4, %ymm29
  vpmadd52huq %ymm0, %ymm11, %ymm19
  vpmadd52luq %ymm11, %ymm9, %ymm18
  vpmadd52huq %ymm31, %ymm5, %ymm26
  vpmadd52luq %ymm9, %ymm3, %ymm2
  vpmadd52huq %ymm16, %ymm0, %ymm21
  vpmadd52huq %ymm28, %ymm4, %ymm19
  vpmadd52luq %ymm7, %ymm3, %ymm25
  vpaddq %ymm6, %ymm6, %ymm12
  vpmadd52huq %ymm7, %ymm12, %ymm26
  vmovdqu 128(%rax), %ymm13
  vpaddq %ymm7, %ymm7, %ymm14
  vpmadd52luq %ymm5, %ymm20, %ymm2
  vpmadd52huq %ymm7, %ymm3, %ymm21
  vpmadd52luq %ymm12, %ymm24, %ymm2
  vpmadd52luq %ymm24, %ymm0, %ymm18
  vpaddq %ymm16, %ymm16, %ymm15
  vpmadd52luq %ymm15, %ymm11, %ymm2
  vpmadd52luq %ymm31, %ymm31, %ymm13
  vpmadd52luq %ymm22, %ymm14, %ymm29
  vpmadd52huq %ymm11, %ymm24, %ymm21
  vpmadd52huq %ymm31, %ymm20, %ymm21
  vpmadd52luq %ymm7, %ymm12, %ymm18
  vpmadd52luq %ymm20, %ymm3, %ymm18
  vpsllq $5, %ymm21, %ymm21
  vpaddq %ymm21, %ymm18, %ymm18
  vmovdqu64 %ymm18, 2432(%r14)
  vpmadd52huq %ymm7, %ymm4, %ymm27
  vpmadd52huq %ymm15, %ymm11, %ymm27
  vpmadd52huq %ymm6, %ymm15, %ymm19
  vpmadd52huq %ymm12, %ymm24, %ymm27
  vpmadd52luq %ymm0, %ymm11, %ymm29
  vpmadd52huq %ymm11, %ymm9, %ymm26
  vpmadd52huq %ymm22, %ymm14, %ymm19
  vpmadd52luq %ymm11, %ymm24, %ymm25
  vpxorq %xmm18, %xmm18, %xmm18
  vpmadd52luq %ymm6, %ymm9, %ymm25
  vpsllq $5, %ymm19, %ymm19
  vpmadd52luq %ymm7, %ymm4, %ymm2
  vpsllq $4, %ymm27, %ymm21
  vpaddq %ymm21, %ymm25, %ymm21
  vmovdqu64 %ymm21, 2464(%r14)
  vpxorq %xmm21, %xmm21, %xmm21
  vpmadd52huq %ymm24, %ymm0, %ymm26
  vpmadd52huq %ymm24, %ymm23, %ymm18
  vpxorq %xmm25, %xmm25, %xmm25
  vpaddq %ymm19, %ymm2, %ymm2
  vpxorq %xmm19, %xmm19, %xmm19
  vpmadd52huq %ymm31, %ymm31, %ymm21
  vpmadd52huq %ymm20, %ymm3, %ymm26
  vpmadd52luq %ymm6, %ymm15, %ymm29
  vmovdqu64 192(%rax), %ymm27
  vmovdqu %ymm2, 2496(%r14)
  vpmadd52luq %ymm9, %ymm24, %ymm27
  vpmadd52huq %ymm0, %ymm20, %ymm25
  vpmadd52huq %ymm20, %ymm11, %ymm18
  vpmadd52luq %ymm24, %ymm15, %ymm13
  vpmadd52luq %ymm3, %ymm1, %ymm27
  vpmadd52huq %ymm28, %ymm28, %ymm19
  vpmadd52huq %ymm6, %ymm3, %ymm19
  vpmadd52luq %ymm11, %ymm14, %ymm13
  vpmadd52huq %ymm22, %ymm0, %ymm19
  vpmadd52luq %ymm0, %ymm20, %ymm27
  vpmadd52huq %ymm16, %ymm20, %ymm19
  vpmadd52huq %ymm1, %ymm4, %ymm18
  vpmadd52huq %ymm11, %ymm14, %ymm21
  vpmadd52huq %ymm7, %ymm24, %ymm19
  vpmadd52huq %ymm30, %ymm14, %ymm18
  vpmadd52luq %ymm24, %ymm23, %ymm8
  vpmadd52luq %ymm3, %ymm5, %ymm13
  vmovdqu 224(%rax), %ymm2
  vpmadd52huq %ymm9, %ymm24, %ymm25
  vpmadd52luq %ymm30, %ymm14, %ymm8
  vpmadd52luq %ymm0, %ymm9, %ymm13
  vpmadd52luq %ymm6, %ymm3, %ymm2
  vpmadd52huq %ymm3, %ymm5, %ymm21
  vpmadd52luq %ymm16, %ymm20, %ymm2
  vpmadd52luq %ymm5, %ymm11, %ymm27
  vpmadd52huq %ymm5, %ymm11, %ymm25
  vpmadd52luq %ymm22, %ymm0, %ymm2
  vpmadd52huq %ymm24, %ymm15, %ymm21
  vpmadd52huq %ymm6, %ymm4, %ymm25
  vpmadd52huq %ymm16, %ymm14, %ymm25
  vpmadd52huq %ymm20, %ymm12, %ymm21
  vpmadd52huq %ymm3, %ymm1, %ymm25
  vpmadd52luq %ymm20, %ymm12, %ymm13
  vpmadd52luq %ymm1, %ymm4, %ymm8
  vpmadd52luq %ymm6, %ymm4, %ymm27
  vpmadd52luq %ymm28, %ymm15, %ymm8
  vpmadd52luq %ymm22, %ymm12, %ymm8
  vpmadd52huq %ymm22, %ymm12, %ymm18
  vpmadd52luq %ymm7, %ymm24, %ymm2
  vpmadd52huq %ymm28, %ymm15, %ymm18
  vpmadd52huq %ymm0, %ymm9, %ymm21
  vpsllq $4, %ymm21, %ymm21
  vpaddq %ymm21, %ymm8, %ymm8
  vmovdqu64 288(%rax), %ymm21
  vpmadd52luq %ymm7, %ymm7, %ymm21
  vpsllq $5, %ymm26, %ymm22
  vpxorq %xmm26, %xmm26, %xmm26
  vpmadd52luq %ymm31, %ymm11, %ymm2
  vpsllq $5, %ymm18, %ymm18
  vpmadd52luq %ymm16, %ymm14, %ymm27
  vpaddq %ymm22, %ymm13, %ymm13
  vpxorq %xmm22, %xmm22, %xmm22
  vpmadd52huq %ymm31, %ymm11, %ymm19
  vpmadd52huq %ymm11, %ymm10, %ymm26
  vpaddq %ymm18, %ymm27, %ymm18
  vpmadd52huq %ymm6, %ymm6, %ymm22
  vpsllq $4, %ymm25, %ymm25
  vmovdqu64 256(%rax), %ymm27
  vpmadd52luq %ymm6, %ymm6, %ymm27
  vpmadd52luq %ymm28, %ymm28, %ymm2
  vpaddq %ymm25, %ymm2, %ymm2
  vpxorq %xmm25, %xmm25, %xmm25
  vpmadd52luq %ymm31, %ymm15, %ymm21
  vmovdqu 320(%rax), %ymm6
  vpmadd52luq %ymm24, %ymm5, %ymm21
  vpmadd52huq %ymm24, %ymm5, %ymm25
  vpmadd52huq %ymm7, %ymm7, %ymm25
  vpmadd52luq %ymm31, %ymm0, %ymm27
  vpmadd52luq %ymm3, %ymm0, %ymm21
  vpsllq $5, %ymm19, %ymm19
  vpmadd52huq %ymm11, %ymm12, %ymm25
  vpmadd52luq %ymm11, %ymm10, %ymm6
  vpmadd52huq %ymm30, %ymm12, %ymm26
  vpmadd52huq %ymm23, %ymm4, %ymm26
  vpmadd52luq %ymm11, %ymm12, %ymm21
  vpmadd52luq %ymm23, %ymm4, %ymm6
  vpmadd52huq %ymm31, %ymm0, %ymm22
  vpsrlq $48, %ymm18, %ymm4
  vpsrlq $47, %ymm8, %ymm10
  vpbroadcastq Lu_constants+288(%rip), %ymm23
  vpternlogq $234, 480(%rax), %ymm23, %ymm18
  vpmadd52luq %ymm16, %ymm5, %ymm27
  vpaddq %ymm10, %ymm18, %ymm10
  vmovdqu %ymm10, 96(%rdi)
  vpmadd52huq %ymm11, %ymm3, %ymm22
  vpmadd52huq %ymm17, %ymm14, %ymm26
  vpmadd52luq %ymm7, %ymm9, %ymm27
  vpmadd52huq %ymm31, %ymm15, %ymm25
  vpmadd52luq %ymm1, %ymm15, %ymm6
  vpmadd52luq %ymm11, %ymm3, %ymm27
  vmovdqu 2464(%r14), %ymm10
  vpmadd52huq %ymm7, %ymm9, %ymm22
  vpmadd52huq %ymm16, %ymm5, %ymm22
  vpsrlq $47, %ymm2, %ymm7
  vpsrlq $47, %ymm10, %ymm11
  vpmadd52huq %ymm20, %ymm9, %ymm25
  vpmadd52huq %ymm24, %ymm20, %ymm22
  vpbroadcastq Lu_constants+384(%rip), %ymm16
  vpternlogq $234, 512(%rax), %ymm16, %ymm2
  vpaddq %ymm4, %ymm2, %ymm2
  vpsllq $5, %ymm22, %ymm4
  vmovdqu64 2432(%r14), %ymm18
  vpmadd52luq %ymm28, %ymm5, %ymm6
  vpmadd52luq %ymm24, %ymm20, %ymm27
  vpmadd52huq %ymm3, %ymm0, %ymm25
  vpsrlq $47, %ymm18, %ymm0
  vpmadd52luq %ymm17, %ymm14, %ymm6
  vpmadd52luq %ymm30, %ymm12, %ymm6
  vpsllq $4, %ymm25, %ymm3
  vmovdqu 2496(%r14), %ymm12
  vpmadd52huq %ymm1, %ymm15, %ymm26
  vpmadd52luq %ymm20, %ymm9, %ymm21
  vpsrlq $48, %ymm12, %ymm1
  vpaddq %ymm4, %ymm21, %ymm4
  vpternlogq $234, 352(%rax), %ymm16, %ymm10
  vpaddq %ymm3, %ymm6, %ymm3
  vpternlogq $234, 384(%rax), %ymm16, %ymm18
  vpmadd52huq %ymm28, %ymm5, %ymm26
  vpsllq $5, %ymm26, %ymm5
  vpaddq %ymm5, %ymm29, %ymm5
  vpsrlq $48, %ymm4, %ymm6
  vpternlogq $234, 448(%rax), %ymm16, %ymm8
  vpsrlq $48, %ymm13, %ymm9
  vpternlogq $234, 416(%rax), %ymm23, %ymm13
  vpsrlq $47, %ymm3, %ymm14
  vpsrlq $47, %ymm5, %ymm15
  vpaddq %ymm9, %ymm8, %ymm8
  vpternlogq $234, 640(%rax), %ymm16, %ymm5
  vpaddq %ymm1, %ymm10, %ymm1
  vpaddq %ymm11, %ymm18, %ymm9
  vpaddq %ymm0, %ymm13, %ymm0
  vmovdqu %ymm0, 0(%rdi)
  vmovdqu %ymm2, 320(%rdi)
  vmovdqu %ymm9, 128(%rdi)
  vmovdqu %ymm1, 256(%rdi)
  vpaddq %ymm14, %ymm5, %ymm0
  vpternlogq $234, 608(%rax), %ymm16, %ymm3
  vpaddq %ymm6, %ymm3, %ymm1
  vmovdqu %ymm1, 288(%rdi)
  vpaddq %ymm19, %ymm27, %ymm1
  vpsrlq $47, %ymm1, %ymm2
  vpternlogq $234, 544(%rax), %ymm16, %ymm1
  vpaddq %ymm7, %ymm1, %ymm1
  vpternlogq $234, 672(%rax), %ymm23, %ymm12
  vmovdqu %ymm1, 192(%rdi)
  vpaddq %ymm15, %ymm12, %ymm1
  vpternlogq $234, 576(%rax), %ymm23, %ymm4
  vpaddq %ymm2, %ymm4, %ymm2
  vmovdqu %ymm2, 64(%rdi)
  vmovdqu %ymm8, 224(%rdi)
  vmovdqu %ymm0, 160(%rdi)
  vmovdqu %ymm1, 32(%rdi)
  testl %ebp, %ebp
  je Lu_ifma521lanes6_free0
  lfence
Lu_ifma521lanes6_free0:
  ret
  .p2align 4
Lu_ifma521lanes7:
  prefetcht1 0(%r10)
  prefetcht1 64(%r10)
  prefetcht1 128(%r10)
  prefetcht1 192(%r10)
  addq $256, %r10
  vpxorq %xmm16, %xmm16, %xmm16
  vmovdqu64 256(%rsi), %ymm17
  vpaddq %ymm17, %ymm17, %ymm18
  vpmadd52huq %ymm18, %ymm17, %ymm16
  vmovdqu64 288(%rsi), %ymm19
  vmovdqu64 160(%rax), %ymm20
  vmovdqu64 224(%rsi), %ymm21
  vpaddq %ymm21, %ymm21, %ymm22
  vpaddq %ymm19, %ymm19, %ymm23
  vmovdqu64 64(%rsi), %ymm24
  vmovdqu64 128(%rsi), %ymm25
  vmovdqu64 32(%rsi), %ymm26
  vpaddq %ymm25, %ymm25, %ymm27
  vpxorq %xmm28, %xmm28, %xmm28
  vpxorq %xmm29, %xmm29, %xmm29
  vmovdqu64 32(%rax), %ymm30
  vmovdqu64 64(%rax), %ymm31
  vmovdqu 96(%rsi), %ymm0
  vmovdqu 0(%rsi), %ymm1
  vmovdqu 0(%rax), %ymm2
  vpaddq %ymm0, %ymm0, %ymm3
  vpxorq %xmm4, %xmm4, %xmm4
  vmovdqu 320(%rsi), %ymm5
  vpmadd52huq %ymm22, %ymm23, %ymm16
  vpmadd52luq %ymm25, %ymm3, %ymm20
  vpmadd52luq %ymm27, %ymm18, %ymm30
  vpmadd52huq %ymm26, %ymm3, %ymm4
  vpmadd52luq %ymm18, %ymm17, %ymm2
  vpaddq %ymm26, %ymm26, %ymm6
  vpmadd52luq %ymm1, %ymm18, %ymm31
  vpmadd52luq %ymm22, %ymm23, %ymm2
  vpmadd52huq %ymm25, %ymm25, %ymm29
  vpmadd52luq %ymm3, %ymm23, %ymm30
  vpaddq %ymm24, %ymm24, %ymm7
  vpaddq %ymm5, %ymm5, %ymm8
  vpmadd52huq %ymm25, %ymm6, %ymm16
  vmovdqu 160(%rsi), %ymm9
  vpmadd52huq %ymm3, %ymm23, %ymm28
  vpmadd52huq %ymm18, %ymm22, %ymm4
  vpxorq %xmm10, %xmm10, %xmm10
  vpmadd52huq %ymm8, %ymm23, %ymm29
  vpmadd52huq %ymm27, %ymm18, %ymm28
  vpmadd52luq %ymm26, %ymm22, %ymm31
  vpmadd52luq %ymm7, %ymm8, %ymm30
  vmovdqu 96(%rax), %ymm11
  vpmadd52luq %ymm26, %ymm3, %ymm11
  vpmadd52huq %ymm1, %ymm18, %ymm29
  vpmadd52huq %ymm0, %ymm7, %ymm16
  vpmadd52luq %ymm25, %ymm25, %ymm31
  vpmadd52luq %ymm9, %ymm7, %ymm20
  vpmadd52huq %ymm23, %ymm19, %ymm10
  vpmadd52huq %ymm26, %ymm22, %ymm29
  vpmadd52luq %ymm18, %ymm22, %ymm11
  vmovdqu 192(%rsi), %ymm12
  vpaddq %ymm12, %ymm12, %ymm13
  vpmadd52luq %ymm24, %ymm13, %ymm31
  vpmadd52huq %ymm13, %ymm8, %ymm16
  vpmadd52luq %ymm13, %ymm8, %ymm2
  vpmadd52luq %ymm24, %ymm24, %ymm11
  vpmadd52huq %ymm13, %ymm12, %ymm28
  vpmadd52huq %ymm24, %ymm13, %ymm29
  vpmadd52huq %ymm7, %ymm8, %ymm28
  vpmadd52luq %ymm13, %ymm12, %ymm30
  vpaddq %ymm9, %ymm9, %ymm14
  vpmadd52luq %ymm23, %ymm13, %ymm11
  vpmadd52huq %ymm0, %ymm14, %ymm29
  vpmadd52luq %ymm1, %ymm27, %ymm11
  vpsllq $5, %ymm29, %ymm15
  vpmadd52luq %ymm14, %ymm22, %ymm30
  vpaddq %ymm1, %ymm1, %ymm29
  vpmadd52luq %ymm26, %ymm29, %ymm30
  vpmadd52huq %ymm9, %ymm29, %ymm16
  vpsllq $5, %ymm16, %ymm16
  vpaddq %ymm16, %ymm30, %ymm16
  vpmadd52luq %ymm8, %ymm14, %ymm11
  vpaddq %ymm15, %ymm11, %ymm11
  vpxorq %xmm30, %xmm30, %xmm30
  vpmadd52huq %ymm14, %ymm22, %ymm28
  vpmadd52luq %ymm0, %ymm14, %ymm31
  vpmadd52huq %ymm8, %ymm14, %ymm4
  vmovdqu64 %ymm16, 2496(%r14)
  vpmadd52huq %ymm1, %ymm1, %ymm30
  vpmadd52huq %ymm26, %ymm29, %ymm28
  vpmadd52luq %ymm23, %ymm19, %ymm20
  vmovdqu64 192(%rax), %ymm16
  vpmadd52luq %ymm22, %ymm21, %ymm16
  vmovdqu 128(%rax), %ymm15
  vpsllq $4, %ymm28, %ymm28
  vpmadd52huq %ymm18, %ymm3, %ymm30
  vpmadd52luq %ymm8, %ymm6, %ymm15
  vpmadd52huq %ymm18, %ymm8, %ymm10
  vpmadd52huq %ymm8, %ymm6, %ymm30
  vpmadd52huq %ymm24, %ymm24, %ymm4
  vpmadd52luq %ymm8, %ymm23, %ymm31
  vpaddq %ymm28, %ymm31, %ymm28
  vpmadd52luq %ymm14, %ymm23, %ymm16
  vpmadd52huq %ymm23, %ymm7, %ymm30
  vpmadd52luq %ymm9, %ymm29, %ymm2
  vpmadd52luq %ymm22, %ymm27, %ymm15
  vpmadd52luq %ymm0, %ymm29, %ymm16
  vmovdqu64 %ymm28, 2432(%r14)
  vpmadd52luq %ymm18, %ymm8, %ymm20
  vpmadd52huq %ymm1, %ymm27, %ymm4
  vpxorq %xmm28, %xmm28, %xmm28
  vpmadd52huq %ymm21, %ymm29, %ymm10
  vmovdqu64 224(%rax), %ymm31
  vpmadd52luq %ymm23, %ymm7, %ymm15
  vpmadd52huq %ymm0, %ymm29, %ymm28
  vpmadd52huq %ymm13, %ymm14, %ymm30
  vpmadd52luq %ymm0, %ymm7, %ymm2
  vpmadd52huq %ymm9, %ymm7, %ymm10
  vmovdqu %ymm11, 2464(%r14)
  vpmadd52huq %ymm22, %ymm21, %ymm28
  vpmadd52luq %ymm21, %ymm29, %ymm20
  vmovdqu 256(%rax), %ymm11
  vpmadd52luq %ymm26, %ymm23, %ymm31
  vpmadd52luq %ymm26, %ymm14, %ymm11
  vpmadd52luq %ymm23, %ymm18, %ymm11
  vpmadd52luq %ymm1, %ymm1, %ymm15
  vpmadd52luq %ymm25, %ymm6, %ymm2
  vpmadd52huq %ymm14, %ymm23, %ymm28
  vpmadd52luq %ymm1, %ymm13, %ymm11
  vpmadd52luq %ymm24, %ymm6, %ymm16
  vpmadd52huq %ymm25, %ymm3, %ymm10
  vpmadd52huq %ymm12, %ymm6, %ymm10
  vpmadd52luq %ymm27, %ymm8, %ymm16
  vpmadd52huq %ymm22, %ymm27, %ymm30
  vpmadd52luq %ymm13, %ymm14, %ymm15
  vpsllq $4, %ymm30, %ymm30
  vpmadd52luq %ymm25, %ymm13, %ymm31
  vpmadd52luq %ymm13, %ymm18, %ymm16
  vpsllq $5, %ymm10, %ymm10
  vpaddq %ymm10, %ymm16, %ymm10
  vpmadd52luq %ymm18, %ymm3, %ymm15
  vpxorq %xmm16, %xmm16, %xmm16
  vpmadd52luq %ymm12, %ymm6, %ymm20
  vpmadd52huq %ymm23, %ymm13, %ymm4
  vpsllq $5, %ymm4, %ymm4
  vpaddq %ymm30, %ymm20, %ymm20
  vpxorq %xmm30, %xmm30, %xmm30
  vpmadd52huq %ymm25, %ymm13, %ymm30
  vpaddq %ymm4, %ymm15, %ymm4
  vpmadd52huq %ymm9, %ymm9, %ymm30
  vpmadd52huq %ymm23, %ymm27, %ymm16
  vpmadd52huq %ymm24, %ymm6, %ymm28
  vpxorq %xmm25, %xmm25, %xmm25
  vpmadd52luq %ymm1, %ymm8, %ymm31
  vpmadd52luq %ymm0, %ymm0, %ymm11
  vmovdqu 320(%rax), %ymm15
  vpmadd52huq %ymm13, %ymm18, %ymm28
  vpmadd52luq %ymm24, %ymm18, %ymm31
  vpmadd52luq %ymm8, %ymm5, %ymm15
  vpmadd52huq %ymm8, %ymm5, %ymm25
  vpxorq %xmm5, %xmm5, %xmm5
  vpmadd52huq %ymm0, %ymm0, %ymm5
  vpmadd52huq %ymm1, %ymm13, %ymm5
  vpmadd52luq %ymm9, %ymm9, %ymm31
  vpmadd52huq %ymm26, %ymm26, %ymm16
  vpmadd52huq %ymm0, %ymm22, %ymm30
  vpmadd52huq %ymm24, %ymm18, %ymm30
  vpmadd52huq %ymm24, %ymm27, %ymm5
  vpmadd52luq %ymm0, %ymm22, %ymm31
  vpsubq 0(%rdx), %ymm4, %ymm0
  vpmadd52luq %ymm19, %ymm29, %ymm15
  vpmadd52huq %ymm27, %ymm8, %ymm28
  vpsllq $4, %ymm28, %ymm4
  vpmadd52huq %ymm26, %ymm23, %ymm30
  vpsrlq $48, %ymm0, %ymm28
  vpmadd52huq %ymm8, %ymm3, %ymm16
  vpaddq %ymm4, %ymm31, %ymm4
  vpsubq 320(%rdx), %ymm4, %ymm4
  vpmadd52huq %ymm23, %ymm18, %ymm5
  vpmadd52huq %ymm21, %ymm7, %ymm25
  vmovdqu64 288(%rax), %ymm31
  vpmadd52luq %ymm23, %ymm27, %ymm31
  vpmadd52huq %ymm12, %ymm3, %ymm25
  vpmadd52huq %ymm1, %ymm8, %ymm30
  vpmadd52luq %ymm9, %ymm27, %ymm15
  vpmadd52huq %ymm19, %ymm29, %ymm25
  vpmadd52huq %ymm22, %ymm13, %ymm16
  vmovdqu64 2432(%r14), %ymm19
  vpmadd52luq %ymm8, %ymm3, %ymm31
  vpbroadcastq Lu_constants+288(%rip), %ymm23
  vmovdqu64 2496(%r14), %ymm29
  vpmadd52luq %ymm12, %ymm3, %ymm15
  vpmadd52luq %ymm8, %ymm22, %ymm11
  vpmadd52huq %ymm8, %ymm22, %ymm5
  vpmadd52huq %ymm1, %ymm7, %ymm16
  vpsllq $5, %ymm30, %ymm3
  vpmadd52luq %ymm17, %ymm6, %ymm15
  vpmadd52huq %ymm18, %ymm14, %ymm16
  vmovdqu 2464(%r14), %ymm8
  vpmadd52luq %ymm21, %ymm7, %ymm15
  vpsubq 32(%rdx), %ymm29, %ymm12
  vpmadd52luq %ymm26, %ymm26, %ymm31
  vpsrlq $48, %ymm12, %ymm21
  vpternlogq $234, 416(%rax), %ymm23, %ymm0
  vpsllq $4, %ymm16, %ymm16
  vpaddq %ymm16, %ymm15, %ymm15
  vpsrlq $47, %ymm4, %ymm16
  vpbroadcastq Lu_constants+384(%rip), %ymm29
  vpsubq 128(%rdx), %ymm8, %ymm8
  vpsubq 96(%rdx), %ymm10, %ymm10
  vpsrlq $47, %ymm8, %ymm30
  vpternlogq $234, 384(%rax), %ymm29, %ymm8
  vpmadd52luq %ymm1, %ymm7, %ymm31
  vpsubq 224(%rdx), %ymm20, %ymm1
  vpsrlq $47, %ymm1, %ymm7
  vpternlogq $234, 448(%rax), %ymm29, %ymm1
  vpmadd52huq %ymm26, %ymm14, %ymm5
  vpmadd52luq %ymm18, %ymm14, %ymm31
  vpternlogq $234, 672(%rax), %ymm23, %ymm12
  vpaddq %ymm28, %ymm1, %ymm1
  vpmadd52huq %ymm17, %ymm6, %ymm25
  vpsrlq $48, %ymm10, %ymm6
  vpaddq %ymm30, %ymm0, %ymm0
  vmovdqu %ymm0, 0(%rdi)
  vpsllq $5, %ymm5, %ymm0
  vpmadd52luq %ymm24, %ymm27, %ymm11
  vpternlogq $234, 512(%rax), %ymm29, %ymm4
  vpaddq %ymm3, %ymm11, %ymm3
  vpsubq 192(%rdx), %ymm3, %ymm3
  vpaddq %ymm6, %ymm4, %ymm4
  vpternlogq $234, 480(%rax), %ymm23, %ymm10
  vpaddq %ymm7, %ymm10, %ymm5
  vpsubq 256(%rdx), %ymm19, %ymm6
  vpsrlq $47, %ymm6, %ymm7
  vpsrlq $47, %ymm3, %ymm10
  vpmadd52huq %ymm9, %ymm27, %ymm25
  vmovdqu %ymm4, 320(%rdi)
  vpsubq 288(%rdx), %ymm15, %ymm4
  vpternlogq $234, 544(%rax), %ymm29, %ymm3
  vpmadd52luq %ymm22, %ymm13, %ymm31
  vpaddq %ymm0, %ymm31, %ymm0
  vpaddq %ymm16, %ymm3, %ymm3
  vpaddq %ymm7, %ymm8, %ymm7
  vpternlogq $234, 352(%rax), %ymm29, %ymm6
  vmovdqu %ymm1, 224(%rdi)
  vpsrlq $47, %ymm4, %ymm1
  vpsubq 64(%rdx), %ymm0, %ymm0
  vpsrlq $48, %ymm0, %ymm8
  vpaddq %ymm21, %ymm6, %ymm6
  vmovdqu %ymm7, 128(%rdi)
  vpsllq $5, %ymm25, %ymm7
  vpaddq %ymm7, %ymm2, %ymm2
  vmovdqu %ymm5, 96(%rdi)
  vpsubq 160(%rdx), %ymm2, %ymm2
  vpsrlq $47, %ymm2, %ymm5
  vpaddq %ymm5, %ymm12, %ymm5
  vmovdqu %ymm5, 32(%rdi)
  vmovdqu %ymm3, 192(%rdi)
  vpternlogq $234, 608(%rax), %ymm29, %ymm4
  vpternlogq $234, 576(%rax), %ymm23, %ymm0
  vpaddq %ymm10, %ymm0, %ymm0
  vpternlogq $234, 640(%rax), %ymm29, %ymm2
  vpaddq %ymm1, %ymm2, %ymm1
  vmovdqu %ymm0, 64(%rdi)
  vmovdqu %ymm1, 160(%rdi)
  vpaddq %ymm8, %ymm4, %ymm0
  vmovdqu %ymm0, 288(%rdi)
  vmovdqu %ymm6, 256(%rdi)
  testl %ebp, %ebp
  je Lu_ifma521lanes7_free0
  lfence
Lu_ifma521lanes7_free0:
  ret
  .p2align 4
Lu_ifma521lanes8:
  vpbroadcastq Lu_constants+760(%rip), %ymm0
  vmovdqu 256(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq 256(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vpbroadcastq Lu_constants+768(%rip), %ymm0
  vmovdqu 128(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm1, %ymm2, %ymm1
  vpsubq 128(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpbroadcastq Lu_constants+776(%rip), %ymm1
  vmovdqu 0(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vpsubq 0(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 0(%rdi)
  vpbroadcastq Lu_constants+736(%rip), %ymm1
  vmovdqu 224(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vpsubq 224(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpbroadcastq Lu_constants+784(%rip), %ymm1
  vmovdqu 96(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vpsubq 96(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 96(%rdi)
  vpbroadcastq Lu_constants+648(%rip), %ymm1
  vmovdqu 320(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vpsubq 320(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 320(%rdi)
  vmovdqu 192(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq 192(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq Lu_constants+360(%rip), %ymm0
  vmovdqu 64(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq 64(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq Lu_constants+792(%rip), %ymm0
  vmovdqu 288(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq 288(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vpbroadcastq Lu_constants+464(%rip), %ymm0
  vmovdqu 160(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq 160(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq Lu_constants+800(%rip), %ymm0
  vmovdqu 32(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq 32(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  nop
  nop
  nop
  nop
  ret
  .p2align 4
Lu_ifma521lanes9:
  prefetcht1 0(%r10)
  prefetcht1 64(%r10)
  prefetcht1 128(%r10)
  prefetcht1 192(%r10)
  addq $256, %r10
  vmovdqu 256(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vmovdqu 0(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm16
  vmovdqu 32(%rsi), %ymm3
  vmovdqu 0(%rdx), %ymm4
  vmovdqu 320(%rsi), %ymm5
  vpaddq %ymm5, %ymm5, %ymm5
  vmovdqu 96(%rdx), %ymm6
  vpsubq %ymm6, %ymm4, %ymm17
  vmovdqu 128(%rsi), %ymm4
  vmovdqu64 160(%rax), %ymm18
  vmovdqu 224(%rsi), %ymm7
  vmovdqu 192(%rsi), %ymm8
  vmovdqu 288(%rsi), %ymm9
  vpaddq %ymm9, %ymm9, %ymm9
  vpaddq %ymm3, %ymm9, %ymm19
  vmovdqu 320(%rdx), %ymm10
  vpxorq %xmm20, %xmm20, %xmm20
  vpxorq %xmm21, %xmm21, %xmm21
  vmovdqu 224(%rcx), %ymm11
  vmovdqu 256(%rcx), %ymm12
  vmovdqu 128(%rdx), %ymm13
  vpsubq %ymm10, %ymm13, %ymm22
  vmovdqu 288(%rdx), %ymm10
  vpsubq %ymm10, %ymm6, %ymm23
  vmovdqu64 32(%rax), %ymm24
  vmovdqu64 192(%rax), %ymm25
  vmovdqu 64(%rsi), %ymm6
  vmovdqu 32(%rdx), %ymm10
  vmovdqu64 224(%rax), %ymm26
  vpmadd52luq %ymm23, %ymm19, %ymm24
  vmovdqu64 0(%rax), %ymm27
  vmovdqu 160(%rsi), %ymm14
  vpaddq %ymm14, %ymm5, %ymm28
  vpsubq %ymm13, %ymm10, %ymm29
  vpaddq %ymm4, %ymm9, %ymm4
  vpaddq %ymm6, %ymm0, %ymm0
  vpmadd52huq %ymm17, %ymm0, %ymm26
  vpmadd52huq %ymm22, %ymm19, %ymm21
  vmovdqu64 64(%rax), %ymm30
  vmovdqu64 160(%rdx), %ymm31
  vmovdqu 64(%rdx), %ymm13
  vpxorq %xmm14, %xmm14, %xmm14
  vmovdqu %ymm4, 2688(%r14)
  vmovdqu64 %ymm19, 2528(%r14)
  vpsubq %ymm31, %ymm13, %ymm15
  vpmadd52huq %ymm15, %ymm28, %ymm18
  vpaddq %ymm3, %ymm7, %ymm3
  vpmadd52luq %ymm29, %ymm3, %ymm25
  vpmadd52huq %ymm23, %ymm19, %ymm14
  vpmadd52huq %ymm17, %ymm3, %ymm18
  vpmadd52luq %ymm22, %ymm19, %ymm30
  vpaddq %ymm7, %ymm7, %ymm7
  vmovdqu %ymm7, 2592(%r14)
  vpaddq %ymm7, %ymm5, %ymm19
  vmovdqu64 %ymm23, 2816(%r14)
  vpmadd52huq %ymm29, %ymm28, %ymm20
  vmovdqu %ymm1, 2496(%r14)
  vpmadd52huq %ymm15, %ymm4, %ymm20
  vpmadd52luq %ymm22, %ymm19, %ymm27
  vpmadd52huq %ymm31, %ymm19, %ymm14
  vpaddq %ymm5, %ymm6, %ymm1
  vpmadd52huq %ymm29, %ymm3, %ymm26
  vmovdqu64 %ymm28, 2624(%r14)
  vmovdqu %ymm1, 2720(%r14)
  vpmadd52luq %ymm31, %ymm19, %ymm24
  vpmadd52huq %ymm22, %ymm16, %ymm14
  vmovdqu %ymm3, 2432(%r14)
  vpmadd52huq %ymm31, %ymm16, %ymm21
  vpaddq %ymm8, %ymm2, %ymm2
  vmovdqu 96(%rax), %ymm6
  vpmadd52luq %ymm17, %ymm2, %ymm6
  vpmadd52luq %ymm17, %ymm0, %ymm25
  vpmadd52huq %ymm17, %ymm2, %ymm20
  vmovdqu %ymm0, 2464(%r14)
  vmovdqu %ymm2, 2560(%r14)
  vmovdqu 128(%rax), %ymm0
  vpxorq %xmm7, %xmm7, %xmm7
  vpmadd52huq %ymm23, %ymm1, %ymm21
  vpmadd52huq %ymm29, %ymm2, %ymm18
  vpmadd52luq %ymm31, %ymm16, %ymm30
  vpmadd52luq %ymm29, %ymm28, %ymm6
  vpaddq %ymm8, %ymm8, %ymm8
  vpmadd52huq %ymm22, %ymm19, %ymm7
  vmovdqu64 320(%rcx), %ymm19
  vpmadd52huq %ymm23, %ymm16, %ymm7
  vpmadd52luq %ymm15, %ymm28, %ymm0
  vpmadd52luq %ymm29, %ymm2, %ymm0
  vpmadd52luq %ymm17, %ymm3, %ymm0
  vpaddq %ymm11, %ymm11, %ymm3
  vmovdqu %ymm3, 2752(%r14)
  vpaddq %ymm8, %ymm9, %ymm17
  vpmadd52huq %ymm31, %ymm17, %ymm7
  vpmadd52huq %ymm15, %ymm2, %ymm26
  vpmadd52luq %ymm23, %ymm16, %ymm27
  vpmadd52luq %ymm15, %ymm4, %ymm6
  vpmadd52luq %ymm15, %ymm2, %ymm25
  vpaddq %ymm19, %ymm19, %ymm2
  vmovdqu 320(%r8), %ymm4
  vpmadd52luq %ymm23, %ymm1, %ymm30
  vmovdqu 64(%rcx), %ymm1
  vpmadd52luq %ymm22, %ymm16, %ymm24
  vmovdqu64 160(%r8), %ymm16
  vmovdqu 128(%r8), %ymm15
  vpaddq %ymm3, %ymm2, %ymm19
  vpmadd52luq %ymm31, %ymm17, %ymm27
  vmovdqu 0(%r8), %ymm3
  vmovdqu64 96(%r8), %ymm17
  vpsubq %ymm17, %ymm3, %ymm23
  vpmadd52huq %ymm16, %ymm19, %ymm14
  vmovdqu 288(%rcx), %ymm3
  vpaddq %ymm3, %ymm3, %ymm3
  vpaddq %ymm1, %ymm12, %ymm28
  vpmadd52luq %ymm16, %ymm19, %ymm24
  vmovdqu64 32(%rcx), %ymm29
  vmovdqu %ymm8, 2656(%r14)
  vpmadd52huq %ymm23, %ymm28, %ymm26
  vmovdqu64 %ymm28, 2784(%r14)
  vmovdqu 288(%r8), %ymm8
  vpsubq %ymm8, %ymm17, %ymm17
  vpsubq %ymm4, %ymm15, %ymm4
  vpmadd52luq %ymm23, %ymm28, %ymm25
  vpmadd52huq %ymm4, %ymm19, %ymm7
  vmovdqu 32(%r8), %ymm8
  vpaddq %ymm29, %ymm11, %ymm28
  vmovdqu64 %ymm28, 2880(%r14)
  vpaddq %ymm29, %ymm3, %ymm11
  vpmadd52luq %ymm4, %ymm11, %ymm30
  vpmadd52luq %ymm17, %ymm11, %ymm24
  vpmadd52huq %ymm17, %ymm11, %ymm14
  vpsubq %ymm15, %ymm8, %ymm15
  vpmadd52huq %ymm15, %ymm28, %ymm26
  vpmadd52luq %ymm4, %ymm19, %ymm27
  vmovdqu %ymm11, 2848(%r14)
  vmovdqu64 224(%rdx), %ymm19
  vpsubq %ymm19, %ymm10, %ymm19
  vpsubq %ymm22, %ymm19, %ymm22
  vpmadd52huq %ymm23, %ymm28, %ymm18
  vmovdqu 0(%rcx), %ymm10
  vpmadd52huq %ymm4, %ymm11, %ymm21
  vpmadd52luq %ymm15, %ymm28, %ymm25
  vpaddq %ymm12, %ymm12, %ymm11
  vmovdqu 192(%rcx), %ymm12
  vpmadd52luq %ymm23, %ymm28, %ymm0
  vpaddq %ymm10, %ymm11, %ymm28
  vpmadd52huq %ymm16, %ymm28, %ymm21
  vpmadd52luq %ymm17, %ymm28, %ymm27
  vpmadd52luq %ymm16, %ymm28, %ymm30
  vpmadd52huq %ymm4, %ymm28, %ymm14
  vpmadd52luq %ymm4, %ymm28, %ymm24
  vmovdqu %ymm11, 2912(%r14)
  vpmadd52huq %ymm17, %ymm28, %ymm7
  vpaddq %ymm12, %ymm10, %ymm28
  vpmadd52luq %ymm23, %ymm28, %ymm6
  vpmadd52luq %ymm15, %ymm28, %ymm0
  vpmadd52huq %ymm23, %ymm28, %ymm20
  vmovdqu 160(%rcx), %ymm11
  vpaddq %ymm11, %ymm2, %ymm23
  vmovdqu64 %ymm23, 3008(%r14)
  vpmadd52luq %ymm15, %ymm23, %ymm6
  vpmadd52huq %ymm15, %ymm23, %ymm20
  vpaddq %ymm12, %ymm12, %ymm11
  vmovdqu %ymm11, 2976(%r14)
  vmovdqu 64(%r8), %ymm12
  vpmadd52huq %ymm15, %ymm28, %ymm18
  vmovdqu64 %ymm28, 2944(%r14)
  vpaddq %ymm11, %ymm3, %ymm11
  vpmadd52luq %ymm16, %ymm11, %ymm27
  vmovdqu %ymm14, 3136(%r14)
  vpmadd52huq %ymm16, %ymm11, %ymm7
  vpsubq %ymm16, %ymm12, %ymm11
  vpmadd52huq %ymm11, %ymm28, %ymm26
  vpmadd52luq %ymm11, %ymm28, %ymm25
  vmovdqu64 256(%rdx), %ymm28
  vpmadd52luq %ymm11, %ymm23, %ymm0
  vpmadd52huq %ymm11, %ymm23, %ymm18
  vpsubq %ymm28, %ymm13, %ymm13
  vmovdqu 128(%rcx), %ymm15
  vpaddq %ymm15, %ymm3, %ymm15
  vmovdqu %ymm15, 3072(%r14)
  vpmadd52huq %ymm11, %ymm15, %ymm20
  vmovdqu64 224(%r8), %ymm23
  vpsubq %ymm23, %ymm8, %ymm23
  vpsubq %ymm4, %ymm23, %ymm4
  vpmadd52luq %ymm11, %ymm15, %ymm6
  vpsubq %ymm31, %ymm13, %ymm31
  vmovdqa64 %ymm24, %ymm8
  vmovdqu %ymm13, 3104(%r14)
  vmovdqa64 %ymm14, %ymm11
  vpaddq %ymm2, %ymm1, %ymm13
  vpmadd52huq %ymm17, %ymm13, %ymm21
  vpmadd52luq %ymm17, %ymm13, %ymm30
  vmovdqa64 %ymm30, %ymm14
  vmovdqu64 %ymm30, 3168(%r14)
  vmovdqu %ymm13, 3040(%r14)
  vmovdqa64 %ymm21, %ymm30
  vmovdqa64 %ymm27, %ymm13
  vpmadd52luq %ymm31, %ymm9, %ymm13
  vpmadd52luq %ymm4, %ymm29, %ymm14
  vmovdqa64 %ymm7, %ymm15
  vpmadd52huq %ymm31, %ymm5, %ymm11
  vpmadd52luq %ymm4, %ymm2, %ymm13
  vpmadd52luq %ymm22, %ymm5, %ymm13
  vpmadd52huq %ymm22, %ymm5, %ymm15
  vpmadd52luq %ymm31, %ymm5, %ymm8
  vpmadd52huq %ymm4, %ymm10, %ymm11
  vpmadd52huq %ymm31, %ymm9, %ymm15
  vmovdqu 0(%rdx), %ymm5
  vmovdqu 0(%rsi), %ymm9
  vpmadd52huq %ymm22, %ymm9, %ymm11
  vpmadd52luq %ymm22, %ymm9, %ymm8
  vpmadd52luq %ymm31, %ymm9, %ymm14
  vpmadd52huq %ymm31, %ymm9, %ymm30
  vmovdqu64 256(%r8), %ymm31
  vpsubq %ymm31, %ymm12, %ymm12
  vpsubq %ymm16, %ymm12, %ymm16
  vpmadd52huq %ymm16, %ymm2, %ymm11
  vpmadd52luq %ymm16, %ymm3, %ymm13
  vpmadd52huq %ymm16, %ymm10, %ymm30
  vpmadd52huq %ymm16, %ymm3, %ymm15
  vpmadd52luq %ymm16, %ymm2, %ymm8
  vmovdqu 192(%rdx), %ymm3
  vpmadd52luq %ymm16, %ymm10, %ymm14
  vmovdqu64 64(%rsi), %ymm16
  vpmadd52huq %ymm4, %ymm2, %ymm15
  vmovdqu 32(%rsi), %ymm2
  vpsubq %ymm3, %ymm5, %ymm3
  vpsubq 2816(%r14), %ymm3, %ymm5
  vpmadd52luq %ymm22, %ymm2, %ymm14
  vpmadd52huq %ymm5, %ymm9, %ymm15
  vmovdqu64 %ymm24, 2816(%r14)
  vpmadd52huq %ymm5, %ymm2, %ymm11
  vpmadd52luq %ymm9, %ymm5, %ymm13
  vmovdqu64 192(%r8), %ymm24
  vpmadd52luq %ymm16, %ymm5, %ymm14
  vpmadd52luq %ymm2, %ymm5, %ymm8
  vpmadd52huq %ymm5, %ymm16, %ymm30
  vmovdqu 0(%r8), %ymm5
  vpsubq %ymm24, %ymm5, %ymm16
  vmovdqu 96(%rsi), %ymm5
  vpmadd52luq %ymm4, %ymm10, %ymm8
  vpsubq %ymm17, %ymm16, %ymm17
  vpmadd52huq %ymm17, %ymm29, %ymm11
  vpmadd52huq %ymm17, %ymm10, %ymm15
  vpmadd52huq %ymm22, %ymm2, %ymm30
  vpmadd52luq %ymm17, %ymm29, %ymm8
  vpaddq %ymm9, %ymm5, %ymm22
  vpmadd52luq %ymm3, %ymm22, %ymm27
  vpmadd52huq %ymm17, %ymm1, %ymm30
  vpsubq %ymm15, %ymm20, %ymm20
  vpmadd52huq %ymm4, %ymm29, %ymm30
  vpsubq %ymm8, %ymm0, %ymm0
  vmovdqu 2720(%r14), %ymm4
  vmovdqu64 %ymm20, 3200(%r14)
  vpmadd52luq %ymm17, %ymm10, %ymm13
  vpmadd52luq %ymm17, %ymm1, %ymm14
  vmovdqu64 3168(%r14), %ymm17
  vmovdqu %ymm0, 3168(%r14)
  vpsubq %ymm14, %ymm25, %ymm0
  vmovdqu64 2816(%r14), %ymm20
  vmovdqu64 288(%rsi), %ymm25
  vmovdqu %ymm0, 3328(%r14)
  vpmadd52luq %ymm4, %ymm19, %ymm27
  vpaddq %ymm5, %ymm25, %ymm0
  vpsubq %ymm11, %ymm18, %ymm5
  vpsubq %ymm13, %ymm6, %ymm6
  vmovdqu %ymm5, 2816(%r14)
  vpsubq %ymm30, %ymm26, %ymm5
  vmovdqu64 3136(%r14), %ymm18
  vpmadd52luq %ymm19, %ymm22, %ymm20
  vmovdqu %ymm6, 3232(%r14)
  vpaddq %ymm0, %ymm0, %ymm6
  vmovdqu %ymm0, 3136(%r14)
  vmovdqu 320(%rsi), %ymm0
  vpmadd52luq %ymm28, %ymm6, %ymm13
  vpmadd52huq %ymm19, %ymm22, %ymm18
  vmovdqu64 160(%rsi), %ymm25
  vpmadd52huq %ymm3, %ymm22, %ymm7
  vmovdqu %ymm5, 3264(%r14)
  vmovdqu 128(%rsi), %ymm5
  vpaddq %ymm5, %ymm0, %ymm0
  vpaddq %ymm0, %ymm0, %ymm26
  vpaddq %ymm2, %ymm5, %ymm5
  vpmadd52huq %ymm19, %ymm5, %ymm21
  vmovdqu %ymm0, 3296(%r14)
  vpmadd52huq %ymm28, %ymm6, %ymm15
  vmovdqu 3104(%r14), %ymm0
  vpmadd52luq %ymm0, %ymm4, %ymm20
  vpmadd52huq %ymm19, %ymm4, %ymm7
  vpaddq 2656(%r14), %ymm2, %ymm2
  vmovdqu %ymm6, 3360(%r14)
  vmovdqu 224(%rdx), %ymm6
  vpmadd52huq %ymm3, %ymm5, %ymm18
  vpmadd52luq %ymm19, %ymm5, %ymm17
  vmovdqu64 320(%rdx), %ymm19
  vpsubq %ymm19, %ymm6, %ymm19
  vpmadd52huq %ymm19, %ymm2, %ymm30
  vpmadd52huq %ymm28, %ymm26, %ymm11
  vpmadd52luq %ymm3, %ymm5, %ymm20
  vmovdqu 2528(%r14), %ymm5
  vpmadd52huq %ymm0, %ymm5, %ymm7
  vpmadd52luq %ymm5, %ymm0, %ymm27
  vmovdqu64 %ymm26, 3392(%r14)
  vpmadd52huq %ymm0, %ymm4, %ymm18
  vpmadd52luq %ymm28, %ymm26, %ymm8
  vmovdqu 64(%rsi), %ymm4
  vpmadd52huq %ymm19, %ymm26, %ymm15
  vmovdqu 288(%rdx), %ymm5
  vpmadd52luq %ymm19, %ymm26, %ymm13
  vpaddq %ymm25, %ymm25, %ymm26
  vpmadd52luq %ymm0, %ymm22, %ymm17
  vpaddq %ymm26, %ymm9, %ymm26
  vpmadd52luq %ymm19, %ymm26, %ymm8
  vpaddq %ymm4, %ymm25, %ymm25
  vpmadd52huq %ymm0, %ymm22, %ymm21
  vmovdqu64 192(%rdx), %ymm22
  vpmadd52luq %ymm19, %ymm2, %ymm14
  vmovdqu 128(%rcx), %ymm0
  vpsubq %ymm5, %ymm22, %ymm5
  vpmadd52luq %ymm28, %ymm26, %ymm14
  vpmadd52luq %ymm5, %ymm2, %ymm8
  vpmadd52huq %ymm5, %ymm26, %ymm15
  vpmadd52luq %ymm5, %ymm26, %ymm13
  vpaddq 2592(%r14), %ymm4, %ymm4
  vpmadd52huq %ymm5, %ymm2, %ymm11
  vpmadd52luq %ymm3, %ymm25, %ymm17
  vpmadd52huq %ymm5, %ymm4, %ymm30
  vmovdqu 96(%rcx), %ymm9
  vpmadd52huq %ymm19, %ymm26, %ymm11
  vpmadd52huq %ymm3, %ymm25, %ymm21
  vpaddq %ymm10, %ymm9, %ymm19
  vpmadd52huq %ymm23, %ymm19, %ymm18
  vmovdqu 288(%rcx), %ymm3
  vpaddq %ymm9, %ymm3, %ymm3
  vpmadd52luq %ymm12, %ymm19, %ymm17
  vmovdqu %ymm3, 3104(%r14)
  vpaddq 2912(%r14), %ymm9, %ymm9
  vmovdqu64 320(%rcx), %ymm25
  vpmadd52luq %ymm16, %ymm19, %ymm27
  vpaddq %ymm3, %ymm3, %ymm3
  vpmadd52huq %ymm31, %ymm3, %ymm15
  vpmadd52huq %ymm12, %ymm19, %ymm21
  vpmadd52luq %ymm31, %ymm3, %ymm13
  vpmadd52luq %ymm5, %ymm4, %ymm14
  vpaddq %ymm29, %ymm0, %ymm5
  vpmadd52luq %ymm16, %ymm5, %ymm20
  vpaddq %ymm0, %ymm25, %ymm0
  vmovdqu64 160(%rcx), %ymm25
  vmovdqu %ymm0, 2528(%r14)
  vmovdqu %ymm3, 2592(%r14)
  vpaddq %ymm25, %ymm25, %ymm3
  vpaddq 2976(%r14), %ymm29, %ymm29
  vpmadd52huq %ymm16, %ymm19, %ymm7
  vpmadd52luq %ymm23, %ymm5, %ymm17
  vpaddq %ymm1, %ymm25, %ymm25
  vpmadd52huq %ymm16, %ymm5, %ymm18
  vpaddq %ymm3, %ymm10, %ymm3
  vmovdqu 320(%r8), %ymm10
  vpmadd52luq %ymm23, %ymm19, %ymm20
  vpmadd52huq %ymm23, %ymm5, %ymm21
  vmovdqu64 3040(%r14), %ymm19
  vmovdqu 224(%r8), %ymm5
  vpmadd52luq %ymm16, %ymm25, %ymm17
  vpmadd52huq %ymm28, %ymm26, %ymm30
  vpmadd52huq %ymm31, %ymm3, %ymm30
  vpmadd52huq %ymm16, %ymm25, %ymm21
  vpsubq %ymm10, %ymm5, %ymm16
  vpmadd52luq %ymm16, %ymm29, %ymm14
  vpmadd52luq %ymm16, %ymm3, %ymm8
  vmovdqu 288(%r8), %ymm10
  vpmadd52huq %ymm16, %ymm29, %ymm30
  vpaddq 2752(%r14), %ymm1, %ymm1
  vmovdqu64 2848(%r14), %ymm25
  vpaddq %ymm0, %ymm0, %ymm0
  vpmadd52huq %ymm16, %ymm0, %ymm15
  vpmadd52huq %ymm31, %ymm0, %ymm11
  vmovdqu %ymm0, 2656(%r14)
  vpmadd52luq %ymm31, %ymm0, %ymm8
  vpmadd52huq %ymm12, %ymm25, %ymm7
  vpmadd52luq %ymm16, %ymm0, %ymm13
  vpmadd52huq %ymm16, %ymm3, %ymm11
  vpsubq %ymm10, %ymm24, %ymm16
  vpmadd52huq %ymm16, %ymm3, %ymm15
  vpmadd52huq %ymm12, %ymm19, %ymm18
  vmovdqu 96(%rsi), %ymm0
  vpmadd52luq %ymm12, %ymm19, %ymm20
  vpmadd52huq %ymm16, %ymm1, %ymm30
  vpmadd52luq %ymm16, %ymm1, %ymm14
  vpmadd52luq %ymm31, %ymm3, %ymm14
  vpmadd52luq %ymm16, %ymm29, %ymm8
  vpmadd52huq %ymm23, %ymm19, %ymm7
  vmovdqu %ymm7, 2752(%r14)
  vmovdqu %ymm14, 2848(%r14)
  vpsubq %ymm30, %ymm21, %ymm21
  vpmadd52luq %ymm25, %ymm12, %ymm27
  vmovdqu 2624(%r14), %ymm7
  vmovdqu 3008(%r14), %ymm12
  vpaddq %ymm7, %ymm4, %ymm25
  vpmadd52luq %ymm16, %ymm3, %ymm13
  vpmadd52luq %ymm19, %ymm23, %ymm27
  vpsubq %ymm14, %ymm17, %ymm17
  vpaddq %ymm12, %ymm1, %ymm14
  vmovdqu64 %ymm25, 3040(%r14)
  vpaddq %ymm3, %ymm9, %ymm19
  vpmadd52luq %ymm31, %ymm19, %ymm17
  vmovdqu %ymm15, 2720(%r14)
  vmovdqu64 288(%rdx), %ymm23
  vpaddq 3360(%r14), %ymm2, %ymm15
  vpmadd52luq %ymm22, %ymm25, %ymm17
  vpmadd52huq %ymm24, %ymm14, %ymm21
  vpmadd52huq %ymm16, %ymm29, %ymm11
  vmovdqa64 %ymm11, %ymm16
  vpmadd52luq %ymm24, %ymm14, %ymm17
  vmovdqu %ymm15, 3424(%r14)
  vpmadd52huq %ymm22, %ymm25, %ymm21
  vpaddq 2496(%r14), %ymm0, %ymm0
  vmovdqu64 2688(%r14), %ymm25
  vmovdqu64 %ymm27, 2912(%r14)
  vpmadd52huq %ymm23, %ymm15, %ymm16
  vmovdqu64 %ymm30, 2496(%r14)
  vpaddq %ymm25, %ymm2, %ymm27
  vpmadd52luq %ymm6, %ymm27, %ymm17
  vmovdqu 2944(%r14), %ymm2
  vpaddq 2592(%r14), %ymm29, %ymm30
  vpaddq %ymm2, %ymm9, %ymm2
  vpmadd52huq %ymm10, %ymm30, %ymm16
  vmovdqu64 %ymm30, 2592(%r14)
  vmovdqa64 %ymm8, %ymm9
  vpmadd52luq %ymm23, %ymm15, %ymm9
  vpmadd52luq %ymm10, %ymm30, %ymm9
  vpaddq 2656(%r14), %ymm1, %ymm23
  vmovdqu 2464(%r14), %ymm1
  vpaddq %ymm26, %ymm0, %ymm30
  vmovdqu 2784(%r14), %ymm10
  vmovdqu 3072(%r14), %ymm15
  vpaddq %ymm12, %ymm10, %ymm12
  vmovdqu %ymm14, 2976(%r14)
  vpaddq %ymm1, %ymm1, %ymm14
  vpsubq %ymm11, %ymm18, %ymm11
  vpaddq %ymm14, %ymm26, %ymm26
  vmovdqu 320(%rdx), %ymm14
  vpsubq %ymm8, %ymm20, %ymm8
  vpmadd52luq %ymm14, %ymm26, %ymm9
  vpaddq %ymm10, %ymm10, %ymm10
  vpaddq %ymm15, %ymm29, %ymm29
  vpaddq %ymm7, %ymm1, %ymm1
  vpmadd52huq %ymm28, %ymm30, %ymm21
  vpaddq %ymm10, %ymm3, %ymm3
  vmovdqu 2560(%r14), %ymm7
  vpaddq %ymm7, %ymm0, %ymm0
  vmovdqu 320(%r8), %ymm7
  vpmadd52luq %ymm5, %ymm29, %ymm17
  vpmadd52luq %ymm28, %ymm30, %ymm17
  vmovdqu64 %ymm17, 3360(%r14)
  vmovdqu64 96(%rdx), %ymm17
  vpmadd52luq %ymm6, %ymm30, %ymm8
  vpmadd52huq %ymm6, %ymm27, %ymm21
  vpmadd52luq %ymm24, %ymm29, %ymm8
  vmovdqu %ymm12, 3008(%r14)
  vpmadd52luq %ymm22, %ymm27, %ymm8
  vpmadd52huq %ymm5, %ymm29, %ymm21
  vpmadd52huq %ymm31, %ymm19, %ymm21
  vpsllq $5, %ymm21, %ymm10
  vmovdqu64 3328(%r14), %ymm21
  vpmadd52luq %ymm7, %ymm3, %ymm9
  vpaddq %ymm10, %ymm9, %ymm9
  vmovdqu %ymm9, 3328(%r14)
  vpmadd52huq %ymm7, %ymm3, %ymm16
  vmovdqu 2432(%r14), %ymm9
  vpmadd52luq %ymm17, %ymm1, %ymm21
  vpmadd52luq %ymm31, %ymm23, %ymm8
  vpmadd52huq %ymm14, %ymm26, %ymm16
  vpaddq 3392(%r14), %ymm4, %ymm4
  vmovdqu 3264(%r14), %ymm10
  vpmadd52huq %ymm17, %ymm1, %ymm10
  vpmadd52luq %ymm5, %ymm19, %ymm8
  vmovdqu %ymm1, 3264(%r14)
  vmovdqu64 128(%rdx), %ymm17
  vmovdqu 96(%r8), %ymm1
  vpmadd52luq %ymm1, %ymm12, %ymm21
  vpaddq %ymm9, %ymm25, %ymm25
  vpmadd52huq %ymm17, %ymm25, %ymm10
  vpmadd52luq %ymm17, %ymm25, %ymm21
  vpmadd52huq %ymm1, %ymm12, %ymm10
  vmovdqu64 160(%rdx), %ymm17
  vpmadd52huq %ymm31, %ymm23, %ymm11
  vpmadd52huq %ymm17, %ymm0, %ymm10
  vmovdqu 2880(%r14), %ymm1
  vpaddq 2528(%r14), %ymm1, %ymm12
  vpmadd52huq %ymm5, %ymm19, %ymm11
  vpmadd52luq %ymm17, %ymm0, %ymm21
  vpaddq %ymm1, %ymm15, %ymm1
  vpmadd52huq %ymm6, %ymm30, %ymm11
  vpsllq $4, %ymm16, %ymm15
  vmovdqu64 128(%r8), %ymm16
  vpmadd52luq %ymm16, %ymm1, %ymm21
  vpmadd52luq %ymm28, %ymm4, %ymm8
  vpmadd52huq %ymm16, %ymm1, %ymm10
  vpmadd52huq %ymm24, %ymm29, %ymm11
  vmovdqu64 160(%r8), %ymm16
  vpmadd52luq %ymm16, %ymm2, %ymm21
  vpmadd52huq %ymm16, %ymm2, %ymm10
  vpsllq $5, %ymm10, %ymm10
  vpaddq %ymm10, %ymm8, %ymm8
  vmovdqu %ymm8, 2656(%r14)
  vpaddq %ymm15, %ymm21, %ymm8
  vmovdqu 352(%rax), %ymm10
  vmovdqu64 2720(%r14), %ymm21
  vpaddq 3296(%r14), %ymm9, %ymm9
  vmovdqu 288(%rdx), %ymm15
  vpsubq %ymm18, %ymm10, %ymm10
  vmovdqu64 2816(%r14), %ymm18
  vpsubq %ymm18, %ymm10, %ymm10
  vpmadd52huq %ymm28, %ymm4, %ymm11
  vmovdqu %ymm8, 2816(%r14)
  vpmadd52huq %ymm15, %ymm26, %ymm21
  vmovdqa64 %ymm13, %ymm8
  vpmadd52luq %ymm15, %ymm26, %ymm8
  vmovdqu64 320(%rax), %ymm26
  vpsubq %ymm20, %ymm26, %ymm20
  vpaddq %ymm9, %ymm9, %ymm26
  vmovdqu %ymm1, 2528(%r14)
  vpmadd52huq %ymm14, %ymm26, %ymm21
  vpmadd52luq %ymm14, %ymm26, %ymm8
  vpaddq %ymm12, %ymm12, %ymm26
  vpmadd52huq %ymm7, %ymm26, %ymm21
  vmovdqu 288(%r8), %ymm14
  vpmadd52luq %ymm14, %ymm3, %ymm8
  vpmadd52luq %ymm7, %ymm26, %ymm8
  vmovdqu64 3168(%r14), %ymm26
  vmovdqu64 %ymm25, 3168(%r14)
  vpmadd52huq %ymm14, %ymm3, %ymm21
  vmovdqu 96(%r8), %ymm3
  vpmadd52huq %ymm22, %ymm27, %ymm11
  vpsllq $5, %ymm11, %ymm7
  vpaddq %ymm7, %ymm8, %ymm7
  vmovdqu %ymm7, 2880(%r14)
  vpsllq $4, %ymm21, %ymm7
  vmovdqu64 3040(%r14), %ymm21
  vmovdqu 96(%rdx), %ymm8
  vpmadd52huq %ymm8, %ymm25, %ymm18
  vmovdqu 2912(%r14), %ymm11
  vpsubq %ymm13, %ymm11, %ymm13
  vpmadd52luq %ymm6, %ymm4, %ymm13
  vpsubq %ymm26, %ymm20, %ymm20
  vpmadd52huq %ymm3, %ymm1, %ymm18
  vmovdqu 2976(%r14), %ymm14
  vpmadd52luq %ymm21, %ymm17, %ymm26
  vpmadd52luq %ymm14, %ymm16, %ymm26
  vpmadd52luq %ymm8, %ymm25, %ymm26
  vmovdqu64 128(%rdx), %ymm25
  vpmadd52luq %ymm3, %ymm1, %ymm26
  vpmadd52luq %ymm25, %ymm0, %ymm26
  vmovdqu 128(%r8), %ymm1
  vpmadd52luq %ymm1, %ymm2, %ymm26
  vpaddq %ymm7, %ymm26, %ymm7
  vpmadd52huq %ymm17, %ymm21, %ymm18
  vpmadd52luq %ymm24, %ymm19, %ymm13
  vpmadd52huq %ymm25, %ymm0, %ymm18
  vpmadd52huq %ymm1, %ymm2, %ymm18
  vpmadd52huq %ymm16, %ymm14, %ymm18
  vmovdqu %ymm7, 2432(%r14)
  vpmadd52luq %ymm5, %ymm23, %ymm13
  vmovdqu 2752(%r14), %ymm7
  vpsubq 2720(%r14), %ymm7, %ymm26
  vpmadd52huq %ymm6, %ymm4, %ymm26
  vpmadd52huq %ymm22, %ymm30, %ymm26
  vpmadd52luq %ymm22, %ymm30, %ymm13
  vmovdqu64 32(%rdx), %ymm22
  vpmadd52huq %ymm24, %ymm19, %ymm26
  vmovdqu64 0(%r8), %ymm19
  vmovdqu64 3424(%r14), %ymm24
  vpmadd52luq %ymm24, %ymm28, %ymm13
  vpsllq $5, %ymm18, %ymm6
  vmovdqu64 3136(%r14), %ymm18
  vpmadd52huq %ymm28, %ymm24, %ymm26
  vpmadd52huq %ymm19, %ymm12, %ymm10
  vmovdqu64 32(%r8), %ymm28
  vmovdqu64 3104(%r14), %ymm30
  vpmadd52luq %ymm19, %ymm12, %ymm20
  vmovdqu 0(%rdx), %ymm12
  vpaddq 2560(%r14), %ymm18, %ymm18
  vpaddq 2944(%r14), %ymm30, %ymm30
  vpmadd52huq %ymm5, %ymm23, %ymm26
  vmovdqu 2592(%r14), %ymm5
  vpmadd52luq %ymm5, %ymm31, %ymm13
  vpmadd52luq %ymm12, %ymm9, %ymm20
  vpmadd52huq %ymm12, %ymm9, %ymm10
  vmovdqu 64(%rdx), %ymm9
  vpmadd52huq %ymm31, %ymm5, %ymm26
  vpsllq $4, %ymm26, %ymm26
  vpmadd52huq %ymm22, %ymm18, %ymm10
  vpaddq %ymm6, %ymm13, %ymm6
  vpmadd52luq %ymm28, %ymm30, %ymm20
  vmovdqu64 3264(%r14), %ymm31
  vpmadd52luq %ymm9, %ymm31, %ymm20
  vmovdqu %ymm6, 2944(%r14)
  vpmadd52huq %ymm28, %ymm30, %ymm10
  vmovdqu 3008(%r14), %ymm6
  vmovdqu 256(%rax), %ymm13
  vpsubq %ymm11, %ymm13, %ymm11
  vpmadd52luq %ymm22, %ymm18, %ymm20
  vmovdqu 64(%r8), %ymm13
  vpmadd52luq %ymm13, %ymm6, %ymm20
  vpaddq %ymm26, %ymm20, %ymm20
  vmovdqu64 %ymm20, 2752(%r14)
  vmovdqu64 3232(%r14), %ymm20
  vmovdqu64 288(%rax), %ymm26
  vpsubq %ymm7, %ymm26, %ymm7
  vpsubq %ymm20, %ymm11, %ymm26
  vmovdqu 3200(%r14), %ymm11
  vpsubq %ymm11, %ymm7, %ymm7
  vpmadd52huq %ymm8, %ymm0, %ymm11
  vpmadd52huq %ymm22, %ymm31, %ymm7
  vpmadd52luq %ymm16, %ymm29, %ymm20
  vpmadd52luq %ymm3, %ymm2, %ymm20
  vpmadd52huq %ymm17, %ymm27, %ymm11
  vpmadd52luq %ymm8, %ymm0, %ymm20
  vmovdqu 2496(%r14), %ymm0
  vpmadd52huq %ymm1, %ymm14, %ymm11
  vmovdqu 288(%r8), %ymm8
  vpmadd52huq %ymm15, %ymm4, %ymm0
  vpmadd52luq %ymm17, %ymm27, %ymm20
  vpmadd52huq %ymm16, %ymm29, %ymm11
  vmovdqu64 2848(%r14), %ymm16
  vpmadd52huq %ymm3, %ymm2, %ymm11
  vpmadd52huq %ymm13, %ymm6, %ymm10
  vmovdqu 2944(%r14), %ymm2
  vpmadd52luq %ymm8, %ymm23, %ymm16
  vpmadd52luq %ymm22, %ymm31, %ymm26
  vmovdqu 2432(%r14), %ymm3
  vpmadd52huq %ymm19, %ymm30, %ymm7
  vpmadd52huq %ymm9, %ymm31, %ymm10
  vpsllq $5, %ymm10, %ymm10
  vpmadd52luq %ymm25, %ymm21, %ymm20
  vpmadd52huq %ymm25, %ymm21, %ymm11
  vmovdqu64 320(%r8), %ymm17
  vmovdqu64 320(%rdx), %ymm21
  vpsllq $5, %ymm11, %ymm11
  vpmadd52luq %ymm21, %ymm24, %ymm16
  vmovdqu64 2752(%r14), %ymm22
  vpmadd52luq %ymm1, %ymm14, %ymm20
  vpaddq %ymm10, %ymm20, %ymm1
  vmovdqu 2880(%r14), %ymm10
  vpsrlq $47, %ymm3, %ymm14
  vpmadd52luq %ymm15, %ymm4, %ymm16
  vpmadd52huq %ymm21, %ymm24, %ymm0
  vmovdqu 2656(%r14), %ymm4
  vpbroadcastq Lu_constants+288(%rip), %ymm20
  vpsrlq $47, %ymm4, %ymm15
  vpsrlq $48, %ymm10, %ymm21
  vpternlogq $234, 448(%rax), %ymm20, %ymm10
  vpaddq %ymm15, %ymm10, %ymm10
  vpmadd52huq %ymm17, %ymm5, %ymm0
  vpmadd52luq %ymm17, %ymm5, %ymm16
  vpaddq %ymm11, %ymm16, %ymm5
  vmovdqu64 2528(%r14), %ymm16
  vpmadd52huq %ymm28, %ymm6, %ymm7
  vmovdqu 3328(%r14), %ymm11
  vpsrlq $48, %ymm11, %ymm15
  vpmadd52luq %ymm19, %ymm30, %ymm26
  vmovdqu64 3168(%r14), %ymm17
  vpbroadcastq Lu_constants+384(%rip), %ymm19
  vpsrlq $48, %ymm5, %ymm24
  vpmadd52luq %ymm12, %ymm18, %ymm26
  vpmadd52luq %ymm17, %ymm9, %ymm26
  vpsrlq $47, %ymm1, %ymm25
  vpmadd52huq %ymm13, %ymm16, %ymm7
  vpternlogq $234, 480(%rax), %ymm19, %ymm3
  vmovdqu64 2816(%r14), %ymm27
  vpmadd52luq %ymm16, %ymm13, %ymm26
  vpmadd52huq %ymm12, %ymm18, %ymm7
  vpmadd52huq %ymm8, %ymm23, %ymm0
  vpmadd52huq %ymm9, %ymm17, %ymm7
  vpmadd52luq %ymm28, %ymm6, %ymm26
  vpsrlq $47, %ymm27, %ymm6
  vpternlogq $234, 384(%rax), %ymm19, %ymm27
  vpaddq %ymm21, %ymm3, %ymm3
  vpsllq $4, %ymm0, %ymm0
  vpsrlq $48, %ymm2, %ymm8
  vpaddq %ymm0, %ymm26, %ymm0
  vpsrlq $47, %ymm0, %ymm9
  vpaddq %ymm15, %ymm27, %ymm12
  vpsrlq $47, %ymm22, %ymm13
  vpsllq $5, %ymm7, %ymm7
  vpternlogq $234, 576(%rax), %ymm19, %ymm1
  vmovdqu %ymm12, 256(%rdi)
  vpaddq %ymm13, %ymm1, %ymm1
  vmovdqu %ymm1, 192(%rdi)
  vmovdqu %ymm10, 0(%rdi)
  vpternlogq $234, 608(%rax), %ymm20, %ymm5
  vpaddq %ymm25, %ymm5, %ymm1
  vmovdqu %ymm3, 224(%rdi)
  vpternlogq $234, 544(%rax), %ymm19, %ymm22
  vmovdqu %ymm1, 64(%rdi)
  vpternlogq $234, 512(%rax), %ymm20, %ymm2
  vpaddq %ymm14, %ymm2, %ymm1
  vpaddq %ymm8, %ymm22, %ymm2
  vpaddq 3360(%r14), %ymm7, %ymm3
  vpternlogq $234, 704(%rax), %ymm20, %ymm11
  vpternlogq $234, 416(%rax), %ymm19, %ymm4
  vpaddq %ymm6, %ymm4, %ymm4
  vpsrlq $47, %ymm3, %ymm5
  vmovdqu %ymm4, 128(%rdi)
  vpternlogq $234, 672(%rax), %ymm19, %ymm3
  vpternlogq $234, 640(%rax), %ymm19, %ymm0
  vmovdqu %ymm1, 96(%rdi)
  vpaddq %ymm9, %ymm3, %ymm1
  vmovdqu %ymm1, 160(%rdi)
  vpaddq %ymm24, %ymm0, %ymm0
  vpaddq %ymm5, %ymm11, %ymm1
  vmovdqu %ymm1, 32(%rdi)
  vmovdqu %ymm2, 320(%rdi)
  vmovdqu %ymm0, 288(%rdi)
  testl %ebp, %ebp
  je Lu_ifma521lanes9_free0
  lfence
Lu_ifma521lanes9_free0:
  nop
  ret
  .p2align 4
Lu_ifma521lanes10:
  vpbroadcastq Lu_constants+464(%rip), %ymm0
  vmovdqu 256(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu 256(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 256(%rdi)
  vpaddq %ymm1, %ymm3, %ymm1
  vmovdqu64 %ymm1, 256(%rbx)
  vmovdqu 128(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu 128(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 128(%rdi)
  vpaddq %ymm1, %ymm3, %ymm1
  vmovdqu64 %ymm1, 128(%rbx)
  vpbroadcastq Lu_constants+312(%rip), %ymm1
  vmovdqu 0(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm3
  vmovdqu 0(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 0(%rdi)
  vpaddq %ymm2, %ymm4, %ymm2
  vmovdqu64 %ymm2, 0(%rbx)
  vmovdqu 224(%rsi), %ymm2
  vpaddq %ymm2, %ymm0, %ymm3
  vmovdqu 224(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 224(%rdi)
  vpaddq %ymm2, %ymm4, %ymm2
  vmovdqu64 %ymm2, 224(%rbx)
  vmovdqu 96(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm3
  vmovdqu 96(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 96(%rdi)
  vpaddq %ymm2, %ymm4, %ymm2
  vmovdqu64 %ymm2, 96(%rbx)
  vmovdqu 320(%rsi), %ymm2
  vpaddq %ymm2, %ymm0, %ymm3
  vmovdqu 320(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 320(%rdi)
  vpaddq %ymm2, %ymm4, %ymm2
  vmovdqu64 %ymm2, 320(%rbx)
  vmovdqu 192(%rsi), %ymm2
  vpaddq %ymm2, %ymm0, %ymm3
  vmovdqu 192(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 192(%rdi)
  vpaddq %ymm2, %ymm4, %ymm2
  vmovdqu64 %ymm2, 192(%rbx)
  vmovdqu 64(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm3
  vmovdqu 64(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 64(%rdi)
  vpaddq %ymm2, %ymm4, %ymm2
  vmovdqu64 %ymm2, 64(%rbx)
  vmovdqu 288(%rsi), %ymm2
  vpaddq %ymm2, %ymm0, %ymm3
  vmovdqu 288(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 288(%rdi)
  vpaddq %ymm2, %ymm4, %ymm2
  vmovdqu64 %ymm2, 288(%rbx)
  vmovdqu 160(%rsi), %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqu 160(%rdx), %ymm3
  vpsubq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpaddq %ymm2, %ymm3, %ymm0
  vmovdqu64 %ymm0, 160(%rbx)
  vmovdqu 32(%rsi), %ymm0
  vpaddq %ymm0, %ymm1, %ymm1
  vmovdqu 32(%rdx), %ymm2
  vpsubq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 32(%rdi)
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 32(%rbx)
  ret
  .p2align 4
Lu_ifma521lanes11:
  vpbroadcastq Lu_constants+792(%rip), %ymm0
  vpaddq 256(%rsi), %ymm0, %ymm0
  vpsubq 256(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vpbroadcastq Lu_constants+312(%rip), %ymm0
  vpaddq 128(%rsi), %ymm0, %ymm1
  vpsubq 128(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpbroadcastq Lu_constants+688(%rip), %ymm1
  vpaddq 0(%rsi), %ymm1, %ymm1
  vpsubq 0(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 0(%rdi)
  vpbroadcastq Lu_constants+1816(%rip), %ymm1
  vpaddq 224(%rsi), %ymm1, %ymm1
  vpsubq 224(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpbroadcastq Lu_constants+880(%rip), %ymm1
  vpaddq 96(%rsi), %ymm1, %ymm1
  vpsubq 96(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 96(%rdi)
  vpbroadcastq Lu_constants+1824(%rip), %ymm1
  vpaddq 320(%rsi), %ymm1, %ymm1
  vpsubq 320(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 320(%rdi)
  vpaddq 192(%rsi), %ymm0, %ymm0
  vpsubq 192(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq Lu_constants+264(%rip), %ymm0
  vpaddq 64(%rsi), %ymm0, %ymm0
  vpsubq 64(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq Lu_constants+648(%rip), %ymm0
  vpaddq 288(%rsi), %ymm0, %ymm0
  vpsubq 288(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vpbroadcastq Lu_constants+464(%rip), %ymm0
  vpaddq 160(%rsi), %ymm0, %ymm0
  vpsubq 160(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq Lu_constants+1832(%rip), %ymm0
  vpaddq 32(%rsi), %ymm0, %ymm0
  vpsubq 32(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  ret
  .p2align 4
Lu_ifma521lanes12:
  vpbroadcastq Lu_constants+1840(%rip), %ymm0
  vmovdqu 256(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 256(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vpaddq %ymm1, %ymm2, %ymm0
  vmovdqu64 %ymm0, 256(%rbx)
  vpbroadcastq Lu_constants+1848(%rip), %ymm0
  vmovdqu 128(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu 128(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 128(%rdi)
  vpaddq %ymm1, %ymm3, %ymm1
  vmovdqu64 %ymm1, 128(%rbx)
  vpbroadcastq Lu_constants+1856(%rip), %ymm1
  vmovdqu 0(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu 0(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 0(%rdi)
  vpaddq %ymm2, %ymm3, %ymm1
  vmovdqu64 %ymm1, 0(%rbx)
  vpbroadcastq Lu_constants+1864(%rip), %ymm1
  vmovdqu 224(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu 224(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpaddq %ymm2, %ymm3, %ymm1
  vmovdqu64 %ymm1, 224(%rbx)
  vpbroadcastq Lu_constants+880(%rip), %ymm1
  vmovdqu 96(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu 96(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 96(%rdi)
  vpaddq %ymm2, %ymm3, %ymm1
  vmovdqu64 %ymm1, 96(%rbx)
  vpbroadcastq Lu_constants+1824(%rip), %ymm1
  vmovdqu 320(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu 320(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 320(%rdi)
  vpaddq %ymm2, %ymm3, %ymm1
  vmovdqu64 %ymm1, 320(%rbx)
  vmovdqu 192(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 192(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpaddq %ymm1, %ymm2, %ymm0
  vmovdqu64 %ymm0, 192(%rbx)
  vpbroadcastq Lu_constants+280(%rip), %ymm0
  vmovdqu 64(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 64(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpaddq %ymm1, %ymm2, %ymm0
  vmovdqu64 %ymm0, 64(%rbx)
  vpbroadcastq Lu_constants+1872(%rip), %ymm0
  vmovdqu 288(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 288(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vpaddq %ymm1, %ymm2, %ymm0
  vmovdqu64 %ymm0, 288(%rbx)
  vpbroadcastq Lu_constants+464(%rip), %ymm0
  vmovdqu 160(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 160(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpaddq %ymm1, %ymm2, %ymm0
  vmovdqu64 %ymm0, 160(%rbx)
  vpbroadcastq Lu_constants+1880(%rip), %ymm0
  vmovdqu 32(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 32(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vpaddq %ymm1, %ymm2, %ymm0
  vmovdqu64 %ymm0, 32(%rbx)
  nop
  ret
  .p2align 4
Lu_ifma521lanes13:
  vpbroadcastq Lu_constants+1840(%rip), %ymm0
  vpaddq 256(%rsi), %ymm0, %ymm0
  vpsubq 256(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vpbroadcastq Lu_constants+1848(%rip), %ymm0
  vpaddq 128(%rsi), %ymm0, %ymm1
  vpsubq 128(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpbroadcastq Lu_constants+1856(%rip), %ymm1
  vpaddq 0(%rsi), %ymm1, %ymm1
  vpsubq 0(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 0(%rdi)
  vpbroadcastq Lu_constants+1864(%rip), %ymm1
  vpaddq 224(%rsi), %ymm1, %ymm1
  vpsubq 224(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpbroadcastq Lu_constants+880(%rip), %ymm1
  vpaddq 96(%rsi), %ymm1, %ymm1
  vpsubq 96(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 96(%rdi)
  vpbroadcastq Lu_constants+1824(%rip), %ymm1
  vpaddq 320(%rsi), %ymm1, %ymm1
  vpsubq 320(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 320(%rdi)
  vpaddq 192(%rsi), %ymm0, %ymm0
  vpsubq 192(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq Lu_constants+280(%rip), %ymm0
  vpaddq 64(%rsi), %ymm0, %ymm0
  vpsubq 64(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq Lu_constants+1872(%rip), %ymm0
  vpaddq 288(%rsi), %ymm0, %ymm0
  vpsubq 288(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vpbroadcastq Lu_constants+464(%rip), %ymm0
  vpaddq 160(%rsi), %ymm0, %ymm0
  vpsubq 160(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq Lu_constants+1880(%rip), %ymm0
  vpaddq 32(%rsi), %ymm0, %ymm0
  vpsubq 32(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  ret
  .p2align 4
Lu_ifma521lanes14:
  vmovdqu 0(%rdx), %ymm15
  vptestmd Lu_wide+37920(%rip), %ymm15, %k1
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
  vmovdqu 0(%rcx), %ymm1
  vpbroadcastq Lu_constants+288(%rip), %ymm3
  vmovdqa64 %ymm2, %ymm4
  vpternlogq $40, %ymm3, %ymm1, %ymm4
  vmovdqu64 %ymm4, 0(%rdi)
  vmovdqu 0(%r8), %ymm4
  vmovdqa64 %ymm0, %ymm5
  vpternlogq $40, %ymm3, %ymm4, %ymm5
  vmovdqu64 %ymm5, 0(%rbx)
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
  vpshrdq $48, %ymm7, %ymm2, %ymm2
  vpbroadcastq Lu_constants+384(%rip), %ymm6
  vpternlogq $40, %ymm6, %ymm1, %ymm2
  vmovdqu64 %ymm2, 224(%rdi)
  vpshrdq $48, %ymm5, %ymm0, %ymm0
  vpternlogq $40, %ymm6, %ymm4, %ymm0
  vmovdqu64 %ymm0, 224(%rbx)
  vmovdqu 512(%rsi), %ymm0
  vpermt2d 544(%rsi), %ymm15, %ymm0
  vmovdqu 576(%rsi), %ymm2
  vpermt2d 608(%rsi), %ymm15, %ymm2
  vmovdqa32 %ymm2, %ymm0{%k1}
  vmovdqu 640(%rsi), %ymm2
  vpermt2d 672(%rsi), %ymm15, %ymm2
  vmovdqu 704(%rsi), %ymm8
  vpermt2d 736(%rsi), %ymm15, %ymm8
  vmovdqa32 %ymm8, %ymm2{%k1}
  vpunpckldq %ymm2, %ymm0, %ymm8
  vpunpckhdq %ymm2, %ymm0, %ymm0
  vpshrdq $31, %ymm8, %ymm7, %ymm2
  vpternlogq $40, %ymm3, %ymm1, %ymm2
  vmovdqu64 %ymm2, 96(%rdi)
  vpshrdq $31, %ymm0, %ymm5, %ymm2
  vpternlogq $40, %ymm3, %ymm4, %ymm2
  vmovdqu64 %ymm2, 96(%rbx)
  vpsrlq $15, %ymm8, %ymm2
  vpternlogq $40, %ymm6, %ymm1, %ymm2
  vmovdqu64 %ymm2, 320(%rdi)
  vpsrlq $15, %ymm0, %ymm2
  vpternlogq $40, %ymm6, %ymm4, %ymm2
  vmovdqu64 %ymm2, 320(%rbx)
  vmovdqu 768(%rsi), %ymm2
  vpermt2d 800(%rsi), %ymm15, %ymm2
  vmovdqu 832(%rsi), %ymm5
  vpermt2d 864(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm2{%k1}
  vmovdqu 896(%rsi), %ymm5
  vpermt2d 928(%rsi), %ymm15, %ymm5
  vmovdqu 960(%rsi), %ymm7
  vpermt2d 992(%rsi), %ymm15, %ymm7
  vmovdqa32 %ymm7, %ymm5{%k1}
  vpunpckldq %ymm5, %ymm2, %ymm7
  vpunpckhdq %ymm5, %ymm2, %ymm2
  vpshrdq $62, %ymm7, %ymm8, %ymm5
  vpternlogq $40, %ymm6, %ymm1, %ymm5
  vmovdqu64 %ymm5, 192(%rdi)
  vpshrdq $62, %ymm2, %ymm0, %ymm0
  vpternlogq $40, %ymm6, %ymm4, %ymm0
  vmovdqu64 %ymm0, 192(%rbx)
  vmovdqu 1024(%rsi), %ymm0
  vpermt2d 1056(%rsi), %ymm15, %ymm0
  vmovdqu 1088(%rsi), %ymm5
  vpermt2d 1120(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm0{%k1}
  vmovdqu 1152(%rsi), %ymm5
  vpermt2d 1184(%rsi), %ymm15, %ymm5
  vmovdqu 1216(%rsi), %ymm8
  vpermt2d 1248(%rsi), %ymm15, %ymm8
  vmovdqa32 %ymm8, %ymm5{%k1}
  vpunpckldq %ymm5, %ymm0, %ymm8
  vpunpckhdq %ymm5, %ymm0, %ymm0
  vpshrdq $45, %ymm8, %ymm7, %ymm5
  vpternlogq $40, %ymm3, %ymm1, %ymm5
  vmovdqu64 %ymm5, 64(%rdi)
  vpshrdq $45, %ymm0, %ymm2, %ymm2
  vpternlogq $40, %ymm3, %ymm4, %ymm2
  vmovdqu64 %ymm2, 64(%rbx)
  vmovdqu 1280(%rsi), %ymm2
  vpermt2d 1312(%rsi), %ymm15, %ymm2
  vmovdqu 1344(%rsi), %ymm5
  vpermt2d 1376(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm2{%k1}
  vmovdqu 1408(%rsi), %ymm5
  vpermt2d 1440(%rsi), %ymm15, %ymm5
  vmovdqu 1472(%rsi), %ymm7
  vpermt2d 1504(%rsi), %ymm15, %ymm7
  vmovdqa32 %ymm7, %ymm5{%k1}
  vpunpckldq %ymm5, %ymm2, %ymm7
  vpunpckhdq %ymm5, %ymm2, %ymm2
  vpshrdq $29, %ymm7, %ymm8, %ymm5
  vpternlogq $40, %ymm6, %ymm1, %ymm5
  vmovdqu64 %ymm5, 288(%rdi)
  vpshrdq $29, %ymm2, %ymm0, %ymm0
  vpternlogq $40, %ymm6, %ymm4, %ymm0
  vmovdqu64 %ymm0, 288(%rbx)
  vpsrlq $12, %ymm7, %ymm0
  vpternlogq $40, %ymm6, %ymm1, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpsrlq $12, %ymm2, %ymm0
  vpternlogq $40, %ymm6, %ymm4, %ymm0
  vmovdqu64 %ymm0, 160(%rbx)
  vmovdqu 1536(%rsi), %ymm0
  vpermt2d 1568(%rsi), %ymm15, %ymm0
  vmovdqu 1600(%rsi), %ymm5
  vpermt2d 1632(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm0{%k1}
  vmovdqu 1664(%rsi), %ymm5
  vpermt2d 1696(%rsi), %ymm15, %ymm5
  vmovdqu 1728(%rsi), %ymm8
  vpermt2d 1760(%rsi), %ymm15, %ymm8
  vmovdqa32 %ymm8, %ymm5{%k1}
  vpunpckldq %ymm5, %ymm0, %ymm8
  vpunpckhdq %ymm5, %ymm0, %ymm0
  vpshrdq $59, %ymm8, %ymm7, %ymm5
  vpternlogq $40, %ymm3, %ymm1, %ymm5
  vmovdqu64 %ymm5, 32(%rdi)
  vpshrdq $59, %ymm0, %ymm2, %ymm2
  vpternlogq $40, %ymm3, %ymm4, %ymm2
  vmovdqu64 %ymm2, 32(%rbx)
  vmovdqu 1792(%rsi), %ymm2
  vpermt2d 1824(%rsi), %ymm15, %ymm2
  vmovdqu 1856(%rsi), %ymm3
  vpermt2d 1888(%rsi), %ymm15, %ymm3
  vmovdqa32 %ymm3, %ymm2{%k1}
  vmovdqu 1920(%rsi), %ymm3
  vpermt2d 1952(%rsi), %ymm15, %ymm3
  vmovdqu 1984(%rsi), %ymm5
  vpermt2d 2016(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm3{%k1}
  vpunpckldq %ymm3, %ymm2, %ymm5
  vpunpckhdq %ymm3, %ymm2, %ymm2
  vpshrdq $43, %ymm5, %ymm8, %ymm3
  vpternlogq $40, %ymm6, %ymm1, %ymm3
  vmovdqu64 %ymm3, 256(%rdi)
  vpshrdq $43, %ymm2, %ymm0, %ymm0
  vpternlogq $40, %ymm6, %ymm4, %ymm0
  vmovdqu64 %ymm0, 256(%rbx)
  vmovdqu 2048(%rsi), %ymm0
  vpermt2d 2080(%rsi), %ymm15, %ymm0
  vmovdqu 2112(%rsi), %ymm3
  vpermt2d 2144(%rsi), %ymm15, %ymm3
  vmovdqa32 %ymm3, %ymm0{%k1}
  vpunpckldq %ymm0, %ymm0, %ymm3
  vpunpckhdq %ymm0, %ymm0, %ymm0
  vpshrdq $26, %ymm3, %ymm5, %ymm3
  vpternlogq $40, %ymm6, %ymm1, %ymm3
  vmovdqu64 %ymm3, 128(%rdi)
  vpshrdq $26, %ymm0, %ymm2, %ymm0
  vpternlogq $40, %ymm6, %ymm4, %ymm0
  vmovdqu64 %ymm0, 128(%rbx)
  nop
  ret
  .p2align 4
Lu_ifma521lanes15:
  vmovdqu 0(%rdx), %ymm15
  vptestmd Lu_wide+37920(%rip), %ymm15, %k1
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
  vpbroadcastq Lu_constants+288(%rip), %ymm1
  vpandq %ymm1, %ymm2, %ymm3
  vmovdqu64 %ymm3, 0(%rdi)
  vpandq %ymm1, %ymm0, %ymm3
  vmovdqu64 %ymm3, 0(%rbx)
  vmovdqu 256(%rsi), %ymm3
  vpermt2d 288(%rsi), %ymm15, %ymm3
  vmovdqu 320(%rsi), %ymm4
  vpermt2d 352(%rsi), %ymm15, %ymm4
  vmovdqa32 %ymm4, %ymm3{%k1}
  vmovdqu 384(%rsi), %ymm4
  vpermt2d 416(%rsi), %ymm15, %ymm4
  vmovdqu 448(%rsi), %ymm5
  vpermt2d 480(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm4{%k1}
  vpunpckldq %ymm4, %ymm3, %ymm5
  vpunpckhdq %ymm4, %ymm3, %ymm3
  vpshrdq $48, %ymm5, %ymm2, %ymm2
  vpbroadcastq Lu_constants+384(%rip), %ymm4
  vpandq %ymm4, %ymm2, %ymm2
  vmovdqu64 %ymm2, 224(%rdi)
  vpshrdq $48, %ymm3, %ymm0, %ymm0
  vpandq %ymm4, %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rbx)
  vmovdqu 512(%rsi), %ymm0
  vpermt2d 544(%rsi), %ymm15, %ymm0
  vmovdqu 576(%rsi), %ymm2
  vpermt2d 608(%rsi), %ymm15, %ymm2
  vmovdqa32 %ymm2, %ymm0{%k1}
  vmovdqu 640(%rsi), %ymm2
  vpermt2d 672(%rsi), %ymm15, %ymm2
  vmovdqu 704(%rsi), %ymm6
  vpermt2d 736(%rsi), %ymm15, %ymm6
  vmovdqa32 %ymm6, %ymm2{%k1}
  vpunpckldq %ymm2, %ymm0, %ymm6
  vpunpckhdq %ymm2, %ymm0, %ymm0
  vpshrdq $31, %ymm6, %ymm5, %ymm2
  vpandq %ymm1, %ymm2, %ymm2
  vmovdqu64 %ymm2, 96(%rdi)
  vpshrdq $31, %ymm0, %ymm3, %ymm2
  vpandq %ymm1, %ymm2, %ymm2
  vmovdqu64 %ymm2, 96(%rbx)
  vpsrlq $15, %ymm6, %ymm2
  vpandq %ymm4, %ymm2, %ymm2
  vmovdqu64 %ymm2, 320(%rdi)
  vpsrlq $15, %ymm0, %ymm2
  vpandq %ymm4, %ymm2, %ymm2
  vmovdqu64 %ymm2, 320(%rbx)
  vmovdqu 768(%rsi), %ymm2
  vpermt2d 800(%rsi), %ymm15, %ymm2
  vmovdqu 832(%rsi), %ymm3
  vpermt2d 864(%rsi), %ymm15, %ymm3
  vmovdqa32 %ymm3, %ymm2{%k1}
  vmovdqu 896(%rsi), %ymm3
  vpermt2d 928(%rsi), %ymm15, %ymm3
  vmovdqu 960(%rsi), %ymm5
  vpermt2d 992(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm3{%k1}
  vpunpckldq %ymm3, %ymm2, %ymm5
  vpunpckhdq %ymm3, %ymm2, %ymm2
  vpshrdq $62, %ymm5, %ymm6, %ymm3
  vpandq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 192(%rdi)
  vpshrdq $62, %ymm2, %ymm0, %ymm0
  vpandq %ymm4, %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rbx)
  vmovdqu 1024(%rsi), %ymm0
  vpermt2d 1056(%rsi), %ymm15, %ymm0
  vmovdqu 1088(%rsi), %ymm3
  vpermt2d 1120(%rsi), %ymm15, %ymm3
  vmovdqa32 %ymm3, %ymm0{%k1}
  vmovdqu 1152(%rsi), %ymm3
  vpermt2d 1184(%rsi), %ymm15, %ymm3
  vmovdqu 1216(%rsi), %ymm6
  vpermt2d 1248(%rsi), %ymm15, %ymm6
  vmovdqa32 %ymm6, %ymm3{%k1}
  vpunpckldq %ymm3, %ymm0, %ymm6
  vpunpckhdq %ymm3, %ymm0, %ymm0
  vpshrdq $45, %ymm6, %ymm5, %ymm3
  vpandq %ymm1, %ymm3, %ymm3
  vmovdqu64 %ymm3, 64(%rdi)
  vpshrdq $45, %ymm0, %ymm2, %ymm2
  vpandq %ymm1, %ymm2, %ymm2
  vmovdqu64 %ymm2, 64(%rbx)
  vmovdqu 1280(%rsi), %ymm2
  vpermt2d 1312(%rsi), %ymm15, %ymm2
  vmovdqu 1344(%rsi), %ymm3
  vpermt2d 1376(%rsi), %ymm15, %ymm3
  vmovdqa32 %ymm3, %ymm2{%k1}
  vmovdqu 1408(%rsi), %ymm3
  vpermt2d 1440(%rsi), %ymm15, %ymm3
  vmovdqu 1472(%rsi), %ymm5
  vpermt2d 1504(%rsi), %ymm15, %ymm5
  vmovdqa32 %ymm5, %ymm3{%k1}
  vpunpckldq %ymm3, %ymm2, %ymm5
  vpunpckhdq %ymm3, %ymm2, %ymm2
  vpshrdq $29, %ymm5, %ymm6, %ymm3
  vpandq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 288(%rdi)
  vpshrdq $29, %ymm2, %ymm0, %ymm0
  vpandq %ymm4, %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rbx)
  vpsrlq $12, %ymm5, %ymm0
  vpandq %ymm4, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpsrlq $12, %ymm2, %ymm0
  vpandq %ymm4, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rbx)
  vmovdqu 1536(%rsi), %ymm0
  vpermt2d 1568(%rsi), %ymm15, %ymm0
  vmovdqu 1600(%rsi), %ymm3
  vpermt2d 1632(%rsi), %ymm15, %ymm3
  vmovdqa32 %ymm3, %ymm0{%k1}
  vmovdqu 1664(%rsi), %ymm3
  vpermt2d 1696(%rsi), %ymm15, %ymm3
  vmovdqu 1728(%rsi), %ymm6
  vpermt2d 1760(%rsi), %ymm15, %ymm6
  vmovdqa32 %ymm6, %ymm3{%k1}
  vpunpckldq %ymm3, %ymm0, %ymm6
  vpunpckhdq %ymm3, %ymm0, %ymm0
  vpshrdq $59, %ymm6, %ymm5, %ymm3
  vpandq %ymm1, %ymm3, %ymm3
  vmovdqu64 %ymm3, 32(%rdi)
  vpshrdq $59, %ymm0, %ymm2, %ymm2
  vpandq %ymm1, %ymm2, %ymm1
  vmovdqu64 %ymm1, 32(%rbx)
  vmovdqu 1792(%rsi), %ymm1
  vpermt2d 1824(%rsi), %ymm15, %ymm1
  vmovdqu 1856(%rsi), %ymm2
  vpermt2d 1888(%rsi), %ymm15, %ymm2
  vmovdqa32 %ymm2, %ymm1{%k1}
  vmovdqu 1920(%rsi), %ymm2
  vpermt2d 1952(%rsi), %ymm15, %ymm2
  vmovdqu 1984(%rsi), %ymm3
  vpermt2d 2016(%rsi), %ymm15, %ymm3
  vmovdqa32 %ymm3, %ymm2{%k1}
  vpunpckldq %ymm2, %ymm1, %ymm3
  vpunpckhdq %ymm2, %ymm1, %ymm1
  vpshrdq $43, %ymm3, %ymm6, %ymm2
  vpandq %ymm4, %ymm2, %ymm2
  vmovdqu64 %ymm2, 256(%rdi)
  vpshrdq $43, %ymm1, %ymm0, %ymm0
  vpandq %ymm4, %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rbx)
  vmovdqu 2048(%rsi), %ymm0
  vpermt2d 2080(%rsi), %ymm15, %ymm0
  vmovdqu 2112(%rsi), %ymm2
  vpermt2d 2144(%rsi), %ymm15, %ymm2
  vmovdqa32 %ymm2, %ymm0{%k1}
  vpunpckldq %ymm0, %ymm0, %ymm2
  vpunpckhdq %ymm0, %ymm0, %ymm0
  vpshrdq $26, %ymm2, %ymm3, %ymm2
  vpandq %ymm4, %ymm2, %ymm2
  vmovdqu64 %ymm2, 128(%rdi)
  vpshrdq $26, %ymm0, %ymm1, %ymm0
  vpandq %ymm4, %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rbx)
  nop
  ret
  .p2align 4
Lu_ifma521lanes16:
  vpbroadcastq Lu_constants+384(%rip), %ymm0
  vmovdqu 256(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu 256(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 256(%rdi)
  vpaddq Lu_constants+792(%rip){1to4}, %ymm1, %ymm1
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 256(%rbx)
  vmovdqu 128(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu 128(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 128(%rdi)
  vpbroadcastq Lu_constants+312(%rip), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rbx)
  vpbroadcastq Lu_constants+288(%rip), %ymm1
  vmovdqu 0(%rsi), %ymm3
  vpaddq %ymm3, %ymm1, %ymm4
  vmovdqu 0(%rdx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm4
  vmovdqu64 %ymm4, 0(%rdi)
  vpaddq Lu_constants+688(%rip){1to4}, %ymm3, %ymm3
  vpsubq %ymm5, %ymm3, %ymm3
  vmovdqu64 %ymm3, 0(%rbx)
  vmovdqu 224(%rsi), %ymm3
  vpaddq %ymm3, %ymm0, %ymm4
  vmovdqu 224(%rdx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm4
  vmovdqu64 %ymm4, 224(%rdi)
  vpaddq Lu_constants+1816(%rip){1to4}, %ymm3, %ymm3
  vpsubq %ymm5, %ymm3, %ymm3
  vmovdqu64 %ymm3, 224(%rbx)
  vmovdqu 96(%rsi), %ymm3
  vpaddq %ymm3, %ymm1, %ymm4
  vmovdqu 96(%rdx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm4
  vmovdqu64 %ymm4, 96(%rdi)
  vpaddq Lu_constants+880(%rip){1to4}, %ymm3, %ymm3
  vpsubq %ymm5, %ymm3, %ymm3
  vmovdqu64 %ymm3, 96(%rbx)
  vmovdqu 320(%rsi), %ymm3
  vpaddq %ymm3, %ymm0, %ymm4
  vmovdqu 320(%rdx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm4
  vmovdqu64 %ymm4, 320(%rdi)
  vpaddq Lu_constants+1824(%rip){1to4}, %ymm3, %ymm3
  vpsubq %ymm5, %ymm3, %ymm3
  vmovdqu64 %ymm3, 320(%rbx)
  vmovdqu 192(%rsi), %ymm3
  vpaddq %ymm3, %ymm0, %ymm4
  vmovdqu 192(%rdx), %ymm5
  vpsubq %ymm5, %ymm4, %ymm4
  vmovdqu64 %ymm4, 192(%rdi)
  vpaddq %ymm3, %ymm2, %ymm2
  vpsubq %ymm5, %ymm2, %ymm2
  vmovdqu64 %ymm2, 192(%rbx)
  vmovdqu 64(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm3
  vmovdqu 64(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 64(%rdi)
  vpaddq Lu_constants+264(%rip){1to4}, %ymm2, %ymm2
  vpsubq %ymm4, %ymm2, %ymm2
  vmovdqu64 %ymm2, 64(%rbx)
  vmovdqu 288(%rsi), %ymm2
  vpaddq %ymm2, %ymm0, %ymm3
  vmovdqu 288(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 288(%rdi)
  vpaddq Lu_constants+648(%rip){1to4}, %ymm2, %ymm2
  vpsubq %ymm4, %ymm2, %ymm2
  vmovdqu64 %ymm2, 288(%rbx)
  vmovdqu 160(%rsi), %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqu 160(%rdx), %ymm3
  vpsubq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpaddq Lu_constants+464(%rip){1to4}, %ymm2, %ymm0
  vpsubq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rbx)
  vmovdqu 32(%rsi), %ymm0
  vpaddq %ymm0, %ymm1, %ymm1
  vmovdqu 32(%rdx), %ymm2
  vpsubq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 32(%rdi)
  vpaddq Lu_constants+1832(%rip){1to4}, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rbx)
  ret
  .p2align 4
Lu_ifma521lanes17:
  vmovdqu 256(%rsi), %ymm0
  vpaddq 256(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpaddq 128(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpaddq 0(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  vmovdqu 224(%rsi), %ymm0
  vpaddq 224(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpaddq 96(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 320(%rsi), %ymm0
  vpaddq 320(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 320(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpaddq 192(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpaddq 64(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 288(%rsi), %ymm0
  vpaddq 288(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpaddq 160(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpaddq 32(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  nop
  nop
  ret
  .p2align 4
Lu_ifma521lanes18:
  vpbroadcastq Lu_constants+584(%rip), %ymm0
  vpaddq 256(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vpbroadcastq Lu_constants+400(%rip), %ymm0
  vpaddq 128(%rsi), %ymm0, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpbroadcastq Lu_constants+592(%rip), %ymm1
  vpaddq 0(%rsi), %ymm1, %ymm1
  vmovdqu64 %ymm1, 0(%rdi)
  vpbroadcastq Lu_constants+600(%rip), %ymm1
  vpaddq 224(%rsi), %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpbroadcastq Lu_constants+608(%rip), %ymm1
  vpaddq 96(%rsi), %ymm1, %ymm1
  vmovdqu64 %ymm1, 96(%rdi)
  vpbroadcastq Lu_constants+432(%rip), %ymm1
  vpaddq 320(%rsi), %ymm1, %ymm1
  vmovdqu64 %ymm1, 320(%rdi)
  vpaddq 192(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq Lu_constants+328(%rip), %ymm0
  vpaddq 64(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq Lu_constants+440(%rip), %ymm0
  vpaddq 288(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vpbroadcastq Lu_constants+384(%rip), %ymm0
  vpaddq 160(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq Lu_constants+616(%rip), %ymm0
  vpaddq 32(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  nop
  nop
  nop
  ret
  .p2align 4
Lu_ifma521lanes19:
  vpbroadcastq Lu_constants+1944(%rip), %ymm0
  vpaddq 256(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vpbroadcastq Lu_constants+1952(%rip), %ymm0
  vpaddq 128(%rsi), %ymm0, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpbroadcastq Lu_constants+1960(%rip), %ymm1
  vpaddq 0(%rsi), %ymm1, %ymm1
  vmovdqu64 %ymm1, 0(%rdi)
  vpbroadcastq Lu_constants+1968(%rip), %ymm1
  vpaddq 224(%rsi), %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpbroadcastq Lu_constants+1976(%rip), %ymm1
  vpaddq 96(%rsi), %ymm1, %ymm1
  vmovdqu64 %ymm1, 96(%rdi)
  vpbroadcastq Lu_constants+1984(%rip), %ymm1
  vpaddq 320(%rsi), %ymm1, %ymm1
  vmovdqu64 %ymm1, 320(%rdi)
  vpaddq 192(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq Lu_constants+1992(%rip), %ymm0
  vpaddq 64(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq Lu_constants+2000(%rip), %ymm0
  vpaddq 288(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vpbroadcastq Lu_constants+2008(%rip), %ymm0
  vpaddq 160(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq Lu_constants+2016(%rip), %ymm0
  vpaddq 32(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  ret
  .p2align 4
Lu_ifma521lanes20:
  vpbroadcastq Lu_constants+456(%rip), %ymm0
  vmovdqu 256(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm1, %ymm2, %ymm2
  vmovdqu 256(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 256(%rdi)
  vpaddq %ymm3, %ymm1, %ymm1
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 256(%rbx)
  vmovdqu 128(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm1, %ymm2, %ymm2
  vmovdqu 128(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 128(%rdi)
  vpaddq %ymm3, %ymm1, %ymm1
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rbx)
  vpbroadcastq Lu_constants+328(%rip), %ymm1
  vmovdqu 0(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm3
  vpaddq %ymm2, %ymm3, %ymm3
  vmovdqu 0(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 0(%rdi)
  vpaddq %ymm4, %ymm2, %ymm2
  vpaddq %ymm4, %ymm2, %ymm2
  vmovdqu64 %ymm2, 0(%rbx)
  vmovdqu 224(%rsi), %ymm2
  vpaddq %ymm2, %ymm0, %ymm3
  vpaddq %ymm2, %ymm3, %ymm3
  vmovdqu 224(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 224(%rdi)
  vpaddq %ymm4, %ymm2, %ymm2
  vpaddq %ymm4, %ymm2, %ymm2
  vmovdqu64 %ymm2, 224(%rbx)
  vmovdqu 96(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm3
  vpaddq %ymm2, %ymm3, %ymm3
  vmovdqu 96(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 96(%rdi)
  vpaddq %ymm4, %ymm2, %ymm2
  vpaddq %ymm4, %ymm2, %ymm2
  vmovdqu64 %ymm2, 96(%rbx)
  vmovdqu 320(%rsi), %ymm2
  vpaddq %ymm2, %ymm0, %ymm3
  vpaddq %ymm2, %ymm3, %ymm3
  vmovdqu 320(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 320(%rdi)
  vpaddq %ymm4, %ymm2, %ymm2
  vpaddq %ymm4, %ymm2, %ymm2
  vmovdqu64 %ymm2, 320(%rbx)
  vmovdqu 192(%rsi), %ymm2
  vpaddq %ymm2, %ymm0, %ymm3
  vpaddq %ymm2, %ymm3, %ymm3
  vmovdqu 192(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 192(%rdi)
  vpaddq %ymm4, %ymm2, %ymm2
  vpaddq %ymm4, %ymm2, %ymm2
  vmovdqu64 %ymm2, 192(%rbx)
  vmovdqu 64(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm3
  vpaddq %ymm2, %ymm3, %ymm3
  vmovdqu 64(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 64(%rdi)
  vpaddq %ymm4, %ymm2, %ymm2
  vpaddq %ymm4, %ymm2, %ymm2
  vmovdqu64 %ymm2, 64(%rbx)
  vmovdqu 288(%rsi), %ymm2
  vpaddq %ymm2, %ymm0, %ymm3
  vpaddq %ymm2, %ymm3, %ymm3
  vmovdqu 288(%rdx), %ymm4
  vpsubq %ymm4, %ymm3, %ymm3
  vpsubq %ymm4, %ymm3, %ymm3
  vmovdqu64 %ymm3, 288(%rdi)
  vpaddq %ymm4, %ymm2, %ymm2
  vpaddq %ymm4, %ymm2, %ymm2
  vmovdqu64 %ymm2, 288(%rbx)
  vmovdqu 160(%rsi), %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqu 160(%rdx), %ymm3
  vpsubq %ymm3, %ymm0, %ymm0
  vpsubq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpaddq %ymm3, %ymm2, %ymm0
  vpaddq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rbx)
  vmovdqu 32(%rsi), %ymm0
  vpaddq %ymm0, %ymm1, %ymm1
  vpaddq %ymm0, %ymm1, %ymm1
  vmovdqu 32(%rdx), %ymm2
  vpsubq %ymm2, %ymm1, %ymm1
  vpsubq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 32(%rdi)
  vpaddq %ymm2, %ymm0, %ymm0
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rbx)
  nop
  nop
  ret
  .p2align 4
Lu_ifma521lanes21:
  vpbroadcastq Lu_constants+464(%rip), %ymm0
  vpaddq 256(%rsi), %ymm0, %ymm1
  vpsubq 256(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 256(%rdi)
  vpaddq 128(%rsi), %ymm0, %ymm1
  vpsubq 128(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpbroadcastq Lu_constants+312(%rip), %ymm1
  vpaddq 0(%rsi), %ymm1, %ymm2
  vpsubq 0(%rdx), %ymm2, %ymm2
  vmovdqu64 %ymm2, 0(%rdi)
  vpaddq 224(%rsi), %ymm0, %ymm2
  vpsubq 224(%rdx), %ymm2, %ymm2
  vmovdqu64 %ymm2, 224(%rdi)
  vpaddq 96(%rsi), %ymm1, %ymm2
  vpsubq 96(%rdx), %ymm2, %ymm2
  vmovdqu64 %ymm2, 96(%rdi)
  vpaddq 320(%rsi), %ymm0, %ymm2
  vpsubq 320(%rdx), %ymm2, %ymm2
  vmovdqu64 %ymm2, 320(%rdi)
  vpaddq 192(%rsi), %ymm0, %ymm2
  vpsubq 192(%rdx), %ymm2, %ymm2
  vmovdqu64 %ymm2, 192(%rdi)
  vpaddq 64(%rsi), %ymm1, %ymm2
  vpsubq 64(%rdx), %ymm2, %ymm2
  vmovdqu64 %ymm2, 64(%rdi)
  vpaddq 288(%rsi), %ymm0, %ymm2
  vpsubq 288(%rdx), %ymm2, %ymm2
  vmovdqu64 %ymm2, 288(%rdi)
  vpaddq 160(%rsi), %ymm0, %ymm0
  vpsubq 160(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpaddq 32(%rsi), %ymm1, %ymm0
  vpsubq 32(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  ret
  .p2align 4
Lu_ifma521lanes22:
  vpbroadcastq Lu_constants+672(%rip), %ymm0
  vmovdqu 256(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vpbroadcastq Lu_constants+680(%rip), %ymm0
  vmovdqu 128(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm1, %ymm2, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpbroadcastq Lu_constants+688(%rip), %ymm1
  vmovdqu 0(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 0(%rdi)
  vpbroadcastq Lu_constants+696(%rip), %ymm1
  vmovdqu 224(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpbroadcastq Lu_constants+424(%rip), %ymm1
  vmovdqu 96(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 96(%rdi)
  vpbroadcastq Lu_constants+432(%rip), %ymm1
  vmovdqu 320(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 320(%rdi)
  vmovdqu 192(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq Lu_constants+264(%rip), %ymm0
  vmovdqu 64(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq Lu_constants+584(%rip), %ymm0
  vmovdqu 288(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vpbroadcastq Lu_constants+384(%rip), %ymm0
  vmovdqu 160(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq Lu_constants+704(%rip), %ymm0
  vmovdqu 32(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  nop
  ret
  .p2align 4
Lu_ifma521lanes23:
  vmovdqu 256(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 256(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 128(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 0(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  vmovdqu 224(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 224(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 96(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 320(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 320(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 320(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 192(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 64(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 288(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 288(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 160(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 32(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  nop
  nop
  ret
  .p2align 4
Lu_ifma521lanes24:
  vpbroadcastq Lu_constants+672(%rip), %ymm0
  vmovdqu 256(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 256(%rdx), %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vpaddq Lu_constants+856(%rip){1to4}, %ymm1, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rbx)
  vpbroadcastq Lu_constants+680(%rip), %ymm0
  vmovdqu 128(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu 128(%rdx), %ymm3
  vpaddq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 128(%rdi)
  vpbroadcastq Lu_constants+720(%rip), %ymm2
  vpaddq %ymm2, %ymm1, %ymm4
  vpaddq %ymm1, %ymm4, %ymm1
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rbx)
  vpbroadcastq Lu_constants+688(%rip), %ymm1
  vmovdqu 0(%rsi), %ymm3
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu 0(%rdx), %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu64 %ymm1, 0(%rdi)
  vpaddq Lu_constants+864(%rip){1to4}, %ymm3, %ymm1
  vpaddq %ymm3, %ymm1, %ymm1
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu64 %ymm1, 0(%rbx)
  vpbroadcastq Lu_constants+696(%rip), %ymm1
  vmovdqu 224(%rsi), %ymm3
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu 224(%rdx), %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpaddq Lu_constants+872(%rip){1to4}, %ymm3, %ymm1
  vpaddq %ymm3, %ymm1, %ymm1
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rbx)
  vpbroadcastq Lu_constants+424(%rip), %ymm1
  vmovdqu 96(%rsi), %ymm3
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu 96(%rdx), %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu64 %ymm1, 96(%rdi)
  vpaddq Lu_constants+880(%rip){1to4}, %ymm3, %ymm1
  vpaddq %ymm3, %ymm1, %ymm1
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu64 %ymm1, 96(%rbx)
  vpbroadcastq Lu_constants+432(%rip), %ymm1
  vmovdqu 320(%rsi), %ymm3
  vpaddq %ymm3, %ymm1, %ymm1
  vmovdqu 320(%rdx), %ymm4
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu64 %ymm1, 320(%rdi)
  vpaddq Lu_constants+440(%rip){1to4}, %ymm3, %ymm1
  vpaddq %ymm3, %ymm1, %ymm1
  vpaddq %ymm4, %ymm1, %ymm1
  vmovdqu64 %ymm1, 320(%rbx)
  vmovdqu 192(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 192(%rdx), %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpaddq %ymm1, %ymm2, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rbx)
  vpbroadcastq Lu_constants+264(%rip), %ymm0
  vmovdqu 64(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 64(%rdx), %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpaddq Lu_constants+280(%rip){1to4}, %ymm1, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rbx)
  vpbroadcastq Lu_constants+584(%rip), %ymm0
  vmovdqu 288(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 288(%rdx), %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vpaddq Lu_constants+392(%rip){1to4}, %ymm1, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rbx)
  vpbroadcastq Lu_constants+384(%rip), %ymm0
  vmovdqu 160(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 160(%rdx), %ymm2
  vpaddq %ymm2, %ymm0, %ymm3
  vmovdqu64 %ymm3, 160(%rdi)
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rbx)
  vpbroadcastq Lu_constants+704(%rip), %ymm0
  vmovdqu 32(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu 32(%rdx), %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vpaddq Lu_constants+888(%rip){1to4}, %ymm1, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rbx)
  nop
  nop
  nop
  nop
  nop
  ret
  .p2align 4
Lu_ifma521lanes25:
  vpbroadcastq Lu_constants+464(%rip), %ymm0
  vpsubq 256(%rsi), %ymm0, %ymm1
  vmovdqu64 %ymm1, 256(%rdi)
  vpsubq 128(%rsi), %ymm0, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpbroadcastq Lu_constants+312(%rip), %ymm1
  vpsubq 0(%rsi), %ymm1, %ymm2
  vmovdqu64 %ymm2, 0(%rdi)
  vpsubq 224(%rsi), %ymm0, %ymm2
  vmovdqu64 %ymm2, 224(%rdi)
  vpsubq 96(%rsi), %ymm1, %ymm2
  vmovdqu64 %ymm2, 96(%rdi)
  vpsubq 320(%rsi), %ymm0, %ymm2
  vmovdqu64 %ymm2, 320(%rdi)
  vpsubq 192(%rsi), %ymm0, %ymm2
  vmovdqu64 %ymm2, 192(%rdi)
  vpsubq 64(%rsi), %ymm1, %ymm2
  vmovdqu64 %ymm2, 64(%rdi)
  vpsubq 288(%rsi), %ymm0, %ymm2
  vmovdqu64 %ymm2, 288(%rdi)
  vpsubq 160(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpsubq 32(%rsi), %ymm1, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  nop
  nop
  ret
  .p2align 4
Lu_ifma521lanes26:
  vpbroadcastq Lu_constants+624(%rip), %ymm0
  vmovdqu 256(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq 256(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vpbroadcastq Lu_constants+632(%rip), %ymm0
  vmovdqu 128(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm1, %ymm2, %ymm1
  vpaddq 128(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpbroadcastq Lu_constants+2024(%rip), %ymm1
  vmovdqu 0(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq 0(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 0(%rdi)
  vpbroadcastq Lu_constants+1872(%rip), %ymm1
  vmovdqu 224(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq 224(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpbroadcastq Lu_constants+464(%rip), %ymm1
  vmovdqu 96(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq 96(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 96(%rdi)
  vpbroadcastq Lu_constants+656(%rip), %ymm1
  vmovdqu 320(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq %ymm2, %ymm1, %ymm1
  vpaddq 320(%rdx), %ymm1, %ymm1
  vmovdqu64 %ymm1, 320(%rdi)
  vmovdqu 192(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq 192(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq Lu_constants+312(%rip), %ymm0
  vmovdqu 64(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq 64(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq Lu_constants+664(%rip), %ymm0
  vmovdqu 288(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq 288(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vpaddq 160(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq Lu_constants+560(%rip), %ymm0
  vmovdqu 32(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq %ymm1, %ymm0, %ymm0
  vpaddq 32(%rdx), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  nop
  ret
  .p2align 4
Lu_ifma521lanes27:
  vpermq $177, 256(%rsi), %ymm0
  vpaddq Lu_constants+584(%rip){1to4}, %ymm0, %ymm1
  vmovdqu64 %ymm1, 256(%rdi)
  vmovdqu64 %ymm0, 256(%rbx)
  vpermq $177, 128(%rsi), %ymm0
  vpbroadcastq Lu_constants+400(%rip), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu64 %ymm2, 128(%rdi)
  vmovdqu64 %ymm0, 128(%rbx)
  vpermq $177, 0(%rsi), %ymm0
  vpaddq Lu_constants+592(%rip){1to4}, %ymm0, %ymm2
  vmovdqu64 %ymm2, 0(%rdi)
  vmovdqu64 %ymm0, 0(%rbx)
  vpermq $177, 224(%rsi), %ymm0
  vpaddq Lu_constants+600(%rip){1to4}, %ymm0, %ymm2
  vmovdqu64 %ymm2, 224(%rdi)
  vmovdqu64 %ymm0, 224(%rbx)
  vpermq $177, 96(%rsi), %ymm0
  vpaddq Lu_constants+608(%rip){1to4}, %ymm0, %ymm2
  vmovdqu64 %ymm2, 96(%rdi)
  vmovdqu64 %ymm0, 96(%rbx)
  vpermq $177, 320(%rsi), %ymm0
  vpaddq Lu_constants+432(%rip){1to4}, %ymm0, %ymm2
  vmovdqu64 %ymm2, 320(%rdi)
  vmovdqu64 %ymm0, 320(%rbx)
  vpermq $177, 192(%rsi), %ymm0
  vpaddq %ymm0, %ymm1, %ymm1
  vmovdqu64 %ymm1, 192(%rdi)
  vmovdqu64 %ymm0, 192(%rbx)
  vpermq $177, 64(%rsi), %ymm0
  vpaddq Lu_constants+328(%rip){1to4}, %ymm0, %ymm1
  vmovdqu64 %ymm1, 64(%rdi)
  vmovdqu64 %ymm0, 64(%rbx)
  vpermq $177, 288(%rsi), %ymm0
  vpaddq Lu_constants+440(%rip){1to4}, %ymm0, %ymm1
  vmovdqu64 %ymm1, 288(%rdi)
  vmovdqu64 %ymm0, 288(%rbx)
  vpermq $177, 160(%rsi), %ymm0
  vpaddq Lu_constants+384(%rip){1to4}, %ymm0, %ymm1
  vmovdqu64 %ymm1, 160(%rdi)
  vmovdqu64 %ymm0, 160(%rbx)
  vpermq $177, 32(%rsi), %ymm0
  vpaddq Lu_constants+616(%rip){1to4}, %ymm0, %ymm1
  vmovdqu64 %ymm1, 32(%rdi)
  vmovdqu64 %ymm0, 32(%rbx)
  nop
  nop
  ret
  .p2align 4
Lu_ifma521lanes28:
  vpermq $78, 256(%rsi), %ymm0
  vpaddq Lu_constants+584(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vpermq $78, 128(%rsi), %ymm0
  vpbroadcastq Lu_constants+400(%rip), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vpermq $78, 0(%rsi), %ymm0
  vpaddq Lu_constants+592(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  vpermq $78, 224(%rsi), %ymm0
  vpaddq Lu_constants+600(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vpermq $78, 96(%rsi), %ymm0
  vpaddq Lu_constants+608(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vpermq $78, 320(%rsi), %ymm0
  vpaddq Lu_constants+432(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 320(%rdi)
  vpermq $78, 192(%rsi), %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpermq $78, 64(%rsi), %ymm0
  vpaddq Lu_constants+328(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpermq $78, 288(%rsi), %ymm0
  vpaddq Lu_constants+440(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vpermq $78, 160(%rsi), %ymm0
  vpaddq Lu_constants+384(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpermq $78, 32(%rsi), %ymm0
  vpaddq Lu_constants+616(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  nop
  ret
  .p2align 4
Lu_ifma521lanes29:
  vmovdqu 32(%rsi), %ymm0
  vpsrlq $48, %ymm0, %ymm1
  vmovdqu 256(%rsi), %ymm2
  vpsrlq $47, %ymm2, %ymm3
  vpbroadcastq Lu_constants+384(%rip), %ymm4
  vpandq %ymm4, %ymm2, %ymm2
  vpaddq %ymm1, %ymm2, %ymm1
  vmovdqu 128(%rsi), %ymm2
  vpsrlq $47, %ymm2, %ymm5
  vpandq %ymm4, %ymm2, %ymm2
  vpaddq %ymm3, %ymm2, %ymm2
  vmovdqu 0(%rsi), %ymm3
  vpsrlq $48, %ymm3, %ymm6
  vpbroadcastq Lu_constants+288(%rip), %ymm7
  vpandq %ymm7, %ymm3, %ymm3
  vpaddq %ymm5, %ymm3, %ymm3
  vmovdqu 224(%rsi), %ymm5
  vpsrlq $47, %ymm5, %ymm8
  vpandq %ymm4, %ymm5, %ymm5
  vpaddq %ymm6, %ymm5, %ymm5
  vmovdqu 96(%rsi), %ymm6
  vpsrlq $48, %ymm6, %ymm9
  vpandq %ymm7, %ymm6, %ymm6
  vpaddq %ymm8, %ymm6, %ymm6
  vmovdqu 320(%rsi), %ymm8
  vpsrlq $47, %ymm8, %ymm10
  vpandq %ymm4, %ymm8, %ymm8
  vpaddq %ymm9, %ymm8, %ymm8
  vmovdqu 192(%rsi), %ymm9
  vpsrlq $47, %ymm9, %ymm11
  vpandq %ymm4, %ymm9, %ymm9
  vpaddq %ymm10, %ymm9, %ymm9
  vmovdqu 64(%rsi), %ymm10
  vpsrlq $48, %ymm10, %ymm12
  vpandq %ymm7, %ymm10, %ymm10
  vpaddq %ymm11, %ymm10, %ymm10
  vmovdqu 288(%rsi), %ymm11
  vpsrlq $47, %ymm11, %ymm13
  vpandq %ymm4, %ymm11, %ymm11
  vpaddq %ymm12, %ymm11, %ymm11
  vmovdqu 160(%rsi), %ymm12
  vpsrlq $47, %ymm12, %ymm14
  vpandq %ymm4, %ymm12, %ymm4
  vpaddq %ymm13, %ymm4, %ymm4
  vpandq %ymm7, %ymm0, %ymm0
  vpaddq %ymm14, %ymm0, %ymm0
  vmovdqu64 %ymm1, 256(%rdi)
  vmovdqu64 %ymm2, 128(%rdi)
  vmovdqu64 %ymm3, 0(%rdi)
  vmovdqu64 %ymm5, 224(%rdi)
  vmovdqu64 %ymm6, 96(%rdi)
  vmovdqu64 %ymm8, 320(%rdi)
  vmovdqu64 %ymm9, 192(%rdi)
  vmovdqu64 %ymm10, 64(%rdi)
  vmovdqu64 %ymm11, 288(%rdi)
  vmovdqu64 %ymm4, 160(%rdi)
  vmovdqu64 %ymm0, 32(%rdi)
  ret
FASTP_RODATA small_data2270
  .p2align 6, 0x0
Lu_ifma521lanes0_comb:
  .long 0xefd62d3d, 0x67c26719, 0x7a153acb, 0x61f7f208, 0x7a6db02b, 0x1b64253, 0x5f09ad17, 0xec798425
  .long 0x47443750, 0x929938cf, 0x8b5bc30, 0x793ffe97, 0x2a0b6d85, 0x5f5dc0c1, 0xf5915d69, 0x3b47fa77
  .long 0xfb046ab5, 0xa9f47551, 0x6bcedfd5, 0xbf493955, 0x39817d3f, 0x5c632d94, 0x29914c73, 0x40bc92ac
  .long 0xb039e58d, 0xf378d6ef, 0xebf4ee05, 0xbdaefc7, 0xd5b5072, 0x47fd8bda, 0xbd5d69e9, 0x91433dd0
  .long 0x4dbea241, 0x52e2fadd, 0x3a02be2, 0x493ec15a, 0x4acafa53, 0x53e050bf, 0xd3f6bf8f, 0x42c0b201
  .long 0x9002e647, 0x8d2bf04e, 0x847ffec, 0x57a2fd0c, 0xc5e86151, 0x10291efc, 0x929fe638, 0xe62254ff
  .long 0x6a56fe83, 0xfd632b12, 0x2308c02d, 0x9a3f0124, 0x7ff0f0eb, 0xb9871b95, 0xe708645, 0xb56e2370
  .long 0x645cb947, 0x9ffcbb91, 0x106fe758, 0xd66441bb, 0x57e87af, 0x7b082d87, 0x7dbf8af8, 0x9ae5732
  .long 0xd2188333, 0x71cef572, 0x3934bea6, 0x58325760, 0x64909706, 0x3f169f78, 0x97f08178, 0x4f34bd71
  .long 0x72f8e1e, 0x4790ea87, 0xdbd86625, 0xdd653903, 0x1a2cbe87, 0x6a454b16, 0x1bcc5713, 0x5e2f2ad0
  .long 0x58dc29fb, 0x83171c29, 0x9015d2ac, 0x4e6fd2a9, 0xf2c304df, 0x787e42ee, 0xce7e81ed, 0x82a98837
  .long 0xc5e055ab, 0x8aff19de, 0x4210d349, 0xfc84bc96, 0x4ebbbebd, 0xf4896aa2, 0x1e784278, 0xdb445d75
  .long 0x28fed118, 0x6ff61687, 0x8fcc2c04, 0x8dc43dfc, 0xcc7f3f00, 0x4b2d6231, 0x1867add6, 0xfd74f097
  .long 0xf542db2c, 0x3e844f70, 0xd66c3dfc, 0xcafc4ad8, 0x59a788c1, 0x3d22d311, 0x15212860, 0xfb6349eb
  .long 0x7846281f, 0x21ea1e57, 0x29aa91b8, 0xc3eb65b7, 0xae10a0a4, 0xa8a15294, 0xfc12e8be, 0xa4070410
  .long 0x99b8e474, 0x2dc7511e, 0xcec86e5d, 0x76e7dd0, 0xdbb782e, 0xf228b92b, 0x7b479760, 0xb06bd8cd
  .long 0x63a92163, 0xebae7567, 0x463a71b7, 0x2a004d64, 0x53dfd5d4, 0x8df8a3fd, 0x17ca93f3, 0x6cf2b9b9
  .long 0x4939f808, 0xcdc07ccc, 0x20af043, 0xd90e9550, 0x5af48a6c, 0x385612b4, 0xebff2b22, 0x479618d5
  .long 0x35d6f491, 0x55e52692, 0xe0222293, 0x854e99b7, 0x344ee12d, 0x501dada6, 0xf4287b2a, 0xaaced7fa
  .long 0x83d60818, 0x92cba48, 0x1549b162, 0xd28fe88e, 0xbc71e8ee, 0xb5f84850, 0xdf279a05, 0xeded40b1
  .long 0xf42dc97e, 0xbd7c9c3a, 0xee638982, 0xce9b4257, 0xdbe72420, 0x63fd7eb3, 0x21d03e9, 0x838087f
  .long 0xf9e1502d, 0x76c50544, 0x16c959b6, 0x92773355, 0xafb70a12, 0x87fb25a6, 0x88dce863, 0x67b96b62
  .long 0xc5280994, 0xa654e185, 0xc3bce14b, 0xf4239764, 0xf1acc9fe, 0x34f09371, 0x84f08c6d, 0xbcb7ec96
  .long 0xff409ae4, 0xa98075b3, 0xed8c86c9, 0x846408d, 0x8817638b, 0x1a761508, 0xe30e70c4, 0xe49156b9
  .long 0x2120e9d1, 0x5a058188, 0xffcbf69f, 0xcbaaddd0, 0x3f30a97c, 0xee81f85a, 0xf64fb549, 0x804ff02d
  .long 0xa9273b59, 0x1b13866b, 0x17f8ad03, 0xb9747b31, 0x3744a4a1, 0x420217e5, 0x7515120a, 0xb0ed5d36
  .long 0xd13ce0cf, 0xcefabd4, 0x5962c626, 0xc11c1d66, 0xde2f426a, 0x1c061c77, 0x1d006d1a, 0xa85688b0
  .long 0xad8b7f8d, 0x8e04a7d1, 0xac8b03f3, 0xb1c90d38, 0xa59579d, 0x92a925da, 0xbc2dcec9, 0x174dc4c7
  .long 0xeabd7cc2, 0xcd12d204, 0xec1df2f4, 0xe536f30f, 0xb3f0d1d6, 0x8044ee33, 0x490344f0, 0xc836b4b5
  .long 0x935c2067, 0x89c8eaed, 0xc9bb0470, 0x5be02375, 0xaa0ec96a, 0xb7fcad16, 0x9b3cadad, 0xc86bf490
  .long 0xa9b1618f, 0xd09e5bae, 0x9ada0293, 0x2990f406, 0x4acf0d09, 0xa33ed876, 0xb082c4d1, 0xb17ca031
  .long 0x721fda2f, 0x894d1b0a, 0x93961d40, 0x839a5df, 0xdd58ab39, 0x2477561e, 0xdaf30fad, 0xc4087b53
  .long 0x7520189a, 0x958499b, 0x818c4c12, 0x40ff9634, 0xde92e086, 0xe28a23ac, 0xa5335a3b, 0x782ca073
  .long 0x83e8cbf7, 0xe2b44f23, 0xbb558092, 0x64dc63b2, 0x10cbc8b9, 0x9b968a63, 0xd19fb90, 0x8793f92b
  .long 0x735f23e8, 0xa485fe9b, 0x9026d73b, 0xef1699a4, 0x121487d1, 0xbe926867, 0x6bea7877, 0xbb16bfca
  .long 0x8d1d2d53, 0x77a01389, 0x35831d36, 0x44f35b67, 0x6b3f0dc6, 0xb058a0ac, 0xda7f16e2, 0x30b5f678
  .long 0xeb706203, 0xe3db9b32, 0xb28dbce5, 0x2ae44d0f, 0x37539543, 0x5139f3df, 0x6e878385, 0x7bd32906
  .long 0xea719d9, 0x2036a1e, 0x867ad3b8, 0x3749ad54, 0x37a355d6, 0x3e2b63f4, 0x4a1881d5, 0x181fa1d2
  .long 0x169a047b, 0xe057c144, 0x20516c38, 0x6143b53f, 0xdfde9516, 0x51084be4, 0x386bacd0, 0x8069bcdc
  .long 0x11edc680, 0xc960af56, 0xab188e9f, 0xb77effd, 0x81afff52, 0xd74a464c, 0xe1f10633, 0xd07dab72
  .long 0x394eaabb, 0x82c91, 0x1348beee, 0xbe6000a7, 0xd8fc97b8, 0xf7278b52, 0x7a3ccc06, 0x8b545d37
  .long 0x7934bf5, 0x8a9f9007, 0xaa489948, 0x526d0780, 0xf05d2559, 0x8fcc4a6f, 0x4e0a41a0, 0xf8cb1c69
  .long 0xe9cb0ad3, 0xd705e445, 0x6b098ff6, 0x28a99705, 0x17c7069a, 0x3b37a332, 0x1a1a9274, 0x58195513
  .long 0xaae0e1d3, 0x72d9d2f8, 0xdebff7e9, 0x617fc9b1, 0xb7e4b4b, 0xa0d4202, 0x8da1a607, 0x7de3d7e9
  .long 0x222a5548, 0x65cb3de2, 0x314e5a37, 0x3f9ddbd2, 0xf72ae7c8, 0x3537572c, 0x81a5d638, 0xac495b78
  .long 0x27241cc6, 0xa4f8bfd, 0x1686be6e, 0xa928b1c2, 0xf1805374, 0xb08e8e41, 0x87033177, 0xdfebcd5b
  .long 0xb1bb7623, 0x93c96ed7, 0x15f7eaf4, 0x888175fb, 0x4cbf28cd, 0x6ce4f767, 0x1718995b, 0xded5c75e
  .long 0x6dde8ce, 0x4e066c46, 0xe210301a, 0x49777b77, 0x4f17cbf8, 0x15954598, 0xd0658d45, 0x6dd8ddf4
  .long 0xb85f8189, 0xe9b3b72c, 0x8217b119, 0x67d95fa9, 0xe520bbda, 0xaebf845d, 0x13777c91, 0xf5f2b8ba
  .long 0xd4ab2249, 0x30c8c808, 0xccf48d44, 0x310e2e4f, 0x6a924a6c, 0x6ae5ead, 0xf1a775a7, 0x37ad7959
  .long 0x3957d7b5, 0xef437849, 0xb227aede, 0x6df90d07, 0xddaf4899, 0x8e0acd6b, 0x4acdf0fb, 0x4eec90ec
  .long 0x8f0603d0, 0xd67b210f, 0x14517b0f, 0x39d8dfc6, 0xb17d1ae, 0x26582158, 0x116d0cd7, 0x63f7336e
  .long 0xfffccb82, 0x307b34ca, 0x5ac3d036, 0x44f39e5f, 0xa89d00a8, 0x20059719, 0x6eb314c7, 0x7a1adf05
  .long 0x771c01bf, 0xaedbc676, 0x5a1db20c, 0xca86e577, 0x409f7da0, 0x250df7b7, 0xd49f5895, 0x7d8a5c92
  .long 0x8faf4e97, 0xc8a6fc75, 0x27bcb6da, 0x21175f12, 0xc8df92f9, 0x6e45faf7, 0xd896fdb9, 0x8448e6c0
  .long 0x8d88354b, 0x57a524b4, 0x6f5397f9, 0x11a496b, 0xe0ba220c, 0x3e3b48d8, 0xd81b3661, 0x6135acce
  .long 0x29459777, 0x43740cb3, 0xd954ad9c, 0x8c848955, 0x14596dee, 0x945d45cc, 0x183136d0, 0xa3b8c0a8
  .long 0x8e1ea902, 0xacb0bf9b, 0xe03f499d, 0x9dada497, 0x75791e88, 0xda31212d, 0xc7dd578a, 0x99f37c8d
  .long 0x84a0b59a, 0x77bf919f, 0xf1421362, 0xd2e536bf, 0x4e96808, 0xfb3c10b3, 0xfa6849c7, 0x535f4a84
  .long 0x936ac913, 0xb9e52a64, 0xfa015100, 0xc80249b6, 0xba1b447b, 0x63e7b041, 0xeeed22dd, 0xd5c47258
  .long 0x5c348c65, 0xc2ab8a76, 0xd02c139a, 0x26526fd4, 0x5547bd57, 0xd13d672b, 0x41cb87cc, 0x17ef4b75
  .long 0xef36c094, 0x691d1927, 0x21f298b, 0xab48762d, 0xf437ec6b, 0xecd38a16, 0xd88bf8f0, 0x500d0a84
  .long 0x8242d8f8, 0x45f11f62, 0x219a436b, 0x87ead580, 0xc8f6e4d7, 0x10475de9, 0x221c0b9d, 0xbabe8bfb
  .long 0xc6b641b9, 0xd25c4403, 0xa39aa5f5, 0x31e698d4, 0x76fc31e8, 0x1012b11d, 0xe5e716ef, 0x2c78a02f
  .long 0x5a, 0x83, 0x1dd, 0x13e, 0x74, 0xe6, 0x19e, 0x1fb
  .long 0x134, 0x118, 0x1e9, 0xce, 0xb7, 0x2e, 0x174, 0x1f1
  .long 0x47, 0x186, 0x1da, 0xc7, 0x42, 0x88, 0xc8, 0xa7
  .long 0x0, 0x59, 0x196, 0x1dc, 0x145, 0x130, 0x39, 0x1e7
  .long 0xf6461e58, 0x2d2d462b, 0x49672f00, 0x95c8bc63, 0xdcc3d7fe, 0x130c9643, 0x7e1f02fd, 0x4804b16a
  .long 0x48374c73, 0x2b78cac9, 0x5c6017c8, 0xc1fca168, 0x44afe64f, 0x2d0b7d7a, 0xbe9a48d5, 0xc094b40e
  .long 0x6db057d3, 0x3d21e6dd, 0x154e377c, 0x302cb44d, 0x11ad486b, 0x9dbb177a, 0xf13c4089, 0x9e550f4b
  .long 0xd5f68e19, 0x4bb4c1e3, 0xdd54ccbc, 0x43dc4125, 0xbabbecf9, 0xcba908d7, 0x300bb2a, 0xe8ccea85
  .long 0xc404324, 0x6f17987b, 0xea48ff84, 0x69d2d8e9, 0x1a7833e, 0xc7dbafae, 0xd18dfb16, 0xc8f0f9af
  .long 0xf4670369, 0xfb6bbef5, 0xe561f8de, 0x22bc15bf, 0xd97effca, 0x8d80b978, 0x7d56f897, 0xd7299bb6
  .long 0x117c5316, 0x1140878c, 0xa25e2593, 0xb50ee84a, 0x419cc8eb, 0xcb62e90b, 0xb22a3043, 0x11519238
  .long 0xbcf37ffe, 0x8a48aa77, 0x5066983c, 0xdf55907, 0xd3e49615, 0xc10b7c53, 0x1977873b, 0x2c3eeac7
  .long 0xa4c31745, 0x1e450f86, 0xa16183ea, 0x9d208f72, 0x3a214868, 0xf446cf89, 0x41a2d1e9, 0x9835a958
  .long 0x416de144, 0xc0a8bbee, 0x361b57c, 0x72f490f4, 0x5fa0e46f, 0x553710d4, 0x3d5aad54, 0x8463f7da
  .long 0xa7198cdc, 0x6f48d1a1, 0xe99bfeeb, 0x1ecb3eee, 0xc343581b, 0xf681658e, 0x43b48034, 0x9e04fb07
  .long 0x44b3c309, 0xa501b9a3, 0x2d9370fa, 0xf9495d8e, 0xe8c3bcc4, 0x447f8377, 0x32d3ebb6, 0xb872efa7
  .long 0xc7219a5c, 0xfd9b4535, 0xb3f74287, 0x397c6dca, 0xaea3c69d, 0xd1f0ad07, 0xfa39d552, 0xdfe8bb66
  .long 0xb8cf784a, 0x83bbee8a, 0xc3290787, 0x7e5956c8, 0xe1386389, 0xdc2f84f2, 0x20caad60, 0xe3de7546
  .long 0x4f53ed00, 0xd74d6e53, 0x48be699d, 0xe92188d7, 0x24bd3246, 0xfc5b927c, 0xc7caf6eb, 0xce6273d9
  .long 0x1608d0d8, 0x9387d0f6, 0x10b11421, 0x9047b95a, 0xb14e5163, 0x5d7fd74, 0xadfbfc0d, 0x611a6dfc
  .long 0xece1ff06, 0x420807a6, 0xef0d93be, 0xaf3adaa4, 0xf94022ab, 0xaf021ba7, 0xcc89cab5, 0x8d1ce8bb
  .long 0x1f2df03d, 0x42f95a8d, 0xc1064e8f, 0x4671dda1, 0xaaff9505, 0xf940317d, 0x1b9200b, 0xb42c990a
  .long 0x7ef23052, 0x96b3973c, 0x7ee92f6b, 0x675c36ce, 0x7f20b367, 0x5d90ae6a, 0xb524e456, 0xc46dc927
  .long 0x170de660, 0x65cbc0fe, 0xc7faf438, 0x37fa350, 0x253f084a, 0xf86b4de6, 0x3c208b0e, 0x547b7724
  .long 0xb1556eb0, 0xc03e38b1, 0x3b5b957, 0x8fd6cb13, 0x32bb808f, 0x9a2bbcee, 0x7fe1d142, 0x87c3ecf8
  .long 0x6a97abe9, 0xb8b3c97b, 0x339ec6f5, 0x488746da, 0x295288e3, 0x61321931, 0xff1185ff, 0xca60d67c
  .long 0x60a96bcf, 0xd8e0f794, 0xa3db9c62, 0x62454ad6, 0x5f7ed338, 0x1a8e3aa3, 0x75cf1c81, 0xf0dd2588
  .long 0xe842382b, 0x78e2ab8e, 0x9d379086, 0x1b23abbd, 0xe2169857, 0xd915fb59, 0xd8120401, 0xa61618c1
  .long 0x5fb669e4, 0xfe42ad28, 0x22b80892, 0xc1ca5685, 0xa15b8179, 0xac5f2957, 0xb0c85c8b, 0xf74e010a
  .long 0x6624ffcc, 0x76323587, 0x340fcb29, 0x3976d53d, 0xfa742aa3, 0xa2644fcf, 0x63690631, 0x32b740c7
  .long 0xf0f7d217, 0x5b10e6a9, 0x225bbb18, 0xac1cd1ff, 0xd4f96762, 0x19c29782, 0xab3caf21, 0x56413567
  .long 0xba7fbecb, 0x729fd3a2, 0x847ee0f8, 0xb442a9f6, 0x99f1d6be, 0x1c5dc750, 0xd09f5247, 0xdbedf5ff
  .long 0x19dfbc31, 0xb7348053, 0x2ddc2854, 0x67e19d6, 0x751c28b8, 0x61a781d3, 0x13b08446, 0xc47c04fa
  .long 0x52f5c1cb, 0x55f87198, 0x54700346, 0x5415c9b3, 0xc8202a4e, 0x70952eb5, 0xf2f4fd40, 0x7c31b9a8
  .long 0x515f9e40, 0x3addeab4, 0xb959cb2b, 0x7aa26e4f, 0x1d648c9d, 0xbf4ded34, 0x7910c3f5, 0xc23d3edf
  .long 0x2aa588e3, 0x479d9e9, 0x58b5628b, 0x9bcbc537, 0x2eab4f31, 0x8c33cc13, 0x14d3197, 0xcee2434d
  .long 0xef4200f2, 0x1fc09bfa, 0xf46bb0d8, 0xafa97b73, 0xb4baa3c1, 0xe209e8d4, 0xfbda75fd, 0x153ca9e3
  .long 0x74dc0b06, 0x699711b0, 0x43a8ae67, 0x9547c358, 0x6ade3acf, 0xb9ea263f, 0xe7d2a15c, 0x25a6e621
  .long 0x4fdea101, 0xd04d2a9, 0xe5076017, 0xa0f2177c, 0xe0a219be, 0x2bdb2637, 0x3657ba90, 0x31113a5c
  .long 0x335fb25f, 0xd71aea88, 0x7e1542d8, 0x7e1fb138, 0xd8543b1b, 0xe2b581e, 0x3a6e2fce, 0x8e97f5cb
  .long 0xa076b81b, 0x319dc6b4, 0x40cab828, 0x4290786, 0x2ca523b4, 0x5dfd7783, 0x3f2f14bb, 0x70e7c7a4
  .long 0xbb8e0e12, 0xcbf9affa, 0x90e925, 0x91a8b411, 0x82c27580, 0xba95f35b, 0x8ce26da8, 0xce17f619
  .long 0x9a2d4c89, 0x95d61196, 0x10815d84, 0x29b560a6, 0xccb83e6e, 0x8c01e200, 0x258340b4, 0xa294a44a
  .long 0x69e44e48, 0x1197c6a1, 0xc8cb1cfe, 0xf6e58b65, 0xa821a37e, 0x1b52cd82, 0x3b27d52b, 0x2bd81b01
  .long 0x8c17d307, 0x11d39a6a, 0x96b1cecf, 0xc18794dc, 0xf1dd4845, 0xca6fdd37, 0xc55a3814, 0x35aeb198
  .long 0x5ecb496, 0xe25f1783, 0x66ee1792, 0xc80161bc, 0xf3aa8fe6, 0xa6d09c7f, 0x22436d8e, 0x49dc65fc
  .long 0x9557ff41, 0xa7c11991, 0x96cfb632, 0x9733eb74, 0xc8531b2c, 0xa8654619, 0xd43b7b44, 0x610ae3df
  .long 0x321e9da7, 0x7a13f46a, 0x432e0b7, 0xb7c25db4, 0xd504e1fd, 0xc785bcc7, 0x8572c62c, 0x42ebd507
  .long 0x95279238, 0x418a3ad3, 0x918c9593, 0xb3a19250, 0x18f90eda, 0xaa585f48, 0xc1fa409d, 0x2a193804
  .long 0x5d8806e8, 0xce0666d9, 0x953b9d73, 0x613d8089, 0xc6d17c09, 0xe0162591, 0x4e0f3c76, 0x5c83dc2c
  .long 0x316ca6d1, 0xb63a151b, 0x5a483580, 0xd0f78ccc, 0xfd0dd976, 0xd05621e7, 0xc94d78b4, 0xebb6c314
  .long 0x316eb839, 0x952693be, 0x5b13bd90, 0x5f7c28dd, 0x1744daf4, 0x844cb87d, 0x13d6bb2a, 0xb02ff218
  .long 0xbca0ca9c, 0xae1cb439, 0x27f03551, 0x194f36ac, 0x2eaa0150, 0x2a5029b3, 0x6f4cba34, 0x3acd5c2e
  .long 0xa5c54ed, 0xdd0c4cd7, 0xc4bbed8b, 0xa7d4250a, 0xf8419dac, 0x81e6879b, 0xf16822ca, 0x785b8732
  .long 0xea787a5b, 0xf4a53064, 0xbecd1ff7, 0x169e9a03, 0xe43677b0, 0xb1411aca, 0x3d368f5b, 0x38a35f40
  .long 0x8d2a5367, 0x764a947a, 0x3b5cf908, 0xe2a0bf8f, 0x2ef93f43, 0x24346d70, 0xb5bbdeca, 0xe76c07cd
  .long 0xf6887295, 0xa7df5adb, 0xdefb89d3, 0xca78a90d, 0xb732bea1, 0x1eb6b42a, 0x8edea340, 0xaa63f5f3
  .long 0x7e2ee8df, 0xd6aa5beb, 0x41ca810f, 0xb26b66a3, 0x2fd6daa7, 0x8338fe08, 0xc10a0d4f, 0x4c2af0f
  .long 0x4691fe1a, 0x6b56056f, 0xd2641265, 0xdc40ddad, 0xd13406cd, 0xbcce7582, 0xabcda2ec, 0xe487e5b5
  .long 0xcb8ca22a, 0x98dabd0c, 0xbf30f91a, 0x7ee80952, 0x987c5f81, 0x28aa970, 0xfca4f42a, 0x9db93eb5
  .long 0xd9af1de3, 0x6a9aa7b7, 0xa5f6eaa7, 0x5033a234, 0xd95c5959, 0x650f174d, 0x3187e843, 0x86686c19
  .long 0xa6276221, 0x40bab4a3, 0x51c21cc, 0xd4a25520, 0x1f8ca414, 0x61eeac04, 0x910300f7, 0xc0257092
  .long 0x19156844, 0xd4775b2d, 0xedcae8b, 0x259b95b5, 0x5b3b097d, 0xafdb9a3b, 0xf1db4383, 0x76f2ba23
  .long 0x54b2ab84, 0x6e37c4a2, 0x731cea49, 0x13d9327b, 0x9de0ccd1, 0x83179005, 0x45734fb6, 0x3e7f549b
  .long 0x46da4e7c, 0x885f6700, 0x134940b9, 0x5b9cddf, 0x2f83baee, 0x165670cd, 0xf5b074b3, 0xf9904bf1
  .long 0x4d1ec4cb, 0xe0784152, 0xcb2616e3, 0x4009dbfe, 0x7a4dd0a0, 0x66de1516, 0x7af3f392, 0x944479ce
  .long 0xcdfd6ad1, 0x64488b54, 0x4b7d901e, 0x5549144e, 0x59eec06d, 0xf46bd371, 0x323cd78a, 0x219fdb1b
  .long 0x3e02cb70, 0xdd51a995, 0xbbf49c4c, 0x950a707d, 0xcc0f867c, 0x47608a, 0x66e44feb, 0x4dd60b2b
  .long 0x68, 0x181, 0x34, 0x16f, 0x1c6, 0x1c9, 0x9d, 0xfc
  .long 0x1f3, 0x1c5, 0x1fe, 0x11f, 0x1ec, 0xa6, 0x27, 0xdf
  .long 0x123, 0x48, 0x15, 0x16a, 0xfc, 0x65, 0x1cb, 0x14c
  .long 0x1a1, 0x9f, 0x176, 0x51, 0x126, 0x194, 0x54, 0x1a6
  .long 0x8db4fb75, 0x4e778f9, 0x8e17faa3, 0x2792e0fc, 0x7c28b7b2, 0x3b2fa4ad, 0x56b9c9de, 0x8b76b622
  .long 0xebc9830e, 0xc5f90f5f, 0xc862d304, 0x54e94b7d, 0x906d3e7a, 0xf2df3ee8, 0xe33b0dee, 0xe2553845
  .long 0xb4e45d80, 0x1b5efc1e, 0xd3285b16, 0x7f4f0555, 0x6eaef795, 0xc633ac4f, 0x89c2789f, 0x1eb5772f
  .long 0x2374f3a5, 0xe0d1a0df, 0x99c1553d, 0x33f9592, 0x1d58a7f, 0x22b2fe00, 0x363f9450, 0xd1b8398d
  .long 0x1176c445, 0xcfeb8ad0, 0xca8abeb2, 0x7b14f399, 0x741c4186, 0x274049c5, 0x7d4539bd, 0x37a79e05
  .long 0x62bb24d3, 0x907df1ab, 0xda061a2e, 0x3ca0ecdc, 0xbebe6d89, 0xb7400949, 0xb56dce9e, 0x42062368
  .long 0x6a477a3b, 0x3941e044, 0x12668395, 0x327d59fb, 0xb3c8c068, 0xa86ba678, 0x275b8ac8, 0x83a7187d
  .long 0xe9d24f5e, 0xab86cdd4, 0xadd975f5, 0xce70873c, 0xd9b4140e, 0xd77d4428, 0xfa39b8d9, 0x175fbe02
  .long 0xa09b8ba3, 0x225bafd1, 0x8c6e6d3c, 0x12be71aa, 0xcf4f1a2, 0xf627e241, 0xbfc57a23, 0xb5543328
  .long 0x725d8f71, 0xd9dc3bc3, 0xf5303c1d, 0x101d1990, 0xfce6477d, 0xebace40b, 0x8a093d70, 0x89ef373e
  .long 0xb2638b7, 0x3c03ed96, 0xdcc2b225, 0xb207760a, 0xfc76fb8d, 0xec36130e, 0x1d1489a0, 0x1cae0c1f
  .long 0xb14fe283, 0x364f9664, 0x5a6a0ba6, 0x465f2a38, 0xe4723990, 0x4eefa659, 0x4ad135bf, 0x16a77dcc
  .long 0x7f7557a8, 0xb587c465, 0x1b455e4, 0xb9e0e702, 0xf1afecba, 0xc734a75b, 0x6dffedbc, 0x81c30298
  .long 0x771320e8, 0x4882ad0d, 0x1017e063, 0x1253f0ee, 0xd31444d3, 0xcfe7325, 0x9064af01, 0x3a470553
  .long 0xad93ecee, 0xd2996654, 0xafdbf967, 0x46886cf5, 0x76f4c1b3, 0x337d2361, 0x39415c60, 0xb560ce40
  .long 0x2b77a8a8, 0x2949765c, 0x1f16803b, 0x5ab2b3d8, 0x373a9dc0, 0xeadee4aa, 0x227eeb52, 0xcb1d8417
  .long 0x2233ea3, 0xa0f47cec, 0x61f85b35, 0x954bd29f, 0x207b20d5, 0xc3bcf6, 0x53e51bb5, 0x4d7e593b
  .long 0x45c53c86, 0x206433c3, 0x120d9a35, 0x321f56c1, 0x53f8d685, 0x9d715378, 0x70968fb7, 0xd7dda05b
  .long 0xcaeda911, 0x3dc04f99, 0x957ac5ea, 0x28d1e8b9, 0x8f0fa695, 0x44ca7c47, 0xc78a282, 0x30b21417
  .long 0x9b193bcc, 0x377037bf, 0x5cdc808d, 0x8925a0ee, 0x9a2860ba, 0x18dd65f5, 0x89120862, 0x8b2dfdd
  .long 0xf1b7ba87, 0x12eed6f3, 0x5e114b49, 0x6260789a, 0x4db0d951, 0xa62750b2, 0x53edefc9, 0x591a8252
  .long 0xe82ff059, 0xf3de2414, 0x7689b8c9, 0xf2870241, 0x2ef2bd85, 0xdb72ef2a, 0x9625d953, 0xd54b2698
  .long 0x91b6fdf7, 0x38fd967, 0x9eebe92d, 0xa715ba36, 0x3c879e30, 0x1d7a859e, 0xb677ff12, 0xdb5412d9
  .long 0xd2f59d95, 0x330d1574, 0x948a4941, 0x134e940c, 0x6d93dcb7, 0xf6cc0b5, 0x9c614687, 0x3ff74611
  .long 0xd55c7dbe, 0x54e87f4f, 0x8622e4cf, 0x63bc40ed, 0x141c0f0b, 0x95fdfd1e, 0xdaef414c, 0x3a4a55ec
  .long 0x3d164d2d, 0xcc3e3f4c, 0x9d11320c, 0x69a9d57, 0xd39464a1, 0x77f7f13d, 0xe43069e6, 0x4038cc1f
  .long 0x2e3cf489, 0x24012a35, 0x602c354a, 0xcc9b52, 0x5e6b374b, 0x1012a81f, 0x12876e2e, 0xe1599e52
  .long 0x7234f8a, 0x7b9e815a, 0x651df02, 0xe05d6165, 0xc3ffd393, 0xf9bf19f5, 0x2b1fbe26, 0xf98beab3
  .long 0x5f7b9680, 0x57c4b0a4, 0xc907a55c, 0x20ed0ca1, 0x50a02482, 0x452f1f5, 0x27065595, 0x2980fbcb
  .long 0x3d4e36a, 0x484083c6, 0x80638ee3, 0x54514bb, 0x322c9113, 0x2fcbd088, 0x1e885d42, 0xcf5e957b
  .long 0x28dd5a2b, 0xb0fad441, 0x11b4ef9, 0x1ee86f82, 0xb3d8d444, 0xa1b6b35e, 0xe66eb6d8, 0x3324e132
  .long 0xe751dc4, 0xba3114d6, 0x9f464a4f, 0x6175274c, 0x12a3d200, 0x96871433, 0x8e87289b, 0xa01d034
  .long 0xacde548, 0x41313ed0, 0x400b0e71, 0x66d20285, 0xefec9ab, 0x4a56d39f, 0x8ead52f3, 0x282763f2
  .long 0x92d2d3cd, 0xa4eb0cba, 0xf5070490, 0x8341bdf6, 0xceccfc38, 0xa59e793d, 0x461de81, 0x900b7f58
  .long 0xab787b7e, 0x4c4681c4, 0x5ceaf40a, 0x33dc9561, 0x75420da, 0xf6109234, 0x6d4e4151, 0xed229b66
  .long 0x46602e01, 0xd60d7a6f, 0x4b64a6b7, 0xba07eaf, 0x13b91436, 0xd51bc63c, 0x6985c734, 0x97e8e889
  .long 0x555f7c5c, 0xf2f72dfd, 0x98a1a12c, 0xa2e78c5f, 0xa8adc84b, 0xa706a9cb, 0x3058291d, 0xda39c1af
  .long 0x4e40614, 0x64faf18a, 0x19662204, 0xbcd522ff, 0x148e0cd9, 0x47f80f2f, 0x465756e9, 0x209292af
  .long 0x2136444d, 0xce4d7929, 0x446d6198, 0x50297dd5, 0x3294df29, 0xbb457454, 0xfe1aafd7, 0x62a22a99
  .long 0xe7a8f427, 0x7bcbdf86, 0x96be3066, 0xa6907ff3, 0x723cb523, 0xe4484751, 0xb0f2f6f4, 0x532ae7f3
  .long 0x612b970d, 0x3a768e9e, 0xd7cf1e70, 0xb38929df, 0x3a3e131e, 0xccbd66c, 0xa72a00c1, 0x6f7877e7
  .long 0x97de0d8e, 0x72ba4cc2, 0xf74833d7, 0x289394e1, 0x1c9caaf8, 0x55d098e2, 0xf2bf1b, 0x4e65cd23
  .long 0x27ee3cc, 0x8d30731b, 0xe5515df9, 0xe1fd6b24, 0x8913039a, 0xe17b96b9, 0x6879ff2c, 0x7a1d0166
  .long 0xe1564341, 0xc5320a25, 0x64eec20, 0x339666a, 0xd4eb09d9, 0xe5131c2a, 0x9857b0a3, 0x2c4a11c0
  .long 0xa3fcf73f, 0xf1207a3f, 0xe0b04d99, 0x9a017c5f, 0x2fe67498, 0xf4cb7735, 0x1c8a46c7, 0x5af982c1
  .long 0xe1061ed6, 0xd7f0c344, 0x328bbbb, 0x2b4b7e37, 0xf010d63a, 0x70100fcd, 0xc7402e19, 0xdc980e47
  .long 0x8e68d828, 0x9ffa0c62, 0xf06848b7, 0x61e7b21b, 0x62c13050, 0xd6a81275, 0xb5e0e667, 0xf6937370
  .long 0xdf24675d, 0x46b86eba, 0xa11264fc, 0xf2f7bc57, 0x6913b995, 0x385d62eb, 0xebffb7a, 0x3c02b3a6
  .long 0x76fe7a38, 0x31ed7a89, 0x925325b2, 0x46f78659, 0x1ac46148, 0x9e6fc7c0, 0x2123eb9a, 0xcee4d035
  .long 0x2e4a994d, 0xacef9cc0, 0xf071fa54, 0x7f93010f, 0x1d2c5900, 0xec56db75, 0x21efd441, 0xbd5003e5
  .long 0xe3e19c44, 0x4b36dcf, 0x808e1a0b, 0x305e1db1, 0xaf3013aa, 0x778aee1e, 0x6e6e7e8a, 0x908bdaf1
  .long 0x32114957, 0xed04a948, 0x74992294, 0xfab125c0, 0x2dec8f87, 0xaffc387a, 0x3d414e99, 0x3bfdb34f
  .long 0xfa6e8db4, 0x213ab34, 0xe5893362, 0xd23e54f9, 0x84e6543c, 0xc165d6ee, 0x97d61e40, 0xe2079f2f
  .long 0xba8ab91a, 0x33b0935e, 0x337f6f75, 0x57c32fdf, 0x74093dd5, 0x462084fa, 0x33a780f6, 0xe3f29fe4
  .long 0xf78f065b, 0xd7ad95f9, 0xb20531a4, 0xce396512, 0xa8331e3f, 0xa19b054, 0x910cef13, 0x4b576f8e
  .long 0x6f556a62, 0xc84ac60, 0x12ecfcd7, 0xaf9d66df, 0x80a94f3, 0x66e56df8, 0x92924472, 0x43c0bce
  .long 0x213e877e, 0xe3fe9174, 0xc7a2995, 0x67cdc6df, 0x561a9365, 0x27ead529, 0x5959290e, 0xdbac32cc
  .long 0x9c20fbe5, 0x879b5b72, 0xab9c75b7, 0x469a91c1, 0x10e9e97c, 0x7aadbc62, 0xdd9ad524, 0x50aa46f5
  .long 0x843a7774, 0xd5f0a67, 0xa06a5749, 0xc0d63a03, 0x38d8dd5e, 0x8eda9446, 0x8d25d993, 0x72a8edb8
  .long 0x36fe83b8, 0x14be33ff, 0xf8ff9343, 0xf45288b0, 0xbec86112, 0xd66d22c5, 0xf8a8aec4, 0x2bcbce6c
  .long 0x2280ec30, 0x91d1ace0, 0xc5c8f5c8, 0x42014271, 0x944cf0c, 0xb2ffa3d4, 0xc95b0e14, 0x2535623e
  .long 0xb1afb866, 0xddd276db, 0xc7177a93, 0x195123b1, 0xec6031bc, 0x3a508bc1, 0x62037750, 0xa5f5a36f
  .long 0xf54b73f2, 0xdd77165e, 0x7581f900, 0xd70b1eaa, 0x99562779, 0x827b724c, 0x44771643, 0x1b222455
  .long 0x6bb03fde, 0xe5050388, 0xc00562eb, 0x6f7d2d9f, 0x7be98752, 0xa1651869, 0xadaf52c9, 0x4ed9b3aa
  .long 0x17c, 0x189, 0x1e7, 0xc2, 0xcb, 0x1fb, 0x55, 0x101
  .long 0xdf, 0x6d, 0x165, 0xce, 0x1fa, 0x48, 0x1bc, 0x1a7
  .long 0x15e, 0x1b5, 0x76, 0x8d, 0x127, 0x4d, 0xa4, 0x1e6
  .long 0x90, 0x155, 0x158, 0x57, 0x181, 0x4d, 0xb9, 0xf6
  .long 0xf448be43, 0xb2d6cc3d, 0xc5f9dcb2, 0xae8c18c3, 0xb3e67b84, 0x2d029877, 0x4451b6e5, 0xda8d9678
  .long 0x23555453, 0x74c1162f, 0xe4d55f83, 0xd01c2d76, 0x46ce5038, 0x49142018, 0x4bde1e88, 0xd4d747f3
  .long 0x2d7c3bce, 0x1ee66175, 0xf0d280bc, 0xf3960cc, 0x2211cae, 0x5d7f969b, 0x9c0f15f, 0xcc8dd438
  .long 0xc00a3ec3, 0x14c7faae, 0x81a53d46, 0x3b52087, 0xdfec809f, 0xa2a882d5, 0x6d151e35, 0x8748b69c
  .long 0x24ef7afc, 0xa630fda3, 0x1dc97f1b, 0x3d7e8fe2, 0x10b7b228, 0xe78b92c7, 0x2e9f2abc, 0xeae07759
  .long 0xc2723540, 0xec0d314f, 0xe427e7ec, 0x5b42962e, 0x9c33f0af, 0x2815e322, 0x2b08b30d, 0x1e842934
  .long 0x74b23fdd, 0x3ee772e8, 0x5c21c4db, 0xc58b1108, 0x3a168374, 0xa6e74b5e, 0xc99dc67f, 0xd5ba1d11
  .long 0xe39b7dd4, 0xb57c8709, 0x54ed903e, 0x1ebd9135, 0x272dd20d, 0x65946284, 0x23cec940, 0x28a2fe9
  .long 0x3b81fdf6, 0x38f6b8d9, 0x7dfdeef0, 0x51beb52, 0x3b56c8ec, 0xe22d4f, 0xe05342c7, 0x22ee7c3a
  .long 0xbe1be081, 0xf31cd7fd, 0x1b19ccba, 0xd7eb420c, 0xac35666b, 0x58bb71d0, 0x8649c8b6, 0x80bee6e3
  .long 0xa5c88bc5, 0x7723acb, 0xbac04f3f, 0x3d44a2d4, 0x869ba7d7, 0x8cc9cb16, 0x37959d68, 0x35c80670
  .long 0xcdd4fa97, 0x6b72c9b0, 0xa3439a24, 0x3ad12b20, 0x6bf60e1e, 0xca9cfd84, 0xbddc04c2, 0xa483b1d9
  .long 0xfb0e2acf, 0xf914592e, 0x36bf3a63, 0x3c0c304c, 0x6c54514, 0xa0b60085, 0x76f59c12, 0x33889829
  .long 0xa82c5a22, 0x4f25a782, 0x4dafcc8d, 0x748ecb63, 0x60196e24, 0x552438fc, 0x8ce996ed, 0x82dcb820
  .long 0x25bf1c28, 0xc9a67568, 0xbf0f45ab, 0xd69c5cd4, 0xf3902d48, 0x761a1bf0, 0x39b19c1, 0x330aee29
  .long 0x4542b008, 0xb03bc07b, 0xc4eaba25, 0x86f23cae, 0x6ed158b4, 0xce10b6d6, 0x7f9e119f, 0xdd22fbe0
  .long 0x387e95f, 0xbb86ca7a, 0x1cb7d06, 0x6b723e0b, 0x84bb3439, 0x281be53a, 0xc17d2043, 0x204cc3f4
  .long 0xbf606161, 0x2a774acc, 0x908ecc9f, 0x24b0d2fb, 0x5e6b054e, 0x5c83662, 0xdfef000b, 0xd0c37464
  .long 0x2d3e988e, 0x1421699b, 0x791146cc, 0xc85e592a, 0xc769ebae, 0xbfdefad5, 0x71f38b29, 0xfecb5610
  .long 0x51de44c1, 0x9e564afb, 0x1d0d5a41, 0x128ee104, 0x761d7908, 0xac20e1d2, 0xf541f78b, 0x8c9f3461
  .long 0x5d3174cf, 0xb80d238a, 0x4d50e20a, 0x298b3e62, 0x5afda380, 0x3c4783ef, 0x6ab603a4, 0x32f6036f
  .long 0xb8aa612c, 0xd2911085, 0xacdc5dfb, 0x1a94552c, 0x71c81ef9, 0x47d2ab62, 0xf757bb36, 0x96fc364c
  .long 0xd654d1f, 0x30822caa, 0xe2bc52f3, 0xe0d85914, 0xb691b3c9, 0xc27e29e8, 0x3d960c0b, 0x2ec2dbee
  .long 0x75d48f4f, 0x8209cda1, 0x1d7ebbad, 0x88ebcfe2, 0xa6d4787a, 0x8411bf99, 0xae250872, 0xf3711bd3
  .long 0xf1eef34, 0x77b5c627, 0xd9ea940d, 0x4a08cc13, 0xa68d4e7e, 0x852bc0fd, 0x62599e62, 0xedeb7dab
  .long 0xae2415c4, 0xd333c3e7, 0x3a767939, 0xce8df1be, 0x4474ea4d, 0x68396e7, 0xa189f7af, 0xe6839853
  .long 0xf7f1fac, 0xee2ff710, 0x81b91ce3, 0x9abecf52, 0x6234eb56, 0x3528bb48, 0xd0576d25, 0xb1c0b225
  .long 0x256780fe, 0xeb50eba1, 0xbfc93821, 0xc51afa44, 0x528221d2, 0x723edfa4, 0x4d6530a5, 0x23b5177b
  .long 0xca272bbd, 0x2a1a0d4e, 0xe90f244f, 0x222d588a, 0xd7cb49c0, 0x28170ea9, 0x42bbfd6f, 0x16c72dda
  .long 0x46c47f83, 0xb064bf24, 0x2658c045, 0xe30284f2, 0xce444134, 0x4936e204, 0x25c91cb0, 0xef766e31
  .long 0xaf8f6fbd, 0x585b6488, 0x621d03, 0xdf0997c6, 0xb58efccb, 0xe1050b96, 0x26ddc284, 0xaef021b2
  .long 0xc819c1df, 0xf429fb15, 0x4838a434, 0xf315a6dd, 0x8377c997, 0x7865e6f9, 0x5952ed7d, 0x49e7f9cd
  .long 0xa8ca66ff, 0xb7f7c1ab, 0xf873ed03, 0x8aa14f22, 0x8b4b64ef, 0xfc0bd009, 0x42a2bdca, 0xdd72abd9
  .long 0x7b8ca36e, 0x8b78244, 0x2ae9bcf4, 0x7865f6b1, 0xcab2f4c3, 0x992ee3f9, 0x823b1121, 0xb25082b1
  .long 0x5d201ca6, 0x1eb2e38a, 0xe976f51f, 0x9d847b9c, 0x71a7af88, 0x9879e4d8, 0xbc24057e, 0x4894c819
  .long 0x212c62f2, 0x58264816, 0x6b5a9e52, 0xb9ef1fc5, 0xdecf5ce4, 0xbc4fb908, 0xc8d8f6cd, 0x1eaaff39
  .long 0x99e3ee3a, 0xbe77839e, 0xd948783a, 0xc4e5446c, 0xd9a7ad48, 0xcb83e9e2, 0x8c03d4ca, 0x7258f6ab
  .long 0x18f6b291, 0x64de4423, 0xa3ba33f3, 0xb7212277, 0xec4aa7f3, 0x149cf21, 0x290fc99b, 0x5f7265e7
  .long 0xfe399ff2, 0x18d1120a, 0x31b6af3e, 0x9f1f462c, 0xf33e54e9, 0xd7a101cf, 0x65e30c4d, 0xe8521c1d
  .long 0x7b0a001, 0x6aae9779, 0x44e6ea2, 0xc8312903, 0x34eb29c4, 0xe41fdde8, 0xbb8fd738, 0x3f564075
  .long 0xd10aefa9, 0xa2b438e6, 0x2a9c61ae, 0xe859356d, 0xef7d1f5b, 0xe7178ffb, 0xdc7506b3, 0x71304fe1
  .long 0x3ae3c11d, 0xe830a062, 0x999a4af4, 0xc2c1a18, 0x68a61f94, 0x530d35a5, 0x2b8a15ad, 0x76d5f735
  .long 0xd0d47eeb, 0xa9d5a938, 0xdaf20b1f, 0xe7ce0bd0, 0x2e7d58d3, 0x7dffa18, 0xfdefc56d, 0x84e2800a
  .long 0x8b53d72e, 0x7c191e41, 0xec447a8e, 0x1a7512f6, 0x6ebf9d26, 0xfe1241c1, 0x3821e1ad, 0xb2cc08f7
  .long 0x1ded055, 0x7e886fa6, 0x61867619, 0x96f34245, 0x73107018, 0x258470d6, 0xa30c869a, 0x1c9d154
  .long 0x13920176, 0x1cad6d5, 0xbc7e0a70, 0x8d262cd4, 0x2ff3ec69, 0x8b139471, 0x413fe651, 0xe812cbbb
  .long 0xd4f8f4c0, 0x95a81d9e, 0x8c360cc0, 0xfdb4d836, 0xcb686afe, 0x29520bcb, 0xc21983a9, 0xcae1c2ce
  .long 0x41553406, 0xaff12a45, 0xb68b330f, 0x938373e7, 0xe558a7db, 0x3548db57, 0x5994f431, 0xb6798ca6
  .long 0x79e6faed, 0x1e54b03d, 0x495ce953, 0xb13fbe63, 0x4f863ebe, 0xc485e47a, 0xd3471797, 0x242e9c12
  .long 0x670cdd66, 0x784bd99e, 0xa015334c, 0xad8c1110, 0xb94a8129, 0x16007f20, 0xef095eca, 0xf0549f0b
  .long 0x9c5b6942, 0x49aae683, 0xafc671bf, 0xeffef935, 0x96aac1e6, 0x912a9da4, 0x90c3193, 0x47a8bb1a
  .long 0x34e015a1, 0xb406bff9, 0x8f9165a0, 0x42ea9013, 0xab370708, 0xf3b5fa0c, 0xe9b0cb3, 0xe3d0631e
  .long 0x36ddf970, 0x54959a22, 0x9abeca72, 0x6d16a13, 0x10839c2d, 0xb723786d, 0x375865b3, 0x867c4cfb
  .long 0xc3271584, 0x90569836, 0xbdc841f5, 0x6d216086, 0x63378d45, 0x73a16e60, 0xbc37661c, 0x71b35d41
  .long 0xf312bd1b, 0x8784cabb, 0xb674cdd5, 0x5368e246, 0x5b339bf4, 0x7e2c425c, 0x6cf176f, 0x338821ae
  .long 0x7f6c8e12, 0x16af3d60, 0xebbe9827, 0xeb99c7bf, 0xc1c8c26a, 0x14895ce8, 0x24eab23, 0xe1a0ca82
  .long 0xb8fd3714, 0x6a873e08, 0x9608f790, 0xd755636b, 0x28fcde36, 0xfd000483, 0x59f18c17, 0x427e6931
  .long 0x9d5bb612, 0x3ac249a7, 0x5484592d, 0x5e66d31e, 0x73ff3057, 0x435a1973, 0xbbc284d, 0x2bdf1c8a
  .long 0x5c5be929, 0x40236a9d, 0xa883c8b6, 0xd49eb45e, 0x8fc7a87a, 0xca20916, 0xb0c5d4be, 0x66322eec
  .long 0x49c8fd90, 0xe20b623c, 0x3a9e890d, 0x138d8ff7, 0x7bbfc594, 0xf321bb81, 0x468c8345, 0x79d49d17
  .long 0xf0a55708, 0xdbed6787, 0x20033472, 0x4e51187b, 0x1429452c, 0xdf4c495c, 0x1560c2bc, 0xb743743c
  .long 0x1f27c407, 0xa08622bf, 0x549e5895, 0xf2b4c569, 0x752a1f28, 0xc1284878, 0x7fe30e6, 0x7c6833cb
  .long 0x9b38ad57, 0x58a5441f, 0x32c69589, 0xae73319b, 0x6f960cc3, 0xcf0c4cb0, 0xd2cf6932, 0x88bf0e0b
  .long 0x7357df42, 0xc5c44d4d, 0x677a6714, 0x48ee152e, 0x9ac73ed2, 0xef2f0447, 0x1f59557b, 0x97d2b6eb
  .long 0xe1, 0x183, 0x43, 0x18c, 0xf9, 0x114, 0x88, 0x1e4
  .long 0x1d0, 0x149, 0x1ee, 0x102, 0x98, 0x172, 0x155, 0x168
  .long 0x1f0, 0x1d5, 0xc7, 0x1d8, 0x12e, 0x148, 0xf7, 0x1e3
  .long 0x71, 0x57, 0x18, 0x164, 0x19f, 0x126, 0x9f, 0x1a
  .long 0x675e2cff, 0xf58f917f, 0xb1921e6e, 0x82ca0e05, 0x5eb4d003, 0xe55c9e5d, 0xb3c01105, 0xf3b82f1
  .long 0xd5a601b, 0xfc1bad31, 0x303cc422, 0xcd6dc94c, 0x2dedab9f, 0xbf313ba9, 0x4dabd569, 0x22e1909c
  .long 0x4b23ed85, 0x79a019a2, 0xd902a0be, 0x44bc3a11, 0xd79d7074, 0x7932e506, 0x3bb21620, 0x1294aab7
  .long 0x30eb855a, 0x71238c19, 0xa1e3fc91, 0xe37b5643, 0x18a17504, 0x929e5e20, 0x894105be, 0x7fed4d0e
  .long 0x1dcd1d02, 0x8eb7c4e1, 0xa4c2b0f6, 0x189cf0f8, 0x235fcdaf, 0x9b89ea6b, 0x71437ddc, 0x61194d75
  .long 0x18161711, 0xb5d89299, 0x8422fdcc, 0xb72e9aa0, 0xb9c58a2a, 0x229b25c1, 0xd1a8c836, 0xaa7f5b23
  .long 0xecb2dcfd, 0xee77d6c, 0x65d676fe, 0x5f8789b8, 0x80f209f3, 0x3b431e09, 0xd34eb506, 0x5a3777e9
  .long 0x4b3fd8d4, 0xa9957b3b, 0xf54e89f, 0xf077a4c, 0xbad46acb, 0x6b37420b, 0x77454aed, 0x1d5f59b9
  .long 0x9e4ff568, 0xa9ed00cd, 0x150fce04, 0x171363af, 0xa21d7d5b, 0x5c5761cd, 0x3eba374, 0x27e31d54
  .long 0xcb3b7975, 0xd460eaca, 0x61ff2da, 0xdaa76a05, 0x2ebe36b1, 0x7d15fa0f, 0xdfea1518, 0x1b2963b3
  .long 0xe95a9de9, 0xab7e3504, 0xd92cd610, 0x2b92fd54, 0xfd7e1950, 0xdcced690, 0xa58d5bc1, 0xb853d0f3
  .long 0xd26c2257, 0xca8bc6f2, 0xc2892203, 0x24a78e89, 0x701100a, 0x5d1e1e80, 0x7678cffe, 0x7060942
  .long 0x14c679bc, 0xb5703616, 0x5c073670, 0x997f0721, 0xc836932b, 0x665de792, 0xc4f22865, 0xe5228ff8
  .long 0xe21c7752, 0x46c7fefe, 0xa4b3dda0, 0xac0b13a9, 0xea41a51f, 0x84085c0a, 0xddbff09, 0xce6c765e
  .long 0x9b071cf3, 0xe4ec067f, 0xc11d442c, 0x8370f21f, 0x9add9415, 0x659d6704, 0xbcaedff4, 0x92252a09
  .long 0xe492725d, 0x79a83f71, 0x4f874e1b, 0xd9b59ffc, 0xdeb035f5, 0xcd82d55e, 0x374d2c04, 0xbe00693b
  .long 0x8030b62f, 0x6a09636f, 0x527029e5, 0xff922c7b, 0xe575c360, 0x479d68c9, 0xecee2c81, 0xa3ca1d0
  .long 0xc342907b, 0xd547b531, 0x3f0b3192, 0x41bdaba9, 0x69403e5a, 0xde78b221, 0x8ad34958, 0xf59985da
  .long 0x68088d1b, 0x979da3e2, 0x2ac24c01, 0xdb4da5e5, 0x3719d69a, 0x3feb7103, 0xbd68b117, 0x8b552e56
  .long 0x191d5793, 0x486474a9, 0x4067197e, 0xfae61f8b, 0xe097e2ee, 0x283356f5, 0xc9d14912, 0xf28e26
  .long 0xa8f06a1a, 0xb77384c3, 0xd50d2cde, 0xe00378df, 0x1b24a78e, 0xb9bc610a, 0x331506bc, 0x13237bc1
  .long 0x69590df9, 0x2544b1d2, 0xb79e079f, 0x8da5b6bd, 0xfbc939f8, 0x6e132fa6, 0x6ce14a7b, 0x4d740e52
  .long 0xe16a93c7, 0xf958c4ba, 0xa4941c4d, 0x567b59ad, 0x7166ca7d, 0xf5d36644, 0x217b1f0b, 0xab962c1a
  .long 0x40cdc6a3, 0xad9687e7, 0xdd47054f, 0x3f6dc8f, 0xb0476618, 0xa82dba4a, 0xe32ae11b, 0x6627f34d
  .long 0xa621aa70, 0x6b2fd458, 0x3de4e806, 0x32131865, 0x43e419a, 0x61238583, 0x65b5f081, 0x3c0dd53f
  .long 0x451add38, 0xe91b63fc, 0x33f86b3, 0xe163a97f, 0x907a9f44, 0xefe0ec03, 0x87a02dab, 0xa657ff7
  .long 0xcf615f5c, 0x1bb1fed, 0x59032f3e, 0x75807766, 0x51095b69, 0x4de38d60, 0x3db6fbd1, 0x39a71ed
  .long 0xd0bf5ca, 0xf05bd7c7, 0x9cd91a38, 0xd8803c70, 0x6a2343ef, 0x30bc9ee4, 0x6ff7a999, 0xeaf8d9b9
  .long 0x94a0b4f, 0x6247dd95, 0xdbdedbe7, 0xb6c2e887, 0x573d1efe, 0xc8bd95d1, 0x3b4ce500, 0xef825540
  .long 0xf62a4451, 0x70ebcd61, 0x2169cd23, 0xd39b98c6, 0xc4837e3b, 0x4f74ffa, 0xf538665c, 0x3ed3c208
  .long 0x2af0250e, 0x86096340, 0xec7d1bf5, 0x7560b9a6, 0xa97b7b4b, 0xd7e87c5, 0x9730c1c7, 0x29524e43
  .long 0xa1f08f44, 0x504d53c1, 0x65559b29, 0x500fd38c, 0x5c5958a, 0x993a376a, 0x90750a03, 0xd9bc2060
  .long 0x62f03f59, 0xaaba6c70, 0x51e05f6f, 0xfaf9de88, 0x338a9383, 0x81d9a8f8, 0x690f8b8, 0x98afb5ba
  .long 0x102cac67, 0x20d4a5e3, 0x678e8123, 0xa741a754, 0xf4e5ab9a, 0xb37dd167, 0x92f3ebab, 0x7b969c15
  .long 0x8ba25113, 0x4f77e60e, 0x847cb3da, 0x88ca850, 0xa8baeec4, 0x53c9d0c4, 0x155ad7ff, 0xf09d0d42
  .long 0x1f28f1a5, 0x3e61b22a, 0x4f6994b5, 0xd0d375a3, 0x2af5d855, 0x350e5496, 0xf0b982ff, 0x49a8b9e6
  .long 0x96c35bc5, 0x717c87b6, 0xe4dc6526, 0xa7abd9b7, 0xba7452ab, 0x92ed80a2, 0x79735d60, 0x1d4bc7f2
  .long 0xd1129876, 0x829925b5, 0x491d73d8, 0x90e45bbf, 0xf3142053, 0xece1da7f, 0xe2bacaa8, 0x22ffa887
  .long 0x5a8d2b5c, 0x31f2dcec, 0x78636cee, 0xc7a13f48, 0x4067eed7, 0x19103a22, 0xe6ae91a3, 0x197dbbf0
  .long 0xd973ee84, 0x5580e4a1, 0xb3f32892, 0xf8095c5a, 0xb20921dd, 0xcdb69c94, 0x8d8ce05b, 0xfe5704ca
  .long 0x35df03ad, 0x1acabed1, 0x9bddc30f, 0xd45a329b, 0xe5225f30, 0xf33bab76, 0x57471e72, 0xa6e45cf3
  .long 0xd3889657, 0x5b06a873, 0x3a20a2b1, 0xdd67529c, 0x6626656c, 0xaaa6e2ad, 0x43f9d14a, 0xd107faf5
  .long 0x1c12c44f, 0x66a22e58, 0x70f3150, 0xedfde4, 0xefa4b55b, 0xa234576b, 0x28e30fc4, 0xb69b60ef
  .long 0xefe27862, 0x1724b5c9, 0x1f865ff5, 0x5fb92c23, 0x2684b267, 0x41e99c00, 0x801e8656, 0x70559f9a
  .long 0xd0ec390e, 0x8d7a3917, 0xa7daca5e, 0x4674f753, 0x44072bc2, 0x70df22, 0x1470a666, 0xf165cb07
  .long 0x1d154f77, 0x8c731265, 0x52d12f02, 0x7cc8a379, 0xd816e3f9, 0xe4a110fe, 0x9dddd3e2, 0xbeb9cecb
  .long 0x8e4dd9bd, 0xffbe4f71, 0x32210bf3, 0x2d948456, 0xf6a97146, 0x63d30657, 0xd5e6258c, 0x1b66ce49
  .long 0x24bf6b1b, 0x6f75d9bf, 0xb77c06c1, 0x23754969, 0xa9bdc33, 0xb0aec432, 0x7f12908f, 0x315a7f72
  .long 0xae0ac540, 0x836bb98, 0xb8f9cf25, 0x26baa8eb, 0xe4c5bf25, 0x81fc6293, 0x988f6eca, 0xf583ed12
  .long 0x6e80da25, 0x795b99b4, 0x34f03ac8, 0x7cc622b8, 0x48bd8496, 0x38c3be02, 0xfa76fc1e, 0xf71b02c4
  .long 0x98b0008a, 0x2272f769, 0x975e381c, 0xc1a7ed95, 0x5c145a3b, 0xbe4472b4, 0xe0593050, 0xc52f7a2f
  .long 0x2a65b798, 0x154aa4c6, 0xd77dc216, 0xcee77de9, 0x4a49c59f, 0xe16a0ec8, 0xe5e0e83a, 0x5b7acd29
  .long 0x69424935, 0x2f17b389, 0xc56d7f05, 0x34ddfa17, 0x611c3cd6, 0xf31116ef, 0x27cf525c, 0xf5537398
  .long 0x7cfd933, 0xc7ff6aa2, 0x42353512, 0xa0e8e333, 0xe93df4fc, 0x9c6efa18, 0x2311af3, 0x8f9857b3
  .long 0xd8de2aea, 0x9e124be4, 0x97988577, 0x584e1e05, 0xc5d067b2, 0x8dd1e6a3, 0xcb3c6c8b, 0x6329ba7d
  .long 0x2ea31e86, 0x265c7cd5, 0x1ae2324e, 0x34488896, 0xbe0bd685, 0xf2ef68f1, 0xae18afff, 0xc65fffb1
  .long 0xf2edcc4, 0x619ce441, 0xc7c500bc, 0xdc5cc34a, 0xfdd0bc4c, 0x31153350, 0xefdd8555, 0x623fd2cc
  .long 0x63328f8, 0x789a5080, 0x5021d599, 0xd4016c7e, 0x6e837d24, 0x1e3575d9, 0x69e8b677, 0xee641f71
  .long 0xe9f069b3, 0x714fa8c7, 0x3a830b92, 0xa2135afa, 0xb5abacb8, 0xc2228c97, 0xdd7ec97a, 0xfb0f21e2
  .long 0x9629877b, 0x2bbff1ab, 0x828ce8a2, 0x8267374, 0x81d7ec3, 0x20a80081, 0xccc703ee, 0x284ecf28
  .long 0x2b10542f, 0xfa6e458b, 0x59e4e0e1, 0xdb66689, 0x8a839813, 0xc91686c4, 0x635cc27a, 0x376136f8
  .long 0x2015a9d3, 0x83c509e6, 0x4b751ff2, 0xf048370, 0x355319ea, 0xda361db5, 0x4bf04e3c, 0x53fa277f
  .long 0x12b68d84, 0xd0bd913f, 0x807f9f72, 0x3aa5e272, 0x211d9602, 0xc290d74f, 0xbdbb391f, 0xebc1dbd4
  .long 0xe7370f71, 0x81a424c0, 0x6679ffd0, 0xfc29d2ef, 0x8041ec2a, 0xa3aab73b, 0x4e689a69, 0xfa37f894
  .long 0x141, 0x171, 0x98, 0x14e, 0x54, 0xb, 0x1b5, 0x196
  .long 0x18c, 0x12, 0x127, 0x1ea, 0x1a7, 0x2b, 0x13d, 0x1c8
  .long 0x1ca, 0x4f, 0x10f, 0x3b, 0x12, 0x3b, 0x1ee, 0x18d
  .long 0x16d, 0x10e, 0x9b, 0x132, 0x36, 0xec, 0xa4, 0x10e
  .long 0x725cea7a, 0x6e651557, 0xfb75d65d, 0xf2a3950e, 0xadd33de6, 0xc7d09d7b, 0xb2df4a14, 0x3d80f837
  .long 0x22223ee0, 0x1a8b2b94, 0x796512f6, 0x4d8eb3fb, 0x3442dc91, 0x54b6bfd2, 0xe69c2873, 0xeb7f3055
  .long 0xc2937396, 0x5e6a98fd, 0x4ede96b0, 0xfaf54ec0, 0x5e3bd38f, 0xb00bcd59, 0x66fb8c29, 0xe2586c62
  .long 0x89fb26b3, 0xf1370e52, 0xdda1051b, 0x4a113de3, 0x19eae266, 0x6ae2db41, 0x9e7f6095, 0x43df0dda
  .long 0xbdeabb37, 0x8d16dfd3, 0x8856bdbc, 0xcbb55fc5, 0x41d06d8b, 0x8667d262, 0xd453910d, 0x26efd345
  .long 0xc09d0e0a, 0x9e664745, 0x998a03fb, 0x2e8cb4e3, 0xb430b4a, 0x149b1b4d, 0x316d6008, 0x1e8abc15
  .long 0x9cdbe3af, 0x8afe4f8c, 0x7d59268b, 0xb8eb4f37, 0x19a9905c, 0xd145b61a, 0x2fe7fc12, 0xeb2a2584
  .long 0xad08b9c, 0x1c7f97b8, 0x31ecbcb9, 0xd006cd0, 0x8520eb91, 0xd11a497a, 0x15057e17, 0x7f3aa4c9
  .long 0x9b042547, 0x5ef40a85, 0x4e86d75f, 0x4778a5a3, 0xba219901, 0xae4c1100, 0xfd52d64c, 0x769a14ac
  .long 0x60cae9c8, 0x9f45155a, 0xda65f7f1, 0xcecf0d25, 0x179537d0, 0x346117ae, 0x2e8985ab, 0x9775b202
  .long 0x65eea367, 0x93e33312, 0x198327bc, 0x307870e4, 0x458e6a29, 0x158deb8f, 0x2bd30eb, 0xde14960a
  .long 0x569a7a4f, 0xd4552c7c, 0xf818790e, 0x588b7f64, 0xc7b4bd00, 0x5d60ba69, 0x8491c495, 0xd7771081
  .long 0xe34bdd64, 0xdd386d5b, 0x81f49e8b, 0x3c34b601, 0x3b116b0c, 0xded0cd92, 0xc8ffd573, 0x79f150d3
  .long 0x13de3a97, 0x15270bbe, 0x6e5cd846, 0x2f5c18dd, 0x571c5d7a, 0x9633cb67, 0x8c7fe13a, 0xeea52a76
  .long 0xd2d6708, 0xa60443ae, 0xf7eb34a8, 0x5136f545, 0xce48620a, 0xe460cb9c, 0x72ffd45e, 0x738639c7
  .long 0x5d107247, 0x3fcd2c1f, 0x8730385, 0x181c5e2, 0xf26f7f09, 0x2fad6912, 0x2e8e183b, 0x6952c25d
  .long 0xcbdcede3, 0x32072569, 0xa73142ea, 0x923a6833, 0x8b6a789e, 0xfdad3696, 0x3d31c95b, 0x576f1d23
  .long 0x650632cb, 0xabfc725d, 0x616a870e, 0xa8446764, 0x8ccf609d, 0x4c8b1ae0, 0x9ddfb44f, 0x2cf8b2e8
  .long 0x960f6ec6, 0xc484945b, 0x40c0e1da, 0xbc09908c, 0x6b9920d5, 0x1aa7918b, 0x32332cc2, 0xb8b4bb27
  .long 0x72ff3962, 0xe5b81779, 0xbb3831d9, 0xef8e222d, 0xedefd461, 0x625ef040, 0xdbd96ab, 0x57f09a19
  .long 0xbd28974e, 0xadddff51, 0x53fc094c, 0x65bbbf47, 0x13cbb5b2, 0xb2237691, 0xc5b10393, 0xcbca593e
  .long 0x6c5a4dba, 0x5cf83ff9, 0x3fa26370, 0x88222761, 0xe6e2c809, 0xe30133cc, 0x548cfd1c, 0x58d04722
  .long 0xbcd40f6a, 0xf0151d60, 0xeac0c4b8, 0x67877740, 0xfd43f41c, 0x36818a32, 0x759f5b13, 0xfade932d
  .long 0x625f6194, 0xb0015cf0, 0x25645aed, 0x163def69, 0xcdaddb56, 0xbf2423e4, 0x8921589c, 0x62600a93
  .long 0x212f6ae0, 0xffca9419, 0xe5a0ed01, 0xbb9f12d3, 0xb653feeb, 0xebe44e8f, 0xcee434e7, 0x59892ba1
  .long 0xfa622631, 0x4e73080c, 0x61cec756, 0x17d44a86, 0x59cfc7d4, 0xfe037d96, 0xb9a7f48e, 0x32747031
  .long 0x27a58b14, 0xad7a1dab, 0xe25441e6, 0x968b48e3, 0xb93b5169, 0x3567de2a, 0x4320012a, 0x1258df27
  .long 0x58df2985, 0x4763596, 0xa86cc261, 0x63394282, 0x519b43cf, 0xe472967d, 0x2cf0e973, 0x12311d59
  .long 0xcb46477f, 0x4208256d, 0x8f8c2af, 0x9e8067f2, 0x3e6886df, 0xb87668c9, 0x545b36fa, 0xbd4b743c
  .long 0xf55c21c0, 0xaaefeb20, 0xa0029a19, 0x4f31bfa7, 0x3ae79abd, 0xbc667fa6, 0x71f00638, 0xd65d1175
  .long 0x74067ea, 0x6d7ddea2, 0xb09afd7f, 0xfdf042d5, 0xcfa70c46, 0x8efbe83c, 0xf3bc9263, 0xf180e71e
  .long 0x19ee97c1, 0x352eb18b, 0x6136d9c9, 0xcce772b, 0x1b1f0d5d, 0x50a390dd, 0xdf1c152, 0x4680b9c4
  .long 0xb078836f, 0x2f829bb0, 0x4186deae, 0x3f4d0401, 0x9d682675, 0xe5434d08, 0x557aa6d1, 0x48d30013
  .long 0x7ae3f195, 0xc118f6d8, 0xe46ba7bf, 0xaa077cbe, 0xe472297f, 0x5058adc8, 0xd288de26, 0x1337095f
  .long 0x617ed876, 0x8f1bcf60, 0xb915da3e, 0xd9338320, 0x68c69c31, 0xa4073fdf, 0xed558095, 0x2821aa3d
  .long 0x12442ba8, 0xd447f4b0, 0xbf6a0efd, 0xa5791083, 0x8a7a4a, 0x14f29c9b, 0x56b10703, 0x61591afb
  .long 0x5c36f7b8, 0x29c056ba, 0xda3945a6, 0x32caa046, 0x59a9bceb, 0x24690654, 0xf29a6f41, 0x4d57641b
  .long 0x99a8b1d1, 0x224fd53e, 0x9cab0de7, 0xb59f0c4c, 0x934264e, 0x7150de95, 0xac5af5e2, 0xe9ae44b8
  .long 0xdbb56e3, 0x35a7263b, 0x9eb9d46b, 0x4bb5c3ba, 0x8f6d56af, 0xce34cc71, 0x4d48206d, 0x22423d01
  .long 0xabd67442, 0xd3c4a3a5, 0x5b0f2aef, 0xf3c65b12, 0x86491d99, 0xf37db49b, 0xcfdce5b1, 0xa13d00f9
  .long 0xf53e2acd, 0xed6b00d1, 0xe7728584, 0x184b4415, 0x4e6dff87, 0xc8ef9a1c, 0x4e5c8733, 0x14ae3823
  .long 0x778a7abc, 0xd2163ec1, 0x40e621ee, 0x53023a29, 0xe5b5bfaf, 0x133254a, 0xbf54fee8, 0xba0a86dc
  .long 0x3234459c, 0xcb3fe38d, 0x5017834d, 0x92e05ed1, 0x1943a145, 0xfb980002, 0x487002, 0x5aceed7a
  .long 0x318745dc, 0x2ae03786, 0xda826297, 0x47ecaa5e, 0x7082f9e1, 0x441eab9b, 0xa6e77cf0, 0xad1eb1b7
  .long 0x9043732c, 0x4536345f, 0x8090ab1, 0x227a388a, 0xc64cc9be, 0x55d39cca, 0xc9f45baa, 0xdc3eb703
  .long 0xd506983a, 0x2968af3f, 0x8123eb1a, 0x59b1efe1, 0xe602daad, 0xa57b1160, 0x544bc112, 0xd838cb6f
  .long 0x48f852e5, 0x6b0b4ce9, 0xe8780e73, 0x5f01b95d, 0x7c77327c, 0xcc792049, 0x872e14b0, 0x7447e303
  .long 0xf62b659c, 0x6b0cf509, 0xe8ffd12e, 0x8d1374d7, 0x1dd81c69, 0x328d853c, 0x220242fd, 0xad8e2704
  .long 0x4cf96b66, 0xe004192d, 0x666cca22, 0xc0210c67, 0xa2171944, 0xcd54bab8, 0x2f2b03d3, 0xd94cf366
  .long 0x84da06fd, 0xfff378b, 0xd3dc3f54, 0x62b06d2, 0xe436528c, 0xe411349e, 0x5081f93e, 0xabde2e23
  .long 0x97e31cd4, 0x77605960, 0xeb876fb5, 0x470524e4, 0x340518cf, 0x817f7d69, 0x31009a65, 0x230b4505
  .long 0xb3efa3fb, 0xa1444f9d, 0x6dcca122, 0xde01a2b0, 0x9afeb115, 0x8ddc5e38, 0x7494d4d2, 0x147d11a2
  .long 0xa174346b, 0x34d1c6c5, 0x90d715d0, 0x6e8de65f, 0xc84cf578, 0xf1b24b68, 0x7ee3046c, 0x483f9be2
  .long 0xa46d4207, 0x3637f048, 0xd566ce4e, 0xe5b323ac, 0xd127f2a4, 0xe5559084, 0x453780b2, 0xe74712b9
  .long 0xab8db28a, 0xba4ce03b, 0xfc0f8c73, 0xaafb5ea5, 0xf34754d5, 0x772e2fde, 0x756919aa, 0x7cb33587
  .long 0x18f59f4a, 0x9b279b22, 0x67a8e311, 0x744845ca, 0x198ba45d, 0x9b426c16, 0x897b8a2e, 0x5dbf530d
  .long 0x5ed2700c, 0x7da2a857, 0x8240493b, 0xf629f4bd, 0xf4f1bcb5, 0x74e05eb8, 0x3ad20023, 0x859f8139
  .long 0xbcb4fa21, 0x4a7edc66, 0xd1de9e51, 0xd27ecee, 0xbdb78964, 0xddf712cf, 0x382888ee, 0xd7d0565
  .long 0x7c293f7e, 0xf9a3b4c7, 0x7e163631, 0xdd4a5397, 0xa07dd61a, 0x30a2f9, 0xaa192f5b, 0x87e5c330
  .long 0xe818fe0e, 0x2615a079, 0x233104d9, 0x6ed43dda, 0xf527437a, 0x78a9b88d, 0x6b34fd0d, 0xa759083c
  .long 0x75180e43, 0x80703719, 0x304f2f33, 0xb6489dc6, 0x372b50b2, 0xceba5781, 0x61c8db55, 0xa17905e5
  .long 0xe0f123db, 0x437a0053, 0x1b194ba1, 0xa731c814, 0x1afcba79, 0xfd058512, 0xa615925e, 0xb5b2941e
  .long 0x450ade38, 0x68208a32, 0xfd0effd8, 0x5df5a5bb, 0x481b3b48, 0xe7d186c7, 0x68c70bad, 0x27813a
  .long 0xe57a05c0, 0x63b9290, 0x73ab5212, 0xc6c2e744, 0xdc173c53, 0x89df9297, 0xfcd3368e, 0x669d6f20
  .long 0x191, 0x1f4, 0xf0, 0x1c, 0x118, 0x16c, 0x1fc, 0x1a3
  .long 0x151, 0x2e, 0xc0, 0x1f0, 0x64, 0x4c, 0x9d, 0x1e5
  .long 0x142, 0xd0, 0xcb, 0x153, 0xae, 0x10e, 0xdd, 0x18d
  .long 0xd2, 0x7, 0x14f, 0x28, 0x135, 0xaa, 0xa0, 0x18f
  .long 0x1f7ebde0, 0x584ee1fb, 0xf05197cf, 0xad0fafc, 0xf1975497, 0x3233b4bc, 0xcaf078fc, 0x7ce37292
  .long 0xd92c0baf, 0xe2a8fb9c, 0x877770ef, 0x84e2e8c9, 0x32dbf871, 0xe51c166c, 0x51703bbe, 0x2fd44722
  .long 0xb9fdd571, 0x14f56a56, 0x4e77fd2d, 0x80dfbea7, 0xdc407c2, 0x386009c3, 0xf0c01bad, 0x8ba03035
  .long 0xce4b2703, 0x801ac291, 0x1b38035f, 0x1d53fc53, 0xce6ebcd5, 0x4de7c947, 0x95f43, 0xfb74163d
  .long 0x216e3787, 0x31768606, 0x70e95b6, 0x40bb3967, 0x8fa4badc, 0xea981364, 0xa8140012, 0x1bf68302
  .long 0xae4fb070, 0x44cb0781, 0x5dd83b04, 0x66597aa8, 0x34c5c987, 0xce9284c4, 0xd06877b0, 0x2f49cf22
  .long 0xf97ec13c, 0xf0d3a7c0, 0x84b9909f, 0x68093e83, 0xb7bd8dae, 0x5f4eddc1, 0x4b211ab, 0xfc904107
  .long 0x40b86312, 0x383ab7b6, 0x6af7534, 0x644d0c90, 0xe14978a4, 0xc08e2bdb, 0x4cbf2ecc, 0x8beb910f
  .long 0x868e404, 0xb9f962db, 0xb67d5fd9, 0x9fd61648, 0x6bf27aaf, 0x8046c163, 0xa0ebfbe8, 0x32f56a41
  .long 0xfc8eb731, 0x83d22621, 0xe2b45e29, 0xaa2857c, 0xd07736ea, 0x20d53f50, 0xc3ca36dc, 0x157a2201
  .long 0xe20e7dd, 0xfc218754, 0xff4f3b68, 0xe1cf8a6d, 0xe30c8a97, 0xa2acbb80, 0xc9947432, 0x19f27e54
  .long 0xa7045375, 0x61fbaae5, 0x4a76dc5, 0x3c7086ea, 0xf95c7e76, 0xfff2778a, 0xb0b675f, 0x8ad24b89
  .long 0x43645d38, 0x86e41e35, 0x94183db4, 0x9db7b061, 0x51235732, 0x4318fed5, 0xf5f2f1ad, 0xc13c7cbe
  .long 0xea964744, 0xa64abf24, 0x3e206a3e, 0xfaee38c5, 0xc1fe4b2c, 0xd746fcd2, 0xf2236b2d, 0xa45a0027
  .long 0x424c988, 0xdd1ebf14, 0x9092f270, 0x4a6f34bc, 0x93edec55, 0xdc4cbfb8, 0x40b28851, 0x32ad26d4
  .long 0x264b297f, 0x6998b668, 0xf80ad227, 0xf3678988, 0x831fb74a, 0x5fabcd85, 0x5a584fdb, 0x601a1391
  .long 0xbdda8be7, 0x5b927906, 0x2462b217, 0xbace0028, 0x2c28d336, 0x2520a0b5, 0xbfb76f55, 0xe78d004e
  .long 0x1b26e1f9, 0xb85601d4, 0x9c6b8858, 0x6b95da3e, 0xd8f0ab98, 0xa72b4c47, 0x37e5e56b, 0x9bc92f9
  .long 0xaa39c9fb, 0xda8ac5a6, 0x441fffad, 0xff6e3359, 0xe5ef759c, 0x40ba8133, 0x8d8c3bfa, 0xade56332
  .long 0x2469425f, 0x6fc4e86b, 0x28290d93, 0x60bab8d3, 0x369a3626, 0x32fca2de, 0xa6a2c472, 0x55240a41
  .long 0xc0020d77, 0xc3cb2fb4, 0x36ead543, 0xf8c4dc55, 0x222b6819, 0x14c4f306, 0xbfac91c9, 0xb85e046a
  .long 0xe81d22cc, 0x27a370a4, 0x18662b87, 0x239c0761, 0x3c46218e, 0xcd8718f1, 0x9dedd8ff, 0x65605a6
  .long 0xa6e08bb8, 0x92459f1b, 0xa8101765, 0x1417ba5a, 0xe2ace208, 0x45f94960, 0xcaa0110b, 0x2f47c33a
  .long 0xed42eff2, 0xd61b3e5, 0x8a2cf069, 0x1d1e80dc, 0xdb5774a3, 0xbac80058, 0x131ea5b2, 0x729eacc9
  .long 0x6c135e25, 0x938a0a4a, 0xbe4a8394, 0x21c3dee, 0xe2f13aaf, 0xcd288e63, 0xfb43cfa8, 0x276912cd
  .long 0xb7748f2a, 0xd583cf6a, 0x1fa876a, 0xbc9fe759, 0xaeefb622, 0xf674ff2, 0xec7fdb99, 0x7f02a1af
  .long 0xf81b9227, 0xf772ea71, 0x6cdbd7b7, 0x3dd78a42, 0x704b1936, 0xcff2aabb, 0x85800d99, 0x4f7635dd
  .long 0x76a011d2, 0x54480bb8, 0x9fd3690f, 0x58f29236, 0xe97a315, 0x6899c05a, 0x9df39a8b, 0xc33ae131
  .long 0x62f61e6a, 0xc7542076, 0x5749acdd, 0x69e73a94, 0xf486c24f, 0x87f3db58, 0x2595bad6, 0x208f1918
  .long 0xf921c78a, 0x88928cce, 0x40aa2b4c, 0xa1ce4ca6, 0xe87e3e7b, 0x6b236719, 0x9fe4b180, 0xba41a844
  .long 0x7782f7a8, 0x6bb3d7ce, 0x592a0be8, 0x2907d691, 0xbc595aed, 0xddcbe85c, 0xab811cb1, 0xe4f2f993
  .long 0xc70e1b0a, 0x8ea14136, 0xe1a97a02, 0xad57bd33, 0x1d8357db, 0x8b8ad038, 0xc1aefd69, 0x15f7a6f5
  .long 0x5e087fb4, 0x3c22f997, 0xcef2c7df, 0xcbd00966, 0xe64282e0, 0x128fc6dc, 0xd7199e78, 0x640af6f3
  .long 0x2e3001ce, 0x1312dba4, 0x8dc23523, 0xc06fba71, 0x403b434b, 0x5c16772f, 0xd5a296f7, 0xf1e7bffc
  .long 0x3a412e82, 0xf05286bf, 0xbcd0a887, 0xbc61782b, 0x106c470b, 0x600e5a54, 0xb231939, 0xca2160f2
  .long 0x4482220, 0x55d85b36, 0x6a2f56d7, 0x260e616b, 0xfbf1cc56, 0xaf26c93c, 0x8a6fb91e, 0xe8f84048
  .long 0x38ca1f4d, 0x103c1f9e, 0x31a68b79, 0x133cd492, 0xab317e2e, 0x9f2d486a, 0xa6529ced, 0x68162106
  .long 0x3eef2de5, 0x39ede348, 0x2bde0fff, 0x27449ca, 0xfecd4b8a, 0xfc224b29, 0x300cb9a9, 0x2ea249d2
  .long 0x50c5becc, 0x5528d663, 0x13a18a0e, 0xd23178d1, 0x773b32a6, 0x569914a2, 0x4d76cab4, 0xdc4f54a2
  .long 0xd0f08c52, 0xcd7a63cb, 0xe27ec929, 0x7f20ab44, 0xb8a2b9f1, 0x21079648, 0x450dd83f, 0x221077e0
  .long 0x9d17ad52, 0x5cf169a9, 0x3641150d, 0x55a737d2, 0xc5f66eaf, 0x51fc7f81, 0xdc1107ec, 0x3a547754
  .long 0x7e485366, 0xb2ba69d8, 0x91d25e33, 0x2df98ad, 0x246891e4, 0x732076cd, 0x62871b59, 0xb084749b
  .long 0x1fafc864, 0xd11e7976, 0x323965b, 0xc3d53d1, 0x8cf2ec, 0x65f99c9e, 0xe85ee761, 0xab2228c1
  .long 0x8a5bbc54, 0x5ac3823c, 0xb73b3a85, 0x624b80aa, 0x398eeb04, 0xb3483be8, 0x7e4d9e2c, 0xadb8418f
  .long 0xd548368b, 0x69e814ed, 0x3f94a640, 0x7dd2317f, 0xd682d7e1, 0xa5ea5928, 0xa5fecacd, 0xf3550ba7
  .long 0xa753c6e9, 0x1c6c11f2, 0xadd94508, 0x6d54814c, 0xe0fee4e0, 0x424a74d6, 0x559454d1, 0x33a0344c
  .long 0x1d69cf5, 0x9419ca4b, 0x76795f32, 0x170cd7f, 0x8501f695, 0x22dea0b7, 0x42a17d31, 0x50aa84b2
  .long 0x55773703, 0xbd17461f, 0xdb5aa729, 0x38184ffe, 0x3b097c0d, 0x7a4eec55, 0xc4093a29, 0xd821125b
  .long 0xb13ede9c, 0x705081b6, 0xfe063ff6, 0x5d416c7e, 0xe79ad5c, 0x3663e548, 0xf43dc82b, 0x3397945
  .long 0x9a7dcd7e, 0x27741eb9, 0x7934f448, 0x6f54201d, 0x2d9c355b, 0xbdf73d7e, 0x3ef8aa03, 0xf83e90d9
  .long 0x901e26d9, 0x42b5f0c6, 0x28ab6de2, 0xbf314603, 0xff31d23d, 0xfe448a59, 0xc7e1d771, 0x56285ccc
  .long 0xddebdaa0, 0x7c8ad1b9, 0x1f0e7243, 0x98daadf6, 0x9787baad, 0x56e5d441, 0xd9a32415, 0x8f089a36
  .long 0xec52d113, 0x5274d5e0, 0xa212f467, 0x755c8acb, 0xf0ac6297, 0xa5860a1d, 0x8e6cbbb6, 0x482a4800
  .long 0x550997d3, 0x94d334e8, 0xb9746209, 0xbeb8b52a, 0xd38e853a, 0x35cbc639, 0x4d8cfc20, 0xca73fe65
  .long 0x34824800, 0x6f0a81dd, 0x7adc5f22, 0x3b9196b5, 0xfa268c2a, 0xd7c759e3, 0x6e0d301f, 0x59222c13
  .long 0x51862d8, 0x3b387265, 0xff5e55e1, 0xb6a232fe, 0x128fc05c, 0x59323967, 0x66fa53f2, 0x9403e50c
  .long 0xb1366369, 0xba8605e4, 0x812f5754, 0x42a0cbd6, 0x7cae398e, 0xd848d75a, 0x7c9b8a07, 0x2f58a34f
  .long 0xba5f15a, 0x4d427a90, 0xb603c2bc, 0xfb8fc97a, 0x2de13430, 0x16620334, 0xe4b3ba32, 0xe443545e
  .long 0x9ce66f46, 0x5e301b8, 0xf9230cf9, 0x7d729b93, 0x8cfe9160, 0x28f0f2a8, 0xfa00ab3, 0x98c5a66b
  .long 0x6bafe198, 0xb1a1f7c7, 0x4d3406e8, 0x63a77257, 0x3a4d9ee5, 0x176c78c3, 0xe0bd0aec, 0x6ac00d25
  .long 0x31d2e5f2, 0xc695cb78, 0x84170bd4, 0x9674e186, 0x87781c6e, 0x96f2001f, 0x69c37364, 0xe6086692
  .long 0x38ee4e0e, 0xfce09a6, 0x6fc0a7f2, 0x7451bdbf, 0x2055fc60, 0xb494e55, 0xe7ccf9a8, 0x8f79942a
  .long 0x6fd941ca, 0xf8414051, 0xed6b20e3, 0x31278065, 0x8dc4540b, 0x81084f4c, 0xca5519b3, 0x6fd6867f
  .long 0x77df2fe8, 0xe44b819b, 0xe5ec8a4b, 0xc6d15a88, 0xae278953, 0x5d2def4d, 0x639cdbae, 0xb9347442
  .long 0x71, 0x99, 0xc6, 0x1d7, 0xc0, 0x177, 0x5f, 0x74
  .long 0x152, 0x150, 0xcf, 0x32, 0x11a, 0x1f7, 0x8a, 0x166
  .long 0xfe, 0xf, 0x141, 0x6a, 0x29, 0x114, 0xa3, 0xa1
  .long 0xb7, 0x1dd, 0xdb, 0xee, 0x131, 0xff, 0xd0, 0x1ab
  .long 0x4aa51cb9, 0xb99efa43, 0x58425af9, 0xc8b4f3df, 0xcda8def2, 0x3ea27067, 0xa62dd73c, 0x38f91a43
  .long 0x2fb26d23, 0xfb6ad51b, 0x6c9ff460, 0xe907e53a, 0x9a44e852, 0x595832f6, 0xed0e86e8, 0xe8c8b55a
  .long 0xbdeb3aa8, 0xe603c2b1, 0x9fed3d80, 0x998e93d6, 0xfc2b5d3f, 0x8e6b541f, 0x6aeb759b, 0xb3c0faba
  .long 0xc5b43fd8, 0x8e693c71, 0x9621700f, 0xa51e8886, 0xe31f92f1, 0xaf8d8992, 0xaacef233, 0x882ec171
  .long 0x9f84fbe3, 0x5ef556d2, 0x1b37d14e, 0x7c43eac4, 0x51a6d10e, 0xc2e684b7, 0x2bc817a3, 0x9529af0a
  .long 0xea704dfe, 0x148fca2, 0xe0bd87a9, 0xe4fe168b, 0x571b6f59, 0x8d7316c0, 0x50b49b57, 0x4bcbaa87
  .long 0x46602842, 0x75646873, 0xeb5c81e4, 0x5facdae7, 0xb45e1baf, 0xb4cd4bf5, 0xa8f50874, 0x9523d30
  .long 0xc8c6f7ea, 0x3450c0b3, 0xc8954b85, 0x7bc44c6e, 0x160b2671, 0x25e074ed, 0x9aed934e, 0x4bbae758
  .long 0x5f1e6f58, 0x93bdd1f0, 0xa09b761c, 0x7e8b4fed, 0x99992d29, 0x9236b695, 0x6a79bcfa, 0xc755b4e1
  .long 0x81b70671, 0x4d892625, 0xf09ab369, 0xdb8c1903, 0x7f2cfe25, 0xb3b78e98, 0xe358d392, 0x6faabd3a
  .long 0x5f888e99, 0xfaafe057, 0xcdf33bdb, 0x8a1d1682, 0x50802582, 0xb3e60ffe, 0xae22b70e, 0x8b70f816
  .long 0xa610db08, 0x5e011d4b, 0xc1a6de3c, 0xf04775f5, 0x2a80f0f6, 0x14bf9998, 0xc070ef4, 0x85bec252
  .long 0x2b7abd07, 0x889b9ec2, 0xf2a797a0, 0x202c5407, 0xd16a7b9d, 0xc8ed62a3, 0x9d5a16ab, 0xf27b1d67
  .long 0x754f2b9b, 0xaf31cab, 0x7fad7289, 0x305287b3, 0x75f81f53, 0x98d71dcb, 0x7a3bf546, 0x773e8c4d
  .long 0xf0703807, 0xf09c6ad0, 0x9b17274e, 0x11d35750, 0x8145e385, 0x6d40531, 0x6ba5724e, 0x8aa9a6d4
  .long 0xe968a8, 0x5487d99e, 0x6d0b4ce1, 0x98a8fbf6, 0x5dbbe029, 0x1493f039, 0xf25851af, 0x7705b68d
  .long 0x7d400368, 0x5d6f808a, 0x728ada83, 0xf9fca466, 0x9c6d0f38, 0x6d0361c2, 0x66ff8290, 0xaf2d7fe4
  .long 0xb48aac80, 0xe98fae25, 0x5da78c4a, 0x976ed0b8, 0x45f4d288, 0xd5af4602, 0x6855b0da, 0xa2f4f2eb
  .long 0x67b800e0, 0x7aeb5b1b, 0x6bfa36, 0x6d707a5, 0x7696ec24, 0x90370d33, 0x8336e901, 0x7707461c
  .long 0xbad1ccfa, 0x4182141e, 0x2f611c03, 0x969600c1, 0x3dfca57d, 0x9c18ed3c, 0x8bed0671, 0x83c5bc03
  .long 0x510522b3, 0x3d9616bf, 0x8751c856, 0xb3a1314, 0x66b14da1, 0xad548cb1, 0x31a300f8, 0x86a41eb2
  .long 0x900f47b6, 0x1c882ec9, 0xfdfc2450, 0x369e8cb2, 0x69104ca8, 0x6099064a, 0x6ad2c65, 0xf88aa88d
  .long 0x973170e6, 0xa77f3641, 0x2a216ab6, 0x2dd77336, 0x165f90be, 0x125b3950, 0xcb4bde4f, 0x963c5bb6
  .long 0xce6c7549, 0x5c1de178, 0x311c69ed, 0x51b4e9de, 0xbb634adb, 0x6d9ca3fc, 0x1d5ee9c3, 0x32331c70
  .long 0xceea32f6, 0x3a12b1de, 0x22de92f5, 0x7b74a125, 0xf277e179, 0xda7c6d77, 0x433d9618, 0xeafe6a2f
  .long 0xcf88eb3a, 0x5abf5d6d, 0x1e07be9f, 0xe516a5f7, 0x914016b0, 0xfd01b86a, 0x46a4eb15, 0xb1a560e6
  .long 0xa02357ad, 0x84db22e2, 0x7b462f5b, 0x9bc3d293, 0x6369db62, 0x631179fb, 0x1074afea, 0x1425f4b6
  .long 0x1acdbafa, 0xb4b6fbfe, 0x98aaee49, 0xa7b9b61d, 0xc2aeed55, 0x2e47e705, 0xe2f9377e, 0x1c346758
  .long 0x64f6719b, 0x8eca60ea, 0x7ef79167, 0x7d1af51a, 0x6e9e88d7, 0x96755edc, 0x735c7677, 0xa1a019ec
  .long 0xc05966ff, 0x406f1d89, 0xb531847d, 0xcbe2a8ba, 0xfd20ab24, 0x88c988c8, 0xe2be1244, 0xfcd51d07
  .long 0x5e887c3c, 0xf30585de, 0x5438e41e, 0xe65e8063, 0x39d20ec7, 0x84cd98b5, 0x2d1eeac0, 0x117a0ccf
  .long 0xc7f35e63, 0x43f7dab2, 0xe8a1d035, 0x20654fc5, 0xc917c03d, 0x5cd8a177, 0xa259bd62, 0x51952af1
  .long 0xe79b0571, 0x358b9d0a, 0x342cff5b, 0xc6fc0888, 0x9976641a, 0x31f29166, 0xcdc5985c, 0x56d3cdc4
  .long 0x71699fe, 0xcf36e632, 0xf5c780ef, 0x6629d0bb, 0xa8012543, 0x70f7a796, 0x48fa2c1f, 0xcd634504
  .long 0xa0027a3e, 0x63fe78f, 0xd8b5577e, 0x23ffe43c, 0x79f1805e, 0xc6ccd2d5, 0xd8b1ceca, 0x9a49a9e8
  .long 0xf10d4d50, 0x1559f0cc, 0xe6e3b304, 0x7b167d64, 0xff18d931, 0xcec1f410, 0x438b91a9, 0xb1ce7d15
  .long 0x2d8720fd, 0xd106d8b1, 0xdf8bbce9, 0x6eb3947a, 0xefc59fed, 0xe99e85da, 0x8eb20e99, 0xec0b35f7
  .long 0x7423219a, 0x7b665a23, 0x9e4e0076, 0xf2ebe804, 0x556d293f, 0xe5f8c4d1, 0x33498027, 0xfc96c511
  .long 0xa179e5e9, 0x12a5a5ad, 0x3474310c, 0xc206d8eb, 0x4b43542a, 0x2443ade0, 0xaf2fcf7c, 0x88842ca0
  .long 0x939292f6, 0xb3421f18, 0x968aa062, 0x8082cd67, 0x5de0eb27, 0x4ef9b6e5, 0x345d3094, 0xf24a6117
  .long 0x846a55c6, 0x3f8bfbcc, 0xf079b39a, 0x3725c1dc, 0xfabd4187, 0xef0e13d, 0xd9e8f40b, 0x715cea4b
  .long 0x8fa94bf9, 0x61aedaf9, 0x3d2eeb8a, 0x87da032c, 0x74b28ca9, 0xd9aa693a, 0xef667b40, 0x22be0279
  .long 0xa79146cf, 0x445ab44c, 0x519cdc5e, 0x7c516f8d, 0xa39e8f39, 0xf81e6eba, 0x6ab4d81f, 0x355a2bbd
  .long 0xe5c527ce, 0x5956f1b2, 0xd2f3a75c, 0xa43dd299, 0xa43a2880, 0x87df0204, 0xec393bb4, 0x4885d933
  .long 0x268b5732, 0x2f3eea96, 0xa40857c8, 0x428c1c86, 0x4a51eb62, 0xb8753179, 0x16eae4b3, 0xd0a453a4
  .long 0xe2079832, 0xbcbb6d9, 0x82101a6, 0x8314f936, 0xc9f9bc18, 0xe9c07507, 0x9b008530, 0x7734d914
  .long 0x2d6135c7, 0x8ce94d85, 0xcc71a02c, 0x6791dbac, 0x73c3048, 0xe18dceea, 0xf7fc6b72, 0xe549ab87
  .long 0x570a4f2f, 0x31b56924, 0x915850b2, 0x9e581cda, 0xc2b4c0aa, 0x420ced0f, 0x25191f15, 0x95409437
  .long 0xdabd7c5b, 0x8f33e706, 0x6ffce08b, 0x2d557f56, 0x34304988, 0x7594e952, 0xffea3c6d, 0x907c6cfe
  .long 0xaa083027, 0xebd2da5d, 0xdc9ced84, 0xa182309f, 0xa7dee4ee, 0xec0bd7b4, 0x3fad32c9, 0x708e71d2
  .long 0x6cc61361, 0xea599bfb, 0x9c2789a9, 0xb34a5509, 0x1f6e0cd, 0x20b3a4cc, 0x8191f055, 0x2739bc8
  .long 0x60f5dfdd, 0x30f163fc, 0x4259ae16, 0x3e904c81, 0x14b8d4ee, 0x43bbd95, 0xa4e7e644, 0xcfae51cb
  .long 0x98815cc6, 0x4b2bf7d6, 0x9aa57225, 0xcaf024ad, 0x36b21379, 0xa7437ce8, 0xdd48afbc, 0xd8575be7
  .long 0x751588fc, 0x14cfc75f, 0x64d70a2c, 0x2b2f812c, 0x7c8900e, 0x7bc7b2bb, 0x2a2710ca, 0x4a5440ec
  .long 0x6f45d2df, 0xe6400c8c, 0x86aa21d1, 0xa2f89e04, 0x5630adf6, 0xe36cf6ea, 0x323b02c1, 0xd04b7c6b
  .long 0xc66125a7, 0xabcc0d16, 0xc9eafc76, 0xe4d0a9f6, 0x484d1967, 0xe0cdc021, 0x21967090, 0x1176d502
  .long 0x1c51ed62, 0x4da8352e, 0xed295f2b, 0x993bc5f4, 0xb937aaee, 0x91ec3b3c, 0x8322ddaa, 0x54023cf0
  .long 0xd87ed318, 0xc7b1db86, 0x9fc8f84e, 0x50d22067, 0xad5ab05f, 0xd5820810, 0xd29abbb7, 0x3761f1eb
  .long 0x39c9bd04, 0xb3d766b6, 0xa371ffe7, 0xce51aca3, 0x598d5a82, 0x499778a4, 0x969034a2, 0x25cdfa77
  .long 0x78241f82, 0x3e8f4340, 0xa5b8788, 0x1d080e37, 0x43d1629a, 0xf6d68f09, 0x69a26a63, 0x6bc5a352
  .long 0xcd805f76, 0x7f47f11, 0x5905a7a4, 0x8fa50159, 0x97ca4be0, 0xec6b24d8, 0xdc68b1a2, 0xc99a2dd7
  .long 0xbcebb4c1, 0xf3a1a34, 0x37244660, 0x2c959d5e, 0x4ca4808e, 0x71632f35, 0x9cdd1d70, 0xbe8496e3
  .long 0x245e991b, 0x382e3176, 0x54903be5, 0xbd1a60e3, 0x138be2d, 0xb546962c, 0x99ad02a, 0xd9a30d9d
  .long 0x698f899f, 0xfafbbe0e, 0x874c92b4, 0x6ff9ca16, 0xe9aef5e9, 0x9ce7643b, 0xfed8c7ca, 0x19d67d23
  .long 0x1a, 0xf, 0x172, 0x1ee, 0xef, 0xca, 0x13f, 0x60
  .long 0x184, 0x1, 0x191, 0x65, 0x65, 0x1db, 0xc9, 0x170
  .long 0xe0, 0x189, 0x1d3, 0x1e5, 0x19a, 0x1cf, 0x120, 0x1b4
  .long 0x1ee, 0x124, 0x1e4, 0x1c5, 0xac, 0x3d, 0x40, 0x1d5
  .long 0x520bc9f2, 0x96f996eb, 0xea8d4f8c, 0x3d3e4e50, 0x9fc082a6, 0x7ec1091d, 0xdce49b78, 0x1ae96f98
  .long 0xf882307b, 0xd5b722f0, 0x7d681d2f, 0xc19bc2bd, 0x29bcf9a, 0x9e761baf, 0xfa9d9bbf, 0xf0fdc9b6
  .long 0xc845a10e, 0x5be056a3, 0x5b0463c1, 0x16f66a8d, 0x938ce15, 0xe10b49c3, 0x14b9f97b, 0x6e6199b3
  .long 0x58e61d3c, 0x85777975, 0x57328576, 0x5b24c63, 0xf495beb1, 0x30701638, 0xda85da57, 0x51d388f2
  .long 0x8d039b8a, 0x42d64a2e, 0x40b1450c, 0xfa161263, 0xb42bfa4e, 0xc11cf8c0, 0x8fee93e7, 0xa00fb5e6
  .long 0xe4dee407, 0x7fe47ab3, 0xa91fb753, 0x47178d27, 0xb90a502c, 0xdd947dfe, 0x17912af4, 0x9479f51a
  .long 0x2c629b82, 0x155b6e, 0xa006079a, 0x74901e7f, 0x6d6b29ad, 0x65ed5d35, 0x3464b269, 0x977e7477
  .long 0x9fe0da08, 0x8e372943, 0x73eda349, 0xacf62d8b, 0x7bc38306, 0x50bbd921, 0x96f4c446, 0x6fc4d291
  .long 0x3a86069f, 0xc590d27f, 0xc4ca97b1, 0xaad9af0e, 0xb546b845, 0x15c1e0aa, 0x43e3a339, 0xd5196f3f
  .long 0xa0c5b6fc, 0x7d126eb, 0x25c078dc, 0xa75178d6, 0x99574db4, 0xd5bb5182, 0x16881bba, 0x6f0ca584
  .long 0x160b55af, 0x50b14ae1, 0x72b21b, 0xeb7a551, 0xad3e6a, 0x1c7a95c5, 0x669141, 0xb51c7adc
  .long 0x45870d78, 0x25063cc4, 0x509e1c27, 0xf28898c0, 0x608ae63e, 0x19b3ebae, 0xd8216fad, 0x8905c1e5
  .long 0xdabfb9c2, 0x24a65ecc, 0xea9e89ab, 0xba37a3cc, 0x32b4e38, 0xd394ef1c, 0xdc6392b1, 0x3766dc07
  .long 0x7f9432c8, 0x8f12018, 0x3ecd475b, 0x2e609946, 0x25949cd2, 0x41bf5b17, 0xff233274, 0xe3064c55
  .long 0xaa344aea, 0x1cbf141e, 0x64e8c970, 0x4858eca0, 0x99f28e21, 0xea8fe52b, 0x925c55a0, 0x9de9e3af
  .long 0xf087ed24, 0x7becd365, 0xf8232d29, 0x50ab4f96, 0x48bcb5cc, 0x4989e58d, 0x813d9cb3, 0xba4c95ec
  .long 0xdff6f2d6, 0xdffba86d, 0xecf3ecfe, 0x6207cb73, 0x3062c1cc, 0xd2db7aa7, 0x6bd2788d, 0x476cb8ff
  .long 0xfac19ee2, 0x4d8a78b5, 0xeb6e33da, 0x66d9f18, 0x9cf552e0, 0xfd48df64, 0xd7c11d11, 0x6009375d
  .long 0x80d8d9bf, 0x70377ea5, 0x2afc824, 0xdd2acd69, 0xe5b61f5a, 0xf9aca2a6, 0x201fec2f, 0x5fc2ab6a
  .long 0xc008c25d, 0xcc16b1fe, 0xa1e878e1, 0x925000bb, 0xff95ecf8, 0x5e3b0a5f, 0x31625b77, 0x1cfa99d0
  .long 0x9c77002c, 0x21413f8, 0x1ee368b0, 0x6ad0667d, 0xf86e5fe7, 0xf95ecfff, 0x2b888893, 0x7a0c196f
  .long 0x996ceb7d, 0xdbfc8e29, 0xd568a19f, 0x2a9866a3, 0x995b6827, 0x1a2821d5, 0x2fbcaf80, 0x64dbdc44
  .long 0xa5afd3c1, 0x9dee47e6, 0xa90a58c1, 0x9938c5e8, 0xf59436a5, 0x48a2241, 0x3421d35a, 0x71f93e76
  .long 0xdca93055, 0x405d4be2, 0x46f2d0d5, 0xb39d1a87, 0xaeee3a69, 0x70599dd4, 0x4b4a7a1c, 0x2787ed78
  .long 0x3b48c536, 0x6a2b4075, 0xe152abcf, 0x987e5780, 0xe1b2b1e1, 0xb5c57689, 0x65f9600b, 0x627002a7
  .long 0x2744e844, 0xe43541b4, 0xbcb124ab, 0xe8db69c, 0xb895e6e3, 0xf079a1cd, 0x279e9aae, 0xf40bf861
  .long 0x4db9ff3d, 0xde65a1f4, 0x3b0d76ac, 0x5c0b5c2, 0x6b7a8fbf, 0x2e53d03c, 0x42ec48c7, 0x55f5ea61
  .long 0x3df99855, 0xfc5c7dc8, 0xdc86951b, 0x337e35d6, 0xc0af365c, 0xf755b0a0, 0x79c7a8a, 0xd1618b97
  .long 0x41391cf7, 0xe51cb254, 0xb4ef078f, 0x1e966ae2, 0xd0970751, 0xfc355400, 0x6e688a0c, 0xd0c1b302
  .long 0xbcdfcca, 0x10f12bbd, 0x6a45d0df, 0x9c828466, 0xe83b2951, 0x4e83d193, 0x2b121feb, 0xd6712b6c
  .long 0x13978f6a, 0x9e7f29e5, 0x75e6c9ae, 0x871a2200, 0x1ca865f3, 0x408041ae, 0x3e2c2cc, 0x179f414c
  .long 0x109dae37, 0xd58efddc, 0xea403fb8, 0x399ea3b1, 0x3faf38e, 0x61cc4788, 0x9fb05b3e, 0x309a059a
  .long 0x5d1ef46, 0xf1196ffe, 0x797d48e6, 0xcbf46dff, 0xe3da6a8d, 0xcce575bc, 0xb14ffe5c, 0x2c02a495
  .long 0x817c4a82, 0x12aaf990, 0x6e07854f, 0x87f966ae, 0x3870ba86, 0x7863e55e, 0xd426066d, 0x7a57a3f4
  .long 0x971e4a1, 0xed65f901, 0xe778a299, 0xac5b14c0, 0x7291aef7, 0x1f88b1f, 0xd8617aff, 0x53072388
  .long 0x1b31e8ee, 0xf4ff1ce1, 0xc0c8548c, 0xdc522a7a, 0x946bc09d, 0x709bc3b2, 0xda1f2e57, 0x44348a10
  .long 0xae095956, 0x8231b5c7, 0x430d4ff7, 0xf98b3f72, 0x17af1c52, 0xe71b617d, 0x51390607, 0x39170ae6
  .long 0xef30178b, 0xa79fda89, 0x49d9802a, 0xbf286195, 0x2a5a488, 0xac19e103, 0xd4f5ea9f, 0xe00c2825
  .long 0xb3851f75, 0xbaacf1c5, 0x914fa2e0, 0xbbe372c0, 0x5c183e4e, 0xcd7e3d2a, 0xa9b3989, 0x86e70de6
  .long 0x38c2aa6a, 0xc717bc82, 0x45ec2889, 0x51b94378, 0xe232bd9, 0x67e56719, 0x91b730c7, 0xfe6c04b8
  .long 0xaf052df, 0xf1216928, 0xdabb2bcf, 0x4744ea69, 0xfe2a8bb9, 0x885a32ae, 0x1524946, 0x669a1d5b
  .long 0xeb4c4fc9, 0xe6b0291c, 0x8faef0b7, 0xb7c804e5, 0xce27d87d, 0xc5f8cd5c, 0x65411a9b, 0xa30aa732
  .long 0xc814ee10, 0x94a0b458, 0x5993b0bb, 0x87369c66, 0xdaf1b9fb, 0x36620c07, 0xc7dd1a8a, 0x6381b6e4
  .long 0x5c7fac8a, 0xdc801d29, 0xa73800d4, 0x1274c145, 0x8efa9af6, 0x898d3eac, 0x165ee169, 0x66ca1e50
  .long 0x7bde588b, 0x96933a3d, 0x7c821e26, 0x7d41946b, 0xe2f384ab, 0x19dcc9d6, 0xb51a44e2, 0x58a7fb42
  .long 0x7cc3f892, 0x6424c573, 0x74f9069f, 0x614b1215, 0x74c2a157, 0xc6d6d79f, 0xaf7a3f46, 0x25e65a8d
  .long 0x8bccb056, 0xcb0b2d7a, 0x7a3826d8, 0x5e6b9ad9, 0xe9c80765, 0x14518bcc, 0x8c05903, 0x66abefec
  .long 0x611758d5, 0x37dd2fa3, 0x68e4d736, 0x6ceee1ab, 0x272b89de, 0x935e69a9, 0xb98217b2, 0x16afacbb
  .long 0x484e3fe9, 0x93b2f635, 0x8788a001, 0xf7e0ff00, 0xcfa909be, 0x66ac969a, 0x58efd71a, 0x815f0756
  .long 0x91775781, 0xc07738c, 0x9b831f1a, 0x6b9d904b, 0xedb9bc76, 0x419a48bd, 0x3a435726, 0x11db26dc
  .long 0x99984e5c, 0x12248d12, 0x11732443, 0x1bfc22e7, 0xb4c9fcd1, 0xe1dee27e, 0xeac1f75f, 0x47dc17b3
  .long 0x2e2a0f3b, 0x3e6875ea, 0x799f0e31, 0xa261d140, 0x37b301d2, 0x8727d56, 0x83a6dd39, 0xc9121079
  .long 0x1ff93bb3, 0x9682f55d, 0x1731887b, 0x96edffa4, 0xb8bcf10c, 0xadbc0fef, 0xdbdda20f, 0x10bb70ed
  .long 0xb308f2d4, 0xfc0cba47, 0xc45b4681, 0x7a02e775, 0xb67d563, 0x7e5e2ed5, 0xbe55c2a, 0x723e77a3
  .long 0x25fe30a3, 0xae3df846, 0xdb6b0b33, 0x4691e05f, 0x6ee2bd0b, 0x2d4752b6, 0x983fba7a, 0x920e278d
  .long 0x85a972b9, 0x739d90ae, 0x63516b2f, 0xaede3816, 0x4dc756f7, 0x90213fec, 0xc5b64f32, 0x5a990b0e
  .long 0x45292449, 0x7a875be, 0xd9d865b9, 0x1ab35d28, 0x5c1cc43, 0x66c57b8c, 0x15d37851, 0x1ec1fd1
  .long 0x72f37756, 0xa03159d9, 0xd8d8bfb4, 0x446d36ed, 0xbf5a6ec0, 0xf8bcd6b5, 0xc99e7f52, 0xe177a4e8
  .long 0xe695e58, 0x71e87b4c, 0x2045657c, 0x3076424e, 0x4a787ec3, 0x6d7ce5cd, 0x59bf991, 0x6a00ef62
  .long 0x2f67412, 0x2800f42e, 0x5c00c496, 0xfab72ed6, 0xc156563f, 0x1a7cf51e, 0xb327ed97, 0xe20e71db
  .long 0x5580e97e, 0x83929c21, 0xc4b688ea, 0xfa59ed99, 0xea5f6d68, 0x3b491726, 0xce3ac0a6, 0xa32ff66
  .long 0x647df683, 0x5cb823ad, 0xf7a89f79, 0x2a4ea890, 0x64342652, 0xa81c4032, 0xd5fd4ec9, 0x8d3e0375
  .long 0x790e64ff, 0xc5aa7ec, 0x61c5be1f, 0x8386c241, 0xb45264f5, 0x297c9a14, 0x4e646eaf, 0x5d4b9a8a
  .long 0xc720371b, 0xf1976b6, 0xc7b90fb5, 0x8346d89a, 0xcd0ccc3a, 0xfda07f10, 0xa15eaf3d, 0x39e5c150
  .long 0x4d, 0x1ae, 0x138, 0xe, 0x17a, 0x14d, 0x3, 0x17a
  .long 0xb2, 0x103, 0x13a, 0x1f7, 0xd6, 0x1d2, 0x113, 0x1de
  .long 0x70, 0x175, 0x1ee, 0x138, 0x20, 0x17, 0x198, 0xcd
  .long 0x23, 0x4, 0x11, 0x10d, 0xf5, 0x5a, 0x4a, 0x106
  .long 0x75757de0, 0x430ef7b3, 0xcf91f769, 0x916cec60, 0x48d35c76, 0x7b391616, 0x45b433db, 0x87854501
  .long 0x2a86833a, 0xf76469f, 0xeaab2bf8, 0xf0931da0, 0x180d2ea9, 0xaaa3c3db, 0x9bfa0a7b, 0xf5063907
  .long 0x599282a8, 0xdb52af34, 0x9d3f297, 0x7639b9d3, 0x303cb024, 0xb19ef930, 0x446446d9, 0x5df7d5ac
  .long 0xbb02c207, 0x52599492, 0xf4d84d50, 0x74a08a0a, 0x23e8c534, 0x605a3e15, 0xde35e91b, 0xfe4ad5d8
  .long 0x2bf7bbf1, 0x3402b6b0, 0x83a4e9e5, 0x80bb5c34, 0x58732b49, 0x5f6da113, 0x4ac5469f, 0x7bb29868
  .long 0xd65a8b4c, 0x83f7edc3, 0xa8202988, 0xa11fd5be, 0xade3176c, 0x6d77940c, 0x37f3c437, 0x248034a6
  .long 0x2c748a61, 0x23f84960, 0xcf31f3b3, 0x562ecf0a, 0x650a3842, 0x50c44461, 0xa4ac9ff9, 0xc7531bd4
  .long 0xac24a31e, 0x4fa79de1, 0x98914c8, 0x8b7f7859, 0xb106db32, 0xde16ba25, 0xc8e3cc0b, 0x22a4be89
  .long 0xda7a4f, 0x4dcd8806, 0xbfcae089, 0x2c46cd7c, 0xb2f1be8a, 0x41e94821, 0xdb2804db, 0xca5e9a77
  .long 0x25d3e8b, 0xb12ce381, 0x167baa31, 0x16d6a04d, 0xe8b6ba50, 0xf234cc30, 0xf62be9cd, 0x78f959c9
  .long 0x1fb97561, 0xb5860267, 0x627bdf6a, 0x31acb204, 0xa8f2dd28, 0xc02fc070, 0xa036a12c, 0x2304f2c1
  .long 0x25327237, 0x4809bfa5, 0x9df6bc5c, 0xefde02d3, 0x95537fa, 0xd8926c59, 0xc0f8ad31, 0xd4578ba1
  .long 0xadbb93f4, 0x82f24d14, 0xc012f280, 0x8ec7dc08, 0xa16334ee, 0x630abc7a, 0x7acb5c84, 0x8a6409c1
  .long 0xba46c8a7, 0xb0e7cc6b, 0x99b838e1, 0xdd6925b9, 0xb1d7c70f, 0x1918bab5, 0x41bd1814, 0xf015291
  .long 0xa074a268, 0x949dffed, 0xae9dfec2, 0xf5805335, 0xbfc9be4c, 0x2c536e7a, 0x54c8f374, 0xddcb0736
  .long 0xf54a8f88, 0x4b0aae8d, 0xc934d0f6, 0x637f709e, 0xee1aa66c, 0x88603b60, 0x1c3140ce, 0x98b4b296
  .long 0x58052061, 0x33dc53c8, 0x1599809d, 0x4724bead, 0xcf65a532, 0x57336e6c, 0x747f2dad, 0x6fcde89e
  .long 0x4dd56bc, 0xc6cad900, 0xcfc4150b, 0xbc8a35ca, 0x635e9dc7, 0xda4b642e, 0x4ec506aa, 0xacfad93a
  .long 0x28673f5a, 0xe3bb0b91, 0xc6c5c1af, 0x5c8c4244, 0x754a9a5, 0x1ec0004b, 0x87d403f, 0xccb77a49
  .long 0x6a9087e0, 0x8d855538, 0x6c2dbdbc, 0xcd7cdf41, 0x511fd2f6, 0x983d9a74, 0x3e2cbed2, 0x45429015
  .long 0xd3d5cf1c, 0xe679f80, 0x7694446e, 0xbd80bab2, 0x99a3a6a, 0x96342139, 0x60569fe4, 0xc4099533
  .long 0x8444b0e8, 0xf98fa4a9, 0xccb30ddb, 0xc988228a, 0x9e44048d, 0x35aecf08, 0x93735bbd, 0x498a9124
  .long 0xb7cca990, 0xf05a18be, 0xb0605906, 0xb0dd666, 0xb942d902, 0x97afa0e8, 0xabd0afce, 0x2d5cf67e
  .long 0x8c2879fc, 0xefa6c327, 0x9accd57a, 0xe1247637, 0x3199181, 0x7d5c71b6, 0xf6712210, 0x835056a0
  .long 0xf1d275f2, 0x7ddbd52f, 0xe7519cf4, 0xa7bc22d6, 0xf5185d75, 0xc47facb9, 0x2b2815de, 0x9ad88f63
  .long 0xba531da1, 0xeea7b19a, 0x893f3000, 0x69ec6116, 0x5db4767d, 0x6f42ec9c, 0x9ecfdf4e, 0x38fecf9f
  .long 0x94c1346e, 0x8405ee52, 0xb6a62fb7, 0xf75d6318, 0x2eb6e00a, 0x4c60d431, 0x695327b5, 0x761700b9
  .long 0xe0bc3457, 0xdc940d0d, 0x2723dc18, 0x12daa713, 0x391ff56a, 0xe149b9a2, 0xa36a0f05, 0x4407973d
  .long 0xd59c215, 0x64b15e92, 0x87d28fea, 0x73daae47, 0xbcf2fcb2, 0x6f8bf6da, 0xa284c0bd, 0x1336cab9
  .long 0xa37f46a5, 0x5d3f47cf, 0x88dc9f4f, 0xd24db242, 0x178f6a0c, 0xae5fcdcf, 0x63df0b4c, 0x29cfab19
  .long 0xea6b74a4, 0x7ffa9023, 0x8eede7f4, 0xbcac5665, 0xe58af1e2, 0x526f14e2, 0x4854fe65, 0x263027a4
  .long 0x6b4c8a02, 0x5887a306, 0x1cad680c, 0xd858c8a3, 0x62c1c2c3, 0x5d92af95, 0xfae10eb, 0xe719c6fc
  .long 0x3b50a778, 0xa0cb1a38, 0x81d2b443, 0x8b0b98fa, 0x42d9612e, 0x229ad38d, 0x1fe33bd6, 0x3dfaf9bd
  .long 0x12aa85e4, 0x88578e79, 0x906a65c6, 0x5dc92151, 0xcb1e8345, 0xfc17426b, 0x128c64f2, 0x371b9015
  .long 0x448165e6, 0x3ae3e3ad, 0x6520032e, 0xb57a49b6, 0x758cc83f, 0x535bdc1b, 0xed9d6209, 0x6c3318bd
  .long 0xaf289f94, 0xbf4ede24, 0xf51bdb4a, 0x8be3b6c2, 0x12b977ab, 0x5dfc4e06, 0x23cd7fc, 0x2fc9caca
  .long 0x834b87c4, 0x9bd21680, 0x96a77df, 0xc75eb45b, 0xfeb18d1c, 0xf8556b98, 0x1aeb6776, 0xb5328a02
  .long 0xaac08b1e, 0x2b242ba3, 0x435247ae, 0x95103dae, 0xcf630cac, 0xaab614ff, 0x58696858, 0x86e7c78c
  .long 0x2c2ced5e, 0xa0f7ff95, 0xa7fcda57, 0xd3dd847d, 0x4be3bc6f, 0x22ce670c, 0xb578a3d3, 0xcc3d41a1
  .long 0xf900bb52, 0x6fe4bae2, 0x38b76ef, 0x4575d66f, 0x86811da8, 0xf1a5d1a1, 0xd5c565cd, 0xe3fc6861
  .long 0xc414d35d, 0xf38854e8, 0xabf5cdcb, 0x32e32b6a, 0x30f0ab62, 0xab57a596, 0x9ab6750c, 0x54540178
  .long 0x895163f6, 0xc422ef02, 0xcd5bdb1b, 0x7b70b29, 0xe2ef5871, 0x2b5de9ca, 0xb6a8011a, 0x98035a2a
  .long 0x61fd187b, 0x5409a65e, 0x4b25d051, 0x259682b7, 0x29d1f52d, 0x25ebbffc, 0xd18496e2, 0xe5294f63
  .long 0x1e52b5e9, 0x1e62dc5a, 0xf5de2e9, 0x779ccdd4, 0x80185397, 0xb5d033f2, 0x5e5c45e2, 0x56138c66
  .long 0xa1b236a4, 0x5564178c, 0x18b911ea, 0x74cd92a9, 0xf4cc4a4a, 0x3bb5cbc0, 0xe5e0b13d, 0xc39f0457
  .long 0x2df9d03, 0x30cb37cb, 0x9788e355, 0x4aedfc30, 0x64e110dd, 0x7e123fa, 0xc9da2851, 0x819ecfb1
  .long 0x295bf179, 0x664c06ea, 0x7f354f2a, 0x5627dc03, 0x50afb091, 0xf50b3a7f, 0xc1512ee8, 0x1837e793
  .long 0x57d35fef, 0xe08b8d7a, 0xfbfcdb9a, 0xf5e00ab2, 0x3d51e04e, 0x3e144a27, 0x962caab1, 0x3b726e7b
  .long 0xf3b3a548, 0xcd400f67, 0x4b8d2d9f, 0x1c37c54a, 0xabb78b22, 0x1ea9f4b, 0xc17104c5, 0xd9fe1df3
  .long 0x9fc14e41, 0x418e9910, 0xc9c367d4, 0x518690b5, 0x3ae3ef3e, 0x15fbd917, 0x7d73034b, 0x1cf856aa
  .long 0x18c83020, 0x5e7c141a, 0xfc0a410d, 0xb1385365, 0xb9b5c7cb, 0xadb525f4, 0x394dae32, 0xd7180be4
  .long 0xdd15e55e, 0x6f580e62, 0xb9af29bf, 0x4cef1064, 0xd90750d4, 0xdad53c65, 0xb5c7058c, 0xdd8bbd7c
  .long 0x425c13c9, 0x6784be9d, 0xe0601d24, 0x4caa8e99, 0x522fe676, 0x701c9de0, 0xb759030a, 0x8e99e310
  .long 0xef6c4ae0, 0xbc6257f, 0xde825ed3, 0x61b036cc, 0x84a198fe, 0xf95a22ab, 0x3a6e5e3d, 0x35dd3d6d
  .long 0xaa4580c8, 0xab999b4c, 0x6e600736, 0xdc7dbb6d, 0x1c994d65, 0x7ae8bb02, 0x4160e2ce, 0x9a7768ae
  .long 0x511ac6df, 0x6db7e039, 0x2a1f9a1, 0xdc9c98c0, 0x7a4fe3a7, 0x2c30e711, 0x4fd2b647, 0xf448c995
  .long 0x919c5974, 0x336d5dd3, 0xa9a7b059, 0x57aaf0bd, 0xbb8a9ef, 0xa4a95c82, 0x8fe13e6b, 0x2d5d2d4c
  .long 0xac3de32a, 0xdee54992, 0xdcbae224, 0x68643d26, 0xff8b7822, 0x39811874, 0x12e754f7, 0xe3cf23fa
  .long 0x301a46ac, 0x7cbd1083, 0xf6e94f9d, 0x7d86d3b5, 0x4aa878f5, 0xdd035052, 0xc65fbf40, 0xa8a436ac
  .long 0x9999e675, 0x98643e1f, 0x23ea5aa5, 0xfc6bd136, 0xd6614651, 0x780eee40, 0x31a7e497, 0x838151ef
  .long 0x7be01b06, 0x3005f866, 0xe9efce86, 0xabf52b2e, 0xd39f3a58, 0x5ed5c6ac, 0xf460f188, 0xa03ddaa3
  .long 0xa9fd2852, 0x36021731, 0x8dfffd89, 0xb8556314, 0x8083293e, 0xb57cd8ae, 0x35a7b4a9, 0xcd12d40e
  .long 0x19ca6963, 0xb31c39d7, 0xd2af3766, 0x25cc70c4, 0x377369bb, 0x41324c39, 0x372245a7, 0xcfaa928b
  .long 0xb4ff98f8, 0x5a81839c, 0x812bf1f2, 0xfea6a2d8, 0x199bca3e, 0x649824af, 0x3b7c3024, 0xcd13a5ed
  .long 0x14f, 0xff, 0x4d, 0x17e, 0xbe, 0x36, 0xd3, 0x9b
  .long 0x1a9, 0x18b, 0x107, 0x42, 0x152, 0x12d, 0x19c, 0x117
  .long 0x19c, 0xf7, 0x1dd, 0x1bc, 0x5c, 0x4, 0x1c6, 0x3
  .long 0x184, 0xce, 0x14f, 0xf9, 0xb5, 0x137, 0xbd, 0x43
  .long 0xd1f47409, 0xdb3f77f0, 0xf9ee222f, 0xf1d2cea, 0x8bf57795, 0x9fb53eae, 0x7dc25fc3, 0x3b32e037
  .long 0x23c24052, 0xebda07a9, 0x7704321f, 0x8e56d045, 0x5af983e0, 0xb9f8078c, 0xf8d2b1b0, 0x88632684
  .long 0xecc4d61c, 0x7138dde6, 0x80a22b31, 0xe1de83f1, 0x8182d369, 0x9ec0c750, 0x8b926fe9, 0x154f1d4
  .long 0xa8c5abb1, 0x4487165d, 0x3cc03774, 0x6677f460, 0x7bc73a23, 0x239440eb, 0xc5cc5c4d, 0x4bbb4cf1
  .long 0x2f52402, 0x2b360eb9, 0x44e82629, 0xfd2c122a, 0x27c500e0, 0x194a650, 0xb043b71a, 0x498e0159
  .long 0x9b96d0b3, 0x9de22cf7, 0xc2af8219, 0xd796ec3d, 0xaf0960d, 0x944cd33b, 0xf47eb53f, 0xc485761f
  .long 0xddf676a, 0x6e19c528, 0x41e89a12, 0xeb8d294, 0x66b2d7, 0x59f534d5, 0x330080a7, 0xfc0f5617
  .long 0x9149aeef, 0x6c08d446, 0x4ca4b8d8, 0x625797ac, 0xf5c3e353, 0xbe78cd48, 0x527323a1, 0x6c6ebd47
  .long 0x827088eb, 0x587b8803, 0x81c26955, 0x257c6ee8, 0xc902b5dd, 0xa9b2aa62, 0xacd3a4f4, 0xd2a727d8
  .long 0xaa50864e, 0x676380dc, 0x17207bf0, 0x12a7c427, 0xee8835d, 0xbba8174e, 0x3b193dff, 0x5985bfed
  .long 0x8cb49767, 0x223bb74e, 0x52811a3a, 0xdac47dee, 0x7f71f3b3, 0xf368fec4, 0x9dfdfdbd, 0x9d36112b
  .long 0xf6c7ef53, 0x87e39329, 0xb9ee35d8, 0x38702287, 0x6057359d, 0x4a1582ba, 0x73f6ffa5, 0x56e705f8
  .long 0xa5643b6e, 0xbde332c7, 0xfe41a3a2, 0x3e4f5ba1, 0x960bb75a, 0x74ef24a3, 0xe3690898, 0x2a38fc62
  .long 0x5962cbf0, 0xc8c1a9f, 0xf0399d28, 0xa44bbb20, 0x2da058ad, 0x97de2e30, 0xc5e0ddc9, 0xe6d5960
  .long 0x160aadbb, 0x59d78628, 0x45f3f1b4, 0x7c6d231f, 0x9c2164ae, 0x8cf0e61c, 0x3b3b9872, 0x690a799
  .long 0xe7dd17f, 0xd0950f2d, 0x81927447, 0x48152b52, 0xa19bee5a, 0x8ff8e44e, 0xf4f767f5, 0x961b42df
  .long 0xde09ea83, 0xc5b93fa1, 0x22c07227, 0x31b7f440, 0x5e8f099e, 0x77ccb2c1, 0x22f1dc38, 0x53e1cc05
  .long 0x1ed14a6a, 0x33c2e24c, 0xd40f2cfb, 0xdc10fac1, 0xc02a12fe, 0x1f292787, 0xb12939e, 0x8cb91136
  .long 0x3efbef8d, 0x7cd27c85, 0x2188fe0c, 0xe5acc469, 0x6d85587d, 0x53da180e, 0xa3494cfc, 0x3f5ed701
  .long 0x934d15d1, 0xc74759e7, 0x70fd3bf, 0xc47e8ffc, 0xb2814363, 0x9b8098ad, 0x301b391d, 0xbadd3531
  .long 0xa8b65085, 0xbb9217dc, 0x1355acda, 0xaeb7e8e, 0x6ee63355, 0x509ee339, 0x6214a806, 0xdd6309ab
  .long 0x3dc257e7, 0x574a763, 0x9c6b9f6, 0x1d16e112, 0x4ee6c0fb, 0x49fad480, 0x2afd8c38, 0x810a520e
  .long 0xd40a9b5e, 0x70031100, 0x2eab2102, 0xa40a5971, 0x3eb51aea, 0x52e516d6, 0x19eb43ea, 0x5110c03f
  .long 0x81aea205, 0xd86e040e, 0x9f4952ee, 0x218003c7, 0x44d99e68, 0xae0aa4bc, 0xc5c838f8, 0x26129c2b
  .long 0x9fb5889d, 0x3b46f10e, 0x4e242ae6, 0x7dccb6b1, 0xdebbffd, 0x3da179b0, 0xf9e67fed, 0x85f03dd6
  .long 0x5a5ac363, 0xfa52d7b7, 0xe437f41, 0xe26cda3a, 0xce82db, 0x1088dfc8, 0x53cc8728, 0x671662b0
  .long 0x4a2f35b6, 0xa5bf6a56, 0x6f3cc40c, 0x8e475433, 0x494646ca, 0xe7219978, 0x152badd6, 0x535a93d
  .long 0xe1826faa, 0x9522a3d2, 0x8448a3b5, 0x9b9efbb1, 0xc4c8010a, 0x2d50cb99, 0xb3360e39, 0xba5df4a6
  .long 0xb39ae265, 0x483ea686, 0x5d20ea65, 0xc127aa82, 0x74199b46, 0xc98d4227, 0xe47ffbd6, 0xc2228fc7
  .long 0x6c5e9fe6, 0x21612ce, 0x6ca6ea, 0xe3548fa6, 0xad259956, 0x448d1545, 0xc7103648, 0x4493539
  .long 0xc7c81fe1, 0x14bcfed5, 0xbd45c795, 0xf13174b, 0x1852faca, 0xef68a9ed, 0xe145bff4, 0xe5dc12fc
  .long 0x9f70a705, 0xa2cb4f67, 0xd6a3baf3, 0x9abeb015, 0xe1e80a32, 0xa94c9262, 0x8d505efe, 0x3d6fc39c
  .long 0x24cd8dfa, 0xd9c1b518, 0xd1c6831b, 0x9c8417e2, 0xfcef3a5f, 0x168d57c0, 0x72eb6f81, 0x5c5d1856
  .long 0xac86c28e, 0x7431de31, 0xd243be68, 0x715da32a, 0x350a4fab, 0x1c87b4f3, 0xcea6060d, 0xaf28ec84
  .long 0xab0e1394, 0xe6bdc0b4, 0xb5c19f72, 0x3a46d878, 0xecf0ee03, 0x41ca0d2, 0xb9c628a6, 0xb7195ad3
  .long 0x4eb30a44, 0x3c1e58e9, 0x2556f82b, 0x15c86f63, 0xc772a5de, 0x4dd04797, 0x4c4f271b, 0xa8d32543
  .long 0x1e7b0210, 0x2eab2001, 0x2e4ca6cf, 0xcf5dafa4, 0x9fc67150, 0x472d1661, 0x1a5d6840, 0xbac3d28
  .long 0xc752a702, 0x98a22e7c, 0xefe7d560, 0xca40c9ca, 0x3782f25c, 0x4e859b9, 0x44e9434d, 0x15c0cc7f
  .long 0xf9cbbdfb, 0x12366160, 0x2e6702e9, 0xdc3f2668, 0x8a4d709b, 0xdb5773da, 0xccacd0d3, 0x41921022
  .long 0x727f5b6, 0x97fc7de5, 0x6c03cb6f, 0x3e3840e3, 0x45c8ab02, 0x49417a8c, 0xd65484c8, 0xc257d623
  .long 0x753435c2, 0x5adfdcfc, 0x1b2c1528, 0x4ccf120f, 0xb59c61f7, 0x18692b0c, 0x2ac502e6, 0xdc2fc62e
  .long 0x3497a35f, 0x7f4607e7, 0x700b8fd9, 0xebcc6710, 0x7ffa158b, 0xf85ab788, 0x2ca2facb, 0x569b5b4e
  .long 0x7658d551, 0x9eba982e, 0xbcefa483, 0xe934fa6c, 0x76fe59a7, 0x7a55fd6c, 0xa1131b74, 0x65094b93
  .long 0x7f668d32, 0x6ddde44, 0xb554bed0, 0x1e3fc289, 0xd5933666, 0x261a7e4e, 0x449a7cb2, 0x49288598
  .long 0xe6b86313, 0xb223d608, 0xcbdf132e, 0xec3a5266, 0xf01902f2, 0x7d8b9011, 0x56b8525, 0xb3f77197
  .long 0x5c671900, 0x396fc1c1, 0x55d0d830, 0xca7e6d7d, 0xc571499f, 0x9d922bbf, 0xf13fbee7, 0x7e665e75
  .long 0x87e80282, 0x5543f626, 0xee574574, 0xbfec339b, 0xe71e0c4c, 0xbbdf04c1, 0x3147e90d, 0x9b40f88
  .long 0x4791a40d, 0x35c87c6c, 0x6f0974bc, 0xcd977e77, 0x206dd94, 0xfce1d81b, 0xf79f2303, 0xd07fdda
  .long 0xb99d0075, 0x424602a8, 0x237ddc42, 0xad0a2ee0, 0xbbab3fa9, 0x329a85e1, 0xbf76f36d, 0x9a75b9f0
  .long 0xb971f359, 0xa0ad13b0, 0x3e8a0b24, 0xfc35f1fe, 0x78d0ee43, 0x5bfcefe5, 0x8dc5e11, 0x66fd79a
  .long 0xf26af534, 0xea7d6650, 0x54546134, 0x332415c6, 0x386fa22f, 0xcc346a3c, 0xd5750bbd, 0x5b0747d5
  .long 0xf1b33387, 0x9196b44f, 0x31243dec, 0x284d239, 0xb93a4393, 0x38ea03fc, 0x31ceef9a, 0x3c28f555
  .long 0x3dc6462d, 0xc3df4cea, 0x33e01265, 0x7b777421, 0x1d26ea4f, 0x23d95e55, 0x1210a1a3, 0x301d0851
  .long 0x9dded89e, 0x27c5cf18, 0xa84aa17d, 0xc3f03924, 0x2bf16590, 0xd3eae8ab, 0x33c3107f, 0x1af5d51b
  .long 0x78055578, 0x43cd3a5a, 0x73ce2b46, 0x295fe6dc, 0x7ae75e7b, 0x8a111a3f, 0x8037162d, 0xc2f864e
  .long 0x6546f328, 0xc3d567a2, 0xf2a5581d, 0xc2aa642b, 0x148dd07, 0x5914b5a1, 0xa05f224c, 0x4a63e7e0
  .long 0x6e3be747, 0x8a4e439f, 0x5d4d4529, 0xa840a402, 0x7d69d60f, 0x2026fb2, 0x23158a8e, 0xfb5a3af5
  .long 0xb0453b32, 0xa3d8eedb, 0x3b4f1d66, 0x69447206, 0x6ea79e7f, 0xe2ca1b8d, 0x4296620b, 0x764cf574
  .long 0x293f9a76, 0x79516c6e, 0x4c621df7, 0x30035b7a, 0x5389eef4, 0x280843d0, 0x89c28cc3, 0xc7295fbe
  .long 0x68f2bf38, 0x8eb173a2, 0x761c8e53, 0x149efe9d, 0xf946e1d1, 0x156702d1, 0xb0e5885, 0xfff6c1d7
  .long 0x90dac20c, 0x2febfc9b, 0xbd22f8e8, 0x24b4f268, 0xf071e79b, 0xbd142978, 0xe6147bf6, 0x78a35f6b
  .long 0x290a2fdf, 0xdf28d5e, 0x373ac956, 0x2f653a33, 0xc50af958, 0x8f25d24f, 0x5c3b0560, 0xc212cb25
  .long 0xf5b00ac, 0x471fd477, 0xc8b8cd5e, 0xf9a52947, 0xb1573ffd, 0x65677bb9, 0xc7d59f58, 0xfb986219
  .long 0xa8dd466e, 0xc824280, 0x30e8f268, 0x4333f986, 0x6a05a6, 0xa8f8f723, 0x735e53d3, 0xd64c722d
  .long 0x9f, 0x105, 0x1b4, 0x1b3, 0x1a7, 0xdf, 0x195, 0x131
  .long 0x5, 0x161, 0x1af, 0x117, 0x42, 0x1e1, 0x10a, 0x2
  .long 0x147, 0x1de, 0x1df, 0x189, 0x188, 0xa6, 0x1bc, 0x156
  .long 0x58, 0x53, 0x197, 0x197, 0x63, 0xab, 0xdb, 0x1a9
  .long 0x2b487699, 0xe6fd6fee, 0xdbc030cc, 0x9003976, 0x661e194d, 0x15811d41, 0x4d147e8a, 0x8b0bfbd5
  .long 0x33f6c6e3, 0xc8d6941e, 0xb979f41b, 0x8a6e1a51, 0xcd31bbfd, 0x1d04d958, 0xd4454394, 0xf8d362b8
  .long 0xc1b02b0c, 0xd19d853c, 0x3a9af946, 0xecaf169c, 0x27e302c7, 0x736adbe1, 0xfaaa71e9, 0xe53c625
  .long 0x7b563cc, 0xdf5ed645, 0xe63bffc2, 0xc6f1554, 0x8d9753df, 0xb8379d2d, 0xe706a591, 0x30ba9530
  .long 0x3e34707c, 0xdd14ee0a, 0x63b245ad, 0x6e5cc944, 0x430841df, 0x27ac63cb, 0xc89aeda2, 0x2e68b3b7
  .long 0xf28d4ee5, 0x67a95f6d, 0x14dd76da, 0x723a94c1, 0xbadb5c37, 0x4da39688, 0x933b666f, 0x66cf4d14
  .long 0x6e48f530, 0x1bfa469d, 0x52eebef5, 0xc8f19441, 0x4741607e, 0x54bae589, 0x30a7f714, 0x3ab28f87
  .long 0x709bd148, 0x84fa475b, 0x26ca2507, 0xd7c2b2b1, 0x4dff787d, 0xebb46626, 0xdf7239ed, 0x30d0f1ae
  .long 0xe1a7a428, 0xaa20d813, 0x5de7cc52, 0x7919ef92, 0xb3ad1af3, 0xea8bb831, 0x74105938, 0xf2d7eb42
  .long 0xd2bd3af7, 0x194fb5b4, 0x4876f2df, 0x13867f7c, 0xf944ceaa, 0x20c85647, 0x8ccd9c14, 0x482cb181
  .long 0x3ef9b491, 0xe9ef2b21, 0xe6d09364, 0x6d70bc94, 0xc05e5521, 0xaa341b41, 0x35eec35c, 0x369e4169
  .long 0xe005602c, 0xa307588e, 0x1f02ee8e, 0xbe8c974e, 0xc8be4daa, 0x94ffe893, 0x4108284c, 0x714d8b79
  .long 0x40f30b10, 0xf6ebc8b6, 0x95a5eaf5, 0x88c29a7, 0x5dc879a3, 0xd212099f, 0x6b01a0fa, 0xa98bacf9
  .long 0x6f5b479a, 0xf0ce8816, 0x8ab8d52e, 0xe115b4b7, 0x2ccbf41f, 0x870fe43a, 0x62979cb8, 0xea5abe08
  .long 0xc863df8a, 0x19ebf2ca, 0xd96bfc16, 0x52b5398f, 0xa58838c4, 0xa932214a, 0x3bd55719, 0x8175c10f
  .long 0x8b66e16d, 0x104ac6b, 0xf68407c9, 0xaf313574, 0x586a2372, 0x4596fc14, 0xc8187451, 0x8e39bc42
  .long 0xfed3e0a8, 0xdb7cf0a2, 0x64cb2d49, 0xa0d94006, 0xfea05213, 0xa308a7da, 0xcd32c9ec, 0x8543241c
  .long 0x4e665b5c, 0xa26303eb, 0xd4062fa2, 0x52a1d657, 0x22b48695, 0x92f3ba73, 0xd0c3481e, 0x2df9e47c
  .long 0x80bf9d0c, 0x1502b526, 0xa3744f18, 0x2d00fc1c, 0xe91a5e1, 0xd062ae36, 0xf921b503, 0x1ab8cc8e
  .long 0x2c813576, 0xd52c95df, 0x23334dc0, 0x5cfb98d8, 0x1f0537ac, 0xf3692fc2, 0x863d4487, 0x4de17f92
  .long 0xec4c6280, 0xa489573f, 0x74b112f, 0xb7713302, 0xdadfdd35, 0x8f177ff3, 0x1449ca8e, 0xa09dcb6c
  .long 0x8f6851eb, 0xa7a4c921, 0xc78accbc, 0x57db36b9, 0x53cf80af, 0x712deaab, 0x3c4d5658, 0x15ff5f4e
  .long 0x3dc26d71, 0xe80343a9, 0xc70a7c15, 0x915a5b6e, 0x378b5952, 0x884b611f, 0x9a45fdb0, 0x19b625a5
  .long 0x36fb1c19, 0xeca77288, 0x75f733ce, 0x3ed48145, 0x9ad4663, 0x21ee1816, 0xc037c0dd, 0xf85e6aa7
  .long 0x3c73dfa5, 0xb21fe3fd, 0xac9a6ab7, 0x7d38a4af, 0xbb422bc7, 0xc8c48111, 0x881804db, 0x8b01490
  .long 0xcbf902f0, 0xa63c194b, 0xd6bb454e, 0xbd6e5751, 0x93b219d3, 0x1049fc91, 0xbacfc0, 0x824a4674
  .long 0x15ec4e89, 0x2640267, 0x89bc019c, 0xd9b4360d, 0x9c197b30, 0xad26a3dc, 0x4c27dd39, 0x1cb3e70a
  .long 0xb80ecf30, 0x5a5559bc, 0xb51f0ad6, 0xf4c14376, 0xe87fc020, 0xb56659a3, 0x1fdb1ea9, 0x92fc56f4
  .long 0x53289966, 0xf806ada9, 0xb7d39392, 0x53a25215, 0xeb854c71, 0xc40a207e, 0xe72169d2, 0x3ee1ebbe
  .long 0xf6eac925, 0xf62b089e, 0x16aa0af8, 0x1c21e7f5, 0xa821dd80, 0xc0746a6f, 0xc7efc36a, 0x70916720
  .long 0xf256f5fa, 0x41b3feeb, 0x630ede4e, 0x55756cc, 0x6a14d5bd, 0x1589a8ea, 0x733d9a4b, 0xac9593f7
  .long 0x319af0, 0x54368f49, 0x2dd0ed80, 0xa17df045, 0x9db3e958, 0x86fba450, 0x2917ba49, 0x666d63cd
  .long 0x36eb6c28, 0x7d1ebc50, 0x6a5ea954, 0x738cc288, 0x8158ab83, 0xc3315e94, 0x71ea6279, 0x8ab61757
  .long 0x35a08a68, 0xd9a2a2dc, 0xb5b51962, 0x338e6650, 0xf1252bd, 0x2e5ff24d, 0xc5931f94, 0x2b10e55f
  .long 0x109099a1, 0xb47049aa, 0xa0a7939b, 0x441872e2, 0x635508b6, 0xabd7b426, 0x534a9bb3, 0x443d78e8
  .long 0xd83d33b9, 0x2bd528fc, 0x5985986, 0xdcbb1b1d, 0xf39f0d3d, 0x80258b9a, 0x49531996, 0xb6e596f1
  .long 0x2bc9ce7e, 0x6fececf0, 0xfd8d467a, 0x430f903d, 0xcb52cd01, 0x10895b28, 0xb11ee0f6, 0x4b7bc066
  .long 0xaaff2cad, 0xed27e93, 0x4c849dfc, 0xfd73269e, 0x725ab267, 0xc9d1b780, 0x89d2d717, 0xb6d3416f
  .long 0x69867b8f, 0x2d0e7453, 0x2a2c7c7e, 0x1359c113, 0x149c41f1, 0xe84df560, 0xc7fdbf0, 0xdd05ba8a
  .long 0xd3b127cd, 0x603925e7, 0xb803876e, 0xe40a2a04, 0xfc406e0a, 0xb4c66d44, 0xf730f1fd, 0x4d1b838a
  .long 0xd9eb6993, 0x4d43554b, 0x4daa7ea, 0x1bae38a4, 0x69ff2ae4, 0xf0bdfe58, 0x12165f1f, 0xbb72048b
  .long 0x5a7ba68e, 0x57595f41, 0x3b7b8a21, 0xfa021f16, 0xf7a06a06, 0x62465ba5, 0xb4cccf83, 0x50954c82
  .long 0xe23e5051, 0x5a493fcb, 0x64f0445a, 0x388a3b66, 0x9bae9a46, 0x99c20fce, 0x22dd67e9, 0xba819462
  .long 0x289f9696, 0x80cf0e11, 0x751e7b8f, 0xa4983c83, 0x36834584, 0x8d0c4626, 0x7c023ae4, 0x316cc7
  .long 0xe36d0ed6, 0xd6f6cef0, 0xcc63579c, 0xde29646e, 0xc25a7c02, 0x2354609e, 0x4021e5c9, 0xd2bc4a0b
  .long 0x6d3cec6d, 0xf6c8ddcb, 0xd20b8eb6, 0xbb375952, 0xc9509c87, 0x65e5a9f6, 0xf701f676, 0xe4604966
  .long 0x5a2f2792, 0xa55842b5, 0x6443bb42, 0x39e9ad3b, 0x6a4564fa, 0x6819c47, 0xa2d56eb7, 0x103a07ba
  .long 0x1dbb6e44, 0xd5289f52, 0xff74a52c, 0x3a56c03, 0x2c31005e, 0xf88cda0c, 0x5d6ffa2a, 0x3e3adfcb
  .long 0x304a3c9d, 0x42a7242e, 0xe9dbd712, 0xa12a35b6, 0x4c9829b4, 0x1b13b8f4, 0x5a2ca1e5, 0x6d3ee3f4
  .long 0xb61657aa, 0xe2710e21, 0xe676c2e2, 0x506c9758, 0xe38d3aa5, 0xad5f2315, 0x81e9983b, 0x5e022885
  .long 0x6e46183f, 0x4ea4a39b, 0x53f0d24b, 0xb37e0f4b, 0xc40ec43d, 0xec6ae092, 0x848deacc, 0xe991f065
  .long 0xbebfe1bf, 0x38b907bc, 0xe55b943d, 0x63c1f2d4, 0x10b1946d, 0xa9c96ee, 0x97d6198c, 0xa52ecb23
  .long 0x7b643230, 0x76bae1fc, 0xbd735373, 0xfc818c07, 0x54d8df35, 0xff11f750, 0x492f9e9, 0x48d674fb
  .long 0xc70e8c37, 0x55283be8, 0x9df8bb5b, 0x6f2d21de, 0x4c857eb5, 0xa38ae55f, 0xf70dd36b, 0xb9bbf159
  .long 0x47db1d3f, 0x2979a611, 0xf7ab9bd4, 0x32b94da4, 0xd51c8cd1, 0x459c9547, 0x5ee72b2a, 0x7846575f
  .long 0x8cef9c9c, 0x686e4459, 0x1fa7f2a, 0x5e9317a5, 0x51c91fc5, 0x64347255, 0x36480499, 0xe8e8834b
  .long 0xd80c7192, 0x91814324, 0x579b95ff, 0x6c14a9c2, 0x889d3357, 0x6177aed3, 0xc04bd82b, 0xb62397a3
  .long 0xe1c65d0e, 0xa6422430, 0x78a63e9b, 0x3a00d075, 0xd1802c92, 0xe7754583, 0x9b9bbe1a, 0x8819bdf7
  .long 0x74ad2761, 0x50dbd1f7, 0x73ebf70a, 0xdb4c0257, 0x8c4a2bbd, 0x99c515d9, 0x1d053843, 0xc90633e5
  .long 0xd1192e91, 0x928bca82, 0xb106141e, 0xe29f5648, 0xede50438, 0xe7f9f1a7, 0xfc25d58b, 0x3f973710
  .long 0xa05c1207, 0xe6bbc9b1, 0x9e4f7ae4, 0xbad29d85, 0x53888aea, 0x78b2e8c1, 0xeeb2d7a0, 0x5d95f652
  .long 0x2414c1f8, 0xa3ce1346, 0xba9ec287, 0x9b0ce0e3, 0xe658c812, 0x346626a3, 0x9eb1fd60, 0x4dba3cbc
  .long 0xb29afbd9, 0x2de6ffcb, 0xd5de6ce6, 0x70c5ae51, 0xa19106bc, 0xe535d30b, 0xe59bd58c, 0x3503b351
  .long 0x1f3e46cd, 0x5eeb3d61, 0xc1578b87, 0x67f9f0df, 0x2b7bdc98, 0x262958ab, 0xd741f42f, 0xbea46199
  .long 0x150, 0x9f, 0x62, 0x3b, 0x4, 0x7, 0x92, 0x23
  .long 0x1bd, 0x18a, 0x15, 0x43, 0x113, 0x43, 0x129, 0x96
  .long 0x19e, 0x1cc, 0xdb, 0xa6, 0x199, 0x1b4, 0x1d8, 0x8e
  .long 0xa0, 0xe9, 0x194, 0xc8, 0xf3, 0x18d, 0x11a, 0xf5
  .long 0xd318b0a7, 0x62e14f1c, 0x8b68194, 0x82b1ae18, 0x52bea2be, 0x10f43755, 0xd5ff8694, 0xc9d3fe86
  .long 0x341c4d5b, 0xd37766bf, 0x9489586c, 0x739a36d9, 0xafa58d8c, 0xcbeab5bd, 0x94878bb6, 0xaeecc2b2
  .long 0x17caf4f4, 0xc1f14572, 0x2ca7f2f9, 0xf9a9779b, 0x4ff2026f, 0xed41096, 0x52f3d3af, 0xe2d4665f
  .long 0x6b8c497b, 0x11983979, 0x6aba3304, 0x6f754ca6, 0x51b5acff, 0x415a2b51, 0x8df0aff7, 0xfaacc290
  .long 0xa5adeccd, 0x1fc57882, 0xbcaee881, 0x6040e461, 0x86efb99, 0x6483275f, 0x6ac940d0, 0x686e399f
  .long 0x42d6450c, 0x4a813774, 0x93b5b50, 0x58582f14, 0x77165bc2, 0xe2857ea9, 0xccf341a3, 0x6a9bbc05
  .long 0xa03736b9, 0xf79cd1ba, 0x816475ed, 0x254c58cc, 0x2cf785a9, 0x3ee0b1d2, 0xf8a7e8d, 0xffe05e5a
  .long 0xa168267a, 0x78ad9a7e, 0x4e8b1b52, 0xe6aaf069, 0x577d8cc8, 0x55d3ac95, 0xfba30ba7, 0x94593c46
  .long 0x29e037f, 0x5d03eae7, 0x6c42fd27, 0x2155cbe0, 0x9c3156e1, 0x45ad9c5, 0x8ee4c211, 0x22a31b66
  .long 0x1156843f, 0x4ab75052, 0x4533462a, 0x8c584d78, 0x8c400953, 0xfc4dd78f, 0xc75f4240, 0x1b6401e7
  .long 0x3e9e8e59, 0xc663d72d, 0xc0f91d2d, 0x11eb4a1d, 0xb8884fe9, 0x6df74b7a, 0x6b92db38, 0x773ad8bf
  .long 0xc948c098, 0xef31edf7, 0xa91016fb, 0x8e8a8b9e, 0xdbe97b78, 0x418321e0, 0x322f4c3b, 0x3449d9d4
  .long 0xbbfee65a, 0xab45b9f8, 0xc72464d8, 0x5cffc4e5, 0x81d54da3, 0xcbb7cb0e, 0xc04646a7, 0x31eb5a4a
  .long 0x3d3a942c, 0xe814c869, 0xac03709f, 0x1036c950, 0xabd454bc, 0x6ff83b03, 0xf6b8c1c5, 0xee500cf3
  .long 0x2d0defbf, 0x775891cb, 0xba5deec8, 0xed422072, 0x3c5b2db0, 0xa79c6250, 0xdee16593, 0xd14a1db7
  .long 0x45e4c515, 0x9b82bbe1, 0xc141743b, 0xaf610a5d, 0xc70f7c8b, 0x3066756f, 0xeb8595d1, 0x320df23
  .long 0x45be8e6f, 0xedeca907, 0xa8856192, 0x3aa6635e, 0xf7c41b7, 0x3624fa43, 0xd95ed6f4, 0x689727e9
  .long 0xafb8ce1b, 0x7f933e12, 0x307e5164, 0xd50ddb14, 0x52a25613, 0xed1fc075, 0x2ae57809, 0xd9e1c293
  .long 0x944e97bd, 0x1cd4a1ea, 0x498f1231, 0xff5f27d4, 0x46191c9d, 0xbfa9c5aa, 0x7d84633a, 0x7f52614b
  .long 0x988a3205, 0x5c8b791b, 0xa2005c6, 0x21a7ae57, 0x1ea6d938, 0xb3375f09, 0x7d61e874, 0x1ab29c4f
  .long 0x7d304f52, 0xf2675ea7, 0xc8b9ed87, 0xba0a7f96, 0x78714bce, 0x400b5c01, 0x461b4927, 0xf6b590bd
  .long 0xaf7024c3, 0x94cba42e, 0x65a96711, 0xf7e71f1d, 0xb5f9f5c3, 0xd7130d98, 0x1da9bd96, 0xb4d7638
  .long 0xa529b86b, 0x84035bd7, 0x5a14e38f, 0x1ac9ea01, 0xb3b2526a, 0x61ae12aa, 0x3e472232, 0xb1dc5931
  .long 0x94a2f463, 0xaf5f2776, 0x2f59c9a2, 0x9ddc3174, 0xee49de27, 0x9392cf37, 0xe6256906, 0xd36df347
  .long 0xf2c2ab92, 0xbdcc5962, 0xdcbbef9e, 0xb6ccb921, 0x4b02d1c7, 0xb2851bcc, 0x6304f9a2, 0xc9710ed0
  .long 0xcb10803, 0x49dad45c, 0x7c9af1c9, 0xbba67777, 0xe39f462c, 0x97bed7f5, 0x14d1fea7, 0xb635680b
  .long 0x767af3d1, 0x4b3b290c, 0x29681bf3, 0x7f931d34, 0xa856e2cb, 0xc5faa8eb, 0x135728ab, 0x9826debe
  .long 0xeb5cc61f, 0x5765f57b, 0x59094816, 0x891c3f3b, 0x6b9fa844, 0x7d08ebc2, 0xd7f940a1, 0xcebb24d0
  .long 0xffb5979, 0xbc8267cb, 0xdd0bc294, 0xebfa1a53, 0x29706ea, 0x4c796bcb, 0xce255660, 0xfb78ac15
  .long 0x98acd0b9, 0xed5d4c93, 0x9e55be2d, 0xc7e8e82f, 0xccdf9be6, 0xa6b3598d, 0x353ae6da, 0x6679c28a
  .long 0xf9c84f4e, 0xd38d5b25, 0xdf3eb0ae, 0xb992691, 0x357eb904, 0x4b8b4625, 0x50a61a5b, 0x28650910
  .long 0xdfba3905, 0xde29ba12, 0x567a0805, 0xe84e59fc, 0x24eae669, 0x9e781f41, 0xf95c80b8, 0x7e2dea82
  .long 0xc1f10006, 0xcee4628c, 0x8682d81b, 0x92e4b3bb, 0x52899e10, 0x48cf4de, 0x6d4955a8, 0x2a5d9424
  .long 0x6a4d0648, 0xcc5defb7, 0x15ded1dc, 0x458f5ec7, 0xf2624523, 0x9976b673, 0x937c71ad, 0x4d541a65
  .long 0x57cfe0f5, 0x565a8020, 0xb0869655, 0x561592e3, 0xe0cf38fa, 0xf47215d9, 0xf8fa552, 0x4bbc47df
  .long 0xa7c6f40c, 0x9f567e09, 0x81319752, 0x1ef3f3ca, 0x1b1b864a, 0x824bf740, 0x5cb9b8aa, 0x36f7865a
  .long 0x709cd30d, 0x3409481, 0x3b7c493b, 0x1648c5b3, 0x5bb86c0c, 0x81a12a48, 0x92c9073e, 0xf67bd321
  .long 0x9f250f0f, 0xc0c0a174, 0x27dd7c94, 0x5fee6d17, 0xa59d8945, 0xa4b55298, 0x1def8298, 0x70237835
  .long 0xf546fb09, 0xa33928e0, 0xad88a65e, 0x89ee7f4d, 0x108a80de, 0x778424a, 0x6ab0f9fe, 0xaf12765b
  .long 0x187c2850, 0x1b79ac07, 0x27aa4edd, 0x9ffcfc16, 0xcb501be8, 0x7e4b3925, 0x81b9b6db, 0xd8e0aca2
  .long 0xbbe73ab1, 0x920f718e, 0x74ed51f4, 0xf253ef24, 0x6031d937, 0x94dd8f36, 0xd923e64a, 0x4852ddd6
  .long 0x88d3f8d8, 0xffe66595, 0xd961aa6a, 0xb25994ce, 0x29fd67fb, 0xd8e2c388, 0xe727567, 0x55663f26
  .long 0x60faf8be, 0xf316ae47, 0xd3e79573, 0xa760f515, 0xfeb1ba61, 0x55589984, 0x5042cdf9, 0x4bf05652
  .long 0xc117a039, 0xccbc2126, 0x6a99aca1, 0x427eaf48, 0xf73a4b94, 0x40e8b767, 0x44a244fc, 0xecdeb0d7
  .long 0xc9044c2b, 0xd8abf9a1, 0xc17aa357, 0x15c7f85d, 0x683ffb2a, 0xede0ece3, 0x1cc73f78, 0x71aee883
  .long 0xc2d0c9c7, 0x960199ca, 0x14aaab80, 0x722dea0d, 0xcb73e0fc, 0x4faf8517, 0xb29624ac, 0x8e3891f2
  .long 0xf957c458, 0x4a00eec0, 0xead5c808, 0x50a4886, 0xd0eaa4b, 0xe10edda5, 0xc1f91c31, 0xf2d00380
  .long 0x555544c6, 0x4e94e1b4, 0x6915310c, 0x62afa67a, 0x69a04b82, 0xf0a07c58, 0xc687e524, 0xfb8a10b0
  .long 0xa4f89400, 0x3fe766af, 0x474bc7d3, 0xb840b4a, 0x7a4f55ad, 0xb5f4dfa4, 0x5b6e7ac3, 0xf57c623f
  .long 0x7b946283, 0xfa64f8b9, 0x3480dd63, 0x797d6155, 0x97db2503, 0x7d8927be, 0xd8690157, 0x2f87494a
  .long 0xba4dd206, 0xad6fce4e, 0x1ed37646, 0x21ee10ab, 0xb4e7088, 0x3dae83, 0x54754985, 0xdbdc2390
  .long 0x7dab3cec, 0xfbf15d26, 0x3794adba, 0xeab3d500, 0x3066e9db, 0xe863fdaf, 0xb3cece60, 0xb297d2a9
  .long 0x30278bbe, 0x9c4a6d25, 0x3a9111f6, 0x31f58503, 0xef08256e, 0xd2e5d06c, 0x8ca70bc0, 0xf18eaf94
  .long 0x146b621e, 0x89e9fafc, 0x84697c5b, 0xee329130, 0xe8cdd904, 0xb2a7908d, 0xc6225bea, 0x1a66d7cd
  .long 0xd87b8e17, 0xb98497b0, 0xb7481ebf, 0x4549a164, 0xe87dc8f5, 0xbf01d3d3, 0x4be9fa45, 0x1f97dabd
  .long 0xf7f3067b, 0x1cdf457f, 0x151aab18, 0x1208e9b8, 0x5a286363, 0x843d21f2, 0xd3289000, 0x787a51ae
  .long 0x852f1e13, 0xc6ae5a3a, 0x68139c55, 0x27d6519e, 0x8d75002e, 0x61420ac6, 0x6164be3f, 0xf06c76d8
  .long 0xc3b076d5, 0xf9a4de60, 0x2d23204, 0x5ecf1dd7, 0xb06fd385, 0x4b6a9b4e, 0x35b6000d, 0xedddfbb4
  .long 0x569b036d, 0xf15bfe78, 0x1eb5ce16, 0x7da44712, 0x91b02dfb, 0xd962fcbd, 0xe2f952a0, 0x2fe61f5e
  .long 0x8a241bd6, 0xa361984, 0x83b1ed02, 0xc713764, 0x6d853390, 0xde1ec8ee, 0xf316f90a, 0xbf38a080
  .long 0xdd43def3, 0x7d1881bc, 0x2b13d8f5, 0xe5462953, 0xea6b5eb4, 0x9a8c63c8, 0x2f7de464, 0x9d50be0a
  .long 0xddb8fda2, 0xd7ed9f9d, 0x2163cfd0, 0x8094981d, 0xcf4190f, 0x78f60765, 0x65425389, 0x5223b101
  .long 0x4c9be0e, 0xf6a1c68, 0x7b3a8f83, 0xcef1b0bc, 0x5c5e8e26, 0xcc1c4e83, 0x44920f89, 0x2b109d5
  .long 0x16d1b9db, 0x2aa04845, 0x4896a212, 0x19f08d6c, 0xf3e1dfb5, 0xffd38eb6, 0xb77d959d, 0xf899788c
  .long 0x99, 0x58, 0xb, 0xf0, 0x124, 0x11c, 0x123, 0x1a9
  .long 0xdb, 0x14b, 0x1fb, 0xaa, 0x1b, 0x56, 0x67, 0x54
  .long 0x1d1, 0xea, 0xf2, 0x128, 0x9c, 0x134, 0x74, 0xe7
  .long 0x1ea, 0x7a, 0x31, 0x41, 0xe1, 0xbf, 0xc7, 0x3b
  .long 0x9d77241c, 0x359f1f3f, 0x46385db8, 0x3cd8cd36, 0x1b493d47, 0x1bffb8c9, 0xb145ec9d, 0x6b1b8caa
  .long 0xbaced5ba, 0x22c04f2d, 0xd7f4bdce, 0xdbcead20, 0x368b4c0a, 0xf361d82a, 0xcc43bddc, 0x9fa247b9
  .long 0xcdcd4f56, 0xad54d516, 0x1300ec97, 0x2ecb8084, 0x40bafb, 0xb450ad1a, 0xfaa3debe, 0x80653ded
  .long 0x23012aad, 0x2a574e6, 0x98e3e9a9, 0xfccaa8b9, 0xa02a86a6, 0xab1fcf3f, 0xcd836c51, 0x9426051d
  .long 0xef8ad6ce, 0x91cc6fbc, 0x252fe93b, 0xb7e3dd18, 0xc7d261eb, 0xccfcf006, 0x254e1ce4, 0x1772c6de
  .long 0x49626a6c, 0x4d288a, 0xdc2f889c, 0x6dd81418, 0x2137eb89, 0x33dae546, 0xea42844b, 0x96412b9e
  .long 0xd18c9491, 0xe92c907a, 0xd4b7f073, 0xee0af633, 0xc237db33, 0x63e393ea, 0xe9fb9243, 0x7b7f7ac8
  .long 0xa23175b6, 0xc28255ca, 0xe027e044, 0xbf832fbb, 0xc21ab773, 0xfb779711, 0x12b87475, 0xd61cb592
  .long 0x8d2aef6, 0x9f406961, 0xa4f66f32, 0x79e4bdb5, 0xd946719d, 0x614c7b79, 0xde3958d5, 0xac07eb5c
  .long 0x8259b31e, 0x8ce5d220, 0x9f274f48, 0x7b316a02, 0xe10287dc, 0x8159a9f7, 0xd4c677aa, 0xd95bd24f
  .long 0xa54f95ab, 0xe75b3da4, 0x7e6a89ec, 0xa52fc251, 0x91903877, 0x4f4c2c1f, 0x9ed9052, 0xab99d0e7
  .long 0x24d72789, 0x1f3eaf03, 0x73dd7502, 0xfadeaf95, 0x69959ac7, 0x8b982ae9, 0xeeda8417, 0x8bd53225
  .long 0x3032e290, 0x7c94321d, 0x6a05bdea, 0x5774aff, 0x7c61755b, 0xcc95400f, 0x95bcaa3c, 0x7bd13ab4
  .long 0xb95f05a7, 0x69fed29b, 0x2018b59d, 0x9e32e07d, 0x220e96c7, 0x2fc80d19, 0x2036d467, 0x64ef5d09
  .long 0xb0180a3a, 0xf50291ff, 0xb98f28a2, 0x58b085ef, 0xff6c1009, 0x42e77730, 0x4f7f8b01, 0x972c0e10
  .long 0x7b630549, 0x357fcdb5, 0x1cc16db1, 0x1779b0ad, 0x9dd72cbc, 0x95c157ef, 0x5cdee95b, 0x8d56c1cd
  .long 0x1f1883a6, 0xab678070, 0x13887a90, 0xfe103285, 0x5f3d6152, 0x996a537e, 0xada4c1a4, 0x22bac538
  .long 0x4543e6a, 0x9d7b5115, 0x145ca171, 0xe2a5a4bd, 0x15e22d53, 0xdf6a622b, 0x4ce20f6f, 0x3a8b272f
  .long 0xf7e504f4, 0x448afac8, 0x783fe07e, 0x9f451bbc, 0xe8b53021, 0xf7b13dfd, 0x4f82bc37, 0x7cd8163d
  .long 0x78941755, 0x6fe6a803, 0x4f1d7a82, 0x170a84eb, 0xb3abfb6, 0xf760681c, 0xd5a0a906, 0xde4fb018
  .long 0xe1d9b399, 0x81efd959, 0x2324b30f, 0x86d03580, 0x35f8052f, 0x8ae9a6db, 0xff58834d, 0x7caa75a9
  .long 0xb7b68ffc, 0x869990d7, 0xa17ab4, 0xbc4503c5, 0x522957b2, 0xa8e7ac8d, 0x9876581f, 0x565660
  .long 0xc8f45edf, 0x58202124, 0x29ed3dcd, 0xc2440747, 0x7765a532, 0xb1dab88, 0xf9b567f9, 0xae107008
  .long 0xadd4f58d, 0x7f1768da, 0xf6c46043, 0xfe823b46, 0x92f81a69, 0x8301fcff, 0xe1f0cda8, 0x560c6d7e
  .long 0x1c9585b6, 0xd9842717, 0x768363ab, 0x31a4353, 0xcde5deb5, 0x96174e44, 0x6fc92a3d, 0x83ca3734
  .long 0x9d782804, 0x62123de9, 0x1143bd5a, 0x4c4fee8b, 0x6ba6804a, 0xefae00f9, 0xcc69c9ad, 0x447ad91c
  .long 0x3fc1a3da, 0xc118dcad, 0x9124bee5, 0x7128d32a, 0x421a26eb, 0x1634b2ce, 0xcc50254a, 0xe080af0d
  .long 0x7e877fba, 0x886580cc, 0xa96777b5, 0xf7747f5a, 0x7d02ce06, 0x5a456e3b, 0xe867b1c7, 0xe1c55b2d
  .long 0x1306c9a9, 0xb428f6fb, 0xd0cedcfb, 0xcdd1172, 0xbaa75da, 0x9e2480, 0x32898db3, 0x47c941a3
  .long 0xe95a99e5, 0x827fe3ce, 0xef25c120, 0xeb9f84d9, 0xa279b952, 0x5e18e90d, 0xa8b9625c, 0x40a67f2f
  .long 0xbbdffaa2, 0x2416a6b6, 0xc20cb1c0, 0x65cf609f, 0xc4a926b9, 0xb9376773, 0x99d35dc0, 0x95f0efc6
  .long 0xb437aa25, 0x8e43058, 0x8560c07d, 0xf6f93b6c, 0xb1f94d1c, 0x836117ac, 0x66ec6061, 0xe0809795
  .long 0x98eef9e, 0x8d386de2, 0x45607564, 0xc557f51f, 0xc40c796e, 0x548c3044, 0xac8f6d6d, 0x359173c
  .long 0xe30c2929, 0x46088b24, 0xe312403e, 0x14caa289, 0x62bc91db, 0x81c368a9, 0x3a57d50, 0x79bf0a3d
  .long 0x78757c56, 0x42a92537, 0x63d1c1ad, 0x5bdda48d, 0xc85105f7, 0xcc169573, 0x3024e351, 0x8e120d11
  .long 0x66ee1614, 0xcff0a729, 0x4d22c580, 0xddad996f, 0x99c7016f, 0xb96db9a2, 0xebea0c64, 0xa89caa92
  .long 0x70991e20, 0xa67c47dd, 0x75e5d777, 0x17eb279c, 0x38faf9c1, 0xb3579a72, 0xc1d9db98, 0x7d456aba
  .long 0x16e8aa0b, 0x84f5a66f, 0x4cc051de, 0x960d16cf, 0x61e5bd7c, 0x7b787dd4, 0x655ebadf, 0x65261b2a
  .long 0x212ca5a8, 0x42e2003d, 0xaaa10ddb, 0x6c02b3a, 0xad7f9482, 0x83be4ad9, 0x678a7b51, 0xe422f952
  .long 0x642048d4, 0xa68d601, 0x209faabb, 0x8253c43f, 0x652be768, 0x13608741, 0x67b88e6e, 0x6cbf5295
  .long 0xc972c291, 0x7dfdd6ef, 0x8ab61f8b, 0x6196a744, 0x6ded8362, 0x640359d5, 0x98a1f0e9, 0x99223fa1
  .long 0xa470e9ed, 0x6d7eeb42, 0xaf50a29e, 0x4e928f5f, 0xd9d6b923, 0x640cebd2, 0x54c58e1d, 0xdc76dcf8
  .long 0x2739e2e9, 0xd4b950bf, 0x3a4b2fe4, 0x951dee2d, 0xa962f5dc, 0x80176742, 0xde5b7f66, 0x28c4b785
  .long 0xfc799334, 0x2463fafb, 0x6bffe029, 0x75dc35d4, 0x3dde5cf3, 0xe5a48a6b, 0x8d77d526, 0xc63df32d
  .long 0x5da42ddd, 0x6e9b7c1b, 0x3f66d9b5, 0x43654b8c, 0x1b141ed5, 0xa6a9eb6d, 0x6f5b3f4a, 0x6eeb71a3
  .long 0x4c012d26, 0xe9c82530, 0xbf53a9b5, 0x961529f5, 0x2de0a38f, 0x559405ad, 0x3b5d22b6, 0xaec7d694
  .long 0x124a8a62, 0x5345ae13, 0xfae26a62, 0x6be2c850, 0x9984e65b, 0xb337f3d6, 0xde56bb1c, 0xcc4866b4
  .long 0xf2c3ddd9, 0xecb14bea, 0xa3664fd6, 0x2303c3b0, 0x926ff41d, 0x444887d4, 0x610ed366, 0x519f71a0
  .long 0xc496fd63, 0x5bc20ea0, 0x6e16a863, 0x1750f474, 0x51719e92, 0xf3a0ccb9, 0x488262aa, 0xb5b48719
  .long 0x17081576, 0xacfe4483, 0xffc535b6, 0xd7031b2e, 0x69a9a90a, 0xd75c3249, 0xead6aa34, 0x4bade6f4
  .long 0x7cfa7149, 0x8e3574b7, 0xb912d83a, 0xf51bf919, 0x6f5870fd, 0xaa80826d, 0x64ac6c15, 0xae5c834
  .long 0x85f95d28, 0x2873cad, 0xb4024225, 0x49c3e2a, 0xdbcfdeb0, 0xa37cfb2, 0x499dfbc4, 0xed1b0116
  .long 0x1b41cb05, 0x796b0db0, 0x677245a9, 0x33bcc1fb, 0x9dfedd6d, 0x364f4a1b, 0x36035bc, 0x8410951d
  .long 0xf2ba72fb, 0x155cc178, 0x41cacb74, 0x6e1db3a6, 0xfe7b3a37, 0xc319524a, 0x15ab7d84, 0xccf554b5
  .long 0x28dbf77d, 0x2d1780b6, 0x61b7b3be, 0x8827db5a, 0xa5b696ee, 0xd9de8b13, 0x5fd1ee9d, 0x566ea8d9
  .long 0x57a39a1d, 0x55478383, 0x95e6c8d9, 0xa6f08353, 0xc37a2ae4, 0xab2b6244, 0xf109d5bb, 0x7b049071
  .long 0x87500acb, 0x1e6098a5, 0xd360bf7e, 0x4d059c24, 0x943468ba, 0xf5c180cd, 0x4a37df8e, 0xcba44ae0
  .long 0x96952e04, 0xa436fabe, 0xfd83720a, 0xa15411df, 0x57a17310, 0x92f8cdcb, 0x9d388159, 0x617b20bd
  .long 0xf9b838e3, 0x2c5cc8d4, 0xe19bdea7, 0xad711297, 0xf6ad6c3c, 0xdb2982f7, 0xdf401bba, 0xc987e91a
  .long 0xc9379484, 0xd8fba70a, 0xc59ed8dd, 0xed08fb23, 0x356d09d9, 0x5cf85273, 0x21ca8ad7, 0x4056fca3
  .long 0x65c49f18, 0x4bcbe568, 0x670ef877, 0x4c291e7f, 0x7a2f9967, 0xe433075e, 0x4bdabc83, 0x48e65700
  .long 0xb6514422, 0xb68269b1, 0x6fc3c246, 0x7173dd11, 0xecf92847, 0xf8cfb61f, 0xd1b4b16e, 0x9f37f5d0
  .long 0x8ab1d9c, 0xd7c5599a, 0x130599eb, 0x28d34f88, 0x808e2167, 0xadbd85bb, 0xe435351, 0x65cfdb67
  .long 0x1e6e6389, 0xa14f35b2, 0xdb571f52, 0x838e8bb9, 0xe606d8bb, 0xd6128f80, 0x8a2059cf, 0x4ad807ee
  .long 0xd3, 0x13e, 0x1b9, 0x1e1, 0x1e1, 0x11d, 0xcf, 0x108
  .long 0x18e, 0xae, 0x180, 0x16f, 0x1bd, 0xeb, 0xe3, 0x12d
  .long 0x52, 0x146, 0x109, 0x1a, 0x128, 0x12d, 0xd7, 0x1a3
  .long 0x10f, 0xbf, 0x164, 0x98, 0x1d9, 0x185, 0x196, 0x1f9
  .long 0xf4efaee9, 0x8f1b608a, 0xe77e6131, 0xcecf86ff, 0xfd7a57a7, 0x7e342a63, 0xd90ff629, 0x4d92685d
  .long 0x4ca4db0a, 0x1e27186c, 0xaf0e96f8, 0x9a35be4b, 0x93600e3e, 0xd14b61b9, 0xa762a162, 0xf6d9e169
  .long 0x2620fc34, 0x6ca45ad8, 0xe4b608ab, 0x334df25a, 0x86f8b376, 0x8d6ddff6, 0xbd3eaad7, 0x4d6d149
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x48b652fe, 0xd27c21c2, 0x8479f2cf, 0x49c7f31d, 0xa03a374d, 0xa179e3d8, 0x82f64813, 0x994fe6d7
  .long 0xbe8ac7d5, 0xece86fc1, 0xc19c2cb8, 0x6ac3a264, 0x431103f4, 0xf9f87ce, 0xdb0ff045, 0xb71d7237
  .long 0xebbe7023, 0xe96c598f, 0x69bc471d, 0x2a186638, 0xc76fabd9, 0x8b6da1dc, 0x7f721a46, 0xf8c8e058
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0xff80e6c2, 0x827a2bad, 0x124fe422, 0xf00d803e, 0x81bad45b, 0x86a1f7fa, 0x290b8aad, 0xd6363b1a
  .long 0x280767e3, 0x6bde15f4, 0xad7f3fc2, 0x13173dc4, 0x64540cbf, 0x711ac607, 0xa74c2548, 0x125a4fd2
  .long 0xde675e2b, 0x2fa742e6, 0x8d5c4822, 0xc1b1b191, 0x9118bc6e, 0x76e95b73, 0xf9e21e7e, 0xc1e2ad45
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x8aaadcc, 0xa3ea5a0d, 0x69273a91, 0x8ddd1c88, 0xb182c8df, 0xd732faaf, 0x4f5adfad, 0x3c52e01
  .long 0x68a628fc, 0x502aff4f, 0xa2428af1, 0x3c0f7840, 0xf77a7cc7, 0xb74c3c17, 0x90a6c2, 0x6dcf77fb
  .long 0xa9065d23, 0x5f025d3, 0xde06b441, 0xf1172e01, 0x3c11f44, 0x523f3e26, 0x3e7125f, 0x174e348a
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x601f05ff, 0xc51ec76c, 0x12d6ce67, 0xbd2b1298, 0xb3091278, 0xcd44426a, 0xbed07d19, 0xa6090315
  .long 0x676c525, 0x6c1d6ee0, 0xe5fffaa7, 0x2ddf108f, 0x67eb483d, 0x84d183db, 0x1fdc6e35, 0x6bf1a15b
  .long 0x33b4ad57, 0x378e8c50, 0x20c3c1b6, 0x45d356c3, 0xedc04aa8, 0xfbf2623, 0xf3c6f9d4, 0x7601f21e
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x6d17678e, 0x877fc82d, 0x3cca439b, 0x80c51df9, 0xb8c427bd, 0x1026afab, 0xa06219cc, 0xe10cf6da
  .long 0xfce0541f, 0x39da0f6a, 0x45f9b751, 0xf61c77ae, 0x129f518f, 0x71d0a6a3, 0xc54f7c28, 0x8a634967
  .long 0x440d5639, 0x18ccf781, 0xe48a5713, 0xaeb5dc8, 0xf9c1e005, 0x7465b2f, 0xc8e787d4, 0x2af8ffd1
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x802ff8bf, 0x2004f290, 0x67c9d0d2, 0xce2406c7, 0x95cfb1ad, 0x5edf9b8c, 0xb92af52f, 0x73876836
  .long 0x299558ab, 0xd592d009, 0x53021b7e, 0x75f37c27, 0x39ea404a, 0xd283a8f2, 0x6cee9ff6, 0x96eb6ee0
  .long 0x25ad4dc1, 0x6b1b43eb, 0x1597144a, 0x4148e53d, 0xcb4f30e7, 0x9cc0d1da, 0xfaa18126, 0x18c35b2
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x3e89e750, 0x34e49a49, 0x7ed95e2, 0x771bb254, 0xf4505413, 0x6a21a213, 0xd187469f, 0x440b9057
  .long 0x2a8fc63d, 0x93ec860a, 0x8edf556a, 0x6cb5d6cc, 0x42eedb6d, 0x370c2d5e, 0xfe5ce13d, 0xb29dcb85
  .long 0x4a635464, 0x3fe8789b, 0x685dd8f6, 0x11892ff2, 0x6c401754, 0x9f21578, 0x4e20fa64, 0x45690e0b
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x2f8e0d34, 0xf782e66b, 0xf8b0eca4, 0x89d7587d, 0x21fcf736, 0xe7bade78, 0x5982896b, 0xcf340971
  .long 0x3fca014b, 0xd19902ed, 0xd5debbe7, 0xf9058882, 0xc9e39845, 0x3825552a, 0x3d2798d1, 0xa032c98
  .long 0xf18c2b44, 0x7df600c9, 0x54b52c6b, 0x711e6797, 0xfd951f2b, 0xe053b7f, 0xf0480afb, 0x39bd605b
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0xb3a86bab, 0xe5cf9555, 0x685c114a, 0x2c5c837b, 0x94f71249, 0x1a4359b, 0x7252a83e, 0x2539f09a
  .long 0x63ea3795, 0x35f0e22f, 0x923c0839, 0xe8c76fc8, 0xc8c94309, 0xfc553b93, 0x6a508bb3, 0x2cf9c778
  .long 0xdddb8a04, 0xddbc5eb3, 0x161cba95, 0x9cffa6df, 0xdf1f75cb, 0xce967829, 0xef83d7a5, 0x8d26712c
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0xe2511487, 0xcc933334, 0x28cc862a, 0x50f1240c, 0x24e97b10, 0x48877a76, 0x717ffea9, 0x5fca167f
  .long 0xf63b4270, 0x7c13133d, 0x4f981000, 0xafa55025, 0xbfc34f78, 0xc990b230, 0x6604fe9f, 0xed168af1
  .long 0xb6f77ae4, 0x2f4bc82d, 0x19effff2, 0x989bbe50, 0x8d085223, 0x139959d7, 0xd24b7821, 0x49808ee1
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0xbff28908, 0x5a067d23, 0x2929aeb2, 0x94b61f2, 0xb498593a, 0x9b87d235, 0x785ef288, 0xefe24b4e
  .long 0xe25d3273, 0x98c73318, 0x1704108a, 0x20d71b84, 0x23d57aa9, 0xd58fa6fc, 0xde4164d0, 0x2fe4cc99
  .long 0x4eb36b93, 0x38b4fbb1, 0x1d02a6e8, 0x5faceb2b, 0x717c96a6, 0x412792f0, 0xf60552f4, 0x6b0e3c4e
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x7eece76c, 0x1389ae72, 0xef8bbeb3, 0x4b839318, 0x26e287bf, 0xf96d5c52, 0xe8ffe03a, 0x8c30d95d
  .long 0x1f4a6709, 0x9bc3af64, 0x26cb8dfb, 0xccabe59b, 0xcaf411d0, 0x1eb2f4ba, 0xdcd8c882, 0xea83a063
  .long 0x48bdb420, 0x48492a8a, 0xc46b2192, 0x6a61f071, 0xe78fd4bf, 0xfad5281f, 0x83cf4842, 0x76292136
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x8dc56e2, 0xa46ea814, 0x8f86c7e0, 0x93bf92b1, 0xc3c82761, 0xf26c9924, 0x7f6983a0, 0xc66aca56
  .long 0x9b2af2fa, 0x513c57fc, 0x796a427d, 0xdd3e343, 0x35eedb91, 0xf3b87846, 0xdafac289, 0xe6b403b9
  .long 0x483fdaea, 0x15f7c94a, 0x9a6f7b4, 0xe1122658, 0x53693ed6, 0xbf5a1ce1, 0xa4db7ef5, 0xce50944d
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x9a032e22, 0xe51e5f81, 0xb3f8aaec, 0xc35017af, 0xa1b9423f, 0xe8a23394, 0xc5703dfb, 0x400639d9
  .long 0x2679080e, 0xf8afcec7, 0x89e2729d, 0xe388180a, 0xdfbb2c84, 0x6c3acf1c, 0xf57f96e9, 0x237719e6
  .long 0xe201d0e3, 0x665c8138, 0x81c6e71c, 0xdc000395, 0xdb665104, 0x68517995, 0xf38fdf10, 0xfa7506f
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x8667614e, 0x91884cd3, 0x5a4006ee, 0x9f950b88, 0xeab7e955, 0x5d4dc09, 0x82dec8e8, 0xc9985825
  .long 0x109aa6f4, 0x3509c60, 0x7f0a72e7, 0x71b7385d, 0x301604f0, 0xe6880dda, 0xde54fdfd, 0x6a498b49
  .long 0xc9b3b9d7, 0xd1229d27, 0x56c0239b, 0x8ea60639, 0x8710f6b5, 0xcdd857fb, 0x278a96c9, 0x26d9229f
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x177, 0x12f, 0x1c5, 0x1a0, 0x1e9, 0x119, 0x1e6, 0xc5
  .long 0x114, 0xab, 0x165, 0x85, 0x67, 0x1f7, 0x182, 0x71
  .long 0x49, 0x132, 0x12e, 0x186, 0x68, 0x40, 0x53, 0xcc
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x1b6b3ff0, 0x4e27d8cf, 0xd4bdd5a0, 0xc4a89a5, 0x6baf0b4c, 0xcc839c62, 0x1e9f6b7c, 0x5113dcb3
  .long 0x3e62d25f, 0x12a136b4, 0xc9afd8d6, 0x659ce41f, 0x5a8bfdca, 0x46bf32bc, 0x8a6f123e, 0x6a8e4093
  .long 0x6527909e, 0xedd4d47, 0x89995d50, 0xe64db7e6, 0x46f55cab, 0x5b158877, 0x61c7fe5f, 0x13123f67
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x39c86bd2, 0x447a620f, 0xbd1e2318, 0xdd501fc5, 0xa8ad678a, 0x3da00949, 0x188c324e, 0x685cb9c9
  .long 0x4bae8c8, 0x2216fb6a, 0x890bac, 0x94b56db6, 0xe5c31fdd, 0xa9ff27d, 0x69e99101, 0x8b121c85
  .long 0x9da2f233, 0x80c7ae9a, 0x7e3c9e1d, 0x3cca945c, 0x39103265, 0x22e6937d, 0xe15cbf54, 0x2ae71c7a
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x3998a2ad, 0x315e0d9d, 0x2839edc4, 0x7fb0f9ce, 0xe0a692e, 0x4e870a08, 0x72f3fdf3, 0x81737e00
  .long 0x48e52e45, 0x34594c49, 0x59976264, 0x596611ab, 0x7a22811e, 0xa1b83be1, 0x8d177df1, 0x35f66c5e
  .long 0x627dada5, 0x681ff967, 0x24ce772a, 0x2c964401, 0x70468b59, 0xa4ffe752, 0x809f6dd8, 0x622bfb27
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0xee6239eb, 0x336fe8b4, 0x58999bdd, 0xa757f4e6, 0x358543a, 0xa7f0cda1, 0x32bee3f5, 0xc75d5a7
  .long 0x49cacf88, 0x23f735dd, 0x58bde0d2, 0xd547b617, 0x2510b7ce, 0x6d27979b, 0x484723c4, 0xe50af3b0
  .long 0x395fd611, 0x33a41f63, 0xd8a8e8af, 0xfb6c848, 0x4557765f, 0xadb235c5, 0x63e81e52, 0xa237c7b0
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x5c3798ac, 0x565bdb02, 0x53f13aa7, 0x2666b5, 0x2e9b641c, 0x9d2f55d1, 0xd2aa2f33, 0x91efe0f4
  .long 0x3fdb1eaa, 0x1475715e, 0xd728f7f3, 0xbd05b442, 0xe35f06b3, 0x41b4515e, 0x20513ed0, 0x9b1a7087
  .long 0x9f91a8ec, 0xd969106e, 0x65fc1599, 0x939f37d4, 0x4307691f, 0x7dfd9e1d, 0x8da1eeae, 0xd255ba3d
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0xc8b4151c, 0x83f3face, 0xa1c55b00, 0x650b2fbf, 0x3146b288, 0xd202f160, 0xeedde50a, 0xa3fea8e1
  .long 0x6f2ca0cf, 0x8dd552bd, 0x7df7205a, 0x1d65ba1d, 0x19e98ffa, 0x82342362, 0x62a0454a, 0xe346787
  .long 0x6102fd75, 0xf27a7012, 0xc8296261, 0x38703037, 0x1a583a4, 0x3535ab78, 0x6f1d37a1, 0xfade609a
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x33e2e1cb, 0xd224d42c, 0x1582c63f, 0xb46fdd8e, 0xeed933bb, 0x2d15163c, 0xab644ef3, 0xf714382f
  .long 0xfc28de25, 0x346c5d56, 0x39f4bd34, 0x9dc0c50c, 0x40e364c7, 0x8d56d3d7, 0xf1e1de1f, 0x6fd36a98
  .long 0x4070b1cc, 0xe506e3e, 0xa4df0bee, 0xf7d84a8, 0x4e00cdf2, 0x5c8698c1, 0x97dcbbbe, 0x708c27dc
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x242d9639, 0xb82a0703, 0x4ebffe10, 0xda9b22e1, 0x4c0544a8, 0x325bb872, 0x3c44a618, 0x463bc0f8
  .long 0x30144a4c, 0x3d59b791, 0xd90dc3df, 0xe08430aa, 0xb1995d73, 0xec5aa328, 0x68336bab, 0x761b6c6d
  .long 0x8e45a469, 0x8f4d6359, 0xa42f85b0, 0xd97af2c3, 0xa8aa3a15, 0xff2d61ca, 0xc2c35f1b, 0x4ad6ad2d
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0xa1ce7a93, 0x2738832e, 0xd750cc87, 0x59e78344, 0x54a6dec5, 0xaf12c91e, 0x18b975ad, 0x917a0184
  .long 0x29fd85da, 0x3d28f7d6, 0x814510b9, 0xa241fcd2, 0x7e7a5f70, 0xc711286e, 0xcfd39a07, 0xb70e2fc0
  .long 0x807f2224, 0x8f55405f, 0x57a96db7, 0x11300e12, 0x944eadb6, 0x80514a79, 0xc4e7ad57, 0xd6fa6668
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x199c95e, 0x3ac8333c, 0x35aca87, 0xdb66ab15, 0x16513ee4, 0x295374c8, 0x93e42a5b, 0xe2266607
  .long 0xab24b488, 0x8841e292, 0x76ffdc25, 0xeaa3dd1f, 0xbef9dd31, 0xeb683c42, 0x1ad40d3e, 0xbd52adaf
  .long 0xdb546be6, 0xbbc69b99, 0xeb76411c, 0x11b5a84c, 0x41f093ed, 0xb3e8da1a, 0x3c994945, 0xaaa829f9
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0xf2ac26d6, 0x1b442a06, 0x239a39db, 0x1d995a2c, 0x5189881b, 0xc0b293da, 0x40d70a8e, 0xef62434c
  .long 0x30d8e4cf, 0x2a1d2b53, 0xfd9b95b5, 0x5e606440, 0xa918d4cc, 0x1bb4f528, 0x9be8bcaa, 0xf51bfc0d
  .long 0x2bbaffb9, 0xcc99400a, 0x939ef110, 0xf4f914fb, 0x992e4014, 0x27f5a74a, 0xf42451ea, 0xd7f54e9f
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0xabc531e2, 0xb073d9ad, 0x40002c5a, 0x4ec8ef37, 0xf0c4948, 0x84967128, 0x6bda450, 0x4f763ea9
  .long 0x75612864, 0x40bb8624, 0x351994fc, 0x3d115612, 0x484a1333, 0x63f015d1, 0x4229d6bf, 0x4cb57e80
  .long 0x6af6993f, 0x2eb7edae, 0x3584af4d, 0xac258c11, 0xc8aa3e9d, 0x7f7915f7, 0x675f726a, 0x1c9dcc8b
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0xe32bd09a, 0x9a64e5cb, 0x54513630, 0x6dc8c0ff, 0xcaeef162, 0xa1d42095, 0x3ca3676f, 0x799286bc
  .long 0x69ca9ba3, 0x1a29f32b, 0x9a9c91fa, 0xb2d10def, 0x16a19779, 0xd51b82f9, 0xef735e37, 0x17e733ed
  .long 0x40e4ef14, 0x429e535d, 0xb8a14112, 0x785109b2, 0x5c3f5185, 0x7466a0e2, 0x19b7550b, 0xe80ca76f
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0xe987f8d, 0xdae258fd, 0xd090ed51, 0x6d56ea74, 0x967bd098, 0x459a60af, 0xba3e7b7, 0x144f23b5
  .long 0xf2548384, 0xaae5a9f7, 0x83213137, 0xac821365, 0xb6108c80, 0x9cbc101d, 0xdd0a7bea, 0x13c7477e
  .long 0xda816ee7, 0x53a6c3c, 0xf180058e, 0x838a86b2, 0xc4e0d0f8, 0xdc1f25b0, 0x9dbb8b1d, 0x9ad11da4
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x5344ca5e, 0x70194e9e, 0x7d7e807e, 0x486f1dfd, 0x8e93ef4d, 0xeb28b293, 0x26ac0422, 0x338af616
  .long 0x7f6c55a4, 0xf04d0868, 0x6327b724, 0xaf7f083e, 0xf551eca7, 0xbcc403e4, 0xe1232e1a, 0xcac2f21e
  .long 0xb4ec7a98, 0x2fddc42f, 0x9bf577bb, 0xf04ec79b, 0xa7c71dad, 0x63440ff6, 0x124c290e, 0xf365d7d5
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0xa6cca0d0, 0x3e6aeffd, 0xd3ebe31e, 0x79291a34, 0x2ac94729, 0x67c88daa, 0x902828e9, 0x1a7adfdb
  .long 0x1490ed41, 0xce812bab, 0xdcfc1ef, 0x59a46015, 0x52feb7e4, 0x12854608, 0xec38b192, 0x4bcba7bb
  .long 0x2ee042a8, 0x76b424d9, 0x8cce71c, 0xbc4f6f8e, 0x2300c9ae, 0xff2287ca, 0x54f40027, 0x66ecf907
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  .long 0x2f, 0x17a, 0x1e4, 0x6b, 0xd8, 0xd7, 0xb9, 0x16f
  .long 0x1b9, 0x131, 0x14b, 0x12c, 0xf9, 0xcb, 0x119, 0x19a
  .long 0x12, 0xb8, 0xfb, 0x1fa, 0xf1, 0x13a, 0xea, 0x3d
  .long 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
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
