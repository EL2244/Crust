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
Lfastp521_windows:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %r14
  movq %rdi, %r12
  movq %rsp, %r13
  subq $28960, %rsp
  andq $-32, %rsp
  leaq 24928(%rsp), %r14
  kmovw %k0, %ebp
  andl $1, %ebp
  leaq Lfastp521_windows(%rip), %rax
  movl $51, %r10d
Lfastp521_windows_calls:
  prefetcht1 (%rax)
  prefetcht1 64(%rax)
  subq $-128, %rax
  decl %r10d
  jne Lfastp521_windows_calls
  leaq Lu_ifma521double(%rip), %rax
  movl $42, %r10d
Lfastp521_windows_steps:
  prefetcht1 (%rax)
  prefetcht1 64(%rax)
  subq $-128, %rax
  decl %r10d
  jne Lfastp521_windows_steps
  vmovq (%rsi), %xmm0
  vmovq %xmm0, %r9
  andl $1, %r9d
  leaq -1(%r9), %r10
  shlq $9, %r9
  movq $0x449048e16ec79bf7, %rbx
  andq %r10, %rbx
  movq $0xc44a36477663b851, %rcx
  andq %r10, %rcx
  movq $0x8033feb708f65a2f, %rdi
  andq %r10, %rdi
  movq $0xae79787c40d06994, %r8
  andq %r10, %r8
  movq $0x05, %r11
  andq %r10, %r11
  vmovq 0(%rsi), %xmm0
  vmovq %xmm0, %rax
  adcq %rbx, %rax
  movq %rax, 0(%rsp)
  vmovq 8(%rsi), %xmm0
  vmovq %xmm0, %rax
  adcq %rcx, %rax
  movq %rax, 8(%rsp)
  vmovq 16(%rsi), %xmm0
  vmovq %xmm0, %rax
  adcq %rdi, %rax
  movq %rax, 16(%rsp)
  vmovq 24(%rsi), %xmm0
  vmovq %xmm0, %rax
  adcq %r8, %rax
  movq %rax, 24(%rsp)
  vmovq 32(%rsi), %xmm0
  vmovq %xmm0, %rax
  adcq %r11, %rax
  movq %rax, 32(%rsp)
  vmovq 40(%rsi), %xmm0
  vmovq %xmm0, %rax
  adcq $0, %rax
  movq %rax, 40(%rsp)
  vmovq 48(%rsi), %xmm0
  vmovq %xmm0, %rax
  adcq $0, %rax
  movq %rax, 48(%rsp)
  vmovq 56(%rsi), %xmm0
  vmovq %xmm0, %rax
  adcq $0, %rax
  movq %rax, 56(%rsp)
  vmovq 64(%rsi), %xmm0
  vmovq %xmm0, %rax
  adcq %r9, %rax
  movq %rax, 64(%rsp)
  xorl %ebx, %ebx
  xorl %ecx, %ecx
  xorl %edi, %edi
  xorl %r8d, %r8d
  xorl %r11d, %r11d
  xorl %eax, %eax
  xorl %r9d, %r9d
  xorl %r10d, %r10d
  vpbroadcastq 0(%rsp), %ymm0
  vmovdqu Lu_wide+48224(%rip), %ymm1
  vpsrlvq %ymm1, %ymm0, %ymm2
  vpsllq $59, %ymm2, %ymm3
  vpsraq $63, %ymm3, %ymm3
  vpternlogq $195, %ymm3, %ymm3, %ymm2
  vpbroadcastq Lu_constants+2064(%rip), %ymm4
  vpandq %ymm4, %ymm2, %ymm2
  vpsrlq $2, %ymm2, %ymm5
  vpbroadcastq Lu_constants+208(%rip), %ymm6
  vpandq %ymm6, %ymm5, %ymm5
  vpaddq %ymm5, %ymm5, %ymm7
  vpternlogq $150, %ymm7, %ymm5, %ymm2
  vpsllq $63, %ymm3, %ymm5
  vpternlogq $60, %ymm5, %ymm5, %ymm2
  vmovdqu64 %ymm2, 128(%rsp)
  vmovdqu Lu_wide+48256(%rip), %ymm2
  vpsrlvq %ymm2, %ymm0, %ymm5
  vpsllq $59, %ymm5, %ymm7
  vpsraq $63, %ymm7, %ymm7
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpandq %ymm4, %ymm5, %ymm5
  vpsrlq $2, %ymm5, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm5
  vpternlogq $195, %ymm3, %ymm3, %ymm7
  vpsllq $63, %ymm7, %ymm3
  vpternlogq $60, %ymm3, %ymm3, %ymm5
  vmovdqu64 %ymm5, 96(%rsp)
  vpbroadcastq 5(%rsp), %ymm3
  vpsrlvq %ymm1, %ymm3, %ymm5
  vpsllq $59, %ymm5, %ymm7
  vpsraq $63, %ymm7, %ymm7
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpandq %ymm4, %ymm5, %ymm5
  vpsrlq $2, %ymm5, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm5
  vpsllq $63, %ymm7, %ymm8
  vpternlogq $60, %ymm8, %ymm8, %ymm5
  vmovdqu64 %ymm5, 192(%rsp)
  vpsrlvq %ymm2, %ymm3, %ymm3
  vpsllq $59, %ymm3, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $195, %ymm5, %ymm5, %ymm3
  vpandq %ymm4, %ymm3, %ymm3
  vpsrlq $2, %ymm3, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm3
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpsllq $63, %ymm5, %ymm5
  vpternlogq $60, %ymm5, %ymm5, %ymm3
  vmovdqu64 %ymm3, 160(%rsp)
  vpbroadcastq 10(%rsp), %ymm3
  vpsrlvq %ymm1, %ymm3, %ymm5
  vpsllq $59, %ymm5, %ymm7
  vpsraq $63, %ymm7, %ymm7
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpandq %ymm4, %ymm5, %ymm5
  vpsrlq $2, %ymm5, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm5
  vpsllq $63, %ymm7, %ymm8
  vpternlogq $60, %ymm8, %ymm8, %ymm5
  vmovdqu64 %ymm5, 256(%rsp)
  vpsrlvq %ymm2, %ymm3, %ymm3
  vpsllq $59, %ymm3, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $195, %ymm5, %ymm5, %ymm3
  vpandq %ymm4, %ymm3, %ymm3
  vpsrlq $2, %ymm3, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm3
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpsllq $63, %ymm5, %ymm5
  vpternlogq $60, %ymm5, %ymm5, %ymm3
  vmovdqu64 %ymm3, 224(%rsp)
  vpbroadcastq 15(%rsp), %ymm3
  vpsrlvq %ymm1, %ymm3, %ymm5
  vpsllq $59, %ymm5, %ymm7
  vpsraq $63, %ymm7, %ymm7
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpandq %ymm4, %ymm5, %ymm5
  vpsrlq $2, %ymm5, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm5
  vpsllq $63, %ymm7, %ymm8
  vpternlogq $60, %ymm8, %ymm8, %ymm5
  vmovdqu64 %ymm5, 320(%rsp)
  vpsrlvq %ymm2, %ymm3, %ymm3
  vpsllq $59, %ymm3, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $195, %ymm5, %ymm5, %ymm3
  vpandq %ymm4, %ymm3, %ymm3
  vpsrlq $2, %ymm3, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm3
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpsllq $63, %ymm5, %ymm5
  vpternlogq $60, %ymm5, %ymm5, %ymm3
  vmovdqu64 %ymm3, 288(%rsp)
  vpbroadcastq 20(%rsp), %ymm3
  vpsrlvq %ymm1, %ymm3, %ymm5
  vpsllq $59, %ymm5, %ymm7
  vpsraq $63, %ymm7, %ymm7
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpandq %ymm4, %ymm5, %ymm5
  vpsrlq $2, %ymm5, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm5
  vpsllq $63, %ymm7, %ymm8
  vpternlogq $60, %ymm8, %ymm8, %ymm5
  vmovdqu64 %ymm5, 384(%rsp)
  vpsrlvq %ymm2, %ymm3, %ymm3
  vpsllq $59, %ymm3, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $195, %ymm5, %ymm5, %ymm3
  vpandq %ymm4, %ymm3, %ymm3
  vpsrlq $2, %ymm3, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm3
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpsllq $63, %ymm5, %ymm5
  vpternlogq $60, %ymm5, %ymm5, %ymm3
  vmovdqu64 %ymm3, 352(%rsp)
  vpbroadcastq 25(%rsp), %ymm3
  vpsrlvq %ymm1, %ymm3, %ymm5
  vpsllq $59, %ymm5, %ymm7
  vpsraq $63, %ymm7, %ymm7
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpandq %ymm4, %ymm5, %ymm5
  vpsrlq $2, %ymm5, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm5
  vpsllq $63, %ymm7, %ymm8
  vpternlogq $60, %ymm8, %ymm8, %ymm5
  vmovdqu64 %ymm5, 448(%rsp)
  vpsrlvq %ymm2, %ymm3, %ymm3
  vpsllq $59, %ymm3, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $195, %ymm5, %ymm5, %ymm3
  vpandq %ymm4, %ymm3, %ymm3
  vpsrlq $2, %ymm3, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm3
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpsllq $63, %ymm5, %ymm5
  vpternlogq $60, %ymm5, %ymm5, %ymm3
  vmovdqu64 %ymm3, 416(%rsp)
  vpbroadcastq 30(%rsp), %ymm3
  vpsrlvq %ymm1, %ymm3, %ymm5
  vpsllq $59, %ymm5, %ymm7
  vpsraq $63, %ymm7, %ymm7
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpandq %ymm4, %ymm5, %ymm5
  vpsrlq $2, %ymm5, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm5
  vpsllq $63, %ymm7, %ymm8
  vpternlogq $60, %ymm8, %ymm8, %ymm5
  vmovdqu64 %ymm5, 512(%rsp)
  vpsrlvq %ymm2, %ymm3, %ymm3
  vpsllq $59, %ymm3, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $195, %ymm5, %ymm5, %ymm3
  vpandq %ymm4, %ymm3, %ymm3
  vpsrlq $2, %ymm3, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm3
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpsllq $63, %ymm5, %ymm5
  vpternlogq $60, %ymm5, %ymm5, %ymm3
  vmovdqu64 %ymm3, 480(%rsp)
  vpbroadcastq 35(%rsp), %ymm3
  vpsrlvq %ymm1, %ymm3, %ymm5
  vpsllq $59, %ymm5, %ymm7
  vpsraq $63, %ymm7, %ymm7
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpandq %ymm4, %ymm5, %ymm5
  vpsrlq $2, %ymm5, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm5
  vpsllq $63, %ymm7, %ymm8
  vpternlogq $60, %ymm8, %ymm8, %ymm5
  vmovdqu64 %ymm5, 576(%rsp)
  vpsrlvq %ymm2, %ymm3, %ymm3
  vpsllq $59, %ymm3, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $195, %ymm5, %ymm5, %ymm3
  vpandq %ymm4, %ymm3, %ymm3
  vpsrlq $2, %ymm3, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm3
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpsllq $63, %ymm5, %ymm5
  vpternlogq $60, %ymm5, %ymm5, %ymm3
  vmovdqu64 %ymm3, 544(%rsp)
  vpbroadcastq 40(%rsp), %ymm3
  vpsrlvq %ymm1, %ymm3, %ymm5
  vpsllq $59, %ymm5, %ymm7
  vpsraq $63, %ymm7, %ymm7
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpandq %ymm4, %ymm5, %ymm5
  vpsrlq $2, %ymm5, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm5
  vpsllq $63, %ymm7, %ymm8
  vpternlogq $60, %ymm8, %ymm8, %ymm5
  vmovdqu64 %ymm5, 640(%rsp)
  vpsrlvq %ymm2, %ymm3, %ymm3
  vpsllq $59, %ymm3, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $195, %ymm5, %ymm5, %ymm3
  vpandq %ymm4, %ymm3, %ymm3
  vpsrlq $2, %ymm3, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm3
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpsllq $63, %ymm5, %ymm5
  vpternlogq $60, %ymm5, %ymm5, %ymm3
  vmovdqu64 %ymm3, 608(%rsp)
  vpbroadcastq 45(%rsp), %ymm3
  vpsrlvq %ymm1, %ymm3, %ymm5
  vpsllq $59, %ymm5, %ymm7
  vpsraq $63, %ymm7, %ymm7
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpandq %ymm4, %ymm5, %ymm5
  vpsrlq $2, %ymm5, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm5
  vpsllq $63, %ymm7, %ymm8
  vpternlogq $60, %ymm8, %ymm8, %ymm5
  vmovdqu64 %ymm5, 704(%rsp)
  vpsrlvq %ymm2, %ymm3, %ymm3
  vpsllq $59, %ymm3, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $195, %ymm5, %ymm5, %ymm3
  vpandq %ymm4, %ymm3, %ymm3
  vpsrlq $2, %ymm3, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm3
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpsllq $63, %ymm5, %ymm5
  vpternlogq $60, %ymm5, %ymm5, %ymm3
  vmovdqu64 %ymm3, 672(%rsp)
  vpbroadcastq 50(%rsp), %ymm3
  vpsrlvq %ymm1, %ymm3, %ymm5
  vpsllq $59, %ymm5, %ymm7
  vpsraq $63, %ymm7, %ymm7
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpandq %ymm4, %ymm5, %ymm5
  vpsrlq $2, %ymm5, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm5
  vpsllq $63, %ymm7, %ymm8
  vpternlogq $60, %ymm8, %ymm8, %ymm5
  vmovdqu64 %ymm5, 768(%rsp)
  vpsrlvq %ymm2, %ymm3, %ymm3
  vpsllq $59, %ymm3, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $195, %ymm5, %ymm5, %ymm3
  vpandq %ymm4, %ymm3, %ymm3
  vpsrlq $2, %ymm3, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm3
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpsllq $63, %ymm5, %ymm5
  vpternlogq $60, %ymm5, %ymm5, %ymm3
  vmovdqu64 %ymm3, 736(%rsp)
  vpbroadcastq 55(%rsp), %ymm3
  vpsrlvq %ymm1, %ymm3, %ymm5
  vpsllq $59, %ymm5, %ymm7
  vpsraq $63, %ymm7, %ymm7
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpandq %ymm4, %ymm5, %ymm5
  vpsrlq $2, %ymm5, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm5
  vpsllq $63, %ymm7, %ymm8
  vpternlogq $60, %ymm8, %ymm8, %ymm5
  vmovdqu64 %ymm5, 832(%rsp)
  vpsrlvq %ymm2, %ymm3, %ymm3
  vpsllq $59, %ymm3, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $195, %ymm5, %ymm5, %ymm3
  vpandq %ymm4, %ymm3, %ymm3
  vpsrlq $2, %ymm3, %ymm8
  vpandq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm8, %ymm9
  vpternlogq $150, %ymm9, %ymm8, %ymm3
  vpternlogq $195, %ymm7, %ymm7, %ymm5
  vpsllq $63, %ymm5, %ymm5
  vpternlogq $60, %ymm5, %ymm5, %ymm3
  vmovdqu64 %ymm3, 800(%rsp)
  vpbroadcastq 60(%rsp), %ymm3
  vpsrlvq %ymm1, %ymm3, %ymm1
  vpsllq $59, %ymm1, %ymm5
  vpsraq $63, %ymm5, %ymm5
  vpternlogq $195, %ymm5, %ymm5, %ymm1
  vpandq %ymm4, %ymm1, %ymm1
  vpsrlq $2, %ymm1, %ymm7
  vpandq %ymm6, %ymm7, %ymm7
  vpaddq %ymm7, %ymm7, %ymm8
  vpternlogq $150, %ymm8, %ymm7, %ymm1
  vpsllq $63, %ymm5, %ymm7
  vpternlogq $60, %ymm7, %ymm7, %ymm1
  vmovdqu64 %ymm1, 896(%rsp)
  vpsrlvq %ymm2, %ymm3, %ymm1
  vpsllq $59, %ymm1, %ymm2
  vpsraq $63, %ymm2, %ymm2
  vpternlogq $195, %ymm2, %ymm2, %ymm1
  vpandq %ymm4, %ymm1, %ymm1
  vpsrlq $2, %ymm1, %ymm3
  vpandq %ymm6, %ymm3, %ymm3
  vpaddq %ymm3, %ymm3, %ymm7
  vpternlogq $150, %ymm7, %ymm3, %ymm1
  vpternlogq $195, %ymm5, %ymm5, %ymm2
  vpsllq $63, %ymm2, %ymm2
  vpternlogq $60, %ymm2, %ymm2, %ymm1
  vmovdqu64 %ymm1, 864(%rsp)
  vpsrlq $1, %ymm0, %ymm0
  vpandq %ymm6, %ymm0, %ymm0
  vpaddq %ymm4, %ymm0, %ymm0
  vpsllq $59, %ymm0, %ymm1
  vpsraq $63, %ymm1, %ymm1
  vpternlogq $195, %ymm1, %ymm1, %ymm0
  vpandq %ymm4, %ymm0, %ymm0
  vpsrlq $2, %ymm0, %ymm2
  vpandq %ymm6, %ymm2, %ymm2
  vpaddq %ymm2, %ymm2, %ymm3
  vpternlogq $150, %ymm3, %ymm2, %ymm0
  vpsllq $63, %ymm1, %ymm2
  vmovdqa64 %ymm0, %ymm3
  vpternlogq $60, %ymm2, %ymm2, %ymm3
  vmovdqu64 %ymm3, 960(%rsp)
  vpternlogq $195, %ymm1, %ymm1, %ymm1
  vpsllq $63, %ymm1, %ymm1
  vpternlogq $60, %ymm1, %ymm1, %ymm0
  vmovdqu64 %ymm0, 928(%rsp)
  leaq 992(%rsp), %r9
  movl $2, %eax
  kmovw %eax, %k1
  vmovdqu Lu_wide+39584(%rip), %ymm6
  vmovdqu 72(%rdx), %ymm7
  vmovdqu 0(%rdx), %ymm8
  vpermt2q %ymm7, %ymm6, %ymm8
  vmovdqu 144(%rdx), %ymm9
  vpermt2q %ymm9, %ymm6, %ymm9
  vmovdqu Lu_wide+39616(%rip), %ymm10
  vmovdqa64 %ymm8, %ymm11
  vpermt2q %ymm9, %ymm10, %ymm11
  vmovdqu Lu_wide+39648(%rip), %ymm12
  vmovdqu 0(%rdx), %ymm13
  vpermt2q %ymm7, %ymm12, %ymm13
  vmovdqu 144(%rdx), %ymm7
  vpermt2q 144(%rdx), %ymm12, %ymm7
  vmovdqa64 %ymm13, %ymm14
  vpermt2q %ymm7, %ymm10, %ymm14
  vmovdqu Lu_wide+39680(%rip), %ymm15
  vpermt2q %ymm9, %ymm15, %ymm8
  vpermt2q %ymm7, %ymm15, %ymm13
  vmovdqu 104(%rdx), %ymm7
  vmovdqu 32(%rdx), %ymm9
  vpermt2q %ymm7, %ymm6, %ymm9
  vmovdqu64 176(%rdx), %ymm16
  vpermt2q %ymm16, %ymm6, %ymm16
  vmovdqa64 %ymm9, %ymm17
  vpermt2q %ymm16, %ymm10, %ymm17
  vmovdqu64 32(%rdx), %ymm18
  vpermt2q %ymm7, %ymm12, %ymm18
  vmovdqu 176(%rdx), %ymm7
  vpermt2q 176(%rdx), %ymm12, %ymm7
  vmovdqa64 %ymm18, %ymm19
  vpermt2q %ymm7, %ymm10, %ymm19
  vpermt2q %ymm16, %ymm15, %ymm9
  vpermt2q %ymm7, %ymm15, %ymm18
  vmovdqu 40(%rdx), %ymm7
  vpermt2q 112(%rdx), %ymm12, %ymm7
  vmovdqu64 184(%rdx), %ymm16
  vpermt2q 184(%rdx), %ymm12, %ymm16
  vpermt2q %ymm16, %ymm15, %ymm7
  vpsrlq $0, %ymm11, %ymm16
  vpandq Lu_constants+336(%rip){1to4}, %ymm14, %ymm20
  vpsllq $58, %ymm20, %ymm20
  vpaddq %ymm20, %ymm16, %ymm16
  vpbroadcastq Lu_constants+288(%rip), %ymm20
  vpandq %ymm20, %ymm16, %ymm16
  vpsrlq $48, %ymm11, %ymm11
  vpandq %ymm20, %ymm14, %ymm21
  vpsllq $10, %ymm21, %ymm21
  vpaddq %ymm21, %ymm11, %ymm11
  vpbroadcastq Lu_constants+384(%rip), %ymm21
  vpandq %ymm21, %ymm11, %ymm11
  vpsrlq $37, %ymm14, %ymm14
  vpandq Lu_constants+1936(%rip){1to4}, %ymm8, %ymm22
  vpsllq $21, %ymm22, %ymm22
  vpaddq %ymm22, %ymm14, %ymm14
  vpandq %ymm20, %ymm14, %ymm14
  vpsrlq $27, %ymm8, %ymm8
  vpandq Lu_constants+1928(%rip){1to4}, %ymm13, %ymm22
  vpsllq $31, %ymm22, %ymm22
  vpaddq %ymm22, %ymm8, %ymm8
  vpandq %ymm21, %ymm8, %ymm8
  vpsrlq $16, %ymm13, %ymm13
  vpandq Lu_constants+1920(%rip){1to4}, %ymm17, %ymm22
  vpsllq $42, %ymm22, %ymm22
  vpaddq %ymm22, %ymm13, %ymm13
  vpandq %ymm21, %ymm13, %ymm13
  vpsrlq $5, %ymm17, %ymm22
  vpandq Lu_constants+1496(%rip){1to4}, %ymm19, %ymm23
  vpsllq $53, %ymm23, %ymm23
  vpaddq %ymm23, %ymm22, %ymm22
  vpandq %ymm20, %ymm22, %ymm22
  vpsrlq $53, %ymm17, %ymm17
  vpandq Lu_constants+2072(%rip){1to4}, %ymm19, %ymm23
  vpsllq $5, %ymm23, %ymm23
  vpaddq %ymm23, %ymm17, %ymm17
  vpandq %ymm21, %ymm17, %ymm17
  vpsrlq $42, %ymm19, %ymm19
  vpandq Lu_constants+1912(%rip){1to4}, %ymm9, %ymm23
  vpsllq $16, %ymm23, %ymm23
  vpaddq %ymm23, %ymm19, %ymm19
  vpandq %ymm21, %ymm19, %ymm19
  vpsrlq $31, %ymm9, %ymm9
  vpandq Lu_constants+1904(%rip){1to4}, %ymm18, %ymm23
  vpsllq $27, %ymm23, %ymm23
  vpaddq %ymm23, %ymm9, %ymm9
  vpandq %ymm20, %ymm9, %ymm9
  vpsrlq $21, %ymm18, %ymm18
  vpandq Lu_constants+1896(%rip){1to4}, %ymm7, %ymm23
  vpsllq $37, %ymm23, %ymm23
  vpaddq %ymm23, %ymm18, %ymm18
  vpandq %ymm21, %ymm18, %ymm18
  vpsrlq $10, %ymm7, %ymm7
  vmovdqa64 %ymm8, %ymm23
  vpermt2q %ymm17, %ymm6, %ymm23
  vmovdqa64 %ymm18, %ymm24
  vpermt2q %ymm11, %ymm6, %ymm24
  vmovdqa64 %ymm23, %ymm25
  vpermt2q %ymm24, %ymm10, %ymm25
  vpermt2q %ymm17, %ymm12, %ymm8
  vpermt2q %ymm11, %ymm12, %ymm18
  vpermt2q %ymm18, %ymm10, %ymm8
  vpermt2q %ymm24, %ymm15, %ymm23
  vmovdqa64 %ymm13, %ymm11
  vpermt2q %ymm19, %ymm6, %ymm11
  vmovdqa64 %ymm7, %ymm17
  vpermt2q %ymm14, %ymm6, %ymm17
  vmovdqa64 %ymm11, %ymm18
  vpermt2q %ymm17, %ymm10, %ymm18
  vpermt2q %ymm19, %ymm12, %ymm13
  vpermt2q %ymm14, %ymm12, %ymm7
  vpermt2q %ymm7, %ymm10, %ymm13
  vpermt2q %ymm17, %ymm15, %ymm11
  vmovdqa64 %ymm22, %ymm7
  vpermt2q %ymm9, %ymm6, %ymm7
  vmovdqa64 %ymm16, %ymm14
  vpermt2q %ymm16, %ymm6, %ymm14
  vmovdqa64 %ymm7, %ymm6
  vpermt2q %ymm14, %ymm10, %ymm6
  vpermt2q %ymm9, %ymm12, %ymm22
  vpermt2q %ymm16, %ymm12, %ymm16
  vpermt2q %ymm16, %ymm10, %ymm22
  vpermt2q %ymm14, %ymm15, %ymm7
  vpandq %ymm21, %ymm23, %ymm9
  vmovdqu Lu_wide+36480(%rip), %ymm10
  vpandq %ymm10, %ymm11, %ymm12
  vpandq %ymm20, %ymm7, %ymm14
  valignq $3, %ymm11, %ymm7, %ymm7
  vpsrlq $48, %ymm7, %ymm7
  vpsrlq $47, %ymm23, %ymm15
  vpsrlq $47, %ymm11, %ymm11
  vpaddq %ymm7, %ymm9, %ymm7
  vpaddq %ymm15, %ymm12, %ymm9
  vpaddq %ymm11, %ymm14, %ymm11
  vpandq %ymm21, %ymm25, %ymm12
  vpandq %ymm10, %ymm18, %ymm14
  vpandq %ymm20, %ymm6, %ymm15
  valignq $3, %ymm18, %ymm6, %ymm6
  vpsrlq $48, %ymm6, %ymm6
  vpsrlq $47, %ymm25, %ymm16
  vpsrlq $47, %ymm18, %ymm17
  vpaddq %ymm6, %ymm12, %ymm6
  vpaddq %ymm16, %ymm14, %ymm12
  vpaddq %ymm17, %ymm15, %ymm14
  vpaddq %ymm8, %ymm8, %ymm8
  vpaddq %ymm13, %ymm13, %ymm13
  vpaddq %ymm22, %ymm22, %ymm15
  vpandq %ymm21, %ymm8, %ymm16
  vpandq %ymm10, %ymm13, %ymm17
  vpandq %ymm20, %ymm15, %ymm18
  valignq $3, %ymm13, %ymm15, %ymm15
  vpsrlq $48, %ymm15, %ymm15
  vpsrlq $47, %ymm8, %ymm8
  vpsrlq $47, %ymm13, %ymm0
  vpaddq %ymm15, %ymm16, %ymm1
  vpaddq %ymm8, %ymm17, %ymm2
  vpaddq %ymm0, %ymm18, %ymm0
  vpxorq %xmm8, %xmm8, %xmm8
  vpxorq %xmm13, %xmm13, %xmm13
  valignq $3, %ymm7, %ymm9, %ymm15
  vpmadd52luq %ymm15, %ymm15, %ymm8
  vpmadd52huq %ymm15, %ymm15, %ymm13
  vpxorq %xmm16, %xmm16, %xmm16
  vpxorq %xmm17, %xmm17, %xmm17
  valignq $3, %ymm9, %ymm11, %ymm18
  vpaddq %ymm7, %ymm7, %ymm19
  valignq $3, %ymm18, %ymm19, %ymm22
  vpmadd52luq %ymm22, %ymm9, %ymm16
  vpmadd52huq %ymm22, %ymm9, %ymm17
  vpxorq %xmm23, %xmm23, %xmm23
  vpxorq %xmm24, %xmm24, %xmm24
  vpmadd52luq %ymm7, %ymm7, %ymm23
  vpmadd52huq %ymm7, %ymm7, %ymm24
  vpmadd52luq %ymm22, %ymm18, %ymm8
  vpmadd52huq %ymm22, %ymm18, %ymm13
  vpmadd52luq %ymm15, %ymm19, %ymm16
  vpmadd52huq %ymm15, %ymm19, %ymm17
  vpmadd52luq %ymm9, %ymm18, %ymm23
  vpmadd52huq %ymm9, %ymm18, %ymm24
  valignq $1, %ymm18, %ymm19, %ymm25
  valignq $2, %ymm18, %ymm19, %ymm26
  vpmadd52luq %ymm26, %ymm25, %ymm8
  vpmadd52huq %ymm26, %ymm25, %ymm13
  valignq $2, %ymm9, %ymm11, %ymm27
  vpmadd52luq %ymm25, %ymm27, %ymm16
  vpmadd52huq %ymm25, %ymm27, %ymm17
  vpmadd52luq %ymm15, %ymm25, %ymm23
  vpmadd52huq %ymm15, %ymm25, %ymm24
  vpmadd52luq %ymm27, %ymm19, %ymm8
  vpmadd52huq %ymm27, %ymm19, %ymm13
  valignq $1, %ymm9, %ymm11, %ymm15
  vpmadd52luq %ymm26, %ymm15, %ymm16
  vpmadd52huq %ymm26, %ymm15, %ymm17
  vpmadd52luq %ymm15, %ymm27, %ymm23
  vpmadd52huq %ymm15, %ymm27, %ymm24
  valignq $1, %ymm7, %ymm9, %ymm19
  vpaddq %ymm19, %ymm19, %ymm25
  vpmadd52luq %ymm15, %ymm25, %ymm8
  vpmadd52huq %ymm15, %ymm25, %ymm13
  valignq $2, %ymm7, %ymm9, %ymm15
  vpmadd52luq %ymm15, %ymm25, %ymm16
  vpmadd52huq %ymm15, %ymm25, %ymm17
  vpmadd52luq %ymm19, %ymm22, %ymm23
  vpmadd52huq %ymm19, %ymm22, %ymm24
  vpaddq %ymm15, %ymm15, %ymm19
  vpmadd52luq %ymm9, %ymm19, %ymm8
  vpmadd52huq %ymm9, %ymm19, %ymm13
  vpaddq %ymm16, %ymm16, %ymm16
  vpaddq %ymm17, %ymm17, %ymm17
  vpmadd52luq %ymm18, %ymm18, %ymm16
  vpmadd52huq %ymm18, %ymm18, %ymm17
  vpmadd52luq %ymm15, %ymm26, %ymm23
  vpmadd52huq %ymm15, %ymm26, %ymm24
  vpaddq %ymm8, %ymm8, %ymm8{%k1}
  vpaddq %ymm23, %ymm23, %ymm15
  vmovdqu64 Lu_wide+36352(%rip), %ymm18
  vmovdqa64 %ymm8, %ymm19
  vpermt2q %ymm15, %ymm18, %ymm19
  vmovdqu64 Lu_wide+36320(%rip), %ymm22
  vmovdqa64 %ymm13, %ymm23
  vpermt2q %ymm17, %ymm22, %ymm23
  vmovdqu64 Lu_wide+36384(%rip), %ymm25
  vpsllvq %ymm25, %ymm23, %ymm23
  vpaddq %ymm23, %ymm19, %ymm19
  vmovdqa64 %ymm16, %ymm23
  vpermt2q %ymm15, %ymm22, %ymm23
  vpermt2q %ymm24, %ymm18, %ymm13
  vmovdqu Lu_wide+36448(%rip), %ymm15
  vpsllvq %ymm15, %ymm13, %ymm13
  vpaddq %ymm13, %ymm23, %ymm13
  vmovdqu64 Lu_wide+36416(%rip), %ymm23
  vpermt2q %ymm8, %ymm23, %ymm16
  vpermt2q %ymm24, %ymm22, %ymm17
  vpsllvq %ymm15, %ymm17, %ymm8
  vpaddq %ymm8, %ymm16, %ymm8
  vpandq %ymm21, %ymm19, %ymm16
  vpandq %ymm10, %ymm13, %ymm17
  vpandq %ymm20, %ymm8, %ymm24
  valignq $3, %ymm13, %ymm8, %ymm8
  vpsrlq $48, %ymm8, %ymm8
  vpsrlq $47, %ymm19, %ymm19
  vpsrlq $47, %ymm13, %ymm13
  vpaddq %ymm8, %ymm16, %ymm8
  vpaddq %ymm19, %ymm17, %ymm16
  vpaddq %ymm13, %ymm24, %ymm13
  vpxorq %xmm17, %xmm17, %xmm17
  vpxorq %xmm19, %xmm19, %xmm19
  valignq $3, %ymm8, %ymm16, %ymm24
  vpmadd52luq %ymm24, %ymm24, %ymm17
  vpmadd52huq %ymm24, %ymm24, %ymm19
  vpxorq %xmm26, %xmm26, %xmm26
  vpxorq %xmm27, %xmm27, %xmm27
  valignq $3, %ymm16, %ymm13, %ymm28
  vpaddq %ymm8, %ymm8, %ymm29
  valignq $3, %ymm28, %ymm29, %ymm30
  vpmadd52luq %ymm30, %ymm16, %ymm26
  vpmadd52huq %ymm30, %ymm16, %ymm27
  vpxorq %xmm31, %xmm31, %xmm31
  vpxorq %xmm5, %xmm5, %xmm5
  vpmadd52luq %ymm8, %ymm8, %ymm31
  vpmadd52huq %ymm8, %ymm8, %ymm5
  vpmadd52luq %ymm30, %ymm28, %ymm17
  vpmadd52huq %ymm30, %ymm28, %ymm19
  vpmadd52luq %ymm24, %ymm29, %ymm26
  vpmadd52huq %ymm24, %ymm29, %ymm27
  vpmadd52luq %ymm16, %ymm28, %ymm31
  vpmadd52huq %ymm16, %ymm28, %ymm5
  valignq $1, %ymm28, %ymm29, %ymm4
  valignq $2, %ymm28, %ymm29, %ymm3
  vpmadd52luq %ymm3, %ymm4, %ymm17
  vpmadd52huq %ymm3, %ymm4, %ymm19
  vmovdqu %ymm11, 2432(%r14)
  valignq $2, %ymm16, %ymm13, %ymm11
  vpmadd52luq %ymm4, %ymm11, %ymm26
  vpmadd52huq %ymm4, %ymm11, %ymm27
  vpmadd52luq %ymm24, %ymm4, %ymm31
  vpmadd52huq %ymm24, %ymm4, %ymm5
  vpmadd52luq %ymm11, %ymm29, %ymm17
  vpmadd52huq %ymm11, %ymm29, %ymm19
  valignq $1, %ymm16, %ymm13, %ymm13
  vpmadd52luq %ymm3, %ymm13, %ymm26
  vpmadd52huq %ymm3, %ymm13, %ymm27
  vpmadd52luq %ymm13, %ymm11, %ymm31
  vpmadd52huq %ymm13, %ymm11, %ymm5
  valignq $1, %ymm8, %ymm16, %ymm11
  vpaddq %ymm11, %ymm11, %ymm24
  vpmadd52luq %ymm13, %ymm24, %ymm17
  vpmadd52huq %ymm13, %ymm24, %ymm19
  valignq $2, %ymm8, %ymm16, %ymm8
  vpmadd52luq %ymm8, %ymm24, %ymm26
  vpmadd52huq %ymm8, %ymm24, %ymm27
  vpmadd52luq %ymm11, %ymm30, %ymm31
  vpmadd52huq %ymm11, %ymm30, %ymm5
  vpaddq %ymm8, %ymm8, %ymm11
  vpmadd52luq %ymm16, %ymm11, %ymm17
  vpmadd52huq %ymm16, %ymm11, %ymm19
  vpaddq %ymm26, %ymm26, %ymm11
  vpaddq %ymm27, %ymm27, %ymm13
  vpmadd52luq %ymm28, %ymm28, %ymm11
  vpmadd52huq %ymm28, %ymm28, %ymm13
  vpmadd52luq %ymm8, %ymm3, %ymm31
  vpmadd52huq %ymm8, %ymm3, %ymm5
  vpaddq %ymm17, %ymm17, %ymm17{%k1}
  vpaddq %ymm31, %ymm31, %ymm8
  vmovdqa64 %ymm17, %ymm16
  vpermt2q %ymm8, %ymm18, %ymm16
  vmovdqa64 %ymm19, %ymm24
  vpermt2q %ymm13, %ymm22, %ymm24
  vpsllvq %ymm25, %ymm24, %ymm24
  vpaddq %ymm24, %ymm16, %ymm16
  vmovdqa64 %ymm11, %ymm24
  vpermt2q %ymm8, %ymm22, %ymm24
  vpermt2q %ymm5, %ymm18, %ymm19
  vpsllvq %ymm15, %ymm19, %ymm8
  vpaddq %ymm8, %ymm24, %ymm8
  vpermt2q %ymm17, %ymm23, %ymm11
  vpermt2q %ymm5, %ymm22, %ymm13
  vpsllvq %ymm15, %ymm13, %ymm13
  vpaddq %ymm13, %ymm11, %ymm11
  vpandq %ymm21, %ymm16, %ymm13
  vpandq %ymm10, %ymm8, %ymm10
  vpandq %ymm20, %ymm11, %ymm17
  valignq $3, %ymm8, %ymm11, %ymm11
  vpsrlq $48, %ymm11, %ymm11
  vpsrlq $47, %ymm16, %ymm16
  vpsrlq $47, %ymm8, %ymm8
  vpaddq %ymm11, %ymm13, %ymm11
  vpaddq %ymm16, %ymm10, %ymm10
  vpaddq %ymm8, %ymm17, %ymm8
  vmovdqu64 %ymm6, 128(%r9)
  vmovdqu64 %ymm12, 160(%r9)
  vmovdqu64 %ymm14, 192(%r9)
  vmovdqu64 %ymm6, 512(%r9)
  vmovdqu64 %ymm12, 544(%r9)
  vmovdqu64 %ymm14, 576(%r9)
  vmovdqu64 %ymm1, 224(%r9)
  vmovdqu64 %ymm2, 256(%r9)
  vmovdqu64 %ymm0, 288(%r9)
  vmovdqu64 %ymm7, 320(%r9)
  vmovdqu64 %ymm9, 352(%r9)
  vmovdqu 2432(%r14), %ymm7
  vmovdqu64 %ymm7, 384(%r9)
  vpxorq %xmm7, %xmm7, %xmm7
  vpxorq %xmm9, %xmm9, %xmm9
  valignq $3, %ymm1, %ymm2, %ymm13
  vpmadd52luq %ymm13, %ymm13, %ymm7
  vpmadd52huq %ymm13, %ymm13, %ymm9
  vpxorq %xmm16, %xmm16, %xmm16
  vpxorq %xmm17, %xmm17, %xmm17
  valignq $3, %ymm2, %ymm0, %ymm19
  vpaddq %ymm1, %ymm1, %ymm20
  valignq $3, %ymm19, %ymm20, %ymm21
  vpmadd52luq %ymm21, %ymm2, %ymm16
  vpmadd52huq %ymm21, %ymm2, %ymm17
  vpxorq %xmm24, %xmm24, %xmm24
  vpxorq %xmm26, %xmm26, %xmm26
  vpmadd52luq %ymm1, %ymm1, %ymm24
  vpmadd52huq %ymm1, %ymm1, %ymm26
  vpmadd52luq %ymm21, %ymm19, %ymm7
  vpmadd52huq %ymm21, %ymm19, %ymm9
  vpmadd52luq %ymm13, %ymm20, %ymm16
  vpmadd52huq %ymm13, %ymm20, %ymm17
  vpmadd52luq %ymm2, %ymm19, %ymm24
  vpmadd52huq %ymm2, %ymm19, %ymm26
  valignq $1, %ymm19, %ymm20, %ymm27
  valignq $2, %ymm19, %ymm20, %ymm28
  vpmadd52luq %ymm28, %ymm27, %ymm7
  vpmadd52huq %ymm28, %ymm27, %ymm9
  valignq $2, %ymm2, %ymm0, %ymm29
  vpmadd52luq %ymm27, %ymm29, %ymm16
  vpmadd52huq %ymm27, %ymm29, %ymm17
  vpmadd52luq %ymm13, %ymm27, %ymm24
  vpmadd52huq %ymm13, %ymm27, %ymm26
  vpmadd52luq %ymm29, %ymm20, %ymm7
  vpmadd52huq %ymm29, %ymm20, %ymm9
  valignq $1, %ymm2, %ymm0, %ymm13
  vpmadd52luq %ymm28, %ymm13, %ymm16
  vpmadd52huq %ymm28, %ymm13, %ymm17
  vpmadd52luq %ymm13, %ymm29, %ymm24
  vpmadd52huq %ymm13, %ymm29, %ymm26
  valignq $1, %ymm1, %ymm2, %ymm20
  vpaddq %ymm20, %ymm20, %ymm27
  vpmadd52luq %ymm13, %ymm27, %ymm7
  vpmadd52huq %ymm13, %ymm27, %ymm9
  valignq $2, %ymm1, %ymm2, %ymm13
  vpmadd52luq %ymm13, %ymm27, %ymm16
  vpmadd52huq %ymm13, %ymm27, %ymm17
  vpmadd52luq %ymm20, %ymm21, %ymm24
  vpmadd52huq %ymm20, %ymm21, %ymm26
  vpaddq %ymm13, %ymm13, %ymm20
  vpmadd52luq %ymm2, %ymm20, %ymm7
  vpmadd52huq %ymm2, %ymm20, %ymm9
  vpaddq %ymm16, %ymm16, %ymm16
  vpaddq %ymm17, %ymm17, %ymm17
  vpmadd52luq %ymm19, %ymm19, %ymm16
  vpmadd52huq %ymm19, %ymm19, %ymm17
  vpmadd52luq %ymm13, %ymm28, %ymm24
  vpmadd52huq %ymm13, %ymm28, %ymm26
  vpaddq %ymm7, %ymm7, %ymm7{%k1}
  vpaddq %ymm24, %ymm24, %ymm13
  vmovdqa64 %ymm7, %ymm19
  vpermt2q %ymm13, %ymm18, %ymm19
  vmovdqa64 %ymm9, %ymm20
  vpermt2q %ymm17, %ymm22, %ymm20
  vpsllvq %ymm25, %ymm20, %ymm20
  vpaddq %ymm20, %ymm19, %ymm19
  vmovdqa64 %ymm16, %ymm20
  vpermt2q %ymm13, %ymm22, %ymm20
  vpermt2q %ymm26, %ymm18, %ymm9
  vpsllvq %ymm15, %ymm9, %ymm9
  vpaddq %ymm9, %ymm20, %ymm9
  vpermt2q %ymm7, %ymm23, %ymm16
  vpermt2q %ymm26, %ymm22, %ymm17
  vpsllvq %ymm15, %ymm17, %ymm7
  vpaddq %ymm7, %ymm16, %ymm7
  vpaddq %ymm11, %ymm19, %ymm13
  vpaddq %ymm10, %ymm9, %ymm9
  vpaddq %ymm8, %ymm7, %ymm7
  vpaddq %ymm11, %ymm11, %ymm11
  vpaddq %ymm10, %ymm10, %ymm10
  vpaddq %ymm8, %ymm8, %ymm8
  vpaddq %ymm11, %ymm13, %ymm11
  vpaddq %ymm10, %ymm9, %ymm9
  vpaddq %ymm8, %ymm7, %ymm7
  vmovdqu64 %ymm11, 608(%r9)
  vmovdqu64 %ymm9, 640(%r9)
  vmovdqu64 %ymm7, 672(%r9)
  vpaddq %ymm6, %ymm6, %ymm7
  vpaddq %ymm12, %ymm12, %ymm8
  vpaddq %ymm14, %ymm14, %ymm3
  vpaddq %ymm6, %ymm7, %ymm4
  vpaddq %ymm12, %ymm8, %ymm5
  vpaddq %ymm14, %ymm3, %ymm3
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
  leaq Lu_ifma521lanes0(%rip), %r8
  leaq 2368(%rsp), %r10
  movl $11, %ecx
  jmp Lfastp521_windows_keep
Lfastp521_windows_early:
  movl $1, %ebx
  call Lu_ifma521double
Lfastp521_windows_keep:
  vmovdqu 128(%r9), %ymm6
  vmovdqu %ymm6, 0(%r10)
  vmovdqu 160(%r9), %ymm6
  vmovdqu %ymm6, 32(%r10)
  vmovdqu 192(%r9), %ymm6
  vmovdqu %ymm6, 64(%r10)
  vmovdqu 224(%r9), %ymm6
  vmovdqu %ymm6, 96(%r10)
  vmovdqu 256(%r9), %ymm6
  vmovdqu %ymm6, 128(%r10)
  vmovdqu 288(%r9), %ymm6
  vmovdqu %ymm6, 160(%r10)
  movl $30, %eax
Lfastp521_windows_texts:
  prefetcht1 (%r8)
  prefetcht1 64(%r8)
  subq $-128, %r8
  decl %eax
  jne Lfastp521_windows_texts
  addq $288, %r10
  decl %ecx
  jne Lfastp521_windows_early
  vpbroadcastq Lu_constants+336(%rip), %ymm0
  vmovdqu64 %ymm0, 704(%r9)
  vmovdqu64 %ymm0, 736(%r9)
  vmovdqu Lu_wide+47456(%rip), %ymm0
  vmovdqu64 %ymm0, 768(%r9)
  movl $10, %ecx
Lfastp521_windows_scale:
  subq $288, %r10
  vpxorq %xmm0, %xmm0, %xmm0
  vmovdqu -192(%r10), %ymm1
  vpbroadcastq 784(%r9), %ymm2
  vpmadd52luq %ymm2, %ymm1, %ymm0
  vpxorq %xmm3, %xmm3, %xmm3
  vpmadd52huq %ymm2, %ymm1, %ymm3
  vpxorq %xmm4, %xmm4, %xmm4
  vpbroadcastq 728(%r9), %ymm5
  vpmadd52luq %ymm5, %ymm1, %ymm4
  vpxorq %xmm6, %xmm6, %xmm6
  vpmadd52huq %ymm5, %ymm1, %ymm6
  vpxorq %xmm7, %xmm7, %xmm7
  vpbroadcastq 760(%r9), %ymm8
  vpmadd52luq %ymm8, %ymm1, %ymm7
  vpxorq %xmm9, %xmm9, %xmm9
  vpmadd52huq %ymm8, %ymm1, %ymm9
  vpxorq %xmm10, %xmm10, %xmm10
  vmovdqu -128(%r10), %ymm11
  vmovdqu -160(%r10), %ymm12
  valignq $3, %ymm12, %ymm11, %ymm13
  vpaddq %ymm1, %ymm1, %ymm14
  valignq $1, %ymm13, %ymm14, %ymm15
  vpbroadcastq 720(%r9), %ymm16
  vpmadd52luq %ymm16, %ymm15, %ymm10
  vpxorq %xmm17, %xmm17, %xmm17
  vpmadd52huq %ymm16, %ymm15, %ymm17
  vpxorq %xmm18, %xmm18, %xmm18
  vpbroadcastq 752(%r9), %ymm19
  vpmadd52luq %ymm19, %ymm15, %ymm18
  vpxorq %xmm20, %xmm20, %xmm20
  vpmadd52huq %ymm19, %ymm15, %ymm20
  vpxorq %xmm21, %xmm21, %xmm21
  vpmadd52luq %ymm2, %ymm15, %ymm21
  vpxorq %xmm22, %xmm22, %xmm22
  vpmadd52huq %ymm2, %ymm15, %ymm22
  valignq $1, %ymm1, %ymm12, %ymm15
  vpbroadcastq 776(%r9), %ymm23
  vpmadd52luq %ymm23, %ymm15, %ymm0
  vpmadd52huq %ymm23, %ymm15, %ymm3
  vpmadd52luq %ymm16, %ymm15, %ymm4
  vpmadd52huq %ymm16, %ymm15, %ymm6
  vpmadd52luq %ymm19, %ymm15, %ymm7
  vpmadd52huq %ymm19, %ymm15, %ymm9
  valignq $2, %ymm13, %ymm14, %ymm15
  vpbroadcastq 712(%r9), %ymm24
  vpmadd52luq %ymm24, %ymm15, %ymm10
  vpmadd52huq %ymm24, %ymm15, %ymm17
  vpbroadcastq 744(%r9), %ymm25
  vpmadd52luq %ymm25, %ymm15, %ymm18
  vpmadd52huq %ymm25, %ymm15, %ymm20
  vpmadd52luq %ymm23, %ymm15, %ymm21
  vpmadd52huq %ymm23, %ymm15, %ymm22
  valignq $2, %ymm1, %ymm12, %ymm15
  vpbroadcastq 768(%r9), %ymm26
  vpmadd52luq %ymm26, %ymm15, %ymm0
  vpmadd52huq %ymm26, %ymm15, %ymm3
  vpmadd52luq %ymm24, %ymm15, %ymm4
  vpmadd52huq %ymm24, %ymm15, %ymm6
  vpmadd52luq %ymm25, %ymm15, %ymm7
  vpmadd52huq %ymm25, %ymm15, %ymm9
  valignq $3, %ymm13, %ymm14, %ymm14
  vpbroadcastq 704(%r9), %ymm15
  vpmadd52luq %ymm15, %ymm14, %ymm10
  vpmadd52huq %ymm15, %ymm14, %ymm17
  vpbroadcastq 736(%r9), %ymm27
  vpmadd52luq %ymm27, %ymm14, %ymm18
  vpmadd52huq %ymm27, %ymm14, %ymm20
  vpmadd52luq %ymm26, %ymm14, %ymm21
  vpmadd52huq %ymm26, %ymm14, %ymm22
  valignq $3, %ymm1, %ymm12, %ymm1
  vpmadd52luq %ymm8, %ymm1, %ymm0
  vpmadd52huq %ymm8, %ymm1, %ymm3
  vpmadd52luq %ymm15, %ymm1, %ymm4
  vpaddq %ymm4, %ymm4, %ymm4
  vpmadd52huq %ymm15, %ymm1, %ymm6
  vpaddq %ymm6, %ymm6, %ymm6
  vpmadd52luq %ymm27, %ymm1, %ymm7
  vpmadd52huq %ymm27, %ymm1, %ymm9
  vpmadd52luq %ymm19, %ymm12, %ymm10
  vpmadd52huq %ymm19, %ymm12, %ymm17
  vpmadd52luq %ymm2, %ymm12, %ymm18
  vpmadd52huq %ymm2, %ymm12, %ymm20
  vpmadd52luq %ymm5, %ymm12, %ymm7
  vpmadd52huq %ymm5, %ymm12, %ymm9
  valignq $1, %ymm12, %ymm11, %ymm1
  vpmadd52luq %ymm25, %ymm1, %ymm0
  vpmadd52huq %ymm25, %ymm1, %ymm3
  vpmadd52luq %ymm23, %ymm1, %ymm18
  vpmadd52huq %ymm23, %ymm1, %ymm20
  vpmadd52luq %ymm16, %ymm1, %ymm7
  vpmadd52huq %ymm16, %ymm1, %ymm9
  valignq $2, %ymm12, %ymm11, %ymm1
  vpmadd52luq %ymm27, %ymm1, %ymm10
  vpmadd52huq %ymm27, %ymm1, %ymm17
  vpmadd52luq %ymm26, %ymm1, %ymm18
  vpmadd52huq %ymm26, %ymm1, %ymm20
  vpmadd52luq %ymm24, %ymm1, %ymm7
  vpmadd52huq %ymm24, %ymm1, %ymm9
  vpmadd52luq %ymm5, %ymm13, %ymm0
  vpmadd52huq %ymm5, %ymm13, %ymm3
  vpmadd52luq %ymm8, %ymm13, %ymm18
  vpmadd52huq %ymm8, %ymm13, %ymm20
  vpmadd52luq %ymm15, %ymm13, %ymm7
  vpaddq %ymm7, %ymm7, %ymm1
  vpmadd52huq %ymm15, %ymm13, %ymm9
  vpaddq %ymm9, %ymm9, %ymm2
  vpaddq %ymm10, %ymm0, %ymm0
  vpaddq %ymm4, %ymm18, %ymm4
  vpaddq %ymm1, %ymm21, %ymm1
  vpaddq %ymm17, %ymm3, %ymm3
  vpaddq %ymm6, %ymm20, %ymm5
  vpaddq %ymm2, %ymm22, %ymm2
  valignq $3, %ymm5, %ymm2, %ymm2
  vpsllq $4, %ymm2, %ymm2
  vpsllq $5, %ymm3, %ymm3
  vpsllq $5, %ymm5, %ymm5
  vpaddq %ymm2, %ymm0, %ymm0
  vpaddq %ymm3, %ymm4, %ymm2
  vpaddq %ymm5, %ymm1, %ymm1
  vpandq Lu_constants+384(%rip){1to4}, %ymm0, %ymm3
  vpandq Lu_wide+36480(%rip), %ymm2, %ymm4
  vpandq Lu_constants+288(%rip){1to4}, %ymm1, %ymm5
  valignq $3, %ymm2, %ymm1, %ymm1
  vpsrlq $48, %ymm1, %ymm1
  vpsrlq $47, %ymm0, %ymm0
  vpsrlq $47, %ymm2, %ymm2
  vpaddq %ymm1, %ymm3, %ymm1
  vpaddq %ymm0, %ymm4, %ymm0
  vpaddq %ymm2, %ymm5, %ymm2
  vmovdqu64 %ymm1, -96(%r10)
  vmovdqu64 %ymm0, -64(%r10)
  vmovdqu64 %ymm2, -32(%r10)
  vmovdqu64 %ymm1, 704(%r9)
  vmovdqu64 %ymm0, 736(%r9)
  vmovdqu64 %ymm2, 768(%r9)
  decl %ecx
  jne Lfastp521_windows_scale
  kmovw %k0, %r11d
  andl $256, %r11d
Lfastp521_windows_lanes:
  leaq 17856(%rsp), %rdi
  leaq 2368(%rsp), %rsi
  leaq 2944(%rsp), %rdx
  leaq 3232(%rsp), %rcx
  leaq 3520(%rsp), %r8
  call Lu_ifma521lanes30
  leaq 18208(%rsp), %rdi
  leaq 2560(%rsp), %rsi
  leaq 3136(%rsp), %rdx
  leaq 3424(%rsp), %rcx
  leaq 3712(%rsp), %r8
Lu_calls389:
  prefetcht1 Lu_calls389+512(%rip)
  call Lu_ifma521lanes30
  leaq 18560(%rsp), %rdi
  leaq 3808(%rsp), %rsi
  leaq 4384(%rsp), %rdx
  leaq 4672(%rsp), %rcx
  leaq 4960(%rsp), %r8
  call Lu_ifma521lanes30
  leaq 18912(%rsp), %rdi
  leaq Lfastp521_windows_chain(%rip), %r10
  leaq 18208(%rsp), %rsi
Lu_calls390:
  prefetcht1 Lu_calls390+512(%rip)
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  leaq 19264(%rsp), %rdi
  leaq 4000(%rsp), %rsi
  leaq 4576(%rsp), %rdx
  leaq 4864(%rsp), %rcx
  leaq 5152(%rsp), %r8
  call Lu_ifma521lanes30
  leaq 19616(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 18912(%rsp), %rdx
Lu_calls391:
  prefetcht1 Lu_calls391+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free5
  lfence
Lfastp521_windows_free5:
  leaq 17856(%rsp), %rdi
  leaq 19264(%rsp), %rsi
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  leaq 19968(%rsp), %rdi
  leaq 19616(%rsp), %rsi
Lu_calls392:
  prefetcht1 Lu_calls392+512(%rip)
  call Lu_ifma521lanes31
  leaq 20320(%rsp), %rdi
  leaq 18560(%rsp), %rsi
  leaq 17856(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free8
  lfence
Lfastp521_windows_free8:
  leaq 18560(%rsp), %rdi
  leaq 2464(%rsp), %rsi
  leaq 3040(%rsp), %rdx
  leaq 3328(%rsp), %rcx
  leaq 3616(%rsp), %r8
Lu_calls393:
  prefetcht1 Lu_calls393+512(%rip)
  call Lu_ifma521lanes30
  leaq 20672(%rsp), %rdi
  leaq 20320(%rsp), %rsi
  call Lu_ifma521lanes32
  leaq 21024(%rsp), %rdi
  leaq 18208(%rsp), %rsi
  leaq 18912(%rsp), %rdx
Lu_calls394:
  prefetcht1 Lu_calls394+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 18208(%rsp), %rdi
  leaq 19968(%rsp), %rsi
  leaq 20672(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free12
  lfence
Lfastp521_windows_free12:
  leaq 18912(%rsp), %rdi
  leaq 18560(%rsp), %rsi
  leaq 21024(%rsp), %rdx
Lu_calls395:
  prefetcht1 Lu_calls395+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 18560(%rsp), %rdi
  leaq 21024(%rsp), %rbx
  leaq 18208(%rsp), %rsi
  call Lu_ifma521lanes27
  leaq 21376(%rsp), %rdi
  leaq 21728(%rsp), %rbx
  leaq 18912(%rsp), %rsi
Lu_calls396:
  prefetcht1 Lu_calls396+512(%rip)
  call Lu_ifma521lanes33
  leaq 22080(%rsp), %rdi
  leaq 18208(%rsp), %rsi
  leaq 18560(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free16
  lfence
Lfastp521_windows_free16:
  leaq 18208(%rsp), %rdi
  leaq 5248(%rsp), %rsi
  leaq 5248(%rsp), %rdx
  leaq 5248(%rsp), %rcx
  leaq 5248(%rsp), %r8
Lu_calls397:
  prefetcht1 Lu_calls397+512(%rip)
  call Lu_ifma521lanes30
  leaq 18560(%rsp), %rdi
  leaq 22080(%rsp), %rsi
  call Lu_ifma521lanes28
  leaq 22432(%rsp), %rdi
  leaq 19616(%rsp), %rsi
  leaq 20320(%rsp), %rdx
  leaq 18208(%rsp), %rcx
Lu_calls398:
  prefetcht1 Lu_calls398+512(%rip)
  call Lu_ifma521lanes34
  leaq 18208(%rsp), %rdi
  leaq 22080(%rsp), %rsi
  leaq 18560(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 22080(%rsp), %rdi
  leaq 21024(%rsp), %rsi
  leaq 18560(%rsp), %rdx
Lu_calls399:
  prefetcht1 Lu_calls399+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free21
  lfence
Lfastp521_windows_free21:
  leaq 18560(%rsp), %rdi
  leaq 18208(%rsp), %rsi
  call Lu_ifma521lanes2
  leaq 21024(%rsp), %rdi
  leaq 22080(%rsp), %rsi
  leaq 20672(%rsp), %rdx
Lu_calls400:
  prefetcht1 Lu_calls400+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 20672(%rsp), %rdi
  leaq 18560(%rsp), %rsi
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  testl %r11d, %r11d
  je Lfastp521_windows_free24
  lfence
Lfastp521_windows_free24:
  leaq 18560(%rsp), %rdi
  leaq 21728(%rsp), %rsi
  leaq 21024(%rsp), %rdx
Lu_calls401:
  prefetcht1 Lu_calls401+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 21024(%rsp), %rdi
  leaq 19616(%rsp), %rsi
  leaq 20672(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free26
  lfence
Lfastp521_windows_free26:
  leaq 19616(%rsp), %rdi
  leaq 22432(%rsp), %rsi
  leaq 20672(%rsp), %rdx
Lu_calls402:
  prefetcht1 Lu_calls402+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 21728(%rsp), %rdi
  leaq 21024(%rsp), %rsi
  call Lu_ifma521lanes35
  leaq 22432(%rsp), %rdi
  leaq 20320(%rsp), %rsi
  leaq 20672(%rsp), %rdx
Lu_calls403:
  prefetcht1 Lu_calls403+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free29
  lfence
Lfastp521_windows_free29:
  leaq 20320(%rsp), %rdi
  leaq 18560(%rsp), %rsi
  leaq 21728(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 21728(%rsp), %rdi
  leaq 3904(%rsp), %rsi
  leaq 4480(%rsp), %rdx
  leaq 4768(%rsp), %rcx
  leaq 5056(%rsp), %r8
Lu_calls404:
  prefetcht1 Lu_calls404+512(%rip)
  call Lu_ifma521lanes30
  leaq 22784(%rsp), %rdi
  leaq 23136(%rsp), %rbx
  leaq 21024(%rsp), %rsi
  leaq 20320(%rsp), %rdx
  call Lu_ifma521lanes36
  leaq 20320(%rsp), %rdi
  leaq 19264(%rsp), %rsi
  leaq 17856(%rsp), %rdx
Lu_calls405:
  prefetcht1 Lu_calls405+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free33
  lfence
Lfastp521_windows_free33:
  leaq 17856(%rsp), %rdi
  leaq 19264(%rsp), %rbx
  leaq 19616(%rsp), %rsi
  leaq 23136(%rsp), %rdx
  call Lu_ifma521lanes37
  leaq 21024(%rsp), %rdi
  leaq 21728(%rsp), %rsi
  leaq 20320(%rsp), %rdx
Lu_calls406:
  prefetcht1 Lu_calls406+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 20320(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 19264(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free36
  lfence
Lfastp521_windows_free36:
  leaq 21728(%rsp), %rdi
  leaq 23488(%rsp), %rbx
  leaq 21024(%rsp), %rsi
Lu_calls407:
  prefetcht1 Lu_calls407+512(%rip)
  call Lu_ifma521lanes38
  leaq 23840(%rsp), %rdi
  leaq 19968(%rsp), %rsi
  call Lu_ifma521lanes39
  leaq 19968(%rsp), %rdi
  leaq 22432(%rsp), %rsi
Lu_calls408:
  prefetcht1 Lu_calls408+512(%rip)
  call Lu_ifma521lanes35
  leaq 24192(%rsp), %rdi
  leaq 22080(%rsp), %rsi
  leaq 23840(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 22080(%rsp), %rdi
  leaq 23488(%rsp), %rsi
  leaq 24192(%rsp), %rdx
Lu_calls409:
  prefetcht1 Lu_calls409+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free41
  lfence
Lfastp521_windows_free41:
  leaq 23488(%rsp), %rdi
  leaq 22080(%rsp), %rsi
  leaq 19968(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 19968(%rsp), %rdi
  leaq 5344(%rsp), %rsi
  leaq 5344(%rsp), %rdx
  leaq 5344(%rsp), %rcx
  leaq 5344(%rsp), %r8
Lu_calls410:
  prefetcht1 Lu_calls410+512(%rip)
  call Lu_ifma521lanes30
  leaq 23840(%rsp), %rdi
  leaq 24192(%rsp), %rbx
  leaq 22432(%rsp), %rsi
  leaq 23488(%rsp), %rdx
  call Lu_ifma521lanes36
  leaq 22432(%rsp), %rdi
  leaq 18912(%rsp), %rsi
  leaq 21024(%rsp), %rdx
  leaq 19968(%rsp), %rcx
Lu_calls411:
  prefetcht1 Lu_calls411+512(%rip)
  call Lu_ifma521lanes40
  leaq 18912(%rsp), %rdi
  leaq 19968(%rsp), %rbx
  leaq 19616(%rsp), %rsi
  leaq 24192(%rsp), %rdx
  call Lu_ifma521lanes41
  leaq 21024(%rsp), %rdi
  leaq 22432(%rsp), %rsi
Lu_calls412:
  prefetcht1 Lu_calls412+512(%rip)
  call Lu_ifma521lanes2
  leaq 22432(%rsp), %rdi
  leaq 18912(%rsp), %rsi
  leaq 19968(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free48
  lfence
Lfastp521_windows_free48:
  leaq 23488(%rsp), %rdi
  leaq Lu_ifma521add(%rip), %r10
  leaq 18208(%rsp), %rsi
  leaq 20672(%rsp), %rdx
Lu_calls413:
  prefetcht1 Lu_calls413+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 20672(%rsp), %rdi
  leaq 20320(%rsp), %rsi
  leaq 22432(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free50
  lfence
Lfastp521_windows_free50:
  leaq 24544(%rsp), %rdi
  leaq 21024(%rsp), %rsi
  leaq 23488(%rsp), %rdx
Lu_calls414:
  prefetcht1 Lu_calls414+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 21024(%rsp), %rdi
  leaq 24896(%rsp), %rbx
  leaq 20672(%rsp), %rsi
  call Lu_ifma521lanes27
  leaq 25248(%rsp), %rdi
  leaq 21376(%rsp), %rsi
  leaq 23488(%rsp), %rdx
Lu_calls415:
  prefetcht1 Lu_calls415+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free53
  lfence
Lfastp521_windows_free53:
  leaq 21376(%rsp), %rdi
  leaq 20672(%rsp), %rsi
  leaq 21024(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 20672(%rsp), %rdi
  leaq 25248(%rsp), %rsi
Lu_calls416:
  prefetcht1 Lu_calls416+512(%rip)
  call Lu_ifma521lanes42
  leaq 21024(%rsp), %rdi
  leaq 21376(%rsp), %rsi
  call Lu_ifma521lanes28
  leaq 25600(%rsp), %rdi
  leaq 18560(%rsp), %rsi
  leaq 22784(%rsp), %rdx
  leaq 20672(%rsp), %rcx
Lu_calls417:
  prefetcht1 Lu_calls417+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes43
  testl %r11d, %r11d
  je Lfastp521_windows_free57
  lfence
Lfastp521_windows_free57:
  leaq 18560(%rsp), %rdi
  leaq 21376(%rsp), %rsi
  leaq 21024(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 20672(%rsp), %rdi
  leaq 25248(%rsp), %rsi
  leaq 25600(%rsp), %rdx
Lu_calls418:
  prefetcht1 Lu_calls418+512(%rip)
  call Lu_ifma521lanes44
  leaq 21376(%rsp), %rdi
  leaq 22784(%rsp), %rbx
  leaq 18560(%rsp), %rsi
  call Lu_ifma521lanes45
  leaq 25248(%rsp), %rdi
  leaq 25600(%rsp), %rbx
  leaq 24544(%rsp), %rsi
  leaq 20672(%rsp), %rdx
Lu_calls419:
  prefetcht1 Lu_calls419+512(%rip)
  call Lu_ifma521lanes46
  leaq 25952(%rsp), %rdi
  leaq 21376(%rsp), %rsi
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  testl %r11d, %r11d
  je Lfastp521_windows_free62
  lfence
Lfastp521_windows_free62:
  leaq 21376(%rsp), %rdi
  leaq 24896(%rsp), %rsi
  leaq 21024(%rsp), %rdx
Lu_calls420:
  prefetcht1 Lu_calls420+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 2368(%rsp), %rdi
  leaq 23136(%rsp), %rsi
  leaq 25952(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free64
  lfence
Lfastp521_windows_free64:
  leaq 21024(%rsp), %rdi
  leaq 21376(%rsp), %rsi
  leaq 22432(%rsp), %rdx
Lu_calls421:
  prefetcht1 Lu_calls421+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 22432(%rsp), %rdi
  leaq 19616(%rsp), %rsi
  leaq 25952(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free66
  lfence
Lfastp521_windows_free66:
  leaq 19616(%rsp), %rdi
  leaq 21024(%rsp), %rsi
  leaq 19264(%rsp), %rdx
Lu_calls422:
  prefetcht1 Lu_calls422+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 19264(%rsp), %rdi
  leaq 23136(%rsp), %rbx
  leaq 2368(%rsp), %rsi
  leaq 22432(%rsp), %rdx
  call Lu_ifma521lanes47
  leaq 24896(%rsp), %rdi
  leaq 25248(%rsp), %rsi
  leaq 19616(%rsp), %rdx
Lu_calls423:
  prefetcht1 Lu_calls423+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free69
  lfence
Lfastp521_windows_free69:
  leaq 25248(%rsp), %rdi
  leaq 25600(%rsp), %rsi
  leaq 19616(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 2720(%rsp), %rdi
  leaq 24896(%rsp), %rsi
  leaq 19264(%rsp), %rdx
Lu_calls424:
  prefetcht1 Lu_calls424+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  testl %r11d, %r11d
  je Lfastp521_windows_free71
  lfence
Lfastp521_windows_free71:
  leaq 3072(%rsp), %rdi
  leaq 25248(%rsp), %rsi
  leaq 19264(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 19264(%rsp), %rdi
  leaq 20672(%rsp), %rsi
  leaq 24544(%rsp), %rdx
Lu_calls425:
  prefetcht1 Lu_calls425+512(%rip)
  call Lu_ifma521lanes48
  leaq 19616(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  call Lu_ifma521lanes39
  leaq 5184(%rsp), %rdi
  leaq 24192(%rsp), %rsi
  leaq 25952(%rsp), %rdx
Lu_calls426:
  prefetcht1 Lu_calls426+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free75
  lfence
Lfastp521_windows_free75:
  leaq 17856(%rsp), %rdi
  leaq 21024(%rsp), %rsi
  leaq 19616(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 19616(%rsp), %rdi
  leaq 21728(%rsp), %rsi
  leaq 23488(%rsp), %rdx
Lu_calls427:
  prefetcht1 Lu_calls427+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free77
  lfence
Lfastp521_windows_free77:
  leaq 21024(%rsp), %rdi
  leaq 19264(%rsp), %rsi
  leaq 17856(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 17856(%rsp), %rdi
  leaq 19616(%rsp), %rsi
Lu_calls428:
  prefetcht1 Lu_calls428+512(%rip)
  call Lu_ifma521lanes49
  leaq 3424(%rsp), %rdi
  leaq 21024(%rsp), %rsi
  leaq 23136(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  testl %r11d, %r11d
  je Lfastp521_windows_free80
  lfence
Lfastp521_windows_free80:
  leaq 19264(%rsp), %rdi
  leaq 22080(%rsp), %rsi
  leaq 23840(%rsp), %rdx
  leaq 17856(%rsp), %rcx
Lu_calls429:
  prefetcht1 Lu_calls429+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes43
  leaq 17856(%rsp), %rdi
  leaq 20320(%rsp), %rsi
  call Lu_ifma521lanes18
  leaq 20320(%rsp), %rdi
  leaq 19616(%rsp), %rsi
  leaq 19264(%rsp), %rdx
Lu_calls430:
  prefetcht1 Lu_calls430+512(%rip)
  call Lu_ifma521lanes44
  leaq 19264(%rsp), %rdi
  leaq 21376(%rsp), %rsi
  leaq 17856(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free84
  lfence
Lfastp521_windows_free84:
  leaq 17856(%rsp), %rdi
  leaq 19616(%rsp), %rbx
  leaq 24544(%rsp), %rsi
  leaq 20320(%rsp), %rdx
Lu_calls431:
  prefetcht1 Lu_calls431+512(%rip)
  call Lu_ifma521lanes50
  leaq 21376(%rsp), %rdi
  leaq 19264(%rsp), %rsi
  leaq 19968(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 19968(%rsp), %rdi
  leaq 21728(%rsp), %rbx
  leaq 5184(%rsp), %rsi
  leaq 22432(%rsp), %rdx
Lu_calls432:
  prefetcht1 Lu_calls432+512(%rip)
  call Lu_ifma521lanes51
  leaq 22080(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 21376(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free88
  lfence
Lfastp521_windows_free88:
  leaq 17856(%rsp), %rdi
  leaq 19616(%rsp), %rsi
  leaq 21376(%rsp), %rdx
Lu_calls433:
  prefetcht1 Lu_calls433+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 5536(%rsp), %rdi
  leaq 22080(%rsp), %rsi
  leaq 19968(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  testl %r11d, %r11d
  je Lfastp521_windows_free90
  lfence
Lfastp521_windows_free90:
  leaq 5888(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 19968(%rsp), %rdx
Lu_calls434:
  prefetcht1 Lu_calls434+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 19616(%rsp), %rdi
  leaq 20320(%rsp), %rsi
  leaq 24544(%rsp), %rdx
  call Lu_ifma521lanes52
  leaq 19968(%rsp), %rdi
  leaq 18912(%rsp), %rsi
Lu_calls435:
  prefetcht1 Lu_calls435+512(%rip)
  call Lu_ifma521lanes39
  leaq 18912(%rsp), %rdi
  leaq 19264(%rsp), %rsi
  leaq 19968(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free94
  lfence
Lfastp521_windows_free94:
  leaq 19264(%rsp), %rdi
  leaq 19616(%rsp), %rsi
  leaq 18912(%rsp), %rdx
Lu_calls436:
  prefetcht1 Lu_calls436+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 6240(%rsp), %rdi
  leaq 19264(%rsp), %rsi
  leaq 21728(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  testl %r11d, %r11d
  je Lfastp521_windows_free96
  lfence
Lfastp521_windows_free96:
  leaq 9056(%rsp), %rdi
  leaq 8000(%rsp), %rbx
  leaq 2368(%rsp), %rsi
  leaq 96(%rsp), %rdx
Lu_calls437:
  prefetcht1 Lu_calls437+512(%rip)
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes53
  leaq 8352(%rsp), %rdi
  leaq 8704(%rsp), %rbx
  leaq 2368(%rsp), %rsi
  leaq 160(%rsp), %rdx
  leaq Lu_wide+47872(%rip), %rax
  call Lu_ifma521lanes53
  leaq 10464(%rsp), %rdi
  leaq 9408(%rsp), %rbx
  leaq 2368(%rsp), %rsi
  leaq 224(%rsp), %rdx
Lu_calls438:
  prefetcht1 Lu_calls438+512(%rip)
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes53
  leaq 18912(%rsp), %rdi
  leaq 9056(%rsp), %rsi
  leaq 8352(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 9760(%rsp), %rdi
  leaq 10112(%rsp), %rbx
  leaq 2368(%rsp), %rsi
  leaq 288(%rsp), %rdx
Lu_calls439:
  prefetcht1 Lu_calls439+512(%rip)
  leaq Lu_wide+47872(%rip), %rax
  call Lu_ifma521lanes53
  leaq 11872(%rsp), %rdi
  leaq 10816(%rsp), %rbx
  leaq 2368(%rsp), %rsi
  leaq 352(%rsp), %rdx
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes53
  leaq 19616(%rsp), %rdi
  leaq 10464(%rsp), %rsi
  leaq 9760(%rsp), %rdx
Lu_calls440:
  prefetcht1 Lu_calls440+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free103
  lfence
Lfastp521_windows_free103:
  leaq 11168(%rsp), %rdi
  leaq 11520(%rsp), %rbx
  leaq 2368(%rsp), %rsi
  leaq 416(%rsp), %rdx
  leaq Lu_wide+47872(%rip), %rax
  call Lu_ifma521lanes53
  leaq 19968(%rsp), %rdi
  leaq 18912(%rsp), %rsi
  leaq 19616(%rsp), %rdx
Lu_calls441:
  prefetcht1 Lu_calls441+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 21376(%rsp), %rdi
  leaq 11872(%rsp), %rsi
  leaq 11168(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free106
  lfence
Lfastp521_windows_free106:
  leaq 13280(%rsp), %rdi
  leaq 12224(%rsp), %rbx
  leaq 2368(%rsp), %rsi
  leaq 480(%rsp), %rdx
Lu_calls442:
  prefetcht1 Lu_calls442+512(%rip)
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes53
  leaq 12576(%rsp), %rdi
  leaq 12928(%rsp), %rbx
  leaq 2368(%rsp), %rsi
  leaq 544(%rsp), %rdx
  leaq Lu_wide+47872(%rip), %rax
  call Lu_ifma521lanes53
  leaq 21728(%rsp), %rdi
  leaq 16448(%rsp), %rbx
  leaq 2368(%rsp), %rsi
  leaq 864(%rsp), %rdx
Lu_calls443:
  prefetcht1 Lu_calls443+512(%rip)
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes53
  leaq 22432(%rsp), %rdi
  leaq 13280(%rsp), %rsi
  leaq 12576(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 14688(%rsp), %rdi
  leaq 13632(%rsp), %rbx
  leaq 2368(%rsp), %rsi
  leaq 608(%rsp), %rdx
Lu_calls444:
  prefetcht1 Lu_calls444+512(%rip)
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes53
  leaq 23136(%rsp), %rdi
  leaq 21376(%rsp), %rsi
  leaq 22432(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free112
  lfence
Lfastp521_windows_free112:
  leaq 13984(%rsp), %rdi
  leaq 14336(%rsp), %rbx
  leaq 2368(%rsp), %rsi
  leaq 672(%rsp), %rdx
Lu_calls445:
  prefetcht1 Lu_calls445+512(%rip)
  leaq Lu_wide+47872(%rip), %rax
  call Lu_ifma521lanes53
  leaq 23488(%rsp), %rdi
  leaq 19968(%rsp), %rsi
  leaq 23136(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 23840(%rsp), %rdi
  leaq 14688(%rsp), %rsi
  leaq 13984(%rsp), %rdx
Lu_calls446:
  prefetcht1 Lu_calls446+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free115
  lfence
Lfastp521_windows_free115:
  leaq 16096(%rsp), %rdi
  leaq 15040(%rsp), %rbx
  leaq 2368(%rsp), %rsi
  leaq 736(%rsp), %rdx
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes53
  leaq 15392(%rsp), %rdi
  leaq 15744(%rsp), %rbx
  leaq 2368(%rsp), %rsi
  leaq 800(%rsp), %rdx
Lu_calls447:
  prefetcht1 Lu_calls447+512(%rip)
  leaq Lu_wide+47872(%rip), %rax
  call Lu_ifma521lanes53
  leaq 24192(%rsp), %rdi
  leaq 18208(%rsp), %rsi
  leaq 22784(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 18208(%rsp), %rdi
  leaq 16096(%rsp), %rsi
  leaq 15392(%rsp), %rdx
Lu_calls448:
  prefetcht1 Lu_calls448+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free119
  lfence
Lfastp521_windows_free119:
  leaq 22784(%rsp), %rdi
  leaq 20672(%rsp), %rsi
  call Lu_ifma521lanes2
  leaq 20672(%rsp), %rdi
  leaq 23840(%rsp), %rsi
  leaq 18208(%rsp), %rdx
Lu_calls449:
  prefetcht1 Lu_calls449+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 24544(%rsp), %rdi
  leaq 18560(%rsp), %rsi
  leaq 25952(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free122
  lfence
Lfastp521_windows_free122:
  leaq 18560(%rsp), %rdi
  leaq 21728(%rsp), %rsi
  leaq 20672(%rsp), %rdx
Lu_calls450:
  prefetcht1 Lu_calls450+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 3776(%rsp), %rdi
  leaq 22784(%rsp), %rsi
  leaq 24544(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free124
  lfence
Lfastp521_windows_free124:
  leaq 22784(%rsp), %rdi
  leaq 23488(%rsp), %rsi
  leaq 18560(%rsp), %rdx
Lu_calls451:
  prefetcht1 Lu_calls451+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 25600(%rsp), %rdi
  leaq 2368(%rsp), %rsi
  leaq 2720(%rsp), %rdx
  call Lu_ifma521lanes13
  leaq 25952(%rsp), %rdi
  leaq 26304(%rsp), %rbx
  leaq 22784(%rsp), %rsi
Lu_calls452:
  prefetcht1 Lu_calls452+512(%rip)
  call Lu_ifma521lanes27
  leaq 26656(%rsp), %rdi
  leaq 3776(%rsp), %rsi
  call Lu_ifma521lanes25
  leaq 27008(%rsp), %rdi
  leaq 22784(%rsp), %rsi
  leaq 25952(%rsp), %rdx
Lu_calls453:
  prefetcht1 Lu_calls453+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free129
  lfence
Lfastp521_windows_free129:
  leaq 4128(%rsp), %rdi
  leaq 24896(%rsp), %rsi
  leaq 25600(%rsp), %rdx
  leaq 26656(%rsp), %rcx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes43
  leaq 22784(%rsp), %rdi
  leaq 27008(%rsp), %rsi
Lu_calls454:
  prefetcht1 Lu_calls454+512(%rip)
  call Lu_ifma521lanes28
  leaq 24896(%rsp), %rdi
  leaq 2368(%rsp), %rsi
  leaq 3072(%rsp), %rdx
  call Lu_ifma521lanes13
  leaq 25600(%rsp), %rdi
  leaq 27008(%rsp), %rsi
  leaq 22784(%rsp), %rdx
Lu_calls455:
  prefetcht1 Lu_calls455+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free133
  lfence
Lfastp521_windows_free133:
  leaq 4480(%rsp), %rdi
  leaq 25248(%rsp), %rsi
  leaq 24896(%rsp), %rdx
  leaq 3776(%rsp), %rcx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes43
  leaq 24896(%rsp), %rdi
  leaq 25600(%rsp), %rsi
  leaq 24192(%rsp), %rdx
Lu_calls456:
  prefetcht1 Lu_calls456+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free135
  lfence
Lfastp521_windows_free135:
  leaq 24192(%rsp), %rdi
  leaq 2368(%rsp), %rsi
  leaq 3424(%rsp), %rdx
  call Lu_ifma521lanes13
  leaq 25248(%rsp), %rdi
  leaq 20320(%rsp), %rsi
Lu_calls457:
  prefetcht1 Lu_calls457+512(%rip)
  call Lu_ifma521lanes2
  leaq 4832(%rsp), %rdi
  leaq 21024(%rsp), %rsi
  leaq 24192(%rsp), %rdx
  leaq 26656(%rsp), %rcx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes43
  leaq 6592(%rsp), %rdi
  leaq 25248(%rsp), %rsi
  leaq 24544(%rsp), %rdx
Lu_calls458:
  prefetcht1 Lu_calls458+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free139
  lfence
Lfastp521_windows_free139:
  leaq 20320(%rsp), %rdi
  leaq 5184(%rsp), %rsi
  leaq 5536(%rsp), %rdx
  call Lu_ifma521lanes13
  leaq 21024(%rsp), %rdi
  leaq 6592(%rsp), %rsi
Lu_calls459:
  prefetcht1 Lu_calls459+512(%rip)
  call Lu_ifma521lanes25
  leaq 24192(%rsp), %rdi
  leaq 5184(%rsp), %rsi
  leaq 5888(%rsp), %rdx
  call Lu_ifma521lanes13
  leaq 6944(%rsp), %rdi
  leaq 22080(%rsp), %rsi
  leaq 20320(%rsp), %rdx
  leaq 21024(%rsp), %rcx
Lu_calls460:
  prefetcht1 Lu_calls460+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes43
  leaq 7296(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 24192(%rsp), %rdx
  leaq 6592(%rsp), %rcx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes43
  testl %r11d, %r11d
  je Lfastp521_windows_free144
  lfence
Lfastp521_windows_free144:
  leaq 17856(%rsp), %rdi
  leaq 5184(%rsp), %rsi
  leaq 6240(%rsp), %rdx
Lu_calls461:
  prefetcht1 Lu_calls461+512(%rip)
  call Lu_ifma521lanes13
  leaq 20320(%rsp), %rdi
  leaq 26304(%rsp), %rsi
  leaq 22784(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 7648(%rsp), %rdi
  leaq 19264(%rsp), %rsi
  leaq 17856(%rsp), %rdx
  leaq 21024(%rsp), %rcx
Lu_calls462:
  prefetcht1 Lu_calls462+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes43
  testl %r11d, %r11d
  je Lfastp521_windows_free147
  lfence
Lfastp521_windows_free147:
  leaq 17856(%rsp), %rdi
  leaq 20320(%rsp), %rsi
  leaq 18560(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 18560(%rsp), %rdi
  leaq 19264(%rsp), %rbx
  leaq 3776(%rsp), %rsi
  leaq 96(%rsp), %rdx
Lu_calls463:
  prefetcht1 Lu_calls463+512(%rip)
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes54
  leaq 21024(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 23136(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free150
  lfence
Lfastp521_windows_free150:
  leaq 22080(%rsp), %rdi
  leaq 25600(%rsp), %rsi
Lu_calls464:
  prefetcht1 Lu_calls464+512(%rip)
  call Lu_ifma521lanes2
  leaq 22784(%rsp), %rdi
  leaq 21024(%rsp), %rsi
  leaq 19616(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 19616(%rsp), %rdi
  leaq 22080(%rsp), %rsi
Lu_calls465:
  prefetcht1 Lu_calls465+512(%rip)
  leaq Lu_wide+45248(%rip), %rax
  call Lu_ifma521lanes6
  testl %r11d, %r11d
  je Lfastp521_windows_free153
  lfence
Lfastp521_windows_free153:
  leaq 22080(%rsp), %rdi
  leaq 22784(%rsp), %rsi
  leaq 8352(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 23136(%rsp), %rdi
  leaq 8000(%rsp), %rsi
  leaq 19616(%rsp), %rdx
Lu_calls466:
  prefetcht1 Lu_calls466+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free155
  lfence
Lfastp521_windows_free155:
  leaq 24192(%rsp), %rdi
  leaq 18560(%rsp), %rsi
  leaq 22080(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 18560(%rsp), %rdi
  leaq 25600(%rsp), %rsi
  leaq 19616(%rsp), %rdx
Lu_calls467:
  prefetcht1 Lu_calls467+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free157
  lfence
Lfastp521_windows_free157:
  leaq 8000(%rsp), %rdi
  leaq 24192(%rsp), %rsi
  leaq 23136(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 22080(%rsp), %rdi
  leaq 24544(%rsp), %rbx
  leaq 3776(%rsp), %rsi
  leaq 160(%rsp), %rdx
Lu_calls468:
  prefetcht1 Lu_calls468+512(%rip)
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes54
  leaq 25248(%rsp), %rdi
  leaq 8000(%rsp), %rsi
  leaq 23136(%rsp), %rdx
  call Lu_ifma521lanes8
  leaq 23136(%rsp), %rdi
  leaq 9056(%rsp), %rsi
Lu_calls469:
  prefetcht1 Lu_calls469+512(%rip)
  call Lu_ifma521lanes39
  leaq 8352(%rsp), %rdi
  leaq 24192(%rsp), %rsi
  leaq 25248(%rsp), %rdx
  leaq 19264(%rsp), %rcx
  leaq 18560(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  testl %r11d, %r11d
  je Lfastp521_windows_free162
  lfence
Lfastp521_windows_free162:
  leaq 19264(%rsp), %rdi
  leaq 22784(%rsp), %rsi
  leaq 23136(%rsp), %rdx
Lu_calls470:
  prefetcht1 Lu_calls470+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 22784(%rsp), %rdi
  leaq 8704(%rsp), %rsi
  leaq 19616(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free164
  lfence
Lfastp521_windows_free164:
  leaq 23136(%rsp), %rdi
  leaq 22080(%rsp), %rsi
  leaq 19264(%rsp), %rdx
Lu_calls471:
  prefetcht1 Lu_calls471+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 19264(%rsp), %rdi
  leaq 22080(%rsp), %rbx
  leaq 3776(%rsp), %rsi
  leaq 224(%rsp), %rdx
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes54
  leaq 8704(%rsp), %rdi
  leaq 23136(%rsp), %rsi
  leaq 22784(%rsp), %rdx
Lu_calls472:
  prefetcht1 Lu_calls472+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  testl %r11d, %r11d
  je Lfastp521_windows_free167
  lfence
Lfastp521_windows_free167:
  leaq 24192(%rsp), %rdi
  leaq 18912(%rsp), %rsi
  call Lu_ifma521lanes18
  leaq 18912(%rsp), %rdi
  leaq 8704(%rsp), %rsi
  leaq 22784(%rsp), %rdx
Lu_calls473:
  prefetcht1 Lu_calls473+512(%rip)
  call Lu_ifma521lanes8
  leaq 22784(%rsp), %rdi
  leaq 21024(%rsp), %rsi
  leaq 24192(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 9056(%rsp), %rdi
  leaq 23136(%rsp), %rsi
  leaq 18912(%rsp), %rdx
  leaq 24544(%rsp), %rcx
  leaq 18560(%rsp), %r8
Lu_calls474:
  prefetcht1 Lu_calls474+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  testl %r11d, %r11d
  je Lfastp521_windows_free171
  lfence
Lfastp521_windows_free171:
  leaq 18912(%rsp), %rdi
  leaq 22784(%rsp), %rsi
  leaq 9760(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 21024(%rsp), %rdi
  leaq 9408(%rsp), %rsi
  leaq 19616(%rsp), %rdx
Lu_calls475:
  prefetcht1 Lu_calls475+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free173
  lfence
Lfastp521_windows_free173:
  leaq 23136(%rsp), %rdi
  leaq 19264(%rsp), %rsi
  leaq 18912(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 18912(%rsp), %rdi
  leaq 19264(%rsp), %rbx
  leaq 3776(%rsp), %rsi
  leaq 288(%rsp), %rdx
Lu_calls476:
  prefetcht1 Lu_calls476+512(%rip)
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes54
  leaq 9408(%rsp), %rdi
  leaq 23136(%rsp), %rsi
  leaq 21024(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  testl %r11d, %r11d
  je Lfastp521_windows_free176
  lfence
Lfastp521_windows_free176:
  leaq 24192(%rsp), %rdi
  leaq 10464(%rsp), %rsi
Lu_calls477:
  prefetcht1 Lu_calls477+512(%rip)
  call Lu_ifma521lanes39
  leaq 24544(%rsp), %rdi
  leaq 9408(%rsp), %rsi
  leaq 21024(%rsp), %rdx
  call Lu_ifma521lanes8
  leaq 21024(%rsp), %rdi
  leaq 22784(%rsp), %rsi
  leaq 24192(%rsp), %rdx
Lu_calls478:
  prefetcht1 Lu_calls478+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 9760(%rsp), %rdi
  leaq 23136(%rsp), %rsi
  leaq 24544(%rsp), %rdx
  leaq 22080(%rsp), %rcx
  leaq 18560(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  testl %r11d, %r11d
  je Lfastp521_windows_free180
  lfence
Lfastp521_windows_free180:
  leaq 22080(%rsp), %rdi
  leaq 18912(%rsp), %rsi
  leaq 21024(%rsp), %rdx
Lu_calls479:
  prefetcht1 Lu_calls479+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 18912(%rsp), %rdi
  leaq 10112(%rsp), %rsi
  leaq 19616(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free182
  lfence
Lfastp521_windows_free182:
  leaq 21024(%rsp), %rdi
  leaq 22784(%rsp), %rbx
  leaq 3776(%rsp), %rsi
  leaq 352(%rsp), %rdx
Lu_calls480:
  prefetcht1 Lu_calls480+512(%rip)
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes54
  leaq 10112(%rsp), %rdi
  leaq 22080(%rsp), %rsi
  leaq 18912(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 23136(%rsp), %rdi
  leaq 19968(%rsp), %rsi
Lu_calls481:
  prefetcht1 Lu_calls481+512(%rip)
  call Lu_ifma521lanes18
  leaq 19968(%rsp), %rdi
  leaq 10112(%rsp), %rsi
  leaq 18912(%rsp), %rdx
  call Lu_ifma521lanes8
  leaq 18912(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 23136(%rsp), %rdx
Lu_calls482:
  prefetcht1 Lu_calls482+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free187
  lfence
Lfastp521_windows_free187:
  leaq 10464(%rsp), %rdi
  leaq 22080(%rsp), %rsi
  leaq 19968(%rsp), %rdx
  leaq 19264(%rsp), %rcx
  leaq 18560(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 17856(%rsp), %rdi
  leaq 18912(%rsp), %rsi
  leaq 22432(%rsp), %rdx
Lu_calls483:
  prefetcht1 Lu_calls483+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free189
  lfence
Lfastp521_windows_free189:
  leaq 19264(%rsp), %rdi
  leaq 10816(%rsp), %rsi
  leaq 19616(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 19968(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 11168(%rsp), %rdx
Lu_calls484:
  prefetcht1 Lu_calls484+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free191
  lfence
Lfastp521_windows_free191:
  leaq 22080(%rsp), %rdi
  leaq 22432(%rsp), %rbx
  leaq 3776(%rsp), %rsi
  leaq 416(%rsp), %rdx
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes54
  leaq 23136(%rsp), %rdi
  leaq 21024(%rsp), %rsi
  leaq 19968(%rsp), %rdx
Lu_calls485:
  prefetcht1 Lu_calls485+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 19968(%rsp), %rdi
  leaq 11872(%rsp), %rsi
  call Lu_ifma521lanes39
  leaq 10816(%rsp), %rdi
  leaq 23136(%rsp), %rsi
  leaq 19264(%rsp), %rdx
Lu_calls486:
  prefetcht1 Lu_calls486+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  testl %r11d, %r11d
  je Lfastp521_windows_free195
  lfence
Lfastp521_windows_free195:
  leaq 21024(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 19968(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 17856(%rsp), %rdi
  leaq 10816(%rsp), %rsi
  leaq 19264(%rsp), %rdx
Lu_calls487:
  prefetcht1 Lu_calls487+512(%rip)
  call Lu_ifma521lanes8
  leaq 19264(%rsp), %rdi
  leaq 22080(%rsp), %rsi
  leaq 21024(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free198
  lfence
Lfastp521_windows_free198:
  leaq 11168(%rsp), %rdi
  leaq 23136(%rsp), %rsi
  leaq 17856(%rsp), %rdx
  leaq 22784(%rsp), %rcx
  leaq 18560(%rsp), %r8
Lu_calls488:
  prefetcht1 Lu_calls488+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 17856(%rsp), %rdi
  leaq 11520(%rsp), %rsi
  leaq 19616(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free200
  lfence
Lfastp521_windows_free200:
  leaq 19968(%rsp), %rdi
  leaq 21024(%rsp), %rbx
  leaq 3776(%rsp), %rsi
  leaq 480(%rsp), %rdx
Lu_calls489:
  prefetcht1 Lu_calls489+512(%rip)
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes54
  leaq 11520(%rsp), %rdi
  leaq 19264(%rsp), %rsi
  leaq 17856(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 22080(%rsp), %rdi
  leaq 21376(%rsp), %rsi
Lu_calls490:
  prefetcht1 Lu_calls490+512(%rip)
  call Lu_ifma521lanes18
  leaq 21376(%rsp), %rdi
  leaq 11520(%rsp), %rsi
  leaq 17856(%rsp), %rdx
  call Lu_ifma521lanes8
  leaq 17856(%rsp), %rdi
  leaq 18912(%rsp), %rsi
  leaq 22080(%rsp), %rdx
Lu_calls491:
  prefetcht1 Lu_calls491+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free205
  lfence
Lfastp521_windows_free205:
  leaq 11872(%rsp), %rdi
  leaq 19264(%rsp), %rsi
  leaq 21376(%rsp), %rdx
  leaq 22432(%rsp), %rcx
  leaq 18560(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 18912(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 12576(%rsp), %rdx
Lu_calls492:
  prefetcht1 Lu_calls492+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free207
  lfence
Lfastp521_windows_free207:
  leaq 19264(%rsp), %rdi
  leaq 12224(%rsp), %rsi
  leaq 19616(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 21376(%rsp), %rdi
  leaq 19968(%rsp), %rsi
  leaq 18912(%rsp), %rdx
Lu_calls493:
  prefetcht1 Lu_calls493+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free209
  lfence
Lfastp521_windows_free209:
  leaq 18912(%rsp), %rdi
  leaq 19968(%rsp), %rbx
  leaq 3776(%rsp), %rsi
  leaq 544(%rsp), %rdx
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes54
  leaq 12224(%rsp), %rdi
  leaq 21376(%rsp), %rsi
  leaq 19264(%rsp), %rdx
Lu_calls494:
  prefetcht1 Lu_calls494+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 22080(%rsp), %rdi
  leaq 13280(%rsp), %rsi
  call Lu_ifma521lanes39
  leaq 22432(%rsp), %rdi
  leaq 12224(%rsp), %rsi
  leaq 19264(%rsp), %rdx
Lu_calls495:
  prefetcht1 Lu_calls495+512(%rip)
  call Lu_ifma521lanes8
  leaq 19264(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 22080(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free214
  lfence
Lfastp521_windows_free214:
  leaq 12576(%rsp), %rdi
  leaq 21376(%rsp), %rsi
  leaq 22432(%rsp), %rdx
  leaq 21024(%rsp), %rcx
  leaq 18560(%rsp), %r8
Lu_calls496:
  prefetcht1 Lu_calls496+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 17856(%rsp), %rdi
  leaq 18912(%rsp), %rsi
  leaq 19264(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free216
  lfence
Lfastp521_windows_free216:
  leaq 18912(%rsp), %rdi
  leaq 12928(%rsp), %rsi
  leaq 19616(%rsp), %rdx
Lu_calls497:
  prefetcht1 Lu_calls497+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 19264(%rsp), %rdi
  leaq 21024(%rsp), %rbx
  leaq 3776(%rsp), %rsi
  leaq 608(%rsp), %rdx
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes54
  leaq 12928(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 18912(%rsp), %rdx
Lu_calls498:
  prefetcht1 Lu_calls498+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  testl %r11d, %r11d
  je Lfastp521_windows_free219
  lfence
Lfastp521_windows_free219:
  leaq 21376(%rsp), %rdi
  leaq 23488(%rsp), %rsi
  call Lu_ifma521lanes18
  leaq 22080(%rsp), %rdi
  leaq 12928(%rsp), %rsi
  leaq 18912(%rsp), %rdx
Lu_calls499:
  prefetcht1 Lu_calls499+512(%rip)
  call Lu_ifma521lanes8
  leaq 18912(%rsp), %rdi
  leaq 20320(%rsp), %rsi
  leaq 21376(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 13280(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 22080(%rsp), %rdx
  leaq 19968(%rsp), %rcx
  leaq 18560(%rsp), %r8
Lu_calls500:
  prefetcht1 Lu_calls500+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  testl %r11d, %r11d
  je Lfastp521_windows_free223
  lfence
Lfastp521_windows_free223:
  leaq 17856(%rsp), %rdi
  leaq 21728(%rsp), %rsi
  leaq 18912(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 19968(%rsp), %rdi
  leaq 13632(%rsp), %rsi
  leaq 19616(%rsp), %rdx
Lu_calls501:
  prefetcht1 Lu_calls501+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free225
  lfence
Lfastp521_windows_free225:
  leaq 20320(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 18208(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 18208(%rsp), %rdi
  leaq 21376(%rsp), %rbx
  leaq 3776(%rsp), %rsi
  leaq 672(%rsp), %rdx
Lu_calls502:
  prefetcht1 Lu_calls502+512(%rip)
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes54
  leaq 21728(%rsp), %rdi
  leaq 20320(%rsp), %rsi
  leaq 13984(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free228
  lfence
Lfastp521_windows_free228:
  leaq 22080(%rsp), %rdi
  leaq 14688(%rsp), %rsi
Lu_calls503:
  prefetcht1 Lu_calls503+512(%rip)
  call Lu_ifma521lanes39
  leaq 22432(%rsp), %rdi
  leaq 19264(%rsp), %rsi
  leaq 21728(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 19264(%rsp), %rdi
  leaq 20320(%rsp), %rsi
  leaq 22080(%rsp), %rdx
Lu_calls504:
  prefetcht1 Lu_calls504+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free231
  lfence
Lfastp521_windows_free231:
  leaq 13632(%rsp), %rdi
  leaq 22432(%rsp), %rsi
  leaq 19968(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 20320(%rsp), %rdi
  leaq 18208(%rsp), %rsi
  leaq 19264(%rsp), %rdx
Lu_calls505:
  prefetcht1 Lu_calls505+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free233
  lfence
Lfastp521_windows_free233:
  leaq 18208(%rsp), %rdi
  leaq 13632(%rsp), %rsi
  leaq 19968(%rsp), %rdx
  call Lu_ifma521lanes8
  leaq 19264(%rsp), %rdi
  leaq 14336(%rsp), %rsi
  leaq 19616(%rsp), %rdx
Lu_calls506:
  prefetcht1 Lu_calls506+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 13984(%rsp), %rdi
  leaq 22432(%rsp), %rsi
  leaq 18208(%rsp), %rdx
  leaq 21024(%rsp), %rcx
  leaq 18560(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  testl %r11d, %r11d
  je Lfastp521_windows_free236
  lfence
Lfastp521_windows_free236:
  leaq 14336(%rsp), %rdi
  leaq 20320(%rsp), %rsi
  leaq 19264(%rsp), %rdx
Lu_calls507:
  prefetcht1 Lu_calls507+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 18208(%rsp), %rdi
  leaq 19968(%rsp), %rbx
  leaq 3776(%rsp), %rsi
  leaq 736(%rsp), %rdx
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes54
  leaq 21024(%rsp), %rdi
  leaq 14336(%rsp), %rsi
  leaq 19264(%rsp), %rdx
Lu_calls508:
  prefetcht1 Lu_calls508+512(%rip)
  call Lu_ifma521lanes8
  leaq 19264(%rsp), %rdi
  leaq 23840(%rsp), %rsi
  call Lu_ifma521lanes18
  leaq 14688(%rsp), %rdi
  leaq 20320(%rsp), %rsi
  leaq 21024(%rsp), %rdx
  leaq 21376(%rsp), %rcx
  leaq 18560(%rsp), %r8
Lu_calls509:
  prefetcht1 Lu_calls509+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  testl %r11d, %r11d
  je Lfastp521_windows_free241
  lfence
Lfastp521_windows_free241:
  leaq 20320(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 19264(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 17856(%rsp), %rdi
  leaq 15040(%rsp), %rsi
  leaq 19616(%rsp), %rdx
Lu_calls510:
  prefetcht1 Lu_calls510+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free243
  lfence
Lfastp521_windows_free243:
  leaq 19264(%rsp), %rdi
  leaq 20320(%rsp), %rsi
  leaq 15392(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 21024(%rsp), %rdi
  leaq 21376(%rsp), %rbx
  leaq 3776(%rsp), %rsi
  leaq 800(%rsp), %rdx
Lu_calls511:
  prefetcht1 Lu_calls511+512(%rip)
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes54
  leaq 21728(%rsp), %rdi
  leaq 18208(%rsp), %rsi
  leaq 19264(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free246
  lfence
Lfastp521_windows_free246:
  leaq 18208(%rsp), %rdi
  leaq 16096(%rsp), %rsi
Lu_calls512:
  prefetcht1 Lu_calls512+512(%rip)
  call Lu_ifma521lanes39
  leaq 15040(%rsp), %rdi
  leaq 21728(%rsp), %rsi
  leaq 17856(%rsp), %rdx
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  leaq 19264(%rsp), %rdi
  leaq 20320(%rsp), %rsi
  leaq 18208(%rsp), %rdx
Lu_calls513:
  prefetcht1 Lu_calls513+512(%rip)
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free249
  lfence
Lfastp521_windows_free249:
  leaq 18208(%rsp), %rdi
  leaq 15040(%rsp), %rsi
  leaq 17856(%rsp), %rdx
  call Lu_ifma521lanes8
  leaq 17856(%rsp), %rdi
  leaq 21024(%rsp), %rsi
  leaq 19264(%rsp), %rdx
Lu_calls514:
  prefetcht1 Lu_calls514+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 15392(%rsp), %rdi
  leaq 21728(%rsp), %rsi
  leaq 18208(%rsp), %rdx
  leaq 19968(%rsp), %rcx
  leaq 18560(%rsp), %r8
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  testl %r11d, %r11d
  je Lfastp521_windows_free252
  lfence
Lfastp521_windows_free252:
  leaq 18208(%rsp), %rdi
  leaq 15744(%rsp), %rsi
  leaq 19616(%rsp), %rdx
Lu_calls515:
  prefetcht1 Lu_calls515+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 19264(%rsp), %rdi
  leaq 19968(%rsp), %rbx
  leaq 3776(%rsp), %rsi
  leaq 864(%rsp), %rdx
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes54
  leaq 15744(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 18208(%rsp), %rdx
Lu_calls516:
  prefetcht1 Lu_calls516+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  testl %r11d, %r11d
  je Lfastp521_windows_free255
  lfence
Lfastp521_windows_free255:
  leaq 20320(%rsp), %rdi
  leaq 18912(%rsp), %rsi
  call Lu_ifma521lanes19
  leaq 18912(%rsp), %rdi
  leaq 15744(%rsp), %rsi
  leaq 18208(%rsp), %rdx
Lu_calls517:
  prefetcht1 Lu_calls517+512(%rip)
  call Lu_ifma521lanes8
  leaq 18208(%rsp), %rdi
  leaq 20320(%rsp), %rsi
  leaq 20672(%rsp), %rdx
  leaq Lu_wide+43712(%rip), %rax
  call Lu_ifma521lanes5
  leaq 16096(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 18912(%rsp), %rdx
  leaq 21376(%rsp), %rcx
  leaq 18560(%rsp), %r8
Lu_calls518:
  prefetcht1 Lu_calls518+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  testl %r11d, %r11d
  je Lfastp521_windows_free259
  lfence
Lfastp521_windows_free259:
  leaq 17856(%rsp), %rdi
  leaq 19264(%rsp), %rsi
  leaq 18208(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 18208(%rsp), %rdi
  leaq 16448(%rsp), %rsi
  leaq 19616(%rsp), %rdx
Lu_calls519:
  prefetcht1 Lu_calls519+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free261
  lfence
Lfastp521_windows_free261:
  leaq 17152(%rsp), %rdi
  leaq 2368(%rsp), %rsi
  leaq 19616(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  leaq 16448(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 18208(%rsp), %rdx
Lu_calls520:
  prefetcht1 Lu_calls520+512(%rip)
  leaq Lu_wide+45952(%rip), %rax
  call Lu_ifma521lanes7
  testl %r11d, %r11d
  je Lfastp521_windows_free263
  lfence
Lfastp521_windows_free263:
  leaq 18912(%rsp), %rdi
  leaq 19264(%rsp), %rbx
  leaq 3776(%rsp), %rsi
  leaq 928(%rsp), %rdx
  leaq Lu_wide+47520(%rip), %rax
  call Lu_ifma521lanes54
  leaq 19616(%rsp), %rdi
  leaq 16448(%rsp), %rsi
  leaq 18208(%rsp), %rdx
Lu_calls521:
  prefetcht1 Lu_calls521+512(%rip)
  call Lu_ifma521lanes8
  leaq 18208(%rsp), %rdi
  leaq 19264(%rsp), %rsi
  leaq 18912(%rsp), %rdx
  call Lu_ifma521lanes55
  leaq 16800(%rsp), %rdi
  leaq 17856(%rsp), %rsi
  leaq 19616(%rsp), %rdx
  leaq 19968(%rsp), %rcx
  leaq 18560(%rsp), %r8
Lu_calls522:
  prefetcht1 Lu_calls522+512(%rip)
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes9
  leaq 17504(%rsp), %rdi
  leaq 18208(%rsp), %rsi
  leaq 18560(%rsp), %rdx
  leaq Lu_wide+44480(%rip), %rax
  call Lu_ifma521lanes5
  testl %r11d, %r11d
  je Lfastp521_windows_free268
  lfence
Lfastp521_windows_free268:
Lfastp521_windows_chain:
  movl $2, %eax
  kmovw %eax, %k1
  vmovdqu Lu_wide+39584(%rip), %ymm6
  vmovdqu 25216(%rsp), %ymm7
  vpermt2q 25184(%rsp), %ymm6, %ymm7
  vmovdqu 25152(%rsp), %ymm8
  vpermt2q 25120(%rsp), %ymm6, %ymm8
  vmovdqu Lu_wide+39616(%rip), %ymm9
  vpermt2q %ymm8, %ymm9, %ymm7
  vmovdqu 25088(%rsp), %ymm8
  vpermt2q 25056(%rsp), %ymm6, %ymm8
  vmovdqu 25024(%rsp), %ymm10
  vpermt2q 24992(%rsp), %ymm6, %ymm10
  vpermt2q %ymm10, %ymm9, %ymm8
  vmovdqu 24960(%rsp), %ymm10
  vpermt2q 24928(%rsp), %ymm6, %ymm10
  vmovdqu 24896(%rsp), %ymm11
  vpermt2q 24896(%rsp), %ymm6, %ymm11
  vpermt2q %ymm11, %ymm9, %ymm10
  vpxorq %xmm6, %xmm6, %xmm6
  vpbroadcastq 400(%r9), %ymm9
  vpmadd52luq %ymm9, %ymm7, %ymm6
  vpxorq %xmm11, %xmm11, %xmm11
  vpmadd52huq %ymm9, %ymm7, %ymm11
  vpxorq %xmm12, %xmm12, %xmm12
  vpbroadcastq 344(%r9), %ymm13
  vpmadd52luq %ymm13, %ymm7, %ymm12
  vpxorq %xmm14, %xmm14, %xmm14
  vpmadd52huq %ymm13, %ymm7, %ymm14
  vpxorq %xmm15, %xmm15, %xmm15
  vpbroadcastq 376(%r9), %ymm16
  vpmadd52luq %ymm16, %ymm7, %ymm15
  vpxorq %xmm17, %xmm17, %xmm17
  vpmadd52huq %ymm16, %ymm7, %ymm17
  vpxorq %xmm18, %xmm18, %xmm18
  valignq $3, %ymm8, %ymm10, %ymm19
  vpaddq %ymm7, %ymm7, %ymm20
  valignq $1, %ymm19, %ymm20, %ymm21
  vpbroadcastq 336(%r9), %ymm22
  vpmadd52luq %ymm22, %ymm21, %ymm18
  vpxorq %xmm23, %xmm23, %xmm23
  vpmadd52huq %ymm22, %ymm21, %ymm23
  vpxorq %xmm24, %xmm24, %xmm24
  vpbroadcastq 368(%r9), %ymm25
  vpmadd52luq %ymm25, %ymm21, %ymm24
  vpxorq %xmm26, %xmm26, %xmm26
  vpmadd52huq %ymm25, %ymm21, %ymm26
  vpxorq %xmm27, %xmm27, %xmm27
  vpmadd52luq %ymm9, %ymm21, %ymm27
  vpxorq %xmm28, %xmm28, %xmm28
  vpmadd52huq %ymm9, %ymm21, %ymm28
  valignq $1, %ymm7, %ymm8, %ymm21
  vpbroadcastq 392(%r9), %ymm29
  vpmadd52luq %ymm29, %ymm21, %ymm6
  vpmadd52huq %ymm29, %ymm21, %ymm11
  vpmadd52luq %ymm22, %ymm21, %ymm12
  vpmadd52huq %ymm22, %ymm21, %ymm14
  vpmadd52luq %ymm25, %ymm21, %ymm15
  vpmadd52huq %ymm25, %ymm21, %ymm17
  valignq $2, %ymm19, %ymm20, %ymm21
  vpbroadcastq 328(%r9), %ymm30
  vpmadd52luq %ymm30, %ymm21, %ymm18
  vpmadd52huq %ymm30, %ymm21, %ymm23
  vpbroadcastq 360(%r9), %ymm31
  vpmadd52luq %ymm31, %ymm21, %ymm24
  vpmadd52huq %ymm31, %ymm21, %ymm26
  vpmadd52luq %ymm29, %ymm21, %ymm27
  vpmadd52huq %ymm29, %ymm21, %ymm28
  valignq $2, %ymm7, %ymm8, %ymm21
  vpbroadcastq 384(%r9), %ymm5
  vpmadd52luq %ymm5, %ymm21, %ymm6
  vpmadd52huq %ymm5, %ymm21, %ymm11
  vpmadd52luq %ymm30, %ymm21, %ymm12
  vpmadd52huq %ymm30, %ymm21, %ymm14
  vpmadd52luq %ymm31, %ymm21, %ymm15
  vpmadd52huq %ymm31, %ymm21, %ymm17
  valignq $3, %ymm19, %ymm20, %ymm20
  vpbroadcastq 320(%r9), %ymm21
  vpmadd52luq %ymm21, %ymm20, %ymm18
  vpmadd52huq %ymm21, %ymm20, %ymm23
  vpbroadcastq 352(%r9), %ymm4
  vpmadd52luq %ymm4, %ymm20, %ymm24
  vpmadd52huq %ymm4, %ymm20, %ymm26
  vpmadd52luq %ymm5, %ymm20, %ymm27
  vpmadd52huq %ymm5, %ymm20, %ymm28
  valignq $3, %ymm7, %ymm8, %ymm7
  vpmadd52luq %ymm16, %ymm7, %ymm6
  vpmadd52huq %ymm16, %ymm7, %ymm11
  vpmadd52luq %ymm21, %ymm7, %ymm12
  vpaddq %ymm12, %ymm12, %ymm12
  vpmadd52huq %ymm21, %ymm7, %ymm14
  vpaddq %ymm14, %ymm14, %ymm14
  vpmadd52luq %ymm4, %ymm7, %ymm15
  vpmadd52huq %ymm4, %ymm7, %ymm17
  vpmadd52luq %ymm25, %ymm8, %ymm18
  vpmadd52huq %ymm25, %ymm8, %ymm23
  vpmadd52luq %ymm9, %ymm8, %ymm24
  vpmadd52huq %ymm9, %ymm8, %ymm26
  vpmadd52luq %ymm13, %ymm8, %ymm15
  vpmadd52huq %ymm13, %ymm8, %ymm17
  valignq $1, %ymm8, %ymm10, %ymm7
  vpmadd52luq %ymm31, %ymm7, %ymm6
  vpmadd52huq %ymm31, %ymm7, %ymm11
  vpmadd52luq %ymm29, %ymm7, %ymm24
  vpmadd52huq %ymm29, %ymm7, %ymm26
  vpmadd52luq %ymm22, %ymm7, %ymm15
  vpmadd52huq %ymm22, %ymm7, %ymm17
  valignq $2, %ymm8, %ymm10, %ymm7
  vpmadd52luq %ymm4, %ymm7, %ymm18
  vpmadd52huq %ymm4, %ymm7, %ymm23
  vpmadd52luq %ymm5, %ymm7, %ymm24
  vpmadd52huq %ymm5, %ymm7, %ymm26
  vpmadd52luq %ymm30, %ymm7, %ymm15
  vpmadd52huq %ymm30, %ymm7, %ymm17
  vpmadd52luq %ymm13, %ymm19, %ymm6
  vpmadd52huq %ymm13, %ymm19, %ymm11
  vpmadd52luq %ymm16, %ymm19, %ymm24
  vpmadd52huq %ymm16, %ymm19, %ymm26
  vpmadd52luq %ymm21, %ymm19, %ymm15
  vpaddq %ymm15, %ymm15, %ymm7
  vpmadd52huq %ymm21, %ymm19, %ymm17
  vpaddq %ymm17, %ymm17, %ymm8
  vpaddq %ymm18, %ymm6, %ymm6
  vpaddq %ymm12, %ymm24, %ymm9
  vpaddq %ymm7, %ymm27, %ymm7
  vpaddq %ymm23, %ymm11, %ymm10
  vpaddq %ymm14, %ymm26, %ymm11
  vpaddq %ymm8, %ymm28, %ymm8
  valignq $3, %ymm11, %ymm8, %ymm8
  vpsllq $4, %ymm8, %ymm8
  vpsllq $5, %ymm10, %ymm10
  vpsllq $5, %ymm11, %ymm11
  vpaddq %ymm8, %ymm6, %ymm6
  vpaddq %ymm10, %ymm9, %ymm8
  vpaddq %ymm11, %ymm7, %ymm7
  vpbroadcastq Lu_constants+384(%rip), %ymm9
  vpandq %ymm9, %ymm6, %ymm10
  vmovdqu Lu_wide+36480(%rip), %ymm11
  vpandq %ymm11, %ymm8, %ymm12
  vpbroadcastq Lu_constants+288(%rip), %ymm13
  vpandq %ymm13, %ymm7, %ymm14
  valignq $3, %ymm8, %ymm7, %ymm7
  vpsrlq $48, %ymm7, %ymm7
  vpsrlq $47, %ymm6, %ymm6
  vpsrlq $47, %ymm8, %ymm8
  vpaddq %ymm7, %ymm10, %ymm7
  vpaddq %ymm6, %ymm12, %ymm6
  vpaddq %ymm8, %ymm14, %ymm8
  vpsllq $3, %ymm7, %ymm7
  vpsllq $3, %ymm6, %ymm6
  vpsllq $3, %ymm8, %ymm8
  vpandq %ymm9, %ymm7, %ymm10
  vpandq %ymm11, %ymm6, %ymm12
  vpandq %ymm13, %ymm8, %ymm14
  valignq $3, %ymm6, %ymm8, %ymm8
  vpsrlq $48, %ymm8, %ymm8
  vpsrlq $47, %ymm7, %ymm7
  vpsrlq $47, %ymm6, %ymm6
  vpaddq %ymm8, %ymm10, %ymm8
  vpaddq %ymm7, %ymm12, %ymm7
  vpaddq %ymm6, %ymm14, %ymm6
  vmovdqu64 %ymm8, 1280(%r9)
  vmovdqu64 %ymm7, 1312(%r9)
  vmovdqu64 %ymm6, 1344(%r9)
  vmovdqu Lu_wide+39648(%rip), %ymm10
  vmovdqu 16768(%rsp), %ymm12
  vpermt2q 16736(%rsp), %ymm10, %ymm12
  vmovdqu 16704(%rsp), %ymm14
  vpermt2q 16672(%rsp), %ymm10, %ymm14
  vmovdqu Lu_wide+39680(%rip), %ymm15
  vpermt2q %ymm14, %ymm15, %ymm12
  vmovdqu 16640(%rsp), %ymm14
  vpermt2q 16608(%rsp), %ymm10, %ymm14
  vmovdqu64 16576(%rsp), %ymm16
  vpermt2q 16544(%rsp), %ymm10, %ymm16
  vpermt2q %ymm16, %ymm15, %ymm14
  vmovdqu64 16512(%rsp), %ymm16
  vpermt2q 16480(%rsp), %ymm10, %ymm16
  vmovdqu64 16448(%rsp), %ymm17
  vpermt2q 16448(%rsp), %ymm10, %ymm17
  vpermt2q %ymm17, %ymm15, %ymm16
  vmovdqu64 17120(%rsp), %ymm17
  vpermt2q 17088(%rsp), %ymm10, %ymm17
  vmovdqu64 17056(%rsp), %ymm18
  vpermt2q 17024(%rsp), %ymm10, %ymm18
  vpermt2q %ymm18, %ymm15, %ymm17
  vmovdqu64 16992(%rsp), %ymm18
  vpermt2q 16960(%rsp), %ymm10, %ymm18
  vmovdqu64 16928(%rsp), %ymm19
  vpermt2q 16896(%rsp), %ymm10, %ymm19
  vpermt2q %ymm19, %ymm15, %ymm18
  vmovdqu64 16864(%rsp), %ymm19
  vpermt2q 16832(%rsp), %ymm10, %ymm19
  vmovdqu64 16800(%rsp), %ymm20
  vpermt2q 16800(%rsp), %ymm10, %ymm20
  vpermt2q %ymm20, %ymm15, %ymm19
  vpandq %ymm9, %ymm17, %ymm10
  vpandq %ymm11, %ymm18, %ymm15
  vpandq %ymm13, %ymm19, %ymm20
  valignq $3, %ymm18, %ymm19, %ymm19
  vpsrlq $48, %ymm19, %ymm19
  vpsrlq $47, %ymm17, %ymm17
  vpsrlq $47, %ymm18, %ymm0
  vpaddq %ymm19, %ymm10, %ymm1
  vpaddq %ymm17, %ymm15, %ymm2
  vpaddq %ymm0, %ymm20, %ymm0
  vpxorq %xmm10, %xmm10, %xmm10
  vpxorq %xmm15, %xmm15, %xmm15
  valignq $3, %ymm8, %ymm7, %ymm17
  vpmadd52luq %ymm17, %ymm17, %ymm10
  vpmadd52huq %ymm17, %ymm17, %ymm15
  vpxorq %xmm18, %xmm18, %xmm18
  vpxorq %xmm19, %xmm19, %xmm19
  valignq $3, %ymm7, %ymm6, %ymm20
  vpaddq %ymm8, %ymm8, %ymm21
  valignq $3, %ymm20, %ymm21, %ymm22
  vpmadd52luq %ymm22, %ymm7, %ymm18
  vpmadd52huq %ymm22, %ymm7, %ymm19
  vpxorq %xmm23, %xmm23, %xmm23
  vpxorq %xmm24, %xmm24, %xmm24
  vpmadd52luq %ymm8, %ymm8, %ymm23
  vpmadd52huq %ymm8, %ymm8, %ymm24
  vpmadd52luq %ymm22, %ymm20, %ymm10
  vpmadd52huq %ymm22, %ymm20, %ymm15
  vpmadd52luq %ymm17, %ymm21, %ymm18
  vpmadd52huq %ymm17, %ymm21, %ymm19
  vpmadd52luq %ymm7, %ymm20, %ymm23
  vpmadd52huq %ymm7, %ymm20, %ymm24
  valignq $1, %ymm20, %ymm21, %ymm25
  valignq $2, %ymm20, %ymm21, %ymm26
  vpmadd52luq %ymm26, %ymm25, %ymm10
  vpmadd52huq %ymm26, %ymm25, %ymm15
  valignq $2, %ymm7, %ymm6, %ymm27
  vpmadd52luq %ymm25, %ymm27, %ymm18
  vpmadd52huq %ymm25, %ymm27, %ymm19
  vpmadd52luq %ymm17, %ymm25, %ymm23
  vpmadd52huq %ymm17, %ymm25, %ymm24
  vpmadd52luq %ymm27, %ymm21, %ymm10
  vpmadd52huq %ymm27, %ymm21, %ymm15
  valignq $1, %ymm7, %ymm6, %ymm6
  vpmadd52luq %ymm26, %ymm6, %ymm18
  vpmadd52huq %ymm26, %ymm6, %ymm19
  vpmadd52luq %ymm6, %ymm27, %ymm23
  vpmadd52huq %ymm6, %ymm27, %ymm24
  valignq $1, %ymm8, %ymm7, %ymm17
  vpaddq %ymm17, %ymm17, %ymm21
  vpmadd52luq %ymm6, %ymm21, %ymm10
  vpmadd52huq %ymm6, %ymm21, %ymm15
  valignq $2, %ymm8, %ymm7, %ymm6
  vpmadd52luq %ymm6, %ymm21, %ymm18
  vpmadd52huq %ymm6, %ymm21, %ymm19
  vpmadd52luq %ymm17, %ymm22, %ymm23
  vpmadd52huq %ymm17, %ymm22, %ymm24
  vpaddq %ymm6, %ymm6, %ymm8
  vpmadd52luq %ymm7, %ymm8, %ymm10
  vpmadd52huq %ymm7, %ymm8, %ymm15
  vpaddq %ymm18, %ymm18, %ymm7
  vpaddq %ymm19, %ymm19, %ymm8
  vpmadd52luq %ymm20, %ymm20, %ymm7
  vpmadd52huq %ymm20, %ymm20, %ymm8
  vpmadd52luq %ymm6, %ymm26, %ymm23
  vpmadd52huq %ymm6, %ymm26, %ymm24
  vpaddq %ymm10, %ymm10, %ymm10{%k1}
  vpaddq %ymm23, %ymm23, %ymm6
  vmovdqu64 Lu_wide+36352(%rip), %ymm17
  vmovdqa64 %ymm10, %ymm18
  vpermt2q %ymm6, %ymm17, %ymm18
  vmovdqu64 Lu_wide+36320(%rip), %ymm19
  vmovdqa64 %ymm15, %ymm20
  vpermt2q %ymm8, %ymm19, %ymm20
  vmovdqu64 Lu_wide+36384(%rip), %ymm21
  vpsllvq %ymm21, %ymm20, %ymm20
  vpaddq %ymm20, %ymm18, %ymm18
  vmovdqa64 %ymm7, %ymm20
  vpermt2q %ymm6, %ymm19, %ymm20
  vpermt2q %ymm24, %ymm17, %ymm15
  vmovdqu Lu_wide+36448(%rip), %ymm6
  vpsllvq %ymm6, %ymm15, %ymm15
  vpaddq %ymm15, %ymm20, %ymm15
  vmovdqu64 Lu_wide+36416(%rip), %ymm20
  vpermt2q %ymm10, %ymm20, %ymm7
  vpermt2q %ymm24, %ymm19, %ymm8
  vpsllvq %ymm6, %ymm8, %ymm8
  vpaddq %ymm8, %ymm7, %ymm7
  vpandq %ymm9, %ymm18, %ymm8
  vpandq %ymm11, %ymm15, %ymm10
  vpandq %ymm13, %ymm7, %ymm22
  valignq $3, %ymm15, %ymm7, %ymm7
  vpsrlq $48, %ymm7, %ymm7
  vpsrlq $47, %ymm18, %ymm18
  vpsrlq $47, %ymm15, %ymm15
  vpaddq %ymm7, %ymm8, %ymm7
  vpaddq %ymm18, %ymm10, %ymm8
  vpaddq %ymm15, %ymm22, %ymm10
  vpxorq %xmm15, %xmm15, %xmm15
  vpxorq %xmm18, %xmm18, %xmm18
  valignq $3, %ymm7, %ymm8, %ymm22
  vpmadd52luq %ymm22, %ymm22, %ymm15
  vpmadd52huq %ymm22, %ymm22, %ymm18
  vpxorq %xmm23, %xmm23, %xmm23
  vpxorq %xmm24, %xmm24, %xmm24
  valignq $3, %ymm8, %ymm10, %ymm25
  vpaddq %ymm7, %ymm7, %ymm26
  valignq $3, %ymm25, %ymm26, %ymm27
  vpmadd52luq %ymm27, %ymm8, %ymm23
  vpmadd52huq %ymm27, %ymm8, %ymm24
  vpxorq %xmm28, %xmm28, %xmm28
  vpxorq %xmm29, %xmm29, %xmm29
  vpmadd52luq %ymm7, %ymm7, %ymm28
  vpmadd52huq %ymm7, %ymm7, %ymm29
  vpmadd52luq %ymm27, %ymm25, %ymm15
  vpmadd52huq %ymm27, %ymm25, %ymm18
  vpmadd52luq %ymm22, %ymm26, %ymm23
  vpmadd52huq %ymm22, %ymm26, %ymm24
  vpmadd52luq %ymm8, %ymm25, %ymm28
  vpmadd52huq %ymm8, %ymm25, %ymm29
  valignq $1, %ymm25, %ymm26, %ymm30
  valignq $2, %ymm25, %ymm26, %ymm31
  vpmadd52luq %ymm31, %ymm30, %ymm15
  vpmadd52huq %ymm31, %ymm30, %ymm18
  valignq $2, %ymm8, %ymm10, %ymm5
  vpmadd52luq %ymm30, %ymm5, %ymm23
  vpmadd52huq %ymm30, %ymm5, %ymm24
  vpmadd52luq %ymm22, %ymm30, %ymm28
  vpmadd52huq %ymm22, %ymm30, %ymm29
  vpmadd52luq %ymm5, %ymm26, %ymm15
  vpmadd52huq %ymm5, %ymm26, %ymm18
  valignq $1, %ymm8, %ymm10, %ymm10
  vpmadd52luq %ymm31, %ymm10, %ymm23
  vpmadd52huq %ymm31, %ymm10, %ymm24
  vpmadd52luq %ymm10, %ymm5, %ymm28
  vpmadd52huq %ymm10, %ymm5, %ymm29
  valignq $1, %ymm7, %ymm8, %ymm22
  vpaddq %ymm22, %ymm22, %ymm26
  vpmadd52luq %ymm10, %ymm26, %ymm15
  vpmadd52huq %ymm10, %ymm26, %ymm18
  valignq $2, %ymm7, %ymm8, %ymm7
  vpmadd52luq %ymm7, %ymm26, %ymm23
  vpmadd52huq %ymm7, %ymm26, %ymm24
  vpmadd52luq %ymm22, %ymm27, %ymm28
  vpmadd52huq %ymm22, %ymm27, %ymm29
  vpaddq %ymm7, %ymm7, %ymm10
  vpmadd52luq %ymm8, %ymm10, %ymm15
  vpmadd52huq %ymm8, %ymm10, %ymm18
  vpaddq %ymm23, %ymm23, %ymm8
  vpaddq %ymm24, %ymm24, %ymm10
  vpmadd52luq %ymm25, %ymm25, %ymm8
  vpmadd52huq %ymm25, %ymm25, %ymm10
  vpmadd52luq %ymm7, %ymm31, %ymm28
  vpmadd52huq %ymm7, %ymm31, %ymm29
  vpaddq %ymm15, %ymm15, %ymm15{%k1}
  vpaddq %ymm28, %ymm28, %ymm7
  vmovdqa64 %ymm15, %ymm22
  vpermt2q %ymm7, %ymm17, %ymm22
  vmovdqa64 %ymm18, %ymm23
  vpermt2q %ymm10, %ymm19, %ymm23
  vpsllvq %ymm21, %ymm23, %ymm23
  vpaddq %ymm23, %ymm22, %ymm22
  vmovdqa64 %ymm8, %ymm23
  vpermt2q %ymm7, %ymm19, %ymm23
  vpermt2q %ymm29, %ymm17, %ymm18
  vpsllvq %ymm6, %ymm18, %ymm7
  vpaddq %ymm7, %ymm23, %ymm7
  vpermt2q %ymm15, %ymm20, %ymm8
  vpermt2q %ymm29, %ymm19, %ymm10
  vpsllvq %ymm6, %ymm10, %ymm10
  vpaddq %ymm10, %ymm8, %ymm8
  vpandq %ymm9, %ymm22, %ymm9
  vpandq %ymm11, %ymm7, %ymm10
  vpandq %ymm13, %ymm8, %ymm11
  valignq $3, %ymm7, %ymm8, %ymm8
  vpsrlq $48, %ymm8, %ymm8
  vpsrlq $47, %ymm22, %ymm13
  vpsrlq $47, %ymm7, %ymm7
  vpaddq %ymm8, %ymm9, %ymm8
  vpaddq %ymm13, %ymm10, %ymm9
  vpaddq %ymm7, %ymm11, %ymm7
  vmovdqu64 %ymm12, 128(%r9)
  vmovdqu64 %ymm14, 160(%r9)
  vmovdqu64 %ymm16, 192(%r9)
  vmovdqu64 %ymm12, 512(%r9)
  vmovdqu64 %ymm14, 544(%r9)
  vmovdqu64 %ymm16, 576(%r9)
  vmovdqu64 %ymm1, 224(%r9)
  vmovdqu64 %ymm2, 256(%r9)
  vmovdqu64 %ymm0, 288(%r9)
  vpbroadcastq Lu_constants+336(%rip), %ymm10
  vmovdqu64 %ymm10, 320(%r9)
  vmovdqu64 %ymm10, 352(%r9)
  vmovdqu Lu_wide+47456(%rip), %ymm10
  vmovdqu64 %ymm10, 384(%r9)
  vpxorq %xmm10, %xmm10, %xmm10
  vpxorq %xmm11, %xmm11, %xmm11
  valignq $3, %ymm1, %ymm2, %ymm13
  vpmadd52luq %ymm13, %ymm13, %ymm10
  vpmadd52huq %ymm13, %ymm13, %ymm11
  vpxorq %xmm15, %xmm15, %xmm15
  vpxorq %xmm18, %xmm18, %xmm18
  valignq $3, %ymm2, %ymm0, %ymm22
  vpaddq %ymm1, %ymm1, %ymm23
  valignq $3, %ymm22, %ymm23, %ymm24
  vpmadd52luq %ymm24, %ymm2, %ymm15
  vpmadd52huq %ymm24, %ymm2, %ymm18
  vpxorq %xmm25, %xmm25, %xmm25
  vpxorq %xmm26, %xmm26, %xmm26
  vpmadd52luq %ymm1, %ymm1, %ymm25
  vpmadd52huq %ymm1, %ymm1, %ymm26
  vpmadd52luq %ymm24, %ymm22, %ymm10
  vpmadd52huq %ymm24, %ymm22, %ymm11
  vpmadd52luq %ymm13, %ymm23, %ymm15
  vpmadd52huq %ymm13, %ymm23, %ymm18
  vpmadd52luq %ymm2, %ymm22, %ymm25
  vpmadd52huq %ymm2, %ymm22, %ymm26
  valignq $1, %ymm22, %ymm23, %ymm27
  valignq $2, %ymm22, %ymm23, %ymm28
  vpmadd52luq %ymm28, %ymm27, %ymm10
  vpmadd52huq %ymm28, %ymm27, %ymm11
  valignq $2, %ymm2, %ymm0, %ymm29
  vpmadd52luq %ymm27, %ymm29, %ymm15
  vpmadd52huq %ymm27, %ymm29, %ymm18
  vpmadd52luq %ymm13, %ymm27, %ymm25
  vpmadd52huq %ymm13, %ymm27, %ymm26
  vpmadd52luq %ymm29, %ymm23, %ymm10
  vpmadd52huq %ymm29, %ymm23, %ymm11
  valignq $1, %ymm2, %ymm0, %ymm13
  vpmadd52luq %ymm28, %ymm13, %ymm15
  vpmadd52huq %ymm28, %ymm13, %ymm18
  vpmadd52luq %ymm13, %ymm29, %ymm25
  vpmadd52huq %ymm13, %ymm29, %ymm26
  valignq $1, %ymm1, %ymm2, %ymm23
  vpaddq %ymm23, %ymm23, %ymm27
  vpmadd52luq %ymm13, %ymm27, %ymm10
  vpmadd52huq %ymm13, %ymm27, %ymm11
  valignq $2, %ymm1, %ymm2, %ymm13
  vpmadd52luq %ymm13, %ymm27, %ymm15
  vpmadd52huq %ymm13, %ymm27, %ymm18
  vpmadd52luq %ymm23, %ymm24, %ymm25
  vpmadd52huq %ymm23, %ymm24, %ymm26
  vpaddq %ymm13, %ymm13, %ymm23
  vpmadd52luq %ymm2, %ymm23, %ymm10
  vpmadd52huq %ymm2, %ymm23, %ymm11
  vpaddq %ymm15, %ymm15, %ymm15
  vpaddq %ymm18, %ymm18, %ymm18
  vpmadd52luq %ymm22, %ymm22, %ymm15
  vpmadd52huq %ymm22, %ymm22, %ymm18
  vpmadd52luq %ymm13, %ymm28, %ymm25
  vpmadd52huq %ymm13, %ymm28, %ymm26
  vpaddq %ymm10, %ymm10, %ymm10{%k1}
  vpaddq %ymm25, %ymm25, %ymm13
  vmovdqa64 %ymm10, %ymm22
  vpermt2q %ymm13, %ymm17, %ymm22
  vmovdqa64 %ymm11, %ymm23
  vpermt2q %ymm18, %ymm19, %ymm23
  vpsllvq %ymm21, %ymm23, %ymm21
  vpaddq %ymm21, %ymm22, %ymm21
  vmovdqa64 %ymm15, %ymm22
  vpermt2q %ymm13, %ymm19, %ymm22
  vpermt2q %ymm26, %ymm17, %ymm11
  vpsllvq %ymm6, %ymm11, %ymm11
  vpaddq %ymm11, %ymm22, %ymm11
  vpermt2q %ymm10, %ymm20, %ymm15
  vpermt2q %ymm26, %ymm19, %ymm18
  vpsllvq %ymm6, %ymm18, %ymm6
  vpaddq %ymm6, %ymm15, %ymm6
  vpaddq %ymm8, %ymm21, %ymm10
  vpaddq %ymm9, %ymm11, %ymm11
  vpaddq %ymm7, %ymm6, %ymm6
  vpaddq %ymm8, %ymm8, %ymm8
  vpaddq %ymm9, %ymm9, %ymm9
  vpaddq %ymm7, %ymm7, %ymm7
  vpaddq %ymm8, %ymm10, %ymm8
  vpaddq %ymm9, %ymm11, %ymm9
  vpaddq %ymm7, %ymm6, %ymm6
  vmovdqu64 %ymm8, 608(%r9)
  vmovdqu64 %ymm9, 640(%r9)
  vmovdqu64 %ymm6, 672(%r9)
  vpaddq %ymm12, %ymm12, %ymm6
  vpaddq %ymm14, %ymm14, %ymm7
  vpaddq %ymm16, %ymm16, %ymm3
  vpaddq %ymm12, %ymm6, %ymm4
  vpaddq %ymm14, %ymm7, %ymm5
  vpaddq %ymm16, %ymm3, %ymm3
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
  leaq 16464(%rsp), %rsi
  movl $51, %ecx
Lfastp521_windows_window:
  call Lfastp521_windows_point
  movl $9, %ebx
  call Lu_ifma521double
  call Lu_ifma521add
  subq $8, %rsi
  decl %ecx
  testl $3, %ecx
  jne Lfastp521_windows_window
  subq $672, %rsi
  testl %ecx, %ecx
  jne Lfastp521_windows_window
  leaq 17152(%rsp), %rsi
  call Lfastp521_windows_point
  call Lu_ifma521add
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
  vmovdqu 128(%r9), %ymm6
  vpbroadcastq Lu_constants+384(%rip), %ymm7
  vpandq %ymm7, %ymm6, %ymm8
  vmovdqu 160(%r9), %ymm9
  vmovdqu Lu_wide+36480(%rip), %ymm10
  vpandq %ymm10, %ymm9, %ymm11
  vmovdqu 192(%r9), %ymm12
  vpbroadcastq Lu_constants+288(%rip), %ymm13
  vpandq %ymm13, %ymm12, %ymm14
  valignq $3, %ymm9, %ymm12, %ymm12
  vpsrlq $48, %ymm12, %ymm12
  vpsrlq $47, %ymm6, %ymm6
  vpsrlq $47, %ymm9, %ymm9
  vpaddq %ymm12, %ymm8, %ymm8
  vpaddq %ymm6, %ymm11, %ymm6
  vpaddq %ymm9, %ymm14, %ymm9
  vpsllq $2, %ymm8, %ymm8
  vpsllq $2, %ymm6, %ymm6
  vpsllq $2, %ymm9, %ymm9
  vpsllq $2, %ymm0, %ymm0
  vpsllq $2, %ymm1, %ymm1
  vpsllq $2, %ymm2, %ymm2
  vpaddq %ymm3, %ymm3, %ymm3
  vpaddq %ymm5, %ymm5, %ymm5
  vpaddq %ymm4, %ymm4, %ymm4
  vpandq %ymm7, %ymm3, %ymm7
  vpandq %ymm10, %ymm5, %ymm10
  vpandq %ymm13, %ymm4, %ymm11
  valignq $3, %ymm5, %ymm4, %ymm4
  vpsrlq $48, %ymm4, %ymm4
  vpsrlq $47, %ymm3, %ymm3
  vpsrlq $47, %ymm5, %ymm5
  vpaddq %ymm4, %ymm7, %ymm4
  vpaddq %ymm3, %ymm10, %ymm3
  vpaddq %ymm5, %ymm11, %ymm5
  vmovdqu Lu_wide+39584(%rip), %ymm7
  vmovdqa64 %ymm9, %ymm10
  vpermt2q %ymm2, %ymm7, %ymm10
  vmovdqa64 %ymm5, %ymm11
  vpermt2q %ymm5, %ymm7, %ymm11
  vmovdqu Lu_wide+39680(%rip), %ymm12
  vmovdqa64 %ymm10, %ymm13
  vpermt2q %ymm11, %ymm12, %ymm13
  vpsllq $0, %ymm13, %ymm13
  vmovdqu Lu_wide+39648(%rip), %ymm14
  vmovdqa64 %ymm8, %ymm15
  vpermt2q %ymm0, %ymm14, %ymm15
  vmovdqa64 %ymm4, %ymm16
  vpermt2q %ymm4, %ymm14, %ymm16
  vmovdqa64 %ymm15, %ymm17
  vpermt2q %ymm16, %ymm12, %ymm17
  vpandq Lu_constants+1888(%rip){1to4}, %ymm17, %ymm18
  vpsllq $48, %ymm18, %ymm18
  vpaddq %ymm18, %ymm13, %ymm13
  vpsrlq $10, %ymm17, %ymm17
  vmovdqa64 %ymm6, %ymm18
  vpermt2q %ymm1, %ymm14, %ymm18
  vmovdqa64 %ymm3, %ymm19
  vpermt2q %ymm3, %ymm14, %ymm19
  vmovdqa64 %ymm18, %ymm20
  vpermt2q %ymm19, %ymm12, %ymm20
  vpandq Lu_constants+1896(%rip){1to4}, %ymm20, %ymm21
  vpsllq $37, %ymm21, %ymm21
  vpaddq %ymm21, %ymm17, %ymm17
  vpsrlq $21, %ymm20, %ymm20
  vpermt2q %ymm0, %ymm7, %ymm8
  vpermt2q %ymm4, %ymm7, %ymm4
  vmovdqu Lu_wide+39616(%rip), %ymm0
  vmovdqa64 %ymm8, %ymm21
  vpermt2q %ymm4, %ymm0, %ymm21
  vpandq Lu_constants+1904(%rip){1to4}, %ymm21, %ymm22
  vpsllq $27, %ymm22, %ymm22
  vpaddq %ymm22, %ymm20, %ymm20
  vpsrlq $31, %ymm21, %ymm21
  vpermt2q %ymm1, %ymm7, %ymm6
  vpermt2q %ymm3, %ymm7, %ymm3
  vmovdqa64 %ymm6, %ymm1
  vpermt2q %ymm3, %ymm0, %ymm1
  vpandq Lu_constants+1912(%rip){1to4}, %ymm1, %ymm22
  vpsllq $16, %ymm22, %ymm22
  vpaddq %ymm22, %ymm21, %ymm21
  vpsrlq $42, %ymm1, %ymm1
  vpermt2q %ymm11, %ymm0, %ymm10
  vpsllq $5, %ymm10, %ymm10
  vpaddq %ymm10, %ymm1, %ymm1
  vpermt2q %ymm16, %ymm0, %ymm15
  vpandq Lu_constants+1496(%rip){1to4}, %ymm15, %ymm10
  vpsllq $53, %ymm10, %ymm10
  vpaddq %ymm10, %ymm1, %ymm1
  vpsrlq $5, %ymm15, %ymm10
  vpermt2q %ymm19, %ymm0, %ymm18
  vpandq Lu_constants+1920(%rip){1to4}, %ymm18, %ymm11
  vpsllq $42, %ymm11, %ymm11
  vpaddq %ymm11, %ymm10, %ymm10
  vpsrlq $16, %ymm18, %ymm11
  vpermt2q %ymm2, %ymm14, %ymm9
  vpermt2q %ymm5, %ymm14, %ymm5
  vpermt2q %ymm5, %ymm0, %ymm9
  vpandq Lu_constants+1928(%rip){1to4}, %ymm9, %ymm2
  vpsllq $31, %ymm2, %ymm2
  vpaddq %ymm2, %ymm11, %ymm2
  vpsrlq $27, %ymm9, %ymm5
  vpermt2q %ymm4, %ymm12, %ymm8
  vpandq Lu_constants+1936(%rip){1to4}, %ymm8, %ymm4
  vpsllq $21, %ymm4, %ymm4
  vpaddq %ymm4, %ymm5, %ymm4
  vpsrlq $37, %ymm8, %ymm5
  vpermt2q %ymm3, %ymm12, %ymm6
  vpsllq $10, %ymm6, %ymm3
  vpaddq %ymm3, %ymm5, %ymm3
  vmovdqa64 %ymm10, %ymm5
  vpermt2q %ymm2, %ymm7, %ymm5
  vmovdqa64 %ymm4, %ymm6
  vpermt2q %ymm3, %ymm7, %ymm6
  vmovdqa64 %ymm5, %ymm8
  vpermt2q %ymm6, %ymm0, %ymm8
  vmovdqu64 %ymm8, 40(%r12)
  vmovdqa64 %ymm1, %ymm8
  vpermt2q %ymm10, %ymm7, %ymm8
  vmovdqa64 %ymm2, %ymm9
  vpermt2q %ymm4, %ymm7, %ymm9
  vmovdqa64 %ymm8, %ymm11
  vpermt2q %ymm9, %ymm0, %ymm11
  vmovdqu64 %ymm11, 32(%r12)
  vmovdqa64 %ymm13, %ymm11
  vpermt2q %ymm17, %ymm7, %ymm11
  vmovdqa64 %ymm20, %ymm15
  vpermt2q %ymm21, %ymm7, %ymm15
  vmovdqa64 %ymm11, %ymm7
  vpermt2q %ymm15, %ymm0, %ymm7
  vmovdqu64 %ymm7, 0(%r12)
  vmovdqa64 %ymm10, %ymm7
  vpermt2q %ymm2, %ymm14, %ymm7
  vmovdqa64 %ymm4, %ymm16
  vpermt2q %ymm3, %ymm14, %ymm16
  vpermt2q %ymm16, %ymm0, %ymm7
  vmovdqu64 %ymm7, 112(%r12)
  vpermt2q %ymm10, %ymm14, %ymm1
  vpermt2q %ymm4, %ymm14, %ymm2
  vpermt2q %ymm2, %ymm0, %ymm1
  vmovdqu64 %ymm1, 104(%r12)
  vpermt2q %ymm17, %ymm14, %ymm13
  vpermt2q %ymm21, %ymm14, %ymm20
  vpermt2q %ymm20, %ymm0, %ymm13
  vmovdqu64 %ymm13, 72(%r12)
  vpermt2q %ymm6, %ymm12, %ymm5
  vmovdqu64 %ymm5, 184(%r12)
  vpermt2q %ymm9, %ymm12, %ymm8
  vmovdqu64 %ymm8, 176(%r12)
  vpermt2q %ymm15, %ymm12, %ymm11
  vmovdqu64 %ymm11, 144(%r12)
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
Lfastp521_windows_point:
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
  vmovdqu 352(%rsi), %xmm6
  vmovdqu %xmm6, 1072(%r9)
  vmovdqu 384(%rsi), %xmm6
  vmovdqu %xmm6, 1088(%r9)
  vmovdqu 416(%rsi), %xmm6
  vmovdqu %xmm6, 1104(%r9)
  vmovdqu 448(%rsi), %xmm6
  vmovdqu %xmm6, 1120(%r9)
  vmovdqu 480(%rsi), %xmm6
  vmovdqu %xmm6, 1136(%r9)
  vmovdqu 512(%rsi), %xmm6
  vmovdqu %xmm6, 1152(%r9)
  vmovdqu 544(%rsi), %xmm6
  vmovdqu %xmm6, 1168(%r9)
  vmovdqu 576(%rsi), %xmm6
  vmovdqu %xmm6, 1184(%r9)
  vmovdqu 608(%rsi), %xmm6
  vmovdqu %xmm6, 1200(%r9)
  vmovdqu 640(%rsi), %xmm6
  vmovdqu %xmm6, 1216(%r9)
  vmovdqu 672(%rsi), %xmm6
  vmovdqu %xmm6, 1232(%r9)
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
Lu_ifma521lanes30:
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
  vmovdqu 32(%rdx), %ymm1
  vmovdqu 32(%rsi), %ymm4
  vpermt2q %ymm1, %ymm0, %ymm4
  vmovdqu 32(%r8), %ymm10
  vmovdqu 32(%rcx), %ymm11
  vpermt2q %ymm10, %ymm0, %ymm11
  vmovdqa64 %ymm4, %ymm12
  vpermt2q %ymm11, %ymm5, %ymm12
  vmovdqu 32(%rsi), %ymm13
  vpermt2q %ymm1, %ymm7, %ymm13
  vmovdqu 32(%rcx), %ymm1
  vpermt2q %ymm10, %ymm7, %ymm1
  vmovdqa64 %ymm13, %ymm10
  vpermt2q %ymm1, %ymm5, %ymm10
  vpermt2q %ymm11, %ymm9, %ymm4
  vpermt2q %ymm1, %ymm9, %ymm13
  vmovdqu 64(%rdx), %ymm1
  vmovdqu 64(%rsi), %ymm11
  vpermt2q %ymm1, %ymm0, %ymm11
  vmovdqu 64(%r8), %ymm14
  vmovdqu 64(%rcx), %ymm15
  vpermt2q %ymm14, %ymm0, %ymm15
  vmovdqa64 %ymm11, %ymm0
  vpermt2q %ymm15, %ymm5, %ymm0
  vmovdqu64 64(%rsi), %ymm16
  vpermt2q %ymm1, %ymm7, %ymm16
  vmovdqu 64(%rcx), %ymm1
  vpermt2q %ymm14, %ymm7, %ymm1
  vpermt2q %ymm1, %ymm5, %ymm16
  vpermt2q %ymm15, %ymm9, %ymm11
  vmovdqu64 %ymm2, 256(%rdi)
  vmovdqu64 %ymm4, 128(%rdi)
  vmovdqu64 %ymm11, 0(%rdi)
  vmovdqu64 %ymm8, 224(%rdi)
  vmovdqu64 %ymm13, 96(%rdi)
  vmovdqu64 %ymm6, 320(%rdi)
  vmovdqu64 %ymm12, 192(%rdi)
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu64 %ymm3, 288(%rdi)
  vmovdqu64 %ymm10, 160(%rdi)
  vmovdqu64 %ymm16, 32(%rdi)
  ret
  .p2align 4
Lu_ifma521lanes31:
  vmovdqu 256(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpbroadcastq Lu_constants+464(%rip), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq %ymm1, %ymm2, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpbroadcastq Lu_constants+312(%rip), %ymm3
  vpaddq %ymm3, %ymm1, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  vmovdqu 224(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq %ymm1, %ymm2, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq %ymm1, %ymm3, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 320(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq %ymm1, %ymm2, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 320(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq %ymm1, %ymm2, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq %ymm1, %ymm3, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 288(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq %ymm1, %ymm2, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq %ymm1, %ymm2, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq %ymm1, %ymm3, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  nop
  nop
  nop
  ret
  .p2align 4
Lu_ifma521lanes32:
  vmovdqu 256(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq Lu_constants+1840(%rip){1to4}, %ymm1, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpbroadcastq Lu_constants+1848(%rip), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq Lu_constants+1856(%rip){1to4}, %ymm1, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  vmovdqu 224(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq Lu_constants+1864(%rip){1to4}, %ymm1, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq Lu_constants+880(%rip){1to4}, %ymm1, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 320(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq Lu_constants+1824(%rip){1to4}, %ymm1, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 320(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq %ymm1, %ymm2, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq Lu_constants+280(%rip){1to4}, %ymm1, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 288(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq Lu_constants+1872(%rip){1to4}, %ymm1, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq Lu_constants+464(%rip){1to4}, %ymm1, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpermq $149, %ymm0, %ymm1
  vpaddq Lu_constants+1880(%rip){1to4}, %ymm1, %ymm1
  vpermq $0, %ymm0, %ymm0
  vpsubq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  ret
  .p2align 4
Lu_ifma521lanes33:
  movl $0x44, %eax
  kmovw %eax, %k1
  movl $0x88, %eax
  kmovw %eax, %k2
  vmovdqu 256(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vpbroadcastq 264(%rsi), %ymm0
  vpbroadcastq 256(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpbroadcastq Lu_constants+464(%rip), %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm3, %ymm1, %ymm0
  vpsubq 272(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 256(%rbx)
  vmovdqu 128(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vpbroadcastq 136(%rsi), %ymm0
  vpbroadcastq 128(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm3, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm3, %ymm1, %ymm0
  vpsubq 144(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 128(%rbx)
  vmovdqu 0(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  vpbroadcastq 8(%rsi), %ymm0
  vpbroadcastq 0(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpbroadcastq Lu_constants+312(%rip), %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm4, %ymm1, %ymm0
  vpsubq 16(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 0(%rbx)
  vmovdqu 224(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vpbroadcastq 232(%rsi), %ymm0
  vpbroadcastq 224(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm3, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm3, %ymm1, %ymm0
  vpsubq 240(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 224(%rbx)
  vmovdqu 96(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vpbroadcastq 104(%rsi), %ymm0
  vpbroadcastq 96(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm4, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm4, %ymm1, %ymm0
  vpsubq 112(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 96(%rbx)
  vmovdqu 320(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 320(%rdi)
  vpbroadcastq 328(%rsi), %ymm0
  vpbroadcastq 320(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm3, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm3, %ymm1, %ymm0
  vpsubq 336(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 320(%rbx)
  vmovdqu 192(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq 200(%rsi), %ymm0
  vpbroadcastq 192(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm3, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm3, %ymm1, %ymm0
  vpsubq 208(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 192(%rbx)
  vmovdqu 64(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq 72(%rsi), %ymm0
  vpbroadcastq 64(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm4, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm4, %ymm1, %ymm0
  vpsubq 80(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 64(%rbx)
  vmovdqu 288(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vpbroadcastq 296(%rsi), %ymm0
  vpbroadcastq 288(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm3, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm3, %ymm1, %ymm0
  vpsubq 304(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 288(%rbx)
  vmovdqu 160(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq 168(%rsi), %ymm0
  vpbroadcastq 160(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm3, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm3, %ymm1, %ymm0
  vpsubq 176(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 160(%rbx)
  vmovdqu 32(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vpbroadcastq 40(%rsi), %ymm0
  vpbroadcastq 32(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm4, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm4, %ymm1, %ymm0
  vpsubq 48(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 32(%rbx)
  nop
  ret
  .p2align 4
Lu_ifma521lanes34:
  movl $0x22, %eax
  kmovw %eax, %k1
  movl $0x44, %eax
  kmovw %eax, %k2
  movl $0x88, %eax
  kmovw %eax, %k3
  vpbroadcastq 280(%rsi), %ymm0
  vpblendmq 256(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 280(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 256(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 256(%rdi)
  vpbroadcastq 152(%rsi), %ymm0
  vpblendmq 128(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 152(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 128(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 128(%rdi)
  vpbroadcastq 24(%rsi), %ymm0
  vpblendmq 0(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 24(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 0(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 0(%rdi)
  vpbroadcastq 248(%rsi), %ymm0
  vpblendmq 224(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 248(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 224(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 224(%rdi)
  vpbroadcastq 120(%rsi), %ymm0
  vpblendmq 96(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 120(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 96(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 96(%rdi)
  vpbroadcastq 344(%rsi), %ymm0
  vpblendmq 320(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 344(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 320(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 320(%rdi)
  vpbroadcastq 216(%rsi), %ymm0
  vpblendmq 192(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 216(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 192(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq 88(%rsi), %ymm0
  vpblendmq 64(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 88(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 64(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq 312(%rsi), %ymm0
  vpblendmq 288(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 312(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 288(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 288(%rdi)
  vpbroadcastq 184(%rsi), %ymm0
  vpblendmq 160(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 184(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 160(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq 56(%rsi), %ymm0
  vpblendmq 32(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 56(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 32(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 32(%rdi)
  ret
  .p2align 4
Lu_ifma521lanes35:
  vmovdqu 256(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpermq $149, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpermq $149, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpermq $149, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  vmovdqu 224(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpermq $149, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpermq $149, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 320(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpermq $149, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 320(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpermq $149, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpermq $149, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 288(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpermq $149, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpermq $149, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpermq $149, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  nop
  ret
  .p2align 4
Lu_ifma521lanes36:
  movl $0xee, %eax
  kmovw %eax, %k1
  vmovdqu 256(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpaddq Lu_constants+1840(%rip){1to4}, %ymm1, %ymm1
  vmovdqu 256(%rdx), %ymm2
  vpsubq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 256(%rdi)
  vpblendmq %ymm2, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 256(%rbx)
  vmovdqu 128(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpbroadcastq Lu_constants+1848(%rip), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu 128(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpblendmq %ymm3, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 128(%rbx)
  vmovdqu 0(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpaddq Lu_constants+1856(%rip){1to4}, %ymm1, %ymm1
  vmovdqu 0(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 0(%rdi)
  vpblendmq %ymm3, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 0(%rbx)
  vmovdqu 224(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpaddq Lu_constants+1864(%rip){1to4}, %ymm1, %ymm1
  vmovdqu 224(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpblendmq %ymm3, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 224(%rbx)
  vmovdqu 96(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpaddq Lu_constants+880(%rip){1to4}, %ymm1, %ymm1
  vmovdqu 96(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 96(%rdi)
  vpblendmq %ymm3, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 96(%rbx)
  vmovdqu 320(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpaddq Lu_constants+1824(%rip){1to4}, %ymm1, %ymm1
  vmovdqu 320(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 320(%rdi)
  vpblendmq %ymm3, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 320(%rbx)
  vmovdqu 192(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm2, %ymm1
  vmovdqu 192(%rdx), %ymm2
  vpsubq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 192(%rdi)
  vpblendmq %ymm2, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 192(%rbx)
  vmovdqu 64(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpaddq Lu_constants+280(%rip){1to4}, %ymm1, %ymm1
  vmovdqu 64(%rdx), %ymm2
  vpsubq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 64(%rdi)
  vpblendmq %ymm2, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 64(%rbx)
  vmovdqu 288(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpaddq Lu_constants+1872(%rip){1to4}, %ymm1, %ymm1
  vmovdqu 288(%rdx), %ymm2
  vpsubq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 288(%rdi)
  vpblendmq %ymm2, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 288(%rbx)
  vmovdqu 160(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpaddq Lu_constants+464(%rip){1to4}, %ymm1, %ymm1
  vmovdqu 160(%rdx), %ymm2
  vpsubq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 160(%rdi)
  vpblendmq %ymm2, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 160(%rbx)
  vmovdqu 32(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpaddq Lu_constants+1880(%rip){1to4}, %ymm1, %ymm1
  vmovdqu 32(%rdx), %ymm2
  vpsubq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 32(%rdi)
  vpblendmq %ymm2, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 32(%rbx)
  nop
  nop
  ret
  .p2align 4
Lu_ifma521lanes37:
  vmovdqu 256(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpbroadcastq Lu_constants+464(%rip), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu 256(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 256(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq Lu_constants+1840(%rip){1to4}, %ymm0, %ymm0
  vpsubq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rbx)
  vmovdqu 128(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm2, %ymm1
  vmovdqu 128(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpbroadcastq Lu_constants+1848(%rip), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rbx)
  vmovdqu 0(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm3
  vpbroadcastq Lu_constants+312(%rip), %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vmovdqu 0(%rdx), %ymm5
  vpsubq %ymm5, %ymm3, %ymm3
  vmovdqu64 %ymm3, 0(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq Lu_constants+1856(%rip){1to4}, %ymm0, %ymm0
  vpsubq %ymm5, %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rbx)
  vmovdqu 224(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm3
  vpaddq %ymm3, %ymm2, %ymm3
  vmovdqu 224(%rdx), %ymm5
  vpsubq %ymm5, %ymm3, %ymm3
  vmovdqu64 %ymm3, 224(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq Lu_constants+1864(%rip){1to4}, %ymm0, %ymm0
  vpsubq %ymm5, %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rbx)
  vmovdqu 96(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm3
  vpaddq %ymm3, %ymm4, %ymm3
  vmovdqu 96(%rdx), %ymm5
  vpsubq %ymm5, %ymm3, %ymm3
  vmovdqu64 %ymm3, 96(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq Lu_constants+880(%rip){1to4}, %ymm0, %ymm0
  vpsubq %ymm5, %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rbx)
  vmovdqu 320(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm3
  vpaddq %ymm3, %ymm2, %ymm3
  vmovdqu 320(%rdx), %ymm5
  vpsubq %ymm5, %ymm3, %ymm3
  vmovdqu64 %ymm3, 320(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq Lu_constants+1824(%rip){1to4}, %ymm0, %ymm0
  vpsubq %ymm5, %ymm0, %ymm0
  vmovdqu64 %ymm0, 320(%rbx)
  vmovdqu 192(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm3
  vpaddq %ymm3, %ymm2, %ymm3
  vmovdqu 192(%rdx), %ymm5
  vpsubq %ymm5, %ymm3, %ymm3
  vmovdqu64 %ymm3, 192(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vpsubq %ymm5, %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rbx)
  vmovdqu 64(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm4, %ymm1
  vmovdqu 64(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 64(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq Lu_constants+280(%rip){1to4}, %ymm0, %ymm0
  vpsubq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rbx)
  vmovdqu 288(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm2, %ymm1
  vmovdqu 288(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 288(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq Lu_constants+1872(%rip){1to4}, %ymm0, %ymm0
  vpsubq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rbx)
  vmovdqu 160(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm2, %ymm1
  vmovdqu 160(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 160(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vpsubq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rbx)
  vmovdqu 32(%rsi), %ymm0
  vpermq $0, %ymm0, %ymm1
  vpaddq %ymm1, %ymm4, %ymm1
  vmovdqu 32(%rdx), %ymm2
  vpsubq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 32(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq Lu_constants+1880(%rip){1to4}, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rbx)
  nop
  ret
  .p2align 4
Lu_ifma521lanes38:
  movl $0x44, %eax
  kmovw %eax, %k1
  movl $0x88, %eax
  kmovw %eax, %k2
  vmovdqu 256(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vpbroadcastq 264(%rsi), %ymm0
  vpbroadcastq 256(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpbroadcastq Lu_constants+464(%rip), %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm3, %ymm1, %ymm0
  vpsubq 272(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 256(%rbx)
  vmovdqu 128(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rdi)
  vpbroadcastq 136(%rsi), %ymm0
  vpbroadcastq 128(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm3, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm3, %ymm1, %ymm0
  vpsubq 144(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 128(%rbx)
  vmovdqu 0(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rdi)
  vpbroadcastq 8(%rsi), %ymm0
  vpbroadcastq 0(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpbroadcastq Lu_constants+312(%rip), %ymm4
  vpaddq %ymm4, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm4, %ymm1, %ymm0
  vpsubq 16(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 0(%rbx)
  vmovdqu 224(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rdi)
  vpbroadcastq 232(%rsi), %ymm0
  vpbroadcastq 224(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm3, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm3, %ymm1, %ymm0
  vpsubq 240(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 224(%rbx)
  vmovdqu 96(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rdi)
  vpbroadcastq 104(%rsi), %ymm0
  vpbroadcastq 96(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm4, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm4, %ymm1, %ymm0
  vpsubq 112(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 96(%rbx)
  vmovdqu 320(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 320(%rdi)
  vpbroadcastq 328(%rsi), %ymm0
  vpbroadcastq 320(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm3, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm3, %ymm1, %ymm0
  vpsubq 336(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 320(%rbx)
  vmovdqu 192(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq 200(%rsi), %ymm0
  vpbroadcastq 192(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm3, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm3, %ymm1, %ymm0
  vpsubq 208(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 192(%rbx)
  vmovdqu 64(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq 72(%rsi), %ymm0
  vpbroadcastq 64(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm4, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm4, %ymm1, %ymm0
  vpsubq 80(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 64(%rbx)
  vmovdqu 288(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vpbroadcastq 296(%rsi), %ymm0
  vpbroadcastq 288(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm3, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm3, %ymm1, %ymm0
  vpsubq 304(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 288(%rbx)
  vmovdqu 160(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq 168(%rsi), %ymm0
  vpbroadcastq 160(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm3, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm3, %ymm1, %ymm0
  vpsubq 176(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 160(%rbx)
  vmovdqu 32(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  vpbroadcastq 40(%rsi), %ymm0
  vpbroadcastq 32(%rsi), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vpaddq %ymm4, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm2{%k1}
  vpaddq %ymm4, %ymm1, %ymm0
  vpsubq 48(%rsi){1to4}, %ymm0, %ymm2{%k2}
  vmovdqu64 %ymm2, 32(%rbx)
  ret
  .p2align 4
Lu_ifma521lanes39:
  vpbroadcastq Lu_constants+2048(%rip), %ymm0
  vpaddq 256(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rdi)
  vpbroadcastq Lu_constants+528(%rip), %ymm0
  vpaddq 128(%rsi), %ymm0, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpbroadcastq Lu_constants+408(%rip), %ymm1
  vpaddq 0(%rsi), %ymm1, %ymm1
  vmovdqu64 %ymm1, 0(%rdi)
  vpbroadcastq Lu_constants+2056(%rip), %ymm1
  vpaddq 224(%rsi), %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpbroadcastq Lu_constants+1824(%rip), %ymm1
  vpaddq 96(%rsi), %ymm1, %ymm1
  vmovdqu64 %ymm1, 96(%rdi)
  vpbroadcastq Lu_constants+656(%rip), %ymm1
  vpaddq 320(%rsi), %ymm1, %ymm1
  vmovdqu64 %ymm1, 320(%rdi)
  vpaddq 192(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq Lu_constants+328(%rip), %ymm0
  vpaddq 64(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq Lu_constants+920(%rip), %ymm0
  vpaddq 288(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq Lu_constants+536(%rip), %ymm0
  vpaddq 32(%rsi), %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  ret
  .p2align 4
Lu_ifma521lanes40:
  movl $0x22, %eax
  kmovw %eax, %k1
  movl $0x44, %eax
  kmovw %eax, %k2
  movl $0x88, %eax
  kmovw %eax, %k3
  vpbroadcastq 280(%rsi), %ymm0
  vpblendmq 256(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 280(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 256(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 256(%rdi)
  vpbroadcastq 152(%rsi), %ymm0
  vpblendmq 128(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 152(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 128(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 128(%rdi)
  vpbroadcastq 24(%rsi), %ymm0
  vpblendmq 0(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 24(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 0(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 0(%rdi)
  vpbroadcastq 248(%rsi), %ymm0
  vpblendmq 224(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 248(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 224(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 224(%rdi)
  vpbroadcastq 120(%rsi), %ymm0
  vpblendmq 96(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 120(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 96(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 96(%rdi)
  vpbroadcastq 344(%rsi), %ymm0
  vpblendmq 320(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 344(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 320(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 320(%rdi)
  vpbroadcastq 216(%rsi), %ymm0
  vpblendmq 192(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 216(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 192(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 192(%rdi)
  vpbroadcastq 88(%rsi), %ymm0
  vpblendmq 64(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 88(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 64(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 64(%rdi)
  vpbroadcastq 312(%rsi), %ymm0
  vpblendmq 288(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 312(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 288(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 288(%rdi)
  vpbroadcastq 184(%rsi), %ymm0
  vpblendmq 160(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 184(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 160(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq 56(%rsi), %ymm0
  vpblendmq 32(%rdx){1to4}, %ymm0, %ymm0{%k1}
  vpblendmq 56(%rdx){1to4}, %ymm0, %ymm0{%k2}
  vpblendmq 32(%rcx), %ymm0, %ymm0{%k3}
  vmovdqu64 %ymm0, 32(%rdi)
  ret
  .p2align 4
Lu_ifma521lanes41:
  vmovdqu 256(%rsi), %ymm0
  vpermq $170, %ymm0, %ymm1
  vpbroadcastq Lu_constants+464(%rip), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu 256(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 256(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq Lu_constants+1840(%rip){1to4}, %ymm0, %ymm0
  vpsubq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rbx)
  vmovdqu 128(%rsi), %ymm0
  vpermq $170, %ymm0, %ymm1
  vpaddq %ymm1, %ymm2, %ymm1
  vmovdqu 128(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpbroadcastq Lu_constants+1848(%rip), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vpsubq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rbx)
  vmovdqu 0(%rsi), %ymm0
  vpermq $170, %ymm0, %ymm3
  vpbroadcastq Lu_constants+312(%rip), %ymm4
  vpaddq %ymm4, %ymm3, %ymm3
  vmovdqu 0(%rdx), %ymm5
  vpsubq %ymm5, %ymm3, %ymm3
  vmovdqu64 %ymm3, 0(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq Lu_constants+1856(%rip){1to4}, %ymm0, %ymm0
  vpsubq %ymm5, %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rbx)
  vmovdqu 224(%rsi), %ymm0
  vpermq $170, %ymm0, %ymm3
  vpaddq %ymm3, %ymm2, %ymm3
  vmovdqu 224(%rdx), %ymm5
  vpsubq %ymm5, %ymm3, %ymm3
  vmovdqu64 %ymm3, 224(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq Lu_constants+1864(%rip){1to4}, %ymm0, %ymm0
  vpsubq %ymm5, %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rbx)
  vmovdqu 96(%rsi), %ymm0
  vpermq $170, %ymm0, %ymm3
  vpaddq %ymm3, %ymm4, %ymm3
  vmovdqu 96(%rdx), %ymm5
  vpsubq %ymm5, %ymm3, %ymm3
  vmovdqu64 %ymm3, 96(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq Lu_constants+880(%rip){1to4}, %ymm0, %ymm0
  vpsubq %ymm5, %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rbx)
  vmovdqu 320(%rsi), %ymm0
  vpermq $170, %ymm0, %ymm3
  vpaddq %ymm3, %ymm2, %ymm3
  vmovdqu 320(%rdx), %ymm5
  vpsubq %ymm5, %ymm3, %ymm3
  vmovdqu64 %ymm3, 320(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq Lu_constants+1824(%rip){1to4}, %ymm0, %ymm0
  vpsubq %ymm5, %ymm0, %ymm0
  vmovdqu64 %ymm0, 320(%rbx)
  vmovdqu 192(%rsi), %ymm0
  vpermq $170, %ymm0, %ymm3
  vpaddq %ymm3, %ymm2, %ymm3
  vmovdqu 192(%rdx), %ymm5
  vpsubq %ymm5, %ymm3, %ymm3
  vmovdqu64 %ymm3, 192(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq %ymm0, %ymm1, %ymm0
  vpsubq %ymm5, %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rbx)
  vmovdqu 64(%rsi), %ymm0
  vpermq $170, %ymm0, %ymm1
  vpaddq %ymm1, %ymm4, %ymm1
  vmovdqu 64(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 64(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq Lu_constants+280(%rip){1to4}, %ymm0, %ymm0
  vpsubq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rbx)
  vmovdqu 288(%rsi), %ymm0
  vpermq $170, %ymm0, %ymm1
  vpaddq %ymm1, %ymm2, %ymm1
  vmovdqu 288(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 288(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq Lu_constants+1872(%rip){1to4}, %ymm0, %ymm0
  vpsubq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rbx)
  vmovdqu 160(%rsi), %ymm0
  vpermq $170, %ymm0, %ymm1
  vpaddq %ymm1, %ymm2, %ymm1
  vmovdqu 160(%rdx), %ymm3
  vpsubq %ymm3, %ymm1, %ymm1
  vmovdqu64 %ymm1, 160(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vpsubq %ymm3, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rbx)
  vmovdqu 32(%rsi), %ymm0
  vpermq $170, %ymm0, %ymm1
  vpaddq %ymm1, %ymm4, %ymm1
  vmovdqu 32(%rdx), %ymm2
  vpsubq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 32(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq Lu_constants+1880(%rip){1to4}, %ymm0, %ymm0
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rbx)
  ret
  .p2align 4
Lu_ifma521lanes42:
  movl $0x44, %eax
  kmovw %eax, %k1
  vpbroadcastq Lu_constants+464(%rip), %ymm0
  vpbroadcastq 256(%rsi), %ymm1
  vpsubq %ymm1, %ymm0, %ymm2
  vpblendmq %ymm1, %ymm2, %ymm1{%k1}
  vmovdqu64 %ymm1, 256(%rdi)
  vpbroadcastq 128(%rsi), %ymm1
  vpsubq %ymm1, %ymm0, %ymm2
  vpblendmq %ymm1, %ymm2, %ymm1{%k1}
  vmovdqu64 %ymm1, 128(%rdi)
  vpbroadcastq Lu_constants+312(%rip), %ymm1
  vpbroadcastq 0(%rsi), %ymm2
  vpsubq %ymm2, %ymm1, %ymm3
  vpblendmq %ymm2, %ymm3, %ymm2{%k1}
  vmovdqu64 %ymm2, 0(%rdi)
  vpbroadcastq 224(%rsi), %ymm2
  vpsubq %ymm2, %ymm0, %ymm3
  vpblendmq %ymm2, %ymm3, %ymm2{%k1}
  vmovdqu64 %ymm2, 224(%rdi)
  vpbroadcastq 96(%rsi), %ymm2
  vpsubq %ymm2, %ymm1, %ymm3
  vpblendmq %ymm2, %ymm3, %ymm2{%k1}
  vmovdqu64 %ymm2, 96(%rdi)
  vpbroadcastq 320(%rsi), %ymm2
  vpsubq %ymm2, %ymm0, %ymm3
  vpblendmq %ymm2, %ymm3, %ymm2{%k1}
  vmovdqu64 %ymm2, 320(%rdi)
  vpbroadcastq 192(%rsi), %ymm2
  vpsubq %ymm2, %ymm0, %ymm3
  vpblendmq %ymm2, %ymm3, %ymm2{%k1}
  vmovdqu64 %ymm2, 192(%rdi)
  vpbroadcastq 64(%rsi), %ymm2
  vpsubq %ymm2, %ymm1, %ymm3
  vpblendmq %ymm2, %ymm3, %ymm2{%k1}
  vmovdqu64 %ymm2, 64(%rdi)
  vpbroadcastq 288(%rsi), %ymm2
  vpsubq %ymm2, %ymm0, %ymm3
  vpblendmq %ymm2, %ymm3, %ymm2{%k1}
  vmovdqu64 %ymm2, 288(%rdi)
  vpbroadcastq 160(%rsi), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vpblendmq %ymm2, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq 32(%rsi), %ymm0
  vpsubq %ymm0, %ymm1, %ymm1
  vpblendmq %ymm0, %ymm1, %ymm0{%k1}
  vmovdqu64 %ymm0, 32(%rdi)
  nop
  ret
  .p2align 4
Lu_ifma521lanes43:
  prefetcht1 0(%r10)
  prefetcht1 64(%r10)
  prefetcht1 128(%r10)
  prefetcht1 192(%r10)
  addq $256, %r10
  vpxorq %xmm0, %xmm0, %xmm0
  vpxorq %xmm1, %xmm1, %xmm1
  vpxorq %xmm2, %xmm2, %xmm2
  vpxorq %xmm3, %xmm3, %xmm3
  vmovdqu 320(%rsi), %ymm4
  vpaddq %ymm4, %ymm4, %ymm5
  vmovdqu 224(%rsi), %ymm6
  vpaddq %ymm6, %ymm6, %ymm7
  vpaddq %ymm7, %ymm5, %ymm8
  vmovdqu 128(%rdx), %ymm9
  vmovdqu 320(%rdx), %ymm10
  vpsubq %ymm10, %ymm9, %ymm11
  vmovdqu 0(%rax), %ymm12
  vpmadd52luq %ymm11, %ymm8, %ymm12
  vpmadd52huq %ymm11, %ymm8, %ymm0
  vmovdqu 160(%rdx), %ymm13
  vmovdqu 32(%rax), %ymm14
  vpmadd52luq %ymm13, %ymm8, %ymm14
  vpmadd52huq %ymm13, %ymm8, %ymm1
  vmovdqu 256(%rsi), %ymm8
  vmovdqu 64(%rsi), %ymm15
  vpaddq %ymm15, %ymm8, %ymm16
  vmovdqu64 0(%rdx), %ymm17
  vmovdqu64 96(%rdx), %ymm18
  vpsubq %ymm18, %ymm17, %ymm19
  vmovdqu64 192(%rax), %ymm20
  vpmadd52luq %ymm19, %ymm16, %ymm20
  vmovdqu64 224(%rax), %ymm21
  vpmadd52huq %ymm19, %ymm16, %ymm21
  vmovdqu64 288(%rsi), %ymm22
  vpaddq %ymm22, %ymm22, %ymm23
  vmovdqu64 32(%rsi), %ymm24
  vpaddq %ymm24, %ymm23, %ymm25
  vmovdqu64 288(%rdx), %ymm26
  vpsubq %ymm26, %ymm18, %ymm27
  vpmadd52luq %ymm27, %ymm25, %ymm14
  vpmadd52huq %ymm27, %ymm25, %ymm1
  vmovdqu64 64(%rax), %ymm28
  vpmadd52luq %ymm11, %ymm25, %ymm28
  vpmadd52huq %ymm11, %ymm25, %ymm2
  vpaddq %ymm24, %ymm6, %ymm6
  vmovdqu64 128(%rax), %ymm29
  vpmadd52luq %ymm19, %ymm6, %ymm29
  vmovdqu64 160(%rax), %ymm30
  vpmadd52huq %ymm19, %ymm6, %ymm30
  vmovdqu64 32(%rdx), %ymm31
  vpsubq %ymm9, %ymm31, %ymm18
  vpmadd52luq %ymm18, %ymm6, %ymm20
  vpmadd52huq %ymm18, %ymm6, %ymm21
  vpaddq %ymm8, %ymm8, %ymm8
  vmovdqu 0(%rsi), %ymm9
  vmovdqu %ymm6, 2432(%r14)
  vpaddq %ymm9, %ymm8, %ymm6
  vpmadd52luq %ymm27, %ymm6, %ymm12
  vpmadd52huq %ymm27, %ymm6, %ymm0
  vpmadd52luq %ymm11, %ymm6, %ymm14
  vpmadd52huq %ymm11, %ymm6, %ymm1
  vpmadd52luq %ymm13, %ymm6, %ymm28
  vpmadd52huq %ymm13, %ymm6, %ymm2
  vmovdqu 192(%rsi), %ymm6
  vmovdqu64 %ymm16, 2464(%r14)
  vpaddq %ymm6, %ymm9, %ymm16
  vmovdqu %ymm8, 2496(%r14)
  vmovdqu 96(%rax), %ymm8
  vpmadd52luq %ymm19, %ymm16, %ymm8
  vpmadd52huq %ymm19, %ymm16, %ymm3
  vpmadd52luq %ymm18, %ymm16, %ymm29
  vpmadd52huq %ymm18, %ymm16, %ymm30
  vmovdqu64 64(%rdx), %ymm19
  vmovdqu64 %ymm25, 2528(%r14)
  vpsubq %ymm13, %ymm19, %ymm25
  vpmadd52luq %ymm25, %ymm16, %ymm20
  vpmadd52huq %ymm25, %ymm16, %ymm21
  vpaddq %ymm6, %ymm6, %ymm6
  vmovdqu64 %ymm16, 2560(%r14)
  vpaddq %ymm6, %ymm23, %ymm16
  vpmadd52luq %ymm13, %ymm16, %ymm12
  vpmadd52huq %ymm13, %ymm16, %ymm0
  vmovdqu64 160(%rsi), %ymm16
  vmovdqu %ymm7, 2592(%r14)
  vpaddq %ymm16, %ymm5, %ymm7
  vpmadd52luq %ymm18, %ymm7, %ymm8
  vpmadd52huq %ymm18, %ymm7, %ymm3
  vpmadd52luq %ymm25, %ymm7, %ymm29
  vpmadd52huq %ymm25, %ymm7, %ymm30
  vpaddq %ymm5, %ymm15, %ymm18
  vpmadd52luq %ymm27, %ymm18, %ymm28
  vpmadd52huq %ymm27, %ymm18, %ymm2
  vmovdqu %ymm7, 2624(%r14)
  vmovdqu 128(%rsi), %ymm7
  vmovdqu %ymm6, 2656(%r14)
  vpaddq %ymm7, %ymm23, %ymm6
  vpmadd52luq %ymm25, %ymm6, %ymm8
  vpmadd52huq %ymm25, %ymm6, %ymm3
  vmovdqu64 256(%rdx), %ymm25
  vmovdqu %ymm6, 2688(%r14)
  vpsubq %ymm25, %ymm19, %ymm6
  vpsubq %ymm13, %ymm6, %ymm19
  vmovdqa64 %ymm12, %ymm13
  vpmadd52luq %ymm19, %ymm23, %ymm13
  vmovdqu64 %ymm18, 2720(%r14)
  vmovdqa64 %ymm0, %ymm18
  vpmadd52huq %ymm19, %ymm23, %ymm18
  vmovdqu64 224(%rdx), %ymm23
  vpsubq %ymm23, %ymm31, %ymm26
  vpsubq %ymm11, %ymm26, %ymm11
  vpmadd52luq %ymm11, %ymm5, %ymm13
  vpmadd52huq %ymm11, %ymm5, %ymm18
  vmovdqa64 %ymm14, %ymm31
  vpmadd52luq %ymm19, %ymm5, %ymm31
  vmovdqa64 %ymm1, %ymm16
  vpmadd52huq %ymm19, %ymm5, %ymm16
  vmovdqu 192(%rdx), %ymm5
  vpsubq %ymm5, %ymm17, %ymm10
  vpsubq %ymm27, %ymm10, %ymm27
  vpmadd52luq %ymm27, %ymm9, %ymm13
  vpmadd52huq %ymm27, %ymm9, %ymm18
  vpmadd52luq %ymm11, %ymm9, %ymm31
  vpmadd52huq %ymm11, %ymm9, %ymm16
  vmovdqa64 %ymm28, %ymm17
  vpmadd52luq %ymm19, %ymm9, %ymm17
  vmovdqa64 %ymm2, %ymm5
  vpmadd52huq %ymm19, %ymm9, %ymm5
  vpmadd52luq %ymm27, %ymm24, %ymm31
  vpmadd52huq %ymm27, %ymm24, %ymm16
  vpmadd52luq %ymm11, %ymm24, %ymm17
  vpmadd52huq %ymm11, %ymm24, %ymm5
  vpmadd52luq %ymm27, %ymm15, %ymm17
  vpmadd52huq %ymm27, %ymm15, %ymm5
  vpsubq %ymm13, %ymm8, %ymm8
  vpsubq %ymm18, %ymm3, %ymm3
  vpsubq %ymm31, %ymm29, %ymm11
  vpsubq %ymm16, %ymm30, %ymm19
  vpsubq %ymm17, %ymm20, %ymm20
  vpsubq %ymm5, %ymm21, %ymm21
  vmovdqu64 96(%rsi), %ymm27
  vpaddq %ymm27, %ymm22, %ymm22
  vpaddq %ymm22, %ymm22, %ymm29
  vpmadd52luq %ymm25, %ymm29, %ymm13
  vpmadd52huq %ymm25, %ymm29, %ymm18
  vpaddq %ymm9, %ymm27, %ymm30
  vpmadd52luq %ymm10, %ymm30, %ymm12
  vpmadd52huq %ymm10, %ymm30, %ymm0
  vpmadd52luq %ymm26, %ymm30, %ymm14
  vpmadd52huq %ymm26, %ymm30, %ymm1
  vpmadd52luq %ymm6, %ymm30, %ymm28
  vpmadd52huq %ymm6, %ymm30, %ymm2
  vpaddq %ymm7, %ymm4, %ymm4
  vpaddq %ymm4, %ymm4, %ymm30
  vmovdqu %ymm3, 2752(%r14)
  vmovdqu 320(%rdx), %ymm3
  vmovdqu %ymm8, 2784(%r14)
  vpsubq %ymm3, %ymm23, %ymm8
  vpmadd52luq %ymm8, %ymm30, %ymm13
  vpmadd52huq %ymm8, %ymm30, %ymm18
  vpmadd52luq %ymm25, %ymm30, %ymm31
  vpmadd52huq %ymm25, %ymm30, %ymm16
  vpaddq %ymm24, %ymm7, %ymm7
  vpmadd52luq %ymm10, %ymm7, %ymm14
  vpmadd52huq %ymm10, %ymm7, %ymm1
  vpmadd52luq %ymm26, %ymm7, %ymm28
  vpmadd52huq %ymm26, %ymm7, %ymm2
  vmovdqu 160(%rsi), %ymm7
  vmovdqu64 %ymm22, 2816(%r14)
  vpaddq %ymm7, %ymm7, %ymm22
  vpaddq %ymm22, %ymm9, %ymm9
  vmovdqu64 192(%rdx), %ymm22
  vmovdqu64 %ymm19, 2848(%r14)
  vmovdqu64 288(%rdx), %ymm19
  vmovdqu %ymm11, 2880(%r14)
  vpsubq %ymm19, %ymm22, %ymm11
  vpmadd52luq %ymm11, %ymm9, %ymm13
  vpmadd52huq %ymm11, %ymm9, %ymm18
  vpmadd52luq %ymm8, %ymm9, %ymm31
  vpmadd52huq %ymm8, %ymm9, %ymm16
  vpmadd52luq %ymm25, %ymm9, %ymm17
  vpmadd52huq %ymm25, %ymm9, %ymm5
  vmovdqu %ymm4, 2912(%r14)
  vmovdqu 2720(%r14), %ymm4
  vpmadd52luq %ymm4, %ymm26, %ymm12
  vpmadd52huq %ymm26, %ymm4, %ymm0
  vpmadd52luq %ymm6, %ymm4, %ymm14
  vpmadd52huq %ymm6, %ymm4, %ymm1
  vpaddq 2656(%r14), %ymm24, %ymm4
  vpmadd52luq %ymm11, %ymm4, %ymm31
  vpmadd52huq %ymm11, %ymm4, %ymm16
  vpmadd52luq %ymm8, %ymm4, %ymm17
  vpmadd52huq %ymm8, %ymm4, %ymm5
  vpaddq %ymm15, %ymm7, %ymm7
  vpmadd52luq %ymm10, %ymm7, %ymm28
  vpmadd52huq %ymm10, %ymm7, %ymm2
  vpaddq 2592(%r14), %ymm15, %ymm7
  vpmadd52luq %ymm11, %ymm7, %ymm17
  vpmadd52huq %ymm11, %ymm7, %ymm5
  vmovdqu 2528(%r14), %ymm8
  vpmadd52luq %ymm8, %ymm6, %ymm12
  vpmadd52huq %ymm6, %ymm8, %ymm0
  vpsubq %ymm17, %ymm28, %ymm6
  vpsubq %ymm5, %ymm2, %ymm2
  vmovdqu 2624(%r14), %ymm8
  vpaddq %ymm8, %ymm7, %ymm10
  vpmadd52luq %ymm22, %ymm10, %ymm6
  vpmadd52huq %ymm22, %ymm10, %ymm2
  vmovdqu 2688(%r14), %ymm11
  vpaddq %ymm11, %ymm4, %ymm15
  vpmadd52luq %ymm23, %ymm15, %ymm6
  vpmadd52huq %ymm23, %ymm15, %ymm2
  vpaddq 2496(%r14), %ymm27, %ymm24
  vpaddq %ymm9, %ymm24, %ymm26
  vpmadd52luq %ymm25, %ymm26, %ymm6
  vpmadd52huq %ymm25, %ymm26, %ymm2
  vpaddq %ymm29, %ymm4, %ymm4
  vmovdqa64 %ymm31, %ymm27
  vpmadd52luq %ymm19, %ymm4, %ymm27
  vmovdqa64 %ymm16, %ymm28
  vpmadd52huq %ymm19, %ymm4, %ymm28
  vmovdqu64 2464(%r14), %ymm29
  vmovdqu %ymm6, 2496(%r14)
  vpaddq %ymm29, %ymm29, %ymm6
  vpaddq %ymm6, %ymm9, %ymm6
  vpmadd52luq %ymm3, %ymm6, %ymm27
  vpmadd52huq %ymm3, %ymm6, %ymm28
  vpsllq $5, %ymm2, %ymm2
  vpaddq %ymm2, %ymm27, %ymm2
  vpaddq %ymm8, %ymm29, %ymm8
  vmovdqu 96(%rdx), %ymm9
  vpmadd52luq %ymm9, %ymm8, %ymm20
  vpmadd52huq %ymm9, %ymm8, %ymm21
  vmovdqu64 2432(%r14), %ymm27
  vpaddq %ymm27, %ymm11, %ymm11
  vmovdqu64 128(%rdx), %ymm29
  vpmadd52luq %ymm29, %ymm11, %ymm20
  vpmadd52huq %ymm29, %ymm11, %ymm21
  vmovdqu %ymm2, 2688(%r14)
  vmovdqu 2560(%r14), %ymm2
  vpaddq %ymm2, %ymm24, %ymm24
  vmovdqu %ymm5, 2624(%r14)
  vmovdqu 160(%rdx), %ymm5
  vpmadd52luq %ymm5, %ymm24, %ymm20
  vpmadd52huq %ymm5, %ymm24, %ymm21
  vpsllq $4, %ymm28, %ymm28
  vpaddq %ymm28, %ymm20, %ymm20
  vpsubq %ymm31, %ymm14, %ymm28
  vpsubq %ymm16, %ymm1, %ymm16
  vpmadd52luq %ymm22, %ymm15, %ymm28
  vpmadd52huq %ymm22, %ymm15, %ymm16
  vpmadd52luq %ymm23, %ymm26, %ymm28
  vpmadd52huq %ymm23, %ymm26, %ymm16
  vpaddq %ymm30, %ymm7, %ymm7
  vpmadd52luq %ymm25, %ymm7, %ymm28
  vpmadd52huq %ymm25, %ymm7, %ymm16
  vpsllq $5, %ymm21, %ymm21
  vpaddq %ymm21, %ymm28, %ymm21
  vmovdqa64 %ymm13, %ymm28
  vpmadd52luq %ymm19, %ymm6, %ymm28
  vmovdqa64 %ymm18, %ymm30
  vpmadd52huq %ymm19, %ymm6, %ymm30
  vpaddq 2912(%r14), %ymm27, %ymm6
  vpaddq %ymm6, %ymm6, %ymm27
  vpmadd52luq %ymm3, %ymm27, %ymm28
  vpmadd52huq %ymm3, %ymm27, %ymm30
  vpsllq $5, %ymm16, %ymm16
  vpaddq %ymm16, %ymm28, %ymm16
  vmovdqu64 320(%rax), %ymm27
  vpsubq %ymm14, %ymm27, %ymm14
  vmovdqu64 352(%rax), %ymm27
  vpsubq %ymm1, %ymm27, %ymm1
  vmovdqu64 2880(%r14), %ymm27
  vpsubq %ymm27, %ymm14, %ymm14
  vmovdqu64 2848(%r14), %ymm28
  vpsubq %ymm28, %ymm1, %ymm1
  vpmadd52luq %ymm9, %ymm11, %ymm27
  vpmadd52huq %ymm9, %ymm11, %ymm28
  vpmadd52luq %ymm29, %ymm24, %ymm27
  vpmadd52huq %ymm29, %ymm24, %ymm28
  vpmadd52luq %ymm5, %ymm10, %ymm27
  vpmadd52huq %ymm5, %ymm10, %ymm28
  vpsllq $4, %ymm30, %ymm30
  vpaddq %ymm30, %ymm27, %ymm27
  vpsubq %ymm13, %ymm12, %ymm13
  vpsubq %ymm18, %ymm0, %ymm18
  vpmadd52luq %ymm22, %ymm26, %ymm13
  vpmadd52huq %ymm22, %ymm26, %ymm18
  vpmadd52luq %ymm23, %ymm7, %ymm13
  vpmadd52huq %ymm23, %ymm7, %ymm18
  vpmadd52luq %ymm25, %ymm4, %ymm13
  vpmadd52huq %ymm25, %ymm4, %ymm18
  vpsllq $5, %ymm28, %ymm22
  vpaddq %ymm22, %ymm13, %ymm13
  vmovdqu64 0(%rdx), %ymm22
  vpmadd52luq %ymm22, %ymm6, %ymm14
  vpmadd52huq %ymm22, %ymm6, %ymm1
  vpaddq 2816(%r14), %ymm2, %ymm2
  vmovdqu 32(%rdx), %ymm6
  vpmadd52luq %ymm6, %ymm2, %ymm14
  vpmadd52huq %ymm6, %ymm2, %ymm1
  vmovdqu64 64(%rdx), %ymm23
  vpmadd52luq %ymm23, %ymm8, %ymm14
  vpmadd52huq %ymm23, %ymm8, %ymm1
  vpsllq $4, %ymm18, %ymm18
  vpaddq %ymm18, %ymm14, %ymm14
  vmovdqu64 256(%rax), %ymm18
  vpsubq %ymm12, %ymm18, %ymm12
  vmovdqu64 288(%rax), %ymm18
  vpsubq %ymm0, %ymm18, %ymm0
  vmovdqu64 2784(%r14), %ymm18
  vpsubq %ymm18, %ymm12, %ymm12
  vmovdqu64 2752(%r14), %ymm25
  vpsubq %ymm25, %ymm0, %ymm0
  vpmadd52luq %ymm9, %ymm24, %ymm18
  vpmadd52huq %ymm9, %ymm24, %ymm25
  vpmadd52luq %ymm29, %ymm10, %ymm18
  vpmadd52huq %ymm29, %ymm10, %ymm25
  vpmadd52luq %ymm5, %ymm15, %ymm18
  vpmadd52huq %ymm5, %ymm15, %ymm25
  vpsllq $5, %ymm1, %ymm1
  vpaddq %ymm1, %ymm18, %ymm1
  vpmadd52luq %ymm19, %ymm7, %ymm17
  vmovdqu 2624(%r14), %ymm5
  vpmadd52huq %ymm19, %ymm7, %ymm5
  vpmadd52luq %ymm3, %ymm4, %ymm17
  vpmadd52huq %ymm3, %ymm4, %ymm5
  vpsllq $5, %ymm25, %ymm3
  vpaddq %ymm3, %ymm17, %ymm3
  vpmadd52luq %ymm22, %ymm2, %ymm12
  vpmadd52huq %ymm22, %ymm2, %ymm0
  vpmadd52luq %ymm6, %ymm8, %ymm12
  vpmadd52huq %ymm6, %ymm8, %ymm0
  vpmadd52luq %ymm23, %ymm11, %ymm12
  vpmadd52huq %ymm23, %ymm11, %ymm0
  vpsllq $4, %ymm5, %ymm2
  vpaddq %ymm2, %ymm12, %ymm2
  vpsllq $5, %ymm0, %ymm0
  vpaddq 2496(%r14), %ymm0, %ymm0
  vpaddq %ymm16, %ymm16, %ymm4
  vpsubq 0(%rcx), %ymm4, %ymm4
  vmovdqu 2688(%r14), %ymm5
  vpaddq %ymm5, %ymm5, %ymm5
  vpsubq 32(%rcx), %ymm5, %ymm5
  vpaddq %ymm3, %ymm3, %ymm3
  vpsubq 64(%rcx), %ymm3, %ymm3
  vpaddq %ymm13, %ymm13, %ymm6
  vpsubq 96(%rcx), %ymm6, %ymm6
  vpaddq %ymm21, %ymm21, %ymm7
  vpsubq 128(%rcx), %ymm7, %ymm7
  vpaddq %ymm0, %ymm0, %ymm0
  vpsubq 160(%rcx), %ymm0, %ymm0
  vpaddq %ymm1, %ymm1, %ymm1
  vpsubq 192(%rcx), %ymm1, %ymm1
  vpaddq %ymm27, %ymm27, %ymm8
  vpsubq 224(%rcx), %ymm8, %ymm8
  vpaddq %ymm20, %ymm20, %ymm9
  vpsubq 256(%rcx), %ymm9, %ymm9
  vpaddq %ymm2, %ymm2, %ymm2
  vpsubq 288(%rcx), %ymm2, %ymm2
  vpaddq %ymm14, %ymm14, %ymm10
  vpsubq 320(%rcx), %ymm10, %ymm10
  vpsrlq $48, %ymm5, %ymm11
  vpsrlq $47, %ymm9, %ymm12
  vpbroadcastq Lu_constants+384(%rip), %ymm13
  vpternlogq $234, 384(%rax), %ymm13, %ymm9
  vpaddq %ymm11, %ymm9, %ymm9
  vpsrlq $47, %ymm7, %ymm11
  vpternlogq $234, 416(%rax), %ymm13, %ymm7
  vpaddq %ymm12, %ymm7, %ymm7
  vpsrlq $48, %ymm4, %ymm12
  vpbroadcastq Lu_constants+288(%rip), %ymm14
  vpternlogq $234, 448(%rax), %ymm14, %ymm4
  vpaddq %ymm11, %ymm4, %ymm4
  vpsrlq $47, %ymm8, %ymm11
  vpternlogq $234, 480(%rax), %ymm13, %ymm8
  vpaddq %ymm12, %ymm8, %ymm8
  vpsrlq $48, %ymm6, %ymm12
  vpternlogq $234, 512(%rax), %ymm14, %ymm6
  vpaddq %ymm11, %ymm6, %ymm6
  vpsrlq $47, %ymm10, %ymm11
  vpternlogq $234, 544(%rax), %ymm13, %ymm10
  vpaddq %ymm12, %ymm10, %ymm10
  vpsrlq $47, %ymm1, %ymm12
  vpternlogq $234, 576(%rax), %ymm13, %ymm1
  vpaddq %ymm11, %ymm1, %ymm1
  vpsrlq $48, %ymm3, %ymm11
  vpternlogq $234, 608(%rax), %ymm14, %ymm3
  vpaddq %ymm12, %ymm3, %ymm3
  vpsrlq $47, %ymm2, %ymm12
  vpternlogq $234, 640(%rax), %ymm13, %ymm2
  vpaddq %ymm11, %ymm2, %ymm2
  vpsrlq $47, %ymm0, %ymm11
  vpternlogq $234, 672(%rax), %ymm13, %ymm0
  vpaddq %ymm12, %ymm0, %ymm0
  vpternlogq $234, 704(%rax), %ymm14, %ymm5
  vpaddq %ymm11, %ymm5, %ymm5
  vmovdqu64 %ymm9, 256(%rdi)
  vmovdqu64 %ymm7, 128(%rdi)
  vmovdqu64 %ymm4, 0(%rdi)
  vmovdqu64 %ymm8, 224(%rdi)
  vmovdqu64 %ymm6, 96(%rdi)
  vmovdqu64 %ymm10, 320(%rdi)
  vmovdqu64 %ymm1, 192(%rdi)
  vmovdqu64 %ymm3, 64(%rdi)
  vmovdqu64 %ymm2, 288(%rdi)
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu64 %ymm5, 32(%rdi)
  testl %ebp, %ebp
  je Lu_ifma521lanes43_free0
  lfence
Lu_ifma521lanes43_free0:
  ret
  .p2align 4
Lu_ifma521lanes44:
  movl $0xee, %eax
  kmovw %eax, %k1
  vmovdqu 256(%rsi), %ymm0
  vpblendmq 256(%rdx), %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 256(%rdi)
  vmovdqu 128(%rsi), %ymm0
  vpblendmq 128(%rdx), %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 128(%rdi)
  vmovdqu 0(%rsi), %ymm0
  vpblendmq 0(%rdx), %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 0(%rdi)
  vmovdqu 224(%rsi), %ymm0
  vpblendmq 224(%rdx), %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 224(%rdi)
  vmovdqu 96(%rsi), %ymm0
  vpblendmq 96(%rdx), %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 96(%rdi)
  vmovdqu 320(%rsi), %ymm0
  vpblendmq 320(%rdx), %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 320(%rdi)
  vmovdqu 192(%rsi), %ymm0
  vpblendmq 192(%rdx), %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 192(%rdi)
  vmovdqu 64(%rsi), %ymm0
  vpblendmq 64(%rdx), %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 64(%rdi)
  vmovdqu 288(%rsi), %ymm0
  vpblendmq 288(%rdx), %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 288(%rdi)
  vmovdqu 160(%rsi), %ymm0
  vpblendmq 160(%rdx), %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu 32(%rsi), %ymm0
  vpblendmq 32(%rdx), %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 32(%rdi)
  ret
  .p2align 4
Lu_ifma521lanes45:
  vmovdqu 256(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vmovdqu64 %ymm1, 256(%rdi)
  vpaddq Lu_constants+584(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rbx)
  vmovdqu 128(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpbroadcastq Lu_constants+400(%rip), %ymm1
  vpaddq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rbx)
  vmovdqu 0(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm2
  vmovdqu64 %ymm2, 0(%rdi)
  vpaddq Lu_constants+592(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rbx)
  vmovdqu 224(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm2
  vmovdqu64 %ymm2, 224(%rdi)
  vpaddq Lu_constants+600(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rbx)
  vmovdqu 96(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm2
  vmovdqu64 %ymm2, 96(%rdi)
  vpaddq Lu_constants+608(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rbx)
  vmovdqu 320(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm2
  vmovdqu64 %ymm2, 320(%rdi)
  vpaddq Lu_constants+432(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 320(%rbx)
  vmovdqu 192(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm2
  vmovdqu64 %ymm2, 192(%rdi)
  vpaddq %ymm0, %ymm1, %ymm0
  vmovdqu64 %ymm0, 192(%rbx)
  vmovdqu 64(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vmovdqu64 %ymm1, 64(%rdi)
  vpaddq Lu_constants+328(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rbx)
  vmovdqu 288(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vmovdqu64 %ymm1, 288(%rdi)
  vpaddq Lu_constants+440(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rbx)
  vmovdqu 160(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vmovdqu64 %ymm1, 160(%rdi)
  vpaddq Lu_constants+384(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rbx)
  vmovdqu 32(%rsi), %ymm0
  vpaddq %ymm0, %ymm0, %ymm1
  vmovdqu64 %ymm1, 32(%rdi)
  vpaddq Lu_constants+616(%rip){1to4}, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rbx)
  nop
  ret
  .p2align 4
Lu_ifma521lanes46:
  vpermq $0, 256(%rsi), %ymm0
  vmovdqu 256(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu64 %ymm2, 256(%rdi)
  vpbroadcastq Lu_constants+464(%rip), %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rbx)
  vpermq $0, 128(%rsi), %ymm0
  vmovdqu 128(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm3
  vmovdqu64 %ymm3, 128(%rdi)
  vpaddq %ymm0, %ymm2, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rbx)
  vpermq $0, 0(%rsi), %ymm0
  vmovdqu 0(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm3
  vmovdqu64 %ymm3, 0(%rdi)
  vpbroadcastq Lu_constants+312(%rip), %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rbx)
  vpermq $0, 224(%rsi), %ymm0
  vmovdqu 224(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm4
  vmovdqu64 %ymm4, 224(%rdi)
  vpaddq %ymm0, %ymm2, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rbx)
  vpermq $0, 96(%rsi), %ymm0
  vmovdqu 96(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm4
  vmovdqu64 %ymm4, 96(%rdi)
  vpaddq %ymm0, %ymm3, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rbx)
  vpermq $0, 320(%rsi), %ymm0
  vmovdqu 320(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm4
  vmovdqu64 %ymm4, 320(%rdi)
  vpaddq %ymm0, %ymm2, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 320(%rbx)
  vpermq $0, 192(%rsi), %ymm0
  vmovdqu 192(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm4
  vmovdqu64 %ymm4, 192(%rdi)
  vpaddq %ymm0, %ymm2, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rbx)
  vpermq $0, 64(%rsi), %ymm0
  vmovdqu 64(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm4
  vmovdqu64 %ymm4, 64(%rdi)
  vpaddq %ymm0, %ymm3, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rbx)
  vpermq $0, 288(%rsi), %ymm0
  vmovdqu 288(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm4
  vmovdqu64 %ymm4, 288(%rdi)
  vpaddq %ymm0, %ymm2, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rbx)
  vpermq $0, 160(%rsi), %ymm0
  vmovdqu 160(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm4
  vmovdqu64 %ymm4, 160(%rdi)
  vpaddq %ymm0, %ymm2, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rbx)
  vpermq $0, 32(%rsi), %ymm0
  vmovdqu 32(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu64 %ymm2, 32(%rdi)
  vpaddq %ymm0, %ymm3, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rbx)
  nop
  ret
  .p2align 4
Lu_ifma521lanes47:
  vmovdqu 256(%rdx), %ymm0
  vpermq $0, %ymm0, %ymm1
  vmovdqu 256(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 256(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 256(%rbx)
  vmovdqu 128(%rdx), %ymm0
  vpermq $0, %ymm0, %ymm1
  vmovdqu 128(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 128(%rbx)
  vmovdqu 0(%rdx), %ymm0
  vpermq $0, %ymm0, %ymm1
  vmovdqu 0(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 0(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 0(%rbx)
  vmovdqu 224(%rdx), %ymm0
  vpermq $0, %ymm0, %ymm1
  vmovdqu 224(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 224(%rbx)
  vmovdqu 96(%rdx), %ymm0
  vpermq $0, %ymm0, %ymm1
  vmovdqu 96(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 96(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 96(%rbx)
  vmovdqu 320(%rdx), %ymm0
  vpermq $0, %ymm0, %ymm1
  vmovdqu 320(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 320(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 320(%rbx)
  vmovdqu 192(%rdx), %ymm0
  vpermq $0, %ymm0, %ymm1
  vmovdqu 192(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 192(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 192(%rbx)
  vmovdqu 64(%rdx), %ymm0
  vpermq $0, %ymm0, %ymm1
  vmovdqu 64(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 64(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 64(%rbx)
  vmovdqu 288(%rdx), %ymm0
  vpermq $0, %ymm0, %ymm1
  vmovdqu 288(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 288(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 288(%rbx)
  vmovdqu 160(%rdx), %ymm0
  vpermq $0, %ymm0, %ymm1
  vmovdqu 160(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 160(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 160(%rbx)
  vmovdqu 32(%rdx), %ymm0
  vpermq $0, %ymm0, %ymm1
  vmovdqu 32(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 32(%rdi)
  vpermq $85, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 32(%rbx)
  ret
  .p2align 4
Lu_ifma521lanes48:
  vpbroadcastq Lu_constants+464(%rip), %ymm0
  vpaddq 256(%rsi), %ymm0, %ymm1
  vpermq $85, 256(%rdx), %ymm2
  vpsubq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 256(%rdi)
  vpaddq 128(%rsi), %ymm0, %ymm1
  vpermq $85, 128(%rdx), %ymm2
  vpsubq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpbroadcastq Lu_constants+312(%rip), %ymm1
  vpaddq 0(%rsi), %ymm1, %ymm2
  vpermq $85, 0(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 0(%rdi)
  vpaddq 224(%rsi), %ymm0, %ymm2
  vpermq $85, 224(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 224(%rdi)
  vpaddq 96(%rsi), %ymm1, %ymm2
  vpermq $85, 96(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 96(%rdi)
  vpaddq 320(%rsi), %ymm0, %ymm2
  vpermq $85, 320(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 320(%rdi)
  vpaddq 192(%rsi), %ymm0, %ymm2
  vpermq $85, 192(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 192(%rdi)
  vpaddq 64(%rsi), %ymm1, %ymm2
  vpermq $85, 64(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 64(%rdi)
  vpaddq 288(%rsi), %ymm0, %ymm2
  vpermq $85, 288(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 288(%rdi)
  vpaddq 160(%rsi), %ymm0, %ymm0
  vpermq $85, 160(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpaddq 32(%rsi), %ymm1, %ymm0
  vpermq $85, 32(%rdx), %ymm1
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  ret
  .p2align 4
Lu_ifma521lanes49:
  movl $0x44, %eax
  kmovw %eax, %k1
  vpbroadcastq Lu_constants+464(%rip), %ymm0
  vpbroadcastq 256(%rsi), %ymm1
  vpsubq %ymm1, %ymm0, %ymm2
  vpblendmq %ymm1, %ymm2, %ymm1{%k1}
  vmovdqu64 %ymm1, 256(%rdi)
  vpbroadcastq 128(%rsi), %ymm1
  vpsubq %ymm1, %ymm0, %ymm2
  vpblendmq %ymm1, %ymm2, %ymm1{%k1}
  vmovdqu64 %ymm1, 128(%rdi)
  vpbroadcastq Lu_constants+312(%rip), %ymm1
  vpbroadcastq 0(%rsi), %ymm2
  vpsubq %ymm2, %ymm1, %ymm3
  vpblendmq %ymm2, %ymm3, %ymm2{%k1}
  vmovdqu64 %ymm2, 0(%rdi)
  vpbroadcastq 224(%rsi), %ymm2
  vpsubq %ymm2, %ymm0, %ymm3
  vpblendmq %ymm2, %ymm3, %ymm2{%k1}
  vmovdqu64 %ymm2, 224(%rdi)
  vpbroadcastq 96(%rsi), %ymm2
  vpsubq %ymm2, %ymm1, %ymm3
  vpblendmq %ymm2, %ymm3, %ymm2{%k1}
  vmovdqu64 %ymm2, 96(%rdi)
  vpbroadcastq 320(%rsi), %ymm2
  vpsubq %ymm2, %ymm0, %ymm3
  vpblendmq %ymm2, %ymm3, %ymm2{%k1}
  vmovdqu64 %ymm2, 320(%rdi)
  vpbroadcastq 192(%rsi), %ymm2
  vpsubq %ymm2, %ymm0, %ymm3
  vpblendmq %ymm2, %ymm3, %ymm2{%k1}
  vmovdqu64 %ymm2, 192(%rdi)
  vpbroadcastq 64(%rsi), %ymm2
  vpsubq %ymm2, %ymm1, %ymm3
  vpblendmq %ymm2, %ymm3, %ymm2{%k1}
  vmovdqu64 %ymm2, 64(%rdi)
  vpbroadcastq 288(%rsi), %ymm2
  vpsubq %ymm2, %ymm0, %ymm3
  vpblendmq %ymm2, %ymm3, %ymm2{%k1}
  vmovdqu64 %ymm2, 288(%rdi)
  vpbroadcastq 160(%rsi), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vpblendmq %ymm2, %ymm0, %ymm0{%k1}
  vmovdqu64 %ymm0, 160(%rdi)
  vpbroadcastq 32(%rsi), %ymm0
  vpsubq %ymm0, %ymm1, %ymm1
  vpblendmq %ymm0, %ymm1, %ymm0{%k1}
  vmovdqu64 %ymm0, 32(%rdi)
  nop
  nop
  ret
  .p2align 4
Lu_ifma521lanes50:
  vpermq $170, 256(%rsi), %ymm0
  vmovdqu 256(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu64 %ymm2, 256(%rdi)
  vpbroadcastq Lu_constants+464(%rip), %ymm2
  vpaddq %ymm2, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 256(%rbx)
  vpermq $170, 128(%rsi), %ymm0
  vmovdqu 128(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm3
  vmovdqu64 %ymm3, 128(%rdi)
  vpaddq %ymm0, %ymm2, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 128(%rbx)
  vpermq $170, 0(%rsi), %ymm0
  vmovdqu 0(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm3
  vmovdqu64 %ymm3, 0(%rdi)
  vpbroadcastq Lu_constants+312(%rip), %ymm3
  vpaddq %ymm3, %ymm0, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 0(%rbx)
  vpermq $170, 224(%rsi), %ymm0
  vmovdqu 224(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm4
  vmovdqu64 %ymm4, 224(%rdi)
  vpaddq %ymm0, %ymm2, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 224(%rbx)
  vpermq $170, 96(%rsi), %ymm0
  vmovdqu 96(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm4
  vmovdqu64 %ymm4, 96(%rdi)
  vpaddq %ymm0, %ymm3, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 96(%rbx)
  vpermq $170, 320(%rsi), %ymm0
  vmovdqu 320(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm4
  vmovdqu64 %ymm4, 320(%rdi)
  vpaddq %ymm0, %ymm2, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 320(%rbx)
  vpermq $170, 192(%rsi), %ymm0
  vmovdqu 192(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm4
  vmovdqu64 %ymm4, 192(%rdi)
  vpaddq %ymm0, %ymm2, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 192(%rbx)
  vpermq $170, 64(%rsi), %ymm0
  vmovdqu 64(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm4
  vmovdqu64 %ymm4, 64(%rdi)
  vpaddq %ymm0, %ymm3, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 64(%rbx)
  vpermq $170, 288(%rsi), %ymm0
  vmovdqu 288(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm4
  vmovdqu64 %ymm4, 288(%rdi)
  vpaddq %ymm0, %ymm2, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 288(%rbx)
  vpermq $170, 160(%rsi), %ymm0
  vmovdqu 160(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm4
  vmovdqu64 %ymm4, 160(%rdi)
  vpaddq %ymm0, %ymm2, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rbx)
  vpermq $170, 32(%rsi), %ymm0
  vmovdqu 32(%rdx), %ymm1
  vpaddq %ymm1, %ymm0, %ymm2
  vmovdqu64 %ymm2, 32(%rdi)
  vpaddq %ymm0, %ymm3, %ymm0
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rbx)
  ret
  .p2align 4
Lu_ifma521lanes51:
  vmovdqu 256(%rdx), %ymm0
  vpermq $170, %ymm0, %ymm1
  vmovdqu 256(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 256(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 256(%rbx)
  vmovdqu 128(%rdx), %ymm0
  vpermq $170, %ymm0, %ymm1
  vmovdqu 128(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 128(%rbx)
  vmovdqu 0(%rdx), %ymm0
  vpermq $170, %ymm0, %ymm1
  vmovdqu 0(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 0(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 0(%rbx)
  vmovdqu 224(%rdx), %ymm0
  vpermq $170, %ymm0, %ymm1
  vmovdqu 224(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 224(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 224(%rbx)
  vmovdqu 96(%rdx), %ymm0
  vpermq $170, %ymm0, %ymm1
  vmovdqu 96(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 96(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 96(%rbx)
  vmovdqu 320(%rdx), %ymm0
  vpermq $170, %ymm0, %ymm1
  vmovdqu 320(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 320(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 320(%rbx)
  vmovdqu 192(%rdx), %ymm0
  vpermq $170, %ymm0, %ymm1
  vmovdqu 192(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 192(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 192(%rbx)
  vmovdqu 64(%rdx), %ymm0
  vpermq $170, %ymm0, %ymm1
  vmovdqu 64(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 64(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 64(%rbx)
  vmovdqu 288(%rdx), %ymm0
  vpermq $170, %ymm0, %ymm1
  vmovdqu 288(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 288(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 288(%rbx)
  vmovdqu 160(%rdx), %ymm0
  vpermq $170, %ymm0, %ymm1
  vmovdqu 160(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 160(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 160(%rbx)
  vmovdqu 32(%rdx), %ymm0
  vpermq $170, %ymm0, %ymm1
  vmovdqu 32(%rsi), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 32(%rdi)
  vpermq $255, %ymm0, %ymm0
  vpaddq %ymm0, %ymm2, %ymm0
  vmovdqu64 %ymm0, 32(%rbx)
  nop
  nop
  ret
  .p2align 4
Lu_ifma521lanes52:
  vpbroadcastq Lu_constants+464(%rip), %ymm0
  vpaddq 256(%rsi), %ymm0, %ymm1
  vpermq $255, 256(%rdx), %ymm2
  vpsubq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 256(%rdi)
  vpaddq 128(%rsi), %ymm0, %ymm1
  vpermq $255, 128(%rdx), %ymm2
  vpsubq %ymm2, %ymm1, %ymm1
  vmovdqu64 %ymm1, 128(%rdi)
  vpbroadcastq Lu_constants+312(%rip), %ymm1
  vpaddq 0(%rsi), %ymm1, %ymm2
  vpermq $255, 0(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 0(%rdi)
  vpaddq 224(%rsi), %ymm0, %ymm2
  vpermq $255, 224(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 224(%rdi)
  vpaddq 96(%rsi), %ymm1, %ymm2
  vpermq $255, 96(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 96(%rdi)
  vpaddq 320(%rsi), %ymm0, %ymm2
  vpermq $255, 320(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 320(%rdi)
  vpaddq 192(%rsi), %ymm0, %ymm2
  vpermq $255, 192(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 192(%rdi)
  vpaddq 64(%rsi), %ymm1, %ymm2
  vpermq $255, 64(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 64(%rdi)
  vpaddq 288(%rsi), %ymm0, %ymm2
  vpermq $255, 288(%rdx), %ymm3
  vpsubq %ymm3, %ymm2, %ymm2
  vmovdqu64 %ymm2, 288(%rdi)
  vpaddq 160(%rsi), %ymm0, %ymm0
  vpermq $255, 160(%rdx), %ymm2
  vpsubq %ymm2, %ymm0, %ymm0
  vmovdqu64 %ymm0, 160(%rdi)
  vpaddq 32(%rsi), %ymm1, %ymm0
  vpermq $255, 32(%rdx), %ymm1
  vpsubq %ymm1, %ymm0, %ymm0
  vmovdqu64 %ymm0, 32(%rdi)
  nop
  ret
  .p2align 4
Lu_ifma521lanes53:
  vmovdqu 0(%rdx), %ymm14
  vptestnmq Lu_wide+47488(%rip), %ymm14, %k2
  vptestmq Lu_wide+47488(%rip), %ymm14, %k3
  vmovdqu 32(%rdx), %ymm15
  vptestnmq Lu_wide+47488(%rip), %ymm15, %k5
  vptestmq Lu_wide+47488(%rip), %ymm15, %k6
  vmovdqu 256(%rsi), %ymm0
  vmovdqu 608(%rsi), %ymm1
  vmovdqa64 %ymm14, %ymm2
  vpermi2q %ymm1, %ymm0, %ymm2{%k2}
  vmovdqu 960(%rsi), %ymm0
  vmovdqu 1312(%rsi), %ymm1
  vpermi2q %ymm1, %ymm0, %ymm2{%k3}
  vmovdqu 3072(%rsi), %ymm0
  vmovdqu 3424(%rsi), %ymm1
  vmovdqa64 %ymm15, %ymm3
  vpermi2q %ymm1, %ymm0, %ymm3{%k5}
  vmovdqu 3776(%rsi), %ymm0
  vmovdqu 4128(%rsi), %ymm1
  vpermi2q %ymm1, %ymm0, %ymm3{%k6}
  vpaddq 0(%rax), %ymm3, %ymm0
  vpsubq %ymm2, %ymm0, %ymm0
  vpaddq %ymm3, %ymm2, %ymm1
  vmovdqu 128(%rsi), %ymm2
  vmovdqu 480(%rsi), %ymm3
  vmovdqa64 %ymm14, %ymm4
  vpermi2q %ymm3, %ymm2, %ymm4{%k2}
  vmovdqu 832(%rsi), %ymm2
  vmovdqu 1184(%rsi), %ymm3
  vpermi2q %ymm3, %ymm2, %ymm4{%k3}
  vmovdqu 2944(%rsi), %ymm2
  vmovdqu 3296(%rsi), %ymm3
  vmovdqa64 %ymm15, %ymm5
  vpermi2q %ymm3, %ymm2, %ymm5{%k5}
  vmovdqu 3648(%rsi), %ymm2
  vmovdqu 4000(%rsi), %ymm3
  vpermi2q %ymm3, %ymm2, %ymm5{%k6}
  vpaddq 32(%rax), %ymm5, %ymm2
  vpsubq %ymm4, %ymm2, %ymm2
  vpaddq %ymm5, %ymm4, %ymm3
  vmovdqu 0(%rsi), %ymm4
  vmovdqu 352(%rsi), %ymm5
  vmovdqa64 %ymm14, %ymm6
  vpermi2q %ymm5, %ymm4, %ymm6{%k2}
  vmovdqu 704(%rsi), %ymm4
  vmovdqu 1056(%rsi), %ymm5
  vpermi2q %ymm5, %ymm4, %ymm6{%k3}
  vmovdqu 2816(%rsi), %ymm4
  vmovdqu 3168(%rsi), %ymm5
  vmovdqa64 %ymm15, %ymm7
  vpermi2q %ymm5, %ymm4, %ymm7{%k5}
  vmovdqu 3520(%rsi), %ymm4
  vmovdqu 3872(%rsi), %ymm5
  vpermi2q %ymm5, %ymm4, %ymm7{%k6}
  vpaddq 64(%rax), %ymm7, %ymm4
  vpsubq %ymm6, %ymm4, %ymm4
  vpaddq %ymm7, %ymm6, %ymm5
  vmovdqu 224(%rsi), %ymm6
  vmovdqu 576(%rsi), %ymm7
  vmovdqa64 %ymm14, %ymm8
  vpermi2q %ymm7, %ymm6, %ymm8{%k2}
  vmovdqu 928(%rsi), %ymm6
  vmovdqu 1280(%rsi), %ymm7
  vpermi2q %ymm7, %ymm6, %ymm8{%k3}
  vmovdqu 3040(%rsi), %ymm6
  vmovdqu 3392(%rsi), %ymm7
  vmovdqa64 %ymm15, %ymm9
  vpermi2q %ymm7, %ymm6, %ymm9{%k5}
  vmovdqu 3744(%rsi), %ymm6
  vmovdqu 4096(%rsi), %ymm7
  vpermi2q %ymm7, %ymm6, %ymm9{%k6}
  vpaddq 96(%rax), %ymm9, %ymm6
  vpsubq %ymm8, %ymm6, %ymm6
  vpaddq %ymm9, %ymm8, %ymm7
  vmovdqu 96(%rsi), %ymm8
  vmovdqu 448(%rsi), %ymm9
  vmovdqa64 %ymm14, %ymm10
  vpermi2q %ymm9, %ymm8, %ymm10{%k2}
  vmovdqu 800(%rsi), %ymm8
  vmovdqu 1152(%rsi), %ymm9
  vpermi2q %ymm9, %ymm8, %ymm10{%k3}
  vmovdqu 2912(%rsi), %ymm8
  vmovdqu 3264(%rsi), %ymm9
  vmovdqa64 %ymm15, %ymm11
  vpermi2q %ymm9, %ymm8, %ymm11{%k5}
  vmovdqu 3616(%rsi), %ymm8
  vmovdqu 3968(%rsi), %ymm9
  vpermi2q %ymm9, %ymm8, %ymm11{%k6}
  vpaddq 128(%rax), %ymm11, %ymm8
  vpsubq %ymm10, %ymm8, %ymm8
  vpaddq %ymm11, %ymm10, %ymm9
  vmovdqu 320(%rsi), %ymm10
  vmovdqu 672(%rsi), %ymm11
  vmovdqa64 %ymm14, %ymm12
  vpermi2q %ymm11, %ymm10, %ymm12{%k2}
  vmovdqu 1024(%rsi), %ymm10
  vmovdqu 1376(%rsi), %ymm11
  vpermi2q %ymm11, %ymm10, %ymm12{%k3}
  vmovdqu 3136(%rsi), %ymm10
  vmovdqu 3488(%rsi), %ymm11
  vmovdqa64 %ymm15, %ymm13
  vpermi2q %ymm11, %ymm10, %ymm13{%k5}
  vmovdqu 3840(%rsi), %ymm10
  vmovdqu 4192(%rsi), %ymm11
  vpermi2q %ymm11, %ymm10, %ymm13{%k6}
  vpaddq 160(%rax), %ymm13, %ymm10
  vpsubq %ymm12, %ymm10, %ymm10
  vpaddq %ymm13, %ymm12, %ymm11
  vmovdqu 192(%rsi), %ymm12
  vmovdqu 544(%rsi), %ymm13
  vmovdqa64 %ymm14, %ymm16
  vpermi2q %ymm13, %ymm12, %ymm16{%k2}
  vmovdqu 896(%rsi), %ymm12
  vmovdqu 1248(%rsi), %ymm13
  vpermi2q %ymm13, %ymm12, %ymm16{%k3}
  vmovdqu 3008(%rsi), %ymm12
  vmovdqu 3360(%rsi), %ymm13
  vmovdqa64 %ymm15, %ymm17
  vpermi2q %ymm13, %ymm12, %ymm17{%k5}
  vmovdqu 3712(%rsi), %ymm12
  vmovdqu 4064(%rsi), %ymm13
  vpermi2q %ymm13, %ymm12, %ymm17{%k6}
  vpaddq 192(%rax), %ymm17, %ymm12
  vpsubq %ymm16, %ymm12, %ymm12
  vpaddq %ymm17, %ymm16, %ymm13
  vmovdqu64 64(%rsi), %ymm16
  vmovdqu64 416(%rsi), %ymm17
  vmovdqa64 %ymm14, %ymm18
  vpermi2q %ymm17, %ymm16, %ymm18{%k2}
  vmovdqu64 768(%rsi), %ymm16
  vmovdqu64 1120(%rsi), %ymm17
  vpermi2q %ymm17, %ymm16, %ymm18{%k3}
  vmovdqu64 2880(%rsi), %ymm16
  vmovdqu64 3232(%rsi), %ymm17
  vmovdqa64 %ymm15, %ymm19
  vpermi2q %ymm17, %ymm16, %ymm19{%k5}
  vmovdqu64 3584(%rsi), %ymm16
  vmovdqu64 3936(%rsi), %ymm17
  vpermi2q %ymm17, %ymm16, %ymm19{%k6}
  vpaddq 224(%rax), %ymm19, %ymm16
  vpsubq %ymm18, %ymm16, %ymm16
  vpaddq %ymm19, %ymm18, %ymm17
  vmovdqu64 288(%rsi), %ymm18
  vmovdqu64 640(%rsi), %ymm19
  vmovdqa64 %ymm14, %ymm20
  vpermi2q %ymm19, %ymm18, %ymm20{%k2}
  vmovdqu64 992(%rsi), %ymm18
  vmovdqu64 1344(%rsi), %ymm19
  vpermi2q %ymm19, %ymm18, %ymm20{%k3}
  vmovdqu64 3104(%rsi), %ymm18
  vmovdqu64 3456(%rsi), %ymm19
  vmovdqa64 %ymm15, %ymm21
  vpermi2q %ymm19, %ymm18, %ymm21{%k5}
  vmovdqu64 3808(%rsi), %ymm18
  vmovdqu64 4160(%rsi), %ymm19
  vpermi2q %ymm19, %ymm18, %ymm21{%k6}
  vpaddq 256(%rax), %ymm21, %ymm18
  vpsubq %ymm20, %ymm18, %ymm18
  vpaddq %ymm21, %ymm20, %ymm19
  vmovdqu64 160(%rsi), %ymm20
  vmovdqu64 512(%rsi), %ymm21
  vmovdqa64 %ymm14, %ymm22
  vpermi2q %ymm21, %ymm20, %ymm22{%k2}
  vmovdqu64 864(%rsi), %ymm20
  vmovdqu64 1216(%rsi), %ymm21
  vpermi2q %ymm21, %ymm20, %ymm22{%k3}
  vmovdqu64 2976(%rsi), %ymm20
  vmovdqu64 3328(%rsi), %ymm21
  vmovdqa64 %ymm15, %ymm23
  vpermi2q %ymm21, %ymm20, %ymm23{%k5}
  vmovdqu64 3680(%rsi), %ymm20
  vmovdqu64 4032(%rsi), %ymm21
  vpermi2q %ymm21, %ymm20, %ymm23{%k6}
  vpaddq 288(%rax), %ymm23, %ymm20
  vpsubq %ymm22, %ymm20, %ymm20
  vpaddq %ymm23, %ymm22, %ymm21
  vmovdqu64 32(%rsi), %ymm22
  vmovdqu64 384(%rsi), %ymm23
  vpermi2q %ymm23, %ymm22, %ymm14{%k2}
  vmovdqu64 736(%rsi), %ymm22
  vmovdqu64 1088(%rsi), %ymm23
  vpermi2q %ymm23, %ymm22, %ymm14{%k3}
  vmovdqu64 2848(%rsi), %ymm22
  vmovdqu64 3200(%rsi), %ymm23
  vpermi2q %ymm23, %ymm22, %ymm15{%k5}
  vmovdqu64 3552(%rsi), %ymm22
  vmovdqu64 3904(%rsi), %ymm23
  vpermi2q %ymm23, %ymm22, %ymm15{%k6}
  vpaddq 320(%rax), %ymm15, %ymm22
  vpsubq %ymm14, %ymm22, %ymm22
  vpaddq %ymm15, %ymm14, %ymm14
  vmovdqu64 %ymm0, 256(%rdi)
  vmovdqu64 %ymm2, 128(%rdi)
  vmovdqu64 %ymm4, 0(%rdi)
  vmovdqu64 %ymm6, 224(%rdi)
  vmovdqu64 %ymm8, 96(%rdi)
  vmovdqu64 %ymm10, 320(%rdi)
  vmovdqu64 %ymm12, 192(%rdi)
  vmovdqu64 %ymm16, 64(%rdi)
  vmovdqu64 %ymm18, 288(%rdi)
  vmovdqu64 %ymm20, 160(%rdi)
  vmovdqu64 %ymm22, 32(%rdi)
  vmovdqu64 %ymm1, 256(%rbx)
  vmovdqu64 %ymm3, 128(%rbx)
  vmovdqu64 %ymm5, 0(%rbx)
  vmovdqu64 %ymm7, 224(%rbx)
  vmovdqu64 %ymm9, 96(%rbx)
  vmovdqu64 %ymm11, 320(%rbx)
  vmovdqu64 %ymm13, 192(%rbx)
  vmovdqu64 %ymm17, 64(%rbx)
  vmovdqu64 %ymm19, 288(%rbx)
  vmovdqu64 %ymm21, 160(%rbx)
  vmovdqu64 %ymm14, 32(%rbx)
  ret
  .p2align 4
Lu_ifma521lanes54:
  vmovdqu 0(%rdx), %ymm14
  vptestnmq Lu_wide+47488(%rip), %ymm14, %k2
  vptestmq Lu_wide+47488(%rip), %ymm14, %k3
  vpmovq2m %ymm14, %k4
  vmovdqu 32(%rdx), %ymm15
  vptestnmq Lu_wide+47488(%rip), %ymm15, %k5
  vptestmq Lu_wide+47488(%rip), %ymm15, %k6
  vpmovq2m %ymm15, %k7
  vmovdqu 256(%rsi), %ymm0
  vmovdqu 608(%rsi), %ymm1
  vmovdqa64 %ymm14, %ymm2
  vpermi2q %ymm1, %ymm0, %ymm2{%k2}
  vmovdqu 960(%rsi), %ymm0
  vmovdqu 1312(%rsi), %ymm1
  vpermi2q %ymm1, %ymm0, %ymm2{%k3}
  vmovdqu 3072(%rsi), %ymm0
  vmovdqu 3424(%rsi), %ymm1
  vmovdqa64 %ymm15, %ymm3
  vpermi2q %ymm1, %ymm0, %ymm3{%k5}
  vmovdqu 3776(%rsi), %ymm0
  vmovdqu 4128(%rsi), %ymm1
  vpermi2q %ymm1, %ymm0, %ymm3{%k6}
  vpaddq 0(%rax), %ymm3, %ymm0
  vpsubq %ymm2, %ymm0, %ymm0
  vpaddq %ymm3, %ymm2, %ymm1
  vpbroadcastq Lu_constants+384(%rip), %ymm2
  vpaddq %ymm2, %ymm1, %ymm1
  vmovdqa64 %ymm0, %ymm3
  vmovdqa64 %ymm1, %ymm3{%k4}
  vpbroadcastq Lu_constants+424(%rip), %ymm4
  vpsubq %ymm3, %ymm4, %ymm3{%k7}
  vmovdqa64 %ymm0, %ymm1{%k4}
  vpsubq %ymm1, %ymm4, %ymm1{%k7}
  vmovdqu 128(%rsi), %ymm0
  vmovdqu 480(%rsi), %ymm5
  vmovdqa64 %ymm14, %ymm6
  vpermi2q %ymm5, %ymm0, %ymm6{%k2}
  vmovdqu 832(%rsi), %ymm0
  vmovdqu 1184(%rsi), %ymm5
  vpermi2q %ymm5, %ymm0, %ymm6{%k3}
  vmovdqu 2944(%rsi), %ymm0
  vmovdqu 3296(%rsi), %ymm5
  vmovdqa64 %ymm15, %ymm7
  vpermi2q %ymm5, %ymm0, %ymm7{%k5}
  vmovdqu 3648(%rsi), %ymm0
  vmovdqu 4000(%rsi), %ymm5
  vpermi2q %ymm5, %ymm0, %ymm7{%k6}
  vpaddq 32(%rax), %ymm7, %ymm0
  vpsubq %ymm6, %ymm0, %ymm0
  vpaddq %ymm7, %ymm6, %ymm5
  vpaddq %ymm2, %ymm5, %ymm5
  vmovdqa64 %ymm0, %ymm6
  vmovdqa64 %ymm5, %ymm6{%k4}
  vpsubq %ymm6, %ymm4, %ymm6{%k7}
  vmovdqa64 %ymm0, %ymm5{%k4}
  vpsubq %ymm5, %ymm4, %ymm5{%k7}
  vmovdqu 0(%rsi), %ymm0
  vmovdqu 352(%rsi), %ymm7
  vmovdqa64 %ymm14, %ymm8
  vpermi2q %ymm7, %ymm0, %ymm8{%k2}
  vmovdqu 704(%rsi), %ymm0
  vmovdqu 1056(%rsi), %ymm7
  vpermi2q %ymm7, %ymm0, %ymm8{%k3}
  vmovdqu 2816(%rsi), %ymm0
  vmovdqu 3168(%rsi), %ymm7
  vmovdqa64 %ymm15, %ymm9
  vpermi2q %ymm7, %ymm0, %ymm9{%k5}
  vmovdqu 3520(%rsi), %ymm0
  vmovdqu 3872(%rsi), %ymm7
  vpermi2q %ymm7, %ymm0, %ymm9{%k6}
  vpaddq 64(%rax), %ymm9, %ymm0
  vpsubq %ymm8, %ymm0, %ymm0
  vpaddq %ymm9, %ymm8, %ymm7
  vpbroadcastq Lu_constants+288(%rip), %ymm8
  vpaddq %ymm8, %ymm7, %ymm7
  vmovdqa64 %ymm0, %ymm9
  vmovdqa64 %ymm7, %ymm9{%k4}
  vpbroadcastq Lu_constants+264(%rip), %ymm10
  vpsubq %ymm9, %ymm10, %ymm9{%k7}
  vmovdqa64 %ymm0, %ymm7{%k4}
  vpsubq %ymm7, %ymm10, %ymm7{%k7}
  vmovdqu 224(%rsi), %ymm0
  vmovdqu 576(%rsi), %ymm11
  vmovdqa64 %ymm14, %ymm12
  vpermi2q %ymm11, %ymm0, %ymm12{%k2}
  vmovdqu 928(%rsi), %ymm0
  vmovdqu 1280(%rsi), %ymm11
  vpermi2q %ymm11, %ymm0, %ymm12{%k3}
  vmovdqu 3040(%rsi), %ymm0
  vmovdqu 3392(%rsi), %ymm11
  vmovdqa64 %ymm15, %ymm13
  vpermi2q %ymm11, %ymm0, %ymm13{%k5}
  vmovdqu 3744(%rsi), %ymm0
  vmovdqu 4096(%rsi), %ymm11
  vpermi2q %ymm11, %ymm0, %ymm13{%k6}
  vpaddq 96(%rax), %ymm13, %ymm0
  vpsubq %ymm12, %ymm0, %ymm0
  vpaddq %ymm13, %ymm12, %ymm11
  vpaddq %ymm2, %ymm11, %ymm11
  vmovdqa64 %ymm0, %ymm12
  vmovdqa64 %ymm11, %ymm12{%k4}
  vpsubq %ymm12, %ymm4, %ymm12{%k7}
  vmovdqa64 %ymm0, %ymm11{%k4}
  vpsubq %ymm11, %ymm4, %ymm11{%k7}
  vmovdqu 96(%rsi), %ymm0
  vmovdqu 448(%rsi), %ymm13
  vmovdqa64 %ymm14, %ymm16
  vpermi2q %ymm13, %ymm0, %ymm16{%k2}
  vmovdqu 800(%rsi), %ymm0
  vmovdqu 1152(%rsi), %ymm13
  vpermi2q %ymm13, %ymm0, %ymm16{%k3}
  vmovdqu 2912(%rsi), %ymm0
  vmovdqu 3264(%rsi), %ymm13
  vmovdqa64 %ymm15, %ymm17
  vpermi2q %ymm13, %ymm0, %ymm17{%k5}
  vmovdqu 3616(%rsi), %ymm0
  vmovdqu 3968(%rsi), %ymm13
  vpermi2q %ymm13, %ymm0, %ymm17{%k6}
  vpaddq 128(%rax), %ymm17, %ymm0
  vpsubq %ymm16, %ymm0, %ymm0
  vpaddq %ymm17, %ymm16, %ymm13
  vpaddq %ymm8, %ymm13, %ymm13
  vmovdqa64 %ymm0, %ymm16
  vmovdqa64 %ymm13, %ymm16{%k4}
  vpsubq %ymm16, %ymm10, %ymm16{%k7}
  vmovdqa64 %ymm0, %ymm13{%k4}
  vpsubq %ymm13, %ymm10, %ymm13{%k7}
  vmovdqu 320(%rsi), %ymm0
  vmovdqu64 672(%rsi), %ymm17
  vmovdqa64 %ymm14, %ymm18
  vpermi2q %ymm17, %ymm0, %ymm18{%k2}
  vmovdqu 1024(%rsi), %ymm0
  vmovdqu64 1376(%rsi), %ymm17
  vpermi2q %ymm17, %ymm0, %ymm18{%k3}
  vmovdqu 3136(%rsi), %ymm0
  vmovdqu64 3488(%rsi), %ymm17
  vmovdqa64 %ymm15, %ymm19
  vpermi2q %ymm17, %ymm0, %ymm19{%k5}
  vmovdqu 3840(%rsi), %ymm0
  vmovdqu64 4192(%rsi), %ymm17
  vpermi2q %ymm17, %ymm0, %ymm19{%k6}
  vpaddq 160(%rax), %ymm19, %ymm0
  vpsubq %ymm18, %ymm0, %ymm0
  vpaddq %ymm19, %ymm18, %ymm17
  vpaddq %ymm2, %ymm17, %ymm17
  vmovdqa64 %ymm0, %ymm18
  vmovdqa64 %ymm17, %ymm18{%k4}
  vpsubq %ymm18, %ymm4, %ymm18{%k7}
  vmovdqa64 %ymm0, %ymm17{%k4}
  vpsubq %ymm17, %ymm4, %ymm17{%k7}
  vmovdqu 192(%rsi), %ymm0
  vmovdqu64 544(%rsi), %ymm19
  vmovdqa64 %ymm14, %ymm20
  vpermi2q %ymm19, %ymm0, %ymm20{%k2}
  vmovdqu 896(%rsi), %ymm0
  vmovdqu64 1248(%rsi), %ymm19
  vpermi2q %ymm19, %ymm0, %ymm20{%k3}
  vmovdqu 3008(%rsi), %ymm0
  vmovdqu64 3360(%rsi), %ymm19
  vmovdqa64 %ymm15, %ymm21
  vpermi2q %ymm19, %ymm0, %ymm21{%k5}
  vmovdqu 3712(%rsi), %ymm0
  vmovdqu64 4064(%rsi), %ymm19
  vpermi2q %ymm19, %ymm0, %ymm21{%k6}
  vpaddq 192(%rax), %ymm21, %ymm0
  vpsubq %ymm20, %ymm0, %ymm0
  vpaddq %ymm21, %ymm20, %ymm19
  vpaddq %ymm2, %ymm19, %ymm19
  vmovdqa64 %ymm0, %ymm20
  vmovdqa64 %ymm19, %ymm20{%k4}
  vpsubq %ymm20, %ymm4, %ymm20{%k7}
  vmovdqa64 %ymm0, %ymm19{%k4}
  vpsubq %ymm19, %ymm4, %ymm19{%k7}
  vmovdqu 64(%rsi), %ymm0
  vmovdqu64 416(%rsi), %ymm21
  vmovdqa64 %ymm14, %ymm22
  vpermi2q %ymm21, %ymm0, %ymm22{%k2}
  vmovdqu 768(%rsi), %ymm0
  vmovdqu64 1120(%rsi), %ymm21
  vpermi2q %ymm21, %ymm0, %ymm22{%k3}
  vmovdqu 2880(%rsi), %ymm0
  vmovdqu64 3232(%rsi), %ymm21
  vmovdqa64 %ymm15, %ymm23
  vpermi2q %ymm21, %ymm0, %ymm23{%k5}
  vmovdqu 3584(%rsi), %ymm0
  vmovdqu64 3936(%rsi), %ymm21
  vpermi2q %ymm21, %ymm0, %ymm23{%k6}
  vpaddq 224(%rax), %ymm23, %ymm0
  vpsubq %ymm22, %ymm0, %ymm0
  vpaddq %ymm23, %ymm22, %ymm21
  vpaddq %ymm8, %ymm21, %ymm21
  vmovdqa64 %ymm0, %ymm22
  vmovdqa64 %ymm21, %ymm22{%k4}
  vpsubq %ymm22, %ymm10, %ymm22{%k7}
  vmovdqa64 %ymm0, %ymm21{%k4}
  vpsubq %ymm21, %ymm10, %ymm21{%k7}
  vmovdqu 288(%rsi), %ymm0
  vmovdqu64 640(%rsi), %ymm23
  vmovdqa64 %ymm14, %ymm24
  vpermi2q %ymm23, %ymm0, %ymm24{%k2}
  vmovdqu 992(%rsi), %ymm0
  vmovdqu64 1344(%rsi), %ymm23
  vpermi2q %ymm23, %ymm0, %ymm24{%k3}
  vmovdqu 3104(%rsi), %ymm0
  vmovdqu64 3456(%rsi), %ymm23
  vmovdqa64 %ymm15, %ymm25
  vpermi2q %ymm23, %ymm0, %ymm25{%k5}
  vmovdqu 3808(%rsi), %ymm0
  vmovdqu64 4160(%rsi), %ymm23
  vpermi2q %ymm23, %ymm0, %ymm25{%k6}
  vpaddq 256(%rax), %ymm25, %ymm0
  vpsubq %ymm24, %ymm0, %ymm0
  vpaddq %ymm25, %ymm24, %ymm23
  vpaddq %ymm2, %ymm23, %ymm23
  vmovdqa64 %ymm0, %ymm24
  vmovdqa64 %ymm23, %ymm24{%k4}
  vpsubq %ymm24, %ymm4, %ymm24{%k7}
  vmovdqa64 %ymm0, %ymm23{%k4}
  vpsubq %ymm23, %ymm4, %ymm23{%k7}
  vmovdqu 160(%rsi), %ymm0
  vmovdqu64 512(%rsi), %ymm25
  vmovdqa64 %ymm14, %ymm26
  vpermi2q %ymm25, %ymm0, %ymm26{%k2}
  vmovdqu 864(%rsi), %ymm0
  vmovdqu64 1216(%rsi), %ymm25
  vpermi2q %ymm25, %ymm0, %ymm26{%k3}
  vmovdqu 2976(%rsi), %ymm0
  vmovdqu64 3328(%rsi), %ymm25
  vmovdqa64 %ymm15, %ymm27
  vpermi2q %ymm25, %ymm0, %ymm27{%k5}
  vmovdqu 3680(%rsi), %ymm0
  vmovdqu64 4032(%rsi), %ymm25
  vpermi2q %ymm25, %ymm0, %ymm27{%k6}
  vpaddq 288(%rax), %ymm27, %ymm0
  vpsubq %ymm26, %ymm0, %ymm0
  vpaddq %ymm27, %ymm26, %ymm25
  vpaddq %ymm2, %ymm25, %ymm2
  vmovdqa64 %ymm0, %ymm25
  vmovdqa64 %ymm2, %ymm25{%k4}
  vpsubq %ymm25, %ymm4, %ymm25{%k7}
  vmovdqa64 %ymm0, %ymm2{%k4}
  vpsubq %ymm2, %ymm4, %ymm2{%k7}
  vmovdqu 32(%rsi), %ymm0
  vmovdqu 384(%rsi), %ymm4
  vpermi2q %ymm4, %ymm0, %ymm14{%k2}
  vmovdqu 736(%rsi), %ymm0
  vmovdqu 1088(%rsi), %ymm4
  vpermi2q %ymm4, %ymm0, %ymm14{%k3}
  vmovdqu 2848(%rsi), %ymm0
  vmovdqu 3200(%rsi), %ymm4
  vpermi2q %ymm4, %ymm0, %ymm15{%k5}
  vmovdqu 3552(%rsi), %ymm0
  vmovdqu 3904(%rsi), %ymm4
  vpermi2q %ymm4, %ymm0, %ymm15{%k6}
  vpaddq 320(%rax), %ymm15, %ymm0
  vpsubq %ymm14, %ymm0, %ymm0
  vpaddq %ymm15, %ymm14, %ymm4
  vpaddq %ymm8, %ymm4, %ymm4
  vmovdqa64 %ymm0, %ymm8
  vmovdqa64 %ymm4, %ymm8{%k4}
  vpsubq %ymm8, %ymm10, %ymm8{%k7}
  vmovdqa64 %ymm0, %ymm4{%k4}
  vpsubq %ymm4, %ymm10, %ymm4{%k7}
  vmovdqu64 %ymm3, 256(%rdi)
  vmovdqu64 %ymm6, 128(%rdi)
  vmovdqu64 %ymm9, 0(%rdi)
  vmovdqu64 %ymm12, 224(%rdi)
  vmovdqu64 %ymm16, 96(%rdi)
  vmovdqu64 %ymm18, 320(%rdi)
  vmovdqu64 %ymm20, 192(%rdi)
  vmovdqu64 %ymm22, 64(%rdi)
  vmovdqu64 %ymm24, 288(%rdi)
  vmovdqu64 %ymm25, 160(%rdi)
  vmovdqu64 %ymm8, 32(%rdi)
  vmovdqu64 %ymm1, 256(%rbx)
  vmovdqu64 %ymm5, 128(%rbx)
  vmovdqu64 %ymm7, 0(%rbx)
  vmovdqu64 %ymm11, 224(%rbx)
  vmovdqu64 %ymm13, 96(%rbx)
  vmovdqu64 %ymm17, 320(%rbx)
  vmovdqu64 %ymm19, 192(%rbx)
  vmovdqu64 %ymm21, 64(%rbx)
  vmovdqu64 %ymm23, 288(%rbx)
  vmovdqu64 %ymm2, 160(%rbx)
  vmovdqu64 %ymm4, 32(%rbx)
  ret
  .p2align 4
Lu_ifma521lanes55:
  vpbroadcastq Lu_constants+456(%rip), %ymm0
  vpaddq 256(%rsi), %ymm0, %ymm1
  vpsubq 256(%rdx), %ymm1, %ymm1
  vpaddq 128(%rsi), %ymm0, %ymm2
  vpsubq 128(%rdx), %ymm2, %ymm2
  vpbroadcastq Lu_constants+328(%rip), %ymm3
  vpaddq 0(%rsi), %ymm3, %ymm4
  vpsubq 0(%rdx), %ymm4, %ymm4
  vpaddq 224(%rsi), %ymm0, %ymm5
  vpsubq 224(%rdx), %ymm5, %ymm5
  vpaddq 96(%rsi), %ymm3, %ymm6
  vpsubq 96(%rdx), %ymm6, %ymm6
  vpaddq 320(%rsi), %ymm0, %ymm7
  vpsubq 320(%rdx), %ymm7, %ymm7
  vpaddq 192(%rsi), %ymm0, %ymm8
  vpsubq 192(%rdx), %ymm8, %ymm8
  vpaddq 64(%rsi), %ymm3, %ymm9
  vpsubq 64(%rdx), %ymm9, %ymm9
  vpaddq 288(%rsi), %ymm0, %ymm10
  vpsubq 288(%rdx), %ymm10, %ymm10
  vpaddq 160(%rsi), %ymm0, %ymm0
  vpsubq 160(%rdx), %ymm0, %ymm0
  vpaddq 32(%rsi), %ymm3, %ymm3
  vpsubq 32(%rdx), %ymm3, %ymm3
  vpsrlq $48, %ymm3, %ymm11
  vpsrlq $47, %ymm1, %ymm12
  vpbroadcastq Lu_constants+384(%rip), %ymm13
  vpandq %ymm13, %ymm1, %ymm1
  vpaddq %ymm11, %ymm1, %ymm1
  vpsrlq $47, %ymm2, %ymm11
  vpandq %ymm13, %ymm2, %ymm2
  vpaddq %ymm12, %ymm2, %ymm2
  vpsrlq $48, %ymm4, %ymm12
  vpbroadcastq Lu_constants+288(%rip), %ymm14
  vpandq %ymm14, %ymm4, %ymm4
  vpaddq %ymm11, %ymm4, %ymm4
  vpsrlq $47, %ymm5, %ymm11
  vpandq %ymm13, %ymm5, %ymm5
  vpaddq %ymm12, %ymm5, %ymm5
  vpsrlq $48, %ymm6, %ymm12
  vpandq %ymm14, %ymm6, %ymm6
  vpaddq %ymm11, %ymm6, %ymm6
  vpsrlq $47, %ymm7, %ymm11
  vpandq %ymm13, %ymm7, %ymm7
  vpaddq %ymm12, %ymm7, %ymm7
  vpsrlq $47, %ymm8, %ymm12
  vpandq %ymm13, %ymm8, %ymm8
  vpaddq %ymm11, %ymm8, %ymm8
  vpsrlq $48, %ymm9, %ymm11
  vpandq %ymm14, %ymm9, %ymm9
  vpaddq %ymm12, %ymm9, %ymm9
  vpsrlq $47, %ymm10, %ymm12
  vpandq %ymm13, %ymm10, %ymm10
  vpaddq %ymm11, %ymm10, %ymm10
  vpsrlq $47, %ymm0, %ymm11
  vpandq %ymm13, %ymm0, %ymm0
  vpaddq %ymm12, %ymm0, %ymm0
  vpandq %ymm14, %ymm3, %ymm3
  vpaddq %ymm11, %ymm3, %ymm3
  vmovdqu64 %ymm1, 256(%rdi)
  vmovdqu64 %ymm2, 128(%rdi)
  vmovdqu64 %ymm4, 0(%rdi)
  vmovdqu64 %ymm5, 224(%rdi)
  vmovdqu64 %ymm6, 96(%rdi)
  vmovdqu64 %ymm7, 320(%rdi)
  vmovdqu64 %ymm8, 192(%rdi)
  vmovdqu64 %ymm9, 64(%rdi)
  vmovdqu64 %ymm10, 288(%rdi)
  vmovdqu64 %ymm0, 160(%rdi)
  vmovdqu64 %ymm3, 32(%rdi)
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
