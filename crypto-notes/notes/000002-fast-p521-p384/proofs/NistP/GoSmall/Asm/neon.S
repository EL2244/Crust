#include "fastp_asm_a64.h"
/* Written by dump.py from the bytes that go1.27.5 linked for linux; do not edit. */
FASTP_TEXT go_small
#@ vl any
Lgo_divideneon:
  ldp x0, x1, [sp, #8]
  ldr d30, [sp, #24]
  ldr x2, [sp, #32]
  ldrb w3, [sp, #40]
  movi v25.16b, #0x55
  mov w7, #0x3fffffff
  dup v29.4s, w7
  mov x20, #0xfffffffffffffffe
  mov x4, #0xffffffffffffffff
  mov x12, #0x40000000
  mov x13, xzr
  mov x14, xzr
  mov x15, x12
Lgo_divideneon_0:
  ldr x5, [x0, #16]
  ldr x7, [x0, #32]
  eor x5, x5, #0x5555555555555555
  eor x7, x7, #0x5555555555555555
  lsr x6, x5, #32
  lsr x8, x7, #32
  mov w5, w5
  mov w7, w7
  orr x5, x5, x7, lsl #30
  orr x6, x6, x8, lsl #30
  mul x10, x5, x12
  madd x10, x6, x13, x10
  ubfx x10, x10, #30, #30
  mul x11, x5, x14
  madd x11, x6, x15, x11
  ubfx x11, x11, #30, #30
  ldr q0, [x0, #16]
  eor v0.16b, v0.16b, v25.16b
  dup v26.2s, w12
  mov v26.s[1], w14
  dup v27.2s, w13
  mov v27.s[1], w15
  mul v28.2s, v26.2s, v0.s[2]
  mla v28.2s, v27.2s, v0.s[3]
  mul v28.2s, v28.2s, v30.s[0]
  and v28.8b, v28.8b, v29.8b
  movi v6.16b, #0x0
  movi v7.16b, #0x0
  movi v31.16b, #0x0
  mov x16, x0
  mov x17, x1
  lsr x5, x10, #1
  orr x6, x11, #0x2000000000000000
  add x9, x10, x10, lsl #1
  eor x9, x9, #0x2
  orr x8, xzr, #0x2
  msub x7, x10, x9, x8
  mul x9, x9, x7
  msub x7, x10, x9, x8
  mul x9, x9, x7
  msub x7, x10, x9, x8
  mul x9, x9, x7
  orr x19, xzr, #0x6
Lgo_divideneon_1:
  ldr q1, [x17]
  add x17, x17, #0xc
  eor x7, x5, x4, asr #63
  tst x6, #0x1
  asr x8, x6, #1
  csel x7, x7, xzr, ne
  ccmp x4, #0x0, #0x0, ne
  sub x12, x4, #0x1
  sub x13, x20, x4
  sub x6, x8, x7
  csel x4, x12, x13, pl
  csinv x5, x5, x8, pl
  ldr q0, [x16, #16]
  eor v0.16b, v0.16b, v25.16b
  smull v2.2d, v26.2s, v0.s[0]
  smull v3.2d, v26.2s, v0.s[2]
  smlal v2.2d, v27.2s, v0.s[1]
  smlal v3.2d, v27.2s, v0.s[3]
  smlal v3.2d, v28.2s, v1.s[0]
  ssra v2.2d, v6.2d, #30
  ssra v3.2d, v7.2d, #30
  uzp1 v0.4s, v2.4s, v3.4s
  and v0.16b, v0.16b, v29.16b
  orr v31.16b, v31.16b, v0.16b
  eor v0.16b, v0.16b, v25.16b
  str q0, [x16], #16
  eor x7, x5, x4, asr #63
  tst x6, #0x1
  asr x8, x6, #1
  csel x7, x7, xzr, ne
  ccmp x4, #0x0, #0x0, ne
  sub x12, x4, #0x1
  sub x13, x20, x4
  sub x6, x8, x7
  csel x4, x12, x13, pl
  csinv x5, x5, x8, pl
  ldr q0, [x16, #16]
  eor v0.16b, v0.16b, v25.16b
  smull v4.2d, v26.2s, v0.s[0]
  smull v5.2d, v26.2s, v0.s[2]
  smlal v4.2d, v27.2s, v0.s[1]
  smlal v5.2d, v27.2s, v0.s[3]
  smlal v5.2d, v28.2s, v1.s[1]
  ssra v4.2d, v2.2d, #30
  ssra v5.2d, v3.2d, #30
  uzp1 v0.4s, v4.4s, v5.4s
  and v0.16b, v0.16b, v29.16b
  orr v31.16b, v31.16b, v0.16b
  eor v0.16b, v0.16b, v25.16b
  str q0, [x16], #16
  eor x7, x5, x4, asr #63
  tst x6, #0x1
  asr x8, x6, #1
  csel x7, x7, xzr, ne
  ccmp x4, #0x0, #0x0, ne
  sub x12, x4, #0x1
  sub x13, x20, x4
  sub x6, x8, x7
  csel x4, x12, x13, pl
  csinv x5, x5, x8, pl
  ldr q0, [x16, #16]
  eor v0.16b, v0.16b, v25.16b
  smull v6.2d, v26.2s, v0.s[0]
  smull v7.2d, v26.2s, v0.s[2]
  smlal v6.2d, v27.2s, v0.s[1]
  smlal v7.2d, v27.2s, v0.s[3]
  smlal v7.2d, v28.2s, v1.s[2]
  ssra v6.2d, v4.2d, #30
  ssra v7.2d, v5.2d, #30
  uzp1 v0.4s, v6.4s, v7.4s
  and v0.16b, v0.16b, v29.16b
  orr v31.16b, v31.16b, v0.16b
  eor v0.16b, v0.16b, v25.16b
  str q0, [x16], #16
  eor x7, x5, x4, asr #63
  tst x6, #0x1
  asr x8, x6, #1
  csel x7, x7, xzr, ne
  ccmp x4, #0x0, #0x0, ne
  sub x12, x4, #0x1
  sub x13, x20, x4
  sub x6, x8, x7
  csel x4, x12, x13, pl
  csinv x5, x5, x8, pl
  eor x7, x5, x4, asr #63
  tst x6, #0x1
  asr x8, x6, #1
  csel x7, x7, xzr, ne
  ccmp x4, #0x0, #0x0, ne
  sub x12, x4, #0x1
  sub x13, x20, x4
  sub x6, x8, x7
  csel x4, x12, x13, pl
  csinv x5, x5, x8, pl
  sub x19, x19, #0x1
  cbnz x19, Lgo_divideneon_1
  ushr v6.2d, v6.2d, #30
  ushr v7.2d, v7.2d, #30
  uzp1 v0.4s, v6.4s, v7.4s
  orr v31.16b, v31.16b, v0.16b
  eor v0.16b, v0.16b, v25.16b
  str q0, [x16], #16
  mov x7, #0x40000000
  add x13, x7, x5, lsl #1
  add x15, x7, x6
  orr x5, x13, #0x1
  asr x13, x13, #31
  asr x15, x15, #31
  lsl x12, x5, #30
  lsl x14, x6, #30
  msub x12, x11, x13, x12
  msub x14, x11, x15, x14
  mul w12, w12, w9
  mul w14, w14, w9
  sxtw x12, w12
  sxtw x14, w14
  sub x2, x2, #0x1
  cbz x2, Lgo_divideneon_2
  cbz x3, Lgo_divideneon_0
  mov w7, v31.s[1]
  cbnz x7, Lgo_divideneon_0
Lgo_divideneon_2:
  ret
  udf #0
  udf #0
Lgo_three384neon_local:
  ldr q0, [x1]
  ldr x4, [x2, #32656]
  ldr x5, [x1, #32656]
  ldr q1, [x1, #5440]
  add x27, x1, #0x8, lsl #12
  ldr x6, [x27, #5328]
  ldr q2, [x1, #10880]
  add x27, x2, #0x8, lsl #12
  ldr x7, [x27, #5328]
  FASTP_ADR x27, Lgo_i128_ffffffffffffffff00ffffff00ffffff
  ldr q3, [x27]
  lsl x8, x4, #12
  xtn v4.2s, v0.2d
  mul x9, x4, x5
  xtn v5.2s, v1.2d
  smulh x10, x8, x5
  ldr q6, [x1, #16320]
  mul x11, x4, x6
  xtn v7.2s, v2.2d
  ldr x12, [x2, #21776]
  ldr q8, [x1, #21760]
  smulh x8, x8, x6
  shrn2 v4.4s, v0.2d, #24
  ldr x13, [x1, #21776]
  ldr q0, [x1, #27200]
  lsl x14, x7, #12
  shrn2 v5.4s, v1.2d, #24
  madd x11, x7, x5, x11
  shrn2 v7.4s, v2.2d, #24
  ldr x15, [x1, #27216]
  and v1.16b, v4.16b, v3.16b
  smulh x16, x14, x5
  and v2.16b, v5.16b, v3.16b
  add x8, x8, x16
  and v4.16b, v7.16b, v3.16b
  ldr x16, [x2, #27216]
  xtn v5.2s, v6.2d
  mul x17, x7, x6
  xtn v7.2s, v8.2d
  smulh x14, x14, x6
  ldr q9, [x1, #32640]
  lsl x19, x12, #12
  xtn v10.2s, v0.2d
  mul x20, x12, x13
  ldr q11, [x1, #38080]
  smulh x21, x19, x13
  shrn2 v5.4s, v6.2d, #24
  mul x22, x12, x15
  shrn2 v7.4s, v8.2d, #24
  smulh x19, x19, x15
  shrn2 v10.4s, v0.2d, #24
  lsl x23, x16, #12
  and v0.16b, v5.16b, v3.16b
  madd x22, x16, x13, x22
  ldr q5, [x2]
  smulh x24, x23, x13
  and v6.16b, v7.16b, v3.16b
  add x19, x19, x24
  and v7.16b, v10.16b, v3.16b
  madd x9, x16, x15, x9
  xtn v8.2s, v9.2d
  smulh x23, x23, x15
  xtn v10.2s, v11.2d
  add x10, x10, x23
  ldr q12, [x2, #5440]
  add x23, x9, x20
  FASTP_ADR x27, Lgo_i128_ffffffffffffffff00ffffff00ffffff
  ldr q13, [x27]
  add x24, x10, x21
  ldr q14, [x2, #10880]
  add x25, x11, x22
  shrn2 v8.4s, v9.2d, #24
  str x11, [x3, #1056]
  shrn2 v10.4s, v11.2d, #24
  add x11, x8, x19
  xtn v9.2s, v5.2d
  add x9, x9, x17
  and v8.16b, v8.16b, v3.16b
  add x10, x10, x14
  ldr q11, [x2, #16320]
  str x14, [x3, #1064]
  and v3.16b, v10.16b, v3.16b
  sub x14, x12, x4
  shrn2 v9.4s, v5.2d, #24
  sub x4, x5, x13
  xtn v5.2s, v12.2d
  sub x5, x16, x7
  xtn v10.2s, v14.2d
  sub x7, x6, x15
  ldr q15, [x2, #21760]
  lsl x6, x14, #12
  and v9.16b, v9.16b, v13.16b
  madd x23, x14, x4, x23
  ldr q16, [x2, #27200]
  smulh x15, x6, x4
  shrn2 v5.4s, v12.2d, #24
  add x15, x24, x15
  shrn2 v10.4s, v14.2d, #24
  madd x14, x14, x7, x25
  xtn v12.2s, v11.2d
  smulh x6, x6, x7
  and v5.16b, v5.16b, v13.16b
  add x6, x11, x6
  ldr q14, [x2, #32640]
  ldr x11, [x2, #10896]
  and v10.16b, v10.16b, v13.16b
  lsl x24, x5, #12
  shrn2 v12.4s, v11.2d, #24
  madd x14, x5, x4, x14
  xtn v11.2s, v15.2d
  smulh x4, x24, x4
  xtn v17.2s, v16.2d
  add x4, x6, x4
  ldr q18, [x2, #38080]
  ldr x6, [x1, #10896]
  and v12.16b, v12.16b, v13.16b
  madd x5, x5, x7, x9
  shrn2 v11.4s, v15.2d, #24
  ldr x9, [x1, #16336]
  shrn2 v17.4s, v16.2d, #24
  smulh x7, x24, x7
  xtn v15.2s, v14.2d
  ldr x24, [x2, #16336]
  and v11.16b, v11.16b, v13.16b
  add x7, x10, x7
  and v16.16b, v17.16b, v13.16b
  lsl x10, x11, #12
  shrn2 v15.4s, v14.2d, #24
  mul x25, x11, x6
  xtn v14.2s, v18.2d
  smulh x16, x10, x6
  smull v17.2d, v6.2s, v11.2s
  mul x13, x11, x9
  ext v19.16b, v6.16b, v6.16b, #8
  smulh x10, x10, x9
  smull v20.2d, v6.2s, v16.2s
  lsl x12, x24, #12
  and v15.16b, v15.16b, v13.16b
  madd x13, x24, x6, x13
  shrn2 v14.4s, v18.2d, #24
  str x17, [x3, #1072]
  smlal2 v20.2d, v6.4s, v11.4s
  smulh x17, x12, x6
  smull v18.2d, v19.2s, v11.2s
  add x10, x10, x17
  smull v21.2d, v19.2s, v16.2s
  mul x17, x24, x9
  ext v22.16b, v7.16b, v7.16b, #8
  smulh x12, x12, x9
  smull v23.2d, v6.2s, v15.2s
  ldr x9, [x2, #16]
  smull v24.2d, v19.2s, v15.2s
  str x8, [x3, #1080]
  ext v25.16b, v8.16b, v8.16b, #8
  lsl x8, x9, #12
  and v13.16b, v14.16b, v13.16b
  str x7, [x3, #1088]
  smlal2 v18.2d, v19.4s, v11.4s
  ldr x7, [x1, #16]
  smlal2 v21.2d, v19.4s, v16.4s
  str x5, [x3, #1096]
  smlal2 v23.2d, v6.4s, v16.4s
  mul x5, x9, x7
  smlal2 v24.2d, v19.4s, v15.4s
  str x4, [x3, #1104]
  ext v14.16b, v3.16b, v3.16b, #8
  smulh x4, x8, x7
  smlal v20.2d, v7.2s, v11.2s
  ldr x24, [x1, #5456]
  smlal v21.2d, v22.2s, v11.2s
  str x14, [x3, #1112]
  smull v26.2d, v6.2s, v13.2s
  mul x14, x9, x24
  smull v27.2d, v19.2s, v13.2s
  smulh x8, x8, x24
  smull2 v28.2d, v6.4s, v13.4s
  ldr x6, [x2, #5456]
  smlal v23.2d, v7.2s, v16.2s
  lsl x9, x6, #12
  smlal2 v26.2d, v6.4s, v15.4s
  madd x14, x6, x7, x14
  smlal2 v27.2d, v19.4s, v13.4s
  smulh x11, x9, x7
  smlal v28.2d, v7.2s, v13.2s
  add x8, x8, x11
  smlal v24.2d, v22.2s, v16.2s
  madd x11, x6, x24, x25
  smlal v26.2d, v7.2s, v15.2s
  smulh x9, x9, x24
  smlal v27.2d, v22.2s, v15.2s
  add x9, x16, x9
  smull v19.2d, v22.2s, v13.2s
  add x16, x11, x5
  smlal2 v23.2d, v7.4s, v11.4s
  add x25, x9, x4
  ext v29.16b, v1.16b, v1.16b, #8
  str x4, [x3, #1120]
  smlal2 v26.2d, v7.4s, v16.4s
  add x4, x13, x14
  smlal2 v28.2d, v7.4s, v15.4s
  str x14, [x3, #1128]
  smull2 v30.2d, v7.4s, v13.4s
  add x14, x10, x8
  smlal2 v21.2d, v22.4s, v11.4s
  add x11, x11, x17
  smlal2 v24.2d, v22.4s, v16.4s
  add x9, x9, x12
  smlal2 v27.2d, v22.4s, v15.4s
  add x11, x20, x11
  smlal2 v19.2d, v22.4s, v13.4s
  add x9, x21, x9
  smlal v23.2d, v8.2s, v11.2s
  ldr x20, [x2, #16]
  smlal v26.2d, v8.2s, v16.2s
  add x13, x22, x13
  smlal v28.2d, v8.2s, v15.2s
  ldr x21, [x2, #10896]
  smlal v30.2d, v8.2s, v13.2s
  add x10, x19, x10
  smlal v24.2d, v25.2s, v11.2s
  ldr x19, [x1, #10896]
  smlal v27.2d, v25.2s, v16.2s
  sub x22, x20, x21
  smlal v19.2d, v25.2s, v15.2s
  sub x21, x19, x7
  smull v22.2d, v25.2s, v13.2s
  add x17, x23, x17
  smlal2 v26.2d, v8.4s, v11.4s
  add x12, x15, x12
  ext v31.16b, v2.16b, v2.16b, #8
  ldr x15, [x2, #16336]
  smlal2 v28.2d, v8.4s, v16.4s
  sub x23, x6, x15
  smlal2 v30.2d, v8.4s, v15.4s
  ldr x15, [x1, #16336]
  str q7, [x3, #288]
  sub x19, x15, x24
  smull2 v7.2d, v8.4s, v13.4s
  lsl x15, x22, #12
  smlal2 v24.2d, v25.4s, v11.4s
  madd x16, x22, x21, x16
  smlal2 v27.2d, v25.4s, v16.4s
  smulh x24, x15, x21
  smlal2 v19.2d, v25.4s, v15.4s
  add x24, x25, x24
  smlal2 v22.2d, v25.4s, v13.4s
  madd x4, x22, x19, x4
  smlal v26.2d, v3.2s, v11.2s
  smulh x15, x15, x19
  smlal v28.2d, v3.2s, v16.2s
  add x14, x14, x15
  smlal v30.2d, v3.2s, v15.2s
  lsl x15, x23, #12
  smlal v7.2d, v3.2s, v13.2s
  ldr x22, [x3, #1120]
  smlal v27.2d, v14.2s, v11.2s
  madd x4, x23, x21, x4
  smlal v19.2d, v14.2s, v16.2s
  smulh x21, x15, x21
  smlal v22.2d, v14.2s, v15.2s
  add x14, x14, x21
  smull v25.2d, v14.2s, v13.2s
  ldr x21, [x3, #1128]
  smlal2 v28.2d, v3.4s, v11.4s
  madd x11, x23, x19, x11
  str q28, [x3, #304]
  smulh x15, x15, x19
  ext v28.16b, v4.16b, v4.16b, #8
  ldr x19, [x3, #1112]
  smlal2 v30.2d, v3.4s, v16.4s
  add x9, x9, x15
  smlal2 v7.2d, v3.4s, v15.4s
  ldr x15, [x3, #1104]
  str q7, [x3, #320]
  add x23, x11, x5
  smull2 v7.2d, v3.4s, v13.4s
  add x25, x9, x22
  smlal2 v27.2d, v14.4s, v11.4s
  add x22, x13, x21
  smlal2 v19.2d, v14.4s, v16.4s
  add x21, x10, x8
  smlal2 v22.2d, v14.4s, v15.4s
  str x5, [x3, #1136]
  smlal2 v25.2d, v14.4s, v13.4s
  add x5, x17, x16
  smull v14.2d, v1.2s, v9.2s
  str x8, [x3, #1144]
  str q7, [x3, #336]
  add x8, x12, x24
  smull v7.2d, v1.2s, v5.2s
  str x16, [x3, #1152]
  str q25, [x3, #352]
  add x16, x19, x4
  smull v25.2d, v1.2s, v10.2s
  add x19, x15, x14
  str q22, [x3, #368]
  ldr x15, [x3, #1096]
  smull v22.2d, v1.2s, v12.2s
  add x11, x11, x15
  str q30, [x3, #384]
  ldr x15, [x3, #1088]
  smull v30.2d, v29.2s, v9.2s
  add x9, x9, x15
  str q19, [x3, #400]
  ldr x15, [x3, #1056]
  smull v19.2d, v29.2s, v5.2s
  add x13, x13, x15
  str q27, [x3, #416]
  ldr x15, [x3, #1080]
  smull v27.2d, v29.2s, v10.2s
  add x10, x10, x15
  str q14, [x3, #432]
  ldr x15, [x3, #1072]
  smull v14.2d, v29.2s, v12.2s
  add x17, x17, x15
  smlal2 v7.2d, v1.4s, v9.4s
  ldr x15, [x3, #1064]
  str q26, [x3, #448]
  add x12, x12, x15
  ext v26.16b, v0.16b, v0.16b, #8
  ldr x15, [x2, #21776]
  smlal2 v25.2d, v1.4s, v5.4s
  sub x15, x20, x15
  smlal2 v22.2d, v1.4s, v10.4s
  ldr x20, [x1, #21776]
  smlal2 v17.2d, v1.4s, v12.4s
  sub x7, x20, x7
  smlal2 v30.2d, v29.4s, v9.4s
  ldr x20, [x2, #27216]
  smlal2 v19.2d, v29.4s, v5.4s
  sub x6, x6, x20
  smlal2 v27.2d, v29.4s, v10.4s
  ldr x20, [x1, #27216]
  smlal2 v14.2d, v29.4s, v12.4s
  str x24, [x3, #1160]
  smlal v7.2d, v2.2s, v9.2s
  ldr x24, [x1, #5456]
  smlal v25.2d, v2.2s, v5.2s
  sub x20, x20, x24
  smlal v22.2d, v2.2s, v10.2s
  ldr x24, [x2, #10896]
  smlal v17.2d, v2.2s, v12.2s
  str x4, [x3, #1168]
  smlal v19.2d, v31.2s, v9.2s
  ldr x4, [x2, #32656]
  smlal v27.2d, v31.2s, v5.2s
  sub x4, x24, x4
  smlal v14.2d, v31.2s, v10.2s
  ldr x24, [x1, #32656]
  smlal v18.2d, v31.2s, v12.2s
  str x14, [x3, #1176]
  smlal2 v25.2d, v2.4s, v9.4s
  ldr x14, [x1, #10896]
  smlal2 v22.2d, v2.4s, v5.4s
  sub x14, x24, x14
  smlal2 v17.2d, v2.4s, v10.4s
  ldr x24, [x2, #16336]
  smlal2 v20.2d, v2.4s, v12.4s
  str x12, [x3, #1184]
  smlal2 v19.2d, v31.4s, v9.4s
  add x27, x2, #0x8, lsl #12
  ldr x12, [x27, #5328]
  smlal2 v27.2d, v31.4s, v5.4s
  sub x12, x24, x12
  smlal2 v14.2d, v31.4s, v10.4s
  add x27, x1, #0x8, lsl #12
  ldr x24, [x27, #5328]
  smlal2 v18.2d, v31.4s, v12.4s
  str x17, [x3, #1192]
  smlal v25.2d, v4.2s, v9.2s
  ldr x17, [x1, #16336]
  smlal v22.2d, v4.2s, v5.2s
  sub x17, x24, x17
  smlal v17.2d, v4.2s, v10.2s
  lsl x24, x4, #12
  smlal v20.2d, v4.2s, v12.2s
  str x21, [x3, #1200]
  smlal v27.2d, v28.2s, v9.2s
  mul x21, x4, x14
  smlal v14.2d, v28.2s, v5.2s
  str x22, [x3, #1208]
  smlal v18.2d, v28.2s, v10.2s
  smulh x22, x24, x14
  smlal v21.2d, v28.2s, v12.2s
  str x10, [x3, #1216]
  ldr q29, [x3, #288]
  mul x10, x4, x17
  smlal2 v22.2d, v4.4s, v9.4s
  smulh x24, x24, x17
  sub v1.4s, v1.4s, v6.4s
  str x4, [x3, #1224]
  smlal2 v17.2d, v4.4s, v5.4s
  lsl x4, x12, #12
  smlal2 v20.2d, v4.4s, v10.4s
  madd x10, x12, x14, x10
  sub v6.4s, v11.4s, v9.4s
  str x13, [x3, #1232]
  smlal2 v23.2d, v4.4s, v12.4s
  smulh x13, x4, x14
  smlal2 v27.2d, v28.4s, v9.4s
  add x13, x24, x13
  sub v2.4s, v2.4s, v29.4s
  mul x24, x12, x17
  smlal2 v14.2d, v28.4s, v5.4s
  smulh x4, x4, x17
  smlal2 v18.2d, v28.4s, v10.4s
  str x17, [x3, #1240]
  sub v11.4s, v16.4s, v5.4s
  lsl x17, x15, #12
  smlal2 v21.2d, v28.4s, v12.4s
  str x12, [x3, #1248]
  smlal v22.2d, v0.2s, v9.2s
  mul x12, x15, x7
  sub v4.4s, v4.4s, v8.4s
  str x14, [x3, #1256]
  smlal v17.2d, v0.2s, v5.2s
  smulh x14, x17, x7
  smlal v20.2d, v0.2s, v10.2s
  str x25, [x3, #1264]
  sub v8.4s, v15.4s, v10.4s
  mul x25, x15, x20
  smlal v23.2d, v0.2s, v12.2s
  smulh x17, x17, x20
  smlal v14.2d, v26.2s, v9.2s
  str x15, [x3, #1272]
  sub v3.4s, v0.4s, v3.4s
  lsl x15, x6, #12
  smlal v18.2d, v26.2s, v5.2s
  madd x25, x6, x7, x25
  smlal v21.2d, v26.2s, v10.2s
  str x23, [x3, #1280]
  ldr q15, [x3, #448]
  smulh x23, x15, x7
  sub v13.4s, v13.4s, v12.4s
  add x17, x17, x23
  smlal v24.2d, v26.2s, v12.2s
  madd x21, x6, x20, x21
  smlal2 v17.2d, v0.4s, v9.4s
  smulh x15, x15, x20
  ext v16.16b, v1.16b, v1.16b, #8
  add x15, x22, x15
  smlal2 v20.2d, v0.4s, v5.4s
  add x22, x21, x12
  ldr q28, [x3, #432]
  add x23, x15, x14
  smlal2 v23.2d, v0.4s, v10.4s
  add x5, x5, x22
  ext v29.16b, v2.16b, v2.16b, #8
  add x8, x8, x23
  smlal2 v15.2d, v0.4s, v12.4s
  add x22, x10, x25
  smlal2 v14.2d, v26.4s, v9.4s
  add x23, x13, x17
  smlal2 v18.2d, v26.4s, v5.4s
  add x16, x16, x22
  smlal2 v21.2d, v26.4s, v10.4s
  add x19, x19, x23
  smlal2 v24.2d, v26.4s, v12.4s
  ldr x22, [x3, #1280]
  add v0.2d, v17.2d, v28.2d
  add x21, x21, x24
  smlal v0.2d, v1.2s, v6.2s
  add x15, x15, x4
  add v5.2d, v20.2d, v7.2d
  add x11, x11, x21
  smlal v5.2d, v1.2s, v11.2s
  ldr x21, [x3, #1264]
  add v9.2d, v23.2d, v25.2d
  add x9, x9, x15
  smlal v9.2d, v1.2s, v8.2s
  ldr x15, [x3, #1232]
  add v10.2d, v18.2d, v30.2d
  add x12, x22, x12
  smlal v10.2d, v16.2s, v6.2s
  ldr x22, [x3, #1216]
  smlal2 v5.2d, v1.4s, v6.4s
  add x14, x21, x14
  add v12.2d, v21.2d, v19.2d
  ldr x21, [x3, #1272]
  smlal v12.2d, v16.2s, v11.2s
  add x10, x15, x10
  ldr q26, [x3, #416]
  ldr x15, [x3, #1224]
  smlal2 v9.2d, v1.4s, v11.4s
  add x13, x22, x13
  add v31.2d, v24.2d, v27.2d
  ldr x22, [x3, #1256]
  smlal v31.2d, v16.2s, v8.2s
  sub x15, x21, x15
  smlal2 v10.2d, v16.4s, v6.4s
  ldr x21, [x3, #1208]
  add v28.2d, v15.2d, v22.2d
  sub x7, x22, x7
  smlal v28.2d, v1.2s, v13.2s
  ldr x22, [x3, #1200]
  smlal2 v12.2d, v16.4s, v11.4s
  add x21, x21, x25
  str q30, [x3, #288]
  ldr x23, [x3, #1192]
  add v30.2d, v26.2d, v14.2d
  add x17, x22, x17
  smlal v30.2d, v16.2s, v13.2s
  ldr x22, [x3, #1184]
  smlal2 v31.2d, v16.4s, v8.4s
  add x23, x23, x24
  ldr q26, [x3, #304]
  ldr x24, [x3, #1248]
  add v17.2d, v17.2d, v26.2d
  add x4, x22, x4
  smlal2 v28.2d, v1.4s, v8.4s
  ldr x22, [x3, #1240]
  smlal2 v17.2d, v1.4s, v13.4s
  sub x6, x6, x24
  ldr q1, [x3, #400]
  sub x20, x22, x20
  add v18.2d, v18.2d, v1.2d
  lsl x22, x15, #12
  smlal2 v30.2d, v16.4s, v13.4s
  madd x5, x15, x7, x5
  smlal v5.2d, v2.2s, v6.2s
  smulh x24, x22, x7
  ldr q16, [x3, #384]
  add x8, x8, x24
  add v20.2d, v20.2d, v16.2d
  madd x15, x15, x20, x16
  smlal v9.2d, v2.2s, v11.2s
  smulh x16, x22, x20
  smlal v28.2d, v2.2s, v8.2s
  add x16, x19, x16
  str q7, [x3, #448]
  ldr x19, [x3, #1064]
  ldr q7, [x3, #368]
  lsl x22, x6, #12
  add v21.2d, v21.2d, v7.2d
  ldr x24, [x3, #1072]
  smlal v17.2d, v2.2s, v13.2s
  madd x15, x6, x7, x15
  smlal v12.2d, v29.2s, v6.2s
  smulh x7, x22, x7
  str q19, [x3, #464]
  add x7, x16, x7
  ldr q19, [x3, #320]
  ldr x16, [x3, #1080]
  add v23.2d, v23.2d, v19.2d
  madd x6, x6, x20, x11
  smlal v31.2d, v29.2s, v11.2s
  ldr x11, [x3, #1056]
  smlal v30.2d, v29.2s, v8.2s
  smulh x20, x22, x20
  str q25, [x3, #480]
  ldr x22, [x3, #1088]
  ldr q25, [x3, #352]
  add x9, x9, x20
  add v24.2d, v24.2d, v25.2d
  ldr x20, [x3, #1096]
  smlal v18.2d, v29.2s, v13.2s
  lsl x25, x19, #4
  smlal2 v9.2d, v2.4s, v6.4s
  sub x19, x24, x19, lsl #52
  str q22, [x3, #496]
  add x19, x19, x16, lsl #4
  ldr q22, [x3, #336]
  sub x11, x11, x16, lsl #52
  add v15.2d, v15.2d, v22.2d
  ldr x16, [x3, #1104]
  smlal2 v28.2d, v2.4s, v11.4s
  add x11, x11, x22, lsl #4
  smlal2 v17.2d, v2.4s, v8.4s
  sub x20, x20, x22, lsl #52
  smlal2 v20.2d, v2.4s, v13.4s
  ldr x22, [x3, #1112]
  smlal2 v12.2d, v29.4s, v6.4s
  add x20, x20, x16, lsl #4
  ext v2.16b, v4.16b, v4.16b, #8
  sub x16, x22, x16, lsl #52
  smlal2 v31.2d, v29.4s, v11.4s
  add x16, x16, x4, lsl #4
  smlal2 v30.2d, v29.4s, v8.4s
  sub x4, x23, x4, lsl #52
  str q27, [x3, #512]
  add x4, x4, x13, lsl #4
  ext v27.16b, v3.16b, v3.16b, #8
  sub x10, x10, x13, lsl #52
  smlal2 v18.2d, v29.4s, v13.4s
  add x10, x10, x9, lsl #4
  smlal v9.2d, v4.2s, v6.2s
  sub x6, x6, x9, lsl #52
  ssra v22.2d, v25.2d, #24
  add x6, x6, x7, lsl #4
  smlal v28.2d, v4.2s, v11.2s
  ldr x9, [x3, #1176]
  smlal v17.2d, v4.2s, v8.2s
  sub x7, x15, x7, lsl #52
  shl v25.2d, v25.2d, #40
  ldr x13, [x3, #1168]
  smlal v20.2d, v4.2s, v13.2s
  add x7, x7, x8, lsl #4
  smlal v31.2d, v2.2s, v6.2s
  ldr x15, [x3, #1160]
  shl v29.2d, v7.2d, #40
  sub x5, x5, x8, lsl #52
  smlal v30.2d, v2.2s, v11.2s
  ldr x8, [x3, #1152]
  smlal v18.2d, v2.2s, v8.2s
  add x5, x5, x17, lsl #4
  str q22, [x3, #336]
  ldr x22, [x3, #1144]
  shl v22.2d, v1.2d, #40
  sub x17, x21, x17, lsl #52
  smlal v21.2d, v2.2s, v13.2s
  ldr x21, [x3, #1128]
  smlal2 v28.2d, v4.4s, v6.4s
  add x17, x17, x14, lsl #4
  usra v19.2d, v25.2d, #16
  ldr x23, [x3, #1120]
  smlal2 v17.2d, v4.4s, v11.4s
  sub x12, x12, x14, lsl #52
  smlal2 v20.2d, v4.4s, v8.4s
  ldr x14, [x3, #1136]
  usra v16.2d, v29.2d, #16
  add x12, x12, x9, lsl #4
  smlal2 v23.2d, v4.4s, v13.4s
  sub x9, x13, x9, lsl #52
  smlal2 v31.2d, v2.4s, v6.4s
  add x9, x9, x15, lsl #4
  usra v26.2d, v22.2d, #16
  sub x8, x8, x15, lsl #52
  smlal2 v30.2d, v2.4s, v11.4s
  mov x13, #0xffffffffffff
  ldr q4, [x3, #416]
  add x8, x8, x22, lsl #4
  smlal2 v18.2d, v2.4s, v8.4s
  sub x15, x21, x22, lsl #52
  ssra v19.2d, v7.2d, #24
  add x15, x15, x23, lsl #4
  smlal2 v21.2d, v2.4s, v13.4s
  sub x14, x14, x23, lsl #52
  smlal v28.2d, v3.2s, v6.2s
  add x4, x4, x25, asr #16
  ssra v16.2d, v1.2d, #24
  add x10, x10, x25
  smlal v17.2d, v3.2s, v11.2s
  lsl x21, x25, #32
  smlal v20.2d, v3.2s, v8.2s
  ldr x22, [x3, #240]
  ssra v26.2d, v4.2d, #24
  and x21, x21, x13
  smlal v23.2d, v3.2s, v13.2s
  add x10, x10, x21
  smlal v30.2d, v27.2s, v6.2s
  add x10, x10, x19, asr #16
  shl v1.2d, v4.2d, #40
  add x6, x6, x19
  smlal v18.2d, v27.2s, v11.2s
  lsl x21, x19, #32
  smlal v21.2d, v27.2s, v8.2s
  and x21, x21, x13
  shl v2.2d, v31.2d, #40
  add x6, x6, x21
  smlal v24.2d, v27.2s, v13.2s
  add x7, x7, x22
  smlal2 v17.2d, v3.4s, v6.4s
  ldr x21, [x3, #208]
  shl v4.2d, v12.2d, #40
  add x7, x7, x25
  smlal2 v20.2d, v3.4s, v11.4s
  add x7, x7, x11
  smlal2 v23.2d, v3.4s, v8.4s
  sub x22, x11, x25
  shl v7.2d, v10.2d, #40
  add x22, x22, x7, asr #32
  smlal2 v15.2d, v3.4s, v13.4s
  bfi x7, x22, #32, #32
  smlal2 v30.2d, v27.4s, v6.4s
  and x7, x7, x13
  usra v9.2d, v2.2d, #16
  add x6, x6, x22, asr #16
  smlal2 v18.2d, v27.4s, v11.4s
  add x5, x5, x21
  smlal2 v21.2d, v27.4s, v8.4s
  ldr x21, [x3, #176]
  usra v5.2d, v4.2d, #16
  add x5, x5, x19
  smlal2 v24.2d, v27.4s, v13.4s
  add x5, x5, x20
  usra v0.2d, v7.2d, #16
  sub x19, x20, x19
  ssra v9.2d, v12.2d, #24
  add x19, x19, x5, asr #32
  ssra v5.2d, v10.2d, #24
  bfi x5, x19, #32, #32
  usra v15.2d, v1.2d, #16
  and x5, x5, x13
  shl v1.2d, v21.2d, #40
  add x7, x7, x19, asr #16
  shl v2.2d, v24.2d, #40
  add x17, x17, x21
  ssra v15.2d, v24.2d, #24
  ldr x19, [x3, #144]
  usra v20.2d, v1.2d, #16
  add x17, x17, x11
  usra v23.2d, v2.2d, #16
  add x17, x17, x16
  shl v1.2d, v18.2d, #40
  sub x11, x16, x11
  ssra v20.2d, v18.2d, #24
  add x11, x11, x17, asr #32
  ldr q2, [x3, #512]
  bfi x17, x11, #32, #32
  ssra v23.2d, v21.2d, #24
  and x17, x17, x13
  usra v17.2d, v1.2d, #16
  add x5, x5, x11, asr #16
  ldr q1, [x3, #496]
  add x11, x12, x19
  shl v3.2d, v30.2d, #40
  ldr x12, [x3, #112]
  ldr q4, [x3, #480]
  add x11, x11, x20
  ssra v0.2d, v14.2d, #24
  add x11, x11, x4
  ldr q6, [x3, #464]
  sub x19, x4, x20
  ssra v17.2d, v30.2d, #24
  add x19, x19, x11, asr #32
  usra v28.2d, v3.2d, #16
  bfi x11, x19, #32, #32
  shl v3.2d, v14.2d, #40
  and x11, x11, x13
  ldr q7, [x3, #448]
  add x17, x17, x19, asr #16
  shl v8.2d, v2.2d, #40
  add x9, x9, x12
  ldr q10, [x3, #288]
  ldr x12, [x3, #80]
  ssra v28.2d, v31.2d, #24
  add x9, x9, x16
  usra v1.2d, v3.2d, #16
  add x9, x9, x10
  usra v4.2d, v8.2d, #16
  sub x16, x10, x16
  ldr q3, [x3, #432]
  add x16, x16, x9, asr #32
  shl v8.2d, v6.2d, #40
  bfi x9, x16, #32, #32
  ldr q11, [x3, #336]
  and x9, x9, x13
  ssra v1.2d, v2.2d, #24
  add x11, x11, x16, asr #16
  ssra v4.2d, v6.2d, #24
  add x8, x8, x12
  usra v7.2d, v8.2d, #16
  ldr x12, [x3, #48]
  shl v2.2d, v10.2d, #40
  add x8, x8, x4
  FASTP_ADR x27, Lgo_i128_0000ffffffffffff0000ffffffffffff
  ldr q6, [x27]
  add x8, x8, x6
  ssra v7.2d, v10.2d, #24
  mov x16, xzr
  ldr q8, [x3, #224]
  sub x4, x6, x4
  usra v3.2d, v2.2d, #16
  add x4, x4, x8, asr #32
  ssra v23.2d, v11.2d, #16
  bfi x8, x4, #32, #32
  add v2.2d, v20.2d, v11.2d
  and x8, x8, x13
  shl v10.2d, v11.2d, #32
  add x4, x9, x4, asr #16
  add v12.2d, v17.2d, v19.2d
  ldr x9, [x3, #16]
  shl v13.2d, v19.2d, #32
  add x12, x15, x12
  and v10.16b, v10.16b, v6.16b
  add x12, x12, x10
  add v8.2d, v28.2d, v8.2d
  mov x15, xzr
  ldr q14, [x3, #192]
  sub x10, x16, x10
  and v13.16b, v13.16b, v6.16b
  add x10, x10, x12, asr #32
  add v2.2d, v2.2d, v10.2d
  bfi x12, x10, #32, #32
  add v8.2d, v8.2d, v11.2d
  and x12, x12, x13
  add v10.2d, v12.2d, v13.2d
  add x8, x8, x10, asr #16
  ldr q12, [x3, #160]
  ldr x10, [x3, #1472]
  ssra v2.2d, v19.2d, #16
  add x9, x14, x9
  add v8.2d, v8.2d, v16.2d
  add x9, x9, x6
  sub v11.2d, v16.2d, v11.2d
  sub x6, x15, x6
  add v9.2d, v9.2d, v14.2d
  add x6, x6, x9, asr #32
  sub v13.2d, v26.2d, v19.2d
  bfi x9, x6, #32, #32
  ssra v11.2d, v8.2d, #32
  and x9, x9, x13
  add v9.2d, v9.2d, v19.2d
  add x6, x12, x6, asr #16
  add v5.2d, v5.2d, v12.2d
  str x9, [x10]
  trn1 v8.4s, v8.4s, v11.4s
  str x6, [x10, #5440]
  ssra v10.2d, v11.2d, #16
  str x8, [x10, #10880]
  add v9.2d, v9.2d, v26.2d
  str x4, [x10, #16320]
  and v8.16b, v8.16b, v6.16b
  str x11, [x10, #21760]
  add v5.2d, v5.2d, v16.2d
  str x17, [x10, #27200]
  ldr q11, [x3, #128]
  str x5, [x10, #32640]
  ssra v13.2d, v9.2d, #32
  add x27, x10, #0x8, lsl #12
  str x7, [x27, #5312]
  sub v12.2d, v15.2d, v16.2d
  add v5.2d, v5.2d, v15.2d
  trn1 v9.4s, v9.4s, v13.4s
  ssra v8.2d, v13.2d, #16
  ssra v12.2d, v5.2d, #32
  and v9.16b, v9.16b, v6.16b
  ldr q13, [x3, #96]
  add v0.2d, v0.2d, v11.2d
  trn1 v5.4s, v5.4s, v12.4s
  ssra v9.2d, v12.2d, #16
  add v0.2d, v0.2d, v26.2d
  ldr q11, [x3, #64]
  and v5.16b, v5.16b, v6.16b
  sub v12.2d, v23.2d, v26.2d
  add v0.2d, v0.2d, v23.2d
  add v1.2d, v1.2d, v13.2d
  sub v13.2d, v2.2d, v15.2d
  ssra v12.2d, v0.2d, #32
  add v1.2d, v1.2d, v15.2d
  add v4.2d, v4.2d, v11.2d
  trn1 v0.4s, v0.4s, v12.4s
  ssra v5.2d, v12.2d, #16
  add v1.2d, v1.2d, v2.2d
  and v0.16b, v0.16b, v6.16b
  add v4.2d, v4.2d, v23.2d
  ldr q11, [x3, #32]
  ssra v13.2d, v1.2d, #32
  sub v12.2d, v10.2d, v23.2d
  add v4.2d, v4.2d, v10.2d
  trn1 v1.4s, v1.4s, v13.4s
  ssra v0.2d, v13.2d, #16
  ssra v12.2d, v4.2d, #32
  ldr q13, [x3]
  and v1.16b, v1.16b, v6.16b
  add v7.2d, v7.2d, v11.2d
  trn1 v4.4s, v4.4s, v12.4s
  ssra v1.2d, v12.2d, #16
  add v7.2d, v7.2d, v2.2d
  and v4.16b, v4.16b, v6.16b
  FASTP_ADR x27, Lgo_zeros
  ldr q11, [x27]
  add v3.2d, v3.2d, v13.2d
  FASTP_ADR x27, Lgo_zeros
  ldr q12, [x27]
  sub v2.2d, v11.2d, v2.2d
  add v3.2d, v3.2d, v10.2d
  sub v10.2d, v12.2d, v10.2d
  ssra v2.2d, v7.2d, #32
  ssra v10.2d, v3.2d, #32
  trn1 v7.4s, v7.4s, v2.4s
  ssra v4.2d, v2.2d, #16
  trn1 v2.4s, v3.4s, v10.4s
  and v3.16b, v7.16b, v6.16b
  and v2.16b, v2.16b, v6.16b
  ssra v3.2d, v10.2d, #16
  str q2, [x0]
  str q3, [x0, #5440]
  str q4, [x0, #10880]
  str q1, [x0, #16320]
  str q0, [x0, #21760]
  str q5, [x0, #27200]
  str q9, [x0, #32640]
  str q8, [x0, #38080]
  ret
  udf #0
  udf #0
Lgo_three384_local:
  ldr x4, [x3, #1488]
  cbnz x4, Lgo_three384_local_0
  b Lgo_three384neon_local
Lgo_three384_local_0:
  ptrue p0.d, vl2
  ldr q0, [x2, #32640]
  ldr x4, [x2, #21776]
  ldr x5, [x1, #21776]
  ldr q1, [x1, #32640]
  ldr x6, [x1, #27216]
  ldr q2, [x2, #38080]
  ldr x7, [x1, #32656]
  ldr q3, [x1, #38080]
  add x27, x1, #0x8, lsl #12
  ldr x8, [x27, #5328]
  ldr q4, [x2, #21760]
  lsl x9, x4, #12
  ldr q5, [x2, #27200]
  mul x10, x4, x5
  shl v6.2d, v0.2d, #12
  ldr x11, [x2, #27216]
  mul z7.d, z0.d, z1.d
  smulh x12, x9, x5
  mul x13, x4, x6
  shl v8.2d, v2.2d, #12
  smulh x14, x9, x6
  mul z9.d, z0.d, z3.d
  mul x15, x4, x7
  shl v10.2d, v4.2d, #12
  smulh x16, x9, x7
  ldr q11, [x1, #21760]
  mul x17, x4, x8
  shl v12.2d, v5.2d, #12
  smulh x9, x9, x8
  mul z13.d, z2.d, z3.d
  lsl x19, x11, #12
  sqrdmulh z14.d, z6.d, z1.d
  madd x13, x11, x5, x13
  smulh x20, x19, x5
  ldr q15, [x1, #27200]
  add x14, x14, x20
  sqrdmulh z6.d, z6.d, z3.d
  madd x15, x11, x6, x15
  sqrdmulh z16.d, z8.d, z3.d
  ldr x20, [x2, #32656]
  mla z9.d, p0/m, z2.d, z1.d
  smulh x21, x19, x6
  sub v17.2d, v4.2d, v0.2d
  add x16, x16, x21
  sub v18.2d, v1.2d, v11.2d
  madd x17, x11, x7, x17
  mul z19.d, z4.d, z11.d
  smulh x21, x19, x7
  add x9, x9, x21
  sub v20.2d, v5.2d, v2.2d
  mul x21, x11, x8
  sub v21.2d, v3.2d, v15.2d
  smulh x19, x19, x8
  sqrdmulh z22.d, z10.d, z11.d
  lsl x22, x20, #12
  sqrdmlah z6.d, z8.d, z1.d
  madd x15, x20, x5, x15
  ldr q8, [x2, #10880]
  smulh x23, x22, x5
  shl v23.2d, v17.2d, #12
  add x16, x16, x23
  mul z24.d, z4.d, z15.d
  madd x17, x20, x6, x17
  add x27, x2, #0x8, lsl #12
  ldr x23, [x27, #5328]
  shl v25.2d, v20.2d, #12
  smulh x24, x22, x6
  sqrdmulh z10.d, z10.d, z15.d
  add x9, x9, x24
  ldr q26, [x1, #10880]
  madd x21, x20, x7, x21
  mla z7.d, p0/m, z5.d, z15.d
  smulh x24, x22, x7
  sqrdmlah z14.d, z12.d, z15.d
  add x19, x19, x24
  mla z24.d, p0/m, z5.d, z11.d
  mul x24, x20, x8
  shl v27.2d, v8.2d, #12
  smulh x22, x22, x8
  lsl x25, x23, #12
  ldr q28, [x1, #16320]
  madd x17, x23, x5, x17
  sqrdmlah z10.d, z12.d, z11.d
  smulh x20, x25, x5
  ldr q12, [x2, #16320]
  add x9, x9, x20
  add v29.2d, v7.2d, v19.2d
  madd x20, x23, x6, x21
  ldr q30, [x2]
  smulh x21, x25, x6
  add v7.2d, v7.2d, v13.2d
  add x19, x19, x21
  mul z31.d, z8.d, z26.d
  madd x21, x23, x7, x24
  smulh x24, x25, x7
  add v3.2d, v14.2d, v22.2d
  add x22, x22, x24
  add v14.2d, v14.2d, v16.2d
  mul x24, x23, x8
  sqrdmulh z2.d, z27.d, z26.d
  smulh x25, x25, x8
  mul z1.d, z8.d, z28.d
  ldr x8, [x2, #16]
  shl v0.2d, v12.2d, #12
  lsl x23, x8, #12
  shl v15.2d, v30.2d, #12
  ldr x7, [x1, #16]
  add v5.2d, v9.2d, v24.2d
  mul x6, x8, x7
  smulh x11, x23, x7
  mla z29.d, p0/m, z17.d, z18.d
  ldr x5, [x1, #5456]
  add v11.2d, v6.2d, v10.2d
  mul x4, x8, x5
  sqrdmlah z3.d, z23.d, z18.d
  str x25, [x3, #1056]
  ldr q4, [x2, #5440]
  smulh x25, x23, x5
  str q16, [x3, #288]
  str x24, [x3, #1064]
  shl v16.2d, v4.2d, #12
  ldr x24, [x1, #10896]
  mla z7.d, p0/m, z20.d, z21.d
  str x22, [x3, #1072]
  mul x22, x8, x24
  mla z5.d, p0/m, z17.d, z21.d
  str x21, [x3, #1080]
  sqrdmlah z11.d, z23.d, z21.d
  smulh x21, x23, x24
  sqrdmlah z14.d, z25.d, z21.d
  str x19, [x3, #1088]
  ldr q17, [x1]
  ldr x19, [x1, #16336]
  sqrdmulh z21.d, z27.d, z28.d
  str x20, [x3, #1096]
  mla z1.d, p0/m, z12.d, z26.d
  mul x20, x8, x19
  mla z5.d, p0/m, z20.d, z18.d
  smulh x23, x23, x19
  sqrdmlah z11.d, z25.d, z18.d
  ldr x8, [x2, #5456]
  str x9, [x3, #1104]
  mul z18.d, z12.d, z28.d
  lsl x9, x8, #12
  ldr q20, [x1, #5440]
  madd x4, x8, x7, x4
  sqrdmlah z21.d, z0.d, z26.d
  str x17, [x3, #1112]
  sqrdmulh z0.d, z0.d, z28.d
  smulh x17, x9, x7
  mul z23.d, z30.d, z17.d
  add x17, x25, x17
  add v24.2d, v24.2d, v1.2d
  madd x22, x8, x5, x22
  sqrdmulh z25.d, z15.d, z17.d
  smulh x25, x9, x5
  add x21, x21, x25
  sub v27.2d, v30.2d, v8.2d
  madd x20, x8, x24, x20
  sub v8.2d, v26.2d, v17.2d
  smulh x25, x9, x24
  mul z26.d, z30.d, z20.d
  add x23, x23, x25
  add v29.2d, v29.2d, v18.2d
  madd x10, x8, x19, x10
  sub v30.2d, v4.2d, v12.2d
  smulh x9, x9, x19
  sqrdmulh z15.d, z15.d, z20.d
  add x9, x12, x9
  add v10.2d, v10.2d, v21.2d
  ldr x12, [x2, #10896]
  lsl x25, x12, #12
  sub v12.2d, v28.2d, v20.2d
  madd x22, x12, x7, x22
  mla z31.d, p0/m, z4.d, z20.d
  smulh x8, x25, x7
  add v3.2d, v3.2d, v0.2d
  add x8, x21, x8
  shl v28.2d, v27.2d, #12
  madd x20, x12, x5, x20
  sqrdmlah z2.d, z16.d, z20.d
  smulh x21, x25, x5
  shl v20.2d, v30.2d, #12
  add x21, x23, x21
  mla z26.d, p0/m, z4.d, z17.d
  madd x10, x12, x24, x10
  smulh x23, x25, x24
  sqrdmlah z15.d, z16.d, z17.d
  add x9, x9, x23
  add v16.2d, v31.2d, v23.2d
  madd x13, x12, x19, x13
  add v18.2d, v31.2d, v18.2d
  smulh x23, x25, x19
  add v31.2d, v2.2d, v25.2d
  add x14, x14, x23
  add v0.2d, v2.2d, v0.2d
  ldr x23, [x2, #16336]
  add v1.2d, v1.2d, v26.2d
  lsl x25, x23, #12
  add v2.2d, v19.2d, v18.2d
  madd x20, x23, x7, x20
  smulh x12, x25, x7
  mla z16.d, p0/m, z27.d, z8.d
  add x12, x21, x12
  add v18.2d, v21.2d, v15.2d
  madd x10, x23, x5, x10
  add v0.2d, v22.2d, v0.2d
  smulh x21, x25, x5
  sqrdmlah z31.d, z28.d, z8.d
  add x9, x9, x21
  ldr q19, [x3, #288]
  madd x13, x23, x24, x13
  add v21.2d, v24.2d, v26.2d
  smulh x21, x25, x24
  add v22.2d, v10.2d, v15.2d
  add x14, x14, x21
  madd x15, x23, x19, x15
  mla z1.d, p0/m, z27.d, z12.d
  smulh x21, x25, x19
  add v24.2d, v24.2d, v9.2d
  add x16, x16, x21
  add v10.2d, v10.2d, v6.2d
  ldr x21, [x3, #1112]
  sqrdmlah z18.d, z28.d, z12.d
  add x25, x10, x6
  ldr q27, [x2]
  str x6, [x3, #1120]
  add v28.2d, v29.2d, v13.2d
  add x6, x9, x11
  str q26, [x3, #304]
  str x11, [x3, #1128]
  add x11, x13, x4
  add v26.2d, v3.2d, v19.2d
  str x4, [x3, #1136]
  mla z2.d, p0/m, z30.d, z12.d
  add x4, x14, x17
  add v29.2d, v29.2d, v16.2d
  str x17, [x3, #1144]
  ldr q19, [x2, #21760]
  add x17, x15, x22
  sub v19.2d, v27.2d, v19.2d
  str x22, [x3, #1152]
  sqrdmlah z0.d, z20.d, z12.d
  add x22, x16, x8
  ldr q12, [x1, #21760]
  str x8, [x3, #1160]
  add x8, x21, x20
  add v3.2d, v3.2d, v31.2d
  ldr x21, [x3, #1104]
  sub v12.2d, v12.2d, v17.2d
  str x20, [x3, #1168]
  ldr q17, [x2, #27200]
  add x20, x21, x12
  sub v4.2d, v4.2d, v17.2d
  ldr x21, [x3, #1096]
  ldr q17, [x1, #27200]
  add x10, x10, x21
  ldr q27, [x1, #5440]
  ldr x21, [x3, #1088]
  sub v17.2d, v17.2d, v27.2d
  add x9, x9, x21
  ldr x21, [x3, #1080]
  mla z1.d, p0/m, z30.d, z8.d
  add x13, x13, x21
  ldr q27, [x2, #10880]
  ldr x21, [x3, #1072]
  ldr q30, [x2, #32640]
  add x14, x14, x21
  sub v27.2d, v27.2d, v30.2d
  ldr x21, [x3, #1064]
  ldr q30, [x1, #32640]
  add x15, x15, x21
  str q16, [x3, #320]
  ldr x21, [x3, #1056]
  ldr q16, [x1, #10880]
  add x16, x16, x21
  sub v16.2d, v30.2d, v16.2d
  ldr x21, [x2, #16]
  str x12, [x3, #1176]
  sqrdmlah z18.d, z20.d, z8.d
  ldr x12, [x2, #21776]
  ldr q8, [x2, #16320]
  sub x12, x21, x12
  ldr q20, [x2, #38080]
  ldr x21, [x1, #21776]
  sub v8.2d, v8.2d, v20.2d
  sub x7, x21, x7
  ldr q20, [x1, #38080]
  ldr x21, [x2, #5456]
  ldr q30, [x1, #16320]
  str x16, [x3, #1184]
  sub v20.2d, v20.2d, v30.2d
  ldr x16, [x2, #27216]
  sub x16, x21, x16
  add v30.2d, v2.2d, v23.2d
  ldr x21, [x1, #27216]
  add v2.2d, v2.2d, v7.2d
  sub x5, x21, x5
  str q23, [x3, #336]
  ldr x21, [x2, #10896]
  mul z23.d, z19.d, z12.d
  str x15, [x3, #1192]
  str q15, [x3, #352]
  ldr x15, [x2, #32656]
  add v15.2d, v0.2d, v25.2d
  sub x15, x21, x15
  add v0.2d, v0.2d, v14.2d
  ldr x21, [x1, #32656]
  sub x21, x21, x24
  str q25, [x3, #368]
  add x27, x2, #0x8, lsl #12
  ldr x24, [x27, #5328]
  mul z25.d, z27.d, z16.d
  sub x23, x23, x24
  str q31, [x3, #384]
  add x27, x1, #0x8, lsl #12
  ldr x24, [x27, #5328]
  shl v31.2d, v27.2d, #12
  sub x19, x24, x19
  str q7, [x3, #400]
  lsl x24, x12, #12
  mul z7.d, z27.d, z20.d
  madd x25, x12, x7, x25
  str q9, [x3, #416]
  str x25, [x3, #1200]
  smulh x25, x24, x7
  shl v9.2d, v8.2d, #12
  add x6, x6, x25
  str q13, [x3, #432]
  madd x11, x12, x5, x11
  add v13.2d, v5.2d, v1.2d
  smulh x25, x24, x5
  str q1, [x3, #448]
  add x4, x4, x25
  mul z1.d, z8.d, z20.d
  madd x17, x12, x21, x17
  str q5, [x3, #464]
  smulh x25, x24, x21
  shl v5.2d, v19.2d, #12
  add x22, x22, x25
  madd x8, x12, x19, x8
  str q14, [x3, #480]
  smulh x12, x24, x19
  add v14.2d, v11.2d, v18.2d
  add x12, x20, x12
  str q18, [x3, #496]
  lsl x20, x16, #12
  mul z18.d, z19.d, z17.d
  madd x11, x16, x7, x11
  str q11, [x3, #512]
  smulh x24, x20, x7
  shl v11.2d, v4.2d, #12
  add x4, x4, x24
  str q6, [x3, #528]
  madd x17, x16, x5, x17
  smulh x24, x20, x5
  sqrdmulh z6.d, z31.d, z16.d
  add x22, x22, x24
  sqrdmulh z31.d, z31.d, z20.d
  madd x8, x16, x21, x8
  mla z7.d, p0/m, z8.d, z16.d
  smulh x24, x20, x21
  str q8, [x3, #544]
  add x12, x12, x24
  sqrdmulh z8.d, z9.d, z20.d
  madd x10, x16, x19, x10
  str q20, [x3, #560]
  smulh x16, x20, x19
  sqrdmulh z20.d, z5.d, z12.d
  add x9, x9, x16
  lsl x16, x15, #12
  sqrdmulh z5.d, z5.d, z17.d
  madd x17, x15, x7, x17
  sqrdmlah z31.d, z9.d, z16.d
  smulh x20, x16, x7
  mla z18.d, p0/m, z4.d, z12.d
  add x20, x22, x20
  add v9.2d, v30.2d, v23.2d
  madd x8, x15, x5, x8
  mla z25.d, p0/m, z4.d, z17.d
  smulh x22, x16, x5
  add v24.2d, v24.2d, v7.2d
  add x12, x12, x22
  sqrdmlah z6.d, z11.d, z17.d
  madd x10, x15, x21, x10
  smulh x22, x16, x21
  add v15.2d, v15.2d, v20.2d
  add x9, x9, x22
  sub v19.2d, v19.2d, v27.2d
  madd x13, x15, x19, x13
  sqrdmlah z5.d, z11.d, z12.d
  smulh x15, x16, x19
  sub v11.2d, v16.2d, v12.2d
  add x14, x14, x15
  add v12.2d, v28.2d, v1.2d
  lsl x15, x23, #12
  add v10.2d, v10.2d, v31.2d
  madd x8, x23, x7, x8
  add v16.2d, v26.2d, v8.2d
  smulh x7, x15, x7
  ldr x16, [x3, #1192]
  add v7.2d, v7.2d, v18.2d
  add x7, x12, x7
  add v18.2d, v21.2d, v18.2d
  madd x10, x23, x5, x10
  add v21.2d, v25.2d, v23.2d
  ldr x12, [x3, #1184]
  add v1.2d, v25.2d, v1.2d
  smulh x5, x15, x5
  add v20.2d, v6.2d, v20.2d
  ldr x22, [x3, #1056]
  add v6.2d, v6.2d, v8.2d
  add x5, x9, x5
  add v8.2d, v31.2d, v5.2d
  ldr x9, [x3, #1064]
  ldr q23, [x3, #544]
  madd x13, x23, x21, x13
  ldr x24, [x3, #1072]
  add v7.2d, v13.2d, v7.2d
  smulh x21, x15, x21
  ldr q13, [x3, #560]
  add x14, x14, x21
  add v21.2d, v29.2d, v21.2d
  ldr x21, [x3, #1080]
  add v1.2d, v2.2d, v1.2d
  madd x16, x23, x19, x16
  add v2.2d, v3.2d, v20.2d
  ldr x23, [x3, #1088]
  ldr q3, [x3, #288]
  smulh x15, x15, x19
  add v0.2d, v0.2d, v6.2d
  ldr x19, [x3, #1096]
  add x12, x12, x15
  add v6.2d, v14.2d, v8.2d
  ldr x15, [x3, #1104]
  ldr q8, [x3, #528]
  lsl x25, x22, #4
  add v5.2d, v22.2d, v5.2d
  sub x9, x9, x22, lsl #52
  sub v4.2d, v4.2d, v23.2d
  add x9, x9, x24, lsl #4
  sub v13.2d, v13.2d, v17.2d
  sub x21, x21, x24, lsl #52
  ldr q14, [x3, #480]
  ldr x22, [x3, #1112]
  mla z21.d, p0/m, z19.d, z11.d
  add x21, x21, x23, lsl #4
  sub x19, x19, x23, lsl #52
  shl v17.2d, v19.2d, #12
  add x19, x19, x15, lsl #4
  ldr q20, [x3, #512]
  sub x15, x22, x15, lsl #52
  shl v22.2d, v3.2d, #3
  add x15, x15, x12, lsl #4
  shl v3.2d, v3.2d, #51
  sub x12, x16, x12, lsl #52
  shl v23.2d, v8.2d, #51
  add x12, x12, x14, lsl #4
  ldr q25, [x3, #432]
  sub x13, x13, x14, lsl #52
  mla z7.d, p0/m, z19.d, z13.d
  add x13, x13, x5, lsl #4
  sub x5, x10, x5, lsl #52
  ldr q19, [x3, #416]
  ldr x10, [x3, #1200]
  shl v26.2d, v4.2d, #12
  add x5, x5, x7, lsl #4
  shl v27.2d, v14.2d, #51
  ldr x14, [x3, #1176]
  ldr q28, [x3, #400]
  sub x7, x8, x7, lsl #52
  sqrdmlah z2.d, z17.d, z11.d
  ldr x8, [x3, #1168]
  shl v29.2d, v20.2d, #51
  add x7, x7, x20, lsl #4
  shl v30.2d, v16.2d, #51
  ldr x16, [x3, #1160]
  sub x17, x17, x20, lsl #52
  sqrdmlah z6.d, z17.d, z13.d
  ldr x20, [x3, #1152]
  ldr q17, [x3, #464]
  add x17, x17, x4, lsl #4
  sub v3.2d, v25.2d, v3.2d
  ldr x22, [x3, #1144]
  sub v19.2d, v19.2d, v23.2d
  sub x4, x11, x4, lsl #52
  mla z1.d, p0/m, z4.d, z13.d
  ldr x11, [x3, #1136]
  sub v23.2d, v28.2d, v27.2d
  add x4, x4, x6, lsl #4
  shl v25.2d, v10.2d, #51
  ldr x23, [x3, #1128]
  sub x6, x10, x6, lsl #52
  sqrdmlah z0.d, z26.d, z13.d
  ldr x10, [x3, #1120]
  sub v13.2d, v17.2d, v29.2d
  add x6, x6, x14, lsl #4
  sub v12.2d, v12.2d, v30.2d
  sub x8, x8, x14, lsl #52
  mla z7.d, p0/m, z4.d, z11.d
  add x8, x8, x16, lsl #4
  adr z3.d, [z3.d, z8.d, lsl #3]
  sub x14, x20, x16, lsl #52
  adr z4.d, [z19.d, z14.d, lsl #3]
  mov x16, #0xffffffffffff
  adr z8.d, [z23.d, z20.d, lsl #3]
  add x14, x14, x22, lsl #4
  sub x11, x11, x22, lsl #52
  sub v14.2d, v24.2d, v25.2d
  add x11, x11, x23, lsl #4
  sqrdmlah z6.d, z26.d, z11.d
  sub x10, x10, x23, lsl #52
  ldr q11, [x3, #496]
  add x12, x12, x25, asr #16
  adr z13.d, [z13.d, z16.d, lsl #3]
  add x13, x13, x25
  adr z10.d, [z12.d, z10.d, lsl #3]
  lsl x20, x25, #32
  shl v12.2d, v2.2d, #51
  ldr x22, [x3, #240]
  shl v16.2d, v5.2d, #51
  and x20, x20, x16
  add x13, x13, x20
  adr z14.d, [z14.d, z0.d, lsl #3]
  add x13, x13, x9, asr #16
  shl v0.2d, v0.2d, #51
  add x5, x5, x9
  ldr q17, [x3, #448]
  lsl x20, x9, #32
  shl v19.2d, v15.2d, #51
  and x20, x20, x16
  shl v20.2d, v11.2d, #51
  add x5, x5, x20
  sub v12.2d, v21.2d, v12.2d
  add x7, x7, x22
  sub v16.2d, v18.2d, v16.2d
  ldr x20, [x3, #208]
  sub v0.2d, v1.2d, v0.2d
  add x7, x7, x25
  add x7, x7, x21
  shl v1.2d, v6.2d, #51
  sub x22, x21, x25
  ldr q18, [x3, #384]
  add x22, x22, x7, asr #32
  sub v9.2d, v9.2d, v19.2d
  bfi x7, x22, #32, #32
  sub v17.2d, v17.2d, v20.2d
  and x7, x7, x16
  ldr q19, [x3, #352]
  add x5, x5, x22, asr #16
  adr z5.d, [z12.d, z5.d, lsl #3]
  add x17, x17, x20
  adr z12.d, [z16.d, z15.d, lsl #3]
  ldr x20, [x3, #176]
  add x17, x17, x9
  ldr q15, [x3, #368]
  add x17, x17, x19
  adr z0.d, [z0.d, z6.d, lsl #3]
  sub x9, x19, x9
  sub v1.2d, v7.2d, v1.2d
  add x9, x9, x17, asr #32
  adr z6.d, [z9.d, z11.d, lsl #3]
  bfi x17, x9, #32, #32
  ldr q7, [x3, #320]
  and x17, x17, x16
  adr z9.d, [z17.d, z18.d, lsl #3]
  add x7, x7, x9, asr #16
  ldr q11, [x3, #304]
  add x4, x4, x20
  ldr x9, [x3, #144]
  shl v16.2d, v18.2d, #51
  add x4, x4, x21
  ldr q17, [x3, #336]
  add x4, x4, x15
  shl v18.2d, v19.2d, #51
  sub x20, x15, x21
  adr z1.d, [z1.d, z2.d, lsl #3]
  add x20, x20, x4, asr #32
  shl v2.2d, v15.2d, #51
  bfi x4, x20, #32, #32
  FASTP_ADR x27, Lgo_i128_0000ffffffffffff0000ffffffffffff
  ldr q20, [x27]
  and x4, x4, x16
  ssra v10.2d, v22.2d, #16
  add x17, x17, x20, asr #16
  add x6, x6, x9
  sub v7.2d, v7.2d, v16.2d
  ldr x9, [x3, #112]
  sub v11.2d, v11.2d, v18.2d
  add x6, x6, x19
  ldr q16, [x3, #224]
  add x6, x6, x12
  sub v2.2d, v17.2d, v2.2d
  sub x19, x12, x19
  add v14.2d, v14.2d, v22.2d
  add x19, x19, x6, asr #32
  shl v17.2d, v22.2d, #32
  bfi x6, x19, #32, #32
  ldr q18, [x3, #192]
  and x6, x6, x16
  add x4, x4, x19, asr #16
  add v0.2d, v0.2d, v3.2d
  add x8, x8, x9
  adr z7.d, [z7.d, z19.d, lsl #3]
  ldr x9, [x3, #80]
  adr z11.d, [z11.d, z15.d, lsl #3]
  add x8, x8, x15
  shl v15.2d, v3.2d, #32
  add x8, x8, x13
  add v1.2d, v1.2d, v16.2d
  sub x15, x13, x15
  ldr q16, [x3, #160]
  add x15, x15, x8, asr #32
  and v17.16b, v17.16b, v20.16b
  bfi x8, x15, #32, #32
  and x8, x8, x16
  sub v19.2d, v4.2d, v22.2d
  add x6, x6, x15, asr #16
  add v5.2d, v5.2d, v18.2d
  add x9, x14, x9
  sub v18.2d, v8.2d, v3.2d
  ldr x14, [x3, #48]
  and v15.16b, v15.16b, v20.16b
  add x9, x9, x12
  add v1.2d, v1.2d, v22.2d
  add x9, x9, x5
  add v14.2d, v14.2d, v17.2d
  mov x15, xzr
  add v12.2d, v12.2d, v16.2d
  sub x12, x5, x12
  add x12, x12, x9, asr #32
  ldr q16, [x3, #128]
  bfi x9, x12, #32, #32
  add v5.2d, v5.2d, v3.2d
  and x9, x9, x16
  sub v17.2d, v13.2d, v4.2d
  add x8, x8, x12, asr #16
  add v0.2d, v0.2d, v15.2d
  ldr x12, [x3, #16]
  add v1.2d, v1.2d, v4.2d
  add x11, x11, x14
  ssra v14.2d, v3.2d, #16
  add x11, x11, x13
  add v3.2d, v12.2d, v4.2d
  mov x14, xzr
  sub x13, x15, x13
  add v4.2d, v5.2d, v8.2d
  add x13, x13, x11, asr #32
  add v5.2d, v6.2d, v16.2d
  bfi x11, x13, #32, #32
  ssra v19.2d, v1.2d, #32
  and x11, x11, x16
  ldr q6, [x3, #96]
  add x9, x9, x13, asr #16
  sub v12.2d, v10.2d, v8.2d
  ldr x13, [x3, #1472]
  add v3.2d, v3.2d, v13.2d
  add x10, x10, x12
  ssra v18.2d, v4.2d, #32
  add x10, x10, x5
  sub x5, x14, x5
  add v5.2d, v5.2d, v8.2d
  add x5, x5, x10, asr #32
  trn1 v1.4s, v1.4s, v19.4s
  bfi x10, x5, #32, #32
  ssra v0.2d, v19.2d, #16
  and x10, x10, x16
  ssra v17.2d, v3.2d, #32
  add x5, x11, x5, asr #16
  add v6.2d, v9.2d, v6.2d
  str x10, [x13]
  trn1 v4.4s, v4.4s, v18.4s
  str x5, [x13, #5440]
  add v5.2d, v5.2d, v10.2d
  str x9, [x13, #10880]
  ldr q8, [x3, #64]
  str x8, [x13, #16320]
  str x6, [x13, #21760]
  and v1.16b, v1.16b, v20.16b
  str x4, [x13, #27200]
  sub v9.2d, v14.2d, v13.2d
  str x17, [x13, #32640]
  trn1 v3.4s, v3.4s, v17.4s
  add x27, x13, #0x8, lsl #12
  str x7, [x27, #5312]
  add v6.2d, v6.2d, v13.2d
  and v4.16b, v4.16b, v20.16b
  ssra v12.2d, v5.2d, #32
  ssra v1.2d, v18.2d, #16
  add v7.2d, v7.2d, v8.2d
  and v3.16b, v3.16b, v20.16b
  add v6.2d, v6.2d, v14.2d
  ldr q8, [x3, #32]
  ssra v4.2d, v17.2d, #16
  trn1 v5.4s, v5.4s, v12.4s
  add v7.2d, v7.2d, v10.2d
  sub v10.2d, v0.2d, v10.2d
  ldr q13, [x3]
  ssra v3.2d, v12.2d, #16
  ssra v9.2d, v6.2d, #32
  and v5.16b, v5.16b, v20.16b
  add v8.2d, v11.2d, v8.2d
  add v7.2d, v7.2d, v0.2d
  FASTP_ADR x27, Lgo_zeros
  ldr q11, [x27]
  trn1 v6.4s, v6.4s, v9.4s
  add v2.2d, v2.2d, v13.2d
  ssra v5.2d, v9.2d, #16
  add v8.2d, v8.2d, v14.2d
  ssra v10.2d, v7.2d, #32
  sub v9.2d, v11.2d, v14.2d
  and v6.16b, v6.16b, v20.16b
  add v2.2d, v2.2d, v0.2d
  FASTP_ADR x27, Lgo_zeros
  ldr q11, [x27]
  trn1 v7.4s, v7.4s, v10.4s
  ssra v9.2d, v8.2d, #32
  ssra v6.2d, v10.2d, #16
  sub v0.2d, v11.2d, v0.2d
  and v7.16b, v7.16b, v20.16b
  trn1 v8.4s, v8.4s, v9.4s
  ssra v0.2d, v2.2d, #32
  and v8.16b, v8.16b, v20.16b
  ssra v7.2d, v9.2d, #16
  trn1 v2.4s, v2.4s, v0.4s
  ssra v8.2d, v0.2d, #16
  and v0.16b, v2.16b, v20.16b
  str q0, [x0]
  str q8, [x0, #5440]
  str q7, [x0, #10880]
  str q6, [x0, #16320]
  str q5, [x0, #21760]
  str q3, [x0, #27200]
  str q4, [x0, #32640]
  str q1, [x0, #38080]
  ret
  udf #0
Lgo_four384neon_local:
  ldr q0, [x1]
  ldr x4, [x2, #32656]
  ldr x5, [x1, #32656]
  ldr q1, [x1, #5440]
  add x27, x1, #0x8, lsl #12
  ldr x6, [x27, #5328]
  add x27, x2, #0x8, lsl #12
  ldr x7, [x27, #5328]
  ldr q2, [x1, #10880]
  lsl x8, x4, #12
  mul x9, x4, x5
  FASTP_ADR x27, Lgo_i128_ffffffffffffffff00ffffff00ffffff
  ldr q3, [x27]
  smulh x10, x8, x5
  mul x11, x4, x6
  xtn v4.2s, v0.2d
  ldr x12, [x2, #21776]
  smulh x8, x8, x6
  xtn v5.2s, v1.2d
  ldr x13, [x1, #21776]
  lsl x14, x7, #12
  ldr q6, [x1, #16320]
  madd x11, x7, x5, x11
  ldr x15, [x1, #27216]
  xtn v7.2s, v2.2d
  smulh x16, x14, x5
  add x8, x8, x16
  ldr q8, [x1, #21760]
  ldr x16, [x2, #27216]
  mul x17, x7, x6
  shrn2 v4.4s, v0.2d, #24
  smulh x14, x14, x6
  lsl x19, x12, #12
  ldr q0, [x1, #27200]
  mul x20, x12, x13
  smulh x21, x19, x13
  shrn2 v5.4s, v1.2d, #24
  mul x22, x12, x15
  smulh x19, x19, x15
  shrn2 v7.4s, v2.2d, #24
  lsl x23, x16, #12
  madd x22, x16, x13, x22
  and v1.16b, v4.16b, v3.16b
  smulh x24, x23, x13
  add x19, x19, x24
  and v2.16b, v5.16b, v3.16b
  madd x9, x16, x15, x9
  smulh x23, x23, x15
  and v4.16b, v7.16b, v3.16b
  add x10, x10, x23
  add x23, x9, x20
  xtn v5.2s, v6.2d
  add x24, x10, x21
  add x25, x11, x22
  xtn v7.2s, v8.2d
  str x11, [x3, #1056]
  add x11, x8, x19
  ldr q9, [x1, #32640]
  add x9, x9, x17
  add x10, x10, x14
  xtn v10.2s, v0.2d
  str x14, [x3, #1064]
  sub x14, x12, x4
  ldr q11, [x1, #38080]
  sub x4, x5, x13
  sub x5, x16, x7
  shrn2 v5.4s, v6.2d, #24
  sub x7, x6, x15
  lsl x6, x14, #12
  shrn2 v7.4s, v8.2d, #24
  madd x23, x14, x4, x23
  smulh x15, x6, x4
  shrn2 v10.4s, v0.2d, #24
  add x15, x24, x15
  madd x14, x14, x7, x25
  and v0.16b, v5.16b, v3.16b
  smulh x6, x6, x7
  add x6, x11, x6
  ldr q5, [x2]
  ldr x11, [x2, #10896]
  lsl x24, x5, #12
  and v6.16b, v7.16b, v3.16b
  madd x14, x5, x4, x14
  smulh x4, x24, x4
  and v7.16b, v10.16b, v3.16b
  add x4, x6, x4
  ldr x6, [x1, #10896]
  xtn v8.2s, v9.2d
  madd x5, x5, x7, x9
  ldr x9, [x1, #16336]
  xtn v10.2s, v11.2d
  smulh x7, x24, x7
  ldr x24, [x2, #16336]
  ldr q12, [x2, #5440]
  add x7, x10, x7
  lsl x10, x11, #12
  FASTP_ADR x27, Lgo_i128_ffffffffffffffff00ffffff00ffffff
  ldr q13, [x27]
  mul x25, x11, x6
  smulh x16, x10, x6
  ldr q14, [x2, #10880]
  mul x13, x11, x9
  smulh x10, x10, x9
  shrn2 v8.4s, v9.2d, #24
  lsl x12, x24, #12
  madd x13, x24, x6, x13
  shrn2 v10.4s, v11.2d, #24
  str x17, [x3, #1072]
  smulh x17, x12, x6
  xtn v9.2s, v5.2d
  add x10, x10, x17
  mul x17, x24, x9
  and v8.16b, v8.16b, v3.16b
  smulh x12, x12, x9
  ldr x9, [x2, #16]
  ldr q11, [x2, #16320]
  str x8, [x3, #1080]
  lsl x8, x9, #12
  and v3.16b, v10.16b, v3.16b
  str x7, [x3, #1088]
  ldr x7, [x1, #16]
  shrn2 v9.4s, v5.2d, #24
  str x5, [x3, #1096]
  mul x5, x9, x7
  xtn v5.2s, v12.2d
  str x4, [x3, #1104]
  smulh x4, x8, x7
  xtn v10.2s, v14.2d
  ldr x24, [x1, #5456]
  str x14, [x3, #1112]
  ldr q15, [x2, #21760]
  mul x14, x9, x24
  smulh x8, x8, x24
  and v9.16b, v9.16b, v13.16b
  ldr x6, [x2, #5456]
  lsl x9, x6, #12
  ldr q16, [x2, #27200]
  madd x14, x6, x7, x14
  smulh x11, x9, x7
  shrn2 v5.4s, v12.2d, #24
  add x8, x8, x11
  madd x11, x6, x24, x25
  shrn2 v10.4s, v14.2d, #24
  smulh x9, x9, x24
  add x9, x16, x9
  xtn v12.2s, v11.2d
  add x16, x11, x5
  add x25, x9, x4
  and v5.16b, v5.16b, v13.16b
  str x4, [x3, #1120]
  add x4, x13, x14
  ldr q14, [x2, #32640]
  str x14, [x3, #1128]
  add x14, x10, x8
  and v10.16b, v10.16b, v13.16b
  add x11, x11, x17
  add x9, x9, x12
  shrn2 v12.4s, v11.2d, #24
  add x11, x20, x11
  add x9, x21, x9
  xtn v11.2s, v15.2d
  ldr x20, [x2, #16]
  add x13, x22, x13
  xtn v17.2s, v16.2d
  ldr x21, [x2, #10896]
  add x10, x19, x10
  ldr q18, [x2, #38080]
  ldr x19, [x1, #10896]
  sub x22, x20, x21
  and v12.16b, v12.16b, v13.16b
  sub x21, x19, x7
  add x17, x23, x17
  shrn2 v11.4s, v15.2d, #24
  add x12, x15, x12
  ldr x15, [x2, #16336]
  shrn2 v17.4s, v16.2d, #24
  sub x23, x6, x15
  ldr x15, [x1, #16336]
  xtn v15.2s, v14.2d
  sub x19, x15, x24
  lsl x15, x22, #12
  and v11.16b, v11.16b, v13.16b
  madd x16, x22, x21, x16
  smulh x24, x15, x21
  and v16.16b, v17.16b, v13.16b
  add x24, x25, x24
  madd x4, x22, x19, x4
  shrn2 v15.4s, v14.2d, #24
  smulh x15, x15, x19
  add x14, x14, x15
  xtn v14.2s, v18.2d
  lsl x15, x23, #12
  ldr x22, [x3, #1120]
  smull v17.2d, v6.2s, v11.2s
  madd x4, x23, x21, x4
  smulh x21, x15, x21
  ext v19.16b, v6.16b, v6.16b, #8
  add x14, x14, x21
  ldr x21, [x3, #1128]
  smull v20.2d, v6.2s, v16.2s
  madd x11, x23, x19, x11
  smulh x15, x15, x19
  and v15.16b, v15.16b, v13.16b
  ldr x19, [x3, #1112]
  add x9, x9, x15
  shrn2 v14.4s, v18.2d, #24
  ldr x15, [x3, #1104]
  add x23, x11, x5
  smlal2 v20.2d, v6.4s, v11.4s
  add x25, x9, x22
  add x22, x13, x21
  smull v18.2d, v19.2s, v11.2s
  add x21, x10, x8
  str x5, [x3, #1136]
  smull v21.2d, v19.2s, v16.2s
  add x5, x17, x16
  str x8, [x3, #1144]
  ext v22.16b, v7.16b, v7.16b, #8
  add x8, x12, x24
  str x16, [x3, #1152]
  smull v23.2d, v6.2s, v15.2s
  add x16, x19, x4
  add x19, x15, x14
  smull v24.2d, v19.2s, v15.2s
  ldr x15, [x3, #1096]
  add x11, x11, x15
  ext v25.16b, v8.16b, v8.16b, #8
  ldr x15, [x3, #1088]
  add x9, x9, x15
  and v13.16b, v14.16b, v13.16b
  ldr x15, [x3, #1056]
  add x13, x13, x15
  smlal2 v18.2d, v19.4s, v11.4s
  ldr x15, [x3, #1080]
  add x10, x10, x15
  smlal2 v21.2d, v19.4s, v16.4s
  ldr x15, [x3, #1072]
  add x17, x17, x15
  smlal2 v23.2d, v6.4s, v16.4s
  ldr x15, [x3, #1064]
  add x12, x12, x15
  smlal2 v24.2d, v19.4s, v15.4s
  ldr x15, [x2, #21776]
  sub x15, x20, x15
  ext v14.16b, v3.16b, v3.16b, #8
  ldr x20, [x1, #21776]
  sub x7, x20, x7
  smlal v20.2d, v7.2s, v11.2s
  ldr x20, [x2, #27216]
  sub x6, x6, x20
  smlal v21.2d, v22.2s, v11.2s
  ldr x20, [x1, #27216]
  str x24, [x3, #1160]
  smull v26.2d, v6.2s, v13.2s
  ldr x24, [x1, #5456]
  sub x20, x20, x24
  smull v27.2d, v19.2s, v13.2s
  ldr x24, [x2, #10896]
  str x4, [x3, #1168]
  smull2 v28.2d, v6.4s, v13.4s
  ldr x4, [x2, #32656]
  sub x4, x24, x4
  smlal v23.2d, v7.2s, v16.2s
  ldr x24, [x1, #32656]
  str x14, [x3, #1176]
  smlal2 v26.2d, v6.4s, v15.4s
  ldr x14, [x1, #10896]
  sub x14, x24, x14
  smlal2 v27.2d, v19.4s, v13.4s
  ldr x24, [x2, #16336]
  str x12, [x3, #1184]
  smlal v28.2d, v7.2s, v13.2s
  add x27, x2, #0x8, lsl #12
  ldr x12, [x27, #5328]
  sub x12, x24, x12
  smlal v24.2d, v22.2s, v16.2s
  add x27, x1, #0x8, lsl #12
  ldr x24, [x27, #5328]
  str x17, [x3, #1192]
  smlal v26.2d, v7.2s, v15.2s
  ldr x17, [x1, #16336]
  sub x17, x24, x17
  smlal v27.2d, v22.2s, v15.2s
  lsl x24, x4, #12
  str x21, [x3, #1200]
  smull v19.2d, v22.2s, v13.2s
  mul x21, x4, x14
  str x22, [x3, #1208]
  smlal2 v23.2d, v7.4s, v11.4s
  smulh x22, x24, x14
  str x10, [x3, #1216]
  ext v29.16b, v1.16b, v1.16b, #8
  mul x10, x4, x17
  smulh x24, x24, x17
  smlal2 v26.2d, v7.4s, v16.4s
  str x4, [x3, #1224]
  lsl x4, x12, #12
  smlal2 v28.2d, v7.4s, v15.4s
  madd x10, x12, x14, x10
  str x13, [x3, #1232]
  smull2 v30.2d, v7.4s, v13.4s
  smulh x13, x4, x14
  add x13, x24, x13
  smlal2 v21.2d, v22.4s, v11.4s
  mul x24, x12, x17
  smulh x4, x4, x17
  smlal2 v24.2d, v22.4s, v16.4s
  str x17, [x3, #1240]
  lsl x17, x15, #12
  smlal2 v27.2d, v22.4s, v15.4s
  str x12, [x3, #1248]
  mul x12, x15, x7
  smlal2 v19.2d, v22.4s, v13.4s
  str x14, [x3, #1256]
  smulh x14, x17, x7
  smlal v23.2d, v8.2s, v11.2s
  str x25, [x3, #1264]
  mul x25, x15, x20
  smlal v26.2d, v8.2s, v16.2s
  smulh x17, x17, x20
  str x15, [x3, #1272]
  smlal v28.2d, v8.2s, v15.2s
  lsl x15, x6, #12
  madd x25, x6, x7, x25
  smlal v30.2d, v8.2s, v13.2s
  str x23, [x3, #1280]
  smulh x23, x15, x7
  smlal v24.2d, v25.2s, v11.2s
  add x17, x17, x23
  madd x21, x6, x20, x21
  smlal v27.2d, v25.2s, v16.2s
  smulh x15, x15, x20
  add x15, x22, x15
  smlal v19.2d, v25.2s, v15.2s
  add x22, x21, x12
  add x23, x15, x14
  smull v22.2d, v25.2s, v13.2s
  add x5, x5, x22
  add x8, x8, x23
  smlal2 v26.2d, v8.4s, v11.4s
  add x22, x10, x25
  add x23, x13, x17
  ext v31.16b, v2.16b, v2.16b, #8
  add x16, x16, x22
  add x19, x19, x23
  smlal2 v28.2d, v8.4s, v16.4s
  ldr x22, [x3, #1280]
  add x21, x21, x24
  smlal2 v30.2d, v8.4s, v15.4s
  add x15, x15, x4
  add x11, x11, x21
  str q7, [x3, #288]
  ldr x21, [x3, #1264]
  add x9, x9, x15
  smull2 v7.2d, v8.4s, v13.4s
  ldr x15, [x3, #1232]
  add x12, x22, x12
  smlal2 v24.2d, v25.4s, v11.4s
  ldr x22, [x3, #1216]
  add x14, x21, x14
  smlal2 v27.2d, v25.4s, v16.4s
  ldr x21, [x3, #1272]
  add x10, x15, x10
  smlal2 v19.2d, v25.4s, v15.4s
  ldr x15, [x3, #1224]
  add x13, x22, x13
  smlal2 v22.2d, v25.4s, v13.4s
  ldr x22, [x3, #1256]
  sub x15, x21, x15
  smlal v26.2d, v3.2s, v11.2s
  ldr x21, [x3, #1208]
  sub x7, x22, x7
  smlal v28.2d, v3.2s, v16.2s
  ldr x22, [x3, #1200]
  add x21, x21, x25
  smlal v30.2d, v3.2s, v15.2s
  ldr x23, [x3, #1192]
  add x17, x22, x17
  smlal v7.2d, v3.2s, v13.2s
  ldr x22, [x3, #1184]
  add x23, x23, x24
  smlal v27.2d, v14.2s, v11.2s
  ldr x24, [x3, #1248]
  add x4, x22, x4
  smlal v19.2d, v14.2s, v16.2s
  ldr x22, [x3, #1240]
  sub x6, x6, x24
  smlal v22.2d, v14.2s, v15.2s
  sub x20, x22, x20
  lsl x22, x15, #12
  smull v25.2d, v14.2s, v13.2s
  madd x5, x15, x7, x5
  smulh x24, x22, x7
  smlal2 v28.2d, v3.4s, v11.4s
  add x8, x8, x24
  madd x15, x15, x20, x16
  str q28, [x3, #304]
  smulh x16, x22, x20
  add x16, x19, x16
  ext v28.16b, v4.16b, v4.16b, #8
  ldr x19, [x3, #1064]
  lsl x22, x6, #12
  smlal2 v30.2d, v3.4s, v16.4s
  ldr x24, [x3, #1072]
  madd x15, x6, x7, x15
  smlal2 v7.2d, v3.4s, v15.4s
  smulh x7, x22, x7
  add x7, x16, x7
  str q7, [x3, #320]
  ldr x16, [x3, #1080]
  madd x6, x6, x20, x11
  smull2 v7.2d, v3.4s, v13.4s
  ldr x11, [x3, #1056]
  smulh x20, x22, x20
  smlal2 v27.2d, v14.4s, v11.4s
  ldr x22, [x3, #1088]
  add x9, x9, x20
  smlal2 v19.2d, v14.4s, v16.4s
  ldr x20, [x3, #1096]
  lsl x25, x19, #4
  smlal2 v22.2d, v14.4s, v15.4s
  sub x19, x24, x19, lsl #52
  add x19, x19, x16, lsl #4
  smlal2 v25.2d, v14.4s, v13.4s
  sub x11, x11, x16, lsl #52
  ldr x16, [x3, #1104]
  smull v14.2d, v1.2s, v9.2s
  add x11, x11, x22, lsl #4
  sub x20, x20, x22, lsl #52
  str q7, [x3, #336]
  ldr x22, [x3, #1112]
  add x20, x20, x16, lsl #4
  smull v7.2d, v1.2s, v5.2s
  sub x16, x22, x16, lsl #52
  add x16, x16, x4, lsl #4
  str q25, [x3, #352]
  sub x4, x23, x4, lsl #52
  add x4, x4, x13, lsl #4
  smull v25.2d, v1.2s, v10.2s
  sub x10, x10, x13, lsl #52
  add x10, x10, x9, lsl #4
  str q22, [x3, #368]
  sub x6, x6, x9, lsl #52
  add x6, x6, x7, lsl #4
  smull v22.2d, v1.2s, v12.2s
  ldr x9, [x3, #1176]
  sub x7, x15, x7, lsl #52
  str q30, [x3, #384]
  ldr x13, [x3, #1168]
  add x7, x7, x8, lsl #4
  smull v30.2d, v29.2s, v9.2s
  ldr x15, [x3, #1160]
  sub x5, x5, x8, lsl #52
  str q19, [x3, #400]
  ldr x8, [x3, #1152]
  add x5, x5, x17, lsl #4
  smull v19.2d, v29.2s, v5.2s
  ldr x22, [x3, #1144]
  sub x17, x21, x17, lsl #52
  str q27, [x3, #416]
  ldr x21, [x3, #1128]
  add x17, x17, x14, lsl #4
  smull v27.2d, v29.2s, v10.2s
  ldr x23, [x3, #1120]
  sub x12, x12, x14, lsl #52
  str q14, [x3, #432]
  ldr x14, [x3, #1136]
  add x12, x12, x9, lsl #4
  smull v14.2d, v29.2s, v12.2s
  sub x9, x13, x9, lsl #52
  add x9, x9, x15, lsl #4
  smlal2 v7.2d, v1.4s, v9.4s
  sub x8, x8, x15, lsl #52
  mov x13, #0xffffffffffff
  str q26, [x3, #448]
  add x8, x8, x22, lsl #4
  sub x15, x21, x22, lsl #52
  ext v26.16b, v0.16b, v0.16b, #8
  add x15, x15, x23, lsl #4
  sub x14, x14, x23, lsl #52
  smlal2 v25.2d, v1.4s, v5.4s
  add x4, x4, x25, asr #16
  add x10, x10, x25
  smlal2 v22.2d, v1.4s, v10.4s
  lsl x21, x25, #32
  and x21, x21, x13
  smlal2 v17.2d, v1.4s, v12.4s
  add x10, x10, x21
  add x10, x10, x19, asr #16
  smlal2 v30.2d, v29.4s, v9.4s
  add x6, x6, x19
  lsl x21, x19, #32
  smlal2 v19.2d, v29.4s, v5.4s
  and x21, x21, x13
  add x6, x6, x21
  smlal2 v27.2d, v29.4s, v10.4s
  add x7, x7, x25
  add x7, x7, x11
  smlal2 v14.2d, v29.4s, v12.4s
  sub x21, x11, x25
  add x21, x21, x7, asr #32
  smlal v7.2d, v2.2s, v9.2s
  bfi x7, x21, #32, #32
  and x7, x7, x13
  smlal v25.2d, v2.2s, v5.2s
  add x6, x6, x21, asr #16
  add x5, x5, x19
  smlal v22.2d, v2.2s, v10.2s
  add x5, x5, x20
  smlal v17.2d, v2.2s, v12.2s
  sub x19, x20, x19
  add x19, x19, x5, asr #32
  smlal v19.2d, v31.2s, v9.2s
  bfi x5, x19, #32, #32
  and x5, x5, x13
  smlal v27.2d, v31.2s, v5.2s
  add x7, x7, x19, asr #16
  add x17, x17, x11
  smlal v14.2d, v31.2s, v10.2s
  add x17, x17, x16
  sub x11, x16, x11
  smlal v18.2d, v31.2s, v12.2s
  add x11, x11, x17, asr #32
  bfi x17, x11, #32, #32
  smlal2 v25.2d, v2.4s, v9.4s
  and x17, x17, x13
  add x5, x5, x11, asr #16
  smlal2 v22.2d, v2.4s, v5.4s
  add x11, x12, x20
  add x11, x11, x4
  smlal2 v17.2d, v2.4s, v10.4s
  sub x12, x4, x20
  add x12, x12, x11, asr #32
  smlal2 v20.2d, v2.4s, v12.4s
  bfi x11, x12, #32, #32
  and x11, x11, x13
  smlal2 v19.2d, v31.4s, v9.4s
  add x12, x17, x12, asr #16
  add x9, x9, x16
  smlal2 v27.2d, v31.4s, v5.4s
  add x9, x9, x10
  sub x16, x10, x16
  smlal2 v14.2d, v31.4s, v10.4s
  add x16, x16, x9, asr #32
  bfi x9, x16, #32, #32
  smlal2 v18.2d, v31.4s, v12.4s
  and x9, x9, x13
  add x11, x11, x16, asr #16
  smlal v25.2d, v4.2s, v9.2s
  add x8, x8, x4
  mov x16, xzr
  smlal v22.2d, v4.2s, v5.2s
  add x8, x8, x6
  sub x4, x6, x4
  smlal v17.2d, v4.2s, v10.2s
  add x4, x4, x8, asr #32
  bfi x8, x4, #32, #32
  smlal v20.2d, v4.2s, v12.2s
  and x8, x8, x13
  add x4, x9, x4, asr #16
  smlal v27.2d, v28.2s, v9.2s
  mov x9, xzr
  add x15, x15, x10
  smlal v14.2d, v28.2s, v5.2s
  sub x10, x16, x10
  add x10, x10, x15, asr #32
  smlal v18.2d, v28.2s, v10.2s
  bfi x15, x10, #32, #32
  and x15, x15, x13
  smlal v21.2d, v28.2s, v12.2s
  ldr x16, [x3, #1472]
  add x8, x8, x10, asr #16
  ldr q29, [x3, #288]
  add x10, x14, x6
  sub x6, x9, x6
  smlal2 v22.2d, v4.4s, v9.4s
  add x6, x6, x10, asr #32
  bfi x10, x6, #32, #32
  sub v1.4s, v1.4s, v6.4s
  and x9, x10, x13
  add x6, x15, x6, asr #16
  smlal2 v17.2d, v4.4s, v5.4s
  str x9, [x16]
  ldr x9, [x2, #32664]
  smlal2 v20.2d, v4.4s, v10.4s
  str x6, [x16, #5440]
  ldr x6, [x1, #32664]
  sub v6.4s, v11.4s, v9.4s
  str x8, [x16, #10880]
  str x4, [x16, #16320]
  smlal2 v23.2d, v4.4s, v12.4s
  add x27, x1, #0x8, lsl #12
  ldr x4, [x27, #5336]
  str x11, [x16, #21760]
  smlal2 v27.2d, v28.4s, v9.4s
  str x12, [x16, #27200]
  add x27, x2, #0x8, lsl #12
  ldr x8, [x27, #5336]
  sub v2.4s, v2.4s, v29.4s
  str x5, [x16, #32640]
  add x27, x16, #0x8, lsl #12
  str x7, [x27, #5312]
  smlal2 v14.2d, v28.4s, v5.4s
  lsl x5, x9, #12
  mul x7, x9, x6
  smlal2 v18.2d, v28.4s, v10.4s
  smulh x10, x5, x6
  mul x11, x9, x4
  sub v11.4s, v16.4s, v5.4s
  ldr x12, [x2, #21784]
  smulh x5, x5, x4
  smlal2 v21.2d, v28.4s, v12.4s
  ldr x13, [x1, #21784]
  lsl x14, x8, #12
  smlal v22.2d, v0.2s, v9.2s
  madd x11, x8, x6, x11
  ldr x15, [x1, #27224]
  sub v4.4s, v4.4s, v8.4s
  smulh x17, x14, x6
  add x5, x5, x17
  smlal v17.2d, v0.2s, v5.2s
  ldr x17, [x2, #27224]
  mul x19, x8, x4
  smlal v20.2d, v0.2s, v10.2s
  smulh x14, x14, x4
  lsl x20, x12, #12
  sub v8.4s, v15.4s, v10.4s
  mul x21, x12, x13
  smulh x22, x20, x13
  smlal v23.2d, v0.2s, v12.2s
  mul x23, x12, x15
  smulh x20, x20, x15
  smlal v14.2d, v26.2s, v9.2s
  lsl x24, x17, #12
  madd x23, x17, x13, x23
  sub v3.4s, v0.4s, v3.4s
  smulh x25, x24, x13
  add x20, x20, x25
  smlal v18.2d, v26.2s, v5.2s
  madd x7, x17, x15, x7
  smulh x24, x24, x15
  smlal v21.2d, v26.2s, v10.2s
  add x10, x10, x24
  add x24, x7, x21
  ldr q15, [x3, #448]
  add x25, x10, x22
  add x16, x11, x23
  sub v13.4s, v13.4s, v12.4s
  str x11, [x3, #1280]
  add x11, x5, x20
  smlal v24.2d, v26.2s, v12.2s
  add x7, x7, x19
  add x10, x10, x14
  smlal2 v17.2d, v0.4s, v9.4s
  str x14, [x3, #1264]
  sub x14, x12, x9
  ext v16.16b, v1.16b, v1.16b, #8
  sub x9, x6, x13
  sub x6, x17, x8
  smlal2 v20.2d, v0.4s, v5.4s
  sub x8, x4, x15
  lsl x4, x14, #12
  ldr q28, [x3, #432]
  madd x24, x14, x9, x24
  smulh x15, x4, x9
  smlal2 v23.2d, v0.4s, v10.4s
  add x15, x25, x15
  madd x14, x14, x8, x16
  ext v29.16b, v2.16b, v2.16b, #8
  smulh x4, x4, x8
  add x4, x11, x4
  smlal2 v15.2d, v0.4s, v12.4s
  ldr x11, [x2, #10904]
  lsl x16, x6, #12
  smlal2 v14.2d, v26.4s, v9.4s
  madd x14, x6, x9, x14
  smulh x9, x16, x9
  smlal2 v18.2d, v26.4s, v5.4s
  add x4, x4, x9
  ldr x9, [x1, #10904]
  smlal2 v21.2d, v26.4s, v10.4s
  madd x6, x6, x8, x7
  ldr x7, [x1, #16344]
  smlal2 v24.2d, v26.4s, v12.4s
  smulh x8, x16, x8
  ldr x16, [x2, #16344]
  add v0.2d, v17.2d, v28.2d
  add x8, x10, x8
  lsl x10, x11, #12
  smlal v0.2d, v1.2s, v6.2s
  mul x25, x11, x9
  smulh x17, x10, x9
  add v5.2d, v20.2d, v7.2d
  mul x13, x11, x7
  smulh x10, x10, x7
  smlal v5.2d, v1.2s, v11.2s
  lsl x12, x16, #12
  madd x13, x16, x9, x13
  add v9.2d, v23.2d, v25.2d
  str x19, [x3, #1232]
  smulh x19, x12, x9
  smlal v9.2d, v1.2s, v8.2s
  add x10, x10, x19
  mul x19, x16, x7
  add v10.2d, v18.2d, v30.2d
  smulh x12, x12, x7
  ldr x7, [x2, #24]
  smlal v10.2d, v16.2s, v6.2s
  str x5, [x3, #1216]
  lsl x5, x7, #12
  smlal2 v5.2d, v1.4s, v6.4s
  str x8, [x3, #1272]
  ldr x8, [x1, #24]
  add v12.2d, v21.2d, v19.2d
  str x6, [x3, #1224]
  mul x6, x7, x8
  smlal v12.2d, v16.2s, v11.2s
  str x4, [x3, #1256]
  smulh x4, x5, x8
  ldr q26, [x3, #416]
  ldr x16, [x1, #5464]
  str x14, [x3, #1208]
  smlal2 v9.2d, v1.4s, v11.4s
  mul x14, x7, x16
  smulh x5, x5, x16
  add v31.2d, v24.2d, v27.2d
  ldr x9, [x2, #5464]
  lsl x7, x9, #12
  smlal v31.2d, v16.2s, v8.2s
  madd x14, x9, x8, x14
  smulh x11, x7, x8
  smlal2 v10.2d, v16.4s, v6.4s
  add x5, x5, x11
  madd x11, x9, x16, x25
  add v28.2d, v15.2d, v22.2d
  smulh x7, x7, x16
  add x7, x17, x7
  smlal v28.2d, v1.2s, v13.2s
  add x17, x11, x6
  add x25, x7, x4
  smlal2 v12.2d, v16.4s, v11.4s
  str x4, [x3, #1200]
  add x4, x13, x14
  str q30, [x3, #288]
  str x14, [x3, #1192]
  add x14, x10, x5
  add v30.2d, v26.2d, v14.2d
  add x11, x11, x19
  add x7, x7, x12
  smlal v30.2d, v16.2s, v13.2s
  add x11, x21, x11
  add x7, x22, x7
  smlal2 v31.2d, v16.4s, v8.4s
  ldr x21, [x2, #24]
  add x13, x23, x13
  ldr q26, [x3, #304]
  ldr x22, [x2, #10904]
  add x10, x20, x10
  add v17.2d, v17.2d, v26.2d
  ldr x20, [x1, #10904]
  sub x23, x21, x22
  smlal2 v28.2d, v1.4s, v8.4s
  sub x22, x20, x8
  add x19, x24, x19
  smlal2 v17.2d, v1.4s, v13.4s
  add x12, x15, x12
  ldr x15, [x2, #16344]
  ldr q1, [x3, #400]
  sub x24, x9, x15
  ldr x15, [x1, #16344]
  add v18.2d, v18.2d, v1.2d
  sub x20, x15, x16
  lsl x15, x23, #12
  smlal2 v30.2d, v16.4s, v13.4s
  madd x17, x23, x22, x17
  smulh x16, x15, x22
  smlal v5.2d, v2.2s, v6.2s
  add x16, x25, x16
  madd x4, x23, x20, x4
  ldr q16, [x3, #384]
  smulh x15, x15, x20
  add x14, x14, x15
  add v20.2d, v20.2d, v16.2d
  lsl x15, x24, #12
  ldr x23, [x3, #1200]
  smlal v9.2d, v2.2s, v11.2s
  madd x4, x24, x22, x4
  smulh x22, x15, x22
  smlal v28.2d, v2.2s, v8.2s
  add x14, x14, x22
  ldr x22, [x3, #1192]
  str q7, [x3, #448]
  madd x11, x24, x20, x11
  smulh x15, x15, x20
  ldr q7, [x3, #368]
  ldr x20, [x3, #1208]
  add x7, x7, x15
  add v21.2d, v21.2d, v7.2d
  ldr x15, [x3, #1256]
  add x24, x11, x6
  smlal v17.2d, v2.2s, v13.2s
  add x25, x7, x23
  add x23, x13, x22
  smlal v12.2d, v29.2s, v6.2s
  add x22, x10, x5
  str x6, [x3, #1184]
  str q19, [x3, #464]
  add x6, x19, x17
  str x5, [x3, #1248]
  ldr q19, [x3, #320]
  add x5, x12, x16
  str x17, [x3, #1240]
  add v23.2d, v23.2d, v19.2d
  add x17, x20, x4
  add x20, x15, x14
  smlal v31.2d, v29.2s, v11.2s
  ldr x15, [x3, #1224]
  add x11, x11, x15
  smlal v30.2d, v29.2s, v8.2s
  ldr x15, [x3, #1272]
  add x7, x7, x15
  str q25, [x3, #480]
  ldr x15, [x3, #1280]
  add x13, x13, x15
  ldr q25, [x3, #352]
  ldr x15, [x3, #1216]
  add x10, x10, x15
  add v24.2d, v24.2d, v25.2d
  ldr x15, [x3, #1232]
  add x19, x19, x15
  smlal v18.2d, v29.2s, v13.2s
  ldr x15, [x3, #1264]
  add x12, x12, x15
  smlal2 v9.2d, v2.4s, v6.4s
  ldr x15, [x2, #21784]
  sub x15, x21, x15
  str q22, [x3, #496]
  ldr x21, [x1, #21784]
  sub x8, x21, x8
  ldr q22, [x3, #336]
  ldr x21, [x2, #27224]
  sub x9, x9, x21
  add v15.2d, v15.2d, v22.2d
  ldr x21, [x1, #27224]
  str x16, [x3, #1072]
  smlal2 v28.2d, v2.4s, v11.4s
  ldr x16, [x1, #5464]
  sub x16, x21, x16
  smlal2 v17.2d, v2.4s, v8.4s
  ldr x21, [x2, #10904]
  str x4, [x3, #1064]
  smlal2 v20.2d, v2.4s, v13.4s
  ldr x4, [x2, #32664]
  sub x4, x21, x4
  smlal2 v12.2d, v29.4s, v6.4s
  ldr x21, [x1, #32664]
  str x14, [x3, #1056]
  ext v2.16b, v4.16b, v4.16b, #8
  ldr x14, [x1, #10904]
  sub x14, x21, x14
  smlal2 v31.2d, v29.4s, v11.4s
  ldr x21, [x2, #16344]
  str x12, [x3, #1080]
  smlal2 v30.2d, v29.4s, v8.4s
  add x27, x2, #0x8, lsl #12
  ldr x12, [x27, #5336]
  sub x12, x21, x12
  str q27, [x3, #512]
  add x27, x1, #0x8, lsl #12
  ldr x21, [x27, #5336]
  str x19, [x3, #1096]
  ext v27.16b, v3.16b, v3.16b, #8
  ldr x19, [x1, #16344]
  sub x19, x21, x19
  smlal2 v18.2d, v29.4s, v13.4s
  lsl x21, x4, #12
  str x22, [x3, #1088]
  smlal v9.2d, v4.2s, v6.2s
  mul x22, x4, x14
  str x23, [x3, #1112]
  ssra v22.2d, v25.2d, #24
  smulh x23, x21, x14
  str x10, [x3, #1104]
  smlal v28.2d, v4.2s, v11.2s
  mul x10, x4, x19
  smulh x21, x21, x19
  smlal v17.2d, v4.2s, v8.2s
  str x4, [x3, #1168]
  lsl x4, x12, #12
  shl v25.2d, v25.2d, #40
  madd x10, x12, x14, x10
  str x13, [x3, #1176]
  smlal v20.2d, v4.2s, v13.2s
  smulh x13, x4, x14
  add x13, x21, x13
  smlal v31.2d, v2.2s, v6.2s
  mul x21, x12, x19
  smulh x4, x4, x19
  shl v29.2d, v7.2d, #40
  str x19, [x3, #1152]
  lsl x19, x15, #12
  smlal v30.2d, v2.2s, v11.2s
  str x12, [x3, #1160]
  mul x12, x15, x8
  smlal v18.2d, v2.2s, v8.2s
  str x14, [x3, #1128]
  smulh x14, x19, x8
  str q22, [x3, #336]
  str x25, [x3, #1144]
  mul x25, x15, x16
  shl v22.2d, v1.2d, #40
  smulh x19, x19, x16
  str x15, [x3, #1136]
  smlal v21.2d, v2.2s, v13.2s
  lsl x15, x9, #12
  madd x25, x9, x8, x25
  smlal2 v28.2d, v4.4s, v6.4s
  str x24, [x3, #1120]
  smulh x24, x15, x8
  usra v19.2d, v25.2d, #16
  add x19, x19, x24
  madd x22, x9, x16, x22
  smlal2 v17.2d, v4.4s, v11.4s
  smulh x15, x15, x16
  add x15, x23, x15
  smlal2 v20.2d, v4.4s, v8.4s
  add x23, x22, x12
  add x24, x15, x14
  usra v16.2d, v29.2d, #16
  add x6, x6, x23
  add x5, x5, x24
  smlal2 v23.2d, v4.4s, v13.4s
  add x23, x10, x25
  add x24, x13, x19
  smlal2 v31.2d, v2.4s, v6.4s
  add x17, x17, x23
  add x20, x20, x24
  usra v26.2d, v22.2d, #16
  ldr x23, [x3, #1120]
  add x22, x22, x21
  smlal2 v30.2d, v2.4s, v11.4s
  add x15, x15, x4
  add x11, x11, x22
  ldr q4, [x3, #416]
  ldr x22, [x3, #1144]
  add x7, x7, x15
  smlal2 v18.2d, v2.4s, v8.4s
  ldr x15, [x3, #1176]
  add x12, x23, x12
  ssra v19.2d, v7.2d, #24
  ldr x23, [x3, #1104]
  add x14, x22, x14
  smlal2 v21.2d, v2.4s, v13.4s
  ldr x22, [x3, #1136]
  add x10, x15, x10
  smlal v28.2d, v3.2s, v6.2s
  ldr x15, [x3, #1168]
  add x13, x23, x13
  ssra v16.2d, v1.2d, #24
  ldr x23, [x3, #1128]
  sub x15, x22, x15
  smlal v17.2d, v3.2s, v11.2s
  ldr x22, [x3, #1112]
  sub x8, x23, x8
  smlal v20.2d, v3.2s, v8.2s
  ldr x23, [x3, #1088]
  add x22, x22, x25
  ssra v26.2d, v4.2d, #24
  ldr x24, [x3, #1096]
  add x19, x23, x19
  smlal v23.2d, v3.2s, v13.2s
  ldr x23, [x3, #1080]
  add x21, x24, x21
  smlal v30.2d, v27.2s, v6.2s
  ldr x24, [x3, #1160]
  add x4, x23, x4
  shl v1.2d, v4.2d, #40
  ldr x23, [x3, #1152]
  sub x9, x9, x24
  smlal v18.2d, v27.2s, v11.2s
  sub x16, x23, x16
  lsl x23, x15, #12
  smlal v21.2d, v27.2s, v8.2s
  madd x6, x15, x8, x6
  smulh x24, x23, x8
  shl v2.2d, v31.2d, #40
  add x5, x5, x24
  madd x15, x15, x16, x17
  smlal v24.2d, v27.2s, v13.2s
  smulh x17, x23, x16
  add x17, x20, x17
  smlal2 v17.2d, v3.4s, v6.4s
  ldr x20, [x3, #1264]
  lsl x23, x9, #12
  shl v4.2d, v12.2d, #40
  ldr x24, [x3, #1232]
  madd x15, x9, x8, x15
  smlal2 v20.2d, v3.4s, v11.4s
  smulh x8, x23, x8
  add x8, x17, x8
  smlal2 v23.2d, v3.4s, v8.4s
  ldr x17, [x3, #1216]
  madd x9, x9, x16, x11
  shl v7.2d, v10.2d, #40
  ldr x11, [x3, #1280]
  smulh x16, x23, x16
  smlal2 v15.2d, v3.4s, v13.4s
  ldr x23, [x3, #1272]
  add x7, x7, x16
  smlal2 v30.2d, v27.4s, v6.4s
  ldr x16, [x3, #1224]
  lsl x25, x20, #4
  usra v9.2d, v2.2d, #16
  sub x20, x24, x20, lsl #52
  smlal2 v18.2d, v27.4s, v11.4s
  add x20, x20, x17, lsl #4
  sub x11, x11, x17, lsl #52
  smlal2 v21.2d, v27.4s, v8.4s
  ldr x17, [x3, #1256]
  add x11, x11, x23, lsl #4
  usra v5.2d, v4.2d, #16
  sub x16, x16, x23, lsl #52
  ldr x23, [x3, #1208]
  smlal2 v24.2d, v27.4s, v13.4s
  add x16, x16, x17, lsl #4
  sub x17, x23, x17, lsl #52
  usra v0.2d, v7.2d, #16
  add x17, x17, x4, lsl #4
  sub x4, x21, x4, lsl #52
  ssra v9.2d, v12.2d, #24
  add x4, x4, x13, lsl #4
  sub x10, x10, x13, lsl #52
  ssra v5.2d, v10.2d, #24
  add x10, x10, x7, lsl #4
  sub x7, x9, x7, lsl #52
  usra v15.2d, v1.2d, #16
  add x7, x7, x8, lsl #4
  ldr x9, [x3, #1056]
  shl v1.2d, v21.2d, #40
  sub x8, x15, x8, lsl #52
  ldr x13, [x3, #1064]
  shl v2.2d, v24.2d, #40
  add x8, x8, x5, lsl #4
  ldr x15, [x3, #1072]
  ssra v15.2d, v24.2d, #24
  sub x5, x6, x5, lsl #52
  ldr x6, [x3, #1240]
  usra v20.2d, v1.2d, #16
  add x5, x5, x19, lsl #4
  ldr x21, [x3, #1248]
  usra v23.2d, v2.2d, #16
  sub x19, x22, x19, lsl #52
  ldr x22, [x3, #1192]
  shl v1.2d, v18.2d, #40
  add x19, x19, x14, lsl #4
  ldr x23, [x3, #1200]
  ssra v20.2d, v18.2d, #24
  sub x12, x12, x14, lsl #52
  ldr x14, [x3, #1184]
  ldr q2, [x3, #512]
  add x12, x12, x9, lsl #4
  sub x9, x13, x9, lsl #52
  ssra v23.2d, v21.2d, #24
  add x9, x9, x15, lsl #4
  sub x6, x6, x15, lsl #52
  usra v17.2d, v1.2d, #16
  mov x13, #0xffffffffffff
  add x6, x6, x21, lsl #4
  ldr q1, [x3, #496]
  sub x15, x22, x21, lsl #52
  add x15, x15, x23, lsl #4
  shl v3.2d, v30.2d, #40
  sub x14, x14, x23, lsl #52
  add x4, x4, x25, asr #16
  ldr q4, [x3, #480]
  add x10, x10, x25
  lsl x21, x25, #32
  ssra v0.2d, v14.2d, #24
  and x21, x21, x13
  add x10, x10, x21
  ldr q6, [x3, #464]
  add x10, x10, x20, asr #16
  add x7, x7, x20
  ssra v17.2d, v30.2d, #24
  lsl x21, x20, #32
  and x21, x21, x13
  usra v28.2d, v3.2d, #16
  add x7, x7, x21
  add x8, x8, x25
  shl v3.2d, v14.2d, #40
  add x8, x8, x11
  sub x21, x11, x25
  ldr q7, [x3, #448]
  add x21, x21, x8, asr #32
  bfi x8, x21, #32, #32
  shl v8.2d, v2.2d, #40
  and x8, x8, x13
  add x7, x7, x21, asr #16
  ldr q10, [x3, #288]
  add x5, x5, x20
  add x5, x5, x16
  ssra v28.2d, v31.2d, #24
  sub x20, x16, x20
  add x20, x20, x5, asr #32
  usra v1.2d, v3.2d, #16
  bfi x5, x20, #32, #32
  and x5, x5, x13
  usra v4.2d, v8.2d, #16
  add x8, x8, x20, asr #16
  add x19, x19, x11
  ldr q3, [x3, #432]
  add x19, x19, x17
  sub x11, x17, x11
  shl v8.2d, v6.2d, #40
  add x11, x11, x19, asr #32
  bfi x19, x11, #32, #32
  ldr q11, [x3, #336]
  and x19, x19, x13
  add x5, x5, x11, asr #16
  ssra v1.2d, v2.2d, #24
  add x11, x12, x16
  add x11, x11, x4
  ssra v4.2d, v6.2d, #24
  sub x12, x4, x16
  add x12, x12, x11, asr #32
  usra v7.2d, v8.2d, #16
  bfi x11, x12, #32, #32
  and x11, x11, x13
  shl v2.2d, v10.2d, #40
  add x12, x19, x12, asr #16
  add x9, x9, x17
  FASTP_ADR x27, Lgo_i128_0000ffffffffffff0000ffffffffffff
  ldr q6, [x27]
  add x9, x9, x10
  sub x16, x10, x17
  ssra v7.2d, v10.2d, #24
  add x16, x16, x9, asr #32
  bfi x9, x16, #32, #32
  usra v3.2d, v2.2d, #16
  and x9, x9, x13
  add x11, x11, x16, asr #16
  ssra v23.2d, v11.2d, #16
  add x6, x6, x4
  mov x16, xzr
  add v2.2d, v20.2d, v11.2d
  add x6, x6, x7
  sub x4, x7, x4
  shl v8.2d, v11.2d, #32
  add x4, x4, x6, asr #32
  bfi x6, x4, #32, #32
  add v10.2d, v17.2d, v19.2d
  and x6, x6, x13
  add x4, x9, x4, asr #16
  shl v12.2d, v19.2d, #32
  mov x9, xzr
  add x15, x15, x10
  and v8.16b, v8.16b, v6.16b
  sub x10, x16, x10
  add x10, x10, x15, asr #32
  add v13.2d, v28.2d, v11.2d
  bfi x15, x10, #32, #32
  and x15, x15, x13
  and v12.16b, v12.16b, v6.16b
  ldr x16, [x3, #1472]
  add x6, x6, x10, asr #16
  add v2.2d, v2.2d, v8.2d
  add x10, x14, x7
  sub x7, x9, x7
  add v8.2d, v13.2d, v16.2d
  add x7, x7, x10, asr #32
  bfi x10, x7, #32, #32
  add v10.2d, v10.2d, v12.2d
  and x9, x10, x13
  add x7, x15, x7, asr #16
  ssra v2.2d, v19.2d, #16
  str x9, [x16, #8]
  str x7, [x16, #5448]
  sub v11.2d, v16.2d, v11.2d
  str x6, [x16, #10888]
  str x4, [x16, #16328]
  add v9.2d, v9.2d, v19.2d
  str x11, [x16, #21768]
  str x12, [x16, #27208]
  sub v12.2d, v26.2d, v19.2d
  str x5, [x16, #32648]
  add x27, x16, #0x8, lsl #12
  str x8, [x27, #5320]
  ssra v11.2d, v8.2d, #32
  add v9.2d, v9.2d, v26.2d
  add v5.2d, v5.2d, v16.2d
  trn1 v8.4s, v8.4s, v11.4s
  ssra v10.2d, v11.2d, #16
  ssra v12.2d, v9.2d, #32
  and v8.16b, v8.16b, v6.16b
  add v5.2d, v5.2d, v15.2d
  trn1 v9.4s, v9.4s, v12.4s
  ssra v8.2d, v12.2d, #16
  sub v11.2d, v15.2d, v16.2d
  and v9.16b, v9.16b, v6.16b
  add v0.2d, v0.2d, v26.2d
  ssra v11.2d, v5.2d, #32
  sub v12.2d, v23.2d, v26.2d
  add v0.2d, v0.2d, v23.2d
  trn1 v5.4s, v5.4s, v11.4s
  ssra v9.2d, v11.2d, #16
  ssra v12.2d, v0.2d, #32
  and v5.16b, v5.16b, v6.16b
  add v1.2d, v1.2d, v15.2d
  trn1 v0.4s, v0.4s, v12.4s
  ssra v5.2d, v12.2d, #16
  add v1.2d, v1.2d, v2.2d
  and v0.16b, v0.16b, v6.16b
  sub v11.2d, v2.2d, v15.2d
  add v4.2d, v4.2d, v23.2d
  sub v12.2d, v10.2d, v23.2d
  ssra v11.2d, v1.2d, #32
  add v4.2d, v4.2d, v10.2d
  add v7.2d, v7.2d, v2.2d
  trn1 v1.4s, v1.4s, v11.4s
  ssra v0.2d, v11.2d, #16
  ssra v12.2d, v4.2d, #32
  and v1.16b, v1.16b, v6.16b
  FASTP_ADR x27, Lgo_zeros
  ldr q11, [x27]
  trn1 v4.4s, v4.4s, v12.4s
  ssra v1.2d, v12.2d, #16
  sub v2.2d, v11.2d, v2.2d
  and v4.16b, v4.16b, v6.16b
  add v3.2d, v3.2d, v10.2d
  ssra v2.2d, v7.2d, #32
  FASTP_ADR x27, Lgo_zeros
  ldr q11, [x27]
  trn1 v7.4s, v7.4s, v2.4s
  ssra v4.2d, v2.2d, #16
  sub v2.2d, v11.2d, v10.2d
  and v7.16b, v7.16b, v6.16b
  ssra v2.2d, v3.2d, #32
  trn1 v3.4s, v3.4s, v2.4s
  ssra v7.2d, v2.2d, #16
  and v2.16b, v3.16b, v6.16b
  str q2, [x0]
  str q7, [x0, #5440]
  str q4, [x0, #10880]
  str q1, [x0, #16320]
  str q0, [x0, #21760]
  str q5, [x0, #27200]
  str q9, [x0, #32640]
  str q8, [x0, #38080]
  ret
  udf #0
  udf #0
Lgo_four384_local:
  ldr x4, [x3, #1488]
  cbnz x4, Lgo_four384_local_0
  b Lgo_four384neon_local
Lgo_four384_local_0:
  ptrue p0.d, vl2
  ldr q0, [x2, #32640]
  ldr x4, [x2, #21776]
  ldr x5, [x1, #21776]
  ldr x6, [x1, #27216]
  ldr q1, [x1, #32640]
  ldr x7, [x1, #32656]
  add x27, x1, #0x8, lsl #12
  ldr x8, [x27, #5328]
  ldr q2, [x2, #38080]
  lsl x9, x4, #12
  mul x10, x4, x5
  ldr q3, [x1, #38080]
  ldr x11, [x2, #27216]
  smulh x12, x9, x5
  mul x13, x4, x6
  ldr q4, [x2, #21760]
  smulh x14, x9, x6
  mul x15, x4, x7
  ldr q5, [x2, #27200]
  smulh x16, x9, x7
  mul x17, x4, x8
  shl v6.2d, v0.2d, #12
  smulh x9, x9, x8
  lsl x19, x11, #12
  mul z7.d, z0.d, z1.d
  madd x13, x11, x5, x13
  smulh x20, x19, x5
  add x14, x14, x20
  shl v8.2d, v2.2d, #12
  madd x15, x11, x6, x15
  ldr x20, [x2, #32656]
  mul z9.d, z0.d, z3.d
  smulh x21, x19, x6
  add x16, x16, x21
  shl v10.2d, v4.2d, #12
  madd x17, x11, x7, x17
  smulh x21, x19, x7
  add x9, x9, x21
  ldr q11, [x1, #21760]
  mul x21, x11, x8
  smulh x19, x19, x8
  shl v12.2d, v5.2d, #12
  lsl x22, x20, #12
  madd x15, x20, x5, x15
  mul z13.d, z2.d, z3.d
  smulh x23, x22, x5
  add x16, x16, x23
  sqrdmulh z14.d, z6.d, z1.d
  madd x17, x20, x6, x17
  add x27, x2, #0x8, lsl #12
  ldr x23, [x27, #5328]
  smulh x24, x22, x6
  ldr q15, [x1, #27200]
  add x9, x9, x24
  madd x21, x20, x7, x21
  sqrdmulh z6.d, z6.d, z3.d
  smulh x24, x22, x7
  add x19, x19, x24
  sqrdmulh z16.d, z8.d, z3.d
  mul x24, x20, x8
  smulh x22, x22, x8
  lsl x25, x23, #12
  mla z9.d, p0/m, z2.d, z1.d
  madd x17, x23, x5, x17
  smulh x20, x25, x5
  sub v17.2d, v4.2d, v0.2d
  add x9, x9, x20
  madd x20, x23, x6, x21
  sub v18.2d, v1.2d, v11.2d
  smulh x21, x25, x6
  add x19, x19, x21
  mul z19.d, z4.d, z11.d
  madd x21, x23, x7, x24
  smulh x24, x25, x7
  add x22, x22, x24
  sub v20.2d, v5.2d, v2.2d
  mul x24, x23, x8
  smulh x25, x25, x8
  sub v21.2d, v3.2d, v15.2d
  ldr x8, [x2, #16]
  lsl x23, x8, #12
  sqrdmulh z22.d, z10.d, z11.d
  ldr x7, [x1, #16]
  mul x6, x8, x7
  smulh x11, x23, x7
  sqrdmlah z6.d, z8.d, z1.d
  ldr x5, [x1, #5456]
  mul x4, x8, x5
  ldr q8, [x2, #10880]
  str x25, [x3, #1056]
  smulh x25, x23, x5
  shl v23.2d, v17.2d, #12
  str x24, [x3, #1064]
  ldr x24, [x1, #10896]
  mul z24.d, z4.d, z15.d
  str x22, [x3, #1072]
  mul x22, x8, x24
  str x21, [x3, #1080]
  shl v25.2d, v20.2d, #12
  smulh x21, x23, x24
  str x19, [x3, #1088]
  sqrdmulh z10.d, z10.d, z15.d
  ldr x19, [x1, #16336]
  str x20, [x3, #1096]
  ldr q26, [x1, #10880]
  mul x20, x8, x19
  smulh x23, x23, x19
  mla z7.d, p0/m, z5.d, z15.d
  ldr x8, [x2, #5456]
  str x9, [x3, #1104]
  lsl x9, x8, #12
  sqrdmlah z14.d, z12.d, z15.d
  madd x4, x8, x7, x4
  str x17, [x3, #1112]
  mla z24.d, p0/m, z5.d, z11.d
  smulh x17, x9, x7
  add x17, x25, x17
  shl v27.2d, v8.2d, #12
  madd x22, x8, x5, x22
  smulh x25, x9, x5
  add x21, x21, x25
  ldr q28, [x1, #16320]
  madd x20, x8, x24, x20
  smulh x25, x9, x24
  sqrdmlah z10.d, z12.d, z11.d
  add x23, x23, x25
  madd x10, x8, x19, x10
  ldr q12, [x2, #16320]
  smulh x9, x9, x19
  add x9, x12, x9
  add v29.2d, v7.2d, v19.2d
  ldr x12, [x2, #10896]
  lsl x25, x12, #12
  madd x22, x12, x7, x22
  ldr q30, [x2]
  smulh x8, x25, x7
  add x8, x21, x8
  add v7.2d, v7.2d, v13.2d
  madd x20, x12, x5, x20
  smulh x21, x25, x5
  mul z31.d, z8.d, z26.d
  add x21, x23, x21
  madd x10, x12, x24, x10
  smulh x23, x25, x24
  add v3.2d, v14.2d, v22.2d
  add x9, x9, x23
  madd x13, x12, x19, x13
  add v14.2d, v14.2d, v16.2d
  smulh x23, x25, x19
  add x14, x14, x23
  sqrdmulh z2.d, z27.d, z26.d
  ldr x23, [x2, #16336]
  lsl x25, x23, #12
  mul z1.d, z8.d, z28.d
  madd x20, x23, x7, x20
  smulh x12, x25, x7
  add x12, x21, x12
  shl v0.2d, v12.2d, #12
  madd x10, x23, x5, x10
  smulh x21, x25, x5
  shl v15.2d, v30.2d, #12
  add x9, x9, x21
  madd x13, x23, x24, x13
  add v5.2d, v9.2d, v24.2d
  smulh x21, x25, x24
  add x14, x14, x21
  madd x15, x23, x19, x15
  mla z29.d, p0/m, z17.d, z18.d
  smulh x21, x25, x19
  add x16, x16, x21
  add v11.2d, v6.2d, v10.2d
  ldr x21, [x3, #1112]
  add x25, x10, x6
  sqrdmlah z3.d, z23.d, z18.d
  str x6, [x3, #1120]
  add x6, x9, x11
  ldr q4, [x2, #5440]
  str x11, [x3, #1128]
  add x11, x13, x4
  str x4, [x3, #1136]
  str q16, [x3, #288]
  add x4, x14, x17
  str x17, [x3, #1144]
  shl v16.2d, v4.2d, #12
  add x17, x15, x22
  str x22, [x3, #1152]
  mla z7.d, p0/m, z20.d, z21.d
  add x22, x16, x8
  str x8, [x3, #1160]
  mla z5.d, p0/m, z17.d, z21.d
  add x8, x21, x20
  ldr x21, [x3, #1104]
  str x20, [x3, #1168]
  sqrdmlah z11.d, z23.d, z21.d
  add x20, x21, x12
  ldr x21, [x3, #1096]
  sqrdmlah z14.d, z25.d, z21.d
  add x10, x10, x21
  ldr x21, [x3, #1088]
  ldr q17, [x1]
  add x9, x9, x21
  ldr x21, [x3, #1080]
  add x13, x13, x21
  sqrdmulh z21.d, z27.d, z28.d
  ldr x21, [x3, #1072]
  add x14, x14, x21
  mla z1.d, p0/m, z12.d, z26.d
  ldr x21, [x3, #1064]
  add x15, x15, x21
  mla z5.d, p0/m, z20.d, z18.d
  ldr x21, [x3, #1056]
  add x16, x16, x21
  sqrdmlah z11.d, z25.d, z18.d
  ldr x21, [x2, #16]
  str x12, [x3, #1176]
  ldr x12, [x2, #21776]
  mul z18.d, z12.d, z28.d
  sub x12, x21, x12
  ldr x21, [x1, #21776]
  ldr q20, [x1, #5440]
  sub x7, x21, x7
  ldr x21, [x2, #5456]
  sqrdmlah z21.d, z0.d, z26.d
  str x16, [x3, #1184]
  ldr x16, [x2, #27216]
  sub x16, x21, x16
  sqrdmulh z0.d, z0.d, z28.d
  ldr x21, [x1, #27216]
  sub x5, x21, x5
  mul z23.d, z30.d, z17.d
  ldr x21, [x2, #10896]
  str x15, [x3, #1192]
  add v24.2d, v24.2d, v1.2d
  ldr x15, [x2, #32656]
  sub x15, x21, x15
  sqrdmulh z25.d, z15.d, z17.d
  ldr x21, [x1, #32656]
  sub x21, x21, x24
  add x27, x2, #0x8, lsl #12
  ldr x24, [x27, #5328]
  sub v27.2d, v30.2d, v8.2d
  sub x23, x23, x24
  add x27, x1, #0x8, lsl #12
  ldr x24, [x27, #5328]
  sub v8.2d, v26.2d, v17.2d
  sub x19, x24, x19
  lsl x24, x12, #12
  mul z26.d, z30.d, z20.d
  madd x25, x12, x7, x25
  str x25, [x3, #1200]
  smulh x25, x24, x7
  add v29.2d, v29.2d, v18.2d
  add x6, x6, x25
  madd x11, x12, x5, x11
  sub v30.2d, v4.2d, v12.2d
  smulh x25, x24, x5
  add x4, x4, x25
  sqrdmulh z15.d, z15.d, z20.d
  madd x17, x12, x21, x17
  smulh x25, x24, x21
  add v10.2d, v10.2d, v21.2d
  add x22, x22, x25
  madd x8, x12, x19, x8
  smulh x12, x24, x19
  sub v12.2d, v28.2d, v20.2d
  add x12, x20, x12
  lsl x20, x16, #12
  mla z31.d, p0/m, z4.d, z20.d
  madd x11, x16, x7, x11
  smulh x24, x20, x7
  add v3.2d, v3.2d, v0.2d
  add x4, x4, x24
  madd x17, x16, x5, x17
  shl v28.2d, v27.2d, #12
  smulh x24, x20, x5
  add x22, x22, x24
  madd x8, x16, x21, x8
  sqrdmlah z2.d, z16.d, z20.d
  smulh x24, x20, x21
  add x12, x12, x24
  shl v20.2d, v30.2d, #12
  madd x10, x16, x19, x10
  smulh x16, x20, x19
  mla z26.d, p0/m, z4.d, z17.d
  add x9, x9, x16
  lsl x16, x15, #12
  madd x17, x15, x7, x17
  sqrdmlah z15.d, z16.d, z17.d
  smulh x20, x16, x7
  add x20, x22, x20
  add v16.2d, v31.2d, v23.2d
  madd x8, x15, x5, x8
  smulh x22, x16, x5
  add v18.2d, v31.2d, v18.2d
  add x12, x12, x22
  madd x10, x15, x21, x10
  add v31.2d, v2.2d, v25.2d
  smulh x22, x16, x21
  add x9, x9, x22
  madd x13, x15, x19, x13
  add v0.2d, v2.2d, v0.2d
  smulh x15, x16, x19
  add x14, x14, x15
  add v1.2d, v1.2d, v26.2d
  lsl x15, x23, #12
  madd x8, x23, x7, x8
  add v2.2d, v19.2d, v18.2d
  smulh x7, x15, x7
  ldr x16, [x3, #1192]
  add x7, x12, x7
  mla z16.d, p0/m, z27.d, z8.d
  madd x10, x23, x5, x10
  ldr x12, [x3, #1184]
  add v18.2d, v21.2d, v15.2d
  smulh x5, x15, x5
  ldr x22, [x3, #1056]
  add v0.2d, v22.2d, v0.2d
  add x5, x9, x5
  ldr x9, [x3, #1064]
  sqrdmlah z31.d, z28.d, z8.d
  madd x13, x23, x21, x13
  ldr x24, [x3, #1072]
  smulh x21, x15, x21
  ldr q19, [x3, #288]
  add x14, x14, x21
  ldr x21, [x3, #1080]
  add v21.2d, v24.2d, v26.2d
  madd x16, x23, x19, x16
  ldr x23, [x3, #1088]
  add v22.2d, v10.2d, v15.2d
  smulh x15, x15, x19
  ldr x19, [x3, #1096]
  add x12, x12, x15
  mla z1.d, p0/m, z27.d, z12.d
  ldr x15, [x3, #1104]
  lsl x25, x22, #4
  add v24.2d, v24.2d, v9.2d
  sub x9, x9, x22, lsl #52
  add x9, x9, x24, lsl #4
  add v10.2d, v10.2d, v6.2d
  sub x21, x21, x24, lsl #52
  ldr x22, [x3, #1112]
  sqrdmlah z18.d, z28.d, z12.d
  add x21, x21, x23, lsl #4
  sub x19, x19, x23, lsl #52
  add x19, x19, x15, lsl #4
  ldr q27, [x2]
  sub x15, x22, x15, lsl #52
  add x15, x15, x12, lsl #4
  add v28.2d, v29.2d, v13.2d
  sub x12, x16, x12, lsl #52
  add x12, x12, x14, lsl #4
  str q26, [x3, #304]
  sub x13, x13, x14, lsl #52
  add x13, x13, x5, lsl #4
  add v26.2d, v3.2d, v19.2d
  sub x5, x10, x5, lsl #52
  ldr x10, [x3, #1200]
  add x5, x5, x7, lsl #4
  mla z2.d, p0/m, z30.d, z12.d
  ldr x14, [x3, #1176]
  sub x7, x8, x7, lsl #52
  add v29.2d, v29.2d, v16.2d
  ldr x8, [x3, #1168]
  add x7, x7, x20, lsl #4
  ldr q19, [x2, #21760]
  ldr x16, [x3, #1160]
  sub x17, x17, x20, lsl #52
  ldr x20, [x3, #1152]
  sub v19.2d, v27.2d, v19.2d
  add x17, x17, x4, lsl #4
  ldr x22, [x3, #1144]
  sqrdmlah z0.d, z20.d, z12.d
  sub x4, x11, x4, lsl #52
  ldr x11, [x3, #1136]
  ldr q12, [x1, #21760]
  add x4, x4, x6, lsl #4
  ldr x23, [x3, #1128]
  add v3.2d, v3.2d, v31.2d
  sub x6, x10, x6, lsl #52
  ldr x10, [x3, #1120]
  add x6, x6, x14, lsl #4
  sub v12.2d, v12.2d, v17.2d
  sub x8, x8, x14, lsl #52
  add x8, x8, x16, lsl #4
  ldr q17, [x2, #27200]
  sub x14, x20, x16, lsl #52
  mov x16, #0xffffffffffff
  sub v4.2d, v4.2d, v17.2d
  add x14, x14, x22, lsl #4
  sub x11, x11, x22, lsl #52
  add x11, x11, x23, lsl #4
  ldr q17, [x1, #27200]
  sub x10, x10, x23, lsl #52
  add x12, x12, x25, asr #16
  ldr q27, [x1, #5440]
  add x13, x13, x25
  lsl x20, x25, #32
  sub v17.2d, v17.2d, v27.2d
  and x20, x20, x16
  add x13, x13, x20
  mla z1.d, p0/m, z30.d, z8.d
  add x13, x13, x9, asr #16
  add x5, x5, x9
  lsl x20, x9, #32
  ldr q27, [x2, #10880]
  and x20, x20, x16
  add x5, x5, x20
  ldr q30, [x2, #32640]
  add x7, x7, x25
  add x7, x7, x21
  sub v27.2d, v27.2d, v30.2d
  sub x20, x21, x25
  add x20, x20, x7, asr #32
  bfi x7, x20, #32, #32
  ldr q30, [x1, #32640]
  and x7, x7, x16
  add x5, x5, x20, asr #16
  str q16, [x3, #320]
  add x17, x17, x9
  add x17, x17, x19
  ldr q16, [x1, #10880]
  sub x9, x19, x9
  add x9, x9, x17, asr #32
  sub v16.2d, v30.2d, v16.2d
  bfi x17, x9, #32, #32
  and x17, x17, x16
  add x7, x7, x9, asr #16
  sqrdmlah z18.d, z20.d, z8.d
  add x4, x4, x21
  add x4, x4, x15
  ldr q8, [x2, #16320]
  sub x9, x15, x21
  add x9, x9, x4, asr #32
  ldr q20, [x2, #38080]
  bfi x4, x9, #32, #32
  and x4, x4, x16
  sub v8.2d, v8.2d, v20.2d
  add x9, x17, x9, asr #16
  add x6, x6, x19
  add x6, x6, x12
  ldr q20, [x1, #38080]
  sub x17, x12, x19
  add x17, x17, x6, asr #32
  ldr q30, [x1, #16320]
  bfi x6, x17, #32, #32
  and x6, x6, x16
  sub v20.2d, v20.2d, v30.2d
  add x4, x4, x17, asr #16
  add x8, x8, x15
  add x8, x8, x13
  add v30.2d, v2.2d, v23.2d
  sub x15, x13, x15
  add x15, x15, x8, asr #32
  add v2.2d, v2.2d, v7.2d
  bfi x8, x15, #32, #32
  and x8, x8, x16
  str q23, [x3, #336]
  add x6, x6, x15, asr #16
  add x14, x14, x12
  mul z23.d, z19.d, z12.d
  mov x15, xzr
  add x14, x14, x5
  sub x12, x5, x12
  str q15, [x3, #352]
  add x12, x12, x14, asr #32
  bfi x14, x12, #32, #32
  add v15.2d, v0.2d, v25.2d
  and x14, x14, x16
  add x8, x8, x12, asr #16
  add v0.2d, v0.2d, v14.2d
  mov x12, xzr
  add x11, x11, x13
  sub x13, x15, x13
  str q25, [x3, #368]
  add x13, x13, x11, asr #32
  bfi x11, x13, #32, #32
  mul z25.d, z27.d, z16.d
  and x11, x11, x16
  ldr x15, [x3, #1472]
  str q31, [x3, #384]
  add x13, x14, x13, asr #16
  add x10, x10, x5
  shl v31.2d, v27.2d, #12
  sub x5, x12, x5
  add x5, x5, x10, asr #32
  bfi x10, x5, #32, #32
  str q7, [x3, #400]
  and x10, x10, x16
  add x5, x11, x5, asr #16
  mul z7.d, z27.d, z20.d
  str x10, [x15]
  ldr x10, [x2, #21784]
  str q9, [x3, #416]
  str x5, [x15, #5440]
  ldr x5, [x1, #21784]
  str x13, [x15, #10880]
  shl v9.2d, v8.2d, #12
  str x8, [x15, #16320]
  ldr x8, [x1, #27224]
  str q13, [x3, #432]
  str x6, [x15, #21760]
  str x4, [x15, #27200]
  add v13.2d, v5.2d, v1.2d
  ldr x4, [x1, #32664]
  str x9, [x15, #32640]
  str q1, [x3, #448]
  add x27, x15, #0x8, lsl #12
  str x7, [x27, #5312]
  add x27, x1, #0x8, lsl #12
  ldr x6, [x27, #5336]
  lsl x7, x10, #12
  mul z1.d, z8.d, z20.d
  mul x9, x10, x5
  ldr x11, [x2, #27224]
  str q5, [x3, #464]
  smulh x12, x7, x5
  mul x13, x10, x8
  shl v5.2d, v19.2d, #12
  smulh x14, x7, x8
  mul x16, x10, x4
  str q14, [x3, #480]
  smulh x17, x7, x4
  mul x19, x10, x6
  smulh x7, x7, x6
  add v14.2d, v11.2d, v18.2d
  lsl x20, x11, #12
  madd x13, x11, x5, x13
  str q18, [x3, #496]
  smulh x21, x20, x5
  add x14, x14, x21
  mul z18.d, z19.d, z17.d
  madd x16, x11, x8, x16
  ldr x21, [x2, #32664]
  smulh x22, x20, x8
  str q11, [x3, #512]
  add x17, x17, x22
  madd x19, x11, x4, x19
  shl v11.2d, v4.2d, #12
  smulh x22, x20, x4
  add x7, x7, x22
  str q6, [x3, #528]
  mul x22, x11, x6
  smulh x20, x20, x6
  sqrdmulh z6.d, z31.d, z16.d
  lsl x23, x21, #12
  madd x16, x21, x5, x16
  smulh x24, x23, x5
  sqrdmulh z31.d, z31.d, z20.d
  add x17, x17, x24
  madd x19, x21, x8, x19
  mla z7.d, p0/m, z8.d, z16.d
  add x27, x2, #0x8, lsl #12
  ldr x24, [x27, #5336]
  smulh x25, x23, x8
  str q8, [x3, #544]
  add x7, x7, x25
  madd x22, x21, x4, x22
  smulh x25, x23, x4
  sqrdmulh z8.d, z9.d, z20.d
  add x20, x20, x25
  mul x25, x21, x6
  str q20, [x3, #560]
  smulh x23, x23, x6
  lsl x15, x24, #12
  sqrdmulh z20.d, z5.d, z12.d
  madd x19, x24, x5, x19
  smulh x21, x15, x5
  sqrdmulh z5.d, z5.d, z17.d
  add x7, x7, x21
  madd x21, x24, x8, x22
  smulh x22, x15, x8
  sqrdmlah z31.d, z9.d, z16.d
  add x20, x20, x22
  madd x22, x24, x4, x25
  mla z18.d, p0/m, z4.d, z12.d
  smulh x25, x15, x4
  add x23, x23, x25
  add v9.2d, v30.2d, v23.2d
  mul x25, x24, x6
  smulh x15, x15, x6
  ldr x6, [x2, #24]
  mla z25.d, p0/m, z4.d, z17.d
  lsl x24, x6, #12
  ldr x4, [x1, #24]
  add v24.2d, v24.2d, v7.2d
  mul x8, x6, x4
  smulh x11, x24, x4
  sqrdmlah z6.d, z11.d, z17.d
  ldr x5, [x1, #5464]
  mul x10, x6, x5
  add v15.2d, v15.2d, v20.2d
  str x15, [x3, #1192]
  smulh x15, x24, x5
  str x25, [x3, #1184]
  sub v19.2d, v19.2d, v27.2d
  ldr x25, [x1, #10904]
  str x23, [x3, #1064]
  sqrdmlah z5.d, z11.d, z12.d
  mul x23, x6, x25
  str x22, [x3, #1056]
  sub v11.2d, v16.2d, v12.2d
  smulh x22, x24, x25
  str x20, [x3, #1080]
  ldr x20, [x1, #16344]
  add v12.2d, v28.2d, v1.2d
  str x21, [x3, #1072]
  mul x21, x6, x20
  add v10.2d, v10.2d, v31.2d
  smulh x24, x24, x20
  ldr x6, [x2, #5464]
  add v16.2d, v26.2d, v8.2d
  str x7, [x3, #1096]
  lsl x7, x6, #12
  add v7.2d, v7.2d, v18.2d
  madd x10, x6, x4, x10
  str x19, [x3, #1088]
  smulh x19, x7, x4
  add v18.2d, v21.2d, v18.2d
  add x15, x15, x19
  madd x19, x6, x5, x23
  add v21.2d, v25.2d, v23.2d
  smulh x23, x7, x5
  add x22, x22, x23
  add v1.2d, v25.2d, v1.2d
  madd x21, x6, x25, x21
  smulh x23, x7, x25
  add v20.2d, v6.2d, v20.2d
  add x23, x24, x23
  madd x9, x6, x20, x9
  smulh x7, x7, x20
  add v6.2d, v6.2d, v8.2d
  add x7, x12, x7
  ldr x12, [x2, #10904]
  add v8.2d, v31.2d, v5.2d
  lsl x24, x12, #12
  madd x19, x12, x4, x19
  ldr q23, [x3, #544]
  smulh x6, x24, x4
  add x6, x22, x6
  madd x21, x12, x5, x21
  add v7.2d, v13.2d, v7.2d
  smulh x22, x24, x5
  add x22, x23, x22
  ldr q13, [x3, #560]
  madd x9, x12, x25, x9
  smulh x23, x24, x25
  add v21.2d, v29.2d, v21.2d
  add x7, x7, x23
  madd x13, x12, x20, x13
  add v1.2d, v2.2d, v1.2d
  smulh x23, x24, x20
  add x14, x14, x23
  ldr x23, [x2, #16344]
  add v2.2d, v3.2d, v20.2d
  lsl x24, x23, #12
  madd x21, x23, x4, x21
  ldr q3, [x3, #288]
  smulh x12, x24, x4
  add x12, x22, x12
  add v0.2d, v0.2d, v6.2d
  madd x9, x23, x5, x9
  smulh x22, x24, x5
  add x7, x7, x22
  add v6.2d, v14.2d, v8.2d
  madd x13, x23, x25, x13
  smulh x22, x24, x25
  ldr q8, [x3, #528]
  add x14, x14, x22
  madd x16, x23, x20, x16
  add v5.2d, v22.2d, v5.2d
  smulh x22, x24, x20
  add x17, x17, x22
  sub v4.2d, v4.2d, v23.2d
  ldr x22, [x3, #1088]
  add x24, x9, x8
  str x8, [x3, #1112]
  sub v13.2d, v13.2d, v17.2d
  add x8, x7, x11
  str x11, [x3, #1104]
  ldr q14, [x3, #480]
  add x11, x13, x10
  str x10, [x3, #1200]
  mla z21.d, p0/m, z19.d, z11.d
  add x10, x14, x15
  str x15, [x3, #1168]
  add x15, x16, x19
  shl v17.2d, v19.2d, #12
  str x19, [x3, #1176]
  add x19, x17, x6
  ldr q20, [x3, #512]
  str x6, [x3, #1152]
  add x6, x22, x21
  shl v22.2d, v3.2d, #3
  ldr x22, [x3, #1096]
  str x21, [x3, #1160]
  shl v3.2d, v3.2d, #51
  add x21, x22, x12
  ldr x22, [x3, #1072]
  add x9, x9, x22
  shl v23.2d, v8.2d, #51
  ldr x22, [x3, #1080]
  add x7, x7, x22
  ldr q25, [x3, #432]
  ldr x22, [x3, #1056]
  add x13, x13, x22
  mla z7.d, p0/m, z19.d, z13.d
  ldr x22, [x3, #1064]
  add x14, x14, x22
  ldr q19, [x3, #416]
  ldr x22, [x3, #1184]
  add x16, x16, x22
  ldr x22, [x3, #1192]
  shl v26.2d, v4.2d, #12
  add x17, x17, x22
  ldr x22, [x2, #24]
  shl v27.2d, v14.2d, #51
  str x12, [x3, #1136]
  ldr x12, [x2, #21784]
  ldr q28, [x3, #400]
  sub x12, x22, x12
  ldr x22, [x1, #21784]
  sub x4, x22, x4
  sqrdmlah z2.d, z17.d, z11.d
  ldr x22, [x2, #5464]
  str x17, [x3, #1144]
  shl v29.2d, v20.2d, #51
  ldr x17, [x2, #27224]
  sub x17, x22, x17
  shl v30.2d, v16.2d, #51
  ldr x22, [x1, #27224]
  sub x5, x22, x5
  sqrdmlah z6.d, z17.d, z13.d
  ldr x22, [x2, #10904]
  str x16, [x3, #1120]
  ldr x16, [x2, #32664]
  ldr q17, [x3, #464]
  sub x16, x22, x16
  ldr x22, [x1, #32664]
  sub v3.2d, v25.2d, v3.2d
  sub x22, x22, x25
  add x27, x2, #0x8, lsl #12
  ldr x25, [x27, #5336]
  sub v19.2d, v19.2d, v23.2d
  sub x23, x23, x25
  add x27, x1, #0x8, lsl #12
  ldr x25, [x27, #5336]
  sub x20, x25, x20
  mla z1.d, p0/m, z4.d, z13.d
  lsl x25, x12, #12
  madd x24, x12, x4, x24
  sub v23.2d, v28.2d, v27.2d
  str x24, [x3, #1128]
  smulh x24, x25, x4
  shl v25.2d, v10.2d, #51
  add x8, x8, x24
  madd x11, x12, x5, x11
  sqrdmlah z0.d, z26.d, z13.d
  smulh x24, x25, x5
  add x10, x10, x24
  madd x15, x12, x22, x15
  sub v13.2d, v17.2d, v29.2d
  smulh x24, x25, x22
  add x19, x19, x24
  sub v12.2d, v12.2d, v30.2d
  madd x6, x12, x20, x6
  smulh x12, x25, x20
  mla z7.d, p0/m, z4.d, z11.d
  add x12, x21, x12
  lsl x21, x17, #12
  madd x11, x17, x4, x11
  adr z3.d, [z3.d, z8.d, lsl #3]
  smulh x24, x21, x4
  add x10, x10, x24
  adr z4.d, [z19.d, z14.d, lsl #3]
  madd x15, x17, x5, x15
  smulh x24, x21, x5
  adr z8.d, [z23.d, z20.d, lsl #3]
  add x19, x19, x24
  madd x6, x17, x22, x6
  sub v14.2d, v24.2d, v25.2d
  smulh x24, x21, x22
  add x12, x12, x24
  madd x9, x17, x20, x9
  sqrdmlah z6.d, z26.d, z11.d
  smulh x17, x21, x20
  add x7, x7, x17
  ldr q11, [x3, #496]
  lsl x17, x16, #12
  madd x15, x16, x4, x15
  adr z13.d, [z13.d, z16.d, lsl #3]
  smulh x21, x17, x4
  add x19, x19, x21
  adr z10.d, [z12.d, z10.d, lsl #3]
  madd x6, x16, x5, x6
  smulh x21, x17, x5
  add x12, x12, x21
  shl v12.2d, v2.2d, #51
  madd x9, x16, x22, x9
  smulh x21, x17, x22
  shl v16.2d, v5.2d, #51
  add x7, x7, x21
  madd x13, x16, x20, x13
  adr z14.d, [z14.d, z0.d, lsl #3]
  smulh x16, x17, x20
  add x14, x14, x16
  lsl x16, x23, #12
  shl v0.2d, v0.2d, #51
  madd x6, x23, x4, x6
  smulh x4, x16, x4
  ldr q17, [x3, #448]
  ldr x17, [x3, #1120]
  add x4, x12, x4
  shl v19.2d, v15.2d, #51
  madd x9, x23, x5, x9
  ldr x12, [x3, #1144]
  shl v20.2d, v11.2d, #51
  smulh x5, x16, x5
  ldr x21, [x3, #1192]
  add x5, x7, x5
  sub v12.2d, v21.2d, v12.2d
  ldr x7, [x3, #1184]
  madd x13, x23, x22, x13
  sub v16.2d, v18.2d, v16.2d
  ldr x24, [x3, #1064]
  smulh x22, x16, x22
  sub v0.2d, v1.2d, v0.2d
  add x14, x14, x22
  ldr x22, [x3, #1056]
  madd x17, x23, x20, x17
  shl v1.2d, v6.2d, #51
  ldr x23, [x3, #1080]
  smulh x16, x16, x20
  ldr q18, [x3, #384]
  ldr x20, [x3, #1072]
  add x12, x12, x16
  sub v9.2d, v9.2d, v19.2d
  ldr x16, [x3, #1096]
  lsl x25, x21, #4
  sub v17.2d, v17.2d, v20.2d
  sub x7, x7, x21, lsl #52
  add x7, x7, x24, lsl #4
  sub x21, x22, x24, lsl #52
  ldr q19, [x3, #352]
  ldr x22, [x3, #1088]
  add x21, x21, x23, lsl #4
  adr z5.d, [z12.d, z5.d, lsl #3]
  sub x20, x20, x23, lsl #52
  add x20, x20, x16, lsl #4
  adr z12.d, [z16.d, z15.d, lsl #3]
  sub x16, x22, x16, lsl #52
  add x16, x16, x12, lsl #4
  sub x12, x17, x12, lsl #52
  ldr q15, [x3, #368]
  add x12, x12, x14, lsl #4
  sub x13, x13, x14, lsl #52
  adr z0.d, [z0.d, z6.d, lsl #3]
  add x13, x13, x5, lsl #4
  sub x5, x9, x5, lsl #52
  sub v1.2d, v7.2d, v1.2d
  ldr x9, [x3, #1128]
  add x5, x5, x4, lsl #4
  adr z6.d, [z9.d, z11.d, lsl #3]
  ldr x14, [x3, #1136]
  sub x4, x6, x4, lsl #52
  ldr x6, [x3, #1160]
  ldr q7, [x3, #320]
  add x4, x4, x19, lsl #4
  ldr x17, [x3, #1152]
  adr z9.d, [z17.d, z18.d, lsl #3]
  sub x15, x15, x19, lsl #52
  ldr x19, [x3, #1176]
  ldr q11, [x3, #304]
  add x15, x15, x10, lsl #4
  ldr x22, [x3, #1168]
  shl v16.2d, v18.2d, #51
  sub x10, x11, x10, lsl #52
  ldr x11, [x3, #1200]
  add x10, x10, x8, lsl #4
  ldr q17, [x3, #336]
  ldr x23, [x3, #1104]
  sub x8, x9, x8, lsl #52
  shl v18.2d, v19.2d, #51
  ldr x9, [x3, #1112]
  add x8, x8, x14, lsl #4
  adr z1.d, [z1.d, z2.d, lsl #3]
  sub x6, x6, x14, lsl #52
  add x6, x6, x17, lsl #4
  sub x14, x19, x17, lsl #52
  shl v2.2d, v15.2d, #51
  mov x17, #0xffffffffffff
  add x14, x14, x22, lsl #4
  FASTP_ADR x27, Lgo_i128_0000ffffffffffff0000ffffffffffff
  ldr q20, [x27]
  sub x11, x11, x22, lsl #52
  add x11, x11, x23, lsl #4
  ssra v10.2d, v22.2d, #16
  sub x9, x9, x23, lsl #52
  add x12, x12, x25, asr #16
  sub v7.2d, v7.2d, v16.2d
  add x13, x13, x25
  lsl x19, x25, #32
  and x19, x19, x17
  sub v11.2d, v11.2d, v18.2d
  add x13, x13, x19
  add x13, x13, x7, asr #16
  sub v2.2d, v17.2d, v2.2d
  add x5, x5, x7
  lsl x19, x7, #32
  add v14.2d, v14.2d, v22.2d
  and x19, x19, x17
  add x5, x5, x19
  add x4, x4, x25
  shl v16.2d, v22.2d, #32
  add x4, x4, x21
  sub x19, x21, x25
  add v0.2d, v0.2d, v3.2d
  add x19, x19, x4, asr #32
  bfi x4, x19, #32, #32
  adr z7.d, [z7.d, z19.d, lsl #3]
  and x4, x4, x17
  add x5, x5, x19, asr #16
  adr z11.d, [z11.d, z15.d, lsl #3]
  add x15, x15, x7
  add x15, x15, x20
  sub x7, x20, x7
  shl v15.2d, v3.2d, #32
  add x7, x7, x15, asr #32
  bfi x15, x7, #32, #32
  add v1.2d, v1.2d, v22.2d
  and x15, x15, x17
  add x4, x4, x7, asr #16
  and v16.16b, v16.16b, v20.16b
  add x7, x10, x21
  add x7, x7, x16
  sub x10, x16, x21
  sub v17.2d, v4.2d, v22.2d
  add x10, x10, x7, asr #32
  bfi x7, x10, #32, #32
  add v5.2d, v5.2d, v3.2d
  and x7, x7, x17
  add x10, x15, x10, asr #16
  sub v18.2d, v8.2d, v3.2d
  add x8, x8, x20
  add x8, x8, x12
  and v15.16b, v15.16b, v20.16b
  sub x15, x12, x20
  add x15, x15, x8, asr #32
  bfi x8, x15, #32, #32
  add v1.2d, v1.2d, v4.2d
  and x8, x8, x17
  add x7, x7, x15, asr #16
  add v14.2d, v14.2d, v16.2d
  add x6, x6, x16
  add x6, x6, x13
  add v12.2d, v12.2d, v4.2d
  sub x15, x13, x16
  add x15, x15, x6, asr #32
  add v5.2d, v5.2d, v8.2d
  bfi x6, x15, #32, #32
  and x6, x6, x17
  add x8, x8, x15, asr #16
  sub v4.2d, v13.2d, v4.2d
  add x14, x14, x12
  mov x15, xzr
  add v0.2d, v0.2d, v15.2d
  add x14, x14, x5
  sub x12, x5, x12
  ssra v17.2d, v1.2d, #32
  add x12, x12, x14, asr #32
  bfi x14, x12, #32, #32
  and x14, x14, x17
  ssra v14.2d, v3.2d, #16
  add x6, x6, x12, asr #16
  mov x12, xzr
  add v3.2d, v12.2d, v13.2d
  add x11, x11, x13
  sub x13, x15, x13
  ssra v18.2d, v5.2d, #32
  add x13, x13, x11, asr #32
  bfi x11, x13, #32, #32
  add v6.2d, v6.2d, v8.2d
  and x11, x11, x17
  ldr x15, [x3, #1472]
  add x13, x14, x13, asr #16
  trn1 v1.4s, v1.4s, v17.4s
  add x9, x9, x5
  sub x5, x12, x5
  ssra v0.2d, v17.2d, #16
  add x5, x5, x9, asr #32
  bfi x9, x5, #32, #32
  ssra v4.2d, v3.2d, #32
  and x9, x9, x17
  add x5, x11, x5, asr #16
  str x9, [x15, #8]
  sub v8.2d, v10.2d, v8.2d
  str x5, [x15, #5448]
  str x13, [x15, #10888]
  trn1 v5.4s, v5.4s, v18.4s
  str x6, [x15, #16328]
  str x8, [x15, #21768]
  add v6.2d, v6.2d, v10.2d
  str x7, [x15, #27208]
  str x10, [x15, #32648]
  and v1.16b, v1.16b, v20.16b
  add x27, x15, #0x8, lsl #12
  str x4, [x27, #5320]
  add v9.2d, v9.2d, v13.2d
  trn1 v3.4s, v3.4s, v4.4s
  sub v12.2d, v14.2d, v13.2d
  and v5.16b, v5.16b, v20.16b
  ssra v8.2d, v6.2d, #32
  ssra v1.2d, v18.2d, #16
  add v9.2d, v9.2d, v14.2d
  and v3.16b, v3.16b, v20.16b
  add v7.2d, v7.2d, v10.2d
  ssra v5.2d, v4.2d, #16
  trn1 v4.4s, v6.4s, v8.4s
  ssra v12.2d, v9.2d, #32
  sub v6.2d, v0.2d, v10.2d
  ssra v3.2d, v8.2d, #16
  add v7.2d, v7.2d, v0.2d
  and v4.16b, v4.16b, v20.16b
  add v8.2d, v11.2d, v14.2d
  trn1 v9.4s, v9.4s, v12.4s
  FASTP_ADR x27, Lgo_zeros
  ldr q10, [x27]
  ssra v6.2d, v7.2d, #32
  add v2.2d, v2.2d, v0.2d
  ssra v4.2d, v12.2d, #16
  FASTP_ADR x27, Lgo_zeros
  ldr q11, [x27]
  and v9.16b, v9.16b, v20.16b
  sub v10.2d, v10.2d, v14.2d
  trn1 v7.4s, v7.4s, v6.4s
  sub v0.2d, v11.2d, v0.2d
  ssra v9.2d, v6.2d, #16
  ssra v10.2d, v8.2d, #32
  and v6.16b, v7.16b, v20.16b
  ssra v0.2d, v2.2d, #32
  trn1 v7.4s, v8.4s, v10.4s
  ssra v6.2d, v10.2d, #16
  trn1 v2.4s, v2.4s, v0.4s
  and v7.16b, v7.16b, v20.16b
  and v2.16b, v2.16b, v20.16b
  ssra v7.2d, v0.2d, #16
  str q2, [x0]
  str q7, [x0, #5440]
  str q6, [x0, #10880]
  str q9, [x0, #16320]
  str q4, [x0, #21760]
  str q3, [x0, #27200]
  str q5, [x0, #32640]
  str q1, [x0, #38080]
  ret
  udf #0
  udf #0
Lgo_three521neon_local:
  ldr q0, [x2]
  add x27, x2, #0x8, lsl #12
  ldr x4, [x27, #10768]
  ldr q1, [x2, #5440]
  ldr x5, [x2, #10896]
  ldr q2, [x2, #10880]
  add x27, x1, #0x8, lsl #12
  ldr x6, [x27, #5328]
  xtn v3.2s, v0.2d
  add x27, x1, #0x8, lsl #12
  ldr x7, [x27, #10768]
  xtn v4.2s, v1.2d
  xtn v5.2s, v2.2d
  sub x8, x4, x5
  shl v3.2s, v3.2s, #3
  ldr x9, [x1, #16]
  shl v4.2s, v4.2s, #3
  lsl x10, x8, #4
  ldr q6, [x2, #16320]
  add x11, x6, x6
  shl v5.2s, v5.2s, #3
  ldr q7, [x2, #21760]
  add x27, x2, #0x8, lsl #12
  ldr x12, [x27, #5328]
  sshr v3.2s, v3.2s, #3
  ldr x13, [x2, #5456]
  ldr q8, [x2, #27200]
  mul x14, x8, x11
  sshr v4.2s, v4.2s, #3
  sshr v5.2s, v5.2s, #3
  smulh x11, x10, x11
  rshrn2 v3.4s, v0.2d, #29
  add x15, x7, x7
  rshrn2 v4.4s, v1.2d, #29
  mul x16, x8, x15
  rshrn2 v5.4s, v2.2d, #29
  smulh x17, x10, x15
  xtn v0.2s, v6.2d
  xtn v1.2s, v7.2d
  mul x8, x8, x9
  xtn v2.2s, v8.2d
  smulh x10, x10, x9
  shl v0.2s, v0.2s, #3
  sub x19, x12, x13
  shl v1.2s, v1.2s, #3
  ldr q9, [x2, #32640]
  ldr x20, [x1, #5456]
  shl v2.2s, v2.2s, #3
  lsl x21, x19, #4
  ldr q10, [x2, #38080]
  madd x14, x19, x15, x14
  sshr v0.2s, v0.2s, #3
  smulh x15, x21, x15
  ldr q11, [x2, #43520]
  sshr v1.2s, v1.2s, #3
  ldr x22, [x2, #32656]
  sshr v2.2s, v2.2s, #3
  ldr x23, [x2, #16]
  rshrn2 v0.4s, v6.2d, #29
  add x11, x11, x15
  rshrn2 v1.4s, v7.2d, #29
  madd x15, x19, x9, x16
  rshrn2 v2.4s, v8.2d, #29
  xtn v6.2s, v9.2d
  smulh x16, x21, x9
  xtn v7.2s, v10.2d
  add x16, x17, x16
  xtn v8.2s, v11.2d
  madd x8, x19, x20, x8
  shl v6.2s, v6.2s, #3
  shl v7.2s, v7.2s, #3
  smulh x17, x21, x20
  shl v8.2s, v8.2s, #3
  add x10, x10, x17
  ldr q12, [x1]
  sub x17, x22, x23
  sshr v6.2s, v6.2s, #3
  ldr x19, [x1, #10896]
  ldr q13, [x1, #5440]
  sshr v7.2s, v7.2s, #3
  lsl x21, x17, #4
  ldr q14, [x1, #10880]
  madd x14, x17, x9, x14
  sshr v8.2s, v8.2s, #3
  smulh x24, x21, x9
  rshrn2 v6.4s, v9.2d, #29
  rshrn2 v7.4s, v10.2d, #29
  add x11, x11, x24
  rshrn2 v8.4s, v11.2d, #29
  ldr x24, [x2, #27216]
  FASTP_ADR x27, Lgo_i128_ffffffffffffffff1fffffff1fffffff
  ldr q9, [x27]
  madd x15, x17, x20, x15
  xtn v10.2s, v12.2d
  smulh x25, x21, x20
  xtn v11.2s, v13.2d
  ldr q15, [x1, #16320]
  add x16, x16, x25
  xtn v16.2s, v14.2d
  madd x8, x17, x19, x8
  ldr q17, [x1, #21760]
  ldr x17, [x1, #21776]
  shrn2 v10.4s, v12.2d, #29
  smulh x21, x21, x19
  ldr q12, [x1, #27200]
  shrn2 v11.4s, v13.2d, #29
  add x10, x10, x21
  shrn2 v16.4s, v14.2d, #29
  ldr x21, [x1, #27216]
  and v10.16b, v10.16b, v9.16b
  sub x25, x24, x4
  and v11.16b, v11.16b, v9.16b
  and v13.16b, v16.16b, v9.16b
  lsl x4, x25, #4
  xtn v14.2s, v15.2d
  add x9, x17, x17
  xtn v16.2s, v17.2d
  mul x23, x25, x9
  ldr q18, [x1, #32640]
  smulh x9, x4, x9
  xtn v19.2s, v12.2d
  ldr q20, [x1, #38080]
  add x17, x21, x21
  shrn2 v14.4s, v15.2d, #29
  mul x21, x25, x17
  ldr q15, [x1, #43520]
  smulh x13, x4, x17
  shrn2 v16.4s, v17.2d, #29
  shrn2 v19.4s, v12.2d, #29
  str x10, [x3, #1056]
  and v12.16b, v14.16b, v9.16b
  ldr x10, [x1, #32656]
  and v14.16b, v16.16b, v9.16b
  str x8, [x3, #1064]
  and v16.16b, v19.16b, v9.16b
  add x8, x10, x10
  xtn v17.2s, v18.2d
  xtn v19.2s, v20.2d
  mul x25, x25, x8
  xtn v21.2s, v15.2d
  smulh x4, x4, x8
  shrn2 v17.4s, v18.2d, #29
  ldr x10, [x2, #21776]
  shrn2 v19.4s, v20.2d, #29
  shrn2 v21.4s, v15.2d, #29
  str x16, [x3, #1072]
  and v15.16b, v17.16b, v9.16b
  sub x16, x10, x12
  and v17.16b, v19.16b, v9.16b
  lsl x12, x16, #4
  and v9.16b, v21.16b, v9.16b
  madd x23, x16, x17, x23
  sub v18.4s, v12.4s, v15.4s
  add v19.4s, v6.4s, v6.4s
  smulh x17, x12, x17
  add v20.4s, v7.4s, v7.4s
  add x9, x9, x17
  add v21.4s, v8.4s, v8.4s
  madd x17, x16, x8, x21
  ext v22.16b, v18.16b, v18.16b, #8
  smulh x21, x12, x8
  smull v23.2d, v18.2s, v19.2s
  smull v24.2d, v18.2s, v20.2s
  add x13, x13, x21
  sub v25.4s, v14.4s, v17.4s
  add x21, x6, x6
  smull v26.2d, v18.2s, v21.2s
  madd x16, x16, x21, x25
  smull2 v27.2d, v18.4s, v21.4s
  add v28.4s, v2.4s, v2.4s
  smulh x12, x12, x21
  smull v29.2d, v22.2s, v19.2s
  add x4, x4, x12
  smull v30.2d, v22.2s, v20.2s
  ldr x12, [x2, #16336]
  sub v31.4s, v16.4s, v9.4s
  sub x25, x12, x22
  str q6, [x3, #288]
  smull v6.2d, v22.2s, v21.2s
  lsl x22, x25, #4
  smlal2 v24.2d, v18.4s, v19.4s
  madd x23, x25, x8, x23
  str q7, [x3, #304]
  smulh x8, x22, x8
  ext v7.16b, v25.16b, v25.16b, #8
  smlal2 v26.2d, v18.4s, v20.4s
  add x8, x9, x8
  smlal2 v29.2d, v22.4s, v19.4s
  madd x9, x25, x21, x17
  add v18.4s, v1.4s, v1.4s
  smulh x17, x22, x21
  smlal2 v30.2d, v22.4s, v20.4s
  add x13, x13, x17
  smlal2 v6.2d, v22.4s, v21.4s
  ext v22.16b, v31.16b, v31.16b, #8
  add x17, x7, x7
  smlal v23.2d, v25.2s, v28.2s
  madd x16, x25, x17, x16
  smlal v24.2d, v25.2s, v19.2s
  smulh x17, x22, x17
  str q8, [x3, #320]
  ldr x21, [x1, #16336]
  sub v8.4s, v15.4s, v10.4s
  smlal v26.2d, v25.2s, v20.2s
  add x4, x4, x17
  smlal v29.2d, v7.2s, v28.2s
  sub x17, x5, x24
  str q15, [x3, #336]
  ldr x22, [x2, #5456]
  sub v15.4s, v17.4s, v11.4s
  smlal v30.2d, v7.2s, v19.2s
  lsl x25, x17, #4
  smlal v6.2d, v7.2s, v20.2s
  mul x24, x17, x20
  smlal2 v24.2d, v25.4s, v28.4s
  smulh x7, x25, x20
  smlal2 v26.2d, v25.4s, v19.4s
  mul x20, x17, x19
  str q17, [x3, #352]
  ext v17.16b, v8.16b, v8.16b, #8
  smulh x6, x25, x19
  smlal2 v27.2d, v25.4s, v20.4s
  mul x17, x17, x21
  smlal2 v29.2d, v7.4s, v28.4s
  smulh x25, x25, x21
  ext v25.16b, v15.16b, v15.16b, #8
  smlal2 v30.2d, v7.4s, v19.4s
  sub x5, x22, x10
  smlal2 v6.2d, v7.4s, v20.4s
  lsl x10, x5, #4
  sub v7.4s, v9.4s, v13.4s
  madd x24, x5, x19, x24
  smlal v23.2d, v31.2s, v18.2s
  smulh x22, x10, x19
  smlal v24.2d, v31.2s, v28.2s
  smlal v26.2d, v31.2s, v19.2s
  add x7, x7, x22
  smlal v29.2d, v22.2s, v18.2s
  madd x20, x5, x21, x20
  smlal v30.2d, v22.2s, v28.2s
  smulh x22, x10, x21
  smlal v6.2d, v22.2s, v19.2s
  str q9, [x3, #368]
  add x6, x6, x22
  ext v9.16b, v7.16b, v7.16b, #8
  ldr x22, [x1, #21776]
  smlal2 v24.2d, v31.4s, v18.4s
  madd x5, x5, x22, x17
  smlal2 v26.2d, v31.4s, v28.4s
  smulh x10, x10, x22
  smlal2 v27.2d, v31.4s, v19.4s
  smlal2 v29.2d, v22.4s, v18.4s
  add x10, x25, x10
  sub v31.4s, v10.4s, v12.4s
  ldr x17, [x2, #16]
  smlal2 v30.2d, v22.4s, v28.4s
  sub x25, x17, x12
  smlal2 v6.2d, v22.4s, v19.4s
  lsl x12, x25, #4
  smull v22.2d, v8.2s, v3.2s
  str q10, [x3, #384]
  madd x24, x25, x21, x24
  smull v10.2d, v8.2s, v4.2s
  smulh x17, x12, x21
  str q12, [x3, #400]
  add x7, x7, x17
  smull v12.2d, v8.2s, v5.2s
  str q28, [x3, #416]
  madd x17, x25, x22, x20
  smull v28.2d, v17.2s, v3.2s
  smulh x20, x12, x22
  str q18, [x3, #432]
  add x6, x6, x20
  ext v18.16b, v31.16b, v31.16b, #8
  ldr x20, [x1, #27216]
  str q19, [x3, #448]
  smull v19.2d, v17.2s, v4.2s
  madd x5, x25, x20, x5
  str q27, [x3, #464]
  smulh x12, x12, x20
  smull v27.2d, v17.2s, v5.2s
  add x10, x10, x12
  smlal2 v10.2d, v8.4s, v3.4s
  smlal2 v12.2d, v8.4s, v4.4s
  ldr x12, [x3, #1072]
  smull2 v8.2d, v8.4s, v5.4s
  sub x25, x23, x14
  smlal2 v28.2d, v17.4s, v3.4s
  str x25, [x3, #1080]
  str q6, [x3, #480]
  sub x25, x8, x11
  sub v6.4s, v11.4s, v14.4s
  smlal2 v19.2d, v17.4s, v4.4s
  str x25, [x3, #1088]
  smlal2 v27.2d, v17.4s, v5.4s
  sub x25, x9, x15
  smlal v22.2d, v15.2s, v21.2s
  str x25, [x3, #1096]
  smlal v10.2d, v15.2s, v3.2s
  sub x25, x13, x12
  smlal v12.2d, v15.2s, v4.2s
  smlal v28.2d, v25.2s, v21.2s
  str x25, [x3, #1104]
  ext v17.16b, v6.16b, v6.16b, #8
  ldr x25, [x3, #1064]
  smlal v19.2d, v25.2s, v3.2s
  sub x21, x16, x25
  smlal v27.2d, v25.2s, v4.2s
  smlal2 v10.2d, v15.4s, v21.4s
  str x21, [x3, #1112]
  smlal2 v12.2d, v15.4s, v3.4s
  ldr x21, [x3, #1056]
  smlal2 v8.2d, v15.4s, v4.4s
  sub x19, x4, x21
  smlal2 v28.2d, v25.4s, v21.4s
  sub x23, x24, x23
  sub v15.4s, v13.4s, v16.4s
  smlal2 v19.2d, v25.4s, v3.4s
  sub x8, x7, x8
  smlal2 v27.2d, v25.4s, v4.4s
  sub x9, x17, x9
  smlal v22.2d, v7.2s, v20.2s
  sub x13, x6, x13
  smlal v10.2d, v7.2s, v21.2s
  smlal v12.2d, v7.2s, v3.2s
  sub x16, x5, x16
  smlal v28.2d, v9.2s, v20.2s
  sub x4, x10, x4
  ext v25.16b, v15.16b, v15.16b, #8
  sub x14, x14, x24
  smlal v19.2d, v9.2s, v21.2s
  sub x7, x11, x7
  smlal v27.2d, v9.2s, v3.2s
  smlal2 v10.2d, v7.4s, v20.4s
  ldr x11, [x2, #10896]
  smlal2 v12.2d, v7.4s, v21.4s
  sub x15, x15, x17
  smlal2 v8.2d, v7.4s, v3.4s
  add x27, x1, #0x8, lsl #12
  ldr x17, [x27, #5328]
  smlal2 v28.2d, v9.4s, v20.4s
  smlal2 v19.2d, v9.4s, v21.4s
  sub x6, x12, x6
  smlal2 v27.2d, v9.4s, v3.4s
  ldr x12, [x1, #5456]
  sub v7.2d, v23.2d, v22.2d
  sub x5, x25, x5
  smull v9.2d, v31.2s, v0.2s
  sub x10, x21, x10
  str q13, [x3, #496]
  smull v13.2d, v31.2s, v1.2s
  add x27, x1, #0x8, lsl #12
  ldr x21, [x27, #10768]
  str q11, [x3, #512]
  lsl x24, x11, #4
  smull v11.2d, v31.2s, v2.2s
  add x25, x17, x22
  str q16, [x3, #528]
  add x25, x25, x12
  smull v16.2d, v18.2s, v0.2s
  str q14, [x3, #544]
  add x17, x25, x17
  smull v14.2d, v18.2s, v1.2s
  madd x14, x11, x17, x14
  str q7, [x3, #560]
  str x4, [x3, #1072]
  smull v7.2d, v18.2s, v2.2s
  str q22, [x3, #576]
  smulh x4, x24, x17
  sub v22.2d, v24.2d, v10.2d
  add x4, x7, x4
  smlal2 v13.2d, v31.4s, v0.4s
  add x7, x21, x20
  smlal2 v11.2d, v31.4s, v1.4s
  str x16, [x3, #1064]
  str q10, [x3, #592]
  sub v10.2d, v29.2d, v28.2d
  ldr x16, [x1, #10896]
  smull2 v31.2d, v31.4s, v2.4s
  add x7, x7, x16
  smlal2 v16.2d, v18.4s, v0.4s
  add x21, x7, x21
  str q28, [x3, #608]
  sub v28.2d, v30.2d, v19.2d
  madd x15, x11, x21, x15
  smlal2 v14.2d, v18.4s, v1.4s
  str x13, [x3, #1056]
  smlal2 v7.2d, v18.4s, v2.4s
  smulh x13, x24, x21
  sub v18.2d, v26.2d, v12.2d
  add x6, x6, x13
  smlal v9.2d, v6.2s, v5.2s
  smlal v13.2d, v6.2s, v0.2s
  ldr x13, [x1, #32656]
  str q12, [x3, #624]
  str x9, [x3, #1120]
  ldr q12, [x3, #480]
  ldr x9, [x1, #16336]
  str q19, [x3, #640]
  str x8, [x3, #1128]
  sub v19.2d, v12.2d, v27.2d
  smlal v11.2d, v6.2s, v1.2s
  add x8, x13, x9
  smlal v16.2d, v17.2s, v5.2s
  ldr x9, [x1, #16]
  ldr q12, [x3, #464]
  add x8, x8, x9
  str q27, [x3, #656]
  sub v27.2d, v12.2d, v8.2d
  madd x5, x11, x8, x5
  smlal v14.2d, v17.2s, v0.2s
  ldr x9, [x2, #5456]
  smlal v7.2d, v17.2s, v1.2s
  smulh x11, x24, x8
  ldr q12, [x3, #448]
  add x10, x10, x11
  str q8, [x3, #672]
  add v8.4s, v3.4s, v12.4s
  lsl x11, x9, #4
  smlal2 v13.2d, v6.4s, v5.4s
  madd x14, x9, x21, x14
  smlal2 v11.2d, v6.4s, v0.4s
  smulh x24, x11, x21
  add v12.4s, v0.4s, v0.4s
  smlal2 v31.2d, v6.4s, v1.4s
  add x4, x4, x24
  smlal2 v16.2d, v17.4s, v5.4s
  madd x15, x9, x8, x15
  add v6.4s, v4.4s, v20.4s
  smulh x24, x11, x8
  smlal2 v14.2d, v17.4s, v0.4s
  add x6, x6, x24
  smlal2 v7.2d, v17.4s, v1.4s
  add v17.4s, v5.4s, v21.4s
  madd x5, x9, x25, x5
  smlal v9.2d, v15.2s, v4.2s
  ldr x9, [x2, #16]
  smlal v13.2d, v15.2s, v5.2s
  smulh x11, x11, x25
  add v8.4s, v8.4s, v12.4s
  smlal v11.2d, v15.2s, v0.2s
  add x10, x10, x11
  smlal v16.2d, v25.2s, v4.2s
  lsl x11, x9, #4
  ldr q12, [x3, #432]
  madd x14, x9, x8, x14
  add v6.4s, v6.4s, v12.4s
  smulh x24, x11, x8
  smlal v14.2d, v25.2s, v5.2s
  smlal v7.2d, v25.2s, v0.2s
  add x4, x4, x24
  ldr q12, [x3, #416]
  madd x15, x9, x25, x15
  add v17.4s, v17.4s, v12.4s
  smulh x24, x11, x25
  smlal2 v13.2d, v15.4s, v4.4s
  add x6, x6, x24
  smlal2 v11.2d, v15.4s, v5.4s
  ldr q12, [x3, #336]
  ldr x24, [x3, #240]
  str q21, [x3, #688]
  madd x5, x9, x7, x5
  ext v21.16b, v12.16b, v12.16b, #8
  ldr x9, [x3, #272]
  smlal2 v31.2d, v15.4s, v0.4s
  smlal2 v16.2d, v25.4s, v4.4s
  smulh x7, x11, x7
  ldr q15, [x3, #320]
  mov x11, #0x6
  movk x11, #0xea00, lsl #48
  str q20, [x3, #704]
  add x7, x10, x7
  add v20.4s, v15.4s, v2.4s
  mov x10, #0x6
  movk x10, #0xe900, lsl #48
  smlal2 v14.2d, v25.4s, v5.4s
  smlal2 v7.2d, v25.4s, v0.4s
  add x15, x15, x24
  sub v23.2d, v9.2d, v23.2d
  mov x24, #0x1ffffffffffffff
  ldr q25, [x3, #576]
  sub x15, x15, x6, lsl #60
  sub v9.2d, v25.2d, v9.2d
  ldr q25, [x3, #560]
  add x15, x15, x4, lsl #2
  smlal v25.2d, v12.2s, v8.2s
  add x5, x5, x9
  smlal v22.2d, v12.2s, v6.2s
  mov x9, #0x100000000000000
  smlal v18.2d, v12.2s, v17.2s
  sub x5, x5, x7, lsl #60
  smlal v10.2d, v21.2s, v8.2s
  add v20.4s, v20.4s, v5.4s
  add x5, x5, x6, lsl #2
  sub v24.2d, v13.2d, v24.2d
  add x27, x2, #0x8, lsl #12
  ldr x6, [x27, #10768]
  smlal v28.2d, v21.2s, v6.2s
  add x15, x15, x11
  smlal v19.2d, v21.2s, v17.2s
  add x5, x5, x10
  sub v29.2d, v16.2d, v29.2d
  smlal2 v22.2d, v12.4s, v8.4s
  ldr x10, [x3, #1080]
  smlal2 v18.2d, v12.4s, v6.4s
  and x24, x5, x24
  sub v30.2d, v14.2d, v30.2d
  sub x9, x24, x9
  smlal2 v27.2d, v12.4s, v17.4s
  smlal2 v10.2d, v21.4s, v8.4s
  ldr x24, [x3, #1088]
  sub v12.2d, v11.2d, v26.2d
  add x9, x9, x15, asr #58
  smlal2 v28.2d, v21.4s, v6.4s
  lsl x25, x6, #4
  smlal2 v19.2d, v21.4s, v17.4s
  add x22, x17, x22
  ldr q17, [x3, #480]
  ldr q21, [x3, #352]
  add x12, x22, x12
  sub v17.2d, v7.2d, v17.2d
  madd x10, x6, x12, x10
  smlal v22.2d, v21.2s, v8.2s
  smulh x12, x25, x12
  smlal v18.2d, v21.2s, v6.2s
  ldr q26, [x3, #464]
  add x12, x24, x12
  sub v26.2d, v31.2d, v26.2d
  add x20, x21, x20
  smlal2 v27.2d, v21.4s, v6.4s
  add x16, x20, x16
  ldr q15, [x3, #608]
  ldr x24, [x3, #1096]
  sub v15.2d, v15.2d, v16.2d
  smlal2 v18.2d, v21.4s, v8.4s
  madd x24, x6, x16, x24
  ldr q16, [x3, #592]
  str x9, [x3, #1080]
  sub v13.2d, v16.2d, v13.2d
  smulh x9, x25, x16
  ldr q16, [x3, #368]
  smlal2 v27.2d, v16.4s, v8.4s
  str x15, [x3, #1088]
  str q9, [x3, #576]
  ldr x15, [x3, #1104]
  ldr q9, [x3, #640]
  add x9, x15, x9
  sub v9.2d, v9.2d, v14.2d
  add x8, x8, x13
  smlal v18.2d, v16.2s, v8.2s
  ldr q14, [x3, #624]
  ldr x13, [x1, #16336]
  sub v11.2d, v14.2d, v11.2d
  add x13, x8, x13
  ldr q14, [x3, #656]
  ldr x15, [x3, #1112]
  sub v7.2d, v14.2d, v7.2d
  madd x6, x6, x13, x15
  ldr q14, [x3, #672]
  sub v14.2d, v14.2d, v31.2d
  smulh x15, x25, x13
  add v20.4s, v20.4s, v20.4s
  add x15, x19, x15
  ext v31.16b, v21.16b, v21.16b, #8
  add x27, x2, #0x8, lsl #12
  ldr x19, [x27, #5328]
  str q14, [x3, #560]
  ldr q14, [x3, #304]
  lsl x25, x19, #4
  str q7, [x3, #336]
  madd x10, x19, x16, x10
  add v7.4s, v14.4s, v1.4s
  smulh x16, x25, x16
  smlal v25.2d, v21.2s, v20.2s
  add x12, x12, x16
  smlal2 v22.2d, v21.4s, v20.4s
  ext v21.16b, v16.16b, v16.16b, #8
  madd x16, x19, x13, x24
  smlal v10.2d, v31.2s, v20.2s
  smulh x24, x25, x13
  smlal v28.2d, v31.2s, v8.2s
  add x9, x9, x24
  add v23.2d, v23.2d, v27.2d
  smlal v19.2d, v31.2s, v6.2s
  madd x6, x19, x22, x6
  add v7.4s, v7.4s, v4.4s
  ldr x19, [x2, #32656]
  smlal v22.2d, v16.2s, v20.2s
  smulh x24, x25, x22
  smlal2 v10.2d, v31.4s, v20.4s
  add x15, x15, x24
  smlal2 v28.2d, v31.4s, v8.4s
  add v27.4s, v0.4s, v3.4s
  lsl x24, x19, #4
  smlal2 v19.2d, v31.4s, v6.4s
  madd x10, x19, x13, x10
  ldr q6, [x3, #448]
  smulh x13, x24, x13
  smlal2 v18.2d, v16.4s, v20.4s
  add x12, x12, x13
  add v31.4s, v1.4s, v4.4s
  add v7.4s, v7.4s, v7.4s
  ldr x13, [x3, #16]
  smlal v28.2d, v21.2s, v20.2s
  madd x16, x19, x22, x16
  smlal v19.2d, v21.2s, v8.2s
  smulh x25, x24, x22
  add v6.4s, v27.4s, v6.4s
  smlal2 v28.2d, v21.4s, v20.4s
  add x9, x9, x25
  ldr q20, [x3, #704]
  madd x6, x19, x20, x6
  add v27.4s, v31.4s, v20.4s
  ldr x19, [x3, #48]
  smlal v25.2d, v16.2s, v7.2s
  smulh x24, x24, x20
  smlal v10.2d, v21.2s, v7.2s
  add v31.4s, v2.4s, v5.4s
  add x15, x15, x24
  smlal2 v22.2d, v16.4s, v7.4s
  ldr x24, [x3, #80]
  smlal2 v19.2d, v21.4s, v8.4s
  add x10, x10, x13
  ldr q8, [x3, #400]
  ext v16.16b, v8.16b, v8.16b, #8
  sub x10, x10, x12, lsl #60
  smlal2 v10.2d, v21.4s, v7.4s
  mov x13, #0xc
  movk x13, #0xea00, lsl #48
  ldr q7, [x3, #688]
  add x7, x10, x7, lsl #3
  smlal v23.2d, v8.2s, v6.2s
  add x10, x16, x19
  add v21.4s, v5.4s, v7.4s
  add v31.4s, v31.4s, v7.4s
  sub x10, x10, x9, lsl #60
  smlal v24.2d, v8.2s, v27.2s
  mov x16, #0x3ffffffffffffff
  smlal v29.2d, v16.2s, v6.2s
  add x10, x10, x12, lsl #2
  smlal v30.2d, v16.2s, v27.2s
  str q25, [x3, #480]
  mov x12, #0x200000000000000
  ldr q25, [x3, #544]
  add x6, x6, x24
  ext v7.16b, v25.16b, v25.16b, #8
  sub x6, x6, x15, lsl #60
  smlal2 v24.2d, v8.4s, v6.4s
  add x6, x6, x9, lsl #2
  str q18, [x3, #464]
  ldr q18, [x3, #416]
  add x7, x7, x13
  add v18.4s, v21.4s, v18.4s
  add x9, x10, x11
  smlal v12.2d, v8.2s, v31.2s
  add x6, x6, x11
  smlal v17.2d, v16.2s, v31.2s
  and x10, x7, x16
  add v21.4s, v4.4s, v20.4s
  smlal2 v26.2d, v8.4s, v31.4s
  sub x10, x10, x12
  smlal2 v29.2d, v16.4s, v6.4s
  ldr x13, [x2, #27216]
  ldr q20, [x3, #528]
  add x5, x10, x5, asr #57
  str q22, [x3, #608]
  ext v22.16b, v20.16b, v20.16b, #8
  and x10, x9, x16
  smlal2 v12.2d, v8.4s, v27.4s
  sub x10, x10, x12
  smlal2 v30.2d, v16.4s, v27.4s
  ldr x19, [x3, #1128]
  ldr q8, [x3, #288]
  add x7, x10, x7, asr #58
  add v0.4s, v8.4s, v0.4s
  smlal2 v17.2d, v16.4s, v31.4s
  ldr x10, [x3, #1120]
  ldr q8, [x3, #432]
  and x24, x6, x16
  smlal v23.2d, v25.2s, v18.2s
  sub x24, x24, x12
  add v8.4s, v21.4s, v8.4s
  smlal v24.2d, v25.2s, v6.2s
  add x9, x24, x9, asr #58
  ldr q16, [x3, #320]
  ldr x24, [x3, #1056]
  smlal v12.2d, v25.2s, v27.2s
  lsl x25, x13, #4
  add v14.4s, v14.4s, v1.4s
  madd x23, x13, x22, x23
  smlal v29.2d, v7.2s, v18.2s
  smlal v30.2d, v7.2s, v6.2s
  smulh x22, x25, x22
  add v0.4s, v0.4s, v3.4s
  add x19, x19, x22
  smlal v17.2d, v7.2s, v27.2s
  madd x10, x13, x20, x10
  ldr q3, [x3, #384]
  smulh x22, x25, x20
  smlal2 v24.2d, v25.4s, v18.4s
  add v16.4s, v16.4s, v2.4s
  add x22, x24, x22
  smlal2 v12.2d, v25.4s, v6.4s
  ldr x24, [x3, #1064]
  smlal2 v26.2d, v25.4s, v27.4s
  madd x13, x13, x8, x24
  add v14.4s, v14.4s, v4.4s
  smlal2 v29.2d, v7.4s, v18.4s
  smulh x24, x25, x8
  smlal2 v30.2d, v7.4s, v6.4s
  ldr x25, [x3, #1072]
  ext v21.16b, v3.16b, v3.16b, #8
  add x24, x25, x24
  smlal2 v17.2d, v7.4s, v27.4s
  ldr x25, [x2, #21776]
  ldr q7, [x3, #512]
  smlal v23.2d, v20.2s, v8.2s
  lsl x12, x25, #4
  add v16.4s, v16.4s, v5.4s
  madd x23, x25, x20, x23
  smlal v24.2d, v20.2s, v18.2s
  smulh x20, x12, x20
  smlal v12.2d, v20.2s, v6.2s
  add v2.4s, v2.4s, v5.4s
  add x19, x19, x20
  smlal v29.2d, v22.2s, v8.2s
  madd x10, x25, x8, x10
  ldr q5, [x3, #688]
  smulh x20, x12, x8
  smlal v30.2d, v22.2s, v18.2s
  add x20, x22, x20
  ext v25.16b, v7.16b, v7.16b, #8
  smlal v17.2d, v22.2s, v6.2s
  madd x13, x25, x17, x13
  ldr q27, [x3, #496]
  ldr x22, [x2, #16336]
  smlal2 v24.2d, v20.4s, v8.4s
  smulh x12, x12, x17
  add v1.4s, v1.4s, v4.4s
  smlal2 v12.2d, v20.4s, v18.4s
  add x12, x24, x12
  ldr q4, [x3, #704]
  lsl x24, x22, #4
  smlal2 v26.2d, v20.4s, v6.4s
  madd x23, x22, x8, x23
  add v2.4s, v2.4s, v5.4s
  smulh x8, x24, x8
  smlal2 v29.2d, v22.4s, v8.4s
  smlal2 v30.2d, v22.4s, v18.4s
  add x8, x19, x8
  ext v5.16b, v27.16b, v27.16b, #8
  ldr x19, [x3, #112]
  ldr q8, [x3, #336]
  madd x10, x22, x17, x10
  smlal2 v17.2d, v22.4s, v6.4s
  smulh x17, x24, x17
  smlal v13.2d, v3.2s, v14.2s
  ldr q6, [x3, #576]
  add x17, x20, x17
  add v1.4s, v1.4s, v4.4s
  ldr x20, [x3, #144]
  smlal v11.2d, v3.2s, v16.2s
  madd x13, x22, x21, x13
  smlal v15.2d, v21.2s, v0.2s
  shl v4.2d, v10.2d, #35
  smulh x21, x24, x21
  ldr q18, [x3, #560]
  ldr x22, [x3, #176]
  smlal v9.2d, v21.2s, v14.2s
  add x12, x12, x21
  smlal v8.2d, v21.2s, v16.2s
  add x19, x23, x19
  shl v20.2d, v28.2d, #35
  add v6.2d, v6.2d, v26.2d
  sub x19, x19, x8, lsl #60
  ldr q22, [x3, #608]
  ldr x21, [x3, #208]
  smlal v6.2d, v3.2s, v0.2s
  add x15, x19, x15, lsl #2
  smlal2 v13.2d, v3.4s, v0.4s
  smlal2 v11.2d, v3.4s, v14.4s
  add x10, x10, x20
  smlal2 v18.2d, v3.4s, v16.4s
  sub x10, x10, x17, lsl #60
  shl v3.2d, v19.2d, #35
  add x8, x10, x8, lsl #2
  smlal2 v15.2d, v21.4s, v0.4s
  add x10, x13, x22
  ldr q26, [x3, #464]
  smlal2 v9.2d, v21.4s, v14.4s
  sub x10, x10, x12, lsl #60
  usra v22.2d, v20.2d, #6
  add x10, x10, x17, lsl #2
  smlal2 v8.2d, v21.4s, v16.4s
  add x13, x14, x21
  smlal v6.2d, v7.2s, v2.2s
  mov x14, #0x200000000000000
  shl v16.2d, v29.2d, #35
  smlal v13.2d, v7.2s, v0.2s
  sub x4, x13, x4, lsl #60
  smlal v11.2d, v7.2s, v14.2s
  add x4, x4, x12, lsl #2
  usra v26.2d, v3.2d, #6
  add x12, x15, x11
  smlal v15.2d, v25.2s, v2.2s
  smlal v9.2d, v25.2s, v0.2s
  add x8, x8, x11
  ssra v22.2d, v10.2d, #29
  add x10, x10, x11
  smlal v8.2d, v25.2s, v14.2s
  add x4, x4, x11
  ldr q3, [x3, #32]
  and x11, x12, x16
  smlal2 v13.2d, v7.4s, v2.4s
  usra v23.2d, v16.2d, #6
  sub x11, x11, x14
  smlal2 v11.2d, v7.4s, v0.4s
  add x6, x11, x6, asr #58
  smlal2 v18.2d, v7.4s, v14.4s
  and x11, x8, x16
  ssra v26.2d, v28.2d, #29
  smlal2 v15.2d, v25.4s, v2.4s
  sub x11, x11, x14
  ldr q7, [x3, #64]
  ldr x13, [x3, #1088]
  smlal2 v9.2d, v25.4s, v0.4s
  add x11, x11, x12, asr #58
  add v3.2d, v22.2d, v3.2d
  and x12, x10, x16
  smlal2 v8.2d, v25.4s, v14.4s
  smlal v6.2d, v27.2s, v1.2s
  sub x12, x12, x14
  ssra v23.2d, v19.2d, #29
  ldr x15, [x3, #1472]
  smlal v13.2d, v27.2s, v2.2s
  add x8, x12, x8, asr #58
  ldr q10, [x3, #96]
  smlal v11.2d, v27.2s, v0.2s
  and x12, x4, x16
  add v7.2d, v26.2d, v7.2d
  sub x12, x12, x14
  smlal v15.2d, v5.2s, v1.2s
  add x10, x12, x10, asr #58
  smlal v9.2d, v5.2s, v2.2s
  and x12, x13, x16
  shl v14.2d, v30.2d, #35
  smlal v8.2d, v5.2s, v0.2s
  sub x12, x12, x14
  smlal2 v13.2d, v27.4s, v1.4s
  add x4, x12, x4, asr #58
  add v10.2d, v23.2d, v10.2d
  str x5, [x15]
  smlal2 v11.2d, v27.4s, v2.4s
  ldr x5, [x3, #1080]
  smlal2 v18.2d, v27.4s, v0.4s
  shl v16.2d, v17.2d, #35
  str x7, [x15, #5440]
  smlal2 v15.2d, v5.4s, v1.4s
  str x9, [x15, #10880]
  smlal2 v9.2d, v5.4s, v2.4s
  str x6, [x15, #16320]
  usra v24.2d, v14.2d, #6
  ldr q1, [x3, #128]
  str x11, [x15, #21760]
  smlal2 v8.2d, v5.4s, v0.4s
  str x8, [x15, #27200]
  ldr q0, [x3, #160]
  str x10, [x15, #32640]
  FASTP_ADR x27, Lgo_i128_02000000000000000200000000000000
  ldr q2, [x27]
  add x27, x15, #0x8, lsl #12
  str x4, [x27, #5312]
  ldr q5, [x3, #480]
  usra v12.2d, v16.2d, #6
  add x27, x15, #0x8, lsl #12
  str x5, [x27, #10752]
  ssra v24.2d, v29.2d, #29
  add v3.2d, v3.2d, v2.2d
  ssra v12.2d, v30.2d, #29
  ssra v18.2d, v8.2d, #29
  add v1.2d, v24.2d, v1.2d
  add v0.2d, v12.2d, v0.2d
  add v5.2d, v5.2d, v18.2d
  shl v12.2d, v15.2d, #35
  ldr q14, [x3]
  shl v16.2d, v9.2d, #35
  ldr q19, [x3, #192]
  add v5.2d, v5.2d, v18.2d
  ldr q18, [x3, #224]
  usra v6.2d, v12.2d, #6
  usra v13.2d, v16.2d, #6
  usra v5.2d, v4.2d, #6
  ssra v6.2d, v17.2d, #29
  ssra v13.2d, v15.2d, #29
  add v4.2d, v5.2d, v14.2d
  add v5.2d, v6.2d, v19.2d
  add v6.2d, v13.2d, v18.2d
  shl v8.2d, v8.2d, #35
  add v4.2d, v4.2d, v2.2d
  ldr q12, [x3, #256]
  add v7.2d, v7.2d, v2.2d
  usra v11.2d, v8.2d, #6
  add v8.2d, v10.2d, v2.2d
  add v1.2d, v1.2d, v2.2d
  ssra v11.2d, v9.2d, #29
  add v0.2d, v0.2d, v2.2d
  add v5.2d, v5.2d, v2.2d
  add v9.2d, v11.2d, v12.2d
  add v6.2d, v6.2d, v2.2d
  FASTP_ADR x27, Lgo_i128_01000000000000000100000000000000
  ldr q10, [x27]
  FASTP_ADR x27, Lgo_i128_03ffffffffffffff03ffffffffffffff
  ldr q11, [x27]
  FASTP_ADR x27, Lgo_i128_01ffffffffffffff01ffffffffffffff
  ldr q12, [x27]
  add v9.2d, v9.2d, v10.2d
  and v13.16b, v4.16b, v11.16b
  and v14.16b, v3.16b, v11.16b
  and v15.16b, v7.16b, v11.16b
  sub v13.2d, v13.2d, v2.2d
  sub v14.2d, v14.2d, v2.2d
  sub v15.2d, v15.2d, v2.2d
  ssra v13.2d, v9.2d, #57
  ssra v14.2d, v4.2d, #58
  ssra v15.2d, v3.2d, #58
  and v3.16b, v8.16b, v11.16b
  and v4.16b, v1.16b, v11.16b
  and v16.16b, v0.16b, v11.16b
  sub v3.2d, v3.2d, v2.2d
  sub v4.2d, v4.2d, v2.2d
  sub v16.2d, v16.2d, v2.2d
  ssra v3.2d, v7.2d, #58
  ssra v4.2d, v8.2d, #58
  ssra v16.2d, v1.2d, #58
  and v1.16b, v5.16b, v11.16b
  and v7.16b, v6.16b, v11.16b
  and v8.16b, v9.16b, v12.16b
  sub v1.2d, v1.2d, v2.2d
  sub v2.2d, v7.2d, v2.2d
  sub v7.2d, v8.2d, v10.2d
  ssra v1.2d, v0.2d, #58
  ssra v2.2d, v5.2d, #58
  ssra v7.2d, v6.2d, #58
  str q13, [x0]
  str q14, [x0, #5440]
  str q15, [x0, #10880]
  str q3, [x0, #16320]
  str q4, [x0, #21760]
  str q16, [x0, #27200]
  str q1, [x0, #32640]
  str q2, [x0, #38080]
  str q7, [x0, #43520]
  ret
  udf #0
  udf #0
Lgo_three521_local:
  ldr x4, [x3, #1488]
  cbnz x4, Lgo_three521_local_0
  b Lgo_three521neon_local
Lgo_three521_local_0:
  ptrue p0.d, vl2
  ldr q0, [x2, #43520]
  add x27, x2, #0x8, lsl #12
  ldr x4, [x27, #10768]
  ldr x5, [x2, #10896]
  ldr q1, [x2, #10880]
  add x27, x1, #0x8, lsl #12
  ldr x6, [x27, #5328]
  ldr q2, [x1, #38080]
  add x27, x1, #0x8, lsl #12
  ldr x7, [x27, #10768]
  sub x8, x4, x5
  ldr q3, [x1, #43520]
  ldr x9, [x1, #16]
  ldr q4, [x2, #38080]
  lsl x10, x8, #4
  add x11, x6, x6
  ldr q5, [x2, #5440]
  add x27, x2, #0x8, lsl #12
  ldr x12, [x27, #5328]
  ldr q6, [x2, #32640]
  ldr x13, [x2, #5456]
  ldr q7, [x2]
  mul x14, x8, x11
  smulh x11, x10, x11
  sub v8.2d, v0.2d, v1.2d
  add x15, x7, x7
  add v9.2d, v2.2d, v2.2d
  mul x16, x8, x15
  smulh x17, x10, x15
  ldr q10, [x1]
  mul x8, x8, x9
  add v11.2d, v3.2d, v3.2d
  smulh x10, x10, x9
  sub x19, x12, x13
  sub v12.2d, v4.2d, v5.2d
  ldr x20, [x1, #5456]
  ldr q13, [x2, #27200]
  lsl x21, x19, #4
  sub v14.2d, v6.2d, v7.2d
  madd x14, x19, x15, x14
  smulh x15, x21, x15
  shl v15.2d, v8.2d, #3
  ldr x22, [x2, #32656]
  ldr q16, [x1, #21760]
  ldr x23, [x2, #16]
  add x11, x11, x15
  mul z17.d, z8.d, z9.d
  madd x15, x19, x9, x16
  mul z18.d, z8.d, z11.d
  smulh x16, x21, x9
  shl v19.2d, v12.2d, #3
  add x16, x17, x16
  madd x8, x19, x20, x8
  mul z8.d, z8.d, z10.d
  smulh x17, x21, x20
  ldr q20, [x1, #27200]
  add x10, x10, x17
  sub x17, x22, x23
  shl v21.2d, v14.2d, #3
  ldr x19, [x1, #10896]
  sub v22.2d, v13.2d, v0.2d
  lsl x21, x17, #4
  madd x14, x17, x9, x14
  ldr q23, [x1, #32640]
  smulh x24, x21, x9
  sqrdmulh z9.d, z15.d, z9.d
  add x11, x11, x24
  add v24.2d, v16.2d, v16.2d
  ldr x24, [x2, #27216]
  madd x15, x17, x20, x15
  sqrdmulh z25.d, z15.d, z11.d
  smulh x25, x21, x20
  ldr q26, [x2, #21760]
  add x16, x16, x25
  madd x8, x17, x19, x8
  sqrdmulh z15.d, z15.d, z10.d
  ldr x17, [x1, #21776]
  shl v27.2d, v22.2d, #3
  smulh x21, x21, x19
  add x10, x10, x21
  ldr q28, [x1, #5440]
  ldr x21, [x1, #27216]
  add v29.2d, v20.2d, v20.2d
  sub x25, x24, x4
  mla z17.d, p0/m, z12.d, z11.d
  lsl x4, x25, #4
  add x9, x17, x17
  add v30.2d, v23.2d, v23.2d
  mul x23, x25, x9
  mla z18.d, p0/m, z12.d, z10.d
  smulh x9, x4, x9
  add x17, x21, x21
  sqrdmlah z9.d, z19.d, z11.d
  mul x21, x25, x17
  sub v11.2d, v26.2d, v4.2d
  smulh x13, x4, x17
  sqrdmlah z25.d, z19.d, z10.d
  str x10, [x3, #1056]
  ldr x10, [x1, #32656]
  mla z8.d, p0/m, z12.d, z28.d
  str x8, [x3, #1064]
  ldr q12, [x2, #16320]
  add x8, x10, x10
  mul x25, x25, x8
  sqrdmlah z15.d, z19.d, z28.d
  smulh x4, x4, x8
  ldr q19, [x1, #10880]
  ldr x10, [x2, #21776]
  str x16, [x3, #1072]
  shl v31.2d, v11.2d, #3
  sub x16, x10, x12
  mla z17.d, p0/m, z14.d, z10.d
  lsl x12, x16, #4
  add v4.2d, v2.2d, v2.2d
  madd x23, x16, x17, x23
  smulh x17, x12, x17
  sqrdmlah z9.d, z21.d, z10.d
  add x9, x9, x17
  mla z18.d, p0/m, z14.d, z28.d
  madd x17, x16, x8, x21
  smulh x21, x12, x8
  sub v0.2d, v12.2d, v6.2d
  add x13, x13, x21
  sqrdmlah z25.d, z21.d, z28.d
  add x21, x6, x6
  madd x16, x16, x21, x25
  mla z8.d, p0/m, z14.d, z19.d
  smulh x12, x12, x21
  sqrdmlah z15.d, z21.d, z19.d
  add x4, x4, x12
  shl v14.2d, v0.2d, #3
  ldr x12, [x2, #16336]
  sub x25, x12, x22
  mul z21.d, z22.d, z24.d
  lsl x22, x25, #4
  add v6.2d, v3.2d, v3.2d
  madd x23, x25, x8, x23
  smulh x8, x22, x8
  sqrdmulh z24.d, z27.d, z24.d
  add x8, x9, x8
  mul z10.d, z22.d, z29.d
  madd x9, x25, x21, x17
  sub v23.2d, v1.2d, v13.2d
  smulh x17, x22, x21
  add x13, x13, x17
  sqrdmulh z13.d, z27.d, z29.d
  add x17, x7, x7
  mul z22.d, z22.d, z30.d
  madd x16, x25, x17, x16
  smulh x17, x22, x17
  sqrdmulh z27.d, z27.d, z30.d
  ldr x21, [x1, #16336]
  shl v3.2d, v23.2d, #3
  add x4, x4, x17
  sub x17, x5, x24
  mla z21.d, p0/m, z11.d, z29.d
  ldr x22, [x2, #5456]
  sqrdmlah z24.d, z31.d, z29.d
  lsl x25, x17, #4
  mla z10.d, p0/m, z11.d, z30.d
  mul x24, x17, x20
  smulh x7, x25, x20
  sub v29.2d, v5.2d, v26.2d
  mul x20, x17, x19
  sqrdmlah z13.d, z31.d, z30.d
  smulh x6, x25, x19
  mul x17, x17, x21
  mla z22.d, p0/m, z11.d, z4.d
  smulh x25, x25, x21
  sqrdmlah z27.d, z31.d, z4.d
  sub x5, x22, x10
  lsl x10, x5, #4
  shl v11.2d, v29.2d, #3
  madd x24, x5, x19, x24
  mla z21.d, p0/m, z0.d, z30.d
  smulh x22, x10, x19
  sqrdmlah z24.d, z14.d, z30.d
  add x7, x7, x22
  madd x20, x5, x21, x20
  mla z10.d, p0/m, z0.d, z4.d
  smulh x22, x10, x21
  sub v30.2d, v7.2d, v12.2d
  add x6, x6, x22
  ldr x22, [x1, #21776]
  sqrdmlah z13.d, z14.d, z4.d
  madd x5, x5, x22, x17
  mla z22.d, p0/m, z0.d, z6.d
  smulh x10, x10, x22
  sqrdmlah z27.d, z14.d, z6.d
  add x10, x25, x10
  ldr x17, [x2, #16]
  shl v0.2d, v30.2d, #3
  sub x25, x17, x12
  mul z4.d, z23.d, z28.d
  lsl x12, x25, #4
  madd x24, x25, x21, x24
  ldr q6, [x1, #16320]
  smulh x17, x12, x21
  sqrdmulh z14.d, z3.d, z28.d
  add x7, x7, x17
  madd x17, x25, x22, x20
  mul z31.d, z23.d, z19.d
  smulh x20, x12, x22
  sub v12.2d, v21.2d, v17.2d
  add x6, x6, x20
  sub v26.2d, v24.2d, v9.2d
  ldr x20, [x1, #27216]
  madd x5, x25, x20, x5
  sqrdmulh z7.d, z3.d, z19.d
  smulh x12, x12, x20
  str q26, [x3, #288]
  add x10, x10, x12
  ldr x12, [x3, #1072]
  sub v26.2d, v10.2d, v18.2d
  sub x25, x23, x14
  str q26, [x3, #304]
  str x25, [x3, #1080]
  sub x25, x8, x11
  sub v26.2d, v13.2d, v25.2d
  str x25, [x3, #1088]
  mul z23.d, z23.d, z6.d
  sub x25, x9, x15
  str q26, [x3, #320]
  str x25, [x3, #1096]
  sub x25, x13, x12
  sub v26.2d, v22.2d, v8.2d
  str x25, [x3, #1104]
  str q26, [x3, #336]
  ldr x25, [x3, #1064]
  sub x21, x16, x25
  sub v26.2d, v27.2d, v15.2d
  str x21, [x3, #1112]
  sqrdmulh z3.d, z3.d, z6.d
  ldr x21, [x3, #1056]
  mla z4.d, p0/m, z29.d, z19.d
  sub x19, x4, x21
  sub x23, x24, x23
  sqrdmlah z14.d, z11.d, z19.d
  sub x8, x7, x8
  mla z31.d, p0/m, z29.d, z6.d
  sub x9, x17, x9
  sub x13, x6, x13
  sqrdmlah z7.d, z11.d, z6.d
  sub x16, x5, x16
  mla z23.d, p0/m, z29.d, z16.d
  sub x4, x10, x4
  sub x14, x14, x24
  sqrdmlah z3.d, z11.d, z16.d
  sub x7, x11, x7
  mla z4.d, p0/m, z30.d, z6.d
  ldr x11, [x2, #10896]
  sqrdmlah z14.d, z0.d, z6.d
  sub x15, x15, x17
  add x27, x1, #0x8, lsl #12
  ldr x17, [x27, #5328]
  mla z31.d, p0/m, z30.d, z16.d
  sub x6, x12, x6
  shl v11.2d, v1.2d, #3
  ldr x12, [x1, #5456]
  sub x5, x25, x5
  add v29.2d, v2.2d, v16.2d
  sub x10, x21, x10
  sqrdmlah z7.d, z0.d, z16.d
  add x27, x1, #0x8, lsl #12
  ldr x21, [x27, #10768]
  lsl x24, x11, #4
  mla z23.d, p0/m, z30.d, z20.d
  add x25, x17, x22
  sqrdmlah z3.d, z0.d, z20.d
  add x25, x25, x12
  sub v0.2d, v4.2d, v21.2d
  add x17, x25, x17
  madd x14, x11, x17, x14
  sub v4.2d, v17.2d, v4.2d
  str x4, [x3, #1072]
  sub v17.2d, v14.2d, v24.2d
  smulh x4, x24, x17
  add x4, x7, x4
  sub v9.2d, v9.2d, v14.2d
  add x7, x21, x20
  sub v10.2d, v31.2d, v10.2d
  str x16, [x3, #1064]
  sub v14.2d, v18.2d, v31.2d
  ldr x16, [x1, #10896]
  add x7, x7, x16
  ldr q18, [x1, #43520]
  add x21, x7, x21
  sub v13.2d, v7.2d, v13.2d
  madd x15, x11, x21, x15
  str x13, [x3, #1056]
  ldr q21, [x1, #32640]
  smulh x13, x24, x21
  sub v7.2d, v25.2d, v7.2d
  add x6, x6, x13
  ldr x13, [x1, #32656]
  sub v22.2d, v23.2d, v22.2d
  str x9, [x3, #1120]
  sub v8.2d, v8.2d, v23.2d
  ldr x9, [x1, #16336]
  sub v23.2d, v3.2d, v27.2d
  str x8, [x3, #1128]
  add x8, x13, x9
  ldr q24, [x1]
  ldr x9, [x1, #16]
  sub v3.2d, v15.2d, v3.2d
  add x8, x8, x9
  madd x5, x11, x8, x5
  ldr q15, [x2]
  ldr x9, [x2, #5456]
  add v25.2d, v29.2d, v28.2d
  smulh x11, x24, x8
  add v27.2d, v18.2d, v20.2d
  add x10, x10, x11
  lsl x11, x9, #4
  add v29.2d, v21.2d, v6.2d
  madd x14, x9, x21, x14
  shl v30.2d, v5.2d, #3
  smulh x24, x11, x21
  add x4, x4, x24
  add v2.2d, v25.2d, v2.2d
  madd x15, x9, x8, x15
  add v27.2d, v27.2d, v19.2d
  smulh x24, x11, x8
  add x6, x6, x24
  add v24.2d, v29.2d, v24.2d
  madd x5, x9, x25, x5
  shl v29.2d, v15.2d, #3
  ldr x9, [x2, #16]
  mla z4.d, p0/m, z1.d, z2.d
  smulh x11, x11, x25
  add x10, x10, x11
  add v18.2d, v27.2d, v18.2d
  lsl x11, x9, #4
  sqrdmlah z9.d, z11.d, z2.d
  madd x14, x9, x8, x14
  smulh x24, x11, x8
  mla z8.d, p0/m, z1.d, z24.d
  add x4, x4, x24
  mla z14.d, p0/m, z1.d, z18.d
  madd x15, x9, x25, x15
  smulh x24, x11, x25
  sqrdmlah z7.d, z11.d, z18.d
  add x6, x6, x24
  sqrdmlah z3.d, z11.d, z24.d
  ldr x24, [x3, #240]
  mla z4.d, p0/m, z5.d, z18.d
  madd x5, x9, x7, x5
  ldr x9, [x3, #272]
  sqrdmlah z9.d, z30.d, z18.d
  smulh x7, x11, x7
  mla z14.d, p0/m, z5.d, z24.d
  mov x11, #0x6
  movk x11, #0xea00, lsl #48
  add x7, x10, x7
  sqrdmlah z7.d, z30.d, z24.d
  mov x10, #0x6
  movk x10, #0xe900, lsl #48
  mla z8.d, p0/m, z5.d, z25.d
  add x15, x15, x24
  FASTP_ADR x27, Lgo_i128_02000000000000000200000000000000
  ldr q1, [x27]
  mov x24, #0x1ffffffffffffff
  sub x15, x15, x6, lsl #60
  ldr q5, [x2, #43520]
  add x15, x15, x4, lsl #2
  sqrdmlah z3.d, z30.d, z25.d
  add x5, x5, x9
  mov x9, #0x100000000000000
  FASTP_ADR x27, Lgo_i128_01000000000000000100000000000000
  ldr q11, [x27]
  sub x5, x5, x7, lsl #60
  mla z4.d, p0/m, z15.d, z24.d
  add x5, x5, x6, lsl #2
  add x27, x2, #0x8, lsl #12
  ldr x6, [x27, #10768]
  FASTP_ADR x27, Lgo_i128_01ffffffffffffff01ffffffffffffff
  ldr q30, [x27]
  add x15, x15, x11
  sqrdmlah z9.d, z29.d, z24.d
  add x5, x5, x10
  mla z14.d, p0/m, z15.d, z25.d
  ldr x10, [x3, #1080]
  and x24, x5, x24
  sqrdmlah z7.d, z29.d, z25.d
  sub x9, x24, x9
  ldr q25, [x3, #224]
  ldr x24, [x3, #1088]
  add x9, x9, x15, asr #58
  shl v31.2d, v5.2d, #3
  lsl x25, x6, #4
  add v16.2d, v2.2d, v16.2d
  add x22, x17, x22
  add x12, x22, x12
  mla z8.d, p0/m, z15.d, z27.d
  madd x10, x6, x12, x10
  sqrdmlah z3.d, z29.d, z27.d
  smulh x12, x25, x12
  ldr q15, [x3, #256]
  add x12, x24, x12
  add x20, x21, x20
  add v27.2d, v16.2d, v28.2d
  add x16, x20, x16
  ldr q28, [x3, #288]
  ldr x24, [x3, #1096]
  madd x24, x6, x16, x24
  add v20.2d, v18.2d, v20.2d
  str x9, [x3, #1080]
  add v14.2d, v14.2d, v25.2d
  smulh x9, x25, x16
  shl v25.2d, v7.2d, #60
  str x15, [x3, #1088]
  ldr x15, [x3, #1104]
  add v8.2d, v8.2d, v15.2d
  add x9, x15, x9
  ldr q15, [x2, #38080]
  add x8, x8, x13
  ldr x13, [x1, #16336]
  mla z12.d, p0/m, z5.d, z27.d
  add x13, x8, x13
  add v19.2d, v20.2d, v19.2d
  ldr x15, [x3, #1112]
  madd x6, x6, x13, x15
  shl v29.2d, v3.2d, #60
  smulh x15, x25, x13
  sqrdmlah z28.d, z31.d, z27.d
  add x15, x19, x15
  add v21.2d, v24.2d, v21.2d
  add x27, x2, #0x8, lsl #12
  ldr x19, [x27, #5328]
  lsl x25, x19, #4
  ldr q24, [x3, #304]
  madd x10, x19, x16, x10
  sub v14.2d, v14.2d, v25.2d
  smulh x16, x25, x16
  add x12, x12, x16
  ldr q25, [x3, #320]
  madd x16, x19, x13, x24
  shl v27.2d, v15.2d, #3
  smulh x24, x25, x13
  add x9, x9, x24
  mla z24.d, p0/m, z5.d, z19.d
  madd x6, x19, x22, x6
  sub v8.2d, v8.2d, v29.2d
  ldr x19, [x2, #32656]
  sqrdmlah z25.d, z31.d, z19.d
  smulh x24, x25, x22
  add x15, x15, x24
  add v6.2d, v21.2d, v6.2d
  lsl x24, x19, #4
  adr z14.d, [z14.d, z9.d, lsl #2]
  madd x10, x19, x13, x10
  smulh x13, x24, x13
  mla z12.d, p0/m, z15.d, z19.d
  add x12, x12, x13
  ldr q29, [x2, #32640]
  ldr x13, [x3, #16]
  str q18, [x3, #288]
  madd x16, x19, x22, x16
  smulh x25, x24, x22
  shl v18.2d, v29.2d, #3
  add x9, x9, x25
  sqrdmlah z28.d, z27.d, z19.d
  madd x6, x19, x20, x6
  ldr x19, [x3, #48]
  adr z7.d, [z8.d, z7.d, lsl #2]
  smulh x24, x24, x20
  ldr q8, [x3, #336]
  add x15, x15, x24
  ldr x24, [x3, #80]
  mla z8.d, p0/m, z5.d, z6.d
  add x10, x10, x13
  add v5.2d, v14.2d, v1.2d
  sub x10, x10, x12, lsl #60
  sqrdmlah z26.d, z31.d, z6.d
  mov x13, #0xc
  movk x13, #0xea00, lsl #48
  add x7, x10, x7, lsl #3
  mla z24.d, p0/m, z15.d, z6.d
  add x10, x16, x19
  add v7.2d, v7.2d, v11.2d
  sub x10, x10, x9, lsl #60
  mov x16, #0x3ffffffffffffff
  sqrdmlah z25.d, z27.d, z6.d
  add x10, x10, x12, lsl #2
  mla z12.d, p0/m, z29.d, z6.d
  mov x12, #0x200000000000000
  add x6, x6, x24
  ldr q14, [x3]
  sub x6, x6, x15, lsl #60
  mla z8.d, p0/m, z15.d, z16.d
  add x6, x6, x9, lsl #2
  and v15.16b, v7.16b, v30.16b
  add x7, x7, x13
  add x9, x10, x11
  sqrdmlah z26.d, z27.d, z16.d
  add x6, x6, x11
  sqrdmlah z28.d, z18.d, z6.d
  and x10, x7, x16
  sub x10, x10, x12
  mla z24.d, p0/m, z29.d, z16.d
  ldr x13, [x2, #27216]
  sub v6.2d, v15.2d, v11.2d
  add x5, x10, x5, asr #57
  ldr q11, [x3, #32]
  and x10, x9, x16
  sub x10, x10, x12
  sqrdmlah z25.d, z18.d, z16.d
  ldr x19, [x3, #1128]
  add v12.2d, v12.2d, v14.2d
  add x7, x10, x7, asr #58
  ldr x10, [x3, #1120]
  mla z8.d, p0/m, z29.d, z20.d
  and x24, x6, x16
  ldr q14, [x3, #64]
  sub x24, x24, x12
  add x9, x24, x9, asr #58
  sqrdmlah z26.d, z18.d, z20.d
  ldr x24, [x3, #1056]
  FASTP_ADR x27, Lgo_i128_03ffffffffffffff03ffffffffffffff
  ldr q15, [x27]
  lsl x25, x13, #4
  ssra v6.2d, v5.2d, #58
  madd x23, x13, x22, x23
  smulh x22, x25, x22
  shl v18.2d, v28.2d, #60
  add x19, x19, x22
  ldr q19, [x2, #27200]
  madd x10, x13, x20, x10
  smulh x22, x25, x20
  add v11.2d, v24.2d, v11.2d
  add x22, x24, x22
  shl v24.2d, v25.2d, #60
  ldr x24, [x3, #1064]
  madd x13, x13, x8, x24
  sub v12.2d, v12.2d, v18.2d
  smulh x24, x25, x8
  add v8.2d, v8.2d, v14.2d
  ldr x25, [x3, #1072]
  shl v14.2d, v26.2d, #60
  add x24, x25, x24
  ldr x25, [x2, #21776]
  sub v11.2d, v11.2d, v24.2d
  lsl x12, x25, #4
  adr z3.d, [z12.d, z3.d, lsl #3]
  madd x23, x25, x20, x23
  smulh x20, x12, x20
  shl v12.2d, v19.2d, #3
  add x19, x19, x20
  ldr q18, [x2, #21760]
  madd x10, x25, x8, x10
  mla z0.d, p0/m, z19.d, z16.d
  smulh x20, x12, x8
  add x20, x22, x20
  sub v8.2d, v8.2d, v14.2d
  madd x13, x25, x17, x13
  mla z10.d, p0/m, z19.d, z20.d
  ldr x22, [x2, #16336]
  smulh x12, x12, x17
  adr z11.d, [z11.d, z28.d, lsl #2]
  add x12, x24, x12
  mla z22.d, p0/m, z19.d, z21.d
  lsl x24, x22, #4
  madd x23, x22, x8, x23
  add v3.2d, v3.2d, v1.2d
  smulh x8, x24, x8
  sqrdmlah z17.d, z12.d, z16.d
  add x8, x19, x8
  ldr q14, [x2, #16320]
  ldr x19, [x3, #112]
  madd x10, x22, x17, x10
  shl v16.2d, v18.2d, #3
  smulh x17, x24, x17
  adr z8.d, [z8.d, z25.d, lsl #2]
  add x17, x20, x17
  ldr x20, [x3, #144]
  sqrdmlah z13.d, z12.d, z20.d
  madd x13, x22, x21, x13
  add v11.2d, v11.2d, v1.2d
  smulh x21, x24, x21
  sqrdmlah z23.d, z12.d, z21.d
  ldr x22, [x3, #176]
  add x12, x12, x21
  and v12.16b, v3.16b, v15.16b
  add x19, x23, x19
  mla z0.d, p0/m, z18.d, z20.d
  sub x19, x19, x8, lsl #60
  ldr x21, [x3, #208]
  shl v19.2d, v14.2d, #3
  add x15, x19, x15, lsl #2
  add v8.2d, v8.2d, v1.2d
  add x10, x10, x20
  sub x10, x10, x17, lsl #60
  mla z10.d, p0/m, z18.d, z21.d
  add x8, x10, x8, lsl #2
  and v24.16b, v11.16b, v15.16b
  add x10, x13, x22
  sqrdmlah z17.d, z16.d, z20.d
  sub x10, x10, x12, lsl #60
  add x10, x10, x17, lsl #2
  sub v12.2d, v12.2d, v1.2d
  add x13, x14, x21
  sqrdmlah z13.d, z16.d, z21.d
  mov x14, #0x200000000000000
  sub x4, x13, x4, lsl #60
  and v20.16b, v8.16b, v15.16b
  add x4, x4, x12, lsl #2
  mla z22.d, p0/m, z18.d, z2.d
  add x12, x15, x11
  add x8, x8, x11
  sub v18.2d, v24.2d, v1.2d
  add x10, x10, x11
  sqrdmlah z23.d, z16.d, z2.d
  add x4, x4, x11
  ldr q16, [x3, #192]
  and x11, x12, x16
  sub x11, x11, x14
  ssra v12.2d, v7.2d, #57
  add x6, x11, x6, asr #58
  mla z0.d, p0/m, z14.d, z21.d
  and x11, x8, x16
  sub x11, x11, x14
  sub v7.2d, v20.2d, v1.2d
  ldr x13, [x3, #1088]
  ldr q20, [x3, #288]
  add x11, x11, x12, asr #58
  sqrdmlah z17.d, z19.d, z21.d
  and x12, x10, x16
  sub x12, x12, x14
  ssra v18.2d, v3.2d, #58
  ldr x15, [x3, #1472]
  ldr q3, [x3, #96]
  add x8, x12, x8, asr #58
  and x12, x4, x16
  mla z10.d, p0/m, z14.d, z2.d
  sub x12, x12, x14
  sqrdmlah z13.d, z19.d, z2.d
  add x10, x12, x10, asr #58
  and x12, x13, x16
  add v2.2d, v4.2d, v16.2d
  sub x12, x12, x14
  ldr q4, [x3, #128]
  add x4, x12, x4, asr #58
  shl v9.2d, v9.2d, #60
  str x5, [x15]
  ldr x5, [x3, #1080]
  ssra v7.2d, v11.2d, #58
  str x7, [x15, #5440]
  mla z22.d, p0/m, z14.d, z20.d
  str x9, [x15, #10880]
  str x6, [x15, #16320]
  ldr q11, [x3, #160]
  str x11, [x15, #21760]
  sqrdmlah z23.d, z19.d, z20.d
  str x8, [x15, #27200]
  str x10, [x15, #32640]
  add v0.2d, v0.2d, v3.2d
  add x27, x15, #0x8, lsl #12
  str x4, [x27, #5312]
  shl v3.2d, v17.2d, #60
  add x27, x15, #0x8, lsl #12
  str x5, [x27, #10752]
  sub v2.2d, v2.2d, v9.2d
  add v4.2d, v10.2d, v4.2d
  shl v9.2d, v13.2d, #60
  sub v0.2d, v0.2d, v3.2d
  add v3.2d, v22.2d, v11.2d
  shl v10.2d, v23.2d, #60
  adr z2.d, [z2.d, z23.d, lsl #2]
  sub v4.2d, v4.2d, v9.2d
  adr z0.d, [z0.d, z26.d, lsl #2]
  sub v3.2d, v3.2d, v10.2d
  add v2.2d, v2.2d, v1.2d
  adr z4.d, [z4.d, z17.d, lsl #2]
  add v0.2d, v0.2d, v1.2d
  and v5.16b, v5.16b, v15.16b
  adr z3.d, [z3.d, z13.d, lsl #2]
  and v9.16b, v2.16b, v15.16b
  add v4.2d, v4.2d, v1.2d
  and v10.16b, v0.16b, v15.16b
  sub v5.2d, v5.2d, v1.2d
  add v3.2d, v3.2d, v1.2d
  sub v9.2d, v9.2d, v1.2d
  and v11.16b, v4.16b, v15.16b
  sub v10.2d, v10.2d, v1.2d
  ssra v5.2d, v2.2d, #58
  and v2.16b, v3.16b, v15.16b
  ssra v9.2d, v3.2d, #58
  sub v3.2d, v11.2d, v1.2d
  ssra v10.2d, v8.2d, #58
  sub v1.2d, v2.2d, v1.2d
  ssra v3.2d, v0.2d, #58
  ssra v1.2d, v4.2d, #58
  str q12, [x0]
  str q18, [x0, #5440]
  str q7, [x0, #10880]
  str q10, [x0, #16320]
  str q3, [x0, #21760]
  str q1, [x0, #27200]
  str q9, [x0, #32640]
  str q5, [x0, #38080]
  str q6, [x0, #43520]
  ret
  udf #0
  udf #0
Lgo_four521neon_local:
  ldr q0, [x2]
  ldr x4, [x1, #16]
  ldr x5, [x1, #32656]
  ldr q1, [x2, #5440]
  add x27, x1, #0x8, lsl #12
  ldr x6, [x27, #5328]
  ldr q2, [x2, #10880]
  add x27, x1, #0x8, lsl #12
  ldr x7, [x27, #10768]
  xtn v3.2s, v0.2d
  lsl x8, x4, #4
  lsl x9, x5, #1
  xtn v4.2s, v1.2d
  mul x10, x4, x9
  xtn v5.2s, v2.2d
  ldr x11, [x1, #5456]
  shl v3.2s, v3.2s, #3
  smulh x12, x8, x9
  ldr x13, [x1, #27216]
  shl v4.2s, v4.2s, #3
  lsl x14, x6, #1
  ldr q6, [x2, #16320]
  mul x15, x4, x14
  shl v5.2s, v5.2s, #3
  smulh x16, x8, x14
  lsl x17, x7, #1
  ldr q7, [x2, #21760]
  mul x19, x4, x17
  sshr v3.2s, v3.2s, #3
  smulh x8, x8, x17
  ldr q8, [x2, #27200]
  lsl x20, x11, #4
  lsl x21, x13, #1
  sshr v4.2s, v4.2s, #3
  madd x10, x11, x21, x10
  sshr v5.2s, v5.2s, #3
  smulh x22, x20, x21
  rshrn2 v3.4s, v0.2d, #29
  ldr x23, [x1, #10896]
  add x12, x12, x22
  rshrn2 v4.4s, v1.2d, #29
  ldr x22, [x1, #21776]
  rshrn2 v5.4s, v2.2d, #29
  madd x15, x11, x9, x15
  xtn v0.2s, v6.2d
  smulh x24, x20, x9
  add x16, x16, x24
  xtn v1.2s, v7.2d
  madd x19, x11, x14, x19
  xtn v2.2s, v8.2d
  smulh x14, x20, x14
  shl v0.2s, v0.2s, #3
  add x8, x8, x14
  lsl x14, x23, #4
  shl v1.2s, v1.2s, #3
  lsl x20, x22, #1
  ldr q9, [x2, #32640]
  madd x10, x23, x20, x10
  shl v2.2s, v2.2s, #3
  smulh x24, x14, x20
  add x12, x12, x24
  ldr q10, [x2, #38080]
  ldr x24, [x1, #16336]
  sshr v0.2s, v0.2s, #3
  madd x15, x23, x21, x15
  ldr q11, [x2, #43520]
  smulh x25, x14, x21
  sshr v1.2s, v1.2s, #3
  add x16, x16, x25
  madd x19, x23, x9, x19
  sshr v2.2s, v2.2s, #3
  smulh x9, x14, x9
  rshrn2 v0.4s, v6.2d, #29
  add x8, x8, x9
  rshrn2 v1.4s, v7.2d, #29
  lsl x9, x24, #4
  madd x10, x24, x24, x10
  rshrn2 v2.4s, v8.2d, #29
  smulh x14, x9, x24
  xtn v6.2s, v9.2d
  add x12, x12, x14
  xtn v7.2s, v10.2d
  madd x14, x24, x20, x15
  smulh x15, x9, x20
  xtn v8.2s, v11.2d
  add x15, x16, x15
  shl v6.2s, v6.2s, #3
  madd x16, x24, x21, x19
  shl v7.2s, v7.2s, #3
  smulh x9, x9, x21
  add x8, x8, x9
  shl v8.2s, v8.2s, #3
  lsl x9, x22, #4
  ldr q12, [x1]
  madd x16, x22, x22, x16
  sshr v6.2s, v6.2s, #3
  smulh x9, x9, x22
  add x8, x8, x9
  ldr q13, [x1, #5440]
  lsl x9, x6, #4
  sshr v7.2s, v7.2s, #3
  lsl x19, x7, #2
  ldr q14, [x1, #10880]
  madd x10, x6, x19, x10
  smulh x9, x9, x19
  sshr v8.2s, v8.2s, #3
  add x9, x12, x9
  rshrn2 v6.4s, v9.2d, #29
  lsl x12, x7, #4
  rshrn2 v7.4s, v10.2d, #29
  mov x19, #0x6
  movk x19, #0xea00, lsl #48
  madd x14, x7, x17, x14
  rshrn2 v8.4s, v11.2d, #29
  mov x20, #0x6
  movk x20, #0xe900, lsl #48
  FASTP_ADR x27, Lgo_i128_ffffffffffffffff1fffffff1fffffff
  ldr q9, [x27]
  smulh x12, x12, x17
  xtn v10.2s, v12.2d
  mov x17, #0x1ffffffffffffff
  add x12, x15, x12
  xtn v11.2s, v13.2d
  mov x15, #0x100000000000000
  ldr q15, [x1, #16320]
  sub x14, x14, x12, lsl #60
  xtn v16.2s, v14.2d
  add x14, x14, x9, lsl #2
  sub x16, x16, x8, lsl #60
  ldr q17, [x1, #21760]
  add x12, x16, x12, lsl #2
  shrn2 v10.4s, v12.2d, #29
  add x14, x14, x19
  ldr q12, [x1, #27200]
  add x12, x12, x20
  shrn2 v11.4s, v13.2d, #29
  and x16, x12, x17
  sub x15, x16, x15
  shrn2 v16.4s, v14.2d, #29
  add x15, x15, x14, asr #58
  and v10.16b, v10.16b, v9.16b
  lsl x16, x4, #4
  and v11.16b, v11.16b, v9.16b
  mul x17, x4, x4
  smulh x20, x16, x4
  and v13.16b, v16.16b, v9.16b
  lsl x21, x11, #1
  xtn v14.2s, v15.2d
  mul x25, x4, x21
  xtn v16.2s, v17.2d
  smulh x21, x16, x21
  str x15, [x3, #1056]
  ldr q18, [x1, #32640]
  lsl x15, x23, #1
  xtn v19.2s, v12.2d
  str x14, [x3, #1064]
  ldr q20, [x1, #38080]
  mul x14, x4, x15
  smulh x15, x16, x15
  shrn2 v14.4s, v15.2d, #29
  lsl x16, x11, #4
  ldr q15, [x1, #43520]
  str x9, [x3, #1072]
  shrn2 v16.4s, v17.2d, #29
  lsl x9, x7, #2
  madd x17, x11, x9, x17
  shrn2 v19.4s, v12.2d, #29
  smulh x7, x16, x9
  and v12.16b, v14.16b, v9.16b
  add x7, x20, x7
  and v14.16b, v16.16b, v9.16b
  madd x14, x11, x11, x14
  smulh x16, x16, x11
  and v16.16b, v19.16b, v9.16b
  add x15, x15, x16
  xtn v17.2s, v18.2d
  lsl x16, x23, #4
  xtn v19.2s, v20.2d
  lsl x20, x6, #2
  madd x17, x23, x20, x17
  xtn v21.2s, v15.2d
  smulh x6, x16, x20
  shrn2 v17.4s, v18.2d, #29
  add x6, x7, x6
  shrn2 v19.4s, v20.2d, #29
  madd x7, x23, x9, x25
  smulh x16, x16, x9
  shrn2 v21.4s, v15.2d, #29
  add x16, x21, x16
  and v15.16b, v17.16b, v9.16b
  lsl x21, x24, #4
  and v17.16b, v19.16b, v9.16b
  lsl x25, x5, #2
  madd x17, x24, x25, x17
  and v9.16b, v21.16b, v9.16b
  smulh x5, x21, x25
  sub v18.4s, v12.4s, v15.4s
  add x5, x6, x5
  add v19.4s, v6.4s, v6.4s
  madd x6, x24, x20, x7
  add v20.4s, v7.4s, v7.4s
  smulh x7, x21, x20
  add x7, x16, x7
  add v21.4s, v8.4s, v8.4s
  madd x14, x24, x9, x14
  ext v22.16b, v18.16b, v18.16b, #8
  smulh x9, x21, x9
  smull v23.2d, v18.2s, v19.2s
  add x9, x15, x9
  lsl x15, x22, #4
  smull v24.2d, v18.2s, v20.2s
  lsl x16, x13, #2
  sub v25.4s, v14.4s, v17.4s
  madd x17, x22, x16, x17
  smull v26.2d, v18.2s, v21.2s
  smulh x16, x15, x16
  add x5, x5, x16
  smull2 v27.2d, v18.4s, v21.4s
  madd x6, x22, x25, x6
  add v28.4s, v2.4s, v2.4s
  smulh x16, x15, x25
  smull v29.2d, v22.2s, v19.2s
  add x7, x7, x16
  madd x14, x22, x20, x14
  smull v30.2d, v22.2s, v20.2s
  smulh x15, x15, x20
  sub v31.4s, v16.4s, v9.4s
  add x9, x9, x15
  str q6, [x3, #288]
  lsl x15, x13, #4
  lsl x16, x13, #1
  smull v6.2d, v22.2s, v21.2s
  madd x6, x13, x16, x6
  smlal2 v24.2d, v18.4s, v19.4s
  smulh x16, x15, x16
  str q7, [x3, #304]
  add x7, x7, x16
  madd x14, x13, x25, x14
  ext v7.16b, v25.16b, v25.16b, #8
  smulh x15, x15, x25
  smlal2 v26.2d, v18.4s, v20.4s
  mov x16, #0xc
  movk x16, #0xea00, lsl #48
  smlal2 v29.2d, v22.4s, v19.4s
  add x9, x9, x15
  sub x15, x17, x5, lsl #60
  add v18.4s, v1.4s, v1.4s
  add x8, x15, x8, lsl #3
  smlal2 v30.2d, v22.4s, v20.4s
  mov x15, #0x3ffffffffffffff
  smlal2 v6.2d, v22.4s, v21.4s
  sub x6, x6, x7, lsl #60
  mov x17, #0x200000000000000
  ext v22.16b, v31.16b, v31.16b, #8
  add x5, x6, x5, lsl #2
  smlal v23.2d, v25.2s, v28.2s
  sub x6, x14, x9, lsl #60
  smlal v24.2d, v25.2s, v19.2s
  add x6, x6, x7, lsl #2
  str q8, [x3, #320]
  add x7, x8, x16
  add x5, x5, x19
  sub v8.4s, v15.4s, v10.4s
  add x6, x6, x19
  smlal v26.2d, v25.2s, v20.2s
  and x8, x7, x15
  smlal v29.2d, v7.2s, v28.2s
  sub x8, x8, x17
  add x8, x8, x12, asr #57
  str q15, [x3, #336]
  and x12, x5, x15
  sub v15.4s, v17.4s, v11.4s
  sub x12, x12, x17
  smlal v30.2d, v7.2s, v19.2s
  add x7, x12, x7, asr #58
  and x12, x6, x15
  smlal v6.2d, v7.2s, v20.2s
  sub x12, x12, x17
  smlal2 v24.2d, v25.4s, v28.4s
  add x5, x12, x5, asr #58
  smlal2 v26.2d, v25.4s, v19.4s
  lsl x12, x4, #4
  lsl x14, x24, #1
  str q17, [x3, #352]
  mul x16, x4, x14
  ext v17.16b, v8.16b, v8.16b, #8
  smulh x20, x12, x14
  smlal2 v27.2d, v25.4s, v20.4s
  lsl x21, x22, #1
  mul x24, x4, x21
  smlal2 v29.2d, v7.4s, v28.4s
  smulh x25, x12, x21
  ext v25.16b, v15.16b, v15.16b, #8
  lsl x17, x13, #1
  smlal2 v30.2d, v7.4s, v19.4s
  mul x4, x4, x17
  smulh x12, x12, x17
  smlal2 v6.2d, v7.4s, v20.4s
  lsl x17, x11, #4
  sub v7.4s, v9.4s, v13.4s
  lsl x15, x23, #1
  smlal v23.2d, v31.2s, v18.2s
  madd x16, x11, x15, x16
  smulh x15, x17, x15
  smlal v24.2d, v31.2s, v28.2s
  add x15, x20, x15
  smlal v26.2d, v31.2s, v19.2s
  madd x20, x11, x14, x24
  smlal v29.2d, v22.2s, v18.2s
  smulh x24, x17, x14
  add x24, x25, x24
  smlal v30.2d, v22.2s, v28.2s
  madd x4, x11, x21, x4
  smlal v6.2d, v22.2s, v19.2s
  smulh x11, x17, x21
  str q9, [x3, #368]
  add x11, x12, x11
  lsl x12, x23, #4
  ext v9.16b, v7.16b, v7.16b, #8
  add x27, x1, #0x8, lsl #12
  ldr x17, [x27, #10768]
  smlal2 v24.2d, v31.4s, v18.4s
  madd x20, x23, x23, x20
  smlal2 v26.2d, v31.4s, v28.4s
  smulh x21, x12, x23
  smlal2 v27.2d, v31.4s, v19.4s
  add x21, x24, x21
  madd x4, x23, x14, x4
  smlal2 v29.2d, v22.4s, v18.4s
  smulh x12, x12, x14
  sub v31.4s, v10.4s, v12.4s
  add x27, x1, #0x8, lsl #12
  ldr x14, [x27, #5328]
  smlal2 v30.2d, v22.4s, v28.4s
  add x11, x11, x12
  lsl x12, x22, #4
  smlal2 v6.2d, v22.4s, v19.4s
  lsl x17, x17, #2
  smull v22.2d, v8.2s, v3.2s
  madd x16, x22, x17, x16
  str q10, [x3, #384]
  smulh x12, x12, x17
  add x12, x15, x12
  smull v10.2d, v8.2s, v4.2s
  lsl x15, x13, #4
  str q12, [x3, #400]
  ldr x22, [x1, #32656]
  smull v12.2d, v8.2s, v5.2s
  lsl x23, x14, #2
  madd x16, x13, x23, x16
  str q28, [x3, #416]
  smulh x24, x15, x23
  smull v28.2d, v17.2s, v3.2s
  add x12, x12, x24
  str q18, [x3, #432]
  madd x13, x13, x17, x20
  smulh x15, x15, x17
  ext v18.16b, v31.16b, v31.16b, #8
  add x15, x21, x15
  str q19, [x3, #448]
  lsl x20, x22, #4
  smull v19.2d, v17.2s, v4.2s
  lsl x21, x22, #1
  madd x16, x22, x21, x16
  str q27, [x3, #464]
  smulh x21, x20, x21
  smull v27.2d, v17.2s, v5.2s
  add x12, x12, x21
  smlal2 v10.2d, v8.4s, v3.4s
  madd x13, x22, x23, x13
  smulh x21, x20, x23
  smlal2 v12.2d, v8.4s, v4.4s
  add x15, x15, x21
  smull2 v8.2d, v8.4s, v5.4s
  madd x4, x22, x17, x4
  smlal2 v28.2d, v17.4s, v3.4s
  smulh x17, x20, x17
  add x11, x11, x17
  str q6, [x3, #480]
  lsl x17, x14, #4
  sub v6.4s, v11.4s, v14.4s
  lsl x20, x14, #1
  smlal2 v19.2d, v17.4s, v4.4s
  madd x4, x14, x20, x4
  smulh x14, x17, x20
  smlal2 v27.2d, v17.4s, v5.4s
  ldr x17, [x3, #1072]
  smlal v22.2d, v15.2s, v21.2s
  add x11, x11, x14
  smlal v10.2d, v15.2s, v3.2s
  sub x14, x16, x12, lsl #60
  smlal v12.2d, v15.2s, v4.2s
  add x9, x14, x9, lsl #2
  sub x13, x13, x15, lsl #60
  smlal v28.2d, v25.2s, v21.2s
  add x12, x13, x12, lsl #2
  ext v17.16b, v6.16b, v6.16b, #8
  sub x4, x4, x11, lsl #60
  smlal v19.2d, v25.2s, v3.2s
  mov x13, #0x3ffffffffffffff
  add x4, x4, x15, lsl #2
  smlal v27.2d, v25.2s, v4.2s
  mov x14, #0x200000000000000
  smlal2 v10.2d, v15.4s, v21.4s
  sub x10, x10, x17, lsl #60
  smlal2 v12.2d, v15.4s, v3.4s
  add x10, x10, x11, lsl #2
  add x9, x9, x19
  smlal2 v8.2d, v15.4s, v4.4s
  add x11, x12, x19
  smlal2 v28.2d, v25.4s, v21.4s
  add x4, x4, x19
  sub v15.4s, v13.4s, v16.4s
  add x10, x10, x19
  and x12, x9, x13
  smlal2 v19.2d, v25.4s, v3.4s
  sub x12, x12, x14
  smlal2 v27.2d, v25.4s, v4.4s
  add x6, x12, x6, asr #58
  smlal v22.2d, v7.2s, v20.2s
  and x12, x11, x13
  sub x12, x12, x14
  smlal v10.2d, v7.2s, v21.2s
  ldr x15, [x3, #1064]
  smlal v12.2d, v7.2s, v3.2s
  add x9, x12, x9, asr #58
  smlal v28.2d, v9.2s, v20.2s
  and x12, x4, x13
  sub x12, x12, x14
  ext v25.16b, v15.16b, v15.16b, #8
  ldr x16, [x3, #1472]
  smlal v19.2d, v9.2s, v21.2s
  add x11, x12, x11, asr #58
  smlal v27.2d, v9.2s, v3.2s
  and x12, x10, x13
  sub x12, x12, x14
  smlal2 v10.2d, v7.4s, v20.4s
  add x4, x12, x4, asr #58
  smlal2 v12.2d, v7.4s, v21.4s
  and x12, x15, x13
  smlal2 v8.2d, v7.4s, v3.4s
  sub x12, x12, x14
  add x10, x12, x10, asr #58
  smlal2 v28.2d, v9.4s, v20.4s
  str x8, [x16]
  smlal2 v19.2d, v9.4s, v21.4s
  ldr x8, [x3, #1056]
  smlal2 v27.2d, v9.4s, v3.4s
  str x7, [x16, #5440]
  sub v7.2d, v23.2d, v22.2d
  add x27, x2, #0x8, lsl #12
  ldr x7, [x27, #10776]
  ldr x12, [x2, #10904]
  smull v9.2d, v31.2s, v0.2s
  str x5, [x16, #10880]
  str q13, [x3, #496]
  str x6, [x16, #16320]
  smull v13.2d, v31.2s, v1.2s
  add x27, x1, #0x8, lsl #12
  ldr x5, [x27, #5336]
  str x9, [x16, #21760]
  str q11, [x3, #512]
  str x11, [x16, #27200]
  smull v11.2d, v31.2s, v2.2s
  str x4, [x16, #32640]
  str q16, [x3, #528]
  add x27, x1, #0x8, lsl #12
  ldr x4, [x27, #10776]
  add x27, x16, #0x8, lsl #12
  str x10, [x27, #5312]
  smull v16.2d, v18.2s, v0.2s
  add x27, x16, #0x8, lsl #12
  str x8, [x27, #10752]
  str q14, [x3, #544]
  sub x6, x7, x12
  smull v14.2d, v18.2s, v1.2s
  ldr x8, [x1, #24]
  lsl x9, x6, #4
  str q7, [x3, #560]
  add x10, x5, x5
  smull v7.2d, v18.2s, v2.2s
  add x27, x2, #0x8, lsl #12
  ldr x11, [x27, #5336]
  str q22, [x3, #576]
  ldr x13, [x2, #5464]
  mul x14, x6, x10
  sub v22.2d, v24.2d, v10.2d
  smulh x10, x9, x10
  smlal2 v13.2d, v31.4s, v0.4s
  add x15, x4, x4
  smlal2 v11.2d, v31.4s, v1.4s
  mul x17, x6, x15
  smulh x19, x9, x15
  str q10, [x3, #592]
  mul x6, x6, x8
  sub v10.2d, v29.2d, v28.2d
  smulh x9, x9, x8
  smull2 v31.2d, v31.4s, v2.4s
  sub x20, x11, x13
  ldr x21, [x1, #5464]
  smlal2 v16.2d, v18.4s, v0.4s
  lsl x22, x20, #4
  str q28, [x3, #608]
  madd x14, x20, x15, x14
  sub v28.2d, v30.2d, v19.2d
  smulh x15, x22, x15
  ldr x23, [x2, #32664]
  smlal2 v14.2d, v18.4s, v1.4s
  ldr x24, [x2, #24]
  smlal2 v7.2d, v18.4s, v2.4s
  add x10, x10, x15
  sub v18.2d, v26.2d, v12.2d
  madd x15, x20, x8, x17
  smulh x17, x22, x8
  smlal v9.2d, v6.2s, v5.2s
  add x17, x19, x17
  smlal v13.2d, v6.2s, v0.2s
  madd x6, x20, x21, x6
  str q12, [x3, #624]
  smulh x19, x22, x21
  ldr q12, [x3, #480]
  add x9, x9, x19
  sub x19, x23, x24
  str q19, [x3, #640]
  ldr x20, [x1, #10904]
  sub v19.2d, v12.2d, v27.2d
  lsl x22, x19, #4
  smlal v11.2d, v6.2s, v1.2s
  madd x14, x19, x8, x14
  smulh x25, x22, x8
  smlal v16.2d, v17.2s, v5.2s
  add x10, x10, x25
  ldr q12, [x3, #464]
  madd x15, x19, x21, x15
  str q27, [x3, #656]
  smulh x25, x22, x21
  add x17, x17, x25
  sub v27.2d, v12.2d, v8.2d
  madd x6, x19, x20, x6
  smlal v14.2d, v17.2s, v0.2s
  ldr x19, [x2, #27224]
  smlal v7.2d, v17.2s, v1.2s
  smulh x22, x22, x20
  add x9, x9, x22
  ldr q12, [x3, #448]
  ldr x22, [x1, #21784]
  str q8, [x3, #672]
  sub x25, x19, x7
  add v8.4s, v3.4s, v12.4s
  lsl x16, x25, #4
  add x7, x22, x22
  smlal2 v13.2d, v6.4s, v5.4s
  mul x8, x25, x7
  smlal2 v11.2d, v6.4s, v0.4s
  smulh x7, x16, x7
  add v12.4s, v0.4s, v0.4s
  ldr x24, [x1, #27224]
  add x22, x24, x24
  smlal2 v31.2d, v6.4s, v1.4s
  mul x24, x25, x22
  smlal2 v16.2d, v17.4s, v5.4s
  smulh x13, x16, x22
  add v6.4s, v4.4s, v20.4s
  str x9, [x3, #1072]
  ldr x9, [x1, #32664]
  smlal2 v14.2d, v17.4s, v0.4s
  str x6, [x3, #1064]
  smlal2 v7.2d, v17.4s, v1.4s
  add x6, x9, x9
  add v17.4s, v5.4s, v21.4s
  mul x25, x25, x6
  smulh x16, x16, x6
  smlal v9.2d, v15.2s, v4.2s
  ldr x9, [x2, #21784]
  smlal v13.2d, v15.2s, v5.2s
  str x17, [x3, #1056]
  add v8.4s, v8.4s, v12.4s
  sub x17, x9, x11
  lsl x11, x17, #4
  smlal v11.2d, v15.2s, v0.2s
  madd x8, x17, x22, x8
  smlal v16.2d, v25.2s, v4.2s
  smulh x22, x11, x22
  ldr q12, [x3, #432]
  add x7, x7, x22
  add v6.4s, v6.4s, v12.4s
  madd x22, x17, x6, x24
  smulh x24, x11, x6
  smlal v14.2d, v25.2s, v5.2s
  add x13, x13, x24
  smlal v7.2d, v25.2s, v0.2s
  add x24, x5, x5
  ldr q12, [x3, #416]
  madd x17, x17, x24, x25
  smulh x11, x11, x24
  add v17.4s, v17.4s, v12.4s
  add x11, x16, x11
  smlal2 v13.2d, v15.4s, v4.4s
  ldr x16, [x2, #16344]
  smlal2 v11.2d, v15.4s, v5.4s
  sub x25, x16, x23
  lsl x23, x25, #4
  ldr q12, [x3, #336]
  madd x8, x25, x6, x8
  str q21, [x3, #688]
  smulh x6, x23, x6
  ext v21.16b, v12.16b, v12.16b, #8
  add x6, x7, x6
  madd x7, x25, x24, x22
  smlal2 v31.2d, v15.4s, v0.4s
  smulh x22, x23, x24
  smlal2 v16.2d, v25.4s, v4.4s
  add x13, x13, x22
  ldr q15, [x3, #320]
  add x22, x4, x4
  madd x17, x25, x22, x17
  str q20, [x3, #704]
  smulh x22, x23, x22
  add v20.4s, v15.4s, v2.4s
  ldr x23, [x1, #16344]
  smlal2 v14.2d, v25.4s, v5.4s
  add x11, x11, x22
  sub x22, x12, x19
  smlal2 v7.2d, v25.4s, v0.4s
  ldr x24, [x2, #5464]
  sub v23.2d, v9.2d, v23.2d
  lsl x25, x22, #4
  ldr q25, [x3, #576]
  mul x19, x22, x21
  smulh x4, x25, x21
  sub v9.2d, v25.2d, v9.2d
  mul x21, x22, x20
  ldr q25, [x3, #560]
  smulh x5, x25, x20
  smlal v25.2d, v12.2s, v8.2s
  mul x22, x22, x23
  smulh x25, x25, x23
  smlal v22.2d, v12.2s, v6.2s
  sub x12, x24, x9
  smlal v18.2d, v12.2s, v17.2s
  lsl x9, x12, #4
  smlal v10.2d, v21.2s, v8.2s
  madd x19, x12, x20, x19
  add v20.4s, v20.4s, v5.4s
  smulh x24, x9, x20
  add x4, x4, x24
  sub v24.2d, v13.2d, v24.2d
  madd x21, x12, x23, x21
  smlal v28.2d, v21.2s, v6.2s
  smulh x24, x9, x23
  smlal v19.2d, v21.2s, v17.2s
  add x5, x5, x24
  ldr x24, [x1, #21784]
  sub v29.2d, v16.2d, v29.2d
  madd x12, x12, x24, x22
  smlal2 v22.2d, v12.4s, v8.4s
  smulh x9, x9, x24
  smlal2 v18.2d, v12.4s, v6.4s
  add x9, x25, x9
  ldr x22, [x2, #24]
  sub v30.2d, v14.2d, v30.2d
  sub x25, x22, x16
  smlal2 v27.2d, v12.4s, v17.4s
  lsl x16, x25, #4
  smlal2 v10.2d, v21.4s, v8.4s
  madd x19, x25, x23, x19
  smulh x22, x16, x23
  sub v12.2d, v11.2d, v26.2d
  add x4, x4, x22
  smlal2 v28.2d, v21.4s, v6.4s
  madd x21, x25, x24, x21
  smlal2 v19.2d, v21.4s, v17.4s
  smulh x22, x16, x24
  add x5, x5, x22
  ldr q17, [x3, #480]
  ldr x22, [x1, #27224]
  ldr q21, [x3, #352]
  madd x12, x25, x22, x12
  sub v17.2d, v7.2d, v17.2d
  smulh x16, x16, x22
  add x9, x9, x16
  smlal v22.2d, v21.2s, v8.2s
  ldr x16, [x3, #1056]
  smlal v18.2d, v21.2s, v6.2s
  sub x25, x8, x14
  ldr q26, [x3, #464]
  str x25, [x3, #1080]
  sub x25, x6, x10
  sub v26.2d, v31.2d, v26.2d
  str x25, [x3, #1088]
  smlal2 v27.2d, v21.4s, v6.4s
  sub x25, x7, x15
  ldr q15, [x3, #608]
  str x25, [x3, #1096]
  sub x25, x13, x16
  sub v15.2d, v15.2d, v16.2d
  str x25, [x3, #1104]
  smlal2 v18.2d, v21.4s, v8.4s
  ldr x25, [x3, #1064]
  ldr q16, [x3, #592]
  sub x23, x17, x25
  str x23, [x3, #1112]
  sub v13.2d, v16.2d, v13.2d
  ldr x23, [x3, #1072]
  ldr q16, [x3, #368]
  sub x20, x11, x23
  smlal2 v27.2d, v16.4s, v8.4s
  sub x8, x19, x8
  str q9, [x3, #576]
  sub x6, x4, x6
  sub x7, x21, x7
  ldr q9, [x3, #640]
  sub x13, x5, x13
  sub v9.2d, v9.2d, v14.2d
  sub x17, x12, x17
  smlal v18.2d, v16.2s, v8.2s
  sub x11, x9, x11
  sub x14, x14, x19
  ldr q14, [x3, #624]
  sub x4, x10, x4
  sub v11.2d, v14.2d, v11.2d
  ldr x10, [x2, #10904]
  ldr q14, [x3, #656]
  sub x15, x15, x21
  add x27, x1, #0x8, lsl #12
  ldr x19, [x27, #5336]
  sub v7.2d, v14.2d, v7.2d
  sub x5, x16, x5
  ldr q14, [x3, #672]
  ldr x16, [x1, #5464]
  sub v14.2d, v14.2d, v31.2d
  sub x12, x25, x12
  sub x9, x23, x9
  add v20.4s, v20.4s, v20.4s
  add x27, x1, #0x8, lsl #12
  ldr x21, [x27, #10776]
  ext v31.16b, v21.16b, v21.16b, #8
  lsl x23, x10, #4
  str q14, [x3, #560]
  add x25, x19, x24
  add x25, x25, x16
  ldr q14, [x3, #304]
  add x19, x25, x19
  str q7, [x3, #336]
  madd x14, x10, x19, x14
  add v7.4s, v14.4s, v1.4s
  str x11, [x3, #1056]
  smulh x11, x23, x19
  smlal v25.2d, v21.2s, v20.2s
  add x4, x4, x11
  smlal2 v22.2d, v21.4s, v20.4s
  add x11, x21, x22
  ext v21.16b, v16.16b, v16.16b, #8
  str x17, [x3, #1064]
  ldr x17, [x1, #10904]
  smlal v10.2d, v31.2s, v20.2s
  add x11, x11, x17
  smlal v28.2d, v31.2s, v8.2s
  add x21, x11, x21
  add v23.2d, v23.2d, v27.2d
  madd x15, x10, x21, x15
  str x13, [x3, #1072]
  smlal v19.2d, v31.2s, v6.2s
  smulh x13, x23, x21
  add v7.4s, v7.4s, v4.4s
  add x5, x5, x13
  smlal v22.2d, v16.2s, v20.2s
  ldr x13, [x1, #32664]
  str x7, [x3, #1120]
  smlal2 v10.2d, v31.4s, v20.4s
  ldr x7, [x1, #16344]
  smlal2 v28.2d, v31.4s, v8.4s
  str x6, [x3, #1128]
  add v27.4s, v0.4s, v3.4s
  add x6, x13, x7
  smlal2 v19.2d, v31.4s, v6.4s
  ldr x7, [x1, #24]
  add x6, x6, x7
  ldr q6, [x3, #448]
  madd x7, x10, x6, x12
  smlal2 v18.2d, v16.4s, v20.4s
  ldr x10, [x2, #5464]
  add v31.4s, v1.4s, v4.4s
  smulh x12, x23, x6
  add x9, x9, x12
  add v7.4s, v7.4s, v7.4s
  lsl x12, x10, #4
  smlal v28.2d, v21.2s, v20.2s
  madd x14, x10, x21, x14
  smlal v19.2d, v21.2s, v8.2s
  smulh x23, x12, x21
  add x4, x4, x23
  add v6.4s, v27.4s, v6.4s
  madd x15, x10, x6, x15
  smlal2 v28.2d, v21.4s, v20.4s
  smulh x23, x12, x6
  ldr q20, [x3, #704]
  add x5, x5, x23
  madd x7, x10, x25, x7
  add v27.4s, v31.4s, v20.4s
  ldr x10, [x2, #24]
  smlal v25.2d, v16.2s, v7.2s
  smulh x12, x12, x25
  smlal v10.2d, v21.2s, v7.2s
  add x9, x9, x12
  lsl x12, x10, #4
  add v31.4s, v2.4s, v5.4s
  madd x14, x10, x6, x14
  smlal2 v22.2d, v16.4s, v7.4s
  smulh x23, x12, x6
  smlal2 v19.2d, v21.4s, v8.4s
  add x4, x4, x23
  madd x15, x10, x25, x15
  ldr q8, [x3, #400]
  smulh x23, x12, x25
  ext v16.16b, v8.16b, v8.16b, #8
  add x5, x5, x23
  smlal2 v10.2d, v21.4s, v7.4s
  mov x23, #0x6
  movk x23, #0xea00, lsl #48
  madd x7, x10, x11, x7
  ldr q7, [x3, #688]
  mov x10, #0x6
  movk x10, #0xe900, lsl #48
  smlal v23.2d, v8.2s, v6.2s
  smulh x11, x12, x11
  add v21.4s, v5.4s, v7.4s
  mov x12, #0x1ffffffffffffff
  add x9, x9, x11
  add v31.4s, v31.4s, v7.4s
  mov x11, #0x100000000000000
  smlal v24.2d, v8.2s, v27.2s
  sub x15, x15, x5, lsl #60
  smlal v29.2d, v16.2s, v6.2s
  add x15, x15, x4, lsl #2
  smlal v30.2d, v16.2s, v27.2s
  sub x7, x7, x9, lsl #60
  add x5, x7, x5, lsl #2
  str q25, [x3, #480]
  add x27, x2, #0x8, lsl #12
  ldr x7, [x27, #10776]
  ldr q25, [x3, #544]
  add x15, x15, x23
  ext v7.16b, v25.16b, v25.16b, #8
  add x5, x5, x10
  ldr x10, [x3, #1080]
  smlal2 v24.2d, v8.4s, v6.4s
  and x12, x5, x12
  str q18, [x3, #464]
  sub x11, x12, x11
  ldr q18, [x3, #416]
  ldr x12, [x3, #1088]
  add x11, x11, x15, asr #58
  add v18.4s, v21.4s, v18.4s
  lsl x25, x7, #4
  smlal v12.2d, v8.2s, v31.2s
  add x24, x19, x24
  smlal v17.2d, v16.2s, v31.2s
  add x16, x24, x16
  madd x10, x7, x16, x10
  add v21.4s, v4.4s, v20.4s
  smulh x16, x25, x16
  smlal2 v26.2d, v8.4s, v31.4s
  add x12, x12, x16
  smlal2 v29.2d, v16.4s, v6.4s
  add x16, x21, x22
  add x17, x16, x17
  ldr q20, [x3, #528]
  ldr x22, [x3, #1096]
  str q22, [x3, #608]
  madd x22, x7, x17, x22
  ext v22.16b, v20.16b, v20.16b, #8
  str x11, [x3, #1080]
  smulh x11, x25, x17
  smlal2 v12.2d, v8.4s, v27.4s
  str x15, [x3, #1088]
  smlal2 v30.2d, v16.4s, v27.4s
  ldr x15, [x3, #1104]
  ldr q8, [x3, #288]
  add x11, x15, x11
  add x6, x6, x13
  add v0.4s, v8.4s, v0.4s
  ldr x13, [x1, #16344]
  smlal2 v17.2d, v16.4s, v31.4s
  add x13, x6, x13
  ldr q8, [x3, #432]
  ldr x15, [x3, #1112]
  madd x7, x7, x13, x15
  smlal v23.2d, v25.2s, v18.2s
  smulh x15, x25, x13
  add v8.4s, v21.4s, v8.4s
  add x15, x20, x15
  smlal v24.2d, v25.2s, v6.2s
  add x27, x2, #0x8, lsl #12
  ldr x20, [x27, #5336]
  lsl x25, x20, #4
  ldr q16, [x3, #320]
  madd x10, x20, x17, x10
  smlal v12.2d, v25.2s, v27.2s
  smulh x17, x25, x17
  add v14.4s, v14.4s, v1.4s
  add x12, x12, x17
  smlal v29.2d, v7.2s, v18.2s
  madd x17, x20, x13, x22
  smulh x22, x25, x13
  smlal v30.2d, v7.2s, v6.2s
  add x11, x11, x22
  add v0.4s, v0.4s, v3.4s
  madd x7, x20, x24, x7
  smlal v17.2d, v7.2s, v27.2s
  ldr x20, [x2, #32664]
  smulh x22, x25, x24
  ldr q3, [x3, #384]
  add x15, x15, x22
  smlal2 v24.2d, v25.4s, v18.4s
  lsl x22, x20, #4
  add v16.4s, v16.4s, v2.4s
  madd x10, x20, x13, x10
  smulh x13, x22, x13
  smlal2 v12.2d, v25.4s, v6.4s
  add x12, x12, x13
  smlal2 v26.2d, v25.4s, v27.4s
  madd x13, x20, x24, x17
  add v14.4s, v14.4s, v4.4s
  smulh x17, x22, x24
  add x11, x11, x17
  smlal2 v29.2d, v7.4s, v18.4s
  madd x7, x20, x16, x7
  smlal2 v30.2d, v7.4s, v6.4s
  smulh x17, x22, x16
  ext v21.16b, v3.16b, v3.16b, #8
  mov x20, #0xc
  movk x20, #0xea00, lsl #48
  add x15, x15, x17
  smlal2 v17.2d, v7.4s, v27.4s
  sub x10, x10, x12, lsl #60
  ldr q7, [x3, #512]
  add x9, x10, x9, lsl #3
  smlal v23.2d, v20.2s, v8.2s
  mov x10, #0x3ffffffffffffff
  sub x13, x13, x11, lsl #60
  add v16.4s, v16.4s, v5.4s
  mov x17, #0x200000000000000
  smlal v24.2d, v20.2s, v18.2s
  add x12, x13, x12, lsl #2
  smlal v12.2d, v20.2s, v6.2s
  sub x7, x7, x15, lsl #60
  add x7, x7, x11, lsl #2
  add v2.4s, v2.4s, v5.4s
  add x9, x9, x20
  smlal v29.2d, v22.2s, v8.2s
  add x11, x12, x23
  ldr q5, [x3, #688]
  add x7, x7, x23
  and x12, x9, x10
  smlal v30.2d, v22.2s, v18.2s
  sub x12, x12, x17
  ext v25.16b, v7.16b, v7.16b, #8
  ldr x13, [x2, #27224]
  smlal v17.2d, v22.2s, v6.2s
  add x5, x12, x5, asr #57
  and x12, x11, x10
  ldr q27, [x3, #496]
  sub x12, x12, x17
  smlal2 v24.2d, v20.4s, v8.4s
  ldr x20, [x3, #1128]
  add v1.4s, v1.4s, v4.4s
  add x9, x12, x9, asr #58
  smlal2 v12.2d, v20.4s, v18.4s
  ldr x12, [x3, #1120]
  and x22, x7, x10
  ldr q4, [x3, #704]
  sub x22, x22, x17
  smlal2 v26.2d, v20.4s, v6.4s
  add x11, x22, x11, asr #58
  add v2.4s, v2.4s, v5.4s
  ldr x22, [x3, #1072]
  lsl x25, x13, #4
  smlal2 v29.2d, v22.4s, v8.4s
  madd x8, x13, x24, x8
  smlal2 v30.2d, v22.4s, v18.4s
  smulh x24, x25, x24
  ext v5.16b, v27.16b, v27.16b, #8
  add x20, x20, x24
  madd x12, x13, x16, x12
  ldr q8, [x3, #336]
  smulh x24, x25, x16
  smlal2 v17.2d, v22.4s, v6.4s
  add x22, x22, x24
  smlal v13.2d, v3.2s, v14.2s
  ldr x24, [x3, #1064]
  madd x13, x13, x6, x24
  ldr q6, [x3, #576]
  smulh x24, x25, x6
  add v1.4s, v1.4s, v4.4s
  ldr x25, [x3, #1056]
  smlal v11.2d, v3.2s, v16.2s
  add x24, x25, x24
  ldr x25, [x2, #21784]
  smlal v15.2d, v21.2s, v0.2s
  lsl x17, x25, #4
  shl v4.2d, v10.2d, #35
  madd x8, x25, x16, x8
  ldr q18, [x3, #560]
  smulh x16, x17, x16
  add x16, x20, x16
  smlal v9.2d, v21.2s, v14.2s
  madd x12, x25, x6, x12
  smlal v8.2d, v21.2s, v16.2s
  smulh x20, x17, x6
  shl v20.2d, v28.2d, #35
  add x20, x22, x20
  madd x13, x25, x19, x13
  add v6.2d, v6.2d, v26.2d
  ldr x22, [x2, #16344]
  ldr q22, [x3, #608]
  smulh x17, x17, x19
  smlal v6.2d, v3.2s, v0.2s
  add x17, x24, x17
  lsl x24, x22, #4
  smlal2 v13.2d, v3.4s, v0.4s
  madd x8, x22, x6, x8
  smlal2 v11.2d, v3.4s, v14.4s
  smulh x6, x24, x6
  smlal2 v18.2d, v3.4s, v16.4s
  add x6, x16, x6
  shl v3.2d, v19.2d, #35
  madd x12, x22, x19, x12
  smulh x16, x24, x19
  smlal2 v15.2d, v21.4s, v0.4s
  add x16, x20, x16
  ldr q26, [x3, #464]
  madd x13, x22, x21, x13
  smlal2 v9.2d, v21.4s, v14.4s
  smulh x19, x24, x21
  add x17, x17, x19
  usra v22.2d, v20.2d, #6
  sub x8, x8, x6, lsl #60
  smlal2 v8.2d, v21.4s, v16.4s
  add x8, x8, x15, lsl #2
  smlal v6.2d, v7.2s, v2.2s
  sub x12, x12, x16, lsl #60
  add x6, x12, x6, lsl #2
  shl v16.2d, v29.2d, #35
  sub x12, x13, x17, lsl #60
  smlal v13.2d, v7.2s, v0.2s
  add x12, x12, x16, lsl #2
  smlal v11.2d, v7.2s, v14.2s
  mov x13, #0x200000000000000
  sub x4, x14, x4, lsl #60
  usra v26.2d, v3.2d, #6
  add x4, x4, x17, lsl #2
  smlal v15.2d, v25.2s, v2.2s
  add x8, x8, x23
  smlal v9.2d, v25.2s, v0.2s
  add x6, x6, x23
  add x12, x12, x23
  ssra v22.2d, v10.2d, #29
  add x4, x4, x23
  smlal v8.2d, v25.2s, v14.2s
  and x14, x8, x10
  smlal2 v13.2d, v7.4s, v2.4s
  sub x14, x14, x13
  add x7, x14, x7, asr #58
  usra v23.2d, v16.2d, #6
  and x14, x6, x10
  smlal2 v11.2d, v7.4s, v0.4s
  sub x14, x14, x13
  smlal2 v18.2d, v7.4s, v14.4s
  ldr x15, [x3, #1088]
  add x8, x14, x8, asr #58
  ssra v26.2d, v28.2d, #29
  and x14, x12, x10
  smlal2 v15.2d, v25.4s, v2.4s
  sub x14, x14, x13
  smlal2 v9.2d, v25.4s, v0.4s
  ldr x16, [x3, #1472]
  add x6, x14, x6, asr #58
  shl v3.2d, v30.2d, #35
  and x14, x4, x10
  smlal2 v8.2d, v25.4s, v14.4s
  sub x14, x14, x13
  smlal v6.2d, v27.2s, v1.2s
  add x12, x14, x12, asr #58
  and x10, x15, x10
  ssra v23.2d, v19.2d, #29
  sub x10, x10, x13
  smlal v13.2d, v27.2s, v2.2s
  add x4, x10, x4, asr #58
  smlal v11.2d, v27.2s, v0.2s
  str x5, [x16, #8]
  shl v7.2d, v17.2d, #35
  ldr x5, [x3, #1080]
  str x9, [x16, #5448]
  smlal v15.2d, v5.2s, v1.2s
  str x11, [x16, #10888]
  smlal v9.2d, v5.2s, v2.2s
  str x7, [x16, #16328]
  usra v24.2d, v3.2d, #6
  str x8, [x16, #21768]
  str x6, [x16, #27208]
  smlal v8.2d, v5.2s, v0.2s
  str x12, [x16, #32648]
  smlal2 v13.2d, v27.4s, v1.4s
  add x27, x16, #0x8, lsl #12
  str x4, [x27, #5320]
  FASTP_ADR x27, Lgo_i128_02000000000000000200000000000000
  ldr q3, [x27]
  add x27, x16, #0x8, lsl #12
  str x5, [x27, #10760]
  smlal2 v11.2d, v27.4s, v2.4s
  smlal2 v18.2d, v27.4s, v0.4s
  usra v12.2d, v7.2d, #6
  smlal2 v15.2d, v5.4s, v1.4s
  smlal2 v9.2d, v5.4s, v2.4s
  ssra v24.2d, v29.2d, #29
  smlal2 v8.2d, v5.4s, v0.4s
  add v0.2d, v22.2d, v3.2d
  ldr q1, [x3, #480]
  ssra v12.2d, v30.2d, #29
  add v2.2d, v26.2d, v3.2d
  add v5.2d, v23.2d, v3.2d
  shl v7.2d, v15.2d, #35
  ssra v18.2d, v8.2d, #29
  shl v10.2d, v9.2d, #35
  usra v6.2d, v7.2d, #6
  add v1.2d, v1.2d, v18.2d
  usra v13.2d, v10.2d, #6
  ssra v6.2d, v17.2d, #29
  add v1.2d, v1.2d, v18.2d
  ssra v13.2d, v15.2d, #29
  shl v7.2d, v8.2d, #35
  usra v1.2d, v4.2d, #6
  add v4.2d, v24.2d, v3.2d
  usra v11.2d, v7.2d, #6
  add v1.2d, v1.2d, v3.2d
  add v7.2d, v12.2d, v3.2d
  ssra v11.2d, v9.2d, #29
  add v6.2d, v6.2d, v3.2d
  add v8.2d, v13.2d, v3.2d
  FASTP_ADR x27, Lgo_i128_01000000000000000100000000000000
  ldr q9, [x27]
  FASTP_ADR x27, Lgo_i128_03ffffffffffffff03ffffffffffffff
  ldr q10, [x27]
  FASTP_ADR x27, Lgo_i128_01ffffffffffffff01ffffffffffffff
  ldr q12, [x27]
  add v11.2d, v11.2d, v9.2d
  and v13.16b, v1.16b, v10.16b
  and v14.16b, v0.16b, v10.16b
  and v15.16b, v2.16b, v10.16b
  sub v13.2d, v13.2d, v3.2d
  sub v14.2d, v14.2d, v3.2d
  sub v15.2d, v15.2d, v3.2d
  ssra v13.2d, v11.2d, #57
  ssra v14.2d, v1.2d, #58
  ssra v15.2d, v0.2d, #58
  and v0.16b, v5.16b, v10.16b
  and v1.16b, v4.16b, v10.16b
  and v16.16b, v7.16b, v10.16b
  sub v0.2d, v0.2d, v3.2d
  sub v1.2d, v1.2d, v3.2d
  sub v16.2d, v16.2d, v3.2d
  ssra v0.2d, v2.2d, #58
  ssra v1.2d, v5.2d, #58
  ssra v16.2d, v4.2d, #58
  and v2.16b, v6.16b, v10.16b
  and v4.16b, v8.16b, v10.16b
  and v5.16b, v11.16b, v12.16b
  sub v2.2d, v2.2d, v3.2d
  sub v3.2d, v4.2d, v3.2d
  sub v4.2d, v5.2d, v9.2d
  ssra v2.2d, v7.2d, #58
  ssra v3.2d, v6.2d, #58
  ssra v4.2d, v8.2d, #58
  str q13, [x0]
  str q14, [x0, #5440]
  str q15, [x0, #10880]
  str q0, [x0, #16320]
  str q1, [x0, #21760]
  str q16, [x0, #27200]
  str q2, [x0, #32640]
  str q3, [x0, #38080]
  str q4, [x0, #43520]
  ret
  udf #0
  udf #0
  udf #0
Lgo_four521_local:
  ldr x4, [x3, #1488]
  cbnz x4, Lgo_four521_local_0
  b Lgo_four521neon_local
Lgo_four521_local_0:
  ptrue p0.d, vl2
  ldr q0, [x2, #43520]
  ldr x4, [x1, #16]
  ldr x5, [x1, #32656]
  add x27, x1, #0x8, lsl #12
  ldr x6, [x27, #5328]
  ldr q1, [x2, #10880]
  add x27, x1, #0x8, lsl #12
  ldr x7, [x27, #10768]
  lsl x8, x4, #4
  ldr q2, [x1, #38080]
  lsl x9, x5, #1
  mul x10, x4, x9
  ldr x11, [x1, #5456]
  ldr q3, [x1, #43520]
  smulh x12, x8, x9
  ldr x13, [x1, #27216]
  ldr q4, [x2, #38080]
  lsl x14, x6, #1
  mul x15, x4, x14
  smulh x16, x8, x14
  ldr q5, [x2, #5440]
  lsl x17, x7, #1
  mul x19, x4, x17
  ldr q6, [x2, #32640]
  smulh x8, x8, x17
  lsl x20, x11, #4
  lsl x21, x13, #1
  ldr q7, [x2]
  madd x10, x11, x21, x10
  smulh x22, x20, x21
  sub v8.2d, v0.2d, v1.2d
  ldr x23, [x1, #10896]
  add x12, x12, x22
  ldr x22, [x1, #21776]
  add v9.2d, v2.2d, v2.2d
  madd x15, x11, x9, x15
  smulh x24, x20, x9
  ldr q10, [x1]
  add x16, x16, x24
  madd x19, x11, x14, x19
  add v11.2d, v3.2d, v3.2d
  smulh x14, x20, x14
  add x8, x8, x14
  lsl x14, x23, #4
  sub v12.2d, v4.2d, v5.2d
  lsl x20, x22, #1
  madd x10, x23, x20, x10
  ldr q13, [x2, #27200]
  smulh x24, x14, x20
  add x12, x12, x24
  ldr x24, [x1, #16336]
  sub v14.2d, v6.2d, v7.2d
  madd x15, x23, x21, x15
  smulh x25, x14, x21
  shl v15.2d, v8.2d, #3
  add x16, x16, x25
  madd x19, x23, x9, x19
  smulh x9, x14, x9
  ldr q16, [x1, #21760]
  add x8, x8, x9
  lsl x9, x24, #4
  mul z17.d, z8.d, z9.d
  madd x10, x24, x24, x10
  smulh x14, x9, x24
  add x12, x12, x14
  mul z18.d, z8.d, z11.d
  madd x14, x24, x20, x15
  smulh x15, x9, x20
  shl v19.2d, v12.2d, #3
  add x15, x16, x15
  madd x16, x24, x21, x19
  smulh x9, x9, x21
  mul z8.d, z8.d, z10.d
  add x8, x8, x9
  lsl x9, x22, #4
  ldr q20, [x1, #27200]
  madd x16, x22, x22, x16
  smulh x9, x9, x22
  shl v21.2d, v14.2d, #3
  add x8, x8, x9
  lsl x9, x6, #4
  lsl x19, x7, #2
  sub v22.2d, v13.2d, v0.2d
  madd x10, x6, x19, x10
  smulh x9, x9, x19
  ldr q23, [x1, #32640]
  add x9, x12, x9
  lsl x12, x7, #4
  mov x19, #0x6
  movk x19, #0xea00, lsl #48
  sqrdmulh z9.d, z15.d, z9.d
  madd x14, x7, x17, x14
  mov x20, #0x6
  movk x20, #0xe900, lsl #48
  add v24.2d, v16.2d, v16.2d
  smulh x12, x12, x17
  mov x17, #0x1ffffffffffffff
  add x12, x15, x12
  sqrdmulh z25.d, z15.d, z11.d
  mov x15, #0x100000000000000
  sub x14, x14, x12, lsl #60
  ldr q26, [x2, #21760]
  add x14, x14, x9, lsl #2
  sub x16, x16, x8, lsl #60
  add x12, x16, x12, lsl #2
  sqrdmulh z15.d, z15.d, z10.d
  add x14, x14, x19
  add x12, x12, x20
  shl v27.2d, v22.2d, #3
  and x16, x12, x17
  sub x15, x16, x15
  ldr q28, [x1, #5440]
  add x15, x15, x14, asr #58
  lsl x16, x4, #4
  mul x17, x4, x4
  add v29.2d, v20.2d, v20.2d
  smulh x20, x16, x4
  lsl x21, x11, #1
  mla z17.d, p0/m, z12.d, z11.d
  mul x25, x4, x21
  smulh x21, x16, x21
  str x15, [x3, #1056]
  add v30.2d, v23.2d, v23.2d
  lsl x15, x23, #1
  str x14, [x3, #1064]
  mla z18.d, p0/m, z12.d, z10.d
  mul x14, x4, x15
  smulh x15, x16, x15
  lsl x16, x11, #4
  sqrdmlah z9.d, z19.d, z11.d
  str x9, [x3, #1072]
  lsl x9, x7, #2
  sub v11.2d, v26.2d, v4.2d
  madd x17, x11, x9, x17
  smulh x7, x16, x9
  add x7, x20, x7
  sqrdmlah z25.d, z19.d, z10.d
  madd x14, x11, x11, x14
  smulh x16, x16, x11
  mla z8.d, p0/m, z12.d, z28.d
  add x15, x15, x16
  lsl x16, x23, #4
  lsl x20, x6, #2
  ldr q12, [x2, #16320]
  madd x17, x23, x20, x17
  smulh x6, x16, x20
  sqrdmlah z15.d, z19.d, z28.d
  add x6, x7, x6
  madd x7, x23, x9, x25
  ldr q19, [x1, #10880]
  smulh x16, x16, x9
  add x16, x21, x16
  lsl x21, x24, #4
  shl v31.2d, v11.2d, #3
  lsl x25, x5, #2
  madd x17, x24, x25, x17
  mla z17.d, p0/m, z14.d, z10.d
  smulh x5, x21, x25
  add x5, x6, x5
  madd x6, x24, x20, x7
  add v4.2d, v2.2d, v2.2d
  smulh x7, x21, x20
  add x7, x16, x7
  sqrdmlah z9.d, z21.d, z10.d
  madd x14, x24, x9, x14
  smulh x9, x21, x9
  add x9, x15, x9
  mla z18.d, p0/m, z14.d, z28.d
  lsl x15, x22, #4
  lsl x16, x13, #2
  sub v0.2d, v12.2d, v6.2d
  madd x17, x22, x16, x17
  smulh x16, x15, x16
  add x5, x5, x16
  sqrdmlah z25.d, z21.d, z28.d
  madd x6, x22, x25, x6
  smulh x16, x15, x25
  mla z8.d, p0/m, z14.d, z19.d
  add x7, x7, x16
  madd x14, x22, x20, x14
  sqrdmlah z15.d, z21.d, z19.d
  smulh x15, x15, x20
  add x9, x9, x15
  lsl x15, x13, #4
  shl v14.2d, v0.2d, #3
  lsl x16, x13, #1
  madd x6, x13, x16, x6
  mul z21.d, z22.d, z24.d
  smulh x16, x15, x16
  add x7, x7, x16
  madd x14, x13, x25, x14
  add v6.2d, v3.2d, v3.2d
  smulh x15, x15, x25
  mov x16, #0xc
  movk x16, #0xea00, lsl #48
  sqrdmulh z24.d, z27.d, z24.d
  add x9, x9, x15
  sub x15, x17, x5, lsl #60
  add x8, x15, x8, lsl #3
  mul z10.d, z22.d, z29.d
  mov x15, #0x3ffffffffffffff
  sub x6, x6, x7, lsl #60
  sub v23.2d, v1.2d, v13.2d
  mov x17, #0x200000000000000
  add x5, x6, x5, lsl #2
  sub x6, x14, x9, lsl #60
  sqrdmulh z13.d, z27.d, z29.d
  add x6, x6, x7, lsl #2
  add x7, x8, x16
  mul z22.d, z22.d, z30.d
  add x5, x5, x19
  add x6, x6, x19
  and x8, x7, x15
  sqrdmulh z27.d, z27.d, z30.d
  sub x8, x8, x17
  add x8, x8, x12, asr #57
  shl v3.2d, v23.2d, #3
  and x12, x5, x15
  sub x12, x12, x17
  mla z21.d, p0/m, z11.d, z29.d
  add x7, x12, x7, asr #58
  and x12, x6, x15
  sub x12, x12, x17
  sqrdmlah z24.d, z31.d, z29.d
  add x5, x12, x5, asr #58
  lsl x12, x4, #4
  mla z10.d, p0/m, z11.d, z30.d
  lsl x14, x24, #1
  mul x16, x4, x14
  smulh x20, x12, x14
  sub v29.2d, v5.2d, v26.2d
  lsl x21, x22, #1
  mul x24, x4, x21
  sqrdmlah z13.d, z31.d, z30.d
  smulh x25, x12, x21
  lsl x17, x13, #1
  mul x4, x4, x17
  mla z22.d, p0/m, z11.d, z4.d
  smulh x12, x12, x17
  lsl x17, x11, #4
  sqrdmlah z27.d, z31.d, z4.d
  lsl x15, x23, #1
  madd x16, x11, x15, x16
  smulh x15, x17, x15
  shl v11.2d, v29.2d, #3
  add x15, x20, x15
  madd x20, x11, x14, x24
  mla z21.d, p0/m, z0.d, z30.d
  smulh x24, x17, x14
  add x24, x25, x24
  sqrdmlah z24.d, z14.d, z30.d
  madd x4, x11, x21, x4
  smulh x11, x17, x21
  add x11, x12, x11
  mla z10.d, p0/m, z0.d, z4.d
  lsl x12, x23, #4
  add x27, x1, #0x8, lsl #12
  ldr x17, [x27, #10768]
  sub v30.2d, v7.2d, v12.2d
  madd x20, x23, x23, x20
  smulh x21, x12, x23
  add x21, x24, x21
  sqrdmlah z13.d, z14.d, z4.d
  madd x4, x23, x14, x4
  smulh x12, x12, x14
  mla z22.d, p0/m, z0.d, z6.d
  add x27, x1, #0x8, lsl #12
  ldr x14, [x27, #5328]
  add x11, x11, x12
  lsl x12, x22, #4
  sqrdmlah z27.d, z14.d, z6.d
  lsl x17, x17, #2
  madd x16, x22, x17, x16
  shl v0.2d, v30.2d, #3
  smulh x12, x12, x17
  add x12, x15, x12
  lsl x15, x13, #4
  mul z4.d, z23.d, z28.d
  ldr x22, [x1, #32656]
  lsl x23, x14, #2
  ldr q6, [x1, #16320]
  madd x16, x13, x23, x16
  smulh x24, x15, x23
  add x12, x12, x24
  sqrdmulh z14.d, z3.d, z28.d
  madd x13, x13, x17, x20
  smulh x15, x15, x17
  mul z31.d, z23.d, z19.d
  add x15, x21, x15
  lsl x20, x22, #4
  sub v12.2d, v21.2d, v17.2d
  lsl x21, x22, #1
  madd x16, x22, x21, x16
  smulh x21, x20, x21
  sub v26.2d, v24.2d, v9.2d
  add x12, x12, x21
  madd x13, x22, x23, x13
  sqrdmulh z7.d, z3.d, z19.d
  smulh x21, x20, x23
  add x15, x15, x21
  madd x4, x22, x17, x4
  str q26, [x3, #288]
  smulh x17, x20, x17
  add x11, x11, x17
  sub v26.2d, v10.2d, v18.2d
  lsl x17, x14, #4
  lsl x20, x14, #1
  madd x4, x14, x20, x4
  str q26, [x3, #304]
  smulh x14, x17, x20
  ldr x17, [x3, #1072]
  sub v26.2d, v13.2d, v25.2d
  add x11, x11, x14
  sub x14, x16, x12, lsl #60
  add x9, x14, x9, lsl #2
  mul z23.d, z23.d, z6.d
  sub x13, x13, x15, lsl #60
  add x12, x13, x12, lsl #2
  str q26, [x3, #320]
  sub x4, x4, x11, lsl #60
  mov x13, #0x3ffffffffffffff
  add x4, x4, x15, lsl #2
  sub v26.2d, v22.2d, v8.2d
  mov x14, #0x200000000000000
  sub x10, x10, x17, lsl #60
  str q26, [x3, #336]
  add x10, x10, x11, lsl #2
  add x9, x9, x19
  sub v26.2d, v27.2d, v15.2d
  add x11, x12, x19
  add x4, x4, x19
  add x10, x10, x19
  sqrdmulh z3.d, z3.d, z6.d
  and x12, x9, x13
  sub x12, x12, x14
  mla z4.d, p0/m, z29.d, z19.d
  add x6, x12, x6, asr #58
  and x12, x11, x13
  sub x12, x12, x14
  sqrdmlah z14.d, z11.d, z19.d
  ldr x15, [x3, #1064]
  add x9, x12, x9, asr #58
  mla z31.d, p0/m, z29.d, z6.d
  and x12, x4, x13
  sub x12, x12, x14
  ldr x16, [x3, #1472]
  sqrdmlah z7.d, z11.d, z6.d
  add x11, x12, x11, asr #58
  and x12, x10, x13
  mla z23.d, p0/m, z29.d, z16.d
  sub x12, x12, x14
  add x4, x12, x4, asr #58
  and x12, x15, x13
  sqrdmlah z3.d, z11.d, z16.d
  sub x12, x12, x14
  add x10, x12, x10, asr #58
  mla z4.d, p0/m, z30.d, z6.d
  str x8, [x16]
  ldr x8, [x3, #1056]
  sqrdmlah z14.d, z0.d, z6.d
  str x7, [x16, #5440]
  add x27, x2, #0x8, lsl #12
  ldr x7, [x27, #10776]
  ldr x12, [x2, #10904]
  mla z31.d, p0/m, z30.d, z16.d
  str x5, [x16, #10880]
  str x6, [x16, #16320]
  shl v11.2d, v1.2d, #3
  add x27, x1, #0x8, lsl #12
  ldr x5, [x27, #5336]
  str x9, [x16, #21760]
  str x11, [x16, #27200]
  add v29.2d, v2.2d, v16.2d
  str x4, [x16, #32640]
  add x27, x1, #0x8, lsl #12
  ldr x4, [x27, #10776]
  sqrdmlah z7.d, z0.d, z16.d
  add x27, x16, #0x8, lsl #12
  str x10, [x27, #5312]
  add x27, x16, #0x8, lsl #12
  str x8, [x27, #10752]
  sub x6, x7, x12
  mla z23.d, p0/m, z30.d, z20.d
  ldr x8, [x1, #24]
  lsl x9, x6, #4
  sqrdmlah z3.d, z0.d, z20.d
  add x10, x5, x5
  add x27, x2, #0x8, lsl #12
  ldr x11, [x27, #5336]
  ldr x13, [x2, #5464]
  sub v0.2d, v4.2d, v21.2d
  mul x14, x6, x10
  smulh x10, x9, x10
  sub v4.2d, v17.2d, v4.2d
  add x15, x4, x4
  mul x17, x6, x15
  smulh x19, x9, x15
  sub v17.2d, v14.2d, v24.2d
  mul x6, x6, x8
  smulh x9, x9, x8
  sub v9.2d, v9.2d, v14.2d
  sub x20, x11, x13
  ldr x21, [x1, #5464]
  sub v10.2d, v31.2d, v10.2d
  lsl x22, x20, #4
  madd x14, x20, x15, x14
  smulh x15, x22, x15
  sub v14.2d, v18.2d, v31.2d
  ldr x23, [x2, #32664]
  ldr x24, [x2, #24]
  ldr q18, [x1, #43520]
  add x10, x10, x15
  madd x15, x20, x8, x17
  smulh x17, x22, x8
  sub v13.2d, v7.2d, v13.2d
  add x17, x19, x17
  madd x6, x20, x21, x6
  ldr q21, [x1, #32640]
  smulh x19, x22, x21
  add x9, x9, x19
  sub x19, x23, x24
  sub v7.2d, v25.2d, v7.2d
  ldr x20, [x1, #10904]
  lsl x22, x19, #4
  sub v22.2d, v23.2d, v22.2d
  madd x14, x19, x8, x14
  smulh x25, x22, x8
  add x10, x10, x25
  sub v8.2d, v8.2d, v23.2d
  madd x15, x19, x21, x15
  smulh x25, x22, x21
  sub v23.2d, v3.2d, v27.2d
  add x17, x17, x25
  madd x6, x19, x20, x6
  ldr q24, [x1]
  ldr x19, [x2, #27224]
  smulh x22, x22, x20
  add x9, x9, x22
  sub v3.2d, v15.2d, v3.2d
  ldr x22, [x1, #21784]
  sub x25, x19, x7
  ldr q15, [x2]
  lsl x16, x25, #4
  add x7, x22, x22
  mul x8, x25, x7
  add v25.2d, v29.2d, v28.2d
  smulh x7, x16, x7
  ldr x24, [x1, #27224]
  add v27.2d, v18.2d, v20.2d
  add x22, x24, x24
  mul x24, x25, x22
  smulh x13, x16, x22
  add v29.2d, v21.2d, v6.2d
  str x9, [x3, #1072]
  ldr x9, [x1, #32664]
  shl v30.2d, v5.2d, #3
  str x6, [x3, #1064]
  add x6, x9, x9
  mul x25, x25, x6
  add v2.2d, v25.2d, v2.2d
  smulh x16, x16, x6
  ldr x9, [x2, #21784]
  add v27.2d, v27.2d, v19.2d
  str x17, [x3, #1056]
  sub x17, x9, x11
  lsl x11, x17, #4
  add v24.2d, v29.2d, v24.2d
  madd x8, x17, x22, x8
  smulh x22, x11, x22
  shl v29.2d, v15.2d, #3
  add x7, x7, x22
  madd x22, x17, x6, x24
  mla z4.d, p0/m, z1.d, z2.d
  smulh x24, x11, x6
  add x13, x13, x24
  add x24, x5, x5
  add v18.2d, v27.2d, v18.2d
  madd x17, x17, x24, x25
  smulh x11, x11, x24
  sqrdmlah z9.d, z11.d, z2.d
  add x11, x16, x11
  ldr x16, [x2, #16344]
  sub x25, x16, x23
  mla z8.d, p0/m, z1.d, z24.d
  lsl x23, x25, #4
  madd x8, x25, x6, x8
  mla z14.d, p0/m, z1.d, z18.d
  smulh x6, x23, x6
  add x6, x7, x6
  madd x7, x25, x24, x22
  sqrdmlah z7.d, z11.d, z18.d
  smulh x22, x23, x24
  add x13, x13, x22
  sqrdmlah z3.d, z11.d, z24.d
  add x22, x4, x4
  madd x17, x25, x22, x17
  smulh x22, x23, x22
  mla z4.d, p0/m, z5.d, z18.d
  ldr x23, [x1, #16344]
  add x11, x11, x22
  sqrdmlah z9.d, z30.d, z18.d
  sub x22, x12, x19
  ldr x24, [x2, #5464]
  mla z14.d, p0/m, z5.d, z24.d
  lsl x25, x22, #4
  mul x19, x22, x21
  smulh x4, x25, x21
  FASTP_ADR x27, Lgo_i128_02000000000000000200000000000000
  ldr q1, [x27]
  mul x21, x22, x20
  smulh x5, x25, x20
  ldr q11, [x2, #43520]
  mul x22, x22, x23
  smulh x25, x25, x23
  sub x12, x24, x9
  sqrdmlah z7.d, z30.d, z24.d
  lsl x9, x12, #4
  madd x19, x12, x20, x19
  FASTP_ADR x27, Lgo_i128_01000000000000000100000000000000
  ldr q31, [x27]
  smulh x24, x9, x20
  add x4, x4, x24
  madd x21, x12, x23, x21
  mla z8.d, p0/m, z5.d, z25.d
  smulh x24, x9, x23
  add x5, x5, x24
  FASTP_ADR x27, Lgo_i128_01ffffffffffffff01ffffffffffffff
  ldr q5, [x27]
  ldr x24, [x1, #21784]
  madd x12, x12, x24, x22
  smulh x9, x9, x24
  sqrdmlah z3.d, z30.d, z25.d
  add x9, x25, x9
  ldr x22, [x2, #24]
  mla z4.d, p0/m, z15.d, z24.d
  sub x25, x22, x16
  lsl x16, x25, #4
  madd x19, x25, x23, x19
  sqrdmlah z9.d, z29.d, z24.d
  smulh x22, x16, x23
  add x4, x4, x22
  shl v30.2d, v11.2d, #3
  madd x21, x25, x24, x21
  smulh x22, x16, x24
  add v16.2d, v2.2d, v16.2d
  add x5, x5, x22
  ldr x22, [x1, #27224]
  madd x12, x25, x22, x12
  mla z14.d, p0/m, z15.d, z25.d
  smulh x16, x16, x22
  add x9, x9, x16
  sqrdmlah z7.d, z29.d, z25.d
  ldr x16, [x3, #1056]
  sub x25, x8, x14
  str x25, [x3, #1080]
  mla z8.d, p0/m, z15.d, z27.d
  sub x25, x6, x10
  str x25, [x3, #1088]
  ldr q15, [x3, #288]
  sub x25, x7, x15
  str x25, [x3, #1096]
  sub x25, x13, x16
  add v25.2d, v16.2d, v28.2d
  str x25, [x3, #1104]
  ldr x25, [x3, #1064]
  add v20.2d, v18.2d, v20.2d
  sub x23, x17, x25
  str x23, [x3, #1112]
  ldr x23, [x3, #1072]
  sqrdmlah z3.d, z29.d, z27.d
  sub x20, x11, x23
  sub x8, x19, x8
  ldr q27, [x2, #38080]
  sub x6, x4, x6
  sub x7, x21, x7
  sub x13, x5, x13
  ldr q28, [x3, #304]
  sub x17, x12, x17
  sub x11, x9, x11
  mla z12.d, p0/m, z11.d, z25.d
  sub x14, x14, x19
  sub x4, x10, x4
  add v19.2d, v20.2d, v19.2d
  ldr x10, [x2, #10904]
  sub x15, x15, x21
  add x27, x1, #0x8, lsl #12
  ldr x19, [x27, #5336]
  add v21.2d, v24.2d, v21.2d
  sub x5, x16, x5
  ldr x16, [x1, #5464]
  ldr q24, [x3, #320]
  sub x12, x25, x12
  sub x9, x23, x9
  add x27, x1, #0x8, lsl #12
  ldr x21, [x27, #10776]
  shl v29.2d, v7.2d, #60
  lsl x23, x10, #4
  add x25, x19, x24
  sqrdmlah z15.d, z30.d, z25.d
  add x25, x25, x16
  add x19, x25, x19
  madd x14, x10, x19, x14
  shl v25.2d, v27.2d, #3
  str x11, [x3, #1056]
  smulh x11, x23, x19
  str q4, [x3, #288]
  add x4, x4, x11
  add x11, x21, x22
  str x17, [x3, #1064]
  shl v4.2d, v3.2d, #60
  ldr x17, [x1, #10904]
  add x11, x11, x17
  mla z28.d, p0/m, z11.d, z19.d
  add x21, x11, x21
  madd x15, x10, x21, x15
  add v6.2d, v21.2d, v6.2d
  str x13, [x3, #1072]
  smulh x13, x23, x21
  add x5, x5, x13
  sub v14.2d, v14.2d, v29.2d
  ldr x13, [x1, #32664]
  str x7, [x3, #1120]
  sqrdmlah z24.d, z30.d, z19.d
  ldr x7, [x1, #16344]
  str x6, [x3, #1128]
  add x6, x13, x7
  mla z12.d, p0/m, z27.d, z19.d
  ldr x7, [x1, #24]
  add x6, x6, x7
  ldr q29, [x2, #32640]
  madd x7, x10, x6, x12
  ldr x10, [x2, #5464]
  smulh x12, x23, x6
  str q18, [x3, #304]
  add x9, x9, x12
  lsl x12, x10, #4
  shl v18.2d, v29.2d, #3
  madd x14, x10, x21, x14
  smulh x23, x12, x21
  add x4, x4, x23
  sub v4.2d, v8.2d, v4.2d
  madd x15, x10, x6, x15
  smulh x23, x12, x6
  ldr q8, [x3, #336]
  add x5, x5, x23
  madd x7, x10, x25, x7
  ldr x10, [x2, #24]
  mla z8.d, p0/m, z11.d, z6.d
  smulh x12, x12, x25
  add x9, x9, x12
  adr z11.d, [z14.d, z9.d, lsl #2]
  lsl x12, x10, #4
  madd x14, x10, x6, x14
  sqrdmlah z26.d, z30.d, z6.d
  smulh x23, x12, x6
  add x4, x4, x23
  madd x15, x10, x25, x15
  sqrdmlah z15.d, z25.d, z19.d
  smulh x23, x12, x25
  add x5, x5, x23
  adr z4.d, [z4.d, z7.d, lsl #2]
  mov x23, #0x6
  movk x23, #0xea00, lsl #48
  madd x7, x10, x11, x7
  mov x10, #0x6
  movk x10, #0xe900, lsl #48
  mla z28.d, p0/m, z27.d, z6.d
  smulh x11, x12, x11
  mov x12, #0x1ffffffffffffff
  add v7.2d, v11.2d, v1.2d
  add x9, x9, x11
  mov x11, #0x100000000000000
  sub x15, x15, x5, lsl #60
  sqrdmlah z24.d, z25.d, z6.d
  add x15, x15, x4, lsl #2
  sub x7, x7, x9, lsl #60
  mla z8.d, p0/m, z27.d, z16.d
  add x5, x7, x5, lsl #2
  add x27, x2, #0x8, lsl #12
  ldr x7, [x27, #10776]
  add x15, x15, x23
  add v4.2d, v4.2d, v31.2d
  add x5, x5, x10
  ldr x10, [x3, #1080]
  sqrdmlah z26.d, z25.d, z16.d
  and x12, x5, x12
  sub x11, x12, x11
  mla z12.d, p0/m, z29.d, z6.d
  ldr x12, [x3, #1088]
  add x11, x11, x15, asr #58
  lsl x25, x7, #4
  sqrdmlah z15.d, z18.d, z6.d
  add x24, x19, x24
  add x16, x24, x16
  and v5.16b, v4.16b, v5.16b
  madd x10, x7, x16, x10
  smulh x16, x25, x16
  add x12, x12, x16
  mla z28.d, p0/m, z29.d, z16.d
  add x16, x21, x22
  add x17, x16, x17
  sqrdmlah z24.d, z18.d, z16.d
  ldr x22, [x3, #1096]
  madd x22, x7, x17, x22
  str x11, [x3, #1080]
  mla z8.d, p0/m, z29.d, z20.d
  smulh x11, x25, x17
  str x15, [x3, #1088]
  FASTP_ADR x27, Lgo_i128_03ffffffffffffff03ffffffffffffff
  ldr q6, [x27]
  ldr x15, [x3, #1104]
  add x11, x15, x11
  add x6, x6, x13
  sub v5.2d, v5.2d, v31.2d
  ldr x13, [x1, #16344]
  add x13, x6, x13
  sqrdmlah z26.d, z18.d, z20.d
  ldr x15, [x3, #1112]
  madd x7, x7, x13, x15
  smulh x15, x25, x13
  ldr q11, [x2, #27200]
  add x15, x20, x15
  add x27, x2, #0x8, lsl #12
  ldr x20, [x27, #5336]
  shl v14.2d, v15.2d, #60
  lsl x25, x20, #4
  madd x10, x20, x17, x10
  ssra v5.2d, v7.2d, #58
  smulh x17, x25, x17
  add x12, x12, x17
  madd x17, x20, x13, x22
  shl v18.2d, v24.2d, #60
  smulh x22, x25, x13
  add x11, x11, x22
  sub v12.2d, v12.2d, v14.2d
  madd x7, x20, x24, x7
  ldr x20, [x2, #32664]
  smulh x22, x25, x24
  shl v14.2d, v26.2d, #60
  add x15, x15, x22
  lsl x22, x20, #4
  sub v18.2d, v28.2d, v18.2d
  madd x10, x20, x13, x10
  smulh x13, x22, x13
  add x12, x12, x13
  adr z3.d, [z12.d, z3.d, lsl #3]
  madd x13, x20, x24, x17
  smulh x17, x22, x24
  shl v12.2d, v11.2d, #3
  add x11, x11, x17
  madd x7, x20, x16, x7
  smulh x17, x22, x16
  ldr q19, [x2, #21760]
  mov x20, #0xc
  movk x20, #0xea00, lsl #48
  add x15, x15, x17
  mla z0.d, p0/m, z11.d, z16.d
  sub x10, x10, x12, lsl #60
  add x9, x10, x9, lsl #3
  sub v8.2d, v8.2d, v14.2d
  mov x10, #0x3ffffffffffffff
  sub x13, x13, x11, lsl #60
  mov x17, #0x200000000000000
  mla z10.d, p0/m, z11.d, z20.d
  add x12, x13, x12, lsl #2
  sub x7, x7, x15, lsl #60
  adr z14.d, [z18.d, z15.d, lsl #2]
  add x7, x7, x11, lsl #2
  add x9, x9, x20
  add x11, x12, x23
  mla z22.d, p0/m, z11.d, z21.d
  add x7, x7, x23
  and x12, x9, x10
  add v3.2d, v3.2d, v1.2d
  sub x12, x12, x17
  ldr x13, [x2, #27224]
  add x5, x12, x5, asr #57
  sqrdmlah z17.d, z12.d, z16.d
  and x12, x11, x10
  sub x12, x12, x17
  ldr q11, [x2, #16320]
  ldr x20, [x3, #1128]
  add x9, x12, x9, asr #58
  ldr x12, [x3, #1120]
  shl v15.2d, v19.2d, #3
  and x22, x7, x10
  sub x22, x22, x17
  adr z8.d, [z8.d, z24.d, lsl #2]
  add x11, x22, x11, asr #58
  ldr x22, [x3, #1072]
  lsl x25, x13, #4
  sqrdmlah z13.d, z12.d, z20.d
  madd x8, x13, x24, x8
  smulh x24, x25, x24
  add v14.2d, v14.2d, v1.2d
  add x20, x20, x24
  madd x12, x13, x16, x12
  sqrdmlah z23.d, z12.d, z21.d
  smulh x24, x25, x16
  add x22, x22, x24
  ldr x24, [x3, #1064]
  and v12.16b, v3.16b, v6.16b
  madd x13, x13, x6, x24
  smulh x24, x25, x6
  mla z0.d, p0/m, z19.d, z20.d
  ldr x25, [x3, #1056]
  add x24, x25, x24
  ldr x25, [x2, #21784]
  shl v16.2d, v11.2d, #3
  lsl x17, x25, #4
  madd x8, x25, x16, x8
  add v8.2d, v8.2d, v1.2d
  smulh x16, x17, x16
  add x16, x20, x16
  madd x12, x25, x6, x12
  mla z10.d, p0/m, z19.d, z21.d
  smulh x20, x17, x6
  add x20, x22, x20
  and v18.16b, v14.16b, v6.16b
  madd x13, x25, x19, x13
  ldr x22, [x2, #16344]
  smulh x17, x17, x19
  sqrdmlah z17.d, z15.d, z20.d
  add x17, x24, x17
  lsl x24, x22, #4
  sub v12.2d, v12.2d, v1.2d
  madd x8, x22, x6, x8
  smulh x6, x24, x6
  add x6, x16, x6
  sqrdmlah z13.d, z15.d, z21.d
  madd x12, x22, x19, x12
  smulh x16, x24, x19
  and v20.16b, v8.16b, v6.16b
  add x16, x20, x16
  madd x13, x22, x21, x13
  mla z22.d, p0/m, z19.d, z2.d
  smulh x19, x24, x21
  add x17, x17, x19
  sub x8, x8, x6, lsl #60
  sub v18.2d, v18.2d, v1.2d
  add x8, x8, x15, lsl #2
  sub x12, x12, x16, lsl #60
  sqrdmlah z23.d, z15.d, z2.d
  add x6, x12, x6, lsl #2
  sub x12, x13, x17, lsl #60
  add x12, x12, x16, lsl #2
  ssra v12.2d, v4.2d, #57
  mov x13, #0x200000000000000
  sub x4, x14, x4, lsl #60
  mla z0.d, p0/m, z11.d, z21.d
  add x4, x4, x17, lsl #2
  add x8, x8, x23
  add x6, x6, x23
  ldr q4, [x3, #304]
  add x12, x12, x23
  add x4, x4, x23
  sub v15.2d, v20.2d, v1.2d
  and x14, x8, x10
  sub x14, x14, x13
  add x7, x14, x7, asr #58
  ldr q19, [x3, #288]
  and x14, x6, x10
  sub x14, x14, x13
  sqrdmlah z17.d, z16.d, z21.d
  ldr x15, [x3, #1088]
  add x8, x14, x8, asr #58
  shl v9.2d, v9.2d, #60
  and x14, x12, x10
  sub x14, x14, x13
  ldr x16, [x3, #1472]
  ssra v18.2d, v3.2d, #58
  add x6, x14, x6, asr #58
  and x14, x4, x10
  mla z10.d, p0/m, z11.d, z2.d
  sub x14, x14, x13
  add x12, x14, x12, asr #58
  and x10, x15, x10
  sqrdmlah z13.d, z16.d, z2.d
  sub x10, x10, x13
  add x4, x10, x4, asr #58
  ssra v15.2d, v14.2d, #58
  str x5, [x16, #8]
  ldr x5, [x3, #1080]
  str x9, [x16, #5448]
  mla z22.d, p0/m, z11.d, z4.d
  str x11, [x16, #10888]
  str x7, [x16, #16328]
  sub v2.2d, v19.2d, v9.2d
  str x8, [x16, #21768]
  str x6, [x16, #27208]
  str x12, [x16, #32648]
  sqrdmlah z23.d, z16.d, z4.d
  add x27, x16, #0x8, lsl #12
  str x4, [x27, #5320]
  add x27, x16, #0x8, lsl #12
  str x5, [x27, #10760]
  shl v3.2d, v17.2d, #60
  shl v4.2d, v13.2d, #60
  sub v0.2d, v0.2d, v3.2d
  shl v3.2d, v23.2d, #60
  adr z2.d, [z2.d, z23.d, lsl #2]
  sub v4.2d, v10.2d, v4.2d
  adr z0.d, [z0.d, z26.d, lsl #2]
  sub v3.2d, v22.2d, v3.2d
  add v2.2d, v2.2d, v1.2d
  adr z4.d, [z4.d, z17.d, lsl #2]
  add v0.2d, v0.2d, v1.2d
  and v7.16b, v7.16b, v6.16b
  adr z3.d, [z3.d, z13.d, lsl #2]
  and v9.16b, v2.16b, v6.16b
  add v4.2d, v4.2d, v1.2d
  and v10.16b, v0.16b, v6.16b
  sub v7.2d, v7.2d, v1.2d
  add v3.2d, v3.2d, v1.2d
  sub v9.2d, v9.2d, v1.2d
  and v11.16b, v4.16b, v6.16b
  sub v10.2d, v10.2d, v1.2d
  ssra v7.2d, v2.2d, #58
  and v2.16b, v3.16b, v6.16b
  ssra v9.2d, v3.2d, #58
  sub v3.2d, v11.2d, v1.2d
  ssra v10.2d, v8.2d, #58
  sub v1.2d, v2.2d, v1.2d
  ssra v3.2d, v0.2d, #58
  ssra v1.2d, v4.2d, #58
  str q12, [x0]
  str q18, [x0, #5440]
  str q15, [x0, #10880]
  str q10, [x0, #16320]
  str q3, [x0, #21760]
  str q1, [x0, #27200]
  str q9, [x0, #32640]
  str q7, [x0, #38080]
  str q5, [x0, #43520]
  ret
  udf #0
Lgo_reduce_local:
  adds x7, x7, x13
  adcs x8, x8, x14
  adcs x9, x9, x15
  adcs x10, x10, x14
  adcs x11, x11, x15
  adc x23, xzr, xzr
  lsl x19, x13, #32
  extr x20, x14, x13, #32
  extr x21, x15, x14, #32
  extr x22, xzr, x15, #32
  subs x7, x7, x19
  sbcs x19, x19, x20
  sbcs x20, x20, x21
  sbcs x21, x21, x22
  sbcs x22, x22, xzr
  orr x14, xzr, #0x1
  adds x20, x20, x13
  adcs x21, x21, x14
  adcs x22, x22, xzr
  adds x8, x8, x19
  adcs x9, x9, x20
  adcs x10, x10, x21
  adcs x11, x11, x22
  adcs x12, x12, x23
  adc x24, xzr, xzr
  adds x4, x4, x10
  adcs x5, x5, x11
  adcs x6, x6, x12
  adcs x7, x7, x11
  adcs x8, x8, x12
  adc x23, x24, xzr
  lsl x19, x10, #32
  extr x20, x11, x10, #32
  extr x21, x12, x11, #32
  extr x22, x24, x12, #32
  subs x4, x4, x19
  sbcs x19, x19, x20
  sbcs x20, x20, x21
  sbcs x21, x21, x22
  sbcs x22, x22, xzr
  adds x20, x20, x10
  adcs x21, x21, x24
  adcs x22, x22, xzr
  adds x5, x5, x19
  adcs x6, x6, x20
  adcs x7, x7, x21
  adcs x8, x8, x22
  adcs x9, x9, x23
  ngc x19, xzr
  lsr x20, x19, #32
  lsl x21, x19, #32
  lsl x22, x19, #1
  adds x4, x4, x20
  adcs x5, x5, x21
  adcs x6, x6, x22
  adcs x7, x7, x19
  adcs x8, x8, x19
  adcs x9, x9, x19
  stp x4, x5, [x0]
  stp x6, x7, [x0, #16]
  stp x8, x9, [x0, #32]
  ret
  udf #0
  udf #0
Lgo_mul_local:
  ldp x19, x20, [x1]
  ldp x21, x22, [x1, #16]
  ldp x23, x24, [x1, #32]
  ldr x16, [x2]
  umulh x10, x24, x16
  mul x4, x19, x16
  mul x5, x20, x16
  mul x6, x21, x16
  mul x7, x22, x16
  mul x8, x23, x16
  mul x9, x24, x16
  umulh x25, x19, x16
  adds x5, x5, x25
  umulh x26, x20, x16
  adcs x6, x6, x26
  umulh x25, x21, x16
  adcs x7, x7, x25
  umulh x26, x22, x16
  adcs x8, x8, x26
  umulh x25, x23, x16
  adcs x9, x9, x25
  adc x10, x10, xzr
  b Lgo_rows_local
  udf #0
Lgo_muladd_local:
  ldp x19, x20, [x1]
  ldp x21, x22, [x1, #16]
  ldp x23, x24, [x1, #32]
  ldr x16, [x2]
  umulh x10, x24, x16
  mul x25, x19, x16
  adds x4, x4, x25
  mul x26, x20, x16
  adcs x5, x5, x26
  mul x25, x21, x16
  adcs x6, x6, x25
  mul x26, x22, x16
  adcs x7, x7, x26
  mul x25, x23, x16
  adcs x8, x8, x25
  mul x26, x24, x16
  adcs x9, x9, x26
  adc x10, x10, xzr
  umulh x25, x19, x16
  adds x5, x5, x25
  umulh x26, x20, x16
  adcs x6, x6, x26
  umulh x25, x21, x16
  adcs x7, x7, x25
  umulh x26, x22, x16
  adcs x8, x8, x26
  umulh x25, x23, x16
  adcs x9, x9, x25
  adc x10, x10, xzr
  b Lgo_rows_local
  udf #0
  udf #0
Lgo_rows_local:
  ldr x17, [x2, #8]
  umulh x11, x24, x17
  mul x25, x19, x17
  adds x5, x5, x25
  mul x26, x20, x17
  adcs x6, x6, x26
  mul x25, x21, x17
  adcs x7, x7, x25
  mul x26, x22, x17
  adcs x8, x8, x26
  mul x25, x23, x17
  adcs x9, x9, x25
  mul x26, x24, x17
  adcs x10, x10, x26
  adc x11, x11, xzr
  umulh x25, x19, x17
  adds x6, x6, x25
  umulh x26, x20, x17
  adcs x7, x7, x26
  umulh x25, x21, x17
  adcs x8, x8, x25
  umulh x26, x22, x17
  adcs x9, x9, x26
  umulh x25, x23, x17
  adcs x10, x10, x25
  adc x11, x11, xzr
  ldp x16, x17, [x2, #16]
  umulh x12, x24, x16
  mul x25, x19, x16
  adds x6, x6, x25
  mul x26, x20, x16
  adcs x7, x7, x26
  mul x25, x21, x16
  adcs x8, x8, x25
  mul x26, x22, x16
  adcs x9, x9, x26
  mul x25, x23, x16
  adcs x10, x10, x25
  mul x26, x24, x16
  adcs x11, x11, x26
  adc x12, x12, xzr
  umulh x25, x19, x16
  adds x7, x7, x25
  umulh x26, x20, x16
  adcs x8, x8, x26
  umulh x25, x21, x16
  adcs x9, x9, x25
  umulh x26, x22, x16
  adcs x10, x10, x26
  umulh x25, x23, x16
  adcs x11, x11, x25
  adc x12, x12, xzr
  umulh x13, x24, x17
  mul x25, x19, x17
  adds x7, x7, x25
  mul x26, x20, x17
  adcs x8, x8, x26
  mul x25, x21, x17
  adcs x9, x9, x25
  mul x26, x22, x17
  adcs x10, x10, x26
  mul x25, x23, x17
  adcs x11, x11, x25
  mul x26, x24, x17
  adcs x12, x12, x26
  adc x13, x13, xzr
  umulh x25, x19, x17
  adds x8, x8, x25
  umulh x26, x20, x17
  adcs x9, x9, x26
  umulh x25, x21, x17
  adcs x10, x10, x25
  umulh x26, x22, x17
  adcs x11, x11, x26
  umulh x25, x23, x17
  adcs x12, x12, x25
  adc x13, x13, xzr
  ldp x16, x17, [x2, #32]
  umulh x14, x24, x16
  mul x25, x19, x16
  adds x8, x8, x25
  mul x26, x20, x16
  adcs x9, x9, x26
  mul x25, x21, x16
  adcs x10, x10, x25
  mul x26, x22, x16
  adcs x11, x11, x26
  mul x25, x23, x16
  adcs x12, x12, x25
  mul x26, x24, x16
  adcs x13, x13, x26
  adc x14, x14, xzr
  umulh x25, x19, x16
  adds x9, x9, x25
  umulh x26, x20, x16
  adcs x10, x10, x26
  umulh x25, x21, x16
  adcs x11, x11, x25
  umulh x26, x22, x16
  adcs x12, x12, x26
  umulh x25, x23, x16
  adcs x13, x13, x25
  adc x14, x14, xzr
  umulh x15, x24, x17
  mul x25, x19, x17
  adds x9, x9, x25
  mul x26, x20, x17
  adcs x10, x10, x26
  mul x25, x21, x17
  adcs x11, x11, x25
  mul x26, x22, x17
  adcs x12, x12, x26
  mul x25, x23, x17
  adcs x13, x13, x25
  mul x26, x24, x17
  adcs x14, x14, x26
  adc x15, x15, xzr
  umulh x25, x19, x17
  adds x10, x10, x25
  umulh x26, x20, x17
  adcs x11, x11, x26
  umulh x25, x21, x17
  adcs x12, x12, x25
  umulh x26, x22, x17
  adcs x13, x13, x26
  umulh x25, x23, x17
  adcs x14, x14, x25
  adc x15, x15, xzr
  b Lgo_reduce_local
  udf #0
  udf #0
  udf #0
Lgo_sqr_local:
  ldp x19, x20, [x1]
  ldp x21, x22, [x1, #16]
  ldp x23, x24, [x1, #32]
  umulh x10, x24, x19
  mul x5, x20, x19
  mul x6, x21, x19
  mul x7, x22, x19
  mul x8, x23, x19
  mul x9, x24, x19
  umulh x26, x20, x19
  adds x6, x6, x26
  umulh x25, x21, x19
  adcs x7, x7, x25
  umulh x26, x22, x19
  adcs x8, x8, x26
  umulh x25, x23, x19
  adcs x9, x9, x25
  adc x10, x10, xzr
  umulh x11, x24, x20
  mul x25, x21, x20
  adds x7, x7, x25
  mul x26, x22, x20
  adcs x8, x8, x26
  mul x25, x23, x20
  adcs x9, x9, x25
  mul x26, x24, x20
  adcs x10, x10, x26
  adc x11, x11, xzr
  umulh x25, x21, x20
  adds x8, x8, x25
  umulh x26, x22, x20
  adcs x9, x9, x26
  umulh x25, x23, x20
  adcs x10, x10, x25
  adc x11, x11, xzr
  umulh x12, x24, x21
  mul x26, x22, x21
  adds x9, x9, x26
  mul x25, x23, x21
  adcs x10, x10, x25
  mul x26, x24, x21
  adcs x11, x11, x26
  adc x12, x12, xzr
  umulh x26, x22, x21
  adds x10, x10, x26
  umulh x25, x23, x21
  adcs x11, x11, x25
  adc x12, x12, xzr
  umulh x13, x24, x22
  mul x25, x23, x22
  adds x11, x11, x25
  mul x26, x24, x22
  adcs x12, x12, x26
  adc x13, x13, xzr
  umulh x25, x23, x22
  adds x12, x12, x25
  adc x13, x13, xzr
  umulh x14, x24, x23
  mul x26, x24, x23
  adds x13, x13, x26
  adc x14, x14, xzr
  lsr x15, x14, #63
  extr x14, x14, x13, #63
  extr x13, x13, x12, #63
  extr x12, x12, x11, #63
  extr x11, x11, x10, #63
  extr x10, x10, x9, #63
  extr x9, x9, x8, #63
  extr x8, x8, x7, #63
  extr x7, x7, x6, #63
  extr x6, x6, x5, #63
  lsl x5, x5, #1
  mul x4, x19, x19
  umulh x26, x19, x19
  adds x5, x5, x26
  mul x25, x20, x20
  adcs x6, x6, x25
  umulh x26, x20, x20
  adcs x7, x7, x26
  mul x25, x21, x21
  adcs x8, x8, x25
  umulh x26, x21, x21
  adcs x9, x9, x26
  mul x25, x22, x22
  adcs x10, x10, x25
  umulh x26, x22, x22
  adcs x11, x11, x26
  mul x25, x23, x23
  adcs x12, x12, x25
  umulh x26, x23, x23
  adcs x13, x13, x26
  mul x25, x24, x24
  adcs x14, x14, x25
  umulh x26, x24, x24
  adcs x15, x15, x26
  b Lgo_reduce_local
Lgo_add_local:
  adds x4, x4, x10
  adcs x5, x5, x11
  adcs x6, x6, x12
  adcs x7, x7, x13
  adcs x8, x8, x14
  adcs x9, x9, x15
  adc x25, xzr, xzr
  mov x19, #0xffffffff
  mov x20, #0xffffffff00000000
  mov x21, #0xfffffffffffffffe
  mov x22, #0xffffffffffffffff
  subs x4, x4, x19
  sbcs x5, x5, x20
  sbcs x6, x6, x21
  sbcs x7, x7, x22
  sbcs x8, x8, x22
  sbcs x9, x9, x22
  sbcs xzr, x25, xzr
  ngc x19, xzr
  lsr x20, x19, #32
  lsl x21, x19, #32
  lsl x22, x19, #1
  adds x4, x4, x20
  adcs x5, x5, x21
  adcs x6, x6, x22
  adcs x7, x7, x19
  adcs x8, x8, x19
  adcs x9, x9, x19
  ret
  udf #0
  udf #0
  udf #0
Lgo_sub_local:
  subs x4, x4, x10
  sbcs x5, x5, x11
  sbcs x6, x6, x12
  sbcs x7, x7, x13
  sbcs x8, x8, x14
  sbcs x9, x9, x15
  ngc x19, xzr
  lsr x20, x19, #32
  lsl x21, x19, #32
  lsl x22, x19, #1
  adds x4, x4, x20
  adcs x5, x5, x21
  adcs x6, x6, x22
  adcs x7, x7, x19
  adcs x8, x8, x19
  adcs x9, x9, x19
  ret
  udf #0
  udf #0
  udf #0
Lgo_products384:
  str x30, [sp, #-16]!
  stur x29, [sp, #-8]
  sub x29, sp, #0x8
  ldp x3, x0, [sp, #24]
  ldp x1, x2, [sp, #40]
  ldp x5, x6, [sp, #56]
  add x4, x3, #0x600
  add x0, x4, x0, lsl #3
  add x1, x4, x1, lsl #3
  add x2, x4, x2, lsl #3
  cmp x6, #0x1
  b.ne Lgo_products384_1
  mov x27, #0x1b00
  add x4, x3, x27
  mov x27, #0xaa00
  add x8, x2, x27
Lgo_products384_0:
  ldr x9, [x2]
  stp x9, x9, [x4]
  stp x9, x9, [x4, #16]
  mov x27, #0x1540
  add x2, x2, x27
  mov x27, #0x1540
  add x4, x4, x27
  cmp x2, x8
  b.ne Lgo_products384_0
  mov x27, #0x1b00
  add x2, x3, x27
  orr x6, xzr, #0x4
Lgo_products384_1:
  add x7, x2, x6, lsl #3
  add x27, x3, #0x5a0
  stp x2, x7, [x27]
Lgo_products384_2:
  cmp x5, #0x4
  b.lt Lgo_products384_3
  add x4, x0, #0x10
  str x5, [x3, #1456]
  str x4, [x3, #1472]
  bl Lgo_four384_local
  add x27, x3, #0x5a0
  ldp x6, x7, [x27]
  ldr x5, [x3, #1456]
  add x0, x0, #0x20
  add x1, x1, #0x20
  add x2, x2, #0x20
  cmp x2, x7
  csel x2, x6, x2, eq
  subs x5, x5, #0x4
  b.gt Lgo_products384_2
  ldur x29, [sp, #-8]
  ldr x30, [sp], #16
  ret
Lgo_products384_3:
  add x4, x0, #0x10
  subs x5, x5, #0x2
  b.gt Lgo_products384_4
  mov x27, #0x1b20
  add x4, x3, x27
  b.eq Lgo_products384_4
  mov x6, x0
  mov x0, x4
  mov x4, x6
  sub x1, x1, #0x10
  sub x2, x2, #0x10
Lgo_products384_4:
  str x5, [x3, #1456]
  str x4, [x3, #1472]
  bl Lgo_three384_local
  add x27, x3, #0x5a0
  ldp x6, x7, [x27]
  ldr x5, [x3, #1456]
  add x0, x0, #0x18
  add x1, x1, #0x18
  add x2, x2, #0x18
  cmp x2, x7
  csel x2, x6, x2, eq
  subs x5, x5, #0x1
  b.gt Lgo_products384_3
  ldur x29, [sp, #-8]
  ldr x30, [sp], #16
  ret
  udf #0
  udf #0
  udf #0
Lgo_double384:
  str x30, [sp, #-16]!
  stur x29, [sp, #-8]
  sub x29, sp, #0x8
  ldp x3, x4, [sp, #24]
  ldr x7, [sp, #40]
  add x4, x3, x4, lsl #3
  add x4, x4, #0x600
  str x4, [x3, #1440]
Lgo_double384_0:
  str x7, [x3, #1464]
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  ldr x6, [x3, #1456]
  add x7, x3, #0x0
  add x0, x4, #0x40
  add x1, x4, #0x0
  add x2, x4, #0x60
  add x8, x0, #0x10
  str x8, [x3, #1472]
  mov x27, #0xaa00
  add x8, x4, x27
Lgo_double384_1:
  ldp x9, x10, [x4, #48]
  ldr x11, [x4, #32]
  sub x12, x10, x11
  sub x13, x12, x9
  stp x13, x9, [x4]
  stp x12, x13, [x4, #16]
  stp x11, x9, [x4, #96]
  stp x12, x13, [x4, #112]
  mov x27, #0x1540
  add x4, x4, x27
  cmp x4, x8
  b.ne Lgo_double384_1
  bl Lgo_four384_local
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  ldr x6, [x3, #1456]
  add x7, x3, #0x0
  add x0, x4, #0x20
  add x1, x4, #0x0
  add x2, x4, #0x60
  add x8, x0, #0x10
  str x8, [x3, #1472]
  mov x27, #0xaa00
  add x8, x4, x27
Lgo_double384_2:
  ldp x9, x10, [x4, #64]
  ldp x11, x12, [x4, #80]
  sub x13, x9, x11
  stp x9, x13, [x4]
  stp x13, x13, [x4, #16]
  ldr x14, [x4, #40]
  stp x12, x14, [x4, #96]
  stp x13, x10, [x4, #112]
  mov x27, #0x1540
  add x4, x4, x27
  cmp x4, x8
  b.ne Lgo_double384_2
  bl Lgo_four384_local
  ldr x7, [x3, #1464]
  sub x7, x7, #0x1
  cbnz x7, Lgo_double384_0
  ldur x29, [sp, #-8]
  ldr x30, [sp], #16
  ret
  udf #0
Lgo_steps384:
  str x30, [sp, #-16]!
  stur x29, [sp, #-8]
  sub x29, sp, #0x8
  ldp x3, x4, [sp, #24]
  ldp x5, x6, [sp, #40]
  ldr x7, [sp, #56]
  add x5, x5, x7
  add x6, x6, x7
  add x8, x3, #0x600
  add x4, x8, x4, lsl #3
  add x5, x8, x5, lsl #3
  add x6, x8, x6, lsl #3
Lgo_steps384_0:
  sub x5, x5, #0x8
  sub x6, x6, #0x8
  add x27, x3, #0x5a0
  stp x4, x5, [x27]
  add x27, x3, #0x5b0
  stp x6, x7, [x27]
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  ldr x6, [x3, #1456]
  add x7, x3, #0x0
  add x0, x4, #0x0
  add x1, x4, #0x90
  add x2, x4, #0xa8
  add x8, x0, #0x10
  str x8, [x3, #1472]
  mov x27, #0xaa00
  add x8, x4, x27
Lgo_steps384_1:
  ldp x9, x10, [x4, #96]
  add x11, x10, x9, lsl #1
  sub x12, x10, x9
  stp x11, x12, [x4, #144]
  ldr x13, [x6]
  str x13, [x4, #160]
  ldr x14, [x4, #136]
  ldr x15, [x4, #120]
  stp x14, x15, [x4, #168]
  ldr x16, [x4, #80]
  str x16, [x4, #184]
  stp xzr, xzr, [x7]
  neg x17, x15
  str x17, [x7, #16]
  mov x27, #0x1540
  add x4, x4, x27
  mov x27, #0x1540
  add x6, x6, x27
  add x7, x7, #0x20
  cmp x4, x8
  b.ne Lgo_steps384_1
  bl Lgo_three384_local
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  ldr x6, [x3, #1456]
  add x7, x3, #0x0
  add x0, x4, #0x18
  add x1, x4, #0x90
  add x2, x4, #0xa8
  add x8, x0, #0x10
  str x8, [x3, #1472]
  mov x27, #0xaa00
  add x8, x4, x27
Lgo_steps384_2:
  ldp x9, x10, [x4]
  ldp x11, x12, [x4, #128]
  add x13, xzr, x10, lsl #1
  ldur x14, [x5, #-8]
  stp x13, x14, [x4, #144]
  ldr x15, [x4, #16]
  str x15, [x4, #160]
  stp x12, x11, [x4, #168]
  str x15, [x4, #184]
  stp xzr, xzr, [x7]
  neg x16, x9, lsl #2
  str x16, [x7, #16]
  mov x27, #0x1540
  add x4, x4, x27
  mov x27, #0x1540
  add x5, x5, x27
  add x7, x7, #0x20
  cmp x4, x8
  b.ne Lgo_steps384_2
  bl Lgo_three384_local
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  ldr x6, [x3, #1456]
  add x7, x3, #0x0
  add x0, x4, #0x30
  add x1, x4, #0x90
  add x2, x4, #0xa8
  add x8, x0, #0x10
  str x8, [x3, #1472]
  mov x27, #0xaa00
  add x8, x4, x27
Lgo_steps384_3:
  ldp x9, x10, [x4, #16]
  ldr x11, [x4, #80]
  stp x9, x11, [x4, #144]
  ldr x12, [x4, #40]
  str x12, [x4, #160]
  stp x12, x12, [x4, #168]
  str x12, [x4, #184]
  add x13, xzr, x10, lsl #1
  stp x13, xzr, [x7]
  str xzr, [x7, #16]
  mov x27, #0x1540
  add x4, x4, x27
  add x7, x7, #0x20
  cmp x4, x8
  b.ne Lgo_steps384_3
  bl Lgo_three384_local
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  ldr x6, [x3, #1456]
  add x7, x3, #0x0
  add x0, x4, #0x48
  add x1, x4, #0x90
  add x2, x4, #0xa8
  add x8, x0, #0x10
  str x8, [x3, #1472]
  mov x27, #0xaa00
  add x8, x4, x27
Lgo_steps384_4:
  ldp x9, x10, [x4, #48]
  stp x9, x10, [x4, #144]
  ldr x11, [x4, #24]
  add x12, x9, x11, lsl #1
  str x12, [x4, #160]
  ldr x13, [x4, #8]
  ldr x14, [x4, #64]
  stp x13, x14, [x4, #168]
  ldr x15, [x4, #120]
  str x15, [x4, #184]
  stp xzr, xzr, [x7]
  str xzr, [x7, #16]
  mov x27, #0x1540
  add x4, x4, x27
  add x7, x7, #0x20
  cmp x4, x8
  b.ne Lgo_steps384_4
  bl Lgo_three384_local
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  ldr x6, [x3, #1456]
  add x7, x3, #0x0
  add x0, x4, #0x60
  add x1, x4, #0x90
  add x2, x4, #0xa8
  add x8, x0, #0x10
  str x8, [x3, #1472]
  mov x27, #0xaa00
  add x8, x4, x27
Lgo_steps384_5:
  ldp x9, x10, [x4, #64]
  ldr x11, [x4, #104]
  ldr x12, [x4, #32]
  stp x11, x12, [x4, #144]
  ldr x13, [x4, #88]
  add x14, xzr, x13, lsl #1
  add x15, x14, x9
  str x15, [x4, #160]
  stp x9, x9, [x4, #168]
  ldr x16, [x4, #48]
  str x16, [x4, #184]
  add x17, xzr, x10, lsl #2
  stp x17, xzr, [x7]
  str xzr, [x7, #16]
  mov x27, #0x1540
  add x4, x4, x27
  add x7, x7, #0x20
  cmp x4, x8
  b.ne Lgo_steps384_5
  bl Lgo_three384_local
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  ldr x6, [x3, #1456]
  add x7, x3, #0x0
  add x0, x4, #0x78
  add x1, x4, #0x90
  add x2, x4, #0xa8
  add x8, x0, #0x10
  str x8, [x3, #1472]
  mov x27, #0xaa00
  add x8, x4, x27
Lgo_steps384_6:
  ldp x9, x10, [x4, #96]
  sub x11, x10, x9
  ldr x12, [x6]
  neg x13, x12
  ldr x14, [x4, #128]
  stp x13, x14, [x4, #144]
  str x11, [x4, #160]
  ldr x15, [x4, #80]
  ldr x16, [x4, #64]
  stp x15, x16, [x4, #168]
  str x11, [x4, #184]
  ldr x17, [x4, #112]
  add x19, xzr, x17, lsl #1
  stp x19, xzr, [x7]
  str xzr, [x7, #16]
  mov x27, #0x1540
  add x4, x4, x27
  mov x27, #0x1540
  add x6, x6, x27
  add x7, x7, #0x20
  cmp x4, x8
  b.ne Lgo_steps384_6
  bl Lgo_three384_local
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  add x27, x3, #0x5b0
  ldp x6, x7, [x27]
  sub x7, x7, #0x1
  cbnz x7, Lgo_steps384_0
  str xzr, [x3]
  str xzr, [x3, #32]
  str xzr, [x3, #64]
  str xzr, [x3, #96]
  str xzr, [x3, #128]
  str xzr, [x3, #160]
  str xzr, [x3, #192]
  str xzr, [x3, #224]
  ldur x29, [sp, #-8]
  ldr x30, [sp], #16
  ret
Lgo_sum384:
  ldp x3, x0, [sp, #8]
  ldp x1, x2, [sp, #24]
  ldp x5, x6, [sp, #40]
  add x3, x3, #0x600
  add x0, x3, x0, lsl #3
  add x1, x3, x1, lsl #3
  add x2, x3, x2, lsl #3
Lgo_sum384_0:
  ldr q0, [x1]
  ldr q1, [x2]
  ldr q2, [x1, #5440]
  ldr q3, [x2, #5440]
  ldr q4, [x1, #10880]
  ldr q5, [x2, #10880]
  dup v6.2d, x6
  ldr q7, [x1, #16320]
  sub v0.2d, v0.2d, v6.2d
  eor v1.16b, v1.16b, v6.16b
  ldr q8, [x2, #16320]
  sub v2.2d, v2.2d, v6.2d
  eor v3.16b, v3.16b, v6.16b
  ldr q9, [x1, #21760]
  sub v4.2d, v4.2d, v6.2d
  ldr q10, [x2, #21760]
  eor v5.16b, v5.16b, v6.16b
  ldr q11, [x1, #27200]
  add v0.2d, v0.2d, v1.2d
  sub v1.2d, v7.2d, v6.2d
  ldr q7, [x2, #27200]
  add v2.2d, v2.2d, v3.2d
  ldr q3, [x1, #32640]
  eor v8.16b, v8.16b, v6.16b
  ldr q12, [x2, #32640]
  add v4.2d, v4.2d, v5.2d
  sub v5.2d, v9.2d, v6.2d
  ldr q9, [x1, #38080]
  eor v10.16b, v10.16b, v6.16b
  sub v11.2d, v11.2d, v6.2d
  ldr q13, [x2, #38080]
  add v1.2d, v1.2d, v8.2d
  eor v7.16b, v7.16b, v6.16b
  sub v3.2d, v3.2d, v6.2d
  eor v8.16b, v12.16b, v6.16b
  add v5.2d, v5.2d, v10.2d
  sub v9.2d, v9.2d, v6.2d
  add v7.2d, v11.2d, v7.2d
  eor v6.16b, v13.16b, v6.16b
  add v3.2d, v3.2d, v8.2d
  FASTP_ADR x27, Lgo_i128_0000ffffffffffff0000ffffffffffff
  ldr q8, [x27]
  FASTP_ADR x27, Lgo_zeros
  ldr q10, [x27]
  add v6.2d, v9.2d, v6.2d
  and v9.16b, v0.16b, v8.16b
  and v11.16b, v2.16b, v8.16b
  and v12.16b, v4.16b, v8.16b
  and v13.16b, v1.16b, v8.16b
  ssra v10.2d, v6.2d, #48
  and v14.16b, v5.16b, v8.16b
  ssra v9.2d, v6.2d, #48
  ssra v11.2d, v0.2d, #48
  ssra v12.2d, v2.2d, #48
  ssra v13.2d, v4.2d, #48
  shl v0.2d, v10.2d, #32
  ssra v14.2d, v1.2d, #48
  and v1.16b, v7.16b, v8.16b
  and v2.16b, v3.16b, v8.16b
  and v4.16b, v6.16b, v8.16b
  sub v6.2d, v9.2d, v0.2d
  add v0.2d, v10.2d, v0.2d
  ssra v1.2d, v5.2d, #48
  ssra v2.2d, v7.2d, #48
  ssra v4.2d, v3.2d, #48
  add v0.2d, v12.2d, v0.2d
  cmp x5, #0x1
  b.eq Lgo_sum384_1
  str q6, [x0]
  str q11, [x0, #5440]
  str q0, [x0, #10880]
  str q13, [x0, #16320]
  str q14, [x0, #21760]
  str q1, [x0, #27200]
  str q2, [x0, #32640]
  str q4, [x0, #38080]
  add x0, x0, #0x10
  add x1, x1, #0x10
  add x2, x2, #0x10
  sub x5, x5, #0x2
  cbnz x5, Lgo_sum384_0
  ret
Lgo_sum384_1:
  str d6, [x0]
  str d11, [x0, #5440]
  str d0, [x0, #10880]
  str d13, [x0, #16320]
  str d14, [x0, #21760]
  str d1, [x0, #27200]
  str d2, [x0, #32640]
  add x27, x0, #0x8, lsl #12
  str d4, [x27, #5312]
  ret
  udf #0
  udf #0
  udf #0
Lgo_move384:
  ldp x3, x0, [sp, #8]
  ldp x1, x5, [sp, #24]
  ldr x6, [sp, #40]
  add x3, x3, #0x600
  add x0, x3, x0, lsl #3
  add x1, x3, x1, lsl #3
  cbnz x6, Lgo_move384_0
  add x4, x1, #0x0
  ld1r {v0.2d}, [x4]
  mov x27, #0x1540
  add x4, x1, x27
  ld1r {v1.2d}, [x4]
  mov x27, #0x2a80
  add x4, x1, x27
  ld1r {v2.2d}, [x4]
  mov x27, #0x3fc0
  add x4, x1, x27
  ld1r {v3.2d}, [x4]
  mov x27, #0x5500
  add x4, x1, x27
  ld1r {v4.2d}, [x4]
  mov x27, #0x6a40
  add x4, x1, x27
  ld1r {v5.2d}, [x4]
  mov x27, #0x7f80
  add x4, x1, x27
  ld1r {v6.2d}, [x4]
  mov x27, #0x94c0
  add x4, x1, x27
  ld1r {v7.2d}, [x4]
Lgo_move384_0:
  cbz x6, Lgo_move384_1
  ldr q0, [x1]
  ldr q1, [x1, #5440]
  ldr q2, [x1, #10880]
  ldr q3, [x1, #16320]
  ldr q4, [x1, #21760]
  ldr q5, [x1, #27200]
  ldr q6, [x1, #32640]
  ldr q7, [x1, #38080]
Lgo_move384_1:
  cmp x5, #0x1
  b.eq Lgo_move384_2
  str q0, [x0]
  str q1, [x0, #5440]
  str q2, [x0, #10880]
  str q3, [x0, #16320]
  str q4, [x0, #21760]
  str q5, [x0, #27200]
  str q6, [x0, #32640]
  str q7, [x0, #38080]
  add x0, x0, #0x10
  add x1, x1, #0x10
  add x2, x2, #0x10
  sub x5, x5, #0x2
  cbnz x5, Lgo_move384_0
  ret
Lgo_move384_2:
  str d0, [x0]
  str d1, [x0, #5440]
  str d2, [x0, #10880]
  str d3, [x0, #16320]
  str d4, [x0, #21760]
  str d5, [x0, #27200]
  str d6, [x0, #32640]
  add x27, x0, #0x8, lsl #12
  str d7, [x27, #5312]
  ret
  udf #0
  udf #0
  udf #0
Lgo_scan384:
  ldp x0, x1, [sp, #8]
  ldp x2, x3, [sp, #24]
  ldr x4, [sp, #48]
  ldr x5, [sp, #72]
  add x0, x0, #0x600
  add x0, x0, x1, lsl #3
  add x3, x2, x3, lsl #3
  ld1 {v19.4h}, [x4]
  ushr v20.4h, v19.4h, #1
  FASTP_ADR x27, Lgo_i128_07060504030201000706050403020100
  ldr q21, [x27]
  FASTP_ADR x27, Lgo_i128_02020202020202020000000000000000
  ldr q24, [x27]
  FASTP_ADR x27, Lgo_i128_06060606060606060404040404040404
  ldr q25, [x27]
  movi v28.16b, #0x1
  tbl v24.16b, {v20.16b}, v24.16b
  shl v26.16b, v24.16b, #6
  ushr v26.16b, v26.16b, #3
  orr v26.16b, v26.16b, v21.16b
  ushr v24.16b, v24.16b, #2
  tbl v25.16b, {v20.16b}, v25.16b
  shl v27.16b, v25.16b, #6
  ushr v27.16b, v27.16b, #3
  orr v27.16b, v27.16b, v21.16b
  ushr v25.16b, v25.16b, #2
  movi v0.16b, #0x0
  movi v1.16b, #0x0
  movi v2.16b, #0x0
  movi v3.16b, #0x0
  movi v4.16b, #0x0
  movi v5.16b, #0x0
  movi v6.16b, #0x0
  movi v7.16b, #0x0
  movi v8.16b, #0x0
  movi v9.16b, #0x0
  movi v10.16b, #0x0
  movi v11.16b, #0x0
  movi v12.16b, #0x0
  movi v13.16b, #0x0
  movi v14.16b, #0x0
  movi v15.16b, #0x0
Lgo_scan384_0:
  cmtst v30.16b, v24.16b, v24.16b
  orr v30.16b, v30.16b, v26.16b
  sub v24.16b, v24.16b, v28.16b
  cmtst v31.16b, v25.16b, v25.16b
  orr v31.16b, v31.16b, v27.16b
  sub v25.16b, v25.16b, v28.16b
  ld1 {v20.2d, v21.2d}, [x2], #32
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  orr v0.16b, v0.16b, v22.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v1.16b, v1.16b, v23.16b
  ld1 {v20.2d, v21.2d}, [x2], #32
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  orr v2.16b, v2.16b, v22.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v3.16b, v3.16b, v23.16b
  ld1 {v20.2d, v21.2d}, [x2], #32
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  orr v4.16b, v4.16b, v22.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v5.16b, v5.16b, v23.16b
  ld1 {v20.2d, v21.2d}, [x2], #32
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  orr v6.16b, v6.16b, v22.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v7.16b, v7.16b, v23.16b
  ld1 {v20.2d, v21.2d}, [x2], #32
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  orr v8.16b, v8.16b, v22.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v9.16b, v9.16b, v23.16b
  ld1 {v20.2d, v21.2d}, [x2], #32
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  orr v10.16b, v10.16b, v22.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v11.16b, v11.16b, v23.16b
  ld1 {v20.2d, v21.2d}, [x2], #32
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  orr v12.16b, v12.16b, v22.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v13.16b, v13.16b, v23.16b
  ld1 {v20.2d, v21.2d}, [x2], #32
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  orr v14.16b, v14.16b, v22.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v15.16b, v15.16b, v23.16b
  cmp x2, x3
  b.ne Lgo_scan384_0
  uxtl v19.4s, v19.4h
  uxtl v20.2d, v19.2s
  uxtl2 v21.2d, v19.4s
  dup v22.2d, x5
  cmtst v20.2d, v20.2d, v22.2d
  cmtst v21.2d, v21.2d, v22.2d
  eor v0.16b, v0.16b, v20.16b
  sub v0.2d, v0.2d, v20.2d
  eor v1.16b, v1.16b, v21.16b
  sub v1.2d, v1.2d, v21.2d
  eor v2.16b, v2.16b, v20.16b
  sub v2.2d, v2.2d, v20.2d
  eor v3.16b, v3.16b, v21.16b
  sub v3.2d, v3.2d, v21.2d
  eor v4.16b, v4.16b, v20.16b
  sub v4.2d, v4.2d, v20.2d
  eor v5.16b, v5.16b, v21.16b
  sub v5.2d, v5.2d, v21.2d
  eor v6.16b, v6.16b, v20.16b
  sub v6.2d, v6.2d, v20.2d
  eor v7.16b, v7.16b, v21.16b
  sub v7.2d, v7.2d, v21.2d
  eor v8.16b, v8.16b, v20.16b
  sub v8.2d, v8.2d, v20.2d
  eor v9.16b, v9.16b, v21.16b
  sub v9.2d, v9.2d, v21.2d
  eor v10.16b, v10.16b, v20.16b
  sub v10.2d, v10.2d, v20.2d
  eor v11.16b, v11.16b, v21.16b
  sub v11.2d, v11.2d, v21.2d
  eor v12.16b, v12.16b, v20.16b
  sub v12.2d, v12.2d, v20.2d
  eor v13.16b, v13.16b, v21.16b
  sub v13.2d, v13.2d, v21.2d
  eor v14.16b, v14.16b, v20.16b
  sub v14.2d, v14.2d, v20.2d
  eor v15.16b, v15.16b, v21.16b
  sub v15.2d, v15.2d, v21.2d
  st1 {v0.2d, v1.2d}, [x0]
  mov x27, #0x1540
  add x0, x0, x27
  st1 {v2.2d, v3.2d}, [x0]
  mov x27, #0x1540
  add x0, x0, x27
  st1 {v4.2d, v5.2d}, [x0]
  mov x27, #0x1540
  add x0, x0, x27
  st1 {v6.2d, v7.2d}, [x0]
  mov x27, #0x1540
  add x0, x0, x27
  st1 {v8.2d, v9.2d}, [x0]
  mov x27, #0x1540
  add x0, x0, x27
  st1 {v10.2d, v11.2d}, [x0]
  mov x27, #0x1540
  add x0, x0, x27
  st1 {v12.2d, v13.2d}, [x0]
  mov x27, #0x1540
  add x0, x0, x27
  st1 {v14.2d, v15.2d}, [x0]
  mov x27, #0x1540
  add x0, x0, x27
  ret
Lgo_products521:
  str x30, [sp, #-16]!
  stur x29, [sp, #-8]
  sub x29, sp, #0x8
  ldp x3, x0, [sp, #24]
  ldp x1, x2, [sp, #40]
  ldp x5, x6, [sp, #56]
  add x4, x3, #0x600
  add x0, x4, x0, lsl #3
  add x1, x4, x1, lsl #3
  add x2, x4, x2, lsl #3
  cmp x6, #0x1
  b.ne Lgo_products521_1
  mov x27, #0x1b00
  add x4, x3, x27
  mov x27, #0xbf40
  add x8, x2, x27
Lgo_products521_0:
  ldr x9, [x2]
  stp x9, x9, [x4]
  stp x9, x9, [x4, #16]
  mov x27, #0x1540
  add x2, x2, x27
  mov x27, #0x1540
  add x4, x4, x27
  cmp x2, x8
  b.ne Lgo_products521_0
  mov x27, #0x1b00
  add x2, x3, x27
  orr x6, xzr, #0x3
Lgo_products521_1:
  add x7, x2, x6, lsl #3
  add x27, x3, #0x5a0
  stp x2, x7, [x27]
Lgo_products521_2:
  add x4, x0, #0x10
  subs x5, x5, #0x2
  b.gt Lgo_products521_3
  mov x27, #0x1b20
  add x4, x3, x27
  b.eq Lgo_products521_3
  mov x6, x0
  mov x0, x4
  mov x4, x6
  sub x1, x1, #0x10
  sub x2, x2, #0x10
Lgo_products521_3:
  str x5, [x3, #1456]
  str x4, [x3, #1472]
  bl Lgo_three521_local
  add x27, x3, #0x5a0
  ldp x6, x7, [x27]
  ldr x5, [x3, #1456]
  add x0, x0, #0x18
  add x1, x1, #0x18
  add x2, x2, #0x18
  cmp x2, x7
  csel x2, x6, x2, eq
  subs x5, x5, #0x1
  b.gt Lgo_products521_2
  ldur x29, [sp, #-8]
  ldr x30, [sp], #16
  ret
  udf #0
  udf #0
Lgo_double521:
  str x30, [sp, #-16]!
  stur x29, [sp, #-8]
  sub x29, sp, #0x8
  ldp x3, x4, [sp, #24]
  ldr x7, [sp, #40]
  add x4, x3, x4, lsl #3
  add x4, x4, #0x600
  str x4, [x3, #1440]
Lgo_double521_0:
  str x7, [x3, #1464]
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  ldr x6, [x3, #1456]
  add x7, x3, #0x0
  add x0, x4, #0x40
  add x1, x4, #0x0
  add x2, x4, #0x60
  add x8, x0, #0x10
  str x8, [x3, #1472]
  mov x24, #0x200000000000000
  mov x27, #0xaa00
  add x4, x4, x27
  ldr x9, [x4, #48]
  ldr x10, [x4, #32]
  ldr x11, [x4, #56]
  sub x12, x11, x10
  sub x13, x12, x9
  add x25, x13, x24
  asr x25, x25, #58
  lsl x25, x25, #1
  mov x27, #0xaa00
  sub x4, x4, x27
  mov x27, #0xbf40
  add x8, x4, x27
Lgo_double521_1:
  ldp x9, x10, [x4, #48]
  ldr x11, [x4, #32]
  sub x12, x10, x11
  sub x13, x12, x9
  add x23, x13, x24
  sbfx x22, x13, #0, #58
  add x22, x22, x25
  asr x25, x23, #58
  stp x13, x9, [x4]
  stp x12, x22, [x4, #16]
  stp x11, x9, [x4, #96]
  stp x12, x22, [x4, #112]
  mov x27, #0x1540
  add x4, x4, x27
  cmp x4, x8
  b.ne Lgo_double521_1
  bl Lgo_four521_local
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  ldr x6, [x3, #1456]
  add x7, x3, #0x0
  add x0, x4, #0x20
  add x1, x4, #0x0
  add x2, x4, #0x60
  add x8, x0, #0x10
  str x8, [x3, #1472]
  mov x27, #0xbf40
  add x8, x4, x27
Lgo_double521_2:
  ldp x9, x10, [x4, #64]
  ldp x11, x12, [x4, #80]
  sub x13, x9, x11
  stp x9, x13, [x4]
  stp x13, x13, [x4, #16]
  ldr x14, [x4, #40]
  stp x12, x14, [x4, #96]
  stp x13, x10, [x4, #112]
  mov x27, #0x1540
  add x4, x4, x27
  cmp x4, x8
  b.ne Lgo_double521_2
  bl Lgo_four521_local
  ldr x7, [x3, #1464]
  sub x7, x7, #0x1
  cbnz x7, Lgo_double521_0
  ldur x29, [sp, #-8]
  ldr x30, [sp], #16
  ret
Lgo_steps521:
  str x30, [sp, #-16]!
  stur x29, [sp, #-8]
  sub x29, sp, #0x8
  ldp x3, x4, [sp, #24]
  ldp x5, x6, [sp, #40]
  ldr x7, [sp, #56]
  add x5, x5, x7
  add x6, x6, x7
  add x8, x3, #0x600
  add x4, x8, x4, lsl #3
  add x5, x8, x5, lsl #3
  add x6, x8, x6, lsl #3
Lgo_steps521_0:
  sub x5, x5, #0x8
  sub x6, x6, #0x8
  add x27, x3, #0x5a0
  stp x4, x5, [x27]
  add x27, x3, #0x5b0
  stp x6, x7, [x27]
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  ldr x6, [x3, #1456]
  add x7, x3, #0x0
  add x0, x4, #0x0
  add x1, x4, #0x90
  add x2, x4, #0xa8
  add x8, x0, #0x10
  str x8, [x3, #1472]
  mov x27, #0xbf40
  add x8, x4, x27
Lgo_steps521_1:
  ldp x9, x10, [x4, #96]
  add x11, x10, x9, lsl #1
  sub x12, x10, x9
  stp x11, x12, [x4, #144]
  ldr x13, [x6]
  str x13, [x4, #160]
  ldr x14, [x4, #136]
  ldr x15, [x4, #120]
  stp x14, x15, [x4, #168]
  ldr x16, [x4, #80]
  str x16, [x4, #184]
  stp xzr, xzr, [x7]
  neg x17, x15
  str x17, [x7, #16]
  mov x27, #0x1540
  add x4, x4, x27
  mov x27, #0x1540
  add x6, x6, x27
  add x7, x7, #0x20
  cmp x4, x8
  b.ne Lgo_steps521_1
  bl Lgo_three521_local
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  ldr x6, [x3, #1456]
  add x7, x3, #0x0
  add x0, x4, #0x18
  add x1, x4, #0x90
  add x2, x4, #0xa8
  add x8, x0, #0x10
  str x8, [x3, #1472]
  mov x27, #0xbf40
  add x8, x4, x27
Lgo_steps521_2:
  ldp x9, x10, [x4]
  ldp x11, x12, [x4, #128]
  add x13, xzr, x10, lsl #1
  ldur x14, [x5, #-8]
  stp x13, x14, [x4, #144]
  ldr x15, [x4, #16]
  str x15, [x4, #160]
  stp x12, x11, [x4, #168]
  str x15, [x4, #184]
  stp xzr, xzr, [x7]
  neg x16, x9, lsl #2
  str x16, [x7, #16]
  mov x27, #0x1540
  add x4, x4, x27
  mov x27, #0x1540
  add x5, x5, x27
  add x7, x7, #0x20
  cmp x4, x8
  b.ne Lgo_steps521_2
  bl Lgo_three521_local
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  ldr x6, [x3, #1456]
  add x7, x3, #0x0
  add x0, x4, #0x30
  add x1, x4, #0x90
  add x2, x4, #0xa8
  add x8, x0, #0x10
  str x8, [x3, #1472]
  mov x27, #0xbf40
  add x8, x4, x27
Lgo_steps521_3:
  ldp x9, x10, [x4, #16]
  ldr x11, [x4, #80]
  stp x9, x11, [x4, #144]
  ldr x12, [x4, #40]
  str x12, [x4, #160]
  stp x12, x12, [x4, #168]
  str x12, [x4, #184]
  add x13, xzr, x10, lsl #1
  stp x13, xzr, [x7]
  str xzr, [x7, #16]
  mov x27, #0x1540
  add x4, x4, x27
  add x7, x7, #0x20
  cmp x4, x8
  b.ne Lgo_steps521_3
  bl Lgo_three521_local
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  ldr x6, [x3, #1456]
  add x7, x3, #0x0
  add x0, x4, #0x48
  add x1, x4, #0x90
  add x2, x4, #0xa8
  add x8, x0, #0x10
  str x8, [x3, #1472]
  mov x27, #0xbf40
  add x8, x4, x27
Lgo_steps521_4:
  ldp x9, x10, [x4, #48]
  stp x9, x10, [x4, #144]
  ldr x11, [x4, #24]
  add x12, x9, x11, lsl #1
  str x12, [x4, #160]
  ldr x13, [x4, #8]
  ldr x14, [x4, #64]
  stp x13, x14, [x4, #168]
  ldr x15, [x4, #120]
  str x15, [x4, #184]
  stp xzr, xzr, [x7]
  str xzr, [x7, #16]
  mov x27, #0x1540
  add x4, x4, x27
  add x7, x7, #0x20
  cmp x4, x8
  b.ne Lgo_steps521_4
  bl Lgo_three521_local
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  ldr x6, [x3, #1456]
  add x7, x3, #0x0
  add x0, x4, #0x60
  add x1, x4, #0x90
  add x2, x4, #0xa8
  add x8, x0, #0x10
  str x8, [x3, #1472]
  mov x27, #0xbf40
  add x8, x4, x27
Lgo_steps521_5:
  ldp x9, x10, [x4, #64]
  ldr x11, [x4, #104]
  ldr x12, [x4, #32]
  stp x11, x12, [x4, #144]
  ldr x13, [x4, #88]
  add x14, xzr, x13, lsl #1
  add x15, x14, x9
  str x15, [x4, #160]
  stp x9, x9, [x4, #168]
  ldr x16, [x4, #48]
  str x16, [x4, #184]
  add x17, xzr, x10, lsl #2
  stp x17, xzr, [x7]
  str xzr, [x7, #16]
  mov x27, #0x1540
  add x4, x4, x27
  add x7, x7, #0x20
  cmp x4, x8
  b.ne Lgo_steps521_5
  bl Lgo_three521_local
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  ldr x6, [x3, #1456]
  add x7, x3, #0x0
  add x0, x4, #0x78
  add x1, x4, #0x90
  add x2, x4, #0xa8
  add x8, x0, #0x10
  str x8, [x3, #1472]
  mov x24, #0x200000000000000
  mov x27, #0xaa00
  add x4, x4, x27
  ldr x9, [x4, #96]
  ldr x10, [x4, #104]
  sub x11, x10, x9
  add x25, x11, x24
  asr x25, x25, #58
  lsl x25, x25, #1
  mov x27, #0xaa00
  sub x4, x4, x27
  mov x27, #0xbf40
  add x8, x4, x27
Lgo_steps521_6:
  ldp x9, x10, [x4, #96]
  sub x11, x10, x9
  add x23, x11, x24
  sbfx x22, x11, #0, #58
  add x22, x22, x25
  asr x25, x23, #58
  ldr x12, [x6]
  neg x13, x12
  ldr x14, [x4, #128]
  stp x13, x14, [x4, #144]
  str x22, [x4, #160]
  ldr x15, [x4, #80]
  ldr x16, [x4, #64]
  stp x15, x16, [x4, #168]
  str x22, [x4, #184]
  ldr x17, [x4, #112]
  add x19, xzr, x17, lsl #1
  stp x19, xzr, [x7]
  str xzr, [x7, #16]
  mov x27, #0x1540
  add x4, x4, x27
  mov x27, #0x1540
  add x6, x6, x27
  add x7, x7, #0x20
  cmp x4, x8
  b.ne Lgo_steps521_6
  bl Lgo_three521_local
  add x27, x3, #0x5a0
  ldp x4, x5, [x27]
  add x27, x3, #0x5b0
  ldp x6, x7, [x27]
  sub x7, x7, #0x1
  cbnz x7, Lgo_steps521_0
  str xzr, [x3]
  str xzr, [x3, #32]
  str xzr, [x3, #64]
  str xzr, [x3, #96]
  str xzr, [x3, #128]
  str xzr, [x3, #160]
  str xzr, [x3, #192]
  str xzr, [x3, #224]
  str xzr, [x3, #256]
  ldur x29, [sp, #-8]
  ldr x30, [sp], #16
  ret
Lgo_sum521:
  ldp x3, x0, [sp, #8]
  ldp x1, x2, [sp, #24]
  ldp x5, x6, [sp, #40]
  add x3, x3, #0x600
  add x0, x3, x0, lsl #3
  add x1, x3, x1, lsl #3
  add x2, x3, x2, lsl #3
Lgo_sum521_0:
  ldr q0, [x1]
  ldr q1, [x2]
  ldr q2, [x1, #5440]
  ldr q3, [x2, #5440]
  ldr q4, [x1, #10880]
  ldr q5, [x2, #10880]
  dup v6.2d, x6
  ldr q7, [x1, #16320]
  sub v0.2d, v0.2d, v6.2d
  eor v1.16b, v1.16b, v6.16b
  ldr q8, [x2, #16320]
  sub v2.2d, v2.2d, v6.2d
  eor v3.16b, v3.16b, v6.16b
  ldr q9, [x1, #21760]
  sub v4.2d, v4.2d, v6.2d
  ldr q10, [x2, #21760]
  eor v5.16b, v5.16b, v6.16b
  ldr q11, [x1, #27200]
  add v0.2d, v0.2d, v1.2d
  sub v1.2d, v7.2d, v6.2d
  ldr q7, [x2, #27200]
  add v2.2d, v2.2d, v3.2d
  ldr q3, [x1, #32640]
  eor v8.16b, v8.16b, v6.16b
  ldr q12, [x2, #32640]
  add v4.2d, v4.2d, v5.2d
  sub v5.2d, v9.2d, v6.2d
  ldr q9, [x1, #38080]
  eor v10.16b, v10.16b, v6.16b
  sub v11.2d, v11.2d, v6.2d
  ldr q13, [x2, #38080]
  add v1.2d, v1.2d, v8.2d
  eor v7.16b, v7.16b, v6.16b
  ldr q8, [x1, #43520]
  sub v3.2d, v3.2d, v6.2d
  ldr q14, [x2, #43520]
  eor v12.16b, v12.16b, v6.16b
  add v5.2d, v5.2d, v10.2d
  sub v9.2d, v9.2d, v6.2d
  add v7.2d, v11.2d, v7.2d
  eor v10.16b, v13.16b, v6.16b
  add v3.2d, v3.2d, v12.2d
  sub v8.2d, v8.2d, v6.2d
  eor v6.16b, v14.16b, v6.16b
  FASTP_ADR x27, Lgo_i128_02000000000000000200000000000000
  ldr q11, [x27]
  add v9.2d, v9.2d, v10.2d
  FASTP_ADR x27, Lgo_i128_01000000000000000100000000000000
  ldr q10, [x27]
  FASTP_ADR x27, Lgo_i128_03ffffffffffffff03ffffffffffffff
  ldr q12, [x27]
  add v6.2d, v8.2d, v6.2d
  add v0.2d, v0.2d, v11.2d
  add v2.2d, v2.2d, v11.2d
  add v4.2d, v4.2d, v11.2d
  add v1.2d, v1.2d, v11.2d
  add v5.2d, v5.2d, v11.2d
  add v7.2d, v7.2d, v11.2d
  add v3.2d, v3.2d, v11.2d
  add v8.2d, v9.2d, v11.2d
  add v6.2d, v6.2d, v10.2d
  and v9.16b, v0.16b, v12.16b
  and v13.16b, v2.16b, v12.16b
  and v14.16b, v4.16b, v12.16b
  and v15.16b, v1.16b, v12.16b
  and v16.16b, v5.16b, v12.16b
  and v17.16b, v7.16b, v12.16b
  sub v9.2d, v9.2d, v11.2d
  sub v13.2d, v13.2d, v11.2d
  sub v14.2d, v14.2d, v11.2d
  sub v15.2d, v15.2d, v11.2d
  sub v16.2d, v16.2d, v11.2d
  sub v17.2d, v17.2d, v11.2d
  ssra v9.2d, v6.2d, #57
  ssra v13.2d, v0.2d, #58
  ssra v14.2d, v2.2d, #58
  ssra v15.2d, v4.2d, #58
  ssra v16.2d, v1.2d, #58
  ssra v17.2d, v5.2d, #58
  and v0.16b, v3.16b, v12.16b
  and v1.16b, v8.16b, v12.16b
  FASTP_ADR x27, Lgo_i128_01ffffffffffffff01ffffffffffffff
  ldr q2, [x27]
  sub v0.2d, v0.2d, v11.2d
  sub v1.2d, v1.2d, v11.2d
  and v2.16b, v6.16b, v2.16b
  ssra v0.2d, v7.2d, #58
  ssra v1.2d, v3.2d, #58
  sub v2.2d, v2.2d, v10.2d
  ssra v2.2d, v8.2d, #58
  cmp x5, #0x1
  b.eq Lgo_sum521_1
  str q9, [x0]
  str q13, [x0, #5440]
  str q14, [x0, #10880]
  str q15, [x0, #16320]
  str q16, [x0, #21760]
  str q17, [x0, #27200]
  str q0, [x0, #32640]
  str q1, [x0, #38080]
  str q2, [x0, #43520]
  add x0, x0, #0x10
  add x1, x1, #0x10
  add x2, x2, #0x10
  sub x5, x5, #0x2
  cbnz x5, Lgo_sum521_0
  ret
Lgo_sum521_1:
  str d9, [x0]
  str d13, [x0, #5440]
  str d14, [x0, #10880]
  str d15, [x0, #16320]
  str d16, [x0, #21760]
  str d17, [x0, #27200]
  str d0, [x0, #32640]
  add x27, x0, #0x8, lsl #12
  str d1, [x27, #5312]
  add x27, x0, #0x8, lsl #12
  str d2, [x27, #10752]
  ret
  udf #0
  udf #0
Lgo_move521:
  ldp x3, x0, [sp, #8]
  ldp x1, x5, [sp, #24]
  ldr x6, [sp, #40]
  add x3, x3, #0x600
  add x0, x3, x0, lsl #3
  add x1, x3, x1, lsl #3
  cbnz x6, Lgo_move521_0
  add x4, x1, #0x0
  ld1r {v0.2d}, [x4]
  mov x27, #0x1540
  add x4, x1, x27
  ld1r {v1.2d}, [x4]
  mov x27, #0x2a80
  add x4, x1, x27
  ld1r {v2.2d}, [x4]
  mov x27, #0x3fc0
  add x4, x1, x27
  ld1r {v3.2d}, [x4]
  mov x27, #0x5500
  add x4, x1, x27
  ld1r {v4.2d}, [x4]
  mov x27, #0x6a40
  add x4, x1, x27
  ld1r {v5.2d}, [x4]
  mov x27, #0x7f80
  add x4, x1, x27
  ld1r {v6.2d}, [x4]
  mov x27, #0x94c0
  add x4, x1, x27
  ld1r {v7.2d}, [x4]
  mov x27, #0xaa00
  add x4, x1, x27
  ld1r {v8.2d}, [x4]
Lgo_move521_0:
  cbz x6, Lgo_move521_1
  ldr q0, [x1]
  ldr q1, [x1, #5440]
  ldr q2, [x1, #10880]
  ldr q3, [x1, #16320]
  ldr q4, [x1, #21760]
  ldr q5, [x1, #27200]
  ldr q6, [x1, #32640]
  ldr q7, [x1, #38080]
  ldr q8, [x1, #43520]
Lgo_move521_1:
  cmp x5, #0x1
  b.eq Lgo_move521_2
  str q0, [x0]
  str q1, [x0, #5440]
  str q2, [x0, #10880]
  str q3, [x0, #16320]
  str q4, [x0, #21760]
  str q5, [x0, #27200]
  str q6, [x0, #32640]
  str q7, [x0, #38080]
  str q8, [x0, #43520]
  add x0, x0, #0x10
  add x1, x1, #0x10
  add x2, x2, #0x10
  sub x5, x5, #0x2
  cbnz x5, Lgo_move521_0
  ret
Lgo_move521_2:
  str d0, [x0]
  str d1, [x0, #5440]
  str d2, [x0, #10880]
  str d3, [x0, #16320]
  str d4, [x0, #21760]
  str d5, [x0, #27200]
  str d6, [x0, #32640]
  add x27, x0, #0x8, lsl #12
  str d7, [x27, #5312]
  add x27, x0, #0x8, lsl #12
  str d8, [x27, #10752]
  ret
Lgo_scan521:
  ldp x0, x1, [sp, #8]
  ldp x2, x3, [sp, #24]
  ldr x4, [sp, #48]
  ldr x5, [sp, #72]
  add x0, x0, #0x600
  add x0, x0, x1, lsl #3
  add x3, x2, x3, lsl #3
  ld1 {v19.4h}, [x4]
  ushr v20.4h, v19.4h, #1
  FASTP_ADR x27, Lgo_i128_07060504030201000706050403020100
  ldr q21, [x27]
  FASTP_ADR x27, Lgo_i128_02020202020202020000000000000000
  ldr q24, [x27]
  FASTP_ADR x27, Lgo_i128_06060606060606060404040404040404
  ldr q25, [x27]
  movi v28.16b, #0x1
  tbl v24.16b, {v20.16b}, v24.16b
  shl v26.16b, v24.16b, #6
  ushr v26.16b, v26.16b, #3
  orr v26.16b, v26.16b, v21.16b
  ushr v24.16b, v24.16b, #2
  tbl v25.16b, {v20.16b}, v25.16b
  shl v27.16b, v25.16b, #6
  ushr v27.16b, v27.16b, #3
  orr v27.16b, v27.16b, v21.16b
  ushr v25.16b, v25.16b, #2
  movi v0.16b, #0x0
  movi v1.16b, #0x0
  movi v2.16b, #0x0
  movi v3.16b, #0x0
  movi v4.16b, #0x0
  movi v5.16b, #0x0
  movi v6.16b, #0x0
  movi v7.16b, #0x0
  movi v8.16b, #0x0
  movi v9.16b, #0x0
  movi v10.16b, #0x0
  movi v11.16b, #0x0
  movi v12.16b, #0x0
  movi v13.16b, #0x0
  movi v14.16b, #0x0
  movi v15.16b, #0x0
  movi v16.16b, #0x0
  movi v17.16b, #0x0
Lgo_scan521_0:
  cmtst v30.16b, v24.16b, v24.16b
  orr v30.16b, v30.16b, v26.16b
  sub v24.16b, v24.16b, v28.16b
  cmtst v31.16b, v25.16b, v25.16b
  orr v31.16b, v31.16b, v27.16b
  sub v25.16b, v25.16b, v28.16b
  ld1 {v20.2d, v21.2d}, [x2], #32
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  orr v0.16b, v0.16b, v22.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v1.16b, v1.16b, v23.16b
  ld1 {v20.2d, v21.2d}, [x2], #32
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  orr v2.16b, v2.16b, v22.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v3.16b, v3.16b, v23.16b
  ld1 {v20.2d, v21.2d}, [x2], #32
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  orr v4.16b, v4.16b, v22.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v5.16b, v5.16b, v23.16b
  ld1 {v20.2d, v21.2d}, [x2], #32
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  orr v6.16b, v6.16b, v22.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v7.16b, v7.16b, v23.16b
  ld1 {v20.2d, v21.2d}, [x2], #32
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  orr v8.16b, v8.16b, v22.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v9.16b, v9.16b, v23.16b
  ld1 {v20.2d, v21.2d}, [x2], #32
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  orr v10.16b, v10.16b, v22.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v11.16b, v11.16b, v23.16b
  ld1 {v20.2d, v21.2d}, [x2], #32
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  orr v12.16b, v12.16b, v22.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v13.16b, v13.16b, v23.16b
  ld1 {v20.2d, v21.2d}, [x2], #32
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  orr v14.16b, v14.16b, v22.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v15.16b, v15.16b, v23.16b
  ld1 {v20.2d, v21.2d}, [x2], #32
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  orr v16.16b, v16.16b, v22.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v17.16b, v17.16b, v23.16b
  cmp x2, x3
  b.ne Lgo_scan521_0
  uxtl v19.4s, v19.4h
  uxtl v20.2d, v19.2s
  uxtl2 v21.2d, v19.4s
  dup v22.2d, x5
  cmtst v20.2d, v20.2d, v22.2d
  cmtst v21.2d, v21.2d, v22.2d
  eor v0.16b, v0.16b, v20.16b
  sub v0.2d, v0.2d, v20.2d
  eor v1.16b, v1.16b, v21.16b
  sub v1.2d, v1.2d, v21.2d
  eor v2.16b, v2.16b, v20.16b
  sub v2.2d, v2.2d, v20.2d
  eor v3.16b, v3.16b, v21.16b
  sub v3.2d, v3.2d, v21.2d
  eor v4.16b, v4.16b, v20.16b
  sub v4.2d, v4.2d, v20.2d
  eor v5.16b, v5.16b, v21.16b
  sub v5.2d, v5.2d, v21.2d
  eor v6.16b, v6.16b, v20.16b
  sub v6.2d, v6.2d, v20.2d
  eor v7.16b, v7.16b, v21.16b
  sub v7.2d, v7.2d, v21.2d
  eor v8.16b, v8.16b, v20.16b
  sub v8.2d, v8.2d, v20.2d
  eor v9.16b, v9.16b, v21.16b
  sub v9.2d, v9.2d, v21.2d
  eor v10.16b, v10.16b, v20.16b
  sub v10.2d, v10.2d, v20.2d
  eor v11.16b, v11.16b, v21.16b
  sub v11.2d, v11.2d, v21.2d
  eor v12.16b, v12.16b, v20.16b
  sub v12.2d, v12.2d, v20.2d
  eor v13.16b, v13.16b, v21.16b
  sub v13.2d, v13.2d, v21.2d
  eor v14.16b, v14.16b, v20.16b
  sub v14.2d, v14.2d, v20.2d
  eor v15.16b, v15.16b, v21.16b
  sub v15.2d, v15.2d, v21.2d
  eor v16.16b, v16.16b, v20.16b
  sub v16.2d, v16.2d, v20.2d
  eor v17.16b, v17.16b, v21.16b
  sub v17.2d, v17.2d, v21.2d
  st1 {v0.2d, v1.2d}, [x0]
  mov x27, #0x1540
  add x0, x0, x27
  st1 {v2.2d, v3.2d}, [x0]
  mov x27, #0x1540
  add x0, x0, x27
  st1 {v4.2d, v5.2d}, [x0]
  mov x27, #0x1540
  add x0, x0, x27
  st1 {v6.2d, v7.2d}, [x0]
  mov x27, #0x1540
  add x0, x0, x27
  st1 {v8.2d, v9.2d}, [x0]
  mov x27, #0x1540
  add x0, x0, x27
  st1 {v10.2d, v11.2d}, [x0]
  mov x27, #0x1540
  add x0, x0, x27
  st1 {v12.2d, v13.2d}, [x0]
  mov x27, #0x1540
  add x0, x0, x27
  st1 {v14.2d, v15.2d}, [x0]
  mov x27, #0x1540
  add x0, x0, x27
  st1 {v16.2d, v17.2d}, [x0]
  mov x27, #0x1540
  add x0, x0, x27
  ret
  udf #0
  udf #0
Lgo_mulwords:
  str x30, [sp, #-16]!
  stur x29, [sp, #-8]
  sub x29, sp, #0x8
  ldp x0, x1, [sp, #24]
  ldp x2, x3, [sp, #40]
  ldr x4, [sp, #56]
  orr x5, xzr, #0x30
  madd x4, x5, x4, x2
  fmov d0, x2
  fmov d1, x4
Lgo_mulwords_0:
  bl Lgo_mul_local
  add x0, x0, #0x30
  add x1, x1, #0x30
  add x2, x2, #0x30
  fmov x4, d0
  fmov x5, d1
  cmp x2, x5
  csel x2, x4, x2, eq
  sub x3, x3, #0x1
  cbnz x3, Lgo_mulwords_0
  ldur x29, [sp, #-8]
  ldr x30, [sp], #16
  ret
  udf #0
Lgo_sqrwords:
  str x30, [sp, #-16]!
  stur x29, [sp, #-8]
  sub x29, sp, #0x8
  ldp x0, x1, [sp, #24]
  ldr x3, [sp, #40]
Lgo_sqrwords_0:
  bl Lgo_sqr_local
  add x0, x0, #0x30
  add x1, x1, #0x30
  sub x3, x3, #0x1
  cbnz x3, Lgo_sqrwords_0
  ldur x29, [sp, #-8]
  ldr x30, [sp], #16
  ret
  udf #0
  udf #0
  udf #0
Lgo_addwords:
  str x30, [sp, #-16]!
  stur x29, [sp, #-8]
  sub x29, sp, #0x8
  ldp x0, x1, [sp, #24]
  ldp x2, x3, [sp, #40]
Lgo_addwords_0:
  ldp x4, x5, [x1]
  ldp x6, x7, [x1, #16]
  ldp x8, x9, [x1, #32]
  ldp x10, x11, [x2]
  ldp x12, x13, [x2, #16]
  ldp x14, x15, [x2, #32]
  bl Lgo_add_local
  stp x4, x5, [x0]
  stp x6, x7, [x0, #16]
  stp x8, x9, [x0, #32]
  add x0, x0, #0x30
  add x1, x1, #0x30
  add x2, x2, #0x30
  sub x3, x3, #0x1
  cbnz x3, Lgo_addwords_0
  ldur x29, [sp, #-8]
  ldr x30, [sp], #16
  ret
  udf #0
Lgo_subwords:
  str x30, [sp, #-16]!
  stur x29, [sp, #-8]
  sub x29, sp, #0x8
  ldp x0, x1, [sp, #24]
  ldp x2, x3, [sp, #40]
Lgo_subwords_0:
  ldp x4, x5, [x1]
  ldp x6, x7, [x1, #16]
  ldp x8, x9, [x1, #32]
  ldp x10, x11, [x2]
  ldp x12, x13, [x2, #16]
  ldp x14, x15, [x2, #32]
  bl Lgo_sub_local
  stp x4, x5, [x0]
  stp x6, x7, [x0, #16]
  stp x8, x9, [x0, #32]
  add x0, x0, #0x30
  add x1, x1, #0x30
  add x2, x2, #0x30
  sub x3, x3, #0x1
  cbnz x3, Lgo_subwords_0
  ldur x29, [sp, #-8]
  ldr x30, [sp], #16
  ret
  udf #0
Lgo_doublewords:
  str x30, [sp, #-16]!
  stur x29, [sp, #-8]
  sub x29, sp, #0x8
  ldp x3, x0, [sp, #24]
  add x3, x3, #0x120
Lgo_doublewords_0:
  fmov d0, x0
  ldp x4, x5, [x3, #48]
  ldp x6, x7, [x3, #64]
  ldp x8, x9, [x3, #80]
  ldp x10, x11, [x3, #-96]
  ldp x12, x13, [x3, #-80]
  ldp x14, x15, [x3, #-64]
  bl Lgo_sub_local
  stp x4, x5, [x3, #-288]
  stp x6, x7, [x3, #-272]
  stp x8, x9, [x3, #-256]
  ldp x4, x5, [x3, #-288]
  ldp x6, x7, [x3, #-272]
  ldp x8, x9, [x3, #-256]
  ldp x10, x11, [x3]
  ldp x12, x13, [x3, #16]
  ldp x14, x15, [x3, #32]
  bl Lgo_sub_local
  stp x4, x5, [x3, #-240]
  stp x6, x7, [x3, #-224]
  stp x8, x9, [x3, #-208]
  mov x27, #0xffffffffffffff70
  add x0, x3, x27
  add x1, x3, #0x0
  bl Lgo_sqr_local
  mov x27, #0xffffffffffffff40
  add x0, x3, x27
  mov x27, #0xffffffffffffffa0
  add x1, x3, x27
  mov x27, #0xffffffffffffff10
  add x2, x3, x27
  bl Lgo_mul_local
  mov x27, #0xfffffffffffffee0
  add x0, x3, x27
  mov x27, #0xfffffffffffffee0
  add x1, x3, x27
  bl Lgo_sqr_local
  mov x27, #0xffffffffffffff10
  add x0, x3, x27
  mov x27, #0xffffffffffffff10
  add x1, x3, x27
  bl Lgo_sqr_local
  ldp x4, x5, [x3, #-192]
  ldp x6, x7, [x3, #-176]
  ldp x8, x9, [x3, #-160]
  ldp x10, x11, [x3, #-288]
  ldp x12, x13, [x3, #-272]
  ldp x14, x15, [x3, #-256]
  bl Lgo_sub_local
  stp x4, x5, [x3, #-288]
  stp x6, x7, [x3, #-272]
  stp x8, x9, [x3, #-256]
  mov x27, #0xffffffffffffffa0
  add x0, x3, x27
  mov x27, #0xffffffffffffff40
  add x1, x3, x27
  mov x27, #0xffffffffffffff10
  add x2, x3, x27
  bl Lgo_mul_local
  add x0, x3, #0x30
  mov x27, #0xffffffffffffff70
  add x1, x3, x27
  mov x27, #0xfffffffffffffee0
  add x2, x3, x27
  bl Lgo_mul_local
  add x0, x3, #0x0
  mov x27, #0xfffffffffffffee0
  add x1, x3, x27
  bl Lgo_sqr_local
  mov x27, #0xffffffffffffffd0
  add x0, x3, x27
  mov x27, #0xffffffffffffffd0
  add x1, x3, x27
  mov x27, #0xfffffffffffffee0
  add x2, x3, x27
  bl Lgo_mul_local
  fmov x0, d0
  sub x0, x0, #0x1
  cbnz x0, Lgo_doublewords_0
  ldur x29, [sp, #-8]
  ldr x30, [sp], #16
  ret
  udf #0
Lgo_stepswords:
  str x30, [sp, #-16]!
  stur x29, [sp, #-8]
  sub x29, sp, #0x8
  ldp x3, x1, [sp, #24]
  ldp x2, x0, [sp, #40]
  add x3, x3, #0x120
  orr x4, xzr, #0x30
  madd x1, x4, x0, x1
  madd x2, x4, x0, x2
Lgo_stepswords_0:
  sub x1, x1, #0x30
  sub x2, x2, #0x30
  fmov d0, x0
  fmov d1, x1
  fmov d2, x2
  mov x27, #0xffffffffffffffa0
  add x0, x3, x27
  fmov x1, d1
  mov x27, #0xffffffffffffff40
  add x2, x3, x27
  bl Lgo_mul_local
  ldp x10, x11, [x3, #-288]
  ldp x12, x13, [x3, #-272]
  ldp x14, x15, [x3, #-256]
  bl Lgo_sub_local
  stp x4, x5, [x3, #-96]
  stp x6, x7, [x3, #-80]
  stp x8, x9, [x3, #-64]
  mov x27, #0xffffffffffffffd0
  add x0, x3, x27
  fmov x1, d2
  mov x27, #0xffffffffffffff70
  add x2, x3, x27
  bl Lgo_mul_local
  ldp x10, x11, [x3, #-240]
  ldp x12, x13, [x3, #-224]
  ldp x14, x15, [x3, #-208]
  bl Lgo_sub_local
  stp x4, x5, [x3, #-48]
  stp x6, x7, [x3, #-32]
  stp x8, x9, [x3, #-16]
  ldp x4, x5, [x3, #-240]
  ldp x6, x7, [x3, #-224]
  ldp x8, x9, [x3, #-208]
  ldp x10, x11, [x3, #-240]
  ldp x12, x13, [x3, #-224]
  ldp x14, x15, [x3, #-208]
  bl Lgo_add_local
  stp x4, x5, [x3, #-240]
  stp x6, x7, [x3, #-224]
  stp x8, x9, [x3, #-208]
  add x0, x3, #0x0
  mov x27, #0xffffffffffffffa0
  add x1, x3, x27
  bl Lgo_sqr_local
  ldp x10, x11, [x3]
  ldp x12, x13, [x3, #16]
  ldp x14, x15, [x3, #32]
  bl Lgo_add_local
  stp x4, x5, [x3]
  stp x6, x7, [x3, #16]
  stp x8, x9, [x3, #32]
  ldp x4, x5, [x3, #-288]
  ldp x6, x7, [x3, #-272]
  ldp x8, x9, [x3, #-256]
  ldp x10, x11, [x3, #-288]
  ldp x12, x13, [x3, #-272]
  ldp x14, x15, [x3, #-256]
  bl Lgo_add_local
  ldp x10, x11, [x3, #-288]
  ldp x12, x13, [x3, #-272]
  ldp x14, x15, [x3, #-256]
  bl Lgo_add_local
  ldp x10, x11, [x3, #-96]
  ldp x12, x13, [x3, #-80]
  ldp x14, x15, [x3, #-64]
  bl Lgo_add_local
  stp x4, x5, [x3, #240]
  stp x6, x7, [x3, #256]
  stp x8, x9, [x3, #272]
  add x0, x3, #0xc0
  mov x27, #0xffffffffffffff10
  add x1, x3, x27
  mov x27, #0xffffffffffffffa0
  add x2, x3, x27
  bl Lgo_mul_local
  add x0, x3, #0xf0
  add x1, x3, #0xf0
  add x2, x3, #0x0
  bl Lgo_mul_local
  add x0, x3, #0x30
  mov x27, #0xffffffffffffffd0
  add x1, x3, x27
  bl Lgo_sqr_local
  ldp x10, x11, [x3, #240]
  ldp x12, x13, [x3, #256]
  ldp x14, x15, [x3, #272]
  bl Lgo_sub_local
  ldp x10, x11, [x3, #240]
  ldp x12, x13, [x3, #256]
  ldp x14, x15, [x3, #272]
  bl Lgo_sub_local
  stp x4, x5, [x3, #48]
  stp x6, x7, [x3, #64]
  stp x8, x9, [x3, #80]
  add x0, x3, #0x120
  add x1, x3, #0xc0
  add x2, x3, #0x0
  bl Lgo_mul_local
  add x0, x3, #0x60
  add x1, x3, #0x30
  bl Lgo_sqr_local
  ldp x4, x5, [x3, #288]
  ldp x6, x7, [x3, #304]
  ldp x8, x9, [x3, #320]
  add x0, x3, #0xf0
  mov x27, #0xffffffffffffffd0
  add x1, x3, x27
  add x2, x3, #0x30
  bl Lgo_muladd_local
  add x0, x3, #0x90
  add x1, x3, #0x60
  add x2, x3, #0x30
  bl Lgo_mul_local
  mov x27, #0xffffffffffffff40
  add x0, x3, x27
  mov x27, #0xffffffffffffff40
  add x1, x3, x27
  add x2, x3, #0x60
  bl Lgo_mul_local
  ldp x4, x5, [x3, #288]
  ldp x6, x7, [x3, #304]
  ldp x8, x9, [x3, #320]
  ldp x10, x11, [x3, #240]
  ldp x12, x13, [x3, #256]
  ldp x14, x15, [x3, #272]
  bl Lgo_add_local
  stp x4, x5, [x3, #288]
  stp x6, x7, [x3, #304]
  stp x8, x9, [x3, #320]
  ldp x4, x5, [x3, #240]
  ldp x6, x7, [x3, #256]
  ldp x8, x9, [x3, #272]
  ldp x10, x11, [x3, #240]
  ldp x12, x13, [x3, #256]
  ldp x14, x15, [x3, #272]
  bl Lgo_add_local
  stp x4, x5, [x3, #240]
  stp x6, x7, [x3, #256]
  stp x8, x9, [x3, #272]
  ldp x4, x5, [x3, #96]
  ldp x6, x7, [x3, #112]
  ldp x8, x9, [x3, #128]
  add x0, x3, #0x120
  add x1, x3, #0x120
  mov x27, #0xffffffffffffff10
  add x2, x3, x27
  bl Lgo_muladd_local
  mov x27, #0xffffffffffffff70
  add x0, x3, x27
  mov x27, #0xffffffffffffff70
  add x1, x3, x27
  add x2, x3, #0x90
  bl Lgo_mul_local
  add x0, x3, #0xc0
  add x1, x3, #0xc0
  add x2, x3, #0xf0
  bl Lgo_mul_local
  add x0, x3, #0x120
  add x1, x3, #0x120
  add x2, x3, #0xf0
  bl Lgo_mul_local
  mov x27, #0xffffffffffffff10
  add x0, x3, x27
  fmov x1, d2
  mov x27, #0xffffffffffffff70
  add x2, x3, x27
  bl Lgo_mul_local
  ldp x4, x5, [x3, #192]
  ldp x6, x7, [x3, #208]
  ldp x8, x9, [x3, #224]
  mov x27, #0xfffffffffffffee0
  add x0, x3, x27
  fmov x1, d1
  mov x27, #0xffffffffffffff40
  add x2, x3, x27
  bl Lgo_muladd_local
  ldp x4, x5, [x3, #288]
  ldp x6, x7, [x3, #304]
  ldp x8, x9, [x3, #320]
  ldp x10, x11, [x3, #-240]
  ldp x12, x13, [x3, #-224]
  ldp x14, x15, [x3, #-208]
  bl Lgo_sub_local
  stp x4, x5, [x3, #-240]
  stp x6, x7, [x3, #-224]
  stp x8, x9, [x3, #-208]
  fmov x0, d0
  fmov x1, d1
  fmov x2, d2
  sub x0, x0, #0x1
  cbnz x0, Lgo_stepswords_0
  ldur x29, [sp, #-8]
  ldr x30, [sp], #16
  ret
Lgo_scanthree:
  ldp x0, x1, [sp, #8]
  ldp x2, x3, [sp, #24]
  ldr x4, [sp, #40]
  lsl x5, x2, #3
  sub x5, x5, #0x10
  lsl x6, x2, #5
  sub x6, x6, #0x40
  ld1 {v20.4h}, [x4]
  ushr v20.4h, v20.4h, #1
  FASTP_ADR x27, Lgo_i128_07060504030201000706050403020100
  ldr q21, [x27]
  FASTP_ADR x27, Lgo_i128_02020202020202020000000000000000
  ldr q24, [x27]
  FASTP_ADR x27, Lgo_i128_06060606060606060404040404040404
  ldr q25, [x27]
  tbl v24.16b, {v20.16b}, v24.16b
  shl v26.16b, v24.16b, #6
  ushr v26.16b, v26.16b, #3
  orr v26.16b, v26.16b, v21.16b
  ushr v24.16b, v24.16b, #2
  tbl v25.16b, {v20.16b}, v25.16b
  shl v27.16b, v25.16b, #6
  ushr v27.16b, v27.16b, #3
  orr v27.16b, v27.16b, v21.16b
  ushr v25.16b, v25.16b, #2
  movi v28.16b, #0x1
  eor v0.16b, v0.16b, v0.16b
  eor v1.16b, v1.16b, v1.16b
  eor v2.16b, v2.16b, v2.16b
  eor v3.16b, v3.16b, v3.16b
  eor v4.16b, v4.16b, v4.16b
  eor v5.16b, v5.16b, v5.16b
Lgo_scanthree_0:
  ld1 {v16.2d, v17.2d, v18.2d, v19.2d}, [x1], #64
  ld1 {v20.2d, v21.2d}, [x1]
  add x1, x1, x6
  cmtst v30.16b, v24.16b, v24.16b
  orr v30.16b, v30.16b, v26.16b
  sub v24.16b, v24.16b, v28.16b
  cmtst v31.16b, v25.16b, v25.16b
  orr v31.16b, v31.16b, v27.16b
  sub v25.16b, v25.16b, v28.16b
  tbl v22.16b, {v16.16b, v17.16b}, v30.16b
  tbl v23.16b, {v16.16b, v17.16b}, v31.16b
  orr v0.16b, v0.16b, v22.16b
  orr v3.16b, v3.16b, v23.16b
  tbl v22.16b, {v18.16b, v19.16b}, v30.16b
  tbl v23.16b, {v18.16b, v19.16b}, v31.16b
  orr v1.16b, v1.16b, v22.16b
  orr v4.16b, v4.16b, v23.16b
  tbl v22.16b, {v20.16b, v21.16b}, v30.16b
  tbl v23.16b, {v20.16b, v21.16b}, v31.16b
  orr v2.16b, v2.16b, v22.16b
  orr v5.16b, v5.16b, v23.16b
  sub x3, x3, #0x1
  cbnz x3, Lgo_scanthree_0
  st1 {v0.d}[0], [x0], #8
  st1 {v1.d}[0], [x0], #8
  st1 {v2.d}[0], [x0]
  add x0, x0, x5
  st1 {v0.d}[1], [x0], #8
  st1 {v1.d}[1], [x0], #8
  st1 {v2.d}[1], [x0]
  add x0, x0, x5
  st1 {v3.d}[0], [x0], #8
  st1 {v4.d}[0], [x0], #8
  st1 {v5.d}[0], [x0]
  add x0, x0, x5
  st1 {v3.d}[1], [x0], #8
  st1 {v4.d}[1], [x0], #8
  st1 {v5.d}[1], [x0]
  add x0, x0, x5
  ret
  udf #0
Lgo_zeroregistersarm:
  movi v0.16b, #0x0
  movi v1.16b, #0x0
  movi v2.16b, #0x0
  movi v3.16b, #0x0
  movi v4.16b, #0x0
  movi v5.16b, #0x0
  movi v6.16b, #0x0
  movi v7.16b, #0x0
  movi v8.16b, #0x0
  movi v9.16b, #0x0
  movi v10.16b, #0x0
  movi v11.16b, #0x0
  movi v12.16b, #0x0
  movi v13.16b, #0x0
  movi v14.16b, #0x0
  movi v15.16b, #0x0
  movi v16.16b, #0x0
  movi v17.16b, #0x0
  movi v18.16b, #0x0
  movi v19.16b, #0x0
  movi v20.16b, #0x0
  movi v21.16b, #0x0
  movi v22.16b, #0x0
  movi v23.16b, #0x0
  movi v24.16b, #0x0
  movi v25.16b, #0x0
  movi v26.16b, #0x0
  movi v27.16b, #0x0
  movi v28.16b, #0x0
  movi v29.16b, #0x0
  movi v30.16b, #0x0
  movi v31.16b, #0x0
  mov x0, xzr
  mov x1, xzr
  mov x2, xzr
  mov x3, xzr
  mov x4, xzr
  mov x5, xzr
  mov x6, xzr
  mov x7, xzr
  mov x8, xzr
  mov x9, xzr
  mov x10, xzr
  mov x11, xzr
  mov x12, xzr
  mov x13, xzr
  mov x14, xzr
  mov x15, xzr
  mov x16, xzr
  mov x17, xzr
  mov x19, xzr
  mov x20, xzr
  mov x21, xzr
  mov x22, xzr
  mov x23, xzr
  mov x24, xzr
  mov x25, xzr
  mov x26, xzr
  mov x27, xzr
  cmp x0, x0
  ret
  udf #0
  udf #0
  udf #0
FASTP_RODATA go_i128_0000ffffffffffff0000ffffffffffff
  .p2align 3, 0x0
Lgo_i128_0000ffffffffffff0000ffffffffffff:
  .quad 0xffffffffffff
  .quad 0xffffffffffff
FASTP_RODATA go_i128_01000000000000000100000000000000
  .p2align 3, 0x0
Lgo_i128_01000000000000000100000000000000:
  .quad 0x100000000000000
  .quad 0x100000000000000
FASTP_RODATA go_i128_01ffffffffffffff01ffffffffffffff
  .p2align 3, 0x0
Lgo_i128_01ffffffffffffff01ffffffffffffff:
  .quad 0x1ffffffffffffff
  .quad 0x1ffffffffffffff
FASTP_RODATA go_i128_02000000000000000200000000000000
  .p2align 3, 0x0
Lgo_i128_02000000000000000200000000000000:
  .quad 0x200000000000000
  .quad 0x200000000000000
FASTP_RODATA go_i128_02020202020202020000000000000000
  .p2align 3, 0x0
Lgo_i128_02020202020202020000000000000000:
  .quad 0x0
  .quad 0x202020202020202
FASTP_RODATA go_i128_03ffffffffffffff03ffffffffffffff
  .p2align 3, 0x0
Lgo_i128_03ffffffffffffff03ffffffffffffff:
  .quad 0x3ffffffffffffff
  .quad 0x3ffffffffffffff
FASTP_RODATA go_i128_06060606060606060404040404040404
  .p2align 3, 0x0
Lgo_i128_06060606060606060404040404040404:
  .quad 0x404040404040404
  .quad 0x606060606060606
FASTP_RODATA go_i128_07060504030201000706050403020100
  .p2align 3, 0x0
Lgo_i128_07060504030201000706050403020100:
  .quad 0x706050403020100
  .quad 0x706050403020100
FASTP_RODATA go_i128_ffffffffffffffff00ffffff00ffffff
  .p2align 3, 0x0
Lgo_i128_ffffffffffffffff00ffffff00ffffff:
  .quad 0xffffff00ffffff
  .quad 0xffffffffffffffff
FASTP_RODATA go_i128_ffffffffffffffff1fffffff1fffffff
  .p2align 3, 0x0
Lgo_i128_ffffffffffffffff1fffffff1fffffff:
  .quad 0x1fffffff1fffffff
  .quad 0xffffffffffffffff
FASTP_RODATA go_zeros
  .p2align 3, 0x0
Lgo_zeros:
  .quad 0x0
  .quad 0x0
