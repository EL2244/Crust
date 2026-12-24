#include "fastp_asm_a64.h"
/* Written by text.py; do not edit. */
#@ vl any
  .arch_extension sve
  .arch_extension sve2
FASTP_TEXT times_sve
  .p2align 6
Lm_fastp384_core_mul_sve2_int:
#@ stack 17552
  nop
  sub sp, sp, #160
  stp x19, x20, [sp, #0]
  stp x21, x22, [sp, #16]
  stp x23, x24, [sp, #32]
  stp x25, x26, [sp, #48]
  stp x27, x28, [sp, #64]
  stp x29, x30, [sp, #80]
  stp d8, d9, [sp, #96]
  stp d10, d11, [sp, #112]
  stp d12, d13, [sp, #128]
  stp d14, d15, [sp, #144]
  sub sp, sp, #4, lsl #12
  sub sp, sp, #1008
  add x28, sp, #64
  str x0, [x28, #3552]
FASTP_ADR x0, Lm_times384s_pool
  ptrue p0.d, vl2
Lm_times384s_recode:
  add x3, x0, #48
  ldp x4, x5, [x1, #0]
  ldp x6, x7, [x1, #16]
  ldp x8, x9, [x1, #32]
  ldp x17, x19, [x3, #0]
  ldp x20, x21, [x3, #16]
  ldp x22, x23, [x3, #32]
  subs x17, x17, x4
  sbcs x19, x19, x5
  sbcs x20, x20, x6
  sbcs x21, x21, x7
  sbcs x22, x22, x8
  sbcs x23, x23, x9
  ands xzr, x4, #1
  csinv x16, xzr, xzr, ne
  csel x4, x4, x17, ne
  csel x5, x5, x19, ne
  csel x6, x6, x20, ne
  csel x7, x7, x21, ne
  csel x8, x8, x22, ne
  csel x9, x9, x23, ne
  ldp x10, x11, [x3, #0]
  ldp x12, x13, [x3, #16]
  ldp x14, x15, [x3, #32]
  sub x10, x10, #102
  eor x10, x10, x4
  eor x11, x11, x5
  orr x10, x10, x11
  eor x12, x12, x6
  orr x10, x10, x12
  eor x13, x13, x7
  orr x10, x10, x13
  eor x14, x14, x8
  orr x10, x10, x14
  eor x15, x15, x9
  orr x10, x10, x15
  cmp x10, #0
  csinv x10, xzr, xzr, ne
  eor x16, x16, x10
  mov x11, #204
  and x11, x11, x10
  add x4, x4, x11
  extr x4, x5, x4, #1
  extr x5, x6, x5, #1
  extr x6, x7, x6, #1
  extr x7, x8, x7, #1
  extr x8, x9, x8, #1
  lsr x9, x9, #1
  orr x9, x9, #0x8000000000000000
  str x16, [x28, #3560]
  add x1, x28, #3360
  stp x4, x5, [x1, #0]
  stp x6, x7, [x1, #16]
  stp x8, x9, [x1, #32]
  stp xzr, xzr, [x1, #48]
Lm_times384s_recoded:
Lm_times384s_cut:
  add x3, x28, #2, lsl #12
  add x3, x3, #944
  ldp x4, x5, [x2, #0]
  ldp x6, x7, [x2, #16]
  ldp x8, x9, [x2, #32]
  ubfx x10, x4, #0, #48
  extr x11, x5, x4, #48
  and x11, x11, #0xffffffffffff
  extr x12, x6, x5, #32
  and x12, x12, #0xffffffffffff
  ubfx x13, x6, #16, #48
  ubfx x14, x7, #0, #48
  extr x15, x8, x7, #48
  and x15, x15, #0xffffffffffff
  extr x16, x9, x8, #32
  and x16, x16, #0xffffffffffff
  ubfx x17, x9, #16, #48
  stp x10, x11, [x3, #0]
  stp x12, x13, [x3, #16]
  stp x14, x15, [x3, #32]
  stp x16, x17, [x3, #48]
  ldp x4, x5, [x2, #48]
  ldp x6, x7, [x2, #64]
  ldp x8, x9, [x2, #80]
  ubfx x10, x4, #0, #48
  extr x11, x5, x4, #48
  and x11, x11, #0xffffffffffff
  extr x12, x6, x5, #32
  and x12, x12, #0xffffffffffff
  ubfx x13, x6, #16, #48
  ubfx x14, x7, #0, #48
  extr x15, x8, x7, #48
  and x15, x15, #0xffffffffffff
  extr x16, x9, x8, #32
  and x16, x16, #0xffffffffffff
  ubfx x17, x9, #16, #48
  stp x10, x11, [x3, #64]
  stp x12, x13, [x3, #80]
  stp x14, x15, [x3, #96]
  stp x16, x17, [x3, #112]
  ldp x4, x5, [x2, #96]
  ldp x6, x7, [x2, #112]
  ldp x8, x9, [x2, #128]
  ubfx x10, x4, #0, #48
  extr x11, x5, x4, #48
  and x11, x11, #0xffffffffffff
  extr x12, x6, x5, #32
  and x12, x12, #0xffffffffffff
  ubfx x13, x6, #16, #48
  ubfx x14, x7, #0, #48
  extr x15, x8, x7, #48
  and x15, x15, #0xffffffffffff
  extr x16, x9, x8, #32
  and x16, x16, #0xffffffffffff
  ubfx x17, x9, #16, #48
  stp x10, x11, [x3, #128]
  stp x12, x13, [x3, #144]
  stp x14, x15, [x3, #160]
  stp x16, x17, [x3, #176]
Lm_times384s_digits:
  ldur q0, [x1, #36]
  ldr q1, [x0, #0]
  ldr q2, [x0, #32]
  ldr q3, [x0, #16]
  ldur q4, [x1, #24]
  ldr q5, [x0, #0]
  ldr q6, [x0, #16]
  ldr q7, [x0, #32]
  ldr q8, [x0, #32]
  ldr q9, [x0, #32]
  ldur q10, [x1, #12]
  ldr q11, [x0, #0]
  ldr q12, [x0, #16]
  ldur q13, [x1, #0]
  ldr q14, [x0, #0]
  ldr q15, [x0, #16]
  ldr q16, [x0, #32]
  ldr q17, [x0, #32]
  movi v18.16b, #32
  movi v19.16b, #31
  movi v20.16b, #16
  ldr q21, [x0, #32]
  ldr q22, [x0, #32]
  movi v23.8h, #255
  movi v24.16b, #32
  tbl v25.16b, {v0.16b}, v1.16b
  tbl v26.16b, {v0.16b}, v3.16b
  movi v27.16b, #31
  movi v28.16b, #16
  tbl v29.16b, {v4.16b}, v5.16b
  tbl v30.16b, {v4.16b}, v6.16b
  ushl v31.8h, v25.8h, v2.8h
  ushl v1.8h, v26.8h, v7.8h
  tbl v0.16b, {v10.16b}, v11.16b
  tbl v3.16b, {v10.16b}, v12.16b
  ushl v5.8h, v29.8h, v8.8h
  ushl v4.8h, v30.8h, v9.8h
  tbl v6.16b, {v13.16b}, v14.16b
  tbl v25.16b, {v13.16b}, v15.16b
  movi v2.8h, #255
  uzp1 v26.16b, v31.16b, v1.16b
  ushl v7.8h, v0.8h, v16.8h
  ushl v11.8h, v3.8h, v17.8h
  uzp1 v10.16b, v5.16b, v4.16b
  ushl v12.8h, v6.8h, v21.8h
  ushl v29.8h, v25.8h, v22.8h
  movi v8.16b, #32
  cmtst v30.16b, v26.16b, v18.16b
  movi v9.16b, #32
  cmtst v14.16b, v10.16b, v24.16b
  uzp1 v13.16b, v7.16b, v11.16b
  uzp1 v15.16b, v12.16b, v29.16b
  movi v31.16b, #31
  movi v1.16b, #16
  eor v0.16b, v26.16b, v30.16b
  movi v16.8h, #255
  eor v3.16b, v10.16b, v14.16b
  cmtst v17.16b, v13.16b, v8.16b
  cmtst v5.16b, v15.16b, v9.16b
  movi v4.16b, #31
  eor v6.16b, v30.16b, v23.16b
  eor v21.16b, v14.16b, v2.16b
  bic v25.16b, v19.16b, v0.16b
  movi v22.8h, #255
  bic v18.16b, v27.16b, v3.16b
  eor v24.16b, v13.16b, v17.16b
  eor v7.16b, v15.16b, v5.16b
  movi v11.16b, #16
  stur q6, [x28, #-64]
  stur q21, [x28, #-48]
  eor v12.16b, v17.16b, v16.16b
  sub v29.16b, v25.16b, v20.16b
  str q25, [x28, #3424]
  eor v26.16b, v5.16b, v22.16b
  sub v10.16b, v18.16b, v28.16b
  bic v8.16b, v31.16b, v24.16b
  str q18, [x28, #3440]
  bic v9.16b, v4.16b, v7.16b
  stur q12, [x28, #-32]
  str q29, [x28, #3488]
  stur q26, [x28, #-16]
  str q10, [x28, #3504]
  sub v30.16b, v8.16b, v1.16b
  sub v23.16b, v9.16b, v11.16b
  str q8, [x28, #3456]
  str q9, [x28, #3472]
  str q30, [x28, #3520]
  str q23, [x28, #3536]
Lm_times384s_table:
  mov x0, x3
  add x1, x28, #1, lsl #12
  add x1, x1, #944
FASTP_ADR x27, Lm_times384s_list0
  bl Lm_times384s_run
Lm_times384s_tabled:
  mov x3, #8
Lm_times384s_limb:
  ldr d0, [x1, #0]
  ldr d1, [x1, #64]
  ldr d2, [x1, #128]
  ldr d3, [x1, #192]
  ldr d4, [x1, #256]
  ldr d5, [x1, #320]
  ldr d6, [x1, #384]
  ldr d7, [x1, #448]
  ldr d8, [x1, #512]
  ldr d9, [x1, #576]
  ldr d10, [x1, #704]
  ldr d11, [x1, #640]
  ldr d12, [x1, #768]
  ldr d13, [x1, #832]
  ldr d14, [x1, #896]
  ldr d15, [x1, #960]
  ldr d16, [x1, #1024]
  ldr d17, [x1, #1088]
  adr z18.d, [z1.d, z1.d, lsl #1]
  adr z19.d, [z0.d, z0.d, lsl #3]
  adr z20.d, [z2.d, z2.d, lsl #3]
  ldr d21, [x1, #1152]
  ldr d22, [x1, #1216]
  adr z23.d, [z3.d, z3.d, lsl #1]
  adr z24.d, [z5.d, z5.d, lsl #1]
  adr z25.d, [z4.d, z4.d, lsl #3]
  ldr d26, [x1, #1344]
  adr z27.d, [z7.d, z7.d, lsl #1]
  adr z28.d, [z6.d, z6.d, lsl #3]
  ldr d29, [x1, #1280]
  ldr d30, [x1, #1408]
  ldr d31, [x1, #1472]
  zip1 v1.2d, v18.2d, v19.2d
  adr z0.d, [z8.d, z8.d, lsl #3]
  adr z2.d, [z9.d, z9.d, lsl #1]
  ldr d3, [x1, #1536]
  ldr d5, [x1, #1600]
  zip1 v4.2d, v23.2d, v20.2d
  zip1 v7.2d, v24.2d, v25.2d
  adr z6.d, [z10.d, z10.d, lsl #1]
  zip1 v18.2d, v27.2d, v28.2d
  ldr d19, [x1, #1664]
  ldr d8, [x1, #1728]
  adr z9.d, [z11.d, z11.d, lsl #3]
  adr z23.d, [z13.d, z13.d, lsl #1]
  adr z20.d, [z12.d, z12.d, lsl #3]
  zip1 v24.2d, v2.2d, v0.2d
  ldr d25, [x1, #1792]
  ldr d10, [x1, #1856]
  adr z27.d, [z15.d, z15.d, lsl #1]
  adr z28.d, [z14.d, z14.d, lsl #3]
  adr z11.d, [z17.d, z17.d, lsl #1]
  adr z13.d, [z16.d, z16.d, lsl #3]
  ldr d12, [x1, #1920]
  ldr d2, [x1, #1984]
  zip1 v0.2d, v6.2d, v9.2d
  zip1 v15.2d, v23.2d, v20.2d
  adr z14.d, [z22.d, z22.d, lsl #1]
  adr z17.d, [z21.d, z21.d, lsl #3]
  zip1 v16.2d, v27.2d, v28.2d
  zip1 v6.16b, v1.16b, v4.16b
  adr z9.d, [z26.d, z26.d, lsl #1]
  zip1 v23.2d, v11.2d, v13.2d
  adr z20.d, [z29.d, z29.d, lsl #3]
  zip2 v22.16b, v1.16b, v4.16b
  adr z21.d, [z31.d, z31.d, lsl #1]
  zip1 v27.2d, v14.2d, v17.2d
  adr z28.d, [z30.d, z30.d, lsl #3]
  zip1 v26.16b, v7.16b, v18.16b
  adr z11.d, [z5.d, z5.d, lsl #1]
  adr z13.d, [z3.d, z3.d, lsl #3]
  zip1 v29.2d, v9.2d, v20.2d
  zip2 v1.16b, v7.16b, v18.16b
  adr z4.d, [z8.d, z8.d, lsl #1]
  adr z31.d, [z19.d, z19.d, lsl #3]
  zip1 v14.2d, v21.2d, v28.2d
  adr z17.d, [z25.d, z25.d, lsl #3]
  adr z30.d, [z10.d, z10.d, lsl #1]
  zip1 v5.2d, v11.2d, v13.2d
  adr z3.d, [z12.d, z12.d, lsl #3]
  zip1 v9.16b, v24.16b, v0.16b
  adr z20.d, [z2.d, z2.d, lsl #1]
  zip1 v7.2d, v4.2d, v31.2d
  zip2 v18.16b, v24.16b, v0.16b
  zip1 v8.16b, v15.16b, v16.16b
  zip1 v19.2d, v30.2d, v17.2d
  zip2 v21.16b, v15.16b, v16.16b
  zip1 v28.16b, v23.16b, v27.16b
  zip2 v25.16b, v23.16b, v27.16b
  zip1 v10.2d, v20.2d, v3.2d
  zip1 v11.16b, v29.16b, v14.16b
  zip2 v13.16b, v29.16b, v14.16b
  zip1 v12.16b, v5.16b, v7.16b
  zip1 v2.8h, v6.8h, v26.8h
  zip1 v4.8h, v9.8h, v8.8h
  zip2 v31.16b, v5.16b, v7.16b
  zip2 v24.8h, v6.8h, v26.8h
  zip1 v0.16b, v19.16b, v10.16b
  zip2 v30.16b, v19.16b, v10.16b
  zip2 v17.8h, v9.8h, v8.8h
  zip1 v15.8h, v28.8h, v11.8h
  zip2 v16.8h, v28.8h, v11.8h
  zip1 v23.4s, v2.4s, v4.4s
  zip2 v27.4s, v2.4s, v4.4s
  zip1 v20.8h, v22.8h, v1.8h
  zip1 v3.8h, v12.8h, v0.8h
  zip2 v29.8h, v12.8h, v0.8h
  zip1 v14.4s, v24.4s, v17.4s
  zip2 v5.4s, v24.4s, v17.4s
  zip2 v7.8h, v22.8h, v1.8h
  zip1 v6.8h, v18.8h, v21.8h
  zip2 v26.8h, v18.8h, v21.8h
  zip1 v19.8h, v25.8h, v13.8h
  zip1 v10.4s, v15.4s, v3.4s
  zip2 v9.4s, v15.4s, v3.4s
  zip1 v8.4s, v16.4s, v29.4s
  zip2 v28.4s, v16.4s, v29.4s
  zip2 v11.8h, v25.8h, v13.8h
  ldr d2, [x1, #2048]
  zip1 v4.8h, v31.8h, v30.8h
  zip2 v12.8h, v31.8h, v30.8h
  zip1 v0.4s, v20.4s, v6.4s
  zip1 v24.2d, v23.2d, v10.2d
  ldr d17, [x1, #2112]
  ldr d22, [x1, #2176]
  zip2 v1.2d, v23.2d, v10.2d
  zip1 v18.2d, v27.2d, v9.2d
  zip2 v21.2d, v27.2d, v9.2d
  zip1 v15.2d, v14.2d, v8.2d
  ldr d3, [x1, #2240]
  ldr d16, [x1, #2304]
  zip2 v29.2d, v14.2d, v8.2d
  zip1 v25.2d, v5.2d, v28.2d
  zip2 v13.2d, v5.2d, v28.2d
  zip2 v31.4s, v20.4s, v6.4s
  str q24, [x28, #2048]
  ldr d30, [x1, #2368]
  zip1 v23.4s, v19.4s, v4.4s
  zip2 v10.4s, v19.4s, v4.4s
  zip1 v27.4s, v7.4s, v26.4s
  str q1, [x28, #2080]
  zip2 v9.4s, v7.4s, v26.4s
  str q18, [x28, #2112]
  zip1 v14.4s, v11.4s, v12.4s
  zip2 v8.4s, v11.4s, v12.4s
  str q21, [x28, #2144]
  str q15, [x28, #2176]
  ldr d5, [x1, #2432]
  ldr d28, [x1, #2496]
  zip1 v20.2d, v0.2d, v23.2d
  zip2 v6.2d, v0.2d, v23.2d
  zip1 v24.2d, v31.2d, v10.2d
  zip2 v19.2d, v31.2d, v10.2d
  str q29, [x28, #2208]
  str q25, [x28, #2240]
  zip1 v4.2d, v27.2d, v14.2d
  zip2 v1.2d, v27.2d, v14.2d
  str q13, [x28, #2272]
  zip1 v7.2d, v9.2d, v8.2d
  ldr d26, [x1, #2560]
  ldr d18, [x1, #2624]
  str q20, [x28, #2304]
  str q6, [x28, #2336]
  ldr d11, [x1, #2752]
  zip2 v12.2d, v9.2d, v8.2d
  ldr d21, [x1, #2688]
  ldr d15, [x1, #2880]
  str q24, [x28, #2368]
  str q19, [x28, #2400]
  adr z0.d, [z2.d, z2.d, lsl #3]
  ldr d23, [x1, #2816]
  ldr d31, [x1, #2944]
  ldr d10, [x1, #3008]
  str q4, [x28, #2432]
  str q1, [x28, #2464]
  ldr d29, [x1, #3072]
  ldr d25, [x1, #3136]
  adr z27.d, [z17.d, z17.d, lsl #1]
  adr z14.d, [z3.d, z3.d, lsl #1]
  adr z13.d, [z22.d, z22.d, lsl #3]
  str q7, [x28, #2496]
  ldr d20, [x1, #3200]
  str q12, [x28, #2528]
  ldr d6, [x1, #3264]
  adr z9.d, [z30.d, z30.d, lsl #1]
  adr z8.d, [z16.d, z16.d, lsl #3]
  ldr d24, [x1, #3328]
  ldr d19, [x1, #3392]
  adr z2.d, [z5.d, z5.d, lsl #3]
  zip1 v4.2d, v27.2d, v0.2d
  adr z1.d, [z28.d, z28.d, lsl #1]
  zip1 v17.2d, v14.2d, v13.2d
  ldr d3, [x1, #3456]
  ldr d22, [x1, #3520]
  adr z7.d, [z18.d, z18.d, lsl #1]
  adr z12.d, [z26.d, z26.d, lsl #3]
  ldr d30, [x1, #3584]
  zip1 v16.2d, v9.2d, v8.2d
  adr z5.d, [z11.d, z11.d, lsl #1]
  adr z27.d, [z21.d, z21.d, lsl #3]
  ldr d0, [x1, #3648]
  zip1 v28.2d, v1.2d, v2.2d
  ldr d14, [x1, #3712]
  adr z13.d, [z15.d, z15.d, lsl #1]
  adr z18.d, [z23.d, z23.d, lsl #3]
  adr z26.d, [z10.d, z10.d, lsl #1]
  ldr d9, [x1, #3776]
  zip1 v8.2d, v7.2d, v12.2d
  ldr d11, [x1, #3840]
  ldr d21, [x1, #3904]
  zip1 v1.2d, v5.2d, v27.2d
  adr z2.d, [z31.d, z31.d, lsl #3]
  adr z15.d, [z25.d, z25.d, lsl #1]
  adr z23.d, [z29.d, z29.d, lsl #3]
  ldr d10, [x1, #3968]
  ldr d7, [x1, #4032]
  adr z12.d, [z6.d, z6.d, lsl #1]
  adr z5.d, [z20.d, z20.d, lsl #3]
  zip1 v27.2d, v13.2d, v18.2d
  zip1 v31.16b, v4.16b, v17.16b
  adr z25.d, [z19.d, z19.d, lsl #1]
  adr z29.d, [z24.d, z24.d, lsl #3]
  zip1 v6.2d, v26.2d, v2.2d
  zip1 v20.2d, v15.2d, v23.2d
  adr z13.d, [z22.d, z22.d, lsl #1]
  adr z18.d, [z3.d, z3.d, lsl #3]
  zip1 v19.2d, v12.2d, v5.2d
  adr z24.d, [z30.d, z30.d, lsl #3]
  zip1 v26.2d, v25.2d, v29.2d
  adr z2.d, [z0.d, z0.d, lsl #1]
  zip2 v15.16b, v4.16b, v17.16b
  adr z23.d, [z14.d, z14.d, lsl #3]
  zip1 v22.2d, v13.2d, v18.2d
  adr z3.d, [z9.d, z9.d, lsl #1]
  adr z12.d, [z11.d, z11.d, lsl #3]
  zip1 v5.16b, v16.16b, v28.16b
  adr z30.d, [z21.d, z21.d, lsl #1]
  zip1 v25.2d, v2.2d, v24.2d
  adr z29.d, [z10.d, z10.d, lsl #3]
  adr z0.d, [z7.d, z7.d, lsl #1]
  zip2 v4.16b, v16.16b, v28.16b
  zip1 v17.2d, v3.2d, v23.2d
  zip1 v14.16b, v8.16b, v1.16b
  zip2 v13.16b, v8.16b, v1.16b
  zip1 v18.2d, v30.2d, v12.2d
  zip1 v9.16b, v27.16b, v6.16b
  zip2 v11.16b, v27.16b, v6.16b
  zip1 v21.2d, v0.2d, v29.2d
  zip1 v2.16b, v20.16b, v19.16b
  zip2 v24.16b, v20.16b, v19.16b
  zip1 v10.16b, v26.16b, v22.16b
  zip2 v7.16b, v26.16b, v22.16b
  zip1 v16.16b, v25.16b, v17.16b
  zip2 v28.16b, v25.16b, v17.16b
  zip1 v3.8h, v31.8h, v5.8h
  zip1 v23.16b, v18.16b, v21.16b
  zip2 v8.8h, v31.8h, v5.8h
  zip2 v1.16b, v18.16b, v21.16b
  zip1 v30.8h, v14.8h, v9.8h
  zip2 v12.8h, v14.8h, v9.8h
  zip1 v27.8h, v2.8h, v10.8h
  zip2 v6.8h, v2.8h, v10.8h
  zip1 v0.8h, v15.8h, v4.8h
  zip1 v29.8h, v16.8h, v23.8h
  zip2 v20.8h, v15.8h, v4.8h
  zip2 v19.8h, v16.8h, v23.8h
  zip1 v26.4s, v3.4s, v30.4s
  zip2 v22.4s, v3.4s, v30.4s
  zip1 v25.4s, v8.4s, v12.4s
  zip2 v17.4s, v8.4s, v12.4s
  zip1 v31.8h, v13.8h, v11.8h
  zip1 v5.4s, v27.4s, v29.4s
  zip2 v18.8h, v13.8h, v11.8h
  zip2 v21.4s, v27.4s, v29.4s
  zip1 v14.4s, v6.4s, v19.4s
  zip2 v9.4s, v6.4s, v19.4s
  zip1 v2.8h, v24.8h, v7.8h
  zip1 v10.8h, v28.8h, v1.8h
  zip1 v15.2d, v26.2d, v5.2d
  zip2 v4.2d, v26.2d, v5.2d
  zip2 v16.8h, v24.8h, v7.8h
  zip2 v23.8h, v28.8h, v1.8h
  zip1 v3.2d, v22.2d, v21.2d
  zip2 v30.2d, v22.2d, v21.2d
  zip1 v8.2d, v25.2d, v14.2d
  zip2 v12.2d, v25.2d, v14.2d
  zip1 v13.4s, v0.4s, v31.4s
  zip1 v11.4s, v2.4s, v10.4s
  str q15, [x28, #2064]
  str q4, [x28, #2096]
  zip1 v27.2d, v17.2d, v9.2d
  zip2 v29.2d, v17.2d, v9.2d
  zip2 v6.4s, v0.4s, v31.4s
  zip2 v19.4s, v2.4s, v10.4s
  str q3, [x28, #2128]
  str q30, [x28, #2160]
  zip1 v26.4s, v20.4s, v18.4s
  zip1 v5.2d, v13.2d, v11.2d
  zip2 v24.2d, v13.2d, v11.2d
  zip1 v7.4s, v16.4s, v23.4s
  str q8, [x28, #2192]
  str q12, [x28, #2224]
  zip2 v28.4s, v20.4s, v18.4s
  zip2 v1.4s, v16.4s, v23.4s
  zip1 v22.2d, v6.2d, v19.2d
  zip2 v21.2d, v6.2d, v19.2d
  str q27, [x28, #2256]
  str q29, [x28, #2288]
  zip1 v25.2d, v26.2d, v7.2d
  zip2 v14.2d, v26.2d, v7.2d
  str q5, [x28, #2320]
  str q24, [x28, #2352]
  zip1 v15.2d, v28.2d, v1.2d
  zip2 v4.2d, v28.2d, v1.2d
  str q22, [x28, #2384]
  str q21, [x28, #2416]
  str q25, [x28, #2448]
  str q14, [x28, #2480]
  str q15, [x28, #2512]
  str q4, [x28, #2544]
  sub x27, x28, #64
Lm_times384s_sixteen:
  ldr q0, [x27, #3488]
  ldr q1, [x27, #3552]
  ldr q2, [x28, #2048]
  ldr q3, [x28, #2064]
  ldr q4, [x28, #2080]
  ldr q5, [x28, #2096]
  ldr q6, [x28, #2112]
  ldr q7, [x28, #2128]
  ldr q8, [x28, #2144]
  ldr q9, [x28, #2160]
  ldr q10, [x28, #2176]
  ldr q11, [x28, #2192]
  ldr q12, [x28, #2208]
  ldr q13, [x28, #2224]
  ldr q14, [x28, #2240]
  ldr q15, [x28, #2256]
  ldr q16, [x28, #2272]
  ldr q17, [x28, #2304]
  ldr q18, [x28, #2320]
  ldr q19, [x28, #2288]
  tbl v20.16b, {v2.16b}, v0.16b
  tbl v21.16b, {v3.16b}, v1.16b
  ldr q22, [x28, #2336]
  ldr q23, [x28, #2352]
  ldr q24, [x27]
  tbl v25.16b, {v4.16b}, v0.16b
  tbl v26.16b, {v5.16b}, v1.16b
  ldr q27, [x28, #2368]
  tbl v28.16b, {v6.16b}, v0.16b
  tbl v29.16b, {v7.16b}, v1.16b
  tbl v30.16b, {v8.16b}, v0.16b
  ldr q31, [x28, #2384]
  ldr q2, [x28, #2400]
  ldr q3, [x28, #2416]
  tbl v4.16b, {v9.16b}, v1.16b
  orr v5.16b, v20.16b, v21.16b
  tbl v6.16b, {v10.16b}, v0.16b
  tbl v7.16b, {v11.16b}, v1.16b
  ldr q8, [x28, #2432]
  ldr q9, [x28, #2448]
  orr v20.16b, v25.16b, v26.16b
  orr v21.16b, v28.16b, v29.16b
  tbl v10.16b, {v12.16b}, v0.16b
  tbl v11.16b, {v13.16b}, v1.16b
  ldr q25, [x28, #2464]
  ldr q26, [x28, #2480]
  orr v28.16b, v30.16b, v4.16b
  tbl v29.16b, {v14.16b}, v0.16b
  tbl v12.16b, {v15.16b}, v1.16b
  orr v13.16b, v6.16b, v7.16b
  ldr q30, [x28, #2496]
  ldr q4, [x28, #2512]
  tbl v14.16b, {v17.16b}, v0.16b
  tbl v15.16b, {v18.16b}, v1.16b
  tbl v6.16b, {v16.16b}, v0.16b
  tbl v7.16b, {v19.16b}, v1.16b
  ldr q17, [x28, #2528]
  ldr q18, [x28, #2544]
  tbl v16.16b, {v22.16b}, v0.16b
  tbl v19.16b, {v23.16b}, v1.16b
  orr v22.16b, v10.16b, v11.16b
  orr v23.16b, v29.16b, v12.16b
  orr v10.16b, v14.16b, v15.16b
  orr v11.16b, v6.16b, v7.16b
  tbl v29.16b, {v27.16b}, v0.16b
  tbl v12.16b, {v31.16b}, v1.16b
  orr v14.16b, v16.16b, v19.16b
  tbl v15.16b, {v2.16b}, v0.16b
  tbl v6.16b, {v3.16b}, v1.16b
  zip1 v7.16b, v5.16b, v20.16b
  eor v27.16b, v10.16b, v24.16b
  orr v31.16b, v29.16b, v12.16b
  tbl v16.16b, {v8.16b}, v0.16b
  tbl v19.16b, {v9.16b}, v1.16b
  eor v2.16b, v14.16b, v24.16b
  orr v3.16b, v15.16b, v6.16b
  tbl v10.16b, {v25.16b}, v0.16b
  zip2 v29.16b, v5.16b, v20.16b
  tbl v12.16b, {v26.16b}, v1.16b
  tbl v8.16b, {v30.16b}, v0.16b
  tbl v9.16b, {v4.16b}, v1.16b
  tbl v14.16b, {v17.16b}, v0.16b
  tbl v15.16b, {v18.16b}, v1.16b
  eor v6.16b, v31.16b, v24.16b
  orr v25.16b, v16.16b, v19.16b
  eor v5.16b, v3.16b, v24.16b
  zip1 v20.16b, v21.16b, v28.16b
  zip2 v26.16b, v21.16b, v28.16b
  orr v30.16b, v10.16b, v12.16b
  orr v4.16b, v8.16b, v9.16b
  orr v17.16b, v14.16b, v15.16b
  eor v0.16b, v25.16b, v24.16b
  zip1 v18.16b, v13.16b, v22.16b
  zip2 v1.16b, v13.16b, v22.16b
  zip1 v31.16b, v23.16b, v11.16b
  eor v16.16b, v30.16b, v24.16b
  zip2 v19.16b, v23.16b, v11.16b
  eor v3.16b, v4.16b, v24.16b
  eor v21.16b, v17.16b, v24.16b
  zip1 v28.16b, v27.16b, v2.16b
  zip2 v10.16b, v27.16b, v2.16b
  zip1 v12.16b, v6.16b, v5.16b
  zip2 v8.16b, v6.16b, v5.16b
  zip1 v9.16b, v0.16b, v16.16b
  zip2 v14.16b, v0.16b, v16.16b
  zip1 v15.8h, v7.8h, v20.8h
  zip1 v25.16b, v3.16b, v21.16b
  zip2 v13.8h, v7.8h, v20.8h
  zip1 v22.8h, v18.8h, v31.8h
  zip2 v30.8h, v18.8h, v31.8h
  zip1 v23.8h, v28.8h, v12.8h
  zip2 v11.16b, v3.16b, v21.16b
  zip2 v4.8h, v28.8h, v12.8h
  zip1 v17.8h, v29.8h, v26.8h
  zip1 v24.8h, v9.8h, v25.8h
  zip1 v27.4s, v15.4s, v22.4s
  zip2 v2.4s, v15.4s, v22.4s
  zip1 v6.4s, v13.4s, v30.4s
  zip2 v5.4s, v13.4s, v30.4s
  zip2 v0.8h, v9.8h, v25.8h
  zip2 v16.8h, v29.8h, v26.8h
  zip1 v7.8h, v1.8h, v19.8h
  zip1 v20.4s, v23.4s, v24.4s
  zip2 v18.8h, v1.8h, v19.8h
  zip1 v31.8h, v10.8h, v8.8h
  zip2 v3.8h, v10.8h, v8.8h
  zip2 v21.4s, v23.4s, v24.4s
  zip1 v28.8h, v14.8h, v11.8h
  zip1 v12.4s, v4.4s, v0.4s
  zip1 v15.2d, v27.2d, v20.2d
  zip2 v22.2d, v27.2d, v20.2d
  zip2 v13.4s, v4.4s, v0.4s
  zip2 v30.8h, v14.8h, v11.8h
  zip1 v9.2d, v2.2d, v21.2d
  zip2 v25.2d, v2.2d, v21.2d
  zip1 v29.4s, v17.4s, v7.4s
  zip1 v26.4s, v31.4s, v28.4s
  zip1 v1.2d, v6.2d, v12.2d
  zip2 v19.2d, v6.2d, v12.2d
  str q15, [x0, #0]
  str q22, [x0, #128]
  zip2 v10.4s, v17.4s, v7.4s
  zip1 v8.2d, v5.2d, v13.2d
  zip2 v23.2d, v5.2d, v13.2d
  zip2 v24.4s, v31.4s, v28.4s
  str q9, [x0, #256]
  str q25, [x0, #384]
  zip1 v27.2d, v29.2d, v26.2d
  zip2 v20.2d, v29.2d, v26.2d
  zip1 v4.4s, v16.4s, v18.4s
  zip1 v0.4s, v3.4s, v30.4s
  str q1, [x0, #512]
  str q19, [x0, #640]
  zip2 v14.4s, v16.4s, v18.4s
  zip2 v11.4s, v3.4s, v30.4s
  zip1 v2.2d, v10.2d, v24.2d
  zip2 v21.2d, v10.2d, v24.2d
  str q8, [x0, #768]
  str q23, [x0, #896]
  zip1 v6.2d, v4.2d, v0.2d
  zip2 v12.2d, v4.2d, v0.2d
  str q27, [x0, #1024]
  str q20, [x0, #1152]
  zip1 v15.2d, v14.2d, v11.2d
  zip2 v22.2d, v14.2d, v11.2d
  str q2, [x0, #1280]
  str q21, [x0, #1408]
  str q6, [x0, #1536]
  str q12, [x0, #1664]
  str q15, [x0, #1792]
  str q22, [x0, #1920]
  add x0, x0, #2048
  add x27, x27, #16
  sub x4, x28, x27
  cbnz x4, Lm_times384s_sixteen
  sub x0, x0, #2, lsl #12
Lm_times384s_limb_end:
  add x1, x1, #8
  add x0, x0, #16
  sub x3, x3, #1
  cbnz x3, Lm_times384s_limb
Lm_times384s_start:
  sub x3, x1, #64
  sub x1, x0, #128
  add x0, x28, #4080
  ldp q0, q1, [x1, #96]
  ldp q2, q3, [x1, #64]
  ldp q4, q5, [x1, #32]
  ldp q6, q7, [x1, #0]
  zip1 v8.2d, v4.2d, v5.2d
  zip1 v9.2d, v2.2d, v3.2d
  zip1 v10.2d, v0.2d, v1.2d
  zip1 v11.2d, v6.2d, v7.2d
  zip2 v12.2d, v4.2d, v5.2d
  zip2 v13.2d, v6.2d, v7.2d
  zip2 v14.2d, v2.2d, v3.2d
  zip2 v15.2d, v0.2d, v1.2d
  add x2, x3, #0
  stp q11, q8, [x2, #0]
  stp q9, q10, [x2, #32]
  add x4, x3, #64
  stp q13, q12, [x4, #0]
  stp q14, q15, [x4, #32]
FASTP_ADR x27, Lm_times384s_list1
  bl Lm_times384s_run
  add x2, x3, #128
  add x4, x3, #128
  ldp q0, q1, [x2, #0]
  ldp q2, q3, [x4, #0]
  ldp q4, q5, [x2, #32]
  ldp q6, q7, [x4, #32]
  add x5, x3, #192
  add x6, x3, #192
  ldp q8, q9, [x5, #0]
  ldp q10, q11, [x6, #0]
  ldp q12, q13, [x5, #32]
  ldp q14, q15, [x6, #32]
  add x7, x3, #256
  add x8, x3, #256
  ldp q16, q17, [x7, #0]
  ldp q18, q19, [x8, #0]
  add x9, x3, #320
  ldp q20, q21, [x7, #32]
  ldp q22, q23, [x8, #32]
  zip1 v24.2d, v0.2d, v2.2d
  zip2 v25.2d, v0.2d, v2.2d
  add x10, x3, #320
  ldp q26, q27, [x9, #0]
  ldp q28, q29, [x10, #0]
  ldp q30, q31, [x9, #32]
  zip1 v0.2d, v1.2d, v3.2d
  zip2 v2.2d, v1.2d, v3.2d
  zip1 v1.2d, v4.2d, v6.2d
  zip2 v3.2d, v4.2d, v6.2d
  zip1 v4.2d, v5.2d, v7.2d
  zip2 v6.2d, v5.2d, v7.2d
  stp q24, q25, [x0, #320]
  ldp q5, q7, [x10, #32]
  stp q0, q2, [x0, #352]
  zip1 v24.2d, v8.2d, v10.2d
  zip2 v25.2d, v8.2d, v10.2d
  zip1 v0.2d, v9.2d, v11.2d
  zip2 v2.2d, v9.2d, v11.2d
  stp q1, q3, [x0, #384]
  stp q4, q6, [x0, #416]
  zip1 v8.2d, v12.2d, v14.2d
  zip2 v10.2d, v12.2d, v14.2d
  zip1 v9.2d, v13.2d, v15.2d
  zip2 v11.2d, v13.2d, v15.2d
  stp q24, q25, [x0, #448]
  zip1 v1.2d, v16.2d, v18.2d
  zip2 v3.2d, v16.2d, v18.2d
  zip1 v4.2d, v17.2d, v19.2d
  stp q0, q2, [x0, #480]
  zip2 v6.2d, v17.2d, v19.2d
  stp q8, q10, [x0, #512]
  zip1 v12.2d, v20.2d, v22.2d
  zip2 v14.2d, v20.2d, v22.2d
  zip1 v13.2d, v21.2d, v23.2d
  stp q9, q11, [x0, #544]
  zip2 v15.2d, v21.2d, v23.2d
  stp d1, d3, [x0, #128]
  zip1 v24.2d, v26.2d, v28.2d
  zip2 v25.2d, v26.2d, v28.2d
  zip1 v16.2d, v27.2d, v29.2d
  stp d4, d6, [x0, #144]
  zip2 v18.2d, v27.2d, v29.2d
  stp d12, d14, [x0, #160]
  stp d13, d15, [x0, #176]
  zip1 v0.2d, v30.2d, v5.2d
  zip2 v2.2d, v30.2d, v5.2d
  zip1 v17.2d, v31.2d, v7.2d
  zip2 v19.2d, v31.2d, v7.2d
  stp d24, d25, [x0, #0]
  stp d16, d18, [x0, #16]
  stp d0, d2, [x0, #32]
  stp d17, d19, [x0, #48]
Lm_times384s_started:
  sub x27, x28, #63
Lm_times384s_digit:
  add x1, x1, #128
  mov x3, #5
  .p2align 5
Lm_times384s_double:
  ldp q0, q1, [x0, #384]
  mul z2.d, z1.d, z1.d
  mul z3.d, z0.d, z0.d
  ldp q4, q5, [x0, #416]
  add v6.2d, v5.2d, v5.2d
  shl v7.2d, v4.2d, #12
  sqrdmulh z8.d, z7.d, z6.d
  ldp q9, q10, [x0, #352]
  ldp q11, q12, [x0, #320]
  mla z3.d, p0/m, z9.d, z9.d
  add v13.2d, v4.2d, v4.2d
  mla z2.d, p0/m, z0.d, z13.d
  ldp x2, x4, [x0, #48]
  shl v14.2d, v1.2d, #12
  sqrdmulh z15.d, z14.d, z1.d
  add v16.2d, v1.2d, v1.2d
  mul z17.d, z0.d, z16.d
  shl v18.2d, v0.2d, #12
  mul z19.d, z4.d, z6.d
  mul z20.d, z4.d, z4.d
  shl v21.2d, v10.2d, #12
  sqrdmulh z22.d, z7.d, z4.d
  sqrdmulh z23.d, z14.d, z13.d
  ldr x5, [x0, #440]
  mul z24.d, z5.d, z5.d
  sqrdmulh z25.d, z18.d, z16.d
  sub v26.2d, v10.2d, v5.2d
  shl v27.2d, v9.2d, #12
  sqrdmulh z28.d, z18.d, z0.d
  shl v29.2d, v5.2d, #12
  sqrdmulh z30.d, z29.d, z5.d
  shl v31.2d, v30.2d, #51
  mul z7.d, z1.d, z13.d
  mla z20.d, p0/m, z1.d, z6.d
  shl v16.2d, v11.2d, #12
  sqrdmulh z29.d, z16.d, z11.d
  sub v31.2d, v24.2d, v31.2d
  adr z31.d, [z31.d, z8.d, lsl #3]
  sqrdmlah z15.d, z18.d, z13.d
  mul z13.d, z11.d, z11.d
  mla z2.d, p0/m, z10.d, z10.d
  sqrdmlah z23.d, z18.d, z6.d
  sqrdmlah z22.d, z14.d, z6.d
  mla z7.d, p0/m, z0.d, z6.d
  stp q24, q30, [x28, #160]
  sqrdmlah z15.d, z21.d, z10.d
  shl v18.2d, v22.2d, #51
  sub v14.2d, v9.2d, v4.2d
  add v6.2d, v12.2d, v12.2d
  shl v24.2d, v8.2d, #51
  sub v21.2d, v19.2d, v24.2d
  sub v24.2d, v5.2d, v10.2d
  stp q19, q8, [x28, #128]
  shl v5.2d, v30.2d, #3
  add v19.2d, v10.2d, v10.2d
  shl v8.2d, v12.2d, #12
  stp q31, q5, [x28, #32]
  sqrdmlah z25.d, z27.d, z19.d
  sub v30.2d, v0.2d, v11.2d
  mul z10.d, z12.d, z12.d
  sqrdmlah z28.d, z27.d, z9.d
  sub v31.2d, v1.2d, v12.2d
  adr z5.d, [z21.d, z22.d, lsl #3]
  sub v27.2d, v20.2d, v18.2d
  stp q20, q22, [x28, #96]
  sub v21.2d, v4.2d, v9.2d
  sqrdmulh z18.d, z8.d, z12.d
  stp q14, q21, [x28, #256]
  sub v20.2d, v11.2d, v0.2d
  ldr x6, [x0, #392]
  add x7, x6, x6
  add v22.2d, v9.2d, v9.2d
  mla z17.d, p0/m, z9.d, z19.d
  ldp q4, q14, [x28, #96]
  ldp q21, q0, [x28, #128]
  mla z10.d, p0/m, z11.d, z22.d
  sqrdmulh z9.d, z16.d, z6.d
  sub v1.2d, v12.2d, v1.2d
  stp q1, q31, [x28, #224]
  stp q26, q24, [x28, #288]
  mul z1.d, z11.d, z6.d
  sqrdmlah z28.d, z8.d, z19.d
  mla z3.d, p0/m, z12.d, z19.d
  add v31.2d, v28.2d, v14.2d
  add v26.2d, v17.2d, v21.2d
  ldp q24, q6, [x28, #160]
  shl v14.2d, v29.2d, #51
  sqrdmlah z18.d, z16.d, z22.d
  add x8, x5, x5
  sqrdmulh z21.d, z8.d, z22.d
  stp q7, q23, [x28, #64]
  ldp q8, q7, [x28, #224]
  sqrdmlah z21.d, z16.d, z19.d
  adr z16.d, [z27.d, z23.d, lsl #3]
  stp q20, q30, [x28, #192]
  mul z27.d, z12.d, z22.d
  mla z27.d, p0/m, z11.d, z19.d
  ldp q23, q20, [x28, #192]
  shl v30.2d, v23.2d, #12
  add v12.2d, v3.2d, v4.2d
  add v22.2d, v3.2d, v13.2d
  ldr x9, [x0, #424]
  add x10, x9, x9
  add v11.2d, v2.2d, v24.2d
  lsl x11, x2, #12
  shl v19.2d, v18.2d, #51
  sub x12, x10, x7
  sub v4.2d, v10.2d, v19.2d
  add v3.2d, v28.2d, v29.2d
  mla z22.d, p0/m, z23.d, z20.d
  sqrdmlah z3.d, z30.d, z20.d
  stp q16, q5, [x28, #0]
  ldp q24, q19, [x28, #288]
  sub v28.2d, v13.2d, v14.2d
  shl v20.2d, v24.2d, #12
  add v16.2d, v15.2d, v6.2d
  ldr x13, [x0, #408]
  add v5.2d, v2.2d, v10.2d
  shl v13.2d, v9.2d, #51
  sqrdmlah z16.d, z20.d, z19.d
  add v14.2d, v17.2d, v1.2d
  add v6.2d, v25.2d, v0.2d
  mla z5.d, p0/m, z8.d, z7.d
  add v2.2d, v7.2d, v7.2d
  shl v10.2d, v8.2d, #12
  ldp q20, q17, [x28, #256]
  mla z11.d, p0/m, z24.d, z19.d
  ldp q0, q24, [x28, #64]
  add v0.2d, v27.2d, v0.2d
  add v24.2d, v21.2d, v24.2d
  sub v1.2d, v1.2d, v13.2d
  add v13.2d, v17.2d, v17.2d
  add v15.2d, v15.2d, v18.2d
  smulh x14, x11, x8
  add v25.2d, v25.2d, v9.2d
  add v19.2d, v19.2d, v19.2d
  mla z0.d, p0/m, z8.d, z13.d
  lsl x15, x4, #12
  sqrdmlah z15.d, z10.d, z7.d
  smulh x16, x15, x8
  sqrdmlah z24.d, z10.d, z13.d
  ldp x17, x19, [x0, #32]
  sqrdmlah z15.d, z30.d, z13.d
  lsl x20, x19, #12
  add x21, x13, x13
  smulh x22, x11, x10
  smulh x23, x20, x21
  lsl x24, x17, #12
  adr z7.d, [z1.d, z29.d, lsl #3]
  stp q28, q7, [x28, #320]
  shl v1.2d, v21.2d, #51
  sqrdmlah z24.d, z30.d, z19.d
  sqrdmlah z25.d, z30.d, z2.d
  smulh x25, x15, x10
  mla z14.d, p0/m, z23.d, z2.d
  ldp q29, q28, [x28, #64]
  sub x26, x19, x4
  lsl x30, x26, #12
  shl v7.2d, v15.2d, #51
  smulh x6, x24, x7
  mul x5, x4, x8
  mla z0.d, p0/m, z23.d, z19.d
  shl v30.2d, v24.2d, #51
  shl v2.2d, v20.2d, #12
  mul x9, x4, x10
  add x13, x25, x14
  adr z4.d, [z4.d, z9.d, lsl #3]
  madd x11, x2, x8, x9
  shl v9.2d, v28.2d, #51
  mla z5.d, p0/m, z23.d, z13.d
  sub v28.2d, v0.2d, v30.2d
  sqrdmlah z6.d, z2.d, z19.d
  ldp d23, d13, [x0, #176]
  sub v0.2d, v27.2d, v1.2d
  sqrdmlah z31.d, z2.d, z17.d
  stp x11, x13, [x0, #-448]
  sub v30.2d, v5.2d, v7.2d
  ldp d27, d1, [x0, #144]
  add x15, x22, x23
  adr z2.d, [z30.d, z25.d, lsl #3]
  sub v5.2d, v2.2d, v23.2d
  mul x25, x19, x7
  shl v7.2d, v25.2d, #51
  sub x14, x17, x2
  ldp d30, d2, [x0, #160]
  adr z23.d, [z0.d, z18.d, lsl #3]
  stp q4, q23, [x28, #352]
  ldp q25, q0, [x28, #352]
  sub v18.2d, v14.2d, v7.2d
  madd x9, x17, x21, x25
  smulh x22, x24, x21
  mla z26.d, p0/m, z20.d, z19.d
  shl v4.2d, v16.2d, #51
  add x23, x15, x16
  mla z12.d, p0/m, z20.d, z17.d
  ldp q23, q14, [x28, #0]
  smulh x25, x20, x7
  shl v7.2d, v6.2d, #51
  sub v20.2d, v26.2d, v7.2d
  mul x24, x17, x7
  ldp q17, q26, [x28, #32]
  add v7.2d, v5.2d, v17.2d
  sub v5.2d, v14.2d, v26.2d
  sub v29.2d, v29.2d, v9.2d
  adr z9.d, [z28.d, z15.d, lsl #3]
  adr z28.d, [z29.d, z16.d, lsl #3]
  sub v15.2d, v11.2d, v4.2d
  add x20, x25, x22
  shl v29.2d, v3.2d, #51
  sub x25, x8, x21
  sub v16.2d, v22.2d, v29.2d
  sub v11.2d, v23.2d, v17.2d
  movi v4.2d, #0xffffffffffffffff
  add x22, x15, x6
  shl v22.2d, v26.2d, #32
  sub v29.2d, v9.2d, v13.2d
  adr z9.d, [z16.d, z21.d, lsl #3]
  adr z13.d, [z15.d, z6.d, lsl #3]
  smulh x15, x30, x12
  smulh x30, x30, x25
  ssra v13.2d, v26.2d, #16
  adr z16.d, [z18.d, z3.d, lsl #3]
  sqrdmlah z31.d, z10.d, z19.d
  mla z12.d, p0/m, z8.d, z19.d
  add v21.2d, v29.2d, v26.2d
  str x6, [x28, #1024]
  add x6, x13, x20
  sub v15.2d, v16.2d, v2.2d
  add x6, x6, x15
  add v6.2d, v15.2d, v14.2d
  adr z18.d, [z20.d, z31.d, lsl #3]
  ushr v3.2d, v4.2d, #16
  stp x5, x16, [x0, #-432]
  ldr x15, [x0, #344]
  add x15, x15, x15
  add x23, x23, x30
  mul x30, x2, x10
  add v10.2d, v18.2d, v26.2d
  str x9, [x28, #1040]
  add x9, x11, x9
  madd x9, x26, x12, x9
  add v8.2d, v21.2d, v14.2d
  sub x11, x11, x13, lsl #52
  str x20, [x28, #1056]
  sub x20, x5, x16, lsl #52
  sub v19.2d, v28.2d, v14.2d
  sub v29.2d, v13.2d, v23.2d
  madd x30, x19, x21, x30
  add v16.2d, v6.2d, v28.2d
  add x20, x20, x13, lsl #4
  sub v2.2d, v9.2d, v30.2d
  add x13, x30, x5
  add v15.2d, v7.2d, v23.2d
  ldr x5, [x0, #328]
  str x20, [x28, #1072]
  lsl x20, x14, #12
  madd x26, x26, x25, x13
  sub x13, x26, x23, lsl #52
  add v20.2d, v2.2d, v23.2d
  add v4.2d, v20.2d, v13.2d
  ldp q18, q26, [x28, #320]
  ssra v5.2d, v8.2d, #32
  trn1 v21.4s, v8.4s, v5.4s
  madd x9, x14, x25, x9
  smulh x25, x20, x25
  add x6, x6, x25
  add x25, x30, x24
  movi v14.16b, #0
  add x30, x5, x5
  and v6.16b, v22.16b, v3.16b
  sub v9.2d, v0.2d, v1.2d
  sub x5, x7, x30
  stp x9, x6, [x0, #-480]
  and v30.16b, v21.16b, v3.16b
  ldp x7, x9, [x0, #0]
  shl v7.2d, v31.2d, #51
  sub v2.2d, v12.2d, v7.2d
  shl v23.2d, v17.2d, #32
  adr z20.d, [z2.d, z24.d, lsl #3]
  sub x21, x21, x15
  ssra v11.2d, v15.2d, #32
  ssra v30.2d, v11.2d, #16
  trn1 v8.4s, v15.4s, v11.4s
  add v22.2d, v9.2d, v28.2d
  madd x14, x14, x12, x25
  ldp d0, d1, [x0, #128]
  sub v21.2d, v26.2d, v1.2d
  and v31.16b, v8.16b, v3.16b
  ssra v29.2d, v4.2d, #32
  str x24, [x28, #1088]
  ldp x25, x24, [x0, #16]
  sub x2, x25, x2
  sub x4, x24, x4
  ssra v19.2d, v16.2d, #32
  smulh x20, x20, x12
  add v12.2d, v10.2d, v6.2d
  ssra v12.2d, v17.2d, #16
  sub v7.2d, v12.2d, v28.2d
  add x12, x11, x23, lsl #4
  add v2.2d, v20.2d, v17.2d
  sub x11, x9, x19
  sub x19, x7, x17
  trn1 v24.4s, v4.4s, v29.4s
  ldr x17, [x0, #376]
  and v15.16b, v24.16b, v3.16b
  stp x19, x5, [x0, #-416]
  ldr x19, [x0, #360]
  mul x5, x9, x30
  ext v11.16b, v30.16b, v14.16b, #8
  add x13, x13, x6, lsl #4
  and v9.16b, v23.16b, v3.16b
  add x6, x19, x19
  sub x19, x10, x6
  stp x2, x19, [x0, #-384]
  add x10, x17, x17
  mul x2, x24, x10
  add v26.2d, v22.2d, v12.2d
  ssra v7.2d, v26.2d, #32
  stp x26, x23, [x0, #-464]
  sub x19, x8, x10
  add x17, x22, x20
  lsl x26, x25, #12
  smulh x23, x26, x6
  sub v1.2d, v25.2d, v27.2d
  add v8.2d, v21.2d, v12.2d
  lsl x8, x9, #12
  lsl x22, x7, #12
  smulh x20, x26, x10
  sub x26, x9, x24
  trn1 v10.4s, v16.4s, v19.4s
  ssra v31.2d, v19.2d, #16
  stp x13, x12, [x0, #-512]
  ext v6.16b, v31.16b, v14.16b, #8
  sub v28.2d, v31.2d, v6.2d
  stp x11, x21, [x0, #-400]
  sub x13, x7, x25
  mul x12, x24, x6
  mul x11, x25, x6
  sub v20.2d, v30.2d, v11.2d
  stp q28, q20, [x0, #672]
  stp x4, x19, [x0, #-368]
  lsl x21, x24, #12
  ldp q17, q4, [x0, #544]
  sub v24.2d, v18.2d, v0.2d
  smulh x4, x21, x6
  sub x19, x10, x15
  lsl x24, x16, #4
  ldr d23, [x0, #672]
  madd x16, x9, x15, x11
  smulh x9, x22, x30
  trn1 v22.4s, v26.4s, v7.4s
  ldr x11, [x28, #1072]
  stp x11, x24, [x0, #-496]
  smulh x11, x21, x10
  smulh x24, x8, x15
  add x21, x23, x24
  shl v25.2d, v17.2d, #2
  add v27.2d, v1.2d, v13.2d
  add x23, x21, x11
  madd x24, x25, x10, x12
  add x25, x4, x20
  ldp q21, q16, [x0, #672]
  add v19.2d, v2.2d, v9.2d
  ssra v19.2d, v5.2d, #16
  mov v25.d[0], v23.d[0]
  mul z31.d, z21.d, z25.d
  add v6.2d, v27.2d, v19.2d
  ldr x10, [x28, #1056]
  add x12, x10, x25
  and v30.16b, v10.16b, v3.16b
  smulh x4, x22, x15
  smulh x20, x8, x30
  add x10, x20, x4
  ldr x22, [x28, #1040]
  add x8, x22, x24
  ssra v15.2d, v7.2d, #16
  ext v11.16b, v15.16b, v14.16b, #8
  neg v28.2d, v12.2d
  shl v20.2d, v4.2d, #2
  sub v18.2d, v15.2d, v11.2d
  neg v0.2d, v19.2d
  add v26.2d, v24.2d, v19.2d
  ssra v0.2d, v26.2d, #32
  sub v17.2d, v19.2d, v13.2d
  mul z1.d, z16.d, z25.d
  ssra v30.2d, v29.2d, #16
  ext v2.16b, v30.16b, v14.16b, #8
  ssra v28.2d, v8.2d, #32
  sub v9.2d, v30.2d, v2.2d
  stp q18, q9, [x0, #640]
  trn1 v5.4s, v8.4s, v28.4s
  add x20, x14, x2
  ldr d23, [x0, #688]
  sub x4, x6, x30
  add x22, x17, x11
  mov v20.d[0], v23.d[0]
  mul z27.d, z16.d, z20.d
  ldr x14, [x28, #1024]
  add x6, x14, x23
  lsl x17, x26, #12
  ldr d10, [x0, #640]
  ssra v17.2d, v6.2d, #32
  ldp q7, q12, [x0, #640]
  smulh x11, x17, x19
  shl v4.2d, v12.2d, #12
  and v15.16b, v5.16b, v3.16b
  shl v11.2d, v16.2d, #12
  trn1 v24.4s, v6.4s, v17.4s
  and v19.16b, v24.16b, v3.16b
  ssra v19.2d, v28.2d, #16
  add x14, x16, x2
  sub v13.2d, v12.2d, v16.2d
  ldr x23, [x28, #1088]
  add x2, x23, x14
  trn1 v29.4s, v26.4s, v0.4s
  madd x23, x26, x19, x2
  sqrdmulh z30.d, z11.d, z25.d
  smulh x14, x17, x4
  ldr d2, [x0, #656]
  shl v18.2d, v21.2d, #12
  mul x2, x7, x30
  add x17, x16, x2
  and v9.16b, v22.16b, v3.16b
  madd x30, x13, x4, x17
  lsl x16, x13, #12
  sqrdmulh z8.d, z18.d, z25.d
  madd x17, x7, x15, x5
  smulh x7, x16, x4
  ssra v9.2d, v17.2d, #16
  add x15, x24, x17
  add x5, x25, x10
  ldp q23, q5, [x0, #512]
  add x24, x21, x9
  shl v6.2d, v5.2d, #2
  ssra v15.2d, v0.2d, #16
  and v24.16b, v29.16b, v3.16b
  add x25, x24, x7
  ext v28.16b, v9.16b, v14.16b, #8
  add x21, x6, x11
  add x24, x21, x9
  mov v6.d[0], v2.d[0]
  mla z31.d, p0/m, z12.d, z6.d
  sqrdmlah z8.d, z4.d, z6.d
  shl v26.2d, v23.2d, #2
  madd x7, x26, x4, x15
  smulh x6, x16, x19
  madd x11, x13, x19, x7
  add x26, x8, x17
  mov v26.d[0], v10.d[0]
  mla z1.d, p0/m, z21.d, z20.d
  add x4, x5, x14
  add x15, x4, x6
  sub x16, x11, x15, lsl #52
  mul z22.d, z12.d, z26.d
  sqrdmulh z17.d, z11.d, z20.d
  shl v5.2d, v17.2d, #51
  ext v0.16b, v15.16b, v14.16b, #8
  add v29.2d, v31.2d, v27.2d
  sqrdmlah z30.d, z18.d, z20.d
  ext v2.16b, v19.16b, v14.16b, #8
  sub x13, x2, x9, lsl #52
  sub v23.2d, v15.2d, v0.2d
  mla z22.d, p0/m, z7.d, z6.d
  mul z10.d, z7.d, z26.d
  ldp x19, x7, [x0, #-464]
  ext v11.16b, v24.16b, v14.16b, #8
  ldp x5, x14, [x0, #-368]
  ldp x4, x6, [x0, #-432]
  add x6, x22, x6
  add x19, x23, x19
  str x24, [x28, #1072]
  sub x24, x30, x25, lsl #52
  sqrdmulh z18.d, z4.d, z26.d
  shl v15.2d, v13.2d, #12
  str x26, [x28, #1056]
  add x26, x12, x10
  sub v0.2d, v20.2d, v6.2d
  shl v14.2d, v7.2d, #12
  add v4.2d, v1.2d, v22.2d
  add x30, x20, x30
  sub v9.2d, v9.2d, v28.2d
  sub x17, x17, x10, lsl #52
  add x24, x24, x10, lsl #4
  add x10, x23, x2
  ldp x23, x2, [x0, #-400]
  str x26, [x28, #1040]
  str x30, [x28, #1024]
  ldp x26, x30, [x0, #-448]
  mla z29.d, p0/m, z13.d, z0.d
  add x12, x12, x30
  str x12, [x28, #1088]
  ldp x30, x12, [x0, #-384]
  add x16, x16, x25, lsl #4
  sqrdmlah z18.d, z14.d, z6.d
  add x21, x21, x7
  sub v28.2d, v24.2d, v11.2d
  add v24.2d, v8.2d, v17.2d
  sqrdmlah z24.d, z15.d, z0.d
  mul x7, x30, x12
  add x17, x17, x9, lsl #4
  stp x13, x17, [x0, #-352]
  stp q28, q23, [x0, #576]
  ldr d11, [x0, #576]
  add v28.2d, v31.2d, v10.2d
  sub v23.2d, v19.2d, v2.2d
  ldp x9, x13, [x0, #-480]
  add x17, x22, x25
  stp q23, q9, [x0, #608]
  add x22, x20, x4
  lsl x25, x30, #12
  mul x20, x5, x14
  stp q27, q17, [x28, #544]
  madd x4, x23, x2, x7
  add x7, x4, x20
  add x11, x11, x9
  lsl x9, x5, #12
  sqrdmulh z31.d, z14.d, z26.d
  add x22, x22, x20
  sub v19.2d, v7.2d, v21.2d
  add x20, x8, x26
  shl v2.2d, v30.2d, #51
  smulh x8, x25, x12
  mul x26, x5, x12
  shl v23.2d, v17.2d, #3
  sub v9.2d, v25.2d, v26.2d
  sub v14.2d, v27.2d, v5.2d
  add x13, x15, x13
  str x15, [x28, #1104]
  str x22, [x28, #1120]
  ldp x15, x22, [x0, #-416]
  adr z17.d, [z14.d, z30.d, lsl #3]
  ldr d27, [x0, #608]
  stp x24, x16, [x0, #-336]
  lsl x24, x23, #12
  sub x16, x23, x5
  stp q17, q23, [x28, #416]
  mul x5, x15, x22
  smulh x25, x25, x14
  add v5.2d, v8.2d, v31.2d
  mla z4.d, p0/m, z13.d, z9.d
  stp q1, q30, [x28, #512]
  shl v14.2d, v19.2d, #12
  ldp q17, q23, [x0, #608]
  ldp q8, q13, [x0, #448]
  shl v8.2d, v8.2d, #2
  mov v8.d[0], v11.d[0]
  mla z28.d, p0/m, z19.d, z9.d
  sub v11.2d, v1.2d, v2.2d
  adr z1.d, [z11.d, z24.d, lsl #3]
  ldr d2, [x0, #592]
  str x13, [x28, #1136]
  sub x13, x15, x30
  str x10, [x28, #1152]
  smulh x10, x24, x22
  smulh x24, x24, x2
  add v11.2d, v30.2d, v18.2d
  sqrdmlah z11.d, z15.d, z9.d
  shl v30.2d, v13.2d, #2
  madd x30, x30, x14, x26
  mul x26, x23, x22
  madd x23, x15, x2, x26
  mla z4.d, p0/m, z19.d, z0.d
  stp q29, q24, [x28, #480]
  mov v30.d[0], v2.d[0]
  smulh x26, x9, x12
  shl v15.2d, v24.2d, #51
  add x8, x8, x24
  sub v13.2d, v29.2d, v15.2d
  add x24, x20, x30
  ldp q19, q2, [x0, #480]
  sqrdmlah z5.d, z14.d, z9.d
  sqrdmlah z11.d, z14.d, z0.d
  adr z24.d, [z13.d, z11.d, lsl #3]
  smulh x20, x9, x14
  sub x9, x12, x22
  shl v29.2d, v2.2d, #2
  add x12, x30, x23
  add x30, x8, x20
  shl v15.2d, v19.2d, #2
  add x6, x6, x20
  ldp q9, q14, [x0, #576]
  shl v0.2d, v14.2d, #12
  mov v15.d[0], v27.d[0]
  sqrdmulh z13.d, z0.d, z8.d
  lsl x20, x15, #12
  mul z2.d, z14.d, z8.d
  add x15, x4, x5
  add x4, x26, x25
  shl v19.2d, v23.2d, #12
  ldr d27, [x0, #624]
  stp q4, q11, [x28, #448]
  add x26, x19, x7
  smulh x25, x20, x22
  sub x19, x14, x2
  sub v4.2d, v26.2d, v8.2d
  sqrdmulh z11.d, z19.d, z15.d
  smulh x7, x20, x2
  add x22, x11, x12
  sub v26.2d, v9.2d, v7.2d
  mul z7.d, z23.d, z15.d
  add x14, x21, x30
  add x20, x8, x25
  add x2, x17, x20
  lsl x11, x13, #12
  mov v29.d[0], v27.d[0]
  mla z2.d, p0/m, z9.d, z30.d
  madd x12, x16, x9, x22
  madd x21, x16, x19, x26
  smulh x30, x11, x9
  ldp x8, x17, [x0, #-352]
  mul z27.d, z9.d, z8.d
  madd x20, x13, x19, x12
  ldr x22, [x28, #1056]
  add x26, x22, x23
  ldr x12, [x28, #1152]
  add x22, x12, x5
  stp q26, q4, [x28, #576]
  shl v26.2d, v17.2d, #12
  ldp x23, x12, [x0, #-480]
  sqrdmlah z11.d, z26.d, z29.d
  ldr x5, [x28, #1088]
  add x5, x5, x4
  add x10, x10, x7
  add x7, x4, x10
  mla z7.d, p0/m, z17.d, z29.d
  sub x4, x24, x5, lsl #52
  sqrdmulh z4.d, z26.d, z15.d
  add x24, x2, x30
  stp q24, q1, [x28, #384]
  ldr x2, [x28, #1136]
  add x30, x2, x7
  ldr x2, [x28, #1120]
  sub x7, x2, x6, lsl #52
  ldr x2, [x28, #1024]
  add x2, x2, x15
  mul z26.d, z17.d, z15.d
  smulh x15, x11, x19
  shl v24.2d, v9.2d, #12
  sqrdmlah z13.d, z24.d, z30.d
  madd x11, x13, x9, x2
  sub x13, x11, x24, lsl #52
  sqrdmulh z1.d, z24.d, z8.d
  sqrdmlah z4.d, z0.d, z30.d
  add x2, x7, x5, lsl #4
  sub v24.2d, v9.2d, v17.2d
  mul z0.d, z23.d, z29.d
  ldr x11, [x28, #1040]
  add x7, x11, x10
  shl v9.2d, v13.2d, #51
  lsl x5, x16, #12
  smulh x11, x5, x9
  add x10, x30, x11
  smulh x16, x5, x19
  add x9, x14, x16
  add x30, x10, x15
  str q3, [x28, #1056]
  sub v3.2d, v14.2d, v23.2d
  sub x11, x26, x7, lsl #52
  add x5, x4, x9, lsl #4
  sub v17.2d, v17.2d, v21.2d
  sub v21.2d, v25.2d, v15.2d
  sub v25.2d, v15.2d, v8.2d
  ldp x19, x14, [x0, #-512]
  stp q17, q21, [x28, #640]
  sub v15.2d, v2.2d, v9.2d
  sqrdmulh z8.d, z19.d, z29.d
  sub x16, x20, x30, lsl #52
  shl v17.2d, v1.2d, #51
  sub v21.2d, v6.2d, v30.2d
  add v9.2d, v7.2d, v2.2d
  ldp x10, x15, [x0, #-496]
  ubfiz x26, x15, #32, #16
  sub v19.2d, v23.2d, v16.2d
  mla z26.d, p0/m, z14.d, z30.d
  add v6.2d, v11.2d, v13.2d
  sub v23.2d, v20.2d, v29.2d
  ldp q16, q20, [x28, #512]
  sub v14.2d, v14.2d, v12.2d
  shl v12.2d, v3.2d, #12
  sqrdmlah z6.d, z12.d, z25.d
  stp q14, q21, [x28, #608]
  add x4, x16, x24, lsl #4
  mla z9.d, p0/m, z3.d, z25.d
  sub x20, x21, x9, lsl #52
  sub v14.2d, v29.2d, v30.2d
  add x16, x4, x15
  ldr x24, [x28, #1072]
  add x21, x24, x25
  sub x9, x22, x21, lsl #52
  add x4, x16, x14
  shl v21.2d, v24.2d, #12
  stp q19, q23, [x28, #672]
  ldr x24, [x28, #1104]
  add x25, x9, x24, lsl #4
  sqrdmlah z6.d, z21.d, z14.d
  sub x22, x14, x15
  add v29.2d, v4.2d, v1.2d
  add v30.2d, v18.2d, v11.2d
  add v19.2d, v26.2d, v27.2d
  add v23.2d, v26.2d, v0.2d
  sub x16, x23, x12, lsl #52
  add x9, x16, x6, lsl #4
  ldp q18, q11, [x28, #480]
  mla z9.d, p0/m, z24.d, z14.d
  add v26.2d, v22.2d, v7.2d
  ldp q22, q7, [x28, #640]
  sqrdmlah z29.d, z21.d, z25.d
  add v21.2d, v10.2d, v23.2d
  ldp x24, x23, [x0, #-336]
  add x12, x13, x7, lsl #4
  ldp q10, q23, [x28, #672]
  mla z21.d, p0/m, z3.d, z14.d
  add v3.2d, v4.2d, v8.2d
  add v4.2d, v31.2d, v3.2d
  mla z19.d, p0/m, z24.d, z25.d
  ubfiz x16, x10, #32, #16
  add x6, x11, x21, lsl #4
  sub x13, x19, x10
  add x7, x20, x30, lsl #4
  add x11, x7, x10
  add v31.2d, v28.2d, v0.2d
  add v3.2d, v26.2d, v2.2d
  shl v24.2d, v29.2d, #51
  add x21, x5, x15
  adr z25.d, [z15.d, z1.d, lsl #3]
  add v28.2d, v5.2d, v8.2d
  add x20, x21, x26
  sqrdmlah z4.d, z12.d, z14.d
  add x30, x11, x16
  sub v0.2d, v27.2d, v17.2d
  ldp q2, q15, [x28, #544]
  add x7, x12, x10
  add v5.2d, v31.2d, v2.2d
  sub v8.2d, v19.2d, v24.2d
  add x5, x7, x19
  sub x21, x9, x14
  add x26, x23, x9
  and x11, x4, #0xffffffff
  add x16, x13, x5, asr #32
  add v12.2d, v30.2d, v20.2d
  shl v14.2d, v22.2d, #12
  shl v17.2d, v6.2d, #51
  add x12, x25, x19
  ldp q2, q24, [x28, #448]
  shl v20.2d, v10.2d, #12
  str q3, [x28, #1152]
  mul z3.d, z10.d, z23.d
  add x7, x20, x10, asr #16
  stp q0, q25, [x28, #704]
  add v0.2d, v30.2d, v13.2d
  add v25.2d, v31.2d, v19.2d
  adr z30.d, [z8.d, z13.d, lsl #3]
  sqrdmulh z31.d, z14.d, z7.d
  sub v19.2d, v9.2d, v17.2d
  add x23, x6, x14
  adr z8.d, [z19.d, z29.d, lsl #3]
  mul z13.d, z22.d, z7.d
  stp q30, q8, [x28, #736]
  add x13, x2, x15, asr #16
  sub x25, x13, x19
  add v17.2d, v21.2d, v27.2d
  add x20, x12, x13
  add x10, x26, x7
  sub x6, x7, x9
  add x14, x6, x10, asr #32
  add x2, x24, x13
  sqrdmulh z19.d, z20.d, z23.d
  add v30.2d, v28.2d, v29.2d
  sqrdmulh z8.d, z20.d, z7.d
  mul z27.d, z10.d, z7.d
  add v29.2d, v4.2d, v1.2d
  add x15, x25, x20, asr #32
  add x19, x22, x4, asr #32
  add v20.2d, v9.2d, v2.2d
  ldr x12, [x0, #648]
  add v1.2d, v28.2d, v15.2d
  add x26, x30, x19, asr #16
  neg x6, x26
  add v9.2d, v26.2d, v16.2d
  ubfiz x24, x15, #32, #16
  ldp q2, q28, [x28, #576]
  ubfiz x25, x14, #32, #16
  ldr x22, [x0, #696]
  add x4, x23, x9
  ldp q15, q26, [x28, #608]
  sub v16.2d, v7.2d, v28.2d
  add v7.2d, v4.2d, v11.2d
  and x30, x4, #0xffffffff
  shl v4.2d, v15.2d, #12
  neg x23, x7
  sqrdmlah z31.d, z4.d, z26.d
  add v11.2d, v21.2d, v18.2d
  sub v21.2d, v15.2d, v10.2d
  ubfiz x9, x16, #32, #16
  add x21, x21, x4, asr #32
  shl v18.2d, v2.2d, #12
  sqrdmulh z10.d, z18.d, z28.d
  sqrdmulh z4.d, z4.d, z28.d
  add x4, x17, x7
  and x17, x4, #0xffffffff
  and x7, x20, #0xffffffff
  mla z13.d, p0/m, z15.d, z26.d
  mul x20, x12, x12
  and x5, x5, #0xffffffff
  orr x5, x5, x9
  sqrdmlah z8.d, z14.d, z23.d
  lsl x9, x12, #12
  ubfiz x19, x19, #32, #16
  sub x13, x26, x13
  add x8, x8, x26
  add x2, x2, x26
  and x26, x10, #0xffffffff
  mul z14.d, z2.d, z28.d
  and x10, x8, #0xffffffff
  add x6, x6, x8, asr #32
  ubfiz x8, x21, #32, #16
  orr x30, x30, x8
  ldr x8, [x0, #584]
  add x30, x30, x15, asr #16
  add v17.2d, v17.2d, v14.2d
  orr x15, x26, x25
  orr x26, x11, x19
  add x25, x26, x16, asr #16
  add x11, x13, x2, asr #32
  add x19, x23, x4, asr #32
  ubfiz x26, x19, #32, #16
  ubfiz x16, x6, #32, #16
  orr x13, x10, x16
  ldr x23, [x0, #664]
  orr x4, x17, x26
  sqrdmlah z4.d, z18.d, z26.d
  sub v18.2d, v2.2d, v22.2d
  ubfiz x10, x11, #32, #16
  ldr x16, [x0, #680]
  add x17, x16, x16
  and x26, x2, #0xffffffff
  orr x2, x26, x10
  mul z15.d, z15.d, z28.d
  mla z15.d, p0/m, z2.d, z26.d
  mla z27.d, p0/m, z22.d, z23.d
  add x26, x22, x22
  orr x10, x7, x24
  add x7, x4, x6, asr #16
  stp x13, x7, [x0, #0]
  add v28.2d, v31.2d, v10.2d
  add x24, x10, x14, asr #16
  stp x24, x30, [x0, #32]
  add v2.2d, v6.2d, v24.2d
  add v22.2d, v27.2d, v15.2d
  lsl x4, x23, #12
  add v24.2d, v29.2d, v10.2d
  mul x6, x16, x16
  smulh x13, x9, x12
  add v29.2d, v31.2d, v19.2d
  lsl x7, x16, #12
  add v10.2d, v20.2d, v22.2d
  add v31.2d, v1.2d, v19.2d
  sub v20.2d, v23.2d, v26.2d
  add v22.2d, v13.2d, v3.2d
  ldr x10, [x0, #632]
  add v1.2d, v5.2d, v3.2d
  add x14, x2, x19, asr #16
  mul x24, x23, x23
  shl v19.2d, v18.2d, #12
  add x30, x15, x11, asr #16
  smulh x2, x7, x26
  add v23.2d, v13.2d, v14.2d
  shl v26.2d, v31.2d, #51
  sub v5.2d, v1.2d, v26.2d
  smulh x19, x7, x16
  smulh x15, x9, x26
  lsl x11, x22, #12
  smulh x7, x11, x22
  mul x11, x22, x22
  add x5, x5, x21, asr #16
  shl v3.2d, v21.2d, #12
  shl v13.2d, v24.2d, #51
  ldp q14, q1, [x28, #416]
  mul x21, x16, x26
  add v26.2d, v7.2d, v29.2d
  str x13, [x28, #1088]
  add x13, x23, x23
  add v7.2d, v30.2d, v28.2d
  add v29.2d, v8.2d, v4.2d
  sqrdmlah z7.d, z19.d, z16.d
  add v30.2d, v25.2d, v23.2d
  stp x5, x25, [x0, #48]
  shl v28.2d, v7.2d, #51
  add v25.2d, v12.2d, v8.2d
  shl v23.2d, v25.2d, #51
  smulh x5, x4, x26
  ldp q12, q8, [x28, #448]
  smulh x25, x4, x17
  add x19, x19, x5
  add v2.2d, v2.2d, v29.2d
  add x5, x25, x15
  sqrdmlah z26.d, z3.d, z20.d
  lsl x25, x7, #4
  sub x15, x21, x2, lsl #52
  add x15, x15, x19, lsl #4
  add v29.2d, v9.2d, v27.2d
  str x15, [x28, #1136]
  mul x15, x12, x13
  shl v9.2d, v1.2d, #32
  mla z30.d, p0/m, z18.d, z16.d
  smulh x4, x4, x23
  madd x24, x12, x17, x24
  smulh x13, x9, x13
  sqrdmlah z2.d, z3.d, z16.d
  sub v27.2d, v17.2d, v13.2d
  sub v3.2d, v29.2d, v23.2d
  str x13, [x28, #1120]
  lsl x13, x8, #12
  str x24, [x28, #1024]
  smulh x24, x13, x8
  ldr q17, [x28, #1152]
  add v13.2d, v17.2d, v15.2d
  madd x6, x23, x26, x6
  add v29.2d, v11.2d, v22.2d
  ldp q23, q17, [x28, #384]
  add v15.2d, v0.2d, v4.2d
  stp x21, x2, [x0, #-256]
  ldr q11, [x28, #1056]
  and v22.16b, v9.16b, v11.16b
  adr z0.d, [z3.d, z26.d, lsl #3]
  mla z10.d, p0/m, z21.d, z16.d
  sub x21, x22, x10
  adr z4.d, [z5.d, z25.d, lsl #3]
  shl v9.2d, v15.2d, #51
  mla z29.d, p0/m, z21.d, z20.d
  mla z10.d, p0/m, z18.d, z20.d
  ssra v4.2d, v1.2d, #16
  sub v3.2d, v30.2d, v28.2d
  str x24, [x28, #1040]
  sub x24, x6, x19, lsl #52
  add v16.2d, v0.2d, v1.2d
  adr z5.d, [z3.d, z15.d, lsl #3]
  shl v25.2d, v8.2d, #51
  ldr d21, [x0, #640]
  sub v18.2d, v12.2d, v25.2d
  sqrdmlah z2.d, z19.d, z20.d
  smulh x9, x9, x17
  adr z30.d, [z18.d, z31.d, lsl #3]
  shl v28.2d, v26.2d, #51
  mul x17, x23, x17
  madd x26, x12, x26, x17
  adr z0.d, [z27.d, z6.d, lsl #3]
  sub v3.2d, v23.2d, v14.2d
  stp x26, x5, [x0, #-288]
  stp x11, x7, [x0, #-240]
  sub v15.2d, v4.2d, v23.2d
  add v8.2d, v0.2d, v23.2d
  ldr x17, [x0, #600]
  ldp q12, q25, [x28, #736]
  shl v19.2d, v2.2d, #51
  sub x26, x17, x23
  stp x14, x30, [x0, #16]
  add x14, x17, x17
  sub v20.2d, v10.2d, v19.2d
  sub v18.2d, v13.2d, v9.2d
  stp x6, x19, [x0, #-272]
  adr z31.d, [z18.d, z24.d, lsl #3]
  sub x30, x11, x7, lsl #52
  add x6, x30, x2, lsl #4
  add v26.2d, v5.2d, v14.2d
  add v27.2d, v26.2d, v23.2d
  shl v6.2d, v14.2d, #32
  adr z0.d, [z20.d, z7.d, lsl #3]
  sub x19, x8, x12
  add v10.2d, v16.2d, v22.2d
  add v19.2d, v8.2d, v4.2d
  add x11, x4, x9
  lsl x7, x10, #12
  smulh x30, x7, x10
  add x2, x11, x30
  add v13.2d, v31.2d, v17.2d
  ldr x4, [x0, #616]
  add v9.2d, v13.2d, v30.2d
  sub v18.2d, v17.2d, v1.2d
  ssra v3.2d, v27.2d, #32
  sub v24.2d, v30.2d, v17.2d
  add v5.2d, v0.2d, v1.2d
  add v26.2d, v5.2d, v17.2d
  ssra v18.2d, v26.2d, #32
  mul x9, x17, x17
  sub x7, x12, x8
  sub v23.2d, v29.2d, v28.2d
  add v20.2d, v25.2d, v30.2d
  trn1 v7.4s, v26.4s, v18.4s
  lsl x11, x4, #12
  sub x30, x4, x16
  and v16.16b, v7.16b, v11.16b
  lsl x12, x17, #12
  ldp q22, q8, [x28, #704]
  ssra v10.2d, v14.2d, #16
  ssra v15.2d, v19.2d, #32
  str x2, [x28, #1072]
  smulh x2, x11, x4
  adr z31.d, [z23.d, z2.d, lsl #3]
  and v13.16b, v6.16b, v11.16b
  sub x16, x16, x4
  ldr d0, [x0, #624]
  sub x23, x23, x17
  stp x26, x23, [x0, #-208]
  stp x6, x25, [x0, #-304]
  sub v1.2d, v10.2d, v30.2d
  ssra v24.2d, v9.2d, #32
  stp x19, x7, [x0, #-224]
  trn1 v5.4s, v9.4s, v24.4s
  add x26, x10, x10
  madd x23, x4, x26, x15
  add v17.2d, v31.2d, v14.2d
  mul x6, x8, x14
  add v29.2d, v20.2d, v10.2d
  trn1 v28.4s, v27.4s, v3.4s
  and v25.16b, v28.16b, v11.16b
  ssra v25.2d, v24.2d, #16
  ext v26.16b, v25.16b, v25.16b, #8
  sub v7.2d, v26.2d, v25.2d
  add v23.2d, v17.2d, v13.2d
  ldp x25, x19, [x0, #-272]
  smulh x7, x12, x17
  ldr d2, [x0, #608]
  stp x30, x16, [x0, #-192]
  neg v6.2d, v10.2d
  ldr d30, [x0, #672]
  add v9.2d, v8.2d, v10.2d
  ssra v1.2d, v29.2d, #32
  add x15, x4, x4
  madd x30, x8, x15, x9
  ssra v23.2d, v18.2d, #16
  sub v31.2d, v23.2d, v4.2d
  ldr d14, [x0, #656]
  add v20.2d, v12.2d, v4.2d
  and v27.16b, v5.16b, v11.16b
  madd x16, x4, x4, x20
  trn1 v28.4s, v19.4s, v15.4s
  and v24.16b, v28.16b, v11.16b
  add x9, x23, x6
  ldp x4, x20, [x0, #-256]
  str x9, [x28, #1104]
  smulh x9, x12, x26
  ssra v27.2d, v15.2d, #16
  sub x22, x10, x22
  str x20, [x28, #1152]
  ldr x20, [x28, #1088]
  add x20, x20, x2
  mul x2, x17, x15
  ext v17.16b, v27.16b, v27.16b, #8
  sub v13.2d, v17.2d, v27.2d
  add x24, x24, x5, lsl #4
  add x5, x20, x9
  add x20, x5, x19
  add v8.2d, v20.2d, v23.2d
  stp x22, x21, [x0, #-176]
  smulh x9, x13, x26
  smulh x19, x13, x15
  ldr x22, [x28, #1024]
  madd x21, x10, x10, x22
  add v10.2d, v22.2d, v23.2d
  mul x10, x8, x8
  neg v18.2d, v23.2d
  ssra v24.2d, v1.2d, #16
  ldr d12, [x0, #688]
  ext v4.16b, v24.16b, v24.16b, #8
  sub v5.2d, v4.2d, v24.2d
  add v19.2d, v5.2d, v21.2d
  ssra v16.2d, v3.2d, #16
  ssra v18.2d, v10.2d, #32
  ssra v6.2d, v9.2d, #32
  trn1 v28.4s, v9.4s, v6.4s
  and v15.16b, v28.16b, v11.16b
  mul z20.d, z19.d, z19.d
  ssra v15.2d, v18.2d, #16
  ldr x22, [x28, #1136]
  stp x24, x22, [x0, #-320]
  ext v22.16b, v16.16b, v16.16b, #8
  ext v23.16b, v15.16b, v15.16b, #8
  smulh x24, x13, x14
  madd x22, x8, x26, x2
  add v21.2d, v7.2d, v30.2d
  ldp x13, x14, [x0, #-240]
  add v3.2d, v13.2d, v14.2d
  smulh x8, x12, x15
  add x2, x8, x9
  add x12, x21, x13
  shl v9.2d, v3.2d, #12
  add x15, x23, x4
  ssra v31.2d, v8.2d, #32
  trn1 v28.4s, v8.4s, v31.4s
  sqrdmulh z30.d, z9.d, z3.d
  smulh x8, x11, x26
  add x9, x21, x30
  sub x13, x6, x24, lsl #52
  trn1 v14.4s, v10.4s, v18.4s
  sub v8.2d, v23.2d, v15.2d
  adr z10.d, [z17.d, z13.d, lsl #1]
  ldp x23, x4, [x0, #-288]
  stp q24, q27, [x0, #768]
  stp q25, q16, [x0, #800]
  sub v18.2d, v22.2d, v16.2d
  madd x11, x17, x26, x16
  add x21, x11, x25
  add v17.2d, v18.2d, v12.2d
  trn1 v13.4s, v29.4s, v1.4s
  and v24.16b, v28.16b, v11.16b
  and v27.16b, v13.16b, v11.16b
  ssra v27.2d, v31.2d, #16
  add x6, x7, x19
  adr z25.d, [z4.d, z5.d, lsl #1]
  and v16.16b, v14.16b, v11.16b
  mul z12.d, z3.d, z3.d
  ldr x17, [x28, #1072]
  add x26, x17, x6
  ldr d29, [x0, #592]
  ext v1.16b, v16.16b, v16.16b, #8
  ldr x16, [x28, #1040]
  add x25, x13, x16, lsl #4
  sub x7, x10, x16, lsl #52
  adr z28.d, [z26.d, z7.d, lsl #1]
  add x19, x11, x10
  shl v13.2d, v19.2d, #12
  shl v31.2d, v21.2d, #12
  mul z4.d, z17.d, z17.d
  sqrdmulh z5.d, z31.d, z21.d
  sub v14.2d, v1.2d, v16.2d
  sub x13, x30, x6, lsl #52
  stp q25, q10, [x0, #512]
  adr z26.d, [z22.d, z18.d, lsl #1]
  sqrdmulh z7.d, z13.d, z19.d
  ssra v24.2d, v6.2d, #16
  shl v25.2d, v17.2d, #12
  sub x11, x22, x2, lsl #52
  add v10.2d, v3.2d, v3.2d
  add v22.2d, v8.2d, v29.2d
  ext v18.16b, v24.16b, v24.16b, #8
  ldp x10, x30, [x0, #-224]
  add v6.2d, v17.2d, v17.2d
  ldr d29, [x0, #576]
  sqrdmulh z25.d, z25.d, z17.d
  str q11, [x28, #1056]
  mul z11.d, z21.d, z21.d
  stp q16, q15, [x0, #704]
  add v16.2d, v14.2d, v29.2d
  stp q16, q22, [x28, #768]
  mul z15.d, z21.d, z6.d
  str x26, [x28, #1088]
  ldr x26, [x28, #1120]
  add x26, x26, x8
  add x8, x5, x16
  add x5, x26, x24
  mul z29.d, z19.d, z10.d
  ext v16.16b, v27.16b, v27.16b, #8
  stp x7, x25, [x0, #-160]
  ldr x16, [x28, #1152]
  add x7, x26, x16
  stp q28, q26, [x0, #544]
  sub v22.2d, v18.2d, v24.2d
  ldp q28, q26, [x28, #768]
  add x25, x13, x24, lsl #4
  add x26, x17, x14
  sqrdmulh z10.d, z13.d, z10.d
  stp q21, q17, [x28, #864]
  stp q24, q27, [x0, #736]
  madd x16, x10, x30, x19
  sqrdmulh z24.d, z31.d, z6.d
  add v31.2d, v21.2d, v21.2d
  add x13, x11, x6, lsl #4
  stp x25, x13, [x0, #-144]
  ldp x24, x17, [x0, #-208]
  sub v27.2d, v16.2d, v27.2d
  add x14, x22, x23
  ldp x19, x11, [x0, #-176]
  ldp x6, x25, [x0, #-192]
  madd x13, x6, x25, x21
  add x22, x11, x11
  sqrdmlah z5.d, z9.d, z6.d
  mla z11.d, p0/m, z3.d, z6.d
  add v2.2d, v22.2d, v2.2d
  add v0.2d, v27.2d, v0.2d
  stp q2, q0, [x28, #800]
  adr z2.d, [z23.d, z8.d, lsl #1]
  stp q19, q3, [x28, #832]
  lsl x23, x19, #12
  madd x21, x24, x17, x9
  add x9, x2, x4
  mul z0.d, z3.d, z31.d
  adr z23.d, [z1.d, z14.d, lsl #1]
  add x4, x25, x25
  sqrdmulh z8.d, z9.d, z31.d
  madd x14, x24, x4, x14
  madd x14, x10, x22, x14
  ldp q1, q14, [x28, #800]
  mul z9.d, z28.d, z28.d
  str x14, [x28, #1024]
  str x2, [x28, #1136]
  ldp x14, x2, [x0, #-144]
  madd x15, x6, x22, x15
  mla z12.d, p0/m, z19.d, z31.d
  stp q23, q2, [x0, #448]
  lsl x6, x6, #12
  madd x21, x10, x4, x21
  str x2, [x28, #1072]
  lsl x2, x10, #12
  madd x19, x19, x11, x12
  smulh x12, x23, x11
  add x23, x26, x12
  sub x11, x19, x23, lsl #52
  smulh x26, x6, x25
  add x12, x20, x26
  add x19, x17, x17
  ldr x25, [x28, #1104]
  madd x20, x10, x19, x25
  smulh x26, x2, x30
  add x10, x8, x26
  ldp x25, x30, [x0, #-288]
  smulh x8, x2, x4
  sqrdmlah z30.d, z13.d, z31.d
  smulh x26, x2, x19
  lsl x19, x24, #12
  adr z23.d, [z16.d, z27.d, lsl #1]
  add x5, x5, x26
  sub x26, x25, x30, lsl #52
  sub x25, x20, x5, lsl #52
  shl v2.2d, v14.2d, #12
  shl v31.2d, v25.2d, #51
  shl v16.2d, v28.2d, #12
  mla z12.d, p0/m, z14.d, z14.d
  mla z20.d, p0/m, z1.d, z1.d
  smulh x30, x6, x22
  add x20, x7, x30
  mla z0.d, p0/m, z19.d, z6.d
  ldp x6, x7, [x0, #-304]
  smulh x30, x19, x4
  stp q4, q25, [x28, #96]
  shl v27.2d, v25.2d, #3
  adr z25.d, [z18.d, z22.d, lsl #1]
  shl v18.2d, v24.2d, #51
  madd x4, x24, x22, x13
  sub x24, x16, x10, lsl #52
  sqrdmlah z8.d, z13.d, z6.d
  stp q11, q5, [x28, #32]
  sub v22.2d, v4.2d, v31.2d
  sub v13.2d, v15.2d, v18.2d
  shl v6.2d, v1.2d, #12
  sub v4.2d, v19.2d, v28.2d
  sqrdmlah z30.d, z2.d, z14.d
  add x13, x9, x30
  add v31.2d, v1.2d, v1.2d
  add x16, x25, x10, lsl #4
  smulh x9, x2, x22
  ldp x30, x25, [x0, #-160]
  sub v18.2d, v28.2d, v19.2d
  stp q18, q4, [x28, #128]
  add x10, x13, x9
  ubfiz x2, x7, #32, #16
  add v2.2d, v26.2d, v26.2d
  mul z19.d, z26.d, z26.d
  stp q15, q24, [x28, #64]
  adr z18.d, [z22.d, z24.d, lsl #3]
  sqrdmulh z4.d, z16.d, z28.d
  stp q18, q27, [x28, #928]
  shl v15.2d, v26.2d, #12
  sub v22.2d, v3.2d, v26.2d
  add x13, x11, x20, lsl #4
  add x9, x13, x7, asr #16
  sqrdmlah z7.d, z6.d, z1.d
  sub v24.2d, v1.2d, v21.2d
  sqrdmulh z18.d, z15.d, z31.d
  adr z27.d, [z13.d, z5.d, lsl #3]
  stp q25, q23, [x0, #480]
  sqrdmulh z13.d, z15.d, z26.d
  shl v25.2d, v5.2d, #51
  sub v23.2d, v26.2d, v3.2d
  add v5.2d, v14.2d, v14.2d
  sub v3.2d, v17.2d, v14.2d
  smulh x11, x19, x17
  ldr x13, [x28, #1136]
  add x17, x24, x13, lsl #4
  sub v14.2d, v14.2d, v17.2d
  stp q23, q22, [x28, #160]
  add x24, x26, x23, lsl #4
  mul z17.d, z26.d, z31.d
  stp q14, q3, [x28, #224]
  ldr x13, [x28, #1024]
  sub x26, x13, x10, lsl #52
  ldp q23, q22, [x28, #64]
  mul z14.d, z28.d, z2.d
  mla z20.d, p0/m, z26.d, z5.d
  sub x23, x15, x20, lsl #52
  mla z29.d, p0/m, z1.d, z5.d
  smulh x13, x19, x22
  add x15, x12, x13
  sub x20, x4, x15, lsl #52
  sqrdmlah z10.d, z6.d, z5.d
  sub v3.2d, v21.2d, v1.2d
  sqrdmlah z7.d, z15.d, z5.d
  stp q24, q3, [x28, #192]
  sub v26.2d, v11.2d, v25.2d
  ldr x19, [x28, #1088]
  add x22, x19, x11
  ldp q6, q21, [x28, #96]
  ldp q1, q15, [x28, #32]
  ldp q24, q3, [x28, #192]
  sqrdmulh z11.d, z16.d, z2.d
  mla z17.d, p0/m, z28.d, z5.d
  shl v25.2d, v11.2d, #51
  stp q0, q8, [x28, #0]
  add x12, x23, x15, lsl #4
  add x13, x12, x7
  sqrdmlah z13.d, z16.d, z31.d
  mla z19.d, p0/m, z28.d, z31.d
  adr z2.d, [z26.d, z8.d, lsl #3]
  ubfiz x4, x6, #32, #16
  add v0.2d, v12.2d, v6.2d
  ldp x19, x11, [x0, #-320]
  shl v28.2d, v4.2d, #51
  shl v31.2d, v24.2d, #12
  add x23, x16, x11
  add v26.2d, v10.2d, v22.2d
  add v8.2d, v29.2d, v23.2d
  add x15, x13, x2
  add x12, x15, x6, asr #16
  neg x16, x12
  ldp q6, q22, [x28, #224]
  str q12, [x28, #1040]
  ldp q23, q12, [x28, #128]
  stp q2, q27, [x28, #896]
  add v2.2d, v7.2d, v15.2d
  add x13, x22, x8
  sub x2, x21, x13, lsl #52
  add x15, x23, x24
  add x22, x2, x5, lsl #4
  add x8, x22, x6
  add x21, x26, x13, lsl #4
  sub x23, x11, x7
  add v27.2d, v29.2d, v14.2d
  sub x2, x9, x19
  add x5, x8, x19
  shl v15.2d, v6.2d, #12
  add x22, x17, x19
  sub x26, x12, x24
  add x13, x22, x9
  add v29.2d, v20.2d, v1.2d
  sqrdmlah z18.d, z16.d, z5.d
  sub v1.2d, v14.2d, v25.2d
  add v16.2d, v22.2d, v22.2d
  add x8, x21, x7
  add x17, x8, x11
  add x22, x23, x17, asr #32
  ldr x21, [x0, #784]
  mla z0.d, p0/m, z6.d, z22.d
  sub v5.2d, v9.2d, v28.2d
  add v14.2d, v20.2d, v9.2d
  add x7, x20, x10, lsl #4
  mla z14.d, p0/m, z23.d, z12.d
  add x8, x7, x6
  shl v25.2d, v23.2d, #12
  and x23, x13, #0xffffffff
  add v6.2d, v7.2d, v4.2d
  add x20, x8, x4
  and x10, x5, #0xffffffff
  ldp q28, q20, [x28, #0]
  add v9.2d, v30.2d, v21.2d
  add v7.2d, v17.2d, v28.2d
  sub x7, x19, x6
  add x8, x7, x5, asr #32
  add v21.2d, v10.2d, v11.2d
  ldp q28, q10, [x28, #160]
  sqrdmlah z26.d, z31.d, z16.d
  sqrdmlah z6.d, z25.d, z12.d
  add x4, x20, x22, asr #16
  add x19, x25, x12
  sub x6, x24, x11
  add v12.2d, v30.2d, v13.2d
  mla z8.d, p0/m, z24.d, z16.d
  add x7, x6, x15, asr #32
  shl v30.2d, v28.2d, #12
  sqrdmlah z9.d, z15.d, z22.d
  add x5, x16, x19, asr #32
  add v15.2d, v3.2d, v3.2d
  ubfiz x20, x8, #32, #16
  orr x25, x10, x20
  ldr x11, [x0, #800]
  mla z29.d, p0/m, z24.d, z3.d
  ldr x6, [x0, #704]
  neg x16, x4
  add v22.2d, v18.2d, v20.2d
  sqrdmlah z2.d, z31.d, z3.d
  ldr x10, [x0, #816]
  adr z24.d, [z1.d, z4.d, lsl #3]
  sqrdmlah z22.d, z30.d, z15.d
  add x20, x14, x9
  and x14, x15, #0xffffffff
  ubfiz x15, x7, #32, #16
  ldp q20, q31, [x28, #0]
  add x2, x2, x13, asr #32
  orr x13, x14, x15
  sqrdmlah z12.d, z30.d, z10.d
  mla z7.d, p0/m, z28.d, z15.d
  sub x14, x4, x9
  and x15, x19, #0xffffffff
  ubfiz x9, x5, #32, #16
  shl v3.2d, v13.2d, #51
  ubfiz x19, x22, #32, #16
  add v1.2d, v10.2d, v10.2d
  add x22, x20, x4
  and x20, x22, #0xffffffff
  stp q5, q24, [x28, #256]
  str x5, [x28, #1120]
  ldr x5, [x0, #768]
  str x20, [x28, #1152]
  ldr x20, [x28, #1072]
  add x20, x20, x24
  sqrdmlah z22.d, z25.d, z16.d
  sqrdmlah z12.d, z25.d, z15.d
  add x24, x20, x12
  and x20, x17, #0xffffffff
  add x12, x26, x24, asr #32
  ldr x17, [x0, #752]
  and x26, x24, #0xffffffff
  shl v4.2d, v31.2d, #51
  mla z7.d, p0/m, z23.d, z16.d
  sub v5.2d, v19.2d, v3.2d
  ldr q24, [x28, #1040]
  add v31.2d, v24.2d, v19.2d
  mla z31.d, p0/m, z28.d, z10.d
  add x24, x14, x22, asr #32
  orr x14, x15, x9
  shl v3.2d, v22.2d, #51
  ubfiz x22, x12, #32, #16
  sqrdmlah z2.d, z30.d, z16.d
  ubfiz x15, x2, #32, #16
  ubfiz x9, x24, #32, #16
  orr x23, x23, x15
  add x15, x23, x12, asr #16
  add x23, x13, x2, asr #16
  shl v24.2d, v9.2d, #51
  ldp q19, q10, [x28, #896]
  shl v30.2d, v18.2d, #51
  mla z31.d, p0/m, z23.d, z15.d
  add x12, x25, x7, asr #16
  orr x13, x26, x22
  add x2, x13, x24, asr #16
  sqrdmlah z21.d, z25.d, z1.d
  ldr x25, [x0, #720]
  ldp q15, q25, [x28, #928]
  sub v17.2d, v17.2d, v30.2d
  sub x7, x17, x2, lsl #3
  sub v30.2d, v20.2d, v4.2d
  add x26, x30, x4
  sub v20.2d, v0.2d, v24.2d
  and x22, x26, #0xffffffff
  shl v4.2d, v25.2d, #32
  adr z0.d, [z30.d, z9.d, lsl #3]
  add x13, x16, x26, asr #32
  add x24, x14, x13, asr #16
  sub v24.2d, v7.2d, v3.2d
  orr x17, x20, x19
  sub x2, x21, x23, lsl #3
  ldr q30, [x28, #1056]
  and v9.16b, v4.16b, v30.16b
  adr z7.d, [z24.d, z12.d, lsl #3]
  add x30, x17, x8, asr #16
  adr z3.d, [z20.d, z26.d, lsl #3]
  shl v4.2d, v6.2d, #51
  ubfiz x4, x13, #32, #16
  ssra v3.2d, v25.2d, #16
  adr z24.d, [z5.d, z11.d, lsl #3]
  shl v20.2d, v21.2d, #51
  sub x16, x10, x30, lsl #3
  orr x26, x22, x4
  adr z5.d, [z17.d, z13.d, lsl #3]
  shl v11.2d, v26.2d, #51
  sub v17.2d, v8.2d, v11.2d
  sub x14, x25, x24, lsl #3
  sub v13.2d, v14.2d, v4.2d
  adr z26.d, [z13.d, z18.d, lsl #3]
  adr z8.d, [z17.d, z2.d, lsl #3]
  add v11.2d, v8.2d, v25.2d
  add v14.2d, v11.2d, v9.2d
  mla z27.d, p0/m, z23.d, z1.d
  sub x20, x6, x26, lsl #3
  stp x20, x14, [x0, #64]
  ldp d4, d13, [x0, #64]
  shl v18.2d, v12.2d, #51
  sub x19, x5, x15, lsl #3
  shl v17.2d, v15.2d, #32
  and v8.16b, v17.16b, v30.16b
  stp x19, x2, [x0, #96]
  ldp d11, d9, [x0, #96]
  sub x21, x11, x12, lsl #3
  stp x21, x16, [x0, #112]
  sub v23.2d, v27.2d, v20.2d
  ldp d1, d12, [x0, #112]
  sub v17.2d, v7.2d, v12.2d
  sub v27.2d, v10.2d, v25.2d
  stp q24, q5, [x28, #288]
  sub v20.2d, v26.2d, v11.2d
  ldr x23, [x28, #1152]
  orr x17, x23, x9
  ldr x8, [x0, #736]
  sub v7.2d, v31.2d, v18.2d
  adr z12.d, [z7.d, z21.d, lsl #3]
  ldp q24, q5, [x28, #256]
  sub v26.2d, v12.2d, v1.2d
  shl v11.2d, v2.2d, #51
  add v31.2d, v17.2d, v25.2d
  adr z18.d, [z23.d, z6.d, lsl #3]
  mla z29.d, p0/m, z28.d, z16.d
  sub v7.2d, v29.2d, v11.2d
  adr z21.d, [z7.d, z22.d, lsl #3]
  add v12.2d, v31.2d, v10.2d
  sub v1.2d, v5.2d, v13.2d
  ssra v27.2d, v12.2d, #32
  sub v2.2d, v0.2d, v10.2d
  add v17.2d, v26.2d, v15.2d
  ldr d25, [x0, #672]
  ssra v14.2d, v15.2d, #16
  sub v23.2d, v18.2d, v9.2d
  sub v6.2d, v19.2d, v15.2d
  add v28.2d, v20.2d, v19.2d
  add v16.2d, v23.2d, v10.2d
  add v29.2d, v17.2d, v19.2d
  add v11.2d, v1.2d, v14.2d
  ldr x13, [x28, #1120]
  add x10, x17, x13, asr #16
  add v7.2d, v21.2d, v15.2d
  ldp q22, q31, [x0, #800]
  trn1 v5.4s, v12.4s, v27.4s
  ssra v6.2d, v29.2d, #32
  add v13.2d, v16.2d, v0.2d
  ssra v2.2d, v13.2d, #32
  sub x30, x8, x10, lsl #3
  stp x30, x7, [x0, #80]
  sub v26.2d, v14.2d, v0.2d
  ldp q18, q9, [x28, #288]
  ldp d20, d23, [x0, #80]
  sub v10.2d, v9.2d, v23.2d
  add v17.2d, v10.2d, v0.2d
  and v1.16b, v5.16b, v30.16b
  sub v21.2d, v24.2d, v4.2d
  sub v15.2d, v18.2d, v20.2d
  add v12.2d, v15.2d, v3.2d
  add v16.2d, v17.2d, v14.2d
  neg v9.2d, v14.2d
  ldr d23, [x0, #624]
  ldr d10, [x0, #656]
  ldp q0, q5, [x0, #704]
  ldr d24, [x0, #592]
  add v4.2d, v28.2d, v3.2d
  ssra v26.2d, v16.2d, #32
  trn1 v18.4s, v13.4s, v2.4s
  trn1 v20.4s, v16.4s, v26.4s
  add v15.2d, v7.2d, v8.2d
  trn1 v17.4s, v29.4s, v6.4s
  ssra v15.2d, v27.2d, #16
  and v14.16b, v18.16b, v30.16b
  and v28.16b, v17.16b, v30.16b
  add v13.2d, v21.2d, v15.2d
  ssra v28.2d, v2.2d, #16
  ext v16.16b, v28.16b, v28.16b, #8
  ldp q7, q8, [x0, #736]
  sub v29.2d, v3.2d, v19.2d
  ssra v29.2d, v4.2d, #32
  trn1 v27.4s, v4.4s, v29.4s
  and v18.16b, v27.16b, v30.16b
  ldr d17, [x0, #576]
  ssra v1.2d, v6.2d, #16
  ext v21.16b, v1.16b, v1.16b, #8
  ssra v14.2d, v29.2d, #16
  ldr d2, [x0, #688]
  ldr d19, [x0, #640]
  ssra v18.2d, v26.2d, #16
  add v4.2d, v12.2d, v15.2d
  ext v27.16b, v18.16b, v18.16b, #8
  neg v6.2d, v15.2d
  sub v29.2d, v15.2d, v3.2d
  ssra v29.2d, v4.2d, #32
  trn1 v26.4s, v4.4s, v29.4s
  ssra v6.2d, v13.2d, #32
  sub v12.2d, v28.2d, v16.2d
  add v15.2d, v12.2d, v25.2d
  and v3.16b, v20.16b, v30.16b
  ext v4.16b, v14.16b, v14.16b, #8
  ldp q28, q12, [x0, #768]
  and v25.16b, v26.16b, v30.16b
  sub v20.2d, v1.2d, v21.2d
  add v26.2d, v20.2d, v2.2d
  stp q15, q26, [x0, #416]
  sub v1.2d, v14.2d, v4.2d
  sub v20.2d, v18.2d, v27.2d
  ssra v9.2d, v11.2d, #32
  adr z2.d, [z28.d, z27.d, lsl #1]
  add v15.2d, v1.2d, v10.2d
  trn1 v26.4s, v13.4s, v6.4s
  and v14.16b, v26.16b, v30.16b
  ext v18.16b, v14.16b, v14.16b, #8
  add v28.2d, v20.2d, v19.2d
  ssra v25.2d, v9.2d, #16
  ext v27.16b, v25.16b, v25.16b, #8
  stp q28, q15, [x0, #384]
  trn1 v1.4s, v11.4s, v9.4s
  sub v10.2d, v14.2d, v18.2d
  adr z13.d, [z31.d, z21.d, lsl #1]
  adr z26.d, [z0.d, z18.d, lsl #1]
  and v20.16b, v1.16b, v30.16b
  ssra v20.2d, v6.2d, #16
  ldr d19, [x0, #608]
  adr z28.d, [z7.d, z27.d, lsl #1]
  sub v15.2d, v25.2d, v27.2d
  ext v11.16b, v20.16b, v20.16b, #8
  adr z9.d, [z5.d, z11.d, lsl #1]
  adr z14.d, [z22.d, z16.d, lsl #1]
  adr z31.d, [z12.d, z4.d, lsl #1]
  stp d14, d13, [x0, #176]
  stp d26, d9, [x0, #128]
  ssra v3.2d, v29.2d, #16
  stp d2, d31, [x0, #160]
  sub v21.2d, v20.2d, v11.2d
  add v0.2d, v10.2d, v17.2d
  ext v18.16b, v3.16b, v3.16b, #8
  sub v1.2d, v3.2d, v18.2d
  adr z30.d, [z8.d, z18.d, lsl #1]
  stp d28, d30, [x0, #144]
  add v6.2d, v15.2d, v19.2d
  add v7.2d, v1.2d, v23.2d
  add v25.2d, v21.2d, v24.2d
  stp q0, q25, [x0, #320]
  stp q6, q7, [x0, #352]
Lm_times384s_double_end:
  sub x3, x3, #1
  cbnz x3, Lm_times384s_double
Lm_times384s_seam:
  ldp q0, q1, [x0, #416]
  shl v2.2d, v0.2d, #12
  ldp q3, q4, [x0, #384]
  sqrdmulh z5.d, z2.d, z0.d
  shl v6.2d, v1.2d, #12
  mul z7.d, z1.d, z1.d
  shl v8.2d, v3.2d, #12
  add v9.2d, v1.2d, v1.2d
  mul z10.d, z3.d, z3.d
  sqrdmulh z11.d, z8.d, z3.d
  mul z12.d, z0.d, z9.d
  sqrdmulh z13.d, z2.d, z9.d
  sqrdmulh z14.d, z6.d, z1.d
  mul z15.d, z0.d, z0.d
  ldp q16, q17, [x0, #352]
  shl v18.2d, v4.2d, #12
  ldr x2, [x0, #392]
  add v19.2d, v4.2d, v4.2d
  ldp x4, x5, [x0, #32]
  mul z20.d, z4.d, z4.d
  ldp x6, x7, [x0, #48]
  ldr x8, [x0, #440]
  ldr x9, [x0, #424]
  sqrdmulh z21.d, z18.d, z4.d
  ldp q22, q23, [x0, #320]
  sqrdmulh z24.d, z8.d, z19.d
  add x10, x8, x8
  mul z25.d, z3.d, z19.d
  lsl x11, x7, #12
  ldr x12, [x0, #408]
  add v26.2d, v0.2d, v0.2d
  mla z15.d, p0/m, z4.d, z9.d
  add x13, x2, x2
  mul z27.d, z4.d, z26.d
  lsl x14, x5, #12
  shl v28.2d, v17.2d, #12
  mul x15, x5, x13
  lsl x16, x6, #12
  shl v29.2d, v22.2d, #12
  sqrdmulh z30.d, z18.d, z26.d
  add v31.2d, v17.2d, v17.2d
  smulh x17, x14, x13
  sub v2.2d, v1.2d, v17.2d
  add x19, x9, x9
  sub x20, x5, x7
  mla z20.d, p0/m, z3.d, z26.d
  smulh x21, x11, x10
  lsl x22, x4, #12
  smulh x23, x11, x19
  mul x24, x7, x19
  shl v6.2d, v16.2d, #12
  sub v19.2d, v0.2d, v16.2d
  sub v1.2d, v17.2d, v1.2d
  sqrdmlah z21.d, z8.d, z26.d
  sub x25, x4, x6
  lsl x26, x25, #12
  smulh x30, x16, x19
  smulh x8, x16, x10
  sqrdmlah z5.d, z18.d, z9.d
  add x2, x12, x12
  mul x9, x6, x19
  mla z27.d, p0/m, z3.d, z9.d
  sub x11, x19, x13
  sub v26.2d, v3.2d, v22.2d
  smulh x16, x14, x2
  sub v18.2d, v22.2d, v3.2d
  sub x12, x10, x2
  sub v3.2d, v23.2d, v4.2d
  smulh x14, x22, x13
  smulh x22, x22, x2
  add x17, x17, x22
  sqrdmlah z30.d, z8.d, z9.d
  sub v8.2d, v4.2d, v23.2d
  madd x22, x6, x10, x24
  madd x24, x5, x2, x9
  mla z20.d, p0/m, z17.d, z17.d
  add x9, x23, x8
  stp q18, q26, [x28, #192]
  shl v9.2d, v23.2d, #12
  sqrdmlah z21.d, z28.d, z17.d
  mul x23, x4, x13
  add x8, x30, x16
  sub v4.2d, v16.2d, v0.2d
  mul z18.d, z22.d, z22.d
  madd x30, x4, x2, x15
  add v26.2d, v23.2d, v23.2d
  stp q3, q8, [x28, #224]
  mla z25.d, p0/m, z16.d, z31.d
  stp q1, q2, [x28, #288]
  stp q4, q19, [x28, #256]
  shl v28.2d, v14.2d, #51
  shl v17.2d, v14.2d, #3
  add v0.2d, v16.2d, v16.2d
  lsl x16, x20, #12
  add x15, x24, x23
  sqrdmulh z3.d, z29.d, z22.d
  str x14, [x28, #1024]
  add x14, x8, x14
  stp q12, q13, [x28, #128]
  str x23, [x28, #1040]
  add x23, x22, x30
  sqrdmlah z24.d, z6.d, z31.d
  sub v8.2d, v7.2d, v28.2d
  shl v1.2d, v13.2d, #51
  madd x23, x20, x11, x23
  adr z2.d, [z8.d, z13.d, lsl #3]
  mla z10.d, p0/m, z16.d, z16.d
  str x30, [x28, #1056]
  mul x30, x7, x10
  stp x30, x21, [x0, #-432]
  add x24, x24, x30
  madd x20, x20, x12, x24
  add x24, x8, x21
  sub v4.2d, v12.2d, v1.2d
  add x8, x9, x17
  str x17, [x28, #1072]
  smulh x17, x16, x12
  stp q7, q14, [x28, #160]
  sqrdmlah z11.d, z6.d, z16.d
  smulh x16, x16, x11
  ldp q19, q28, [x28, #128]
  madd x15, x25, x11, x15
  smulh x11, x26, x11
  mul z8.d, z23.d, z23.d
  madd x25, x25, x12, x23
  stp q2, q17, [x28, #32]
  add x23, x24, x17
  sqrdmulh z13.d, z9.d, z23.d
  smulh x24, x26, x12
  shl v12.2d, v5.2d, #51
  stp x22, x9, [x0, #-448]
  sub x17, x22, x9, lsl #52
  stp q15, q5, [x28, #96]
  ldp q1, q7, [x28, #160]
  sub x26, x20, x23, lsl #52
  add x12, x8, x16
  mul z14.d, z22.d, z26.d
  sub x22, x30, x21, lsl #52
  sqrdmulh z6.d, z29.d, z26.d
  ldp x8, x16, [x0, #0]
  sub v16.2d, v15.2d, v12.2d
  stp x20, x23, [x0, #-464]
  ldp q2, q17, [x28, #192]
  adr z26.d, [z4.d, z5.d, lsl #3]
  mla z10.d, p0/m, z23.d, z31.d
  ldp x30, x20, [x0, #16]
  add x17, x17, x23, lsl #4
  ldp q15, q12, [x28, #96]
  add x23, x22, x9, lsl #4
  ldp q4, q5, [x28, #288]
  adr z16.d, [z16.d, z30.d, lsl #3]
  sqrdmlah z11.d, z9.d, z31.d
  stp q27, q30, [x28, #64]
  sqrdmlah z13.d, z29.d, z0.d
  ldr x22, [x0, #328]
  mul z27.d, z23.d, z0.d
  lsl x9, x21, #4
  sqrdmulh z30.d, z9.d, z0.d
  stp x23, x9, [x0, #-496]
  mla z27.d, p0/m, z22.d, z31.d
  ldr x21, [x0, #360]
  add x23, x21, x21
  ldr x9, [x0, #344]
  ldr x21, [x0, #376]
  add v23.2d, v20.2d, v1.2d
  mla z8.d, p0/m, z22.d, z0.d
  add x14, x14, x11
  sqrdmlah z30.d, z29.d, z31.d
  shl v9.2d, v2.2d, #12
  sub x11, x8, x4
  sub x4, x16, x5
  stp q16, q26, [x28, #0]
  ldp q1, q22, [x28, #224]
  add v0.2d, v21.2d, v7.2d
  shl v29.2d, v3.2d, #51
  sub x5, x30, x6
  add v31.2d, v25.2d, v19.2d
  ldp q16, q26, [x28, #256]
  add v7.2d, v25.2d, v14.2d
  add x6, x22, x22
  shl v19.2d, v6.2d, #51
  add v25.2d, v10.2d, v15.2d
  add x22, x12, x24
  stp x25, x22, [x0, #-480]
  add x12, x26, x22, lsl #4
  stp x12, x17, [x0, #-512]
  sub x24, x20, x7
  add v15.2d, v10.2d, v18.2d
  lsl x25, x16, #12
  sub v10.2d, v14.2d, v19.2d
  add v14.2d, v20.2d, v8.2d
  add x26, x21, x21
  ldp q19, q20, [x28, #64]
  lsl x22, x20, #12
  add x12, x9, x9
  sub x17, x13, x6
  mul x7, x20, x26
  add x21, x15, x7
  lsl x9, x30, #12
  sub v18.2d, v18.2d, v29.2d
  sub x13, x2, x12
  stp x11, x17, [x0, #-416]
  mla z23.d, p0/m, z4.d, z5.d
  add v29.2d, v11.2d, v12.2d
  stp x4, x13, [x0, #-400]
  add v12.2d, v11.2d, v3.2d
  mul x15, x20, x23
  sub x2, x10, x26
  mla z14.d, p0/m, z1.d, z22.d
  smulh x11, x22, x26
  add v11.2d, v21.2d, v13.2d
  adr z21.d, [z10.d, z3.d, lsl #3]
  shl v10.2d, v1.2d, #12
  add v3.2d, v24.2d, v28.2d
  stp x24, x2, [x0, #-368]
  shl v28.2d, v4.2d, #12
  sqrdmlah z0.d, z28.d, z5.d
  smulh x17, x22, x23
  mul x4, x30, x23
  mla z15.d, p0/m, z2.d, z17.d
  sub x13, x19, x23
  stp x5, x13, [x0, #-384]
  madd x10, x30, x26, x15
  add v4.2d, v26.2d, v26.2d
  smulh x24, x9, x26
  add v28.2d, v30.2d, v20.2d
  madd x2, x16, x12, x4
  sqrdmlah z28.d, z10.d, z4.d
  sub x22, x16, x20
  mul x19, x16, x6
  smulh x5, x9, x23
  sub x13, x26, x12
  add v20.2d, v27.2d, v19.2d
  mla z14.d, p0/m, z2.d, z4.d
  lsl x15, x8, #12
  sub x4, x8, x30
  add x20, x14, x11
  sub x16, x23, x6
  sqrdmlah z11.d, z10.d, z22.d
  smulh x9, x25, x12
  smulh x26, x25, x6
  mla z20.d, p0/m, z1.d, z4.d
  ldr x30, [x28, #1056]
  add x14, x30, x10
  madd x23, x8, x12, x19
  mul x25, x8, x6
  add v19.2d, v24.2d, v6.2d
  add x30, x17, x24
  add v24.2d, v22.2d, v22.2d
  sqrdmlah z11.d, z9.d, z4.d
  add x19, x2, x7
  ldr x8, [x28, #1072]
  add x17, x8, x30
  smulh x24, x15, x6
  smulh x7, x15, x12
  ldr x8, [x28, #1040]
  add x6, x8, x19
  add v22.2d, v5.2d, v5.2d
  sqrdmlah z28.d, z9.d, z22.d
  shl v4.2d, v16.2d, #12
  sqrdmlah z29.d, z4.d, z26.d
  lsl x15, x22, #12
  madd x12, x22, x13, x6
  add x8, x2, x25
  lsl x19, x4, #12
  smulh x6, x15, x13
  mla z20.d, p0/m, z2.d, z22.d
  smulh x2, x15, x16
  sqrdmlah z19.d, z9.d, z24.d
  madd x15, x4, x16, x8
  add x8, x12, x25
  sqrdmlah z12.d, z9.d, z17.d
  shl v5.2d, v13.2d, #51
  add x10, x10, x23
  stp q18, q21, [x28, #320]
  shl v9.2d, v30.2d, #51
  ldp d17, d18, [x0, #176]
  shl v21.2d, v11.2d, #51
  str x8, [x28, #1056]
  smulh x8, x19, x16
  add x5, x5, x9
  add x9, x5, x11
  ldr x11, [x28, #1024]
  add x11, x11, x9
  smulh x9, x19, x13
  sub v8.2d, v8.2d, v5.2d
  add x19, x26, x7
  add x26, x30, x19
  mla z7.d, p0/m, z2.d, z24.d
  shl v5.2d, v28.2d, #51
  add x7, x11, x6
  add x30, x5, x24
  ldp x11, x6, [x0, #-464]
  sub v2.2d, v27.2d, v9.2d
  madd x5, x22, x16, x10
  sub v24.2d, v14.2d, v21.2d
  ldp q27, q9, [x28, #64]
  add x22, x14, x23
  adr z14.d, [z8.d, z6.d, lsl #3]
  shl v21.2d, v19.2d, #51
  add x16, x7, x24
  ldp q8, q6, [x28, #32]
  sqrdmlah z3.d, z4.d, z22.d
  sub v4.2d, v20.2d, v5.2d
  add x10, x26, x2
  adr z20.d, [z2.d, z13.d, lsl #3]
  ldp d5, d2, [x0, #160]
  sqrdmlah z29.d, z10.d, z22.d
  adr z13.d, [z24.d, z19.d, lsl #3]
  add x26, x30, x8
  movi v10.2d, #0xffffffffffffffff
  mla z31.d, p0/m, z16.d, z22.d
  sub v24.2d, v7.2d, v21.2d
  ldp q19, q7, [x28, #0]
  adr z21.d, [z4.d, z11.d, lsl #3]
  madd x2, x4, x13, x5
  ldp x30, x8, [x0, #-448]
  add x4, x10, x9
  add x13, x17, x19
  shl v4.2d, v12.2d, #51
  sub v11.2d, v13.2d, v17.2d
  sub x5, x25, x24, lsl #52
  sub x10, x23, x19, lsl #52
  shl v13.2d, v0.2d, #51
  add x9, x12, x11
  ushr v17.2d, v10.2d, #16
  adr z10.d, [z24.d, z12.d, lsl #3]
  add x25, x21, x15
  sub v24.2d, v15.2d, v4.2d
  sub x23, x15, x26, lsl #52
  shl v12.2d, v3.2d, #51
  shl v15.2d, v8.2d, #32
  add x12, x7, x6
  sub x11, x2, x4, lsl #52
  mla z25.d, p0/m, z16.d, z26.d
  add v4.2d, v11.2d, v8.2d
  sub v16.2d, v23.2d, v13.2d
  sub v26.2d, v21.2d, v18.2d
  add v11.2d, v26.2d, v6.2d
  stp q14, q20, [x28, #352]
  add x15, x10, x24, lsl #4
  adr z23.d, [z24.d, z30.d, lsl #3]
  sub v13.2d, v31.2d, v12.2d
  add x7, x23, x19, lsl #4
  ldp x6, x10, [x0, #-432]
  sub v21.2d, v19.2d, v8.2d
  sub v18.2d, v10.2d, v2.2d
  add v26.2d, v4.2d, v19.2d
  add v14.2d, v11.2d, v7.2d
  mla z25.d, p0/m, z1.d, z22.d
  sub v20.2d, v7.2d, v6.2d
  ldp q24, q30, [x28, #352]
  ldp d31, d12, [x0, #144]
  ldp x24, x23, [x0, #-368]
  adr z10.d, [z16.d, z3.d, lsl #3]
  shl v2.2d, v6.2d, #32
  adr z4.d, [z13.d, z29.d, lsl #3]
  add x19, x14, x30
  and v11.16b, v2.16b, v17.16b
  add v1.2d, v18.2d, v7.2d
  ssra v21.2d, v26.2d, #32
  ssra v20.2d, v14.2d, #32
  stp x5, x15, [x0, #-352]
  add v22.2d, v4.2d, v6.2d
  ldp x14, x30, [x0, #-384]
  sub v16.2d, v23.2d, v5.2d
  ssra v10.2d, v6.2d, #16
  add x5, x11, x26, lsl #4
  stp x7, x5, [x0, #-336]
  ldp x15, x11, [x0, #-480]
  shl v3.2d, v29.2d, #51
  shl v13.2d, v9.2d, #51
  sub v2.2d, v27.2d, v13.2d
  adr z18.d, [z2.d, z0.d, lsl #3]
  add v4.2d, v1.2d, v18.2d
  sub v23.2d, v18.2d, v7.2d
  movi v5.16b, #0
  add x7, x17, x8
  ldp d6, d29, [x0, #128]
  add x5, x21, x6
  add v9.2d, v22.2d, v11.2d
  ldp x17, x8, [x0, #-400]
  sub v27.2d, v25.2d, v3.2d
  trn1 v13.4s, v26.4s, v21.4s
  trn1 v2.4s, v14.4s, v20.4s
  add x21, x20, x26
  ldp q0, q1, [x28, #320]
  sub v7.2d, v1.2d, v29.2d
  sub v22.2d, v10.2d, v19.2d
  sub v11.2d, v30.2d, v12.2d
  ssra v9.2d, v8.2d, #16
  ssra v23.2d, v4.2d, #32
  lsl x6, x24, #12
  add x26, x20, x10
  adr z25.d, [z27.d, z28.d, lsl #3]
  and v3.16b, v13.16b, v17.16b
  add v26.2d, v16.2d, v19.2d
  add v14.2d, v26.2d, v10.2d
  ssra v22.2d, v14.2d, #32
  trn1 v1.4s, v14.4s, v22.4s
  and v29.16b, v2.16b, v17.16b
  add x20, x2, x15
  ldp x10, x2, [x0, #-416]
  smulh x15, x6, x30
  add v30.2d, v11.2d, v18.2d
  str x21, [x28, #1072]
  mul x21, x24, x30
  str x26, [x28, #1040]
  lsl x26, x14, #12
  str x12, [x28, #1024]
  smulh x12, x26, x23
  and v12.16b, v15.16b, v17.16b
  add v27.2d, v25.2d, v8.2d
  str x22, [x28, #1088]
  lsl x22, x10, #12
  str x13, [x28, #1104]
  smulh x13, x22, x8
  ssra v3.2d, v23.2d, #16
  ssra v29.2d, v21.2d, #16
  str x24, [x28, #1120]
  mul x24, x24, x23
  str x20, [x28, #1136]
  mul x20, x14, x30
  add v28.2d, v30.2d, v9.2d
  sub v13.2d, v9.2d, v18.2d
  neg v16.2d, v9.2d
  smulh x6, x6, x23
  smulh x26, x26, x30
  ldp q19, q26, [x0, #544]
  add v14.2d, v27.2d, v12.2d
  add x15, x15, x12
  add x12, x4, x11
  madd x11, x14, x23, x21
  trn1 v2.4s, v4.4s, v23.4s
  ssra v13.2d, v28.2d, #32
  madd x21, x17, x8, x20
  ssra v14.2d, v20.2d, #16
  sub v11.2d, v0.2d, v6.2d
  ext v15.16b, v3.16b, v5.16b, #8
  mul x20, x17, x2
  ext v25.16b, v29.16b, v5.16b, #8
  str x4, [x28, #1152]
  mul x4, x10, x2
  and v8.16b, v1.16b, v17.16b
  and v21.16b, v2.16b, v17.16b
  smulh x22, x22, x2
  ldp q30, q18, [x0, #512]
  sub v27.2d, v29.2d, v25.2d
  add v12.2d, v7.2d, v9.2d
  ssra v16.2d, v12.2d, #32
  madd x20, x10, x8, x20
  ssra v21.2d, v22.2d, #16
  sub x30, x30, x2
  sub v4.2d, v24.2d, v31.2d
  sub v23.2d, v3.2d, v15.2d
  ssra v8.2d, v13.2d, #16
  str x30, [x28, #1168]
  ldr x30, [x28, #1056]
  add x30, x30, x4
  add x4, x21, x4
  add x21, x21, x24
  shl v20.2d, v26.2d, #2
  ext v0.16b, v21.16b, v5.16b, #8
  sub v6.2d, v21.2d, v0.2d
  add v1.2d, v11.2d, v14.2d
  neg v2.2d, v14.2d
  stp q23, q27, [x0, #672]
  ldp q29, q25, [x0, #448]
  add x19, x19, x11
  add x9, x9, x21
  ssra v2.2d, v1.2d, #32
  add v7.2d, v4.2d, v10.2d
  shl v9.2d, v19.2d, #2
  add x21, x25, x4
  ldp q22, q24, [x0, #672]
  sub v31.2d, v14.2d, v10.2d
  lsl x25, x17, #12
  smulh x4, x25, x2
  add x2, x4, x13
  add x4, x15, x2
  smulh x13, x25, x8
  trn1 v3.4s, v12.4s, v16.4s
  ext v15.16b, v8.16b, v5.16b, #8
  ldr d26, [x0, #672]
  add x25, x5, x24
  shl v21.2d, v18.2d, #2
  ldr d0, [x0, #688]
  shl v11.2d, v30.2d, #2
  add x5, x11, x20
  add x24, x16, x22
  add x11, x7, x15
  sub v23.2d, v8.2d, v15.2d
  stp q23, q6, [x0, #640]
  ldr d27, [x0, #656]
  and v4.16b, v3.16b, v17.16b
  add x16, x12, x4
  sub x7, x10, x14
  ldr x15, [x28, #1136]
  add x12, x15, x5
  add v19.2d, v7.2d, v14.2d
  ssra v31.2d, v19.2d, #32
  trn1 v10.4s, v19.4s, v31.4s
  ldr x4, [x28, #1104]
  add x10, x4, x2
  ssra v4.2d, v2.2d, #16
  add x14, x26, x13
  ldr x15, [x28, #1088]
  add x5, x15, x20
  add x4, x14, x22
  add x2, x14, x6
  ldr x26, [x28, #1024]
  add x13, x26, x2
  ldr d12, [x0, #640]
  mov v11.d[0], v12.d[0]
  trn1 v18.4s, v1.4s, v2.4s
  ldr x15, [x28, #1040]
  add x20, x15, x6
  mov v20.d[0], v0.d[0]
  sub x22, x23, x8
  ldr x14, [x28, #1120]
  sub x26, x17, x14
  shl v30.2d, v29.2d, #2
  shl v8.2d, v24.2d, #12
  lsl x2, x7, #12
  trn1 v15.4s, v28.4s, v13.4s
  ldp q23, q6, [x0, #640]
  mov v9.d[0], v26.d[0]
  mul z3.d, z24.d, z20.d
  sub x15, x19, x11, lsl #52
  lsl x6, x26, #12
  ldr x23, [x28, #1168]
  madd x8, x7, x23, x21
  smulh x17, x6, x23
  add x14, x16, x17
  sqrdmulh z7.d, z8.d, z20.d
  ext v14.16b, v4.16b, v5.16b, #8
  ldp x19, x21, [x0, #-480]
  madd x16, x26, x22, x9
  sub x17, x25, x20, lsl #52
  and v19.16b, v15.16b, v17.16b
  ldr x9, [x28, #1072]
  add x25, x9, x4
  mul z12.d, z24.d, z9.d
  and v1.16b, v10.16b, v17.16b
  sqrdmulh z2.d, z8.d, z9.d
  madd x9, x26, x23, x12
  shl v0.2d, v22.2d, #12
  smulh x4, x6, x22
  madd x26, x7, x22, x9
  ssra v19.2d, v31.2d, #16
  sub v29.2d, v4.2d, v14.2d
  smulh x12, x2, x22
  ssra v1.2d, v16.2d, #16
  mul z28.d, z22.d, z9.d
  add x6, x14, x12
  add x7, x13, x4
  add x9, x17, x11, lsl #4
  mov v21.d[0], v27.d[0]
  sub x22, x16, x7, lsl #52
  add x14, x22, x6, lsl #4
  ldp x12, x13, [x0, #-496]
  and v13.16b, v18.16b, v17.16b
  ext v26.16b, v13.16b, v5.16b, #8
  sub v15.2d, v13.2d, v26.2d
  sub x4, x5, x10, lsl #52
  ldp x17, x11, [x0, #-512]
  sqrdmulh z10.d, z0.d, z9.d
  stp q15, q29, [x0, #576]
  ldr d8, [x0, #576]
  shl v31.2d, v6.2d, #12
  mla z12.d, p0/m, z22.d, z20.d
  sub x16, x19, x21, lsl #52
  add x22, x15, x7, lsl #4
  mla z28.d, p0/m, z6.d, z21.d
  ldp x5, x19, [x0, #-336]
  ext v4.16b, v19.16b, v5.16b, #8
  ldp q14, q16, [x0, #576]
  sqrdmulh z27.d, z31.d, z11.d
  sqrdmlah z10.d, z31.d, z21.d
  smulh x21, x2, x23
  add x15, x25, x21
  sub x7, x30, x24, lsl #52
  sub x2, x8, x15, lsl #52
  ldr d18, [x0, #592]
  sub x23, x26, x6, lsl #52
  add x25, x23, x15, lsl #4
  add x21, x25, x13
  add x30, x21, x11
  and x8, x30, #0xffffffff
  ext v13.16b, v1.16b, v5.16b, #8
  mul z26.d, z6.d, z11.d
  ldp x26, x6, [x0, #-352]
  ldp q15, q29, [x0, #480]
  add x23, x16, x20, lsl #4
  add x15, x9, x13, asr #16
  add x25, x4, x24, lsl #4
  ldr x21, [x28, #1152]
  add x16, x7, x21, lsl #4
  sub v31.2d, v19.2d, v4.2d
  sub v5.2d, v1.2d, v13.2d
  shl v19.2d, v23.2d, #12
  mul z4.d, z23.d, z11.d
  add x20, x2, x10, lsl #4
  sub x9, x17, x12
  add x4, x22, x13
  add x24, x14, x12
  sqrdmulh z1.d, z19.d, z11.d
  sub v13.2d, v23.2d, v22.2d
  sqrdmlah z2.d, z0.d, z20.d
  ubfiz x7, x12, #32, #16
  stp q5, q31, [x0, #608]
  sub v0.2d, v6.2d, v24.2d
  sub v5.2d, v20.2d, v21.2d
  sub v31.2d, v14.2d, v23.2d
  sub x21, x11, x13
  ubfiz x2, x13, #32, #16
  add x10, x4, x2
  add x22, x10, x12, asr #16
  mov v30.d[0], v8.d[0]
  mla z26.d, p0/m, z23.d, z21.d
  add v8.2d, v28.2d, v3.2d
  shl v23.2d, v25.2d, #2
  sqrdmlah z27.d, z19.d, z21.d
  sub v25.2d, v11.2d, v30.2d
  sub v19.2d, v9.2d, v11.2d
  add x14, x24, x7
  add v11.2d, v28.2d, v4.2d
  mov v23.d[0], v18.d[0]
  add x13, x20, x12
  shl v28.2d, v13.2d, #12
  add x4, x21, x30, asr #32
  shl v18.2d, v7.2d, #51
  stp q31, q25, [x28, #576]
  add v31.2d, v10.2d, v1.2d
  add x2, x19, x23
  mla z8.d, p0/m, z0.d, z5.d
  add x10, x2, x22
  add x24, x13, x17
  add x7, x25, x11
  sub x20, x23, x11
  add v25.2d, v10.2d, v7.2d
  mla z11.d, p0/m, z13.d, z19.d
  sub x12, x22, x23
  add x21, x12, x10, asr #32
  stp q3, q7, [x28, #544]
  sub v10.2d, v3.2d, v18.2d
  add v3.2d, v12.2d, v26.2d
  add x30, x16, x17
  add x19, x14, x4, asr #16
  add x2, x30, x15
  sub x13, x15, x17
  add x25, x13, x2, asr #32
  sqrdmlah z31.d, z28.d, z19.d
  shl v18.2d, v29.2d, #2
  add x11, x9, x24, asr #32
  and x12, x24, #0xffffffff
  add x16, x7, x23
  add v29.2d, v2.2d, v27.2d
  str q17, [x28, #1056]
  shl v17.2d, v0.2d, #12
  sqrdmlah z25.d, z17.d, z5.d
  add x14, x20, x16, asr #32
  shl v7.2d, v7.2d, #3
  shl v15.2d, v15.2d, #2
  adr z10.d, [z10.d, z2.d, lsl #3]
  mla z3.d, p0/m, z0.d, z19.d
  and x30, x16, #0xffffffff
  ubfiz x17, x4, #32, #16
  sqrdmlah z29.d, z17.d, z19.d
  ldr d0, [x0, #608]
  ldr d17, [x0, #624]
  and x13, x2, #0xffffffff
  stp q10, q7, [x28, #416]
  ubfiz x9, x11, #32, #16
  shl v19.2d, v2.2d, #51
  and x24, x10, #0xffffffff
  sqrdmlah z29.d, z28.d, z5.d
  shl v10.2d, v25.2d, #51
  mla z3.d, p0/m, z13.d, z5.d
  orr x7, x8, x17
  neg x23, x22
  add x20, x5, x15
  ldp q7, q28, [x0, #608]
  ubfiz x16, x14, #32, #16
  orr x4, x12, x9
  stp q12, q2, [x28, #512]
  add x2, x6, x22
  sub v13.2d, v12.2d, v19.2d
  shl v5.2d, v16.2d, #12
  sub x10, x19, x15
  stp q8, q25, [x28, #480]
  sub v2.2d, v8.2d, v10.2d
  mov v18.d[0], v17.d[0]
  mul z12.d, z16.d, z30.d
  add x8, x7, x11, asr #16
  orr x17, x30, x16
  add x5, x4, x14, asr #16
  add x12, x23, x2, asr #32
  sqrdmulh z19.d, z5.d, z30.d
  ldr x9, [x0, #696]
  mul z8.d, z14.d, z30.d
  ubfiz x6, x25, #32, #16
  sub v10.2d, v16.2d, v6.2d
  neg x22, x19
  adr z17.d, [z13.d, z25.d, lsl #3]
  sub v6.2d, v21.2d, v23.2d
  mov v15.d[0], v0.d[0]
  orr x15, x13, x6
  add x7, x26, x19
  add x11, x20, x19
  ubfiz x30, x21, #32, #16
  add x16, x10, x11, asr #32
  mla z12.d, p0/m, z14.d, z23.d
  orr x4, x24, x30
  ldr x14, [x0, #680]
  stp q10, q6, [x28, #608]
  add x23, x22, x7, asr #32
  shl v13.2d, v28.2d, #12
  and x13, x11, #0xffffffff
  ldr x6, [x0, #648]
  adr z25.d, [z2.d, z29.d, lsl #3]
  mul z21.d, z28.d, z15.d
  ubfiz x26, x12, #32, #16
  ubfiz x20, x16, #32, #16
  and x19, x2, #0xffffffff
  add x10, x17, x25, asr #16
  stp q3, q29, [x28, #448]
  sqrdmulh z0.d, z13.d, z15.d
  shl v10.2d, v7.2d, #12
  add x24, x4, x16, asr #16
  mul x30, x9, x9
  orr x22, x19, x26
  mul z6.d, z7.d, z15.d
  orr x11, x13, x20
  ldr x2, [x0, #664]
  add x17, x11, x12, asr #16
  ubfiz x25, x23, #32, #16
  sqrdmulh z2.d, z10.d, z15.d
  stp x5, x8, [x0, #48]
  and x4, x7, #0xffffffff
  add x16, x22, x23, asr #16
  orr x19, x4, x25
  lsl x26, x9, #12
  add x13, x9, x9
  stp x19, x16, [x0, #0]
  mla z21.d, p0/m, z7.d, z18.d
  smulh x20, x26, x9
  mul x11, x14, x13
  shl v3.2d, v14.2d, #12
  add x12, x15, x21, asr #16
  mul x5, x14, x14
  sqrdmlah z0.d, z10.d, z18.d
  stp x12, x10, [x0, #32]
  stp x17, x24, [x0, #16]
  lsl x8, x14, #12
  stp q25, q17, [x28, #384]
  lsl x7, x6, #12
  mul x22, x6, x6
  mla z6.d, p0/m, z16.d, z23.d
  add x23, x14, x14
  lsl x4, x2, #12
  sqrdmulh z29.d, z3.d, z30.d
  smulh x25, x8, x13
  smulh x19, x7, x6
  mul x16, x2, x2
  sqrdmlah z19.d, z3.d, z23.d
  sqrdmlah z2.d, z5.d, z23.d
  smulh x26, x8, x14
  lsl x15, x20, #4
  smulh x21, x4, x2
  stp x30, x20, [x0, #-240]
  stp x11, x25, [x0, #-256]
  mul z10.d, z28.d, z18.d
  madd x12, x2, x13, x5
  add x10, x2, x2
  ldr x17, [x0, #584]
  smulh x24, x7, x10
  sub v25.2d, v28.2d, v24.2d
  sub v17.2d, v16.2d, v28.2d
  ldp q3, q5, [x28, #512]
  smulh x8, x4, x13
  sub v24.2d, v20.2d, v18.2d
  sub v16.2d, v18.2d, v23.2d
  smulh x5, x4, x23
  sub v28.2d, v7.2d, v22.2d
  sub v20.2d, v9.2d, v15.2d
  add x4, x26, x8
  sub x26, x11, x25, lsl #52
  add x8, x26, x4, lsl #4
  mul x11, x2, x23
  sub v23.2d, v15.2d, v30.2d
  add v22.2d, v21.2d, v12.2d
  madd x26, x6, x23, x16
  smulh x16, x7, x23
  sub v9.2d, v14.2d, v7.2d
  shl v15.2d, v17.2d, #12
  sqrdmulh z30.d, z13.d, z18.d
  add v14.2d, v0.2d, v19.2d
  smulh x23, x7, x13
  add v7.2d, v6.2d, v10.2d
  stp q25, q24, [x28, #672]
  add v13.2d, v6.2d, v8.2d
  mla z22.d, p0/m, z17.d, z23.d
  add v18.2d, v2.2d, v29.2d
  madd x7, x6, x13, x11
  stp q28, q20, [x28, #640]
  shl v25.2d, v9.2d, #12
  sub x13, x12, x4, lsl #52
  stp x12, x4, [x0, #-272]
  add v24.2d, v4.2d, v7.2d
  ldp q6, q28, [x28, #544]
  mla z13.d, p0/m, z9.d, z23.d
  sqrdmlah z14.d, z15.d, z23.d
  add x11, x21, x16
  sub x12, x30, x20, lsl #52
  ldr x4, [x0, #616]
  ldr x21, [x0, #632]
  add x16, x5, x23
  add v20.2d, v11.2d, v10.2d
  add v4.2d, v26.2d, v21.2d
  ldp q7, q11, [x28, #480]
  ldp q10, q26, [x28, #672]
  sqrdmlah z14.d, z25.d, z16.d
  sub x30, x6, x17
  stp x7, x16, [x0, #-288]
  mul x20, x6, x10
  ldr x5, [x0, #600]
  add x23, x12, x25, lsl #4
  add v21.2d, v2.2d, v30.2d
  sqrdmlah z18.d, z25.d, z23.d
  mla z24.d, p0/m, z17.d, z16.d
  add x7, x13, x16, lsl #4
  stp x7, x8, [x0, #-320]
  stp x23, x15, [x0, #-304]
  mla z22.d, p0/m, z9.d, z16.d
  shl v2.2d, v14.2d, #51
  sub v25.2d, v22.2d, v2.2d
  lsl x10, x17, #12
  add v23.2d, v27.2d, v0.2d
  add v17.2d, v4.2d, v3.2d
  shl v9.2d, v29.2d, #51
  add v2.2d, v1.2d, v21.2d
  shl v27.2d, v19.2d, #51
  ldp q0, q3, [x28, #640]
  sub x12, x5, x2
  add v1.2d, v4.2d, v12.2d
  add v21.2d, v20.2d, v6.2d
  ldp q4, q6, [x28, #448]
  sub v12.2d, v12.2d, v27.2d
  sub x25, x2, x5
  sub v27.2d, v8.2d, v9.2d
  sqrdmlah z2.d, z15.d, z16.d
  add x13, x5, x5
  shl v9.2d, v18.2d, #51
  lsl x16, x5, #12
  sub x7, x14, x4
  adr z15.d, [z12.d, z29.d, lsl #3]
  shl v16.2d, v10.2d, #12
  add v12.2d, v24.2d, v8.2d
  sub x8, x4, x14
  add v8.2d, v20.2d, v13.2d
  mul z20.d, z10.d, z26.d
  sub v13.2d, v13.2d, v9.2d
  add v9.2d, v23.2d, v19.2d
  add v31.2d, v31.2d, v30.2d
  add v30.2d, v23.2d, v5.2d
  add v23.2d, v24.2d, v7.2d
  stp q27, q15, [x28, #704]
  ldp q5, q24, [x28, #608]
  sqrdmulh z7.d, z16.d, z26.d
  sub x23, x21, x9
  add v27.2d, v31.2d, v28.2d
  madd x15, x21, x21, x26
  add v15.2d, v31.2d, v18.2d
  adr z28.d, [z25.d, z18.d, lsl #3]
  lsl x2, x21, #12
  adr z31.d, [z13.d, z19.d, lsl #3]
  add x14, x21, x21
  sqrdmulh z25.d, z16.d, z3.d
  madd x26, x4, x14, x20
  smulh x20, x2, x21
  mul z18.d, z0.d, z3.d
  add v13.2d, v2.2d, v11.2d
  add v19.2d, v22.2d, v4.2d
  shl v16.2d, v0.2d, #12
  madd x2, x4, x4, x22
  stp q31, q28, [x28, #736]
  ldp q11, q22, [x28, #576]
  lsl x22, x4, #12
  sub x9, x9, x21
  mul x21, x17, x17
  sub x6, x17, x6
  stp x6, x30, [x0, #-224]
  stp x12, x25, [x0, #-208]
  smulh x6, x10, x17
  smulh x30, x22, x14
  add v4.2d, v2.2d, v29.2d
  stp x8, x7, [x0, #-192]
  mul x12, x17, x13
  sqrdmulh z31.d, z16.d, z3.d
  stp x23, x9, [x0, #-176]
  add x25, x4, x4
  mul x8, x5, x5
  mla z18.d, p0/m, z5.d, z24.d
  smulh x7, x22, x4
  shl v28.2d, v5.2d, #12
  add v2.2d, v27.2d, v7.2d
  smulh x23, x16, x5
  sqrdmlah z25.d, z16.d, z26.d
  smulh x9, x10, x13
  add v29.2d, v21.2d, v20.2d
  shl v27.2d, v2.2d, #51
  add x22, x24, x30
  mul x4, x5, x25
  smulh x13, x16, x14
  madd x24, x5, x14, x2
  smulh x30, x10, x25
  add x5, x23, x30
  ldp x2, x23, [x0, #-256]
  str x23, [x28, #1136]
  ldp x30, x23, [x0, #-272]
  add x19, x19, x7
  sqrdmlah z31.d, z28.d, z24.d
  add x7, x11, x20
  add x11, x7, x5
  smulh x20, x16, x25
  mul z16.d, z10.d, z3.d
  mul z21.d, z5.d, z22.d
  mla z16.d, p0/m, z0.d, z26.d
  sub v29.2d, v29.2d, v27.2d
  madd x16, x17, x25, x8
  sub v27.2d, v5.2d, v10.2d
  smulh x25, x10, x14
  shl v5.2d, v11.2d, #12
  madd x8, x17, x14, x4
  sqrdmulh z10.d, z28.d, z22.d
  add x10, x19, x13
  add x17, x24, x21
  add x14, x24, x30
  ldp x4, x19, [x0, #-240]
  mul z28.d, z11.d, z22.d
  ldp x13, x24, [x0, #-288]
  sub v3.2d, v3.2d, v22.2d
  add x30, x26, x12
  add x26, x26, x2
  sub v0.2d, v11.2d, v0.2d
  add x2, x20, x25
  sub x20, x21, x6, lsl #52
  mla z21.d, p0/m, z11.d, z24.d
  add x25, x10, x23
  sqrdmulh z11.d, z5.d, z22.d
  add x21, x10, x6
  sqrdmlah z10.d, z5.d, z24.d
  add v22.2d, v14.2d, v6.2d
  sub x23, x8, x2, lsl #52
  sub v5.2d, v26.2d, v24.2d
  add x10, x15, x4
  add v6.2d, v30.2d, v25.2d
  str x30, [x28, #1104]
  ldp x4, x30, [x0, #-224]
  str x11, [x28, #1088]
  add x11, x22, x9
  add x7, x7, x19
  add v26.2d, v31.2d, v7.2d
  adr z24.d, [z29.d, z6.d, lsl #3]
  str x11, [x28, #1024]
  ldp x19, x11, [x0, #-192]
  add v30.2d, v18.2d, v28.2d
  add x23, x23, x5, lsl #4
  sub x12, x12, x9, lsl #52
  add x12, x12, x6, lsl #4
  shl v7.2d, v27.2d, #12
  add x6, x8, x13
  add v29.2d, v17.2d, v16.2d
  add v17.2d, v13.2d, v26.2d
  shl v13.2d, v6.2d, #51
  ldp x8, x13, [x0, #-176]
  add v26.2d, v18.2d, v20.2d
  str x6, [x28, #1040]
  ldr x6, [x28, #1136]
  add x22, x22, x6
  sub x6, x16, x5, lsl #52
  stp x20, x12, [x0, #-160]
  add x5, x6, x9, lsl #4
  stp x5, x23, [x0, #-144]
  lsl x20, x19, #12
  smulh x12, x20, x11
  add v6.2d, v31.2d, v11.2d
  ldp x6, x9, [x0, #-208]
  sub v18.2d, v29.2d, v13.2d
  shl v20.2d, v0.2d, #12
  add v31.2d, v15.2d, v6.2d
  ldp q29, q13, [x28, #416]
  add v15.2d, v4.2d, v11.2d
  add v6.2d, v25.2d, v10.2d
  sqrdmlah z17.d, z7.d, z5.d
  add v4.2d, v12.2d, v28.2d
  add v11.2d, v16.2d, v21.2d
  ldp q25, q12, [x28, #448]
  add v28.2d, v22.2d, v6.2d
  madd x5, x19, x11, x14
  add x23, x2, x24
  add v16.2d, v8.2d, v30.2d
  mla z16.d, p0/m, z0.d, z3.d
  add x14, x15, x16
  shl v22.2d, v15.2d, #51
  sqrdmlah z31.d, z20.d, z3.d
  ldp q6, q8, [x28, #384]
  madd x24, x4, x30, x17
  add v30.2d, v19.2d, v11.2d
  lsl x15, x8, #12
  sqrdmlah z28.d, z7.d, z3.d
  add v19.2d, v23.2d, v26.2d
  add x16, x11, x11
  lsl x17, x6, #12
  add x11, x9, x9
  add v11.2d, v9.2d, v10.2d
  sub v7.2d, v4.2d, v22.2d
  smulh x15, x15, x13
  str x2, [x28, #1120]
  lsl x2, x4, #12
  str x24, [x28, #1168]
  add x24, x13, x13
  madd x8, x8, x13, x10
  add v23.2d, v1.2d, v21.2d
  adr z26.d, [z18.d, z17.d, lsl #3]
  shl v9.2d, v13.2d, #32
  sqrdmlah z28.d, z20.d, z5.d
  shl v10.2d, v11.2d, #51
  mla z30.d, p0/m, z27.d, z3.d
  sub v4.2d, v23.2d, v10.2d
  ssra v24.2d, v13.2d, #16
  adr z22.d, [z7.d, z14.d, lsl #3]
  smulh x13, x2, x30
  madd x10, x19, x24, x26
  ldp q1, q21, [x28, #736]
  add v18.2d, v26.2d, v13.2d
  shl v20.2d, v12.2d, #51
  mla z30.d, p0/m, z0.d, z5.d
  ldr q3, [x28, #1056]
  and v23.16b, v9.16b, v3.16b
  shl v10.2d, v31.2d, #51
  smulh x30, x20, x24
  add v7.2d, v22.2d, v6.2d
  madd x19, x6, x9, x14
  smulh x26, x17, x9
  add x20, x25, x12
  add v14.2d, v18.2d, v23.2d
  add x14, x7, x15
  add x9, x21, x13
  mla z19.d, p0/m, z27.d, z5.d
  sub v26.2d, v24.2d, v6.2d
  sub v12.2d, v16.2d, v10.2d
  add v0.2d, v7.2d, v24.2d
  adr z9.d, [z4.d, z15.d, lsl #3]
  smulh x25, x2, x11
  ssra v14.2d, v29.2d, #16
  madd x12, x6, x24, x5
  shl v22.2d, v28.2d, #51
  add x7, x22, x30
  ldr x15, [x28, #1088]
  add x21, x15, x26
  smulh x13, x17, x24
  ldr x5, [x28, #1104]
  madd x22, x4, x11, x5
  sub v18.2d, v25.2d, v20.2d
  adr z23.d, [z18.d, z2.d, lsl #3]
  add v27.2d, v9.2d, v8.2d
  ldr x30, [x28, #1024]
  add x15, x30, x25
  ldr x26, [x28, #1040]
  madd x11, x6, x16, x26
  ssra v26.2d, v0.2d, #32
  sub v5.2d, v30.2d, v22.2d
  adr z16.d, [z5.d, z31.d, lsl #3]
  add v10.2d, v21.2d, v23.2d
  adr z7.d, [z12.d, z11.d, lsl #3]
  add v4.2d, v7.2d, v29.2d
  madd x5, x4, x16, x19
  ldp q15, q25, [x28, #704]
  ld1r {v20.16b}, [x27]
  add v18.2d, v16.2d, v13.2d
  sub v2.2d, v8.2d, v13.2d
  add v9.2d, v18.2d, v8.2d
  smulh x30, x17, x16
  sub v30.2d, v23.2d, v8.2d
  shl v22.2d, v17.2d, #51
  add v5.2d, v27.2d, v23.2d
  ldp x25, x6, [x0, #-288]
  sub v31.2d, v6.2d, v29.2d
  ssra v2.2d, v9.2d, #32
  trn1 v21.4s, v9.4s, v2.4s
  add v12.2d, v10.2d, v14.2d
  sub v11.2d, v14.2d, v23.2d
  add v7.2d, v4.2d, v6.2d
  add x26, x20, x13
  madd x19, x4, x24, x11
  smulh x17, x2, x24
  add x20, x23, x30
  smulh x13, x2, x16
  ssra v30.2d, v5.2d, #32
  sub v16.2d, v19.2d, v22.2d
  ldp q13, q18, [x1, #96]
  trn1 v8.4s, v0.4s, v26.4s
  sub v17.2d, v18.2d, v20.2d
  ssra v31.2d, v7.2d, #32
  sub x4, x8, x14, lsl #52
  sub x11, x10, x7, lsl #52
  ldp q27, q9, [x1, #64]
  ssra v11.2d, v12.2d, #32
  add x24, x21, x13
  shl v10.2d, v29.2d, #32
  ldp d23, d4, [x0, #32]
  adr z6.d, [z16.d, z28.d, lsl #3]
  sub x23, x12, x26, lsl #52
  sub x30, x22, x15, lsl #52
  and v19.16b, v8.16b, v3.16b
  add v22.2d, v25.2d, v14.2d
  and v0.16b, v10.16b, v3.16b
  add v18.2d, v6.2d, v29.2d
  ldp x2, x16, [x0, #-304]
  ldp q16, q28, [x1, #32]
  ssra v19.2d, v11.2d, #16
  ldr x8, [x28, #1168]
  sub x10, x8, x9, lsl #52
  add x21, x20, x17
  ldp q8, q25, [x1, #0]
  trn1 v10.4s, v5.4s, v30.4s
  ldp x13, x12, [x0, #-144]
  neg v6.2d, v14.2d
  add x22, x23, x21, lsl #4
  trn1 v29.4s, v7.4s, v31.4s
  sub x8, x5, x24, lsl #52
  add x20, x30, x9, lsl #4
  add v5.2d, v18.2d, v0.2d
  and v14.16b, v10.16b, v3.16b
  ldp x17, x23, [x0, #-320]
  and v7.16b, v21.16b, v3.16b
  and v18.16b, v29.16b, v3.16b
  ldp q0, q10, [x0, #640]
  ssra v6.2d, v22.2d, #32
  sub v21.2d, v13.2d, v20.2d
  add x5, x11, x26, lsl #4
  sub v29.2d, v9.2d, v20.2d
  sub v13.2d, v27.2d, v20.2d
  ssra v14.2d, v26.2d, #16
  sub x30, x25, x6, lsl #52
  sub x9, x19, x21, lsl #52
  add x11, x9, x24, lsl #4
  ldp x26, x25, [x0, #-160]
  trn1 v9.4s, v12.4s, v11.4s
  ext v27.16b, v19.16b, v19.16b, #8
  ssra v18.2d, v30.2d, #16
  add x6, x8, x15, lsl #4
  ssra v7.2d, v31.2d, #16
  sub v26.2d, v28.2d, v20.2d
  sub x19, x17, x2
  sub v12.2d, v16.2d, v20.2d
  sub v11.2d, v25.2d, v20.2d
  ssra v5.2d, v2.2d, #16
  sub v30.2d, v8.2d, v20.2d
  ldp q31, q28, [x0, #672]
  trn1 v16.4s, v22.4s, v6.4s
  sub v25.2d, v27.2d, v19.2d
  zip1 v2.2d, v0.2d, v23.2d
  ext v8.16b, v14.16b, v14.16b, #8
  ldr x21, [x28, #1120]
  add x9, x10, x21, lsl #4
  and v20.16b, v9.16b, v3.16b
  and v22.16b, v16.16b, v3.16b
  adr z19.d, [z27.d, z25.d, lsl #1]
  ubfiz x24, x2, #32, #16
  add x8, x30, x14, lsl #4
  ldp d0, d23, [x0, #48]
  ext v9.16b, v18.16b, v18.16b, #8
  add x15, x22, x2
  add x10, x15, x24
  add x21, x5, x16
  ubfiz x30, x16, #32, #16
  add v16.2d, v25.2d, v25.2d
  sub v27.2d, v8.2d, v14.2d
  add v25.2d, v1.2d, v24.2d
  add v14.2d, v25.2d, v5.2d
  sub v1.2d, v5.2d, v24.2d
  add x14, x21, x30
  zip1 v25.2d, v10.2d, v4.2d
  add x22, x14, x2, asr #16
  sub v24.2d, v9.2d, v18.2d
  add x15, x11, x16
  neg v10.2d, v5.2d
  add x24, x4, x7, lsl #4
  add x5, x24, x16, asr #16
  add v4.2d, v15.2d, v5.2d
  mov v13.d[0], v16.d[0]
  adr z18.d, [z8.d, z27.d, lsl #1]
  add v15.2d, v27.2d, v27.2d
  ssra v1.2d, v14.2d, #32
  zip1 v5.2d, v28.2d, v23.2d
  ssra v10.2d, v4.2d, #32
  add v16.2d, v24.2d, v24.2d
  ext v8.16b, v7.16b, v7.16b, #8
  add x21, x15, x23
  sub x30, x23, x16
  shl v27.2d, v25.2d, #12
  zip1 v28.2d, v31.2d, v0.2d
  mov v29.d[0], v15.d[0]
  add x14, x6, x2
  mul z23.d, z2.d, z13.d
  add x11, x30, x21, asr #32
  mul z31.d, z25.d, z13.d
  sub v0.2d, v8.2d, v7.2d
  mov v21.d[0], v16.d[0]
  sqrdmulh z15.d, z27.d, z13.d
  add x4, x20, x23
  add x7, x14, x17
  add x24, x9, x17
  add x15, x24, x5
  ssra v20.2d, v1.2d, #16
  shl v7.2d, v5.2d, #12
  trn1 v16.4s, v14.4s, v1.4s
  ssra v22.2d, v10.2d, #16
  trn1 v14.4s, v4.4s, v10.4s
  mul z1.d, z5.d, z21.d
  and x16, x21, #0xffffffff
  add v4.2d, v0.2d, v0.2d
  and x6, x7, #0xffffffff
  sub x2, x8, x23
  add x30, x19, x7, asr #32
  mla z31.d, p0/m, z2.d, z29.d
  mov v17.d[0], v4.d[0]
  stp q19, q18, [x0, #512]
  mul z10.d, z5.d, z17.d
  add x20, x12, x8
  sqrdmulh z4.d, z7.d, z21.d
  sub x14, x5, x17
  adr z19.d, [z8.d, z0.d, lsl #1]
  ext v18.16b, v20.16b, v20.16b, #8
  add x9, x4, x8
  adr z8.d, [z9.d, z24.d, lsl #1]
  add x24, x2, x9, asr #32
  and x21, x9, #0xffffffff
  ubfiz x23, x24, #32, #16
  mul z0.d, z28.d, z21.d
  ubfiz x19, x11, #32, #16
  add x7, x10, x11, asr #16
  shl v9.2d, v28.2d, #12
  and v24.16b, v14.16b, v3.16b
  add x12, x14, x15, asr #32
  and x17, x15, #0xffffffff
  add x4, x20, x22
  sub x2, x22, x8
  sub v14.2d, v18.2d, v20.2d
  sqrdmulh z20.d, z7.d, z17.d
  orr x9, x16, x19
  ubfiz x10, x30, #32, #16
  add x11, x13, x5
  stp q8, q19, [x0, #544]
  ext v7.16b, v22.16b, v22.16b, #8
  sqrdmulh z8.d, z9.d, z21.d
  and v19.16b, v16.16b, v3.16b
  add x14, x2, x4, asr #32
  ssra v19.2d, v6.2d, #16
  adr z16.d, [z18.d, z14.d, lsl #1]
  sub v6.2d, v2.2d, v28.2d
  and x15, x4, #0xffffffff
  ubfiz x20, x14, #32, #16
  sqrdmlah z4.d, z9.d, z17.d
  orr x8, x6, x10
  add x16, x9, x30, asr #16
  sub v18.2d, v7.2d, v22.2d
  ext v9.16b, v24.16b, v24.16b, #8
  sub v22.2d, v9.2d, v24.2d
  mla z0.d, p0/m, z25.d, z29.d
  add v24.2d, v14.2d, v14.2d
  neg x19, x22
  shl v14.2d, v2.2d, #12
  add x13, x25, x22
  str q3, [x28, #1072]
  ext v3.16b, v19.16b, v19.16b, #8
  orr x2, x21, x23
  add x4, x2, x12, asr #16
  sqrdmlah z8.d, z27.d, z29.d
  mov v26.d[0], v24.d[0]
  add x6, x8, x24, asr #16
  adr z27.d, [z7.d, z18.d, lsl #1]
  adr z24.d, [z9.d, z22.d, lsl #1]
  add v7.2d, v18.2d, v18.2d
  add v9.2d, v22.2d, v22.2d
  ubfiz x10, x12, #32, #16
  add x9, x11, x7
  sub x30, x7, x5
  add x25, x19, x13, asr #32
  mla z1.d, p0/m, z28.d, z17.d
  orr x22, x17, x10
  sub v18.2d, v25.2d, v5.2d
  mov v11.d[0], v7.d[0]
  sqrdmlah z15.d, z14.d, z29.d
  add x21, x26, x7
  mov v30.d[0], v9.d[0]
  stp q24, q27, [x0, #448]
  sub v22.2d, v17.2d, v29.2d
  add v7.2d, v0.2d, v10.2d
  sqrdmulh z9.d, z14.d, z13.d
  sub v24.2d, v3.2d, v19.2d
  add v27.2d, v24.2d, v24.2d
  adr z14.d, [z3.d, z24.d, lsl #1]
  add x23, x30, x9, asr #32
  shl v19.2d, v18.2d, #12
  stp q14, q16, [x0, #480]
  stp q30, q11, [x28, #768]
  add v3.2d, v8.2d, v20.2d
  and x2, x9, #0xffffffff
  shl v24.2d, v20.2d, #51
  sub v14.2d, v21.2d, v13.2d
  shl v16.2d, v6.2d, #12
  add v30.2d, v8.2d, v9.2d
  stp q10, q20, [x28, #96]
  sqrdmlah z30.d, z16.d, z14.d
  and x8, x13, #0xffffffff
  orr x24, x15, x20
  mla z7.d, p0/m, z18.d, z22.d
  neg x12, x7
  add x11, x12, x21, asr #32
  ubfiz x5, x25, #32, #16
  orr x19, x8, x5
  add x17, x19, x11, asr #16
  ubfiz x10, x23, #32, #16
  orr x26, x2, x10
  add x30, x26, x25, asr #16
  sub v11.2d, v10.2d, v24.2d
  sqrdmlah z3.d, z19.d, z22.d
  add v8.2d, v1.2d, v31.2d
  mov v12.d[0], v27.d[0]
  add x9, x22, x14, asr #16
  add v10.2d, v4.2d, v15.2d
  mla z8.d, p0/m, z18.d, z14.d
  stp q12, q26, [x28, #800]
  ldp q24, q27, [x0, #608]
  ldp d18, d12, [x0, #16]
  sqrdmlah z10.d, z19.d, z14.d
  ldp x13, x15, [x0, #32]
  shl v26.2d, v20.2d, #3
  adr z19.d, [z11.d, z4.d, lsl #3]
  add v20.2d, v0.2d, v23.2d
  stp q1, q4, [x28, #64]
  shl v11.2d, v4.2d, #51
  mla z20.d, p0/m, z6.d, z14.d
  add x20, x24, x23, asr #16
  and x7, x21, #0xffffffff
  mla z8.d, p0/m, z6.d, z22.d
  stp q19, q26, [x28, #928]
  sub v0.2d, v1.2d, v11.2d
  ldp q4, q14, [x0, #576]
  ldp d6, d19, [x0, #0]
  sqrdmlah z10.d, z16.d, z22.d
  ldp x12, x8, [x0, #48]
  mul x5, x8, x8
  ldp q26, q1, [x28, #800]
  stp q21, q17, [x28, #864]
  ubfiz x19, x11, #32, #16
  mov x2, #0x0
  orr x10, x7, x19
  sub x26, x2, x6, lsl #3
  sub x25, x2, x4, lsl #3
  sub x22, x2, x16, lsl #3
  sub x14, x2, x9, lsl #3
  sub x24, x2, x20, lsl #3
  shl v11.2d, v3.2d, #51
  zip1 v16.2d, v27.2d, v12.2d
  lsl x23, x12, #12
  smulh x21, x23, x12
  stp q13, q29, [x28, #832]
  sub x11, x2, x17, lsl #3
  lsl x7, x13, #12
  lsl x19, x8, #12
  add x6, x8, x8
  smulh x4, x19, x8
  mul x16, x13, x13
  stp q7, q3, [x28, #32]
  ldp q22, q27, [x28, #768]
  sub x9, x2, x10, lsl #3
  shl v12.2d, v16.2d, #12
  sub v7.2d, v7.2d, v11.2d
  stp x9, x11, [x0, #64]
  smulh x20, x7, x13
  zip1 v11.2d, v24.2d, v18.2d
  sub x17, x2, x30, lsl #3
  mul x19, x12, x6
  stp x17, x24, [x0, #80]
  smulh x10, x23, x6
  mul x9, x12, x12
  zip1 v24.2d, v4.2d, v6.2d
  smulh x11, x7, x6
  adr z18.d, [z0.d, z3.d, lsl #3]
  mul z4.d, z16.d, z1.d
  lsl x2, x15, #12
  smulh x30, x2, x15
  add x17, x15, x15
  mul z6.d, z16.d, z26.d
  mul x24, x15, x15
  sqrdmulh z0.d, z12.d, z1.d
  stp x14, x25, [x0, #96]
  stp x26, x22, [x0, #112]
  mul x23, x13, x17
  add x14, x12, x12
  adr z3.d, [z7.d, z10.d, lsl #3]
  smulh x25, x2, x6
  stp q8, q10, [x28, #0]
  smulh x26, x7, x17
  madd x22, x15, x6, x9
  zip1 v7.2d, v14.2d, v19.2d
  sqrdmulh z8.d, z12.d, z26.d
  sub v10.2d, v24.2d, v2.2d
  shl v14.2d, v11.2d, #12
  mul x17, x15, x14
  sub v19.2d, v13.2d, v22.2d
  smulh x9, x7, x14
  add x7, x30, x9
  shl v12.2d, v24.2d, #12
  sqrdmulh z2.d, z14.d, z26.d
  add x30, x21, x25
  ldp x9, x21, [x0, #0]
  stp q10, q19, [x28, #128]
  shl v13.2d, v7.2d, #12
  madd x25, x13, x14, x24
  mla z6.d, p0/m, z11.d, z1.d
  stp x5, x4, [x0, #-48]
  sub x24, x5, x4, lsl #52
  smulh x5, x2, x14
  stp q3, q18, [x28, #896]
  madd x2, x13, x6, x17
  mul z10.d, z11.d, z26.d
  ldp x14, x6, [x0, #16]
  mla z10.d, p0/m, z7.d, z27.d
  stp x22, x30, [x0, #-80]
  sqrdmulh z19.d, z12.d, z22.d
  sqrdmlah z2.d, z13.d, z27.d
  sub x17, x6, x8
  sub x8, x8, x6
  stp x17, x8, [x0, #-464]
  sub x17, x19, x10, lsl #52
  sub x8, x22, x30, lsl #52
  sqrdmulh z3.d, z13.d, z22.d
  add x22, x5, x11
  lsl x5, x4, #4
  add x11, x24, x10, lsl #4
  add x4, x17, x30, lsl #4
  add x24, x8, x22, lsl #4
  stp x2, x22, [x0, #-96]
  sqrdmlah z8.d, z14.d, z1.d
  stp x11, x5, [x0, #-112]
  sub x17, x9, x13
  stp x24, x4, [x0, #-128]
  add v18.2d, v10.2d, v4.2d
  sub x30, x13, x9
  mul z13.d, z7.d, z22.d
  sub x8, x21, x15
  sub x2, x15, x21
  sub x22, x14, x12
  sub x11, x12, x14
  sub v14.2d, v7.2d, v25.2d
  sqrdmlah z3.d, z12.d, z27.d
  sub v25.2d, v16.2d, v5.2d
  stp x17, x30, [x0, #-512]
  stp x8, x2, [x0, #-496]
  stp x22, x11, [x0, #-480]
  add v12.2d, v2.2d, v0.2d
  lsl x5, x9, #12
  mla z13.d, p0/m, z24.d, z27.d
  lsl x24, x6, #12
  add x4, x6, x6
  add v5.2d, v15.2d, v8.2d
  sub v15.2d, v11.2d, v28.2d
  sub v28.2d, v1.2d, v27.2d
  sub v11.2d, v24.2d, v11.2d
  add v23.2d, v23.2d, v18.2d
  lsl x13, x14, #12
  add v18.2d, v6.2d, v13.2d
  smulh x15, x5, x9
  add x12, x14, x14
  add v9.2d, v9.2d, v12.2d
  sub v12.2d, v7.2d, v16.2d
  shl v7.2d, v12.2d, #12
  sqrdmlah z9.d, z7.d, z28.d
  stp x19, x10, [x0, #-64]
  mul z16.d, z24.d, z22.d
  sub v24.2d, v17.2d, v1.2d
  ldp q17, q1, [x28, #64]
  smulh x17, x13, x4
  sub v21.2d, v21.2d, v26.2d
  sub v26.2d, v26.2d, v22.2d
  mul x30, x21, x21
  add v22.2d, v8.2d, v3.2d
  add x8, x21, x21
  shl v8.2d, v11.2d, #12
  lsl x2, x21, #12
  mla z23.d, p0/m, z12.d, z28.d
  madd x22, x6, x6, x25
  smulh x11, x24, x6
  mul x19, x9, x9
  sqrdmlah z22.d, z7.d, z26.d
  sub v7.2d, v29.2d, v27.2d
  stp q14, q7, [x28, #160]
  madd x10, x14, x4, x23
  stp q25, q24, [x28, #224]
  ldp q29, q27, [x28, #32]
  add x25, x7, x11
  smulh x24, x13, x14
  madd x6, x14, x14, x16
  stp q15, q21, [x28, #192]
  mla z18.d, p0/m, z12.d, z26.d
  ldp q14, q7, [x28, #96]
  add v25.2d, v10.2d, v16.2d
  sqrdmlah z22.d, z8.d, z28.d
  add v24.2d, v31.2d, v6.2d
  ldp q15, q21, [x28, #224]
  shl v12.2d, v3.2d, #51
  smulh x23, x2, x21
  add v10.2d, v20.2d, v4.2d
  add v31.2d, v30.2d, v0.2d
  shl v6.2d, v19.2d, #51
  ldp q20, q4, [x28, #0]
  mla z25.d, p0/m, z11.d, z26.d
  ldp q30, q0, [x28, #0]
  smulh x7, x5, x8
  mul x11, x9, x8
  str q0, [x28, #1152]
  add v0.2d, v24.2d, v13.2d
  sub v13.2d, v13.2d, v12.2d
  add v12.2d, v24.2d, v17.2d
  add x13, x26, x17
  add x14, x20, x24
  sub v24.2d, v16.2d, v6.2d
  add v17.2d, v2.2d, v19.2d
  sqrdmlah z17.d, z8.d, z26.d
  shl v6.2d, v15.2d, #12
  ldp q2, q8, [x28, #192]
  mla z18.d, p0/m, z11.d, z28.d
  madd x16, x21, x4, x6
  shl v26.2d, v2.2d, #12
  sqrdmulh z11.d, z6.d, z8.d
  add v28.2d, v23.2d, v16.2d
  sqrdmlah z11.d, z26.d, z21.d
  add v16.2d, v23.2d, v29.2d
  shl v23.2d, v17.2d, #51
  adr z29.d, [z13.d, z19.d, lsl #3]
  smulh x8, x2, x12
  mul x26, x21, x12
  madd x17, x9, x12, x30
  add v13.2d, v5.2d, v1.2d
  add v1.2d, v5.2d, v3.2d
  add v5.2d, v10.2d, v14.2d
  ldp x20, x24, [x0, #-80]
  add v14.2d, v9.2d, v27.2d
  shl v27.2d, v22.2d, #51
  smulh x6, x2, x4
  sub v23.2d, v25.2d, v23.2d
  smulh x21, x5, x4
  shl v4.2d, v4.2d, #51
  add v10.2d, v10.2d, v25.2d
  stp q24, q29, [x28, #256]
  smulh x30, x5, x12
  mul z25.d, z15.d, z21.d
  ldp x2, x5, [x0, #-64]
  ldp q24, q29, [x28, #160]
  sub v27.2d, v18.2d, v27.2d
  add v18.2d, v18.2d, v30.2d
  adr z30.d, [z23.d, z3.d, lsl #3]
  sqrdmulh z23.d, z6.d, z21.d
  add v3.2d, v9.2d, v19.2d
  add x12, x14, x6
  add v6.2d, v31.2d, v7.2d
  sub x14, x11, x7, lsl #52
  mul z9.d, z15.d, z8.d
  madd x6, x9, x4, x26
  sub v19.2d, v20.2d, v4.2d
  add x9, x23, x30
  adr z7.d, [z27.d, z17.d, lsl #3]
  add x4, x16, x19
  add x26, x8, x21
  ldp q20, q4, [x28, #128]
  add x23, x16, x20
  ldp x30, x8, [x0, #-96]
  mul z27.d, z2.d, z8.d
  add x21, x14, x15, lsl #4
  add x16, x12, x15
  sub x20, x19, x15, lsl #52
  sub x14, x17, x9, lsl #52
  add x19, x12, x24
  sqrdmulh z26.d, z26.d, z8.d
  add x15, x10, x11
  add v31.2d, v31.2d, v17.2d
  add x12, x10, x2
  sub x24, x6, x26, lsl #52
  add x11, x13, x7
  mla z9.d, p0/m, z2.d, z21.d
  add x10, x13, x5
  shl v17.2d, v24.2d, #12
  ldp x2, x13, [x0, #-48]
  add x5, x25, x9
  stp x20, x21, [x0, #-448]
  add x20, x25, x13
  add x21, x22, x17
  add x25, x24, x9, lsl #4
  add x13, x22, x2
  ldp x17, x24, [x0, #-512]
  ldp x9, x22, [x0, #-464]
  madd x2, x9, x22, x13
  add x13, x14, x7, lsl #4
  add x14, x6, x30
  ldp x7, x6, [x0, #-480]
  add v6.2d, v6.2d, v23.2d
  sqrdmlah z26.d, z17.d, z29.d
  adr z19.d, [z19.d, z6.d, lsl #3]
  sub v15.2d, v24.2d, v15.2d
  add v5.2d, v5.2d, v25.2d
  shl v6.2d, v6.2d, #51
  stp q30, q7, [x28, #288]
  sqrdmulh z30.d, z17.d, z4.d
  shl v7.2d, v20.2d, #12
  stp x13, x25, [x0, #-432]
  ldp x30, x13, [x0, #-496]
  madd x25, x17, x24, x4
  mul z17.d, z20.d, z4.d
  mla z27.d, p0/m, z24.d, z29.d
  sub v8.2d, v8.2d, v4.2d
  sub v5.2d, v5.2d, v6.2d
  sqrdmulh z6.d, z7.d, z4.d
  mul z24.d, z24.d, z4.d
  sub v4.2d, v20.2d, v2.2d
  lsl x4, x9, #12
  mla z24.d, p0/m, z20.d, z29.d
  madd x9, x7, x6, x23
  sub v2.2d, v21.2d, v29.2d
  sqrdmlah z30.d, z7.d, z29.d
  add x23, x22, x22
  add v20.2d, v27.2d, v17.2d
  add v21.2d, v10.2d, v20.2d
  str x25, [x28, #1136]
  lsl x25, x17, #12
  madd x21, x30, x13, x21
  add x8, x26, x8
  smulh x4, x4, x22
  add x22, x20, x4
  lsl x20, x7, #12
  smulh x4, x20, x23
  mla z21.d, p0/m, z4.d, z8.d
  add x10, x10, x4
  smulh x4, x25, x24
  ldr q7, [x28, #1152]
  add v29.2d, v22.2d, v7.2d
  lsl x24, x30, #12
  smulh x20, x20, x6
  madd x7, x7, x23, x12
  add v10.2d, v27.2d, v25.2d
  add x12, x13, x13
  add x16, x16, x4
  add x4, x6, x6
  smulh x6, x25, x4
  str x26, [x28, #1056]
  smulh x26, x25, x12
  add v20.2d, v13.2d, v11.2d
  add v7.2d, v26.2d, v6.2d
  add v27.2d, v31.2d, v7.2d
  madd x12, x17, x12, x15
  add v25.2d, v9.2d, v24.2d
  madd x15, x30, x23, x9
  madd x9, x30, x4, x14
  add x30, x11, x26
  smulh x14, x24, x4
  madd x11, x17, x4, x21
  ldp x26, x4, [x0, #-96]
  add x21, x19, x20
  sub x19, x7, x10, lsl #52
  shl v13.2d, v15.2d, #12
  add v31.2d, v18.2d, v25.2d
  smulh x20, x25, x23
  shl v7.2d, v4.2d, #12
  madd x7, x17, x23, x9
  ldp x25, x17, [x0, #-112]
  sub x9, x2, x22, lsl #52
  smulh x2, x24, x13
  add x13, x5, x2
  add x5, x8, x14
  sqrdmlah z27.d, z7.d, z8.d
  ldp x2, x8, [x0, #-128]
  smulh x14, x24, x23
  add x24, x21, x14
  mla z31.d, p0/m, z15.d, z8.d
  sub x23, x15, x24, lsl #52
  add v18.2d, v11.2d, v30.2d
  add x21, x5, x20
  sub x14, x7, x21, lsl #52
  add x15, x13, x6
  add x5, x14, x15, lsl #4
  add v25.2d, v29.2d, v18.2d
  sqrdmlah z25.d, z13.d, z8.d
  ldp x20, x7, [x0, #-432]
  add x13, x19, x24, lsl #4
  add x6, x9, x10, lsl #4
  ldp x14, x19, [x0, #-448]
  add x24, x6, x17, asr #16
  sub x9, x26, x4, lsl #52
  add x10, x9, x22, lsl #4
  add x6, x13, x17
  add x26, x23, x21, lsl #4
  add v11.2d, v26.2d, v23.2d
  ubfiz x4, x17, #32, #16
  mla z31.d, p0/m, z4.d, z2.d
  ldr x9, [x28, #1136]
  sub x22, x9, x16, lsl #52
  ldr x13, [x28, #1056]
  add x23, x22, x13, lsl #4
  add x21, x6, x4
  add v29.2d, v16.2d, v10.2d
  shl v18.2d, v27.2d, #51
  add x9, x21, x25, asr #16
  add x22, x5, x17
  sqrdmlah z25.d, z7.d, z2.d
  sub x13, x11, x15, lsl #52
  add x6, x13, x30, lsl #4
  ubfiz x4, x25, #32, #16
  ldp d8, d26, [x0, #112]
  ldp q23, q4, [x28, #928]
  add v16.2d, v14.2d, v11.2d
  add x21, x22, x8
  sub x5, x8, x17
  add x11, x5, x21, asr #32
  shl v10.2d, v25.2d, #51
  sub v7.2d, v31.2d, v10.2d
  adr z14.d, [z7.d, z27.d, lsl #3]
  sub v11.2d, v14.2d, v26.2d
  add v31.2d, v3.2d, v6.2d
  sub x15, x12, x30, lsl #52
  add v10.2d, v1.2d, v30.2d
  add x13, x6, x25
  sub v7.2d, v21.2d, v18.2d
  add x22, x13, x2
  add v27.2d, v0.2d, v24.2d
  add x17, x26, x25
  add x5, x17, x4
  ldp q14, q26, [x28, #896]
  and x12, x21, #0xffffffff
  shl v3.2d, v10.2d, #51
  sub x30, x2, x25
  add x6, x30, x22, asr #32
  ubfiz x13, x6, #32, #16
  and x26, x22, #0xffffffff
  add x17, x15, x16, lsl #4
  add x4, x17, x8
  sqrdmlah z16.d, z13.d, z2.d
  add x21, x4, x10
  adr z6.d, [z7.d, z10.d, lsl #3]
  ldp d1, d30, [x0, #96]
  add v21.2d, v28.2d, v17.2d
  add v18.2d, v12.2d, v9.2d
  shl v0.2d, v31.2d, #51
  shl v24.2d, v20.2d, #51
  sub v13.2d, v27.2d, v3.2d
  sub v7.2d, v6.2d, v8.2d
  ubfiz x25, x11, #32, #16
  sub x30, x10, x8
  adr z10.d, [z5.d, z20.d, lsl #3]
  sub v28.2d, v21.2d, v0.2d
  sub v17.2d, v18.2d, v24.2d
  add x22, x5, x11, asr #16
  adr z12.d, [z13.d, z31.d, lsl #3]
  ldp q9, q27, [x28, #288]
  adr z3.d, [z28.d, z22.d, lsl #3]
  ldp d6, d8, [x0, #80]
  mla z29.d, p0/m, z15.d, z2.d
  orr x15, x12, x25
  add v5.2d, v11.2d, v4.2d
  sub v20.2d, v14.2d, v23.2d
  add v21.2d, v7.2d, v23.2d
  shl v0.2d, v16.2d, #51
  ldp q18, q24, [x28, #256]
  shl v13.2d, v4.2d, #32
  add x16, x30, x21, asr #32
  adr z31.d, [z17.d, z16.d, lsl #3]
  add v28.2d, v31.2d, v4.2d
  and x17, x21, #0xffffffff
  orr x4, x26, x13
  ssra v10.2d, v4.2d, #16
  sub v22.2d, v12.2d, v30.2d
  add v15.2d, v21.2d, v14.2d
  add x8, x23, x2
  sub v2.2d, v3.2d, v1.2d
  ldr q11, [x28, #1072]
  and v7.16b, v13.16b, v11.16b
  add x5, x15, x6, asr #16
  sub v17.2d, v26.2d, v4.2d
  sub x11, x24, x2
  add v16.2d, v22.2d, v26.2d
  add v31.2d, v5.2d, v26.2d
  shl v12.2d, v23.2d, #32
  add x12, x8, x24
  ssra v20.2d, v15.2d, #32
  add x25, x11, x12, asr #32
  add v30.2d, v2.2d, v14.2d
  sub v21.2d, v19.2d, v26.2d
  add v3.2d, v28.2d, v7.2d
  ssra v17.2d, v31.2d, #32
  ldp d1, d13, [x0, #64]
  sub v4.2d, v27.2d, v8.2d
  add v22.2d, v16.2d, v19.2d
  add x30, x4, x16, asr #16
  sub v5.2d, v10.2d, v14.2d
  add x21, x7, x10
  add v2.2d, v30.2d, v10.2d
  ssra v3.2d, v23.2d, #16
  ubfiz x26, x16, #32, #16
  sub v26.2d, v29.2d, v0.2d
  adr z28.d, [z26.d, z25.d, lsl #3]
  add x13, x21, x9
  sub x23, x9, x10
  and x15, x12, #0xffffffff
  ssra v21.2d, v22.2d, #32
  trn1 v7.4s, v15.4s, v20.4s
  add x6, x23, x13, asr #32
  and v27.16b, v12.16b, v11.16b
  ldp q8, q16, [x1, #96]
  add v14.2d, v4.2d, v19.2d
  ssra v5.2d, v2.2d, #32
  stp x30, x30, [x0, #288]
  add v30.2d, v28.2d, v23.2d
  ubfiz x2, x25, #32, #16
  stp x5, x5, [x0, #304]
  ldp q29, q0, [x0, #288]
  and v26.16b, v7.16b, v11.16b
  trn1 v25.4s, v31.4s, v17.4s
  orr x8, x17, x26
  orr x11, x15, x2
  sub v15.2d, v9.2d, v6.2d
  add v12.2d, v30.2d, v27.2d
  sub v4.2d, v3.2d, v19.2d
  add v28.2d, v14.2d, v3.2d
  add x4, x8, x25, asr #16
  sub v23.2d, v24.2d, v13.2d
  ssra v26.2d, v21.2d, #16
  and v7.16b, v25.16b, v11.16b
  trn1 v31.4s, v22.4s, v21.4s
  trn1 v9.4s, v2.4s, v5.4s
  ssra v4.2d, v28.2d, #32
  ssra v12.2d, v17.2d, #16
  add v6.2d, v23.2d, v3.2d
  neg v30.2d, v3.2d
  ssra v7.2d, v20.2d, #16
  stp x4, x4, [x0, #272]
  and v27.16b, v31.16b, v11.16b
  add x7, x11, x6, asr #16
  stp x7, x7, [x0, #256]
  ldp q19, q14, [x0, #256]
  and v24.16b, v9.16b, v11.16b
  ldp q13, q25, [x1, #64]
  shl v22.2d, v0.2d, #12
  sub v21.2d, v18.2d, v1.2d
  ext v2.16b, v26.16b, v8.16b, #8
  ssra v27.2d, v5.2d, #16
  add v17.2d, v21.2d, v12.2d
  ssra v30.2d, v6.2d, #32
  ssra v24.2d, v4.2d, #16
  neg v23.2d, v12.2d
  mul z3.d, z0.d, z2.d
  ext v20.16b, v7.16b, v16.16b, #8
  and x16, x13, #0xffffffff
  trn1 v31.4s, v28.4s, v4.4s
  sub v9.2d, v12.2d, v10.2d
  sqrdmulh z18.d, z22.d, z2.d
  add x21, x20, x24
  add x10, x21, x22
  shl v1.2d, v29.2d, #12
  trn1 v8.4s, v6.4s, v30.4s
  add v5.2d, v15.2d, v10.2d
  add v21.2d, v5.2d, v12.2d
  ssra v9.2d, v21.2d, #32
  add x12, x14, x22
  ssra v23.2d, v17.2d, #32
  and v16.16b, v31.16b, v11.16b
  mul z28.d, z0.d, z20.d
  and v4.16b, v8.16b, v11.16b
  adr z6.d, [z27.d, z27.d, lsl #3]
  ldp q15, q10, [x1, #0]
  sub x23, x22, x24
  shl v5.2d, v14.2d, #12
  add x30, x23, x10, asr #32
  sqrdmulh z12.d, z22.d, z20.d
  ext v31.16b, v27.16b, v25.16b, #8
  mul z8.d, z29.d, z2.d
  ext v22.16b, v24.16b, v13.16b, #8
  add x5, x19, x9
  neg x17, x9
  adr z27.d, [z24.d, z24.d, lsl #3]
  trn1 v25.4s, v21.4s, v9.4s
  and x26, x10, #0xffffffff
  ssra v16.2d, v9.2d, #16
  sqrdmulh z13.d, z1.d, z2.d
  mla z3.d, p0/m, z29.d, z20.d
  ldp q24, q21, [x1, #32]
  add x15, x17, x5, asr #32
  adr z9.d, [z26.d, z26.d, lsl #3]
  ssra v4.2d, v23.2d, #16
  and v26.16b, v25.16b, v11.16b
  trn1 v25.4s, v17.4s, v23.4s
  and x2, x5, #0xffffffff
  shl v17.2d, v19.2d, #12
  neg x8, x22
  adr z23.d, [z7.d, z7.d, lsl #3]
  neg v7.2d, v27.2d
  neg v27.2d, v6.2d
  neg v6.2d, v9.2d
  mla z8.d, p0/m, z14.d, z31.d
  add x25, x8, x12, asr #32
  ubfiz x4, x6, #32, #16
  and x11, x12, #0xffffffff
  neg v9.2d, v23.2d
  and v23.16b, v25.16b, v11.16b
  sqrdmlah z13.d, z5.d, z31.d
  adr z25.d, [z4.d, z4.d, lsl #3]
  ssra v26.2d, v30.2d, #16
  ubfiz x7, x15, #32, #16
  sqrdmlah z18.d, z1.d, z20.d
  sub v30.2d, v14.2d, v0.2d
  sub v1.2d, v20.2d, v31.2d
  stp d7, d27, [x0, #96]
  adr z7.d, [z26.d, z26.d, lsl #3]
  ext v27.16b, v4.16b, v10.16b, #8
  orr x13, x2, x7
  adr z4.d, [z23.d, z23.d, lsl #3]
  ext v10.16b, v23.16b, v15.16b, #8
  mul z23.d, z14.d, z22.d
  shl v15.2d, v12.2d, #51
  sqrdmulh z5.d, z5.d, z22.d
  ubfiz x20, x25, #32, #16
  ext v21.16b, v16.16b, v21.16b, #8
  stp d6, d9, [x0, #112]
  add x21, x13, x25, asr #16
  adr z6.d, [z16.d, z16.d, lsl #3]
  mul z9.d, z19.d, z22.d
  orr x14, x11, x20
  neg v16.2d, v25.2d
  neg v25.2d, v4.2d
  stp q10, q27, [x28, #320]
  mla z23.d, p0/m, z19.d, z31.d
  stp x14, x14, [x0, #192]
  stp x21, x21, [x0, #208]
  neg v4.2d, v6.2d
  sub v10.2d, v28.2d, v15.2d
  ext v27.16b, v26.16b, v24.16b, #8
  stp d25, d16, [x0, #64]
  sqrdmulh z6.d, z17.d, z22.d
  neg v15.2d, v7.2d
  add v26.2d, v8.2d, v28.2d
  shl v24.2d, v30.2d, #12
  stp q28, q12, [x28, #608]
  sqrdmlah z5.d, z17.d, z31.d
  shl v25.2d, v12.2d, #3
  stp q27, q21, [x28, #352]
  ldp q16, q7, [x28, #320]
  adr z28.d, [z10.d, z18.d, lsl #3]
  sub v17.2d, v19.2d, v29.2d
  ldp q27, q21, [x0, #192]
  ubfiz x24, x30, #32, #16
  add v10.2d, v13.2d, v12.2d
  stp q3, q18, [x28, #576]
  orr x23, x16, x4
  sub v12.2d, v2.2d, v22.2d
  stp d15, d4, [x0, #80]
  mla z26.d, p0/m, z30.d, z1.d
  add v15.2d, v8.2d, v9.2d
  orr x19, x26, x24
  add x9, x19, x15, asr #16
  add x10, x23, x30, asr #16
  stp q28, q25, [x28, #480]
  add v4.2d, v3.2d, v23.2d
  shl v8.2d, v17.2d, #12
  add v28.2d, v13.2d, v6.2d
  mla z15.d, p0/m, z17.d, z12.d
  sqrdmlah z10.d, z24.d, z1.d
  stp q22, q31, [x28, #384]
  add v25.2d, v18.2d, v5.2d
  mla z4.d, p0/m, z30.d, z12.d
  sqrdmlah z28.d, z8.d, z12.d
  stp x9, x9, [x0, #224]
  stp x10, x10, [x0, #240]
  sub v13.2d, v27.2d, v19.2d
  sub v30.2d, v22.2d, v16.2d
  sqrdmlah z25.d, z24.d, z12.d
  shl v19.2d, v21.2d, #12
  mla z4.d, p0/m, z17.d, z1.d
  sqrdmlah z25.d, z8.d, z1.d
  ldp q22, q24, [x0, #224]
  ldp q12, q17, [x28, #352]
  stp q13, q30, [x28, #640]
  sqrdmulh z8.d, z19.d, z16.d
  shl v1.2d, v27.2d, #12
  shl v13.2d, v18.2d, #51
  stp q26, q10, [x28, #544]
  stp q2, q20, [x28, #416]
  sub v30.2d, v31.2d, v7.2d
  sub v18.2d, v3.2d, v13.2d
  sub v31.2d, v21.2d, v14.2d
  sqrdmlah z8.d, z1.d, z7.d
  shl v3.2d, v24.2d, #12
  sqrdmulh z13.d, z1.d, z16.d
  stp q31, q30, [x28, #672]
  shl v14.2d, v10.2d, #51
  mul z1.d, z24.d, z17.d
  adr z31.d, [z18.d, z10.d, lsl #3]
  sqrdmulh z30.d, z3.d, z17.d
  stp q4, q25, [x28, #512]
  mul z18.d, z24.d, z12.d
  shl v10.2d, v22.2d, #12
  sub v4.2d, v26.2d, v14.2d
  sqrdmulh z26.d, z10.d, z12.d
  sqrdmulh z14.d, z3.d, z12.d
  sqrdmlah z14.d, z10.d, z17.d
  mul z3.d, z22.d, z12.d
  sub v10.2d, v24.2d, v0.2d
  mla z3.d, p0/m, z21.d, z7.d
  sqrdmlah z26.d, z19.d, z7.d
  sub v0.2d, v21.2d, v24.2d
  mul z19.d, z21.d, z16.d
  sub v24.2d, v22.2d, v29.2d
  ldp q21, q29, [x28, #544]
  mla z18.d, p0/m, z22.d, z17.d
  sub v2.2d, v2.2d, v12.2d
  sub v20.2d, v20.2d, v17.2d
  sub v17.2d, v17.2d, v7.2d
  sub v22.2d, v27.2d, v22.2d
  sub v12.2d, v12.2d, v16.2d
  stp q10, q20, [x28, #736]
  shl v10.2d, v0.2d, #12
  add v20.2d, v14.2d, v8.2d
  str q11, [x28, #1088]
  add v11.2d, v3.2d, v1.2d
  mla z19.d, p0/m, z27.d, z7.d
  mul z7.d, z27.d, z16.d
  shl v27.2d, v22.2d, #12
  add v16.2d, v26.2d, v30.2d
  add v26.2d, v26.2d, v13.2d
  add v9.2d, v9.2d, v11.2d
  sqrdmlah z20.d, z10.d, z12.d
  adr z11.d, [z4.d, z25.d, lsl #3]
  add v4.2d, v3.2d, v7.2d
  add v25.2d, v15.2d, v1.2d
  sqrdmlah z26.d, z27.d, z12.d
  mla z4.d, p0/m, z22.d, z12.d
  add v3.2d, v6.2d, v16.2d
  add v15.2d, v25.2d, v4.2d
  ldp q1, q6, [x28, #576]
  add v16.2d, v18.2d, v19.2d
  sqrdmlah z3.d, z10.d, z17.d
  stp q24, q2, [x28, #704]
  stp q11, q31, [x28, #448]
  mla z9.d, p0/m, z0.d, z17.d
  ldp q10, q24, [x28, #512]
  sqrdmlah z20.d, z27.d, z17.d
  shl v2.2d, v8.2d, #51
  ldp q11, q31, [x28, #608]
  add v27.2d, v23.2d, v18.2d
  ldp q23, q18, [x28, #736]
  mla z16.d, p0/m, z0.d, z12.d
  add v0.2d, v28.2d, v30.2d
  add v12.2d, v27.2d, v1.2d
  shl v28.2d, v13.2d, #51
  add v30.2d, v5.2d, v14.2d
  add v1.2d, v27.2d, v19.2d
  sub v5.2d, v19.2d, v2.2d
  ldp q14, q27, [x28, #512]
  shl v19.2d, v20.2d, #51
  str q15, [x28, #1104]
  ldp q2, q15, [x28, #704]
  mla z16.d, p0/m, z22.d, z17.d
  adr z22.d, [z5.d, z13.d, lsl #3]
  add v17.2d, v9.2d, v21.2d
  add v5.2d, v9.2d, v7.2d
  shl v21.2d, v26.2d, #51
  add v9.2d, v30.2d, v6.2d
  add v6.2d, v25.2d, v11.2d
  shl v25.2d, v23.2d, #12
  add v11.2d, v30.2d, v8.2d
  sub v30.2d, v4.2d, v21.2d
  shl v4.2d, v24.2d, #51
  add v21.2d, v3.2d, v13.2d
  add v24.2d, v3.2d, v29.2d
  sqrdmulh z13.d, z25.d, z18.d
  adr z3.d, [z30.d, z8.d, lsl #3]
  mul z29.d, z23.d, z18.d
  mul z30.d, z2.d, z15.d
  str q5, [x28, #1024]
  ldp q8, q5, [x28, #672]
  mla z30.d, p0/m, z8.d, z5.d
  str q30, [x28, #1040]
  add v30.2d, v30.2d, v29.2d
  add v14.2d, v16.2d, v14.2d
  sub v16.2d, v16.2d, v19.2d
  sub v19.2d, v8.2d, v23.2d
  str q11, [x28, #1168]
  shl v11.2d, v19.2d, #12
  sub v10.2d, v10.2d, v4.2d
  mul z4.d, z23.d, z15.d
  add v23.2d, v0.2d, v31.2d
  sqrdmulh z31.d, z25.d, z15.d
  add v25.2d, v0.2d, v26.2d
  shl v0.2d, v2.2d, #12
  str q1, [x28, #1120]
  str q10, [x28, #1152]
  ldp q1, q10, [x28, #640]
  adr z16.d, [z16.d, z26.d, lsl #3]
  mla z4.d, p0/m, z2.d, z18.d
  add v26.2d, v6.2d, v29.2d
  sqrdmulh z6.d, z0.d, z15.d
  stp q3, q16, [x28, #800]
  sqrdmlah z31.d, z0.d, z18.d
  mul z29.d, z8.d, z10.d
  shl v3.2d, v1.2d, #12
  sub v16.2d, v18.2d, v5.2d
  sub v0.2d, v15.2d, v10.2d
  add v18.2d, v17.2d, v30.2d
  shl v15.2d, v8.2d, #12
  sqrdmlah z6.d, z15.d, z5.d
  sqrdmulh z17.d, z15.d, z10.d
  add v30.2d, v6.2d, v13.2d
  add v8.2d, v24.2d, v30.2d
  sqrdmulh z15.d, z3.d, z10.d
  sub v24.2d, v1.2d, v2.2d
  mla z29.d, p0/m, z1.d, z5.d
  sqrdmlah z17.d, z3.d, z5.d
  add v30.2d, v20.2d, v27.2d
  add v2.2d, v6.2d, v15.2d
  add v3.2d, v31.2d, v17.2d
  sqrdmlah z8.d, z11.d, z16.d
  add v5.2d, v25.2d, v2.2d
  shl v27.2d, v24.2d, #12
  sub v6.2d, v7.2d, v28.2d
  stp q6, q22, [x28, #768]
  add v25.2d, v21.2d, v15.2d
  add v2.2d, v4.2d, v29.2d
  add v7.2d, v30.2d, v3.2d
  sqrdmlah z5.d, z27.d, z0.d
  mla z18.d, p0/m, z19.d, z16.d
  add v28.2d, v14.2d, v2.2d
  sqrdmlah z7.d, z11.d, z0.d
  add v6.2d, v9.2d, v31.2d
  add v22.2d, v12.2d, v4.2d
  ldp d21, d15, [x0, #112]
  mla z28.d, p0/m, z19.d, z0.d
  add v30.2d, v23.2d, v13.2d
  ldp q3, q14, [x0, #544]
  ldr q2, [x28, #1152]
  adr z11.d, [z2.d, z30.d, lsl #3]
  shl v9.2d, v30.2d, #51
  sub v31.2d, v26.2d, v9.2d
  ldr q12, [x28, #1120]
  add v4.2d, v12.2d, v29.2d
  ldp q19, q23, [x28, #480]
  ldr q13, [x28, #1168]
  add v2.2d, v13.2d, v17.2d
  shl v30.2d, v25.2d, #51
  ldp d26, d9, [x0, #96]
  adr z12.d, [z31.d, z6.d, lsl #3]
  shl v29.2d, v2.2d, #51
  shl v13.2d, v6.2d, #51
  mul z17.d, z1.d, z10.d
  ldr q31, [x28, #1040]
  add v6.2d, v31.2d, v17.2d
  ldr q1, [x28, #1104]
  add v10.2d, v1.2d, v6.2d
  ldr q31, [x28, #1024]
  add v1.2d, v31.2d, v17.2d
  mla z10.d, p0/m, z24.d, z0.d
  sqrdmlah z7.d, z27.d, z16.d
  ldp q6, q31, [x0, #512]
  sub v17.2d, v1.2d, v30.2d
  shl v0.2d, v5.2d, #51
  sub v27.2d, v22.2d, v13.2d
  sub v1.2d, v4.2d, v29.2d
  ldp q30, q22, [x28, #448]
  ldp q13, q4, [x0, #480]
  sub v29.2d, v10.2d, v0.2d
  mov v3.d[0], v21.d[0]
  adr z10.d, [z17.d, z20.d, lsl #3]
  ldp d0, d21, [x0, #80]
  shl v17.2d, v23.2d, #32
  adr z20.d, [z29.d, z2.d, lsl #3]
  ldp q29, q2, [x28, #800]
  ssra v12.2d, v23.2d, #16
  str q29, [x28, #1136]
  sub v29.2d, v12.2d, v30.2d
  mov v6.d[0], v26.d[0]
  shl v26.2d, v7.2d, #51
  mla z28.d, p0/m, z24.d, z16.d
  sub v24.2d, v20.2d, v3.2d
  sub v16.2d, v28.2d, v26.2d
  mov v14.d[0], v15.d[0]
  adr z20.d, [z1.d, z25.d, lsl #3]
  mov v31.d[0], v9.d[0]
  adr z3.d, [z16.d, z5.d, lsl #3]
  mov v4.d[0], v21.d[0]
  shl v28.2d, v8.2d, #51
  sub v26.2d, v18.2d, v28.2d
  sub v15.2d, v20.2d, v31.2d
  sub v1.2d, v10.2d, v6.2d
  add v25.2d, v1.2d, v30.2d
  ldr q9, [x28, #1088]
  and v16.16b, v17.16b, v9.16b
  add v5.2d, v24.2d, v19.2d
  sub v21.2d, v2.2d, v4.2d
  sub v18.2d, v3.2d, v14.2d
  add v28.2d, v25.2d, v12.2d
  add v20.2d, v15.2d, v22.2d
  sub v31.2d, v30.2d, v19.2d
  shl v10.2d, v19.2d, #32
  add v6.2d, v21.2d, v11.2d
  sub v1.2d, v22.2d, v23.2d
  ssra v29.2d, v28.2d, #32
  ldp d17, d24, [x0, #64]
  adr z2.d, [z26.d, z7.d, lsl #3]
  ldp q4, q3, [x0, #448]
  add v14.2d, v20.2d, v11.2d
  sub v25.2d, v11.2d, v22.2d
  trn1 v15.4s, v28.4s, v29.4s
  add v21.2d, v18.2d, v23.2d
  add v26.2d, v5.2d, v30.2d
  adr z7.d, [z27.d, z8.d, lsl #3]
  add v20.2d, v7.2d, v23.2d
  add v28.2d, v20.2d, v16.2d
  ssra v28.2d, v19.2d, #16
  sub v18.2d, v28.2d, v11.2d
  and v5.16b, v10.16b, v9.16b
  ssra v31.2d, v26.2d, #32
  add v30.2d, v21.2d, v22.2d
  ssra v25.2d, v14.2d, #32
  ssra v1.2d, v30.2d, #32
  ldp q27, q8, [x28, #768]
  add v7.2d, v6.2d, v28.2d
  ssra v18.2d, v7.2d, #32
  trn1 v23.4s, v26.4s, v31.4s
  mov v13.d[0], v0.d[0]
  and v20.16b, v15.16b, v9.16b
  trn1 v16.4s, v14.4s, v25.4s
  neg v11.2d, v28.2d
  add v10.2d, v2.2d, v19.2d
  add v21.2d, v10.2d, v5.2d
  and v22.16b, v16.16b, v9.16b
  ssra v22.2d, v29.2d, #16
  and v6.16b, v23.16b, v9.16b
  ldr q26, [x28, #1136]
  sub v0.2d, v26.2d, v13.2d
  ssra v21.2d, v1.2d, #16
  ssra v6.2d, v25.2d, #16
  trn1 v15.4s, v30.4s, v1.4s
  add v14.2d, v0.2d, v12.2d
  mov v3.d[0], v24.d[0]
  sub v2.2d, v8.2d, v3.2d
  mov v4.d[0], v17.d[0]
  ssra v20.2d, v18.2d, #16
  add v19.2d, v2.2d, v28.2d
  shl v10.2d, v20.2d, #12
  mul z5.d, z20.d, z20.d
  add v16.2d, v14.2d, v21.2d
  sub v29.2d, v27.2d, v4.2d
  ssra v11.2d, v19.2d, #32
  shl v23.2d, v6.2d, #12
  sub v26.2d, v21.2d, v12.2d
  and v13.16b, v15.16b, v9.16b
  ssra v13.2d, v31.2d, #16
  mul z25.d, z6.d, z6.d
  sqrdmulh z30.d, z10.d, z20.d
  ssra v26.2d, v16.2d, #32
  sqrdmulh z1.d, z23.d, z6.d
  neg v0.2d, v21.2d
  add v24.2d, v29.2d, v21.2d
  shl v8.2d, v22.2d, #12
  mul z3.d, z22.d, z22.d
  trn1 v17.4s, v19.4s, v11.4s
  add v2.2d, v22.2d, v22.2d
  ssra v0.2d, v24.2d, #32
  sqrdmulh z28.d, z8.d, z22.d
  trn1 v14.4s, v7.4s, v18.4s
  shl v27.2d, v13.2d, #12
  mul z4.d, z13.d, z13.d
  and v12.16b, v17.16b, v9.16b
  trn1 v15.4s, v16.4s, v26.4s
  add v31.2d, v13.2d, v13.2d
  mul z29.d, z20.d, z2.d
  and v21.16b, v14.16b, v9.16b
  sqrdmulh z19.d, z27.d, z13.d
  and v7.16b, v15.16b, v9.16b
  mul z18.d, z6.d, z31.d
  trn1 v17.4s, v24.4s, v0.4s
  ssra v12.2d, v0.2d, #16
  ssra v21.2d, v26.2d, #16
  sqrdmulh z16.d, z23.d, z31.d
  ssra v7.2d, v11.2d, #16
  stp q7, q21, [x28, #864]
  ldp q14, q27, [x28, #864]
  shl v15.2d, v14.2d, #12
  sqrdmlah z30.d, z15.d, z14.d
  sqrdmulh z24.d, z10.d, z2.d
  and v0.16b, v17.16b, v9.16b
  stp q0, q12, [x28, #832]
  mla z25.d, p0/m, z22.d, z31.d
  add v26.2d, v6.2d, v6.2d
  sqrdmulh z23.d, z8.d, z26.d
  sqrdmlah z23.d, z10.d, z31.d
  mla z3.d, p0/m, z20.d, z26.d
  shl v11.2d, v27.2d, #12
  sqrdmlah z1.d, z8.d, z31.d
  sqrdmlah z28.d, z10.d, z26.d
  stp q25, q1, [x28, #32]
  stp q0, q12, [x0, #704]
  mla z3.d, p0/m, z27.d, z27.d
  shl v2.2d, v19.2d, #51
  ldp q17, q8, [x28, #832]
  mul z10.d, z17.d, z17.d
  add v0.2d, v27.2d, v27.2d
  mla z5.d, p0/m, z14.d, z14.d
  sqrdmlah z28.d, z11.d, z27.d
  shl v12.2d, v17.2d, #12
  sub v11.2d, v4.2d, v2.2d
  mla z29.d, p0/m, z14.d, z0.d
  shl v2.2d, v16.2d, #51
  sub v2.2d, v18.2d, v2.2d
  str q9, [x28, #1056]
  sqrdmulh z9.d, z12.d, z17.d
  stp q18, q16, [x28, #64]
  adr z18.d, [z11.d, z16.d, lsl #3]
  mul z11.d, z22.d, z26.d
  mla z11.d, p0/m, z20.d, z31.d
  sqrdmlah z24.d, z15.d, z0.d
  stp q6, q13, [x28, #928]
  shl v16.2d, v8.2d, #12
  shl v26.2d, v19.2d, #3
  stp q7, q21, [x0, #736]
  shl v31.2d, v1.2d, #51
  add v15.2d, v8.2d, v8.2d
  mul z7.d, z8.d, z8.d
  sub v21.2d, v25.2d, v31.2d
  stp q18, q26, [x28, #992]
  stp q4, q19, [x28, #96]
  ldp q25, q31, [x28, #96]
  sqrdmulh z18.d, z16.d, z8.d
  stp q20, q22, [x28, #896]
  sub v26.2d, v17.2d, v20.2d
  sub v4.2d, v20.2d, v17.2d
  mul z19.d, z17.d, z15.d
  stp q6, q13, [x0, #800]
  stp q20, q22, [x0, #768]
  adr z20.d, [z2.d, z1.d, lsl #3]
  sub v2.2d, v14.2d, v6.2d
  stp q26, q4, [x28, #128]
  mla z5.d, p0/m, z8.d, z0.d
  sub v1.2d, v6.2d, v14.2d
  sqrdmulh z26.d, z12.d, z15.d
  ldp q4, q6, [x28, #32]
  adr z15.d, [z21.d, z23.d, lsl #3]
  sqrdmlah z30.d, z16.d, z0.d
  stp q11, q23, [x28, #0]
  sub v21.2d, v8.2d, v22.2d
  sub v11.2d, v22.2d, v8.2d
  add v23.2d, v14.2d, v14.2d
  mul z22.d, z8.d, z23.d
  ldp q14, q8, [x28, #128]
  sqrdmulh z16.d, z16.d, z23.d
  stp q21, q11, [x28, #160]
  add v21.2d, v5.2d, v4.2d
  ldp q11, q4, [x28, #160]
  mla z7.d, p0/m, z17.d, z23.d
  stp q2, q1, [x28, #192]
  ldp q2, q1, [x28, #192]
  stp q15, q20, [x28, #960]
  sub v15.2d, v13.2d, v27.2d
  sub v20.2d, v27.2d, v13.2d
  sqrdmlah z18.d, z12.d, z23.d
  sqrdmlah z16.d, z12.d, z0.d
  ldp q27, q13, [x28, #64]
  add v23.2d, v5.2d, v10.2d
  mla z22.d, p0/m, z17.d, z0.d
  stp q20, q15, [x28, #224]
  shl v12.2d, v9.2d, #51
  ldr x17, [x0, #776]
  ldr x5, [x0, #792]
  add v5.2d, v3.2d, v25.2d
  add v17.2d, v3.2d, v7.2d
  mla z23.d, p0/m, z14.d, z8.d
  ldp q0, q20, [x28, #0]
  sub v15.2d, v10.2d, v12.2d
  add v25.2d, v30.2d, v6.2d
  mla z21.d, p0/m, z2.d, z1.d
  shl v3.2d, v2.2d, #12
  add v10.2d, v28.2d, v31.2d
  add v12.2d, v28.2d, v18.2d
  ldp q6, q31, [x28, #224]
  add v28.2d, v29.2d, v19.2d
  sqrdmlah z25.d, z3.d, z1.d
  ldp x22, x8, [x0, #32]
  mla z17.d, p0/m, z11.d, z4.d
  str q15, [x28, #1072]
  shl v15.2d, v11.2d, #12
  str q23, [x28, #1152]
  add v23.2d, v4.2d, v4.2d
  ldp x6, x12, [x0, #48]
  add v29.2d, v29.2d, v27.2d
  sqrdmlah z12.d, z15.d, z4.d
  shl v27.2d, v14.2d, #12
  add v4.2d, v24.2d, v13.2d
  shl v13.2d, v18.2d, #51
  add x2, x5, x5, lsl #1
  ldr x7, [x0, #824]
  add v1.2d, v1.2d, v1.2d
  mla z28.d, p0/m, z14.d, z23.d
  add v24.2d, v24.2d, v26.2d
  add v30.2d, v30.2d, v9.2d
  sqrdmlah z30.d, z27.d, z8.d
  sqrdmlah z24.d, z27.d, z23.d
  lsl x13, x8, #12
  add v8.2d, v22.2d, v0.2d
  shl v23.2d, v6.2d, #12
  mla z5.d, p0/m, z6.d, z31.d
  sqrdmlah z10.d, z23.d, z31.d
  lsl x25, x2, #1
  lsl x11, x12, #12
  add v0.2d, v31.2d, v31.2d
  mla z8.d, p0/m, z11.d, z1.d
  lsl x20, x6, #12
  ldr x14, [x0, #808]
  add x21, x14, x14, lsl #1
  lsl x16, x21, #1
  sqrdmlah z12.d, z27.d, z1.d
  shl v6.2d, v12.2d, #51
  lsl x4, x22, #12
  smulh x26, x4, x25
  mul x24, x12, x16
  add v23.2d, v16.2d, v20.2d
  add x19, x17, x17, lsl #1
  lsl x15, x19, #1
  sub x23, x22, x6
  mul x30, x8, x15
  sub v31.2d, v7.2d, v13.2d
  adr z20.d, [z31.d, z26.d, lsl #3]
  smulh x9, x13, x15
  mul x10, x22, x15
  mla z29.d, p0/m, z2.d, z0.d
  add x5, x7, x7, lsl #1
  smulh x2, x4, x15
  mul x14, x6, x16
  sqrdmlah z4.d, z3.d, z0.d
  lsl x21, x5, #1
  smulh x17, x11, x16
  smulh x19, x20, x16
  madd x7, x6, x21, x24
  smulh x4, x20, x21
  ldp q7, q13, [x28, #0]
  add x5, x9, x26
  mla z17.d, p0/m, z14.d, z1.d
  smulh x24, x11, x21
  mul x20, x12, x21
  sqrdmlah z23.d, z15.d, z1.d
  madd x9, x8, x25, x14
  shl v31.2d, v24.2d, #51
  sub x26, x16, x15
  madd x11, x22, x25, x30
  sub x14, x8, x12
  add x30, x7, x11
  str x11, [x28, #1120]
  sub x11, x21, x25
  madd x30, x14, x26, x30
  madd x30, x23, x11, x30
  shl v2.2d, v13.2d, #51
  sqrdmlah z23.d, z27.d, z0.d
  str x10, [x28, #1168]
  add x10, x9, x10
  ldp q3, q1, [x28, #960]
  add x17, x17, x4
  add x4, x17, x5
  sub v13.2d, v28.2d, v31.2d
  shl v27.2d, v10.2d, #51
  smulh x13, x13, x25
  add x19, x19, x13
  add x13, x19, x2
  add x19, x19, x24
  add x9, x9, x20
  mla z8.d, p0/m, z14.d, z0.d
  ldp q28, q31, [x28, #992]
  madd x10, x23, x26, x10
  str x2, [x28, #1040]
  lsl x2, x14, #12
  mla z21.d, p0/m, z11.d, z0.d
  lsl x23, x23, #12
  str x10, [x28, #1104]
  smulh x10, x2, x11
  shl v14.2d, v30.2d, #51
  madd x14, x14, x11, x9
  shl v11.2d, v26.2d, #51
  smulh x9, x2, x26
  shl v26.2d, v23.2d, #51
  smulh x2, x23, x26
  add x26, x19, x10
  sqrdmlah z25.d, z15.d, z0.d
  sub v15.2d, v5.2d, v27.2d
  shl v0.2d, v16.2d, #51
  add x19, x4, x9
  sub v5.2d, v1.2d, v31.2d
  sub v27.2d, v17.2d, v6.2d
  adr z17.d, [z13.d, z30.d, lsl #3]
  adr z6.d, [z15.d, z4.d, lsl #3]
  sub v13.2d, v7.2d, v2.2d
  adr z30.d, [z13.d, z10.d, lsl #3]
  shl v15.2d, v4.2d, #51
  sub v7.2d, v29.2d, v15.2d
  sub x10, x14, x26, lsl #52
  sub v2.2d, v30.2d, v1.2d
  add v13.2d, v17.2d, v1.2d
  sub v10.2d, v8.2d, v26.2d
  smulh x4, x23, x11
  stp x14, x26, [x0, #-368]
  sub v4.2d, v22.2d, v0.2d
  add x9, x13, x2
  add v29.2d, v13.2d, v30.2d
  adr z15.d, [z10.d, z12.d, lsl #3]
  stp x7, x17, [x0, #-352]
  ssra v6.2d, v31.2d, #16
  sub x23, x7, x17, lsl #52
  sub v17.2d, v19.2d, v11.2d
  stp x20, x24, [x0, #-336]
  shl v8.2d, v25.2d, #51
  ldr q26, [x28, #1152]
  sub v22.2d, v26.2d, v14.2d
  adr z0.d, [z4.d, z18.d, lsl #3]
  ldr d13, [x0, #520]
  adr z10.d, [z27.d, z24.d, lsl #3]
  add v12.2d, v10.2d, v28.2d
  ldr d19, [x0, #552]
  ssra v2.2d, v29.2d, #32
  sub v11.2d, v3.2d, v28.2d
  shl v26.2d, v31.2d, #32
  adr z14.d, [z17.d, z9.d, lsl #3]
  shl v4.2d, v28.2d, #32
  ldr q18, [x28, #1056]
  and v27.16b, v4.16b, v18.16b
  add v24.2d, v15.2d, v31.2d
  add v10.2d, v24.2d, v1.2d
  add x11, x19, x4
  ldp q17, q9, [x0, #768]
  ldp q4, q15, [x0, #800]
  sub v24.2d, v6.2d, v3.2d
  sub x14, x20, x24, lsl #52
  ldr x13, [x0, #712]
  adr z1.d, [z7.d, z25.d, lsl #3]
  add v7.2d, v1.2d, v31.2d
  and v25.16b, v26.16b, v18.16b
  add v1.2d, v7.2d, v25.2d
  stp q20, q0, [x28, #288]
  ldr x2, [x0, #728]
  sub v31.2d, v21.2d, v8.2d
  trn1 v26.4s, v29.4s, v2.4s
  ssra v5.2d, v10.2d, #32
  add x7, x10, x11, lsl #4
  add v7.2d, v12.2d, v3.2d
  ssra v11.2d, v7.2d, #32
  adr z25.d, [z22.d, z16.d, lsl #3]
  add v20.2d, v25.2d, v3.2d
  adr z0.d, [z31.d, z23.d, lsl #3]
  add x19, x23, x26, lsl #4
  stp x30, x11, [x0, #-384]
  ldp q21, q8, [x28, #288]
  ldp x4, x20, [x0, #0]
  ldr d29, [x0, #568]
  ldr q12, [x28, #1072]
  stp q12, q14, [x28, #256]
  adr z22.d, [z13.d, z13.d, lsl #1]
  ldp x10, x23, [x0, #16]
  and v16.16b, v26.16b, v18.16b
  adr z25.d, [z19.d, z19.d, lsl #1]
  trn1 v3.4s, v7.4s, v11.4s
  add x26, x14, x17, lsl #4
  zip2 v31.2d, v4.2d, v4.2d
  zip2 v23.2d, v17.2d, v17.2d
  trn1 v12.4s, v10.4s, v5.4s
  lsl x30, x24, #4
  ldr x11, [x0, #744]
  add v14.2d, v23.2d, v22.2d
  ldp q13, q26, [x28, #256]
  add v19.2d, v20.2d, v6.2d
  ssra v24.2d, v19.2d, #32
  ssra v16.2d, v24.2d, #16
  ssra v1.2d, v28.2d, #16
  and v7.16b, v3.16b, v18.16b
  stp x26, x30, [x0, #-400]
  ldr x14, [x0, #760]
  adr z4.d, [z29.d, z29.d, lsl #1]
  add v17.2d, v31.2d, v25.2d
  and v10.16b, v12.16b, v18.16b
  add x17, x13, x13, lsl #1
  add v23.2d, v8.2d, v30.2d
  zip2 v22.2d, v15.2d, v15.2d
  shl v20.2d, v14.2d, #2
  ssra v7.2d, v2.2d, #16
  add v3.2d, v0.2d, v28.2d
  add v29.2d, v3.2d, v27.2d
  ssra v29.2d, v5.2d, #16
  neg v31.2d, v29.2d
  add x24, x2, x2, lsl #1
  shl v25.2d, v17.2d, #2
  ssra v10.2d, v11.2d, #16
  sub x26, x4, x22
  zip2 v12.2d, v16.2d, v16.2d
  sub x30, x20, x8
  add v8.2d, v26.2d, v1.2d
  ldr d15, [x0, #536]
  add v14.2d, v23.2d, v1.2d
  sub v2.2d, v1.2d, v30.2d
  neg v0.2d, v1.2d
  add x13, x11, x11, lsl #1
  ssra v0.2d, v8.2d, #32
  trn1 v28.4s, v19.4s, v24.4s
  adr z3.d, [z12.d, z12.d, lsl #1]
  lsl x2, x24, #1
  add v27.2d, v21.2d, v6.2d
  add v5.2d, v27.2d, v29.2d
  sub v17.2d, v29.2d, v6.2d
  sub x22, x10, x6
  add v11.2d, v22.2d, v4.2d
  zip2 v26.2d, v7.2d, v7.2d
  lsl x8, x13, #1
  lsl x11, x17, #1
  sub x24, x15, x11
  add x6, x14, x14, lsl #1
  shl v23.2d, v3.2d, #12
  ssra v17.2d, v5.2d, #32
  and v30.16b, v28.16b, v18.16b
  sub x13, x23, x12
  add v1.2d, v13.2d, v29.2d
  mul z19.d, z3.d, z20.d
  stp x7, x19, [x0, #-416]
  adr z24.d, [z26.d, z26.d, lsl #1]
  shl v12.2d, v11.2d, #2
  zip2 v21.2d, v10.2d, v10.2d
  adr z27.d, [z21.d, z21.d, lsl #1]
  mul z6.d, z27.d, z12.d
  lsl x17, x6, #1
  sub x15, x16, x8
  sub x14, x25, x2
  sqrdmulh z22.d, z23.d, z20.d
  ssra v2.2d, v14.2d, #32
  ssra v30.2d, v2.2d, #16
  ldp q4, q28, [x0, #704]
  trn1 v13.4s, v5.4s, v17.4s
  trn1 v29.4s, v14.4s, v2.4s
  ldr d26, [x0, #456]
  ssra v31.2d, v1.2d, #32
  mul z11.d, z24.d, z25.d
  stp x30, x14, [x0, #-304]
  sub x12, x21, x17
  trn1 v21.4s, v8.4s, v0.4s
  shl v5.2d, v27.2d, #12
  mul z14.d, z27.d, z25.d
  stp x22, x15, [x0, #-288]
  zip2 v2.2d, v9.2d, v9.2d
  adr z8.d, [z15.d, z15.d, lsl #1]
  lsl x7, x10, #12
  and v9.16b, v13.16b, v18.16b
  stp q7, q10, [x0, #928]
  shl v15.2d, v24.2d, #12
  mul x19, x23, x8
  lsl x6, x20, #12
  stp x26, x24, [x0, #-320]
  smulh x16, x6, x2
  lsl x25, x23, #12
  sqrdmulh z13.d, z5.d, z12.d
  add v7.2d, v2.2d, v8.2d
  and v10.16b, v21.16b, v18.16b
  ldp q2, q8, [x0, #736]
  trn1 v21.4s, v1.4s, v31.4s
  mla z14.d, p0/m, z24.d, z12.d
  sqrdmulh z1.d, z5.d, z25.d
  sqrdmulh z5.d, z15.d, z25.d
  stp x13, x12, [x0, #-272]
  ssra v10.2d, v31.2d, #16
  zip2 v31.2d, v30.2d, v30.2d
  str q28, [x28, #1024]
  ldr d28, [x0, #488]
  and v29.16b, v29.16b, v18.16b
  ssra v29.2d, v17.2d, #16
  smulh x30, x25, x8
  mul x14, x10, x8
  sqrdmlah z1.d, z15.d, z12.d
  zip2 v17.2d, v4.2d, v4.2d
  adr z15.d, [z26.d, z26.d, lsl #1]
  smulh x21, x7, x8
  adr z4.d, [z31.d, z31.d, lsl #1]
  shl v26.2d, v7.2d, #2
  mla z11.d, p0/m, z3.d, z26.d
  and v31.16b, v21.16b, v18.16b
  mul x22, x23, x17
  smulh x15, x25, x17
  zip2 v7.2d, v31.2d, v31.2d
  add v21.2d, v17.2d, v15.2d
  sub v17.2d, v25.2d, v20.2d
  stp q30, q16, [x0, #896]
  zip2 v15.2d, v10.2d, v10.2d
  shl v30.2d, v4.2d, #12
  sqrdmlah z5.d, z23.d, z26.d
  madd x26, x10, x17, x19
  stp q31, q10, [x0, #832]
  zip2 v16.2d, v2.2d, v2.2d
  zip2 v23.2d, v29.2d, v29.2d
  adr z31.d, [z7.d, z7.d, lsl #1]
  ssra v9.2d, v0.2d, #16
  smulh x24, x7, x17
  add x13, x30, x24
  zip2 v10.2d, v9.2d, v9.2d
  smulh x12, x6, x11
  mla z19.d, p0/m, z4.d, z26.d
  sub v2.2d, v3.2d, v27.2d
  adr z7.d, [z15.d, z15.d, lsl #1]
  adr z0.d, [z10.d, z10.d, lsl #1]
  stp q31, q7, [x28, #320]
  shl v15.2d, v13.2d, #51
  sub v10.2d, v6.2d, v15.2d
  lsl x25, x4, #12
  madd x19, x20, x2, x14
  adr z31.d, [z28.d, z28.d, lsl #1]
  sqrdmlah z22.d, z30.d, z26.d
  adr z7.d, [z23.d, z23.d, lsl #1]
  stp q9, q29, [x0, #864]
  ldr x7, [x28, #1120]
  add x30, x7, x26
  mul z15.d, z4.d, z20.d
  sub v28.2d, v12.2d, v26.2d
  add v23.2d, v11.2d, v6.2d
  mla z23.d, p0/m, z2.d, z28.d
  add v9.2d, v16.2d, v31.2d
  add x24, x19, x22
  add x6, x21, x16
  sqrdmulh z29.d, z30.d, z20.d
  stp q0, q7, [x28, #352]
  add v16.2d, v5.2d, v13.2d
  stp q6, q13, [x28, #608]
  mul x14, x20, x11
  ldr d31, [x0, #504]
  add x7, x5, x13
  shl v30.2d, v2.2d, #12
  sqrdmlah z16.d, z30.d, z28.d
  sub x21, x4, x10
  mul x16, x4, x11
  smulh x5, x25, x2
  add x10, x6, x15
  add v0.2d, v1.2d, v22.2d
  madd x4, x4, x2, x14
  smulh x14, x25, x11
  ldr x25, [x28, #1168]
  add x25, x25, x24
  sub x24, x8, x11
  ldr x8, [x28, #1104]
  add x11, x8, x22
  sub v7.2d, v4.2d, v24.2d
  add v6.2d, v11.2d, v15.2d
  sub x8, x20, x23
  add x22, x19, x16
  sqrdmlah z0.d, z30.d, z17.d
  add x20, x12, x5
  add x23, x26, x4
  ldr x19, [x28, #1040]
  add x12, x19, x10
  sub x5, x17, x2
  shl v11.2d, v13.2d, #3
  shl v30.2d, v7.2d, #12
  mla z6.d, p0/m, z7.d, z17.d
  lsl x26, x8, #12
  add x19, x7, x20
  add x10, x9, x15
  adr z13.d, [z10.d, z1.d, lsl #3]
  lsl x17, x21, #12
  add v10.2d, v5.2d, v29.2d
  sqrdmlah z0.d, z30.d, z28.d
  zip2 v5.2d, v8.2d, v8.2d
  madd x2, x8, x24, x23
  ldp x9, x15, [x0, #-368]
  stp q13, q11, [x28, #480]
  ldp q8, q13, [x28, #320]
  stp q4, q3, [x28, #384]
  sqrdmlah z10.d, z30.d, z17.d
  madd x23, x21, x5, x2
  ldp q11, q30, [x28, #352]
  smulh x2, x26, x24
  str x19, [x28, #1088]
  smulh x19, x17, x24
  str q18, [x28, #1136]
  add v18.2d, v14.2d, v19.2d
  mla z18.d, p0/m, z2.d, z17.d
  mla z18.d, p0/m, z7.d, z28.d
  ldr d2, [x0, #472]
  smulh x26, x26, x5
  shl v17.2d, v1.2d, #51
  stp q14, q1, [x28, #576]
  add x13, x13, x20
  add x12, x12, x26
  madd x26, x21, x24, x22
  smulh x21, x17, x5
  shl v7.2d, v30.2d, #12
  sub v28.2d, v14.2d, v17.2d
  add x24, x13, x2
  adr z1.d, [z31.d, z31.d, lsl #1]
  sub x22, x4, x20, lsl #52
  shl v14.2d, v16.2d, #51
  ldp x17, x13, [x0, #-352]
  add x2, x6, x14
  add x6, x2, x19
  add v17.2d, v5.2d, v1.2d
  shl v31.2d, v17.2d, #2
  sqrdmulh z5.d, z7.d, z31.d
  ldp x2, x19, [x0, #-336]
  add x24, x24, x21
  add x21, x30, x4
  sub x4, x16, x14, lsl #52
  add x22, x22, x14, lsl #4
  stp q24, q27, [x28, #416]
  ldr q1, [x28, #1024]
  zip2 v17.2d, v1.2d, v1.2d
  sub v1.2d, v23.2d, v14.2d
  madd x8, x8, x5, x25
  add x5, x10, x6
  stp q23, q16, [x28, #544]
  shl v14.2d, v9.2d, #2
  stp q18, q0, [x28, #512]
  adr z23.d, [z2.d, z2.d, lsl #1]
  add x25, x8, x9
  add x9, x12, x14
  mul z9.d, z30.d, z31.d
  sub x14, x26, x6, lsl #52
  adr z18.d, [z1.d, z0.d, lsl #3]
  shl v2.2d, v21.2d, #2
  mul z1.d, z13.d, z2.d
  add x12, x12, x15
  sub v0.2d, v20.2d, v2.2d
  adr z21.d, [z28.d, z16.d, lsl #3]
  mul z20.d, z30.d, z14.d
  stp x4, x22, [x0, #-256]
  add v28.2d, v17.2d, v23.2d
  sub v16.2d, v8.2d, v4.2d
  stp q18, q21, [x28, #448]
  shl v17.2d, v11.2d, #12
  sub x15, x23, x24, lsl #52
  shl v23.2d, v13.2d, #12
  add x4, x30, x17
  add x22, x8, x16
  add x30, x14, x20, lsl #4
  ldp x17, x8, [x0, #-288]
  ldp x16, x14, [x0, #-272]
  mul z4.d, z11.d, z14.d
  add x20, x11, x2
  str x20, [x28, #1152]
  ldp x2, x20, [x0, #-384]
  stp q16, q0, [x28, #640]
  shl v18.2d, v28.2d, #2
  add x7, x7, x13
  sqrdmulh z21.d, z7.d, z14.d
  sqrdmulh z16.d, z17.d, z14.d
  add x13, x23, x2
  add x23, x15, x6, lsl #4
  lsl x2, x17, #12
  smulh x15, x2, x14
  stp x30, x23, [x0, #-240]
  ldp x6, x30, [x0, #-304]
  mla z4.d, p0/m, z13.d, z18.d
  sqrdmlah z16.d, z23.d, z18.d
  add x23, x10, x19
  mul x10, x16, x8
  add x19, x11, x26
  lsl x11, x16, #12
  shl v0.2d, v8.2d, #12
  madd x26, x17, x14, x10
  mla z20.d, p0/m, z11.d, z31.d
  sqrdmlah z21.d, z17.d, z31.d
  mul x10, x17, x8
  add x20, x24, x20
  sub v28.2d, v13.2d, v30.2d
  str x24, [x28, #1056]
  str x23, [x28, #1072]
  ldp x24, x23, [x0, #-320]
  str x21, [x28, #1120]
  smulh x21, x11, x8
  str x16, [x28, #1168]
  mul x16, x16, x14
  str x9, [x28, #1104]
  lsl x9, x6, #12
  sqrdmulh z7.d, z23.d, z2.d
  sqrdmlah z7.d, z0.d, z18.d
  add x21, x21, x15
  sub v17.2d, v30.2d, v27.2d
  mla z1.d, p0/m, z8.d, z18.d
  add v23.2d, v4.2d, v9.2d
  smulh x15, x9, x30
  madd x10, x6, x30, x10
  add v30.2d, v16.2d, v5.2d
  sub v27.2d, v11.2d, v24.2d
  sub v24.2d, v13.2d, v3.2d
  sub v13.2d, v12.2d, v31.2d
  sqrdmulh z3.d, z0.d, z2.d
  str x7, [x28, #1040]
  lsl x7, x24, #12
  smulh x9, x9, x23
  sub v12.2d, v25.2d, v14.2d
  stp q17, q13, [x28, #736]
  sub v0.2d, v31.2d, v18.2d
  str x6, [x28, #1024]
  mul x6, x6, x23
  add v25.2d, v15.2d, v23.2d
  shl v17.2d, v28.2d, #12
  mul z13.d, z8.d, z2.d
  smulh x2, x2, x8
  mla z25.d, p0/m, z28.d, z0.d
  add x2, x2, x15
  smulh x15, x11, x14
  ldp q31, q15, [x28, #544]
  add v23.2d, v25.2d, v31.2d
  mul x11, x24, x23
  sub v31.2d, v8.2d, v11.2d
  add v8.2d, v21.2d, v7.2d
  str x14, [x28, #1184]
  smulh x14, x7, x30
  add v11.2d, v16.2d, v3.2d
  sub v16.2d, v14.2d, v2.2d
  sub v14.2d, v26.2d, v18.2d
  add v2.2d, v20.2d, v1.2d
  add v26.2d, v29.2d, v30.2d
  stp q27, q12, [x28, #704]
  sqrdmlah z26.d, z17.d, z0.d
  smulh x7, x7, x23
  shl v18.2d, v31.2d, #12
  ldp q29, q30, [x28, #736]
  shl v27.2d, v3.2d, #51
  stp q24, q14, [x28, #672]
  sqrdmlah z8.d, z17.d, z16.d
  ldp q12, q24, [x28, #576]
  madd x6, x24, x30, x6
  add x22, x22, x11
  mla z2.d, p0/m, z28.d, z16.d
  add x11, x10, x11
  add x10, x10, x16
  add x25, x25, x10
  add x10, x9, x14
  add v14.2d, v4.2d, v13.2d
  sqrdmlah z11.d, z18.d, z16.d
  add x9, x2, x7
  add x14, x19, x11
  add v17.2d, v6.2d, v9.2d
  ldp q28, q4, [x28, #608]
  shl v6.2d, v7.2d, #51
  sqrdmlah z8.d, z18.d, z0.d
  shl v9.2d, v29.2d, #12
  add v18.2d, v10.2d, v5.2d
  ldp q10, q5, [x28, #704]
  add x19, x5, x9
  add v19.2d, v19.2d, v20.2d
  add v20.2d, v19.2d, v12.2d
  mla z14.d, p0/m, z31.d, z16.d
  add x11, x26, x6
  add x5, x21, x10
  add x9, x2, x15
  add x2, x12, x9
  sub v12.2d, v1.2d, v6.2d
  add v16.2d, v22.2d, v21.2d
  ldp q6, q22, [x28, #512]
  mla z2.d, p0/m, z31.d, z0.d
  ldp x12, x9, [x0, #-400]
  sub v21.2d, v13.2d, v27.2d
  add v31.2d, v19.2d, v1.2d
  add x20, x20, x5
  add x5, x13, x11
  add v0.2d, v25.2d, v13.2d
  shl v27.2d, v11.2d, #51
  adr z19.d, [z12.d, z3.d, lsl #3]
  add x13, x4, x26
  add v1.2d, v26.2d, v3.2d
  add v25.2d, v26.2d, v15.2d
  sub x11, x24, x17
  lsl x4, x11, #12
  mul z13.d, z29.d, z30.d
  shl v12.2d, v8.2d, #51
  add v3.2d, v17.2d, v28.2d
  stp q21, q19, [x28, #768]
  ldp q26, q15, [x28, #672]
  add v28.2d, v17.2d, v14.2d
  sub v21.2d, v14.2d, v27.2d
  sqrdmulh z19.d, z9.d, z30.d
  ldr x26, [x28, #1040]
  add x24, x26, x21
  add v17.2d, v16.2d, v24.2d
  sub v14.2d, v2.2d, v12.2d
  sqrdmulh z27.d, z9.d, z5.d
  sub x17, x8, x23
  add v24.2d, v16.2d, v7.2d
  ldr x26, [x28, #1104]
  add x21, x26, x7
  ldr x8, [x28, #1120]
  add x23, x8, x6
  add v12.2d, v2.2d, v6.2d
  adr z9.d, [z21.d, z7.d, lsl #3]
  mul z16.d, z29.d, z5.d
  ldr x26, [x28, #1024]
  ldr x7, [x28, #1168]
  sub x8, x26, x7
  add v2.2d, v18.2d, v4.2d
  add v6.2d, v18.2d, v11.2d
  ldp q21, q7, [x28, #640]
  adr z4.d, [z14.d, z11.d, lsl #3]
  shl v18.2d, v10.2d, #12
  sqrdmlah z27.d, z18.d, z30.d
  mul z14.d, z10.d, z5.d
  ldr x6, [x28, #1152]
  add x26, x6, x16
  madd x7, x8, x17, x5
  sqrdmulh z11.d, z18.d, z5.d
  ldr x6, [x28, #1072]
  add x16, x6, x15
  ldr x5, [x28, #1184]
  sub x6, x5, x30
  lsl x15, x8, #12
  madd x5, x11, x17, x14
  ldp x30, x14, [x0, #-384]
  madd x8, x8, x6, x25
  shl v18.2d, v26.2d, #12
  smulh x25, x15, x6
  mla z16.d, p0/m, z10.d, z30.d
  str q31, [x28, #1040]
  shl v31.2d, v21.2d, #12
  sub x26, x26, x16, lsl #52
  smulh x15, x15, x17
  mla z14.d, p0/m, z26.d, z15.d
  smulh x17, x4, x17
  smulh x4, x4, x6
  madd x11, x11, x6, x7
  add x6, x20, x15
  add x7, x26, x24, lsl #4
  sqrdmlah z11.d, z18.d, z15.d
  sub x20, x13, x24, lsl #52
  sub v29.2d, v26.2d, v29.2d
  mul z26.d, z26.d, z7.d
  add x15, x19, x17
  add x26, x2, x25
  sub x13, x8, x26, lsl #52
  sub x24, x22, x21, lsl #52
  ldp x19, x17, [x0, #-416]
  add x2, x6, x4
  sqrdmulh z18.d, z18.d, z7.d
  ldp x25, x8, [x0, #-240]
  str q0, [x28, #1104]
  mul z0.d, z21.d, z7.d
  ldp x22, x6, [x0, #-256]
  add x4, x20, x26, lsl #4
  sub x20, x30, x14, lsl #52
  sub v5.2d, v5.2d, v7.2d
  sub x26, x11, x2, lsl #52
  add x30, x13, x2, lsl #4
  ldr x14, [x28, #1056]
  add x11, x24, x14, lsl #4
  add x13, x20, x16, lsl #4
  sub v10.2d, v21.2d, v10.2d
  mla z26.d, p0/m, z21.d, z15.d
  ldr x2, [x28, #1088]
  add x24, x2, x10
  sub x14, x23, x24, lsl #52
  add x20, x14, x21, lsl #4
  add x16, x4, x9
  add x2, x7, x9, asr #16
  ubfiz x10, x9, #32, #16
  sub v21.2d, v30.2d, v15.2d
  sqrdmlah z18.d, z31.d, z15.d
  add x23, x26, x15, lsl #4
  add x14, x30, x12
  sqrdmulh z30.d, z31.d, z7.d
  ubfiz x21, x12, #32, #16
  add x4, x23, x9
  sub x7, x17, x9
  add v15.2d, v3.2d, v13.2d
  add v31.2d, v2.2d, v19.2d
  add v7.2d, v11.2d, v19.2d
  add x26, x4, x17
  add v3.2d, v14.2d, v13.2d
  sub x30, x19, x12
  add x23, x20, x17
  add v2.2d, v8.2d, v22.2d
  sub x9, x5, x15, lsl #52
  add x4, x9, x24, lsl #4
  add v19.2d, v17.2d, v27.2d
  add x20, x7, x26, asr #32
  add v13.2d, v14.2d, v0.2d
  add v22.2d, v28.2d, v13.2d
  and x5, x26, #0xffffffff
  add v17.2d, v23.2d, v3.2d
  add x15, x14, x21
  add x9, x16, x10
  add x24, x9, x12, asr #16
  add v14.2d, v25.2d, v7.2d
  add v28.2d, v11.2d, v30.2d
  add v13.2d, v1.2d, v30.2d
  add v23.2d, v27.2d, v18.2d
  shl v3.2d, v29.2d, #12
  sub x7, x13, x17
  add x26, x23, x13
  add v25.2d, v20.2d, v16.2d
  add v7.2d, v6.2d, v28.2d
  shl v11.2d, v10.2d, #12
  add x14, x7, x26, asr #32
  add v1.2d, v16.2d, v26.2d
  ldp q30, q27, [x28, #512]
  add v20.2d, v24.2d, v18.2d
  sub x21, x2, x19
  and x16, x26, #0xffffffff
  add x10, x11, x19
  add x9, x4, x12
  add x17, x9, x19
  add x23, x30, x17, asr #32
  add v6.2d, v2.2d, v23.2d
  shl v28.2d, v27.2d, #51
  ldp q16, q24, [x28, #480]
  add v18.2d, v12.2d, v1.2d
  add x7, x8, x13
  add x26, x7, x24
  sqrdmlah z7.d, z11.d, z5.d
  add x11, x10, x2
  ubfiz x4, x20, #32, #16
  sqrdmlah z6.d, z3.d, z5.d
  sub x12, x24, x13
  and x9, x17, #0xffffffff
  stp q9, q4, [x28, #800]
  shl v2.2d, v31.2d, #51
  ldr q23, [x28, #1104]
  add v27.2d, v23.2d, v0.2d
  mla z18.d, p0/m, z29.d, z5.d
  ldr d12, [x0, #912]
  ldr q1, [x28, #1040]
  add v9.2d, v1.2d, v26.2d
  ldr d4, [x0, #896]
  shl v23.2d, v20.2d, #51
  ldr d0, [x0, #880]
  sqrdmlah z14.d, z3.d, z21.d
  mla z22.d, p0/m, z10.d, z5.d
  shl v1.2d, v13.2d, #51
  ubfiz x19, x23, #32, #16
  add x30, x21, x11, asr #32
  ldp q26, q3, [x28, #448]
  shl v5.2d, v19.2d, #51
  sub v15.2d, v15.2d, v2.2d
  sub v2.2d, v25.2d, v5.2d
  and x8, x11, #0xffffffff
  adr z25.d, [z2.d, z14.d, lsl #3]
  ldr d5, [x0, #928]
  sub v2.2d, v27.2d, v1.2d
  sub v27.2d, v9.2d, v23.2d
  ldp q1, q9, [x28, #800]
  shl v23.2d, v24.2d, #32
  adr z15.d, [z15.d, z19.d, lsl #3]
  sqrdmlah z6.d, z11.d, z21.d
  shl v19.2d, v7.2d, #51
  and x7, x26, #0xffffffff
  orr x10, x5, x4
  add x13, x15, x20, asr #16
  orr x17, x9, x19
  mla z18.d, p0/m, z10.d, z21.d
  sub v11.2d, v30.2d, v28.2d
  adr z10.d, [z11.d, z31.d, lsl #3]
  sub v30.2d, v10.2d, v3.2d
  ssra v15.2d, v24.2d, #16
  ubfiz x21, x14, #32, #16
  adr z28.d, [z2.d, z8.d, lsl #3]
  add x11, x12, x26, asr #32
  adr z11.d, [z27.d, z13.d, lsl #3]
  add x5, x25, x2
  add v31.2d, v25.2d, v24.2d
  ldr d2, [x0, #944]
  sub v8.2d, v22.2d, v19.2d
  mla z17.d, p0/m, z29.d, z21.d
  sub v27.2d, v11.2d, v12.2d
  shl v13.2d, v6.2d, #51
  orr x4, x16, x21
  sub v25.2d, v28.2d, v4.2d
  add x15, x17, x14, asr #16
  add x20, x6, x24
  adr z22.d, [z8.d, z20.d, lsl #3]
  add v19.2d, v25.2d, v26.2d
  ldr q29, [x28, #1136]
  and v21.16b, v23.16b, v29.16b
  neg x9, x24
  ubfiz x19, x30, #32, #16
  add v11.2d, v31.2d, v21.2d
  add v12.2d, v27.2d, v3.2d
  add x12, x4, x30, asr #16
  add x26, x5, x13
  sub v28.2d, v9.2d, v0.2d
  ssra v11.2d, v16.2d, #16
  sub x25, x13, x2
  sub v4.2d, v18.2d, v13.2d
  add v8.2d, v12.2d, v10.2d
  sub v20.2d, v15.2d, v26.2d
  and x16, x20, #0xffffffff
  adr z25.d, [z4.d, z7.d, lsl #3]
  orr x21, x8, x19
  ubfiz x17, x11, #32, #16
  ldr d23, [x0, #848]
  ldp q31, q21, [x28, #768]
  add v27.2d, v28.2d, v10.2d
  add x14, x25, x26, asr #32
  ldr d9, [x0, #864]
  sub v0.2d, v25.2d, v2.2d
  add x6, x22, x13
  ldr d18, [x0, #832]
  neg x24, x13
  add v13.2d, v27.2d, v11.2d
  add x4, x10, x23, asr #16
  and x30, x26, #0xffffffff
  ssra v30.2d, v8.2d, #32
  add v12.2d, v0.2d, v24.2d
  add v4.2d, v19.2d, v15.2d
  add x5, x9, x20, asr #32
  ubfiz x2, x5, #32, #16
  sub v7.2d, v26.2d, v16.2d
  ssra v20.2d, v4.2d, #32
  add x8, x24, x6, asr #32
  orr x19, x16, x2
  add x25, x19, x8, asr #16
  orr x22, x7, x17
  shl v28.2d, v16.2d, #32
  add x13, x21, x11, asr #16
  sub v25.2d, v11.2d, v10.2d
  shl v2.2d, v14.2d, #51
  and x10, x6, #0xffffffff
  sub v27.2d, v17.2d, v2.2d
  ldp q0, q19, [x0, #928]
  ssra v25.2d, v13.2d, #32
  sub v10.2d, v3.2d, v24.2d
  stp x15, x4, [x0, #48]
  ldp q14, q17, [x0, #896]
  trn1 v2.4s, v4.4s, v20.4s
  trn1 v24.4s, v8.4s, v30.4s
  sub v4.2d, v22.2d, v5.2d
  add v8.2d, v12.2d, v3.2d
  ldp q22, q5, [x0, #800]
  add v12.2d, v4.2d, v16.2d
  add v3.2d, v12.2d, v26.2d
  ssra v7.2d, v3.2d, #32
  and v4.16b, v28.16b, v29.16b
  ubfiz x23, x14, #32, #16
  adr z12.d, [z27.d, z6.d, lsl #3]
  sub v26.2d, v21.2d, v23.2d
  ldp q28, q27, [x0, #864]
  and v6.16b, v24.16b, v29.16b
  sub v21.2d, v1.2d, v9.2d
  and v23.16b, v2.16b, v29.16b
  add v24.2d, v12.2d, v16.2d
  sub v1.2d, v31.2d, v18.2d
  ssra v10.2d, v8.2d, #32
  add v9.2d, v26.2d, v11.2d
  neg v2.2d, v11.2d
  ldp q12, q16, [x0, #832]
  ldp d31, d18, [x0, #112]
  add x26, x22, x14, asr #16
  add v26.2d, v21.2d, v15.2d
  trn1 v11.4s, v3.4s, v7.4s
  ssra v6.2d, v20.2d, #16
  ssra v23.2d, v25.2d, #16
  orr x9, x30, x23
  ldp q21, q3, [x0, #768]
  stp x13, x12, [x0, #32]
  ext v20.16b, v19.16b, v19.16b, #8
  neg v19.2d, v5.2d
  ext v5.16b, v0.16b, v0.16b, #8
  add v0.2d, v24.2d, v4.2d
  ext v24.16b, v17.16b, v17.16b, #8
  add x20, x9, x5, asr #16
  ubfiz x24, x8, #32, #16
  ext v4.16b, v14.16b, v14.16b, #8
  ext v17.16b, v27.16b, v27.16b, #8
  and v14.16b, v11.16b, v29.16b
  ssra v0.2d, v10.2d, #16
  trn1 v27.4s, v8.4s, v10.4s
  ssra v2.2d, v9.2d, #32
  orr x16, x10, x24
  trn1 v11.4s, v13.4s, v25.4s
  ext v8.16b, v6.16b, v6.16b, #8
  and v10.16b, v27.16b, v29.16b
  neg v13.2d, v22.2d
  ssra v14.2d, v30.2d, #16
  stp q23, q6, [x0, #640]
  ext v25.16b, v16.16b, v16.16b, #8
  zip1 v27.2d, v19.2d, v18.2d
  ldp d22, d30, [x0, #96]
  ldr x2, [x0, #656]
  ldr x19, [x0, #664]
  zip1 v16.2d, v13.2d, v31.2d
  ldr x7, [x0, #640]
  adr z19.d, [z6.d, z8.d, lsl #1]
  ldr x17, [x0, #656]
  ldr x21, [x0, #648]
  stp x20, x26, [x0, #16]
  ldp q18, q13, [x0, #736]
  sub v31.2d, v0.2d, v15.2d
  add v6.2d, v26.2d, v0.2d
  ext v8.16b, v12.16b, v12.16b, #8
  trn1 v15.4s, v9.4s, v2.4s
  stp q16, q27, [x28, #928]
  ldr x11, [x0, #640]
  and v26.16b, v11.16b, v29.16b
  neg v12.2d, v3.2d
  ldp d9, d16, [x0, #80]
  ssra v10.2d, v7.2d, #16
  stp q14, q10, [x0, #672]
  sub v27.2d, v24.2d, v19.2d
  ssra v31.2d, v6.2d, #32
  ext v11.16b, v14.16b, v14.16b, #8
  ldp q3, q7, [x28, #928]
  stp x16, x25, [x0, #0]
  neg v24.2d, v21.2d
  add v19.2d, v1.2d, v0.2d
  neg v21.2d, v0.2d
  ext v1.16b, v28.16b, v28.16b, #8
  adr z0.d, [z14.d, z11.d, lsl #1]
  and v28.16b, v15.16b, v29.16b
  ldp q14, q11, [x0, #704]
  zip1 v15.2d, v12.2d, v30.2d
  ldp q12, q30, [x0, #672]
  add x6, x7, x21
  sub v5.2d, v5.2d, v0.2d
  ext v0.16b, v23.16b, v23.16b, #8
  adr z23.d, [z23.d, z0.d, lsl #1]
  sub v0.2d, v4.2d, v23.2d
  ldp d4, d23, [x0, #64]
  stp q0, q27, [x0, #512]
  ssra v21.2d, v19.2d, #32
  add x15, x17, x19
  ext v0.16b, v10.16b, v10.16b, #8
  zip1 v27.2d, v24.2d, v22.2d
  ssra v26.2d, v31.2d, #16
  adr z24.d, [z10.d, z0.d, lsl #1]
  trn1 v22.4s, v6.4s, v31.4s
  ldr x4, [x0, #672]
  ldp q10, q0, [x0, #640]
  neg v6.2d, v18.2d
  lsl x22, x11, #12
  mul x14, x2, x6
  neg v31.2d, v13.2d
  ldr x30, [x0, #688]
  ldr x23, [x0, #672]
  lsl x13, x2, #12
  smulh x12, x13, x15
  smulh x9, x13, x6
  ldr x5, [x0, #680]
  ldr x8, [x0, #688]
  zip1 v18.2d, v31.2d, v16.2d
  add v13.2d, v7.2d, v7.2d
  trn1 v31.4s, v19.4s, v21.4s
  ssra v28.2d, v21.2d, #16
  ldr x10, [x0, #696]
  stp q27, q15, [x28, #896]
  add v16.2d, v3.2d, v3.2d
  smulh x24, x22, x15
  and v7.16b, v22.16b, v29.16b
  neg v19.2d, v14.2d
  neg v21.2d, v11.2d
  ldp q27, q15, [x28, #896]
  zip1 v3.2d, v6.2d, v9.2d
  shl v22.2d, v30.2d, #12
  mul z14.d, z30.d, z13.d
  mul x20, x11, x6
  sqrdmulh z11.d, z22.d, z13.d
  smulh x26, x22, x6
  sub v6.2d, v20.2d, v24.2d
  and v9.16b, v31.16b, v29.16b
  mul z20.d, z30.d, z16.d
  zip1 v24.2d, v21.2d, v23.2d
  shl v31.2d, v0.2d, #12
  zip1 v21.2d, v19.2d, v4.2d
  ext v23.16b, v9.16b, v9.16b, #8
  stp q3, q18, [x28, #864]
  madd x16, x11, x15, x14
  ssra v7.2d, v2.2d, #16
  ext v19.16b, v26.16b, v26.16b, #8
  lsl x25, x4, #12
  ext v4.16b, v28.16b, v28.16b, #8
  sub x7, x11, x4
  add x21, x9, x24
  sqrdmulh z3.d, z22.d, z16.d
  lsl x17, x30, #12
  stp q9, q28, [x0, #576]
  stp q21, q24, [x28, #832]
  mul z18.d, z12.d, z16.d
  add x19, x23, x5
  add x13, x8, x10
  ldp q2, q22, [x28, #832]
  sub x22, x2, x30
  mul x14, x30, x13
  smulh x9, x17, x13
  add v21.2d, v15.2d, v15.2d
  adr z24.d, [z26.d, z19.d, lsl #1]
  mla z20.d, p0/m, z12.d, z13.d
  adr z15.d, [z28.d, z4.d, lsl #1]
  mul x24, x30, x19
  adr z19.d, [z9.d, z23.d, lsl #1]
  add v28.2d, v27.2d, v27.2d
  ldp q4, q9, [x0, #576]
  shl v23.2d, v12.2d, #12
  sub x23, x19, x6
  sub x5, x13, x15
  sqrdmulh z27.d, z23.d, z16.d
  smulh x8, x17, x19
  str q29, [x28, #1120]
  ext v29.16b, v7.16b, v7.16b, #8
  mul x10, x4, x19
  mla z18.d, p0/m, z0.d, z21.d
  lsl x17, x22, #12
  stp q7, q26, [x0, #608]
  str x19, [x28, #1024]
  smulh x19, x25, x19
  stp q5, q6, [x0, #544]
  sub v26.2d, v25.2d, v15.2d
  sub v5.2d, v8.2d, v19.2d
  smulh x25, x25, x13
  sub v6.2d, v17.2d, v24.2d
  adr z25.d, [z7.d, z29.d, lsl #1]
  madd x24, x4, x13, x24
  sqrdmulh z15.d, z31.d, z28.d
  add x19, x19, x12
  mul z8.d, z0.d, z28.d
  add v19.2d, v2.2d, v2.2d
  shl v17.2d, v10.2d, #12
  madd x12, x2, x15, x10
  stp q5, q26, [x0, #448]
  sub v24.2d, v10.2d, v12.2d
  sqrdmlah z27.d, z31.d, z21.d
  add x10, x8, x25
  add x8, x10, x21
  sub v7.2d, v1.2d, v25.2d
  ldp q29, q2, [x0, #608]
  sub x25, x14, x9, lsl #52
  add x25, x25, x10, lsl #4
  sqrdmlah z3.d, z23.d, z13.d
  str x20, [x28, #1168]
  add x20, x12, x20
  mla z8.d, p0/m, z10.d, z21.d
  str x26, [x28, #1152]
  add x26, x19, x26
  str x21, [x28, #1072]
  add x21, x24, x16
  sub v5.2d, v4.2d, v10.2d
  sub v26.2d, v28.2d, v19.2d
  sqrdmlah z15.d, z17.d, z21.d
  add x19, x19, x9
  stp q7, q6, [x0, #480]
  shl v31.2d, v11.2d, #51
  str x16, [x28, #1184]
  smulh x16, x17, x5
  add v1.2d, v18.2d, v14.2d
  str x13, [x28, #1056]
  lsl x13, x7, #12
  sub v25.2d, v16.2d, v28.2d
  stp q5, q26, [x28, #128]
  add v23.2d, v20.2d, v8.2d
  sub v7.2d, v13.2d, v21.2d
  sqrdmulh z6.d, z17.d, z28.d
  madd x21, x22, x23, x21
  stp q14, q11, [x28, #96]
  sub v5.2d, v14.2d, v31.2d
  mul z26.d, z10.d, z28.d
  stp x14, x9, [x0, #-144]
  sub v17.2d, v0.2d, v30.2d
  madd x20, x7, x23, x20
  add v14.2d, v27.2d, v11.2d
  mla z23.d, p0/m, z17.d, z25.d
  shl v31.2d, v17.2d, #12
  str x20, [x28, #1088]
  smulh x20, x13, x23
  mla z1.d, p0/m, z17.d, z7.d
  ldp q10, q28, [x28, #864]
  stp x24, x10, [x0, #-160]
  add x12, x12, x14
  madd x14, x22, x5, x12
  add v17.2d, v3.2d, v15.2d
  add x22, x19, x16
  madd x12, x7, x5, x21
  smulh x19, x13, x5
  add v18.2d, v18.2d, v26.2d
  sub x16, x24, x10, lsl #52
  sqrdmlah z14.d, z31.d, z7.d
  stp x14, x22, [x0, #-176]
  add x7, x26, x20
  add v10.2d, v10.2d, v10.2d
  str q15, [x28, #1104]
  mul z15.d, z2.d, z10.d
  sub x21, x14, x22, lsl #52
  add v22.2d, v22.2d, v22.2d
  str q8, [x28, #1040]
  shl v8.2d, v24.2d, #12
  add v27.2d, v27.2d, v6.2d
  mla z18.d, p0/m, z24.d, z25.d
  sqrdmlah z17.d, z31.d, z25.d
  sqrdmlah z27.d, z8.d, z25.d
  ldr x13, [x0, #576]
  add x5, x16, x22, lsl #4
  ldr x24, [x0, #584]
  lsl x10, x9, #4
  ldr x26, [x0, #608]
  smulh x20, x17, x23
  add x14, x8, x20
  add x16, x14, x19
  add x22, x21, x16, lsl #4
  ldr x9, [x0, #592]
  ldr x17, [x0, #576]
  stp x12, x16, [x0, #-192]
  stp x25, x10, [x0, #-208]
  sub v31.2d, v9.2d, v0.2d
  sub v25.2d, v21.2d, v22.2d
  add v0.2d, v28.2d, v28.2d
  ldr x23, [x0, #624]
  ldr x8, [x0, #592]
  shl v21.2d, v2.2d, #12
  shl v28.2d, v14.2d, #51
  sqrdmlah z17.d, z8.d, z7.d
  stp x22, x5, [x0, #-224]
  shl v8.2d, v3.2d, #51
  ldr x20, [x0, #608]
  stp q31, q25, [x28, #160]
  sub v31.2d, v2.2d, v30.2d
  add x14, x13, x24
  mul z25.d, z2.d, z0.d
  ldr x19, [x0, #600]
  stp q20, q3, [x28, #64]
  ldr x21, [x0, #616]
  shl v30.2d, v11.2d, #3
  sub x12, x17, x11
  sub x16, x6, x14
  sub v11.2d, v20.2d, v8.2d
  stp x12, x16, [x0, #-128]
  ldr x25, [x0, #632]
  shl v20.2d, v29.2d, #12
  sqrdmulh z8.d, z21.d, z10.d
  str q18, [x28, #1136]
  mul z18.d, z29.d, z10.d
  stp q1, q14, [x28, #32]
  ldr x10, [x0, #624]
  adr z11.d, [z11.d, z14.d, lsl #3]
  sub v14.2d, v29.2d, v12.2d
  mla z23.d, p0/m, z24.d, z7.d
  sub v12.2d, v1.2d, v28.2d
  lsl x22, x26, #12
  lsl x5, x23, #12
  sub x13, x9, x2
  sub x24, x23, x30
  add x11, x8, x19
  shl v24.2d, v9.2d, #12
  sqrdmulh z7.d, z20.d, z10.d
  sub x6, x26, x4
  sqrdmlah z8.d, z20.d, z0.d
  add x12, x20, x21
  sub x16, x15, x11
  stp x13, x16, [x0, #-112]
  sqrdmlah z7.d, z24.d, z22.d
  mla z18.d, p0/m, z9.d, z22.d
  smulh x2, x5, x12
  mul x30, x23, x12
  add x8, x10, x25
  ldr x19, [x28, #1024]
  sub x4, x19, x12
  stp x6, x4, [x0, #-96]
  lsl x20, x9, #12
  smulh x21, x5, x8
  ldr x15, [x28, #1056]
  sub x13, x15, x8
  adr z1.d, [z5.d, z3.d, lsl #3]
  stp q1, q30, [x28, #992]
  mul x16, x23, x8
  sub v28.2d, v9.2d, v2.2d
  sqrdmulh z20.d, z24.d, z19.d
  stp q23, q17, [x28, #0]
  shl v5.2d, v4.2d, #12
  stp x24, x13, [x0, #-80]
  mul z3.d, z9.d, z19.d
  sub x10, x12, x14
  smulh x25, x22, x12
  smulh x19, x22, x8
  lsl x6, x17, #12
  sub v1.2d, v0.2d, v22.2d
  sqrdmulh z30.d, z21.d, z0.d
  madd x4, x26, x8, x30
  mul x5, x26, x12
  sub x15, x17, x26
  sub v2.2d, v13.2d, v0.2d
  mla z15.d, p0/m, z29.d, z0.d
  sub v24.2d, v16.2d, v10.2d
  madd x24, x9, x11, x5
  sub x13, x9, x23
  mul x22, x9, x14
  sqrdmlah z20.d, z5.d, z22.d
  smulh x30, x20, x11
  smulh x12, x20, x14
  add x26, x25, x30
  mla z3.d, p0/m, z4.d, z22.d
  add x5, x7, x21
  ldr x23, [x28, #1184]
  add x9, x23, x4
  add v23.2d, v18.2d, v25.2d
  ldr x20, [x28, #1088]
  add x25, x20, x16
  add x30, x2, x19
  ldr x7, [x28, #1072]
  add x23, x7, x30
  add x20, x24, x16
  mul x2, x17, x14
  shl v9.2d, v20.2d, #51
  sub v21.2d, v3.2d, v9.2d
  smulh x19, x6, x14
  madd x7, x17, x11, x22
  smulh x16, x6, x11
  lsl x14, x13, #12
  lsl x17, x15, #12
  sqrdmulh z13.d, z5.d, z19.d
  adr z0.d, [z21.d, z13.d, lsl #3]
  add x22, x26, x21
  mul z16.d, z4.d, z19.d
  add v22.2d, v26.2d, v23.2d
  add x6, x24, x2
  sub v9.2d, v10.2d, v19.2d
  add v5.2d, v8.2d, v20.2d
  ldr x21, [x28, #1168]
  add x24, x21, x20
  sub x21, x8, x11
  smulh x20, x14, x21
  madd x8, x13, x21, x24
  smulh x11, x14, x10
  adr z21.d, [z12.d, z17.d, lsl #3]
  ldr x24, [x28, #1152]
  add x14, x24, x22
  mla z22.d, p0/m, z28.d, z1.d
  add x24, x26, x19
  shl v26.2d, v28.2d, #12
  madd x22, x15, x10, x6
  stp q14, q24, [x28, #192]
  add v23.2d, v15.2d, v3.2d
  add v10.2d, v7.2d, v13.2d
  add x26, x12, x16
  add x6, x8, x2
  add x12, x4, x7
  add x16, x30, x26
  add v19.2d, v7.2d, v30.2d
  sub v12.2d, v4.2d, v29.2d
  shl v17.2d, v12.2d, #12
  ldp x4, x30, [x0, #-160]
  add x4, x9, x4
  mla z23.d, p0/m, z28.d, z9.d
  stp q21, q11, [x28, #960]
  ldp q14, q24, [x28, #64]
  add v7.2d, v6.2d, v19.2d
  add v4.2d, v18.2d, v16.2d
  sqrdmlah z10.d, z17.d, z9.d
  str x6, [x28, #1024]
  smulh x6, x17, x21
  smulh x17, x17, x10
  add x14, x14, x20
  stp q31, q2, [x28, #224]
  sqrdmlah z5.d, z26.d, z9.d
  madd x20, x13, x10, x12
  sqrdmlah z5.d, z17.d, z1.d
  ldp x13, x10, [x0, #-176]
  add x12, x23, x26
  shl v29.2d, v13.2d, #51
  ldp q28, q21, [x28, #32]
  mla z4.d, p0/m, z12.d, z9.d
  add x9, x9, x7
  add x16, x16, x11
  ldp q11, q6, [x28, #96]
  ldp q19, q18, [x28, #192]
  mla z23.d, p0/m, z12.d, z1.d
  add x11, x24, x17
  ldr q31, [x28, #1040]
  add v2.2d, v31.2d, v15.2d
  add v17.2d, v27.2d, v30.2d
  ldp q9, q12, [x28, #160]
  ldr q31, [x28, #1136]
  add v15.2d, v31.2d, v25.2d
  sub v27.2d, v16.2d, v29.2d
  madd x24, x15, x21, x20
  sub x17, x7, x26, lsl #52
  add x15, x16, x6
  add v30.2d, v2.2d, v3.2d
  ldp q31, q25, [x28, #224]
  stp q27, q0, [x28, #256]
  add v29.2d, v2.2d, v14.2d
  shl v3.2d, v5.2d, #51
  sub x21, x22, x11, lsl #52
  add v27.2d, v22.2d, v16.2d
  add x20, x21, x26, lsl #4
  ldr q0, [x28, #1104]
  add v2.2d, v0.2d, v8.2d
  shl v14.2d, v10.2d, #51
  add v16.2d, v22.2d, v28.2d
  sqrdmlah z7.d, z26.d, z1.d
  ldp q0, q8, [x28, #0]
  shl v22.2d, v19.2d, #12
  sub x7, x2, x19, lsl #52
  sub v28.2d, v23.2d, v3.2d
  add x16, x8, x13
  sub v26.2d, v4.2d, v14.2d
  add x6, x17, x19, lsl #4
  sub x21, x24, x15, lsl #52
  add x26, x14, x10
  add v1.2d, v2.2d, v24.2d
  add v3.2d, v15.2d, v11.2d
  add v14.2d, v15.2d, v4.2d
  sqrdmulh z24.d, z22.d, z18.d
  ldp x2, x8, [x0, #-144]
  add v11.2d, v2.2d, v20.2d
  adr z15.d, [z26.d, z20.d, lsl #3]
  stp x7, x6, [x0, #-64]
  adr z4.d, [z28.d, z10.d, lsl #3]
  shl v2.2d, v9.2d, #12
  ldp x13, x17, [x0, #-96]
  ldp x10, x7, [x0, #-80]
  add v26.2d, v17.2d, v6.2d
  add v20.2d, v17.2d, v10.2d
  add x6, x14, x19
  mul z28.d, z19.d, z18.d
  add v6.2d, v7.2d, v13.2d
  ldp x14, x19, [x0, #-112]
  str x12, [x28, #1056]
  mul x12, x13, x17
  add v17.2d, v7.2d, v21.2d
  shl v10.2d, v31.2d, #12
  stp q15, q4, [x28, #288]
  sqrdmlah z24.d, z2.d, z12.d
  ldp q13, q7, [x28, #128]
  add x22, x25, x22
  add x21, x21, x11, lsl #4
  stp x20, x21, [x0, #-48]
  add v21.2d, v23.2d, v0.2d
  ldp x20, x21, [x0, #-128]
  mul z15.d, z31.d, z18.d
  sqrdmulh z4.d, z10.d, z18.d
  add x23, x23, x30
  add x30, x5, x8
  lsl x8, x13, #12
  str x9, [x28, #1184]
  smulh x9, x8, x7
  sqrdmulh z23.d, z10.d, z25.d
  add x5, x5, x11
  mul z0.d, z9.d, z7.d
  add x11, x25, x2
  add v10.2d, v5.2d, v8.2d
  lsl x25, x10, #12
  sqrdmlah z4.d, z22.d, z25.d
  madd x2, x14, x19, x12
  smulh x12, x25, x17
  shl v8.2d, v13.2d, #12
  mla z15.d, p0/m, z19.d, z25.d
  sqrdmulh z22.d, z2.d, z7.d
  sqrdmulh z2.d, z8.d, z7.d
  str x30, [x28, #1088]
  mul x30, x10, x7
  add v26.2d, v26.2d, v23.2d
  add x12, x12, x9
  str q5, [x28, #1072]
  mul z5.d, z13.d, z7.d
  lsl x9, x14, #12
  sub v18.2d, v18.2d, v7.2d
  str x22, [x28, #1168]
  str x5, [x28, #1152]
  ldp x22, x5, [x0, #-192]
  add x24, x24, x22
  mul x22, x10, x17
  add v7.2d, v24.2d, v23.2d
  smulh x8, x8, x17
  str x24, [x28, #1040]
  smulh x24, x9, x19
  sub v23.2d, v13.2d, v19.2d
  mla z0.d, p0/m, z13.d, z12.d
  smulh x9, x9, x21
  smulh x25, x25, x7
  add v19.2d, v17.2d, v7.2d
  sqrdmlah z22.d, z8.d, z12.d
  add x8, x8, x24
  add x24, x15, x5
  mul x5, x14, x21
  str x15, [x28, #1136]
  lsl x15, x20, #12
  madd x22, x13, x7, x22
  str x24, [x28, #1104]
  mul x24, x20, x21
  add x4, x4, x22
  str x22, [x28, #1200]
  smulh x22, x15, x21
  smulh x15, x15, x19
  madd x5, x20, x19, x5
  add x23, x23, x12
  sub x20, x20, x13
  sub x13, x17, x21
  add x17, x2, x24
  add x21, x11, x30
  ldr x11, [x28, #1024]
  add x11, x11, x24
  add x24, x2, x30
  mla z28.d, p0/m, z9.d, z12.d
  sub x2, x4, x23, lsl #52
  add x30, x16, x24
  sub v13.2d, v9.2d, v31.2d
  add x4, x6, x22
  sub v17.2d, v25.2d, v12.2d
  mul z7.d, z31.d, z25.d
  add x16, x9, x15
  add v8.2d, v15.2d, v0.2d
  add v9.2d, v4.2d, v22.2d
  add x24, x8, x22
  add x6, x8, x25
  sub x9, x14, x10
  add x15, x26, x6
  sub x22, x7, x19
  lsl x8, x20, #12
  smulh x14, x8, x22
  shl v12.2d, v13.2d, #12
  lsl x10, x9, #12
  ldr x26, [x28, #1152]
  add x6, x26, x24
  ldr x7, [x28, #1168]
  add x19, x7, x17
  ldr x26, [x28, #1200]
  add x24, x26, x5
  add x7, x12, x16
  ldr x17, [x28, #1040]
  add x26, x17, x24
  add v31.2d, v10.2d, v9.2d
  ldr x12, [x28, #1104]
  add x17, x12, x7
  ldr x24, [x28, #1088]
  add x12, x24, x25
  madd x7, x20, x13, x19
  ldp x24, x25, [x0, #-192]
  add v25.2d, v21.2d, v8.2d
  ldr x19, [x28, #1184]
  add x19, x19, x5
  sqrdmlah z31.d, z12.d, z18.d
  sub x5, x21, x12, lsl #52
  ldr x21, [x28, #1056]
  add x21, x21, x16
  smulh x16, x10, x22
  add v10.2d, v29.2d, v15.2d
  madd x26, x9, x13, x26
  smulh x8, x8, x13
  smulh x10, x10, x13
  add x13, x5, x23, lsl #4
  mla z25.d, p0/m, z13.d, z18.d
  madd x5, x20, x22, x26
  add v9.2d, v24.2d, v2.2d
  madd x23, x9, x22, x30
  add x20, x15, x16
  sub x26, x19, x21, lsl #52
  ldp x9, x22, [x0, #-208]
  ldp x30, x15, [x0, #-48]
  sub x16, x24, x25, lsl #52
  sqrdmlah z19.d, z12.d, z17.d
  shl v21.2d, v19.2d, #51
  add x19, x17, x10
  add x24, x2, x20, lsl #4
  shl v8.2d, v23.2d, #12
  add x25, x6, x8
  sqrdmlah z31.d, z8.d, z17.d
  sub x17, x23, x20, lsl #52
  ldp x10, x2, [x0, #-224]
  add v29.2d, v20.2d, v9.2d
  add v15.2d, v28.2d, v7.2d
  mla z25.d, p0/m, z23.d, z17.d
  sub x6, x11, x4, lsl #52
  add x8, x19, x14
  sub x23, x5, x8, lsl #52
  ldp x20, x11, [x0, #-64]
  add x19, x26, x4, lsl #4
  add x14, x16, x12, lsl #4
  add v24.2d, v1.2d, v4.2d
  sub x5, x7, x25, lsl #52
  add v12.2d, v3.2d, v7.2d
  add v20.2d, v16.2d, v15.2d
  mla z20.d, p0/m, z13.d, z17.d
  ldp q9, q1, [x28, #0]
  sub v4.2d, v20.2d, v21.2d
  add x26, x17, x8, lsl #4
  ldr x4, [x28, #1136]
  add x16, x6, x4, lsl #4
  ldp q3, q7, [x28, #992]
  add x12, x13, x22, asr #16
  add x7, x19, x2
  shl v16.2d, v26.2d, #51
  add v15.2d, v28.2d, v5.2d
  add x17, x24, x22
  add v13.2d, v6.2d, v2.2d
  add v17.2d, v11.2d, v22.2d
  add v20.2d, v30.2d, v0.2d
  ubfiz x8, x22, #32, #16
  add x6, x17, x8
  add x4, x6, x9, asr #16
  shl v21.2d, v31.2d, #51
  sub v28.2d, v25.2d, v21.2d
  shl v6.2d, v17.2d, #51
  sub v2.2d, v20.2d, v6.2d
  add x13, x5, x21, lsl #4
  shl v11.2d, v24.2d, #51
  add v22.2d, v14.2d, v15.2d
  ldp q30, q0, [x28, #960]
  sub v25.2d, v12.2d, v16.2d
  shl v21.2d, v13.2d, #51
  ubfiz x19, x9, #32, #16
  add x24, x26, x9
  add x17, x23, x25, lsl #4
  sub v20.2d, v10.2d, v11.2d
  adr z6.d, [z20.d, z19.d, lsl #3]
  add v14.2d, v6.2d, v7.2d
  shl v15.2d, v1.2d, #51
  sub x8, x2, x22
  adr z12.d, [z25.d, z24.d, lsl #3]
  add x6, x13, x9
  add x5, x6, x10
  add x21, x17, x22
  sub x26, x10, x9
  shl v16.2d, v7.2d, #32
  adr z10.d, [z2.d, z13.d, lsl #3]
  add x23, x21, x2
  shl v11.2d, v3.2d, #32
  sub v20.2d, v0.2d, v7.2d
  ldp q19, q6, [x28, #288]
  add x25, x16, x10
  adr z1.d, [z4.d, z31.d, lsl #3]
  sub v25.2d, v9.2d, v15.2d
  ldr q24, [x28, #1120]
  and v2.16b, v16.16b, v24.16b
  sub x13, x14, x2
  add x6, x8, x23, asr #32
  sqrdmlah z29.d, z8.d, z18.d
  adr z13.d, [z28.d, z29.d, lsl #3]
  add v4.2d, v13.2d, v7.2d
  shl v31.2d, v29.2d, #51
  add v9.2d, v4.2d, v0.2d
  ldp q15, q16, [x28, #256]
  ssra v12.2d, v7.2d, #16
  and v8.16b, v11.16b, v24.16b
  add v28.2d, v1.2d, v3.2d
  and x17, x23, #0xffffffff
  add x22, x7, x14
  add v13.2d, v27.2d, v5.2d
  sub v29.2d, v13.2d, v21.2d
  ldr q4, [x28, #1072]
  adr z7.d, [z29.d, z4.d, lsl #3]
  add x9, x13, x22, asr #32
  ssra v20.2d, v9.2d, #32
  add x21, x26, x5, asr #32
  adr z11.d, [z25.d, z26.d, lsl #3]
  add v1.2d, v10.2d, v0.2d
  add v27.2d, v14.2d, v2.2d
  add v5.2d, v28.2d, v8.2d
  sub v13.2d, v11.2d, v0.2d
  and x16, x22, #0xffffffff
  add v21.2d, v1.2d, v11.2d
  ssra v13.2d, v21.2d, #32
  add x2, x15, x14
  ssra v27.2d, v3.2d, #16
  add x8, x25, x12
  and x23, x5, #0xffffffff
  mla z22.d, p0/m, z23.d, z18.d
  ssra v5.2d, v20.2d, #16
  sub x7, x12, x10
  sub v29.2d, v12.2d, v30.2d
  add x13, x24, x19
  add x26, x7, x8, asr #32
  add v4.2d, v7.2d, v30.2d
  sub v25.2d, v22.2d, v31.2d
  adr z26.d, [z25.d, z17.d, lsl #3]
  add v10.2d, v26.2d, v3.2d
  add v14.2d, v4.2d, v12.2d
  ssra v29.2d, v14.2d, #32
  trn1 v2.4s, v14.4s, v29.4s
  sub v28.2d, v30.2d, v3.2d
  sub x22, x4, x14
  and x15, x8, #0xffffffff
  add v8.2d, v10.2d, v30.2d
  add x25, x13, x6, asr #16
  ubfiz x5, x6, #32, #16
  orr x10, x17, x5
  add v0.2d, v19.2d, v12.2d
  ubfiz x24, x21, #32, #16
  add x19, x2, x4
  and x7, x19, #0xffffffff
  sub v1.2d, v27.2d, v11.2d
  ssra v28.2d, v8.2d, #32
  add x14, x30, x12
  neg v23.2d, v27.2d
  add v18.2d, v0.2d, v5.2d
  add x8, x22, x19, asr #32
  add v7.2d, v16.2d, v27.2d
  sub v22.2d, v5.2d, v12.2d
  ssra v22.2d, v18.2d, #32
  orr x13, x23, x24
  trn1 v31.4s, v8.4s, v28.4s
  trn1 v25.4s, v21.4s, v13.4s
  add x6, x13, x9, asr #16
  add v17.2d, v6.2d, v11.2d
  add x17, x11, x4
  ubfiz x5, x26, #32, #16
  ssra v23.2d, v7.2d, #32
  neg x2, x4
  ubfiz x30, x9, #32, #16
  orr x22, x16, x30
  and v26.16b, v31.16b, v24.16b
  add x19, x22, x26, asr #16
  and v4.16b, v25.16b, v24.16b
  trn1 v14.4s, v9.4s, v20.4s
  add x23, x10, x21, asr #16
  ubfiz x24, x8, #32, #16
  add v3.2d, v17.2d, v27.2d
  ssra v1.2d, v3.2d, #32
  add x13, x14, x25
  sub x11, x25, x12
  and v10.16b, v2.16b, v24.16b
  orr x4, x15, x5
  ssra v4.2d, v29.2d, #16
  ext v30.16b, v4.16b, v4.16b, #8
  ldr x9, [x0, #944]
  add v19.2d, v15.2d, v5.2d
  add x16, x2, x17, asr #32
  orr x30, x7, x24
  ldr d0, [x0, #768]
  trn1 v16.4s, v3.4s, v1.4s
  neg v12.2d, v5.2d
  add x22, x4, x8, asr #16
  and v8.16b, v14.16b, v24.16b
  add x26, x11, x13, asr #32
  trn1 v21.4s, v7.4s, v23.4s
  trn1 v6.4s, v18.4s, v22.4s
  ssra v10.2d, v1.2d, #16
  and x10, x13, #0xffffffff
  and x21, x17, #0xffffffff
  add x14, x20, x25
  and v11.16b, v16.16b, v24.16b
  ssra v26.2d, v13.2d, #16
  ldr x12, [x0, #928]
  ssra v8.2d, v28.2d, #16
  ldr d31, [x0, #816]
  and x15, x14, #0xffffffff
  ldr d25, [x0, #800]
  and v9.16b, v21.16b, v24.16b
  and v20.16b, v6.16b, v24.16b
  neg x5, x25
  ldr x2, [x0, #896]
  ldr x7, [x0, #912]
  ldr d17, [x0, #784]
  ssra v11.2d, v22.2d, #16
  ldr d27, [x0, #752]
  ldr d2, [x0, #736]
  ubfiz x24, x16, #32, #16
  ssra v12.2d, v19.2d, #32
  trn1 v29.4s, v19.4s, v12.4s
  ssra v20.2d, v23.2d, #16
  add x4, x5, x14, asr #32
  ext v15.16b, v26.16b, v26.16b, #8
  ldr d3, [x0, #720]
  ssra v9.2d, v12.2d, #16
  ext v5.16b, v9.16b, v9.16b, #8
  add v14.2d, v9.2d, v5.2d
  sub v7.2d, v14.2d, v3.2d
  ext v18.16b, v10.16b, v10.16b, #8
  ldr x8, [x0, #832]
  ext v1.16b, v8.16b, v8.16b, #8
  ldr x11, [x0, #864]
  ubfiz x13, x4, #32, #16
  ldr x17, [x0, #848]
  ldr x20, [x0, #880]
  ubfiz x25, x26, #32, #16
  ldr d16, [x0, #704]
  add x5, x7, x19, lsl #1
  add v13.2d, v26.2d, v15.2d
  add x14, x30, x26, asr #16
  add v28.2d, v8.2d, v1.2d
  add v21.2d, v4.2d, v30.2d
  orr x7, x21, x24
  ext v6.16b, v11.16b, v11.16b, #8
  add v22.2d, v11.2d, v6.2d
  ext v19.16b, v20.16b, v20.16b, #8
  orr x19, x10, x25
  add x30, x19, x16, asr #16
  sub v23.2d, v21.2d, v17.2d
  sub v12.2d, v28.2d, v31.2d
  sub v9.2d, v13.2d, v25.2d
  add x26, x7, x4, asr #16
  add v5.2d, v20.2d, v19.2d
  add x21, x9, x23, lsl #1
  add v14.2d, v10.2d, v18.2d
  sub v3.2d, v14.2d, v0.2d
  stp q3, q23, [x0, #384]
  add x24, x12, x6, lsl #1
  and v26.16b, v29.16b, v24.16b
  ext v15.16b, v26.16b, v26.16b, #8
  add v8.2d, v26.2d, v15.2d
  orr x10, x15, x13
  stp q9, q12, [x0, #416]
  add x25, x2, x22, lsl #1
  sub v1.2d, v22.2d, v27.2d
  sub v4.2d, v8.2d, v16.2d
  sub v30.2d, v5.2d, v2.2d
  add x19, x20, x14, lsl #1
  stp x24, x21, [x0, #176]
  add x16, x11, x30, lsl #1
  add x7, x17, x26, lsl #1
  stp x25, x5, [x0, #160]
  add x4, x8, x10, lsl #1
  stp x16, x19, [x0, #144]
  stp q4, q7, [x0, #320]
  stp x4, x7, [x0, #128]
  stp q30, q1, [x0, #352]
Lm_times384s_seam_end:
  add x27, x27, #1
  sub x3, x28, x27
  cbnz x3, Lm_times384s_digit
Lm_times384s_end:
  add x3, x28, #1, lsl #12
  add x3, x3, #944
  ldp q0, q1, [x0, #544]
  ldp q2, q3, [x0, #416]
  ldp q4, q5, [x0, #512]
  ldp q6, q7, [x0, #384]
  ldp q8, q9, [x0, #480]
  ldp q10, q11, [x0, #352]
  ldp q12, q13, [x0, #448]
  ldp q14, q15, [x0, #320]
  ldp d16, d17, [x0, #48]
  ldp d18, d19, [x0, #32]
  ldp d20, d21, [x0, #16]
  ldp d22, d23, [x0, #0]
  zip2 v24.2d, v1.2d, v3.2d
  zip2 v25.2d, v0.2d, v2.2d
  zip2 v26.2d, v5.2d, v7.2d
  zip2 v27.2d, v4.2d, v6.2d
  zip2 v28.2d, v9.2d, v11.2d
  zip2 v29.2d, v8.2d, v10.2d
  zip2 v30.2d, v13.2d, v15.2d
  zip2 v31.2d, v12.2d, v14.2d
  zip1 v1.2d, v25.2d, v24.2d
  zip1 v3.2d, v29.2d, v28.2d
  zip1 v0.2d, v27.2d, v26.2d
  zip1 v2.2d, v31.2d, v30.2d
  add x2, x3, #0
  add x4, x3, #64
  zip2 v5.2d, v25.2d, v24.2d
  zip2 v7.2d, v29.2d, v28.2d
  zip2 v4.2d, v27.2d, v26.2d
  zip2 v6.2d, v31.2d, v30.2d
  zip1 v9.2d, v22.2d, v23.2d
  zip1 v11.2d, v20.2d, v21.2d
  zip1 v8.2d, v18.2d, v19.2d
  zip1 v10.2d, v16.2d, v17.2d
  stp q2, q3, [x2, #0]
  stp q0, q1, [x2, #32]
  zip2 v13.2d, v22.2d, v23.2d
  zip2 v15.2d, v20.2d, v21.2d
  zip2 v12.2d, v18.2d, v19.2d
  zip2 v14.2d, v16.2d, v17.2d
  stp q6, q7, [x4, #0]
  stp q4, q5, [x4, #32]
  add x5, x3, #128
  stp q9, q11, [x5, #0]
  stp q8, q10, [x5, #32]
  add x6, x3, #192
  stp q13, q15, [x6, #0]
  stp q12, q14, [x6, #32]
  ldr x16, [x28, #3560]
  mov x4, #108
  eor x4, x4, x16
  sub x4, x4, x16
  stp x4, xzr, [x3, #448]
  stp xzr, xzr, [x3, #464]
  stp xzr, xzr, [x3, #480]
  stp xzr, xzr, [x3, #496]
FASTP_ADR x27, Lm_times384s_list2
  bl Lm_times384s_run
Lm_times384s_ended:
  add x1, x3, #256
  ldr x0, [x28, #3552]
  mov x3, #3
Lm_times384s_join:
  ldp x5, x6, [x1, #0]
  ldp x7, x8, [x1, #16]
  ldp x9, x10, [x1, #32]
  ldp x11, x12, [x1, #48]
  mov x14, #0x4000000000000
  add x12, x12, x14
  mov x14, #-4
  add x5, x5, x14
  sub x5, x5, x14, lsl #32
  add x7, x7, x14
  add x7, x7, x14, lsl #32
  add x6, x6, x5, asr #48
  and x5, x5, #0xffffffffffff
  add x7, x7, x6, asr #48
  and x6, x6, #0xffffffffffff
  add x8, x8, x7, asr #48
  and x7, x7, #0xffffffffffff
  add x9, x9, x8, asr #48
  and x8, x8, #0xffffffffffff
  add x10, x10, x9, asr #48
  and x9, x9, #0xffffffffffff
  add x11, x11, x10, asr #48
  and x10, x10, #0xffffffffffff
  add x12, x12, x11, asr #48
  and x11, x11, #0xffffffffffff
  lsr x14, x12, #48
  and x12, x12, #0xffffffffffff
  add x5, x5, x14
  sub x5, x5, x14, lsl #32
  add x7, x7, x14
  add x7, x7, x14, lsl #32
  add x6, x6, x5, asr #48
  and x5, x5, #0xffffffffffff
  add x7, x7, x6, asr #48
  and x6, x6, #0xffffffffffff
  add x8, x8, x7, asr #48
  and x7, x7, #0xffffffffffff
  add x9, x9, x8, asr #48
  and x8, x8, #0xffffffffffff
  add x10, x10, x9, asr #48
  and x9, x9, #0xffffffffffff
  add x11, x11, x10, asr #48
  and x10, x10, #0xffffffffffff
  add x12, x12, x11, asr #48
  and x11, x11, #0xffffffffffff
  lsr x5, x5, #0
  orr x5, x5, x6, lsl #48
  lsr x6, x6, #16
  orr x6, x6, x7, lsl #32
  lsr x7, x7, #32
  orr x7, x7, x8, lsl #16
  lsr x8, x9, #0
  orr x8, x8, x10, lsl #48
  lsr x9, x10, #16
  orr x9, x9, x11, lsl #32
  lsr x10, x11, #32
  orr x10, x10, x12, lsl #16
  lsr x11, x12, #48
  sub x12, x11, x11, lsl #32
  sub x13, xzr, x11
  lsr x13, x13, #32
  adds x5, x5, x12
  adcs x6, x6, x13
  adcs x7, x7, x11
  adcs x8, x8, xzr
  adcs x9, x9, xzr
  adcs x10, x10, xzr
  stp x5, x6, [x0, #0]
  stp x7, x8, [x0, #16]
  stp x9, x10, [x0, #32]
Lm_times384s_join_end:
  add x1, x1, #64
  add x0, x0, #48
  sub x3, x3, #1
  cbnz x3, Lm_times384s_join
  add sp, sp, #4, lsl #12
  add sp, sp, #1008
  ldp x19, x20, [sp, #0]
  ldp x21, x22, [sp, #16]
  ldp x23, x24, [sp, #32]
  ldp x25, x26, [sp, #48]
  ldp x27, x28, [sp, #64]
  ldp x29, x30, [sp, #80]
  ldp d8, d9, [sp, #96]
  ldp d10, d11, [sp, #112]
  ldp d12, d13, [sp, #128]
  ldp d14, d15, [sp, #144]
  add sp, sp, #160
  nop
  ret
  .p2align 5
Lm_times384s_run:
  mov x29, x30
  movi v0.16b, #0
  mov x5, #1
  add x4, x28, #3232
  stp q0, q0, [x4]
  stp q0, q0, [x4, #32]
  add x4, x28, #3360
  stp q0, q0, [x4]
  stp q0, q0, [x4, #32]
  str x5, [x4]
Lm_times384s_row:
  ldr x4, [x27]
  tbz x4, #0, Lm_times384s_places
  add x27, x27, #8
  ubfx x5, x4, #4, #12
  add x5, x28, x5, lsl #3
  ubfx x6, x4, #16, #12
  add x6, x28, x6, lsl #3
  ubfx x7, x4, #28, #12
  add x7, x28, x7, lsl #3
  sbfx x8, x4, #40, #12
  asr x9, x4, #52
  dup v16.2d, x8
  dup v17.2d, x9
  ldp q0, q1, [x6]
  ldp q2, q3, [x6, #32]
  ldp q4, q5, [x7]
  ldp q6, q7, [x7, #32]
  mul z0.d, z0.d, z16.d
  mul z1.d, z1.d, z16.d
  mul z2.d, z2.d, z16.d
  mul z3.d, z3.d, z16.d
  mla z0.d, p0/m, z4.d, z17.d
  mla z1.d, p0/m, z5.d, z17.d
  mla z2.d, p0/m, z6.d, z17.d
  mla z3.d, p0/m, z7.d, z17.d
  tbz x4, #1, Lm_times384s_formed
  movi v31.16b, #0
  movi v30.2d, #0xffffffffffff
  sshr v4.2d, v0.2d, #48
  and v0.16b, v0.16b, v30.16b
  sshr v5.2d, v1.2d, #48
  and v1.16b, v1.16b, v30.16b
  sshr v6.2d, v2.2d, #48
  and v2.16b, v2.16b, v30.16b
  sshr v7.2d, v3.2d, #48
  and v3.16b, v3.16b, v30.16b
  ext v16.16b, v31.16b, v4.16b, #8
  ext v17.16b, v4.16b, v5.16b, #8
  ext v18.16b, v5.16b, v6.16b, #8
  ext v19.16b, v6.16b, v7.16b, #8
  ext v20.16b, v7.16b, v31.16b, #8
  shl v21.2d, v20.2d, #32
  add v16.2d, v16.2d, v20.2d
  add v17.2d, v17.2d, v20.2d
  sub v0.2d, v0.2d, v21.2d
  add v1.2d, v1.2d, v21.2d
  add v0.2d, v0.2d, v16.2d
  add v1.2d, v1.2d, v17.2d
  add v2.2d, v2.2d, v18.2d
  add v3.2d, v3.2d, v19.2d
Lm_times384s_formed:
  stp q0, q1, [x5]
  stp q2, q3, [x5, #32]
  b Lm_times384s_row
Lm_times384s_places:
  cbz x4, Lm_times384s_done
  ldp x5, x6, [x27, #8]
  add x27, x27, #24
  add x7, x28, #2560
  ubfx x8, x4, #0, #16
  add x8, x28, x8
  ubfx x9, x4, #16, #16
  add x9, x28, x9
  stp x8, x9, [x7, #0]
  ubfx x8, x4, #32, #16
  add x8, x28, x8
  ubfx x9, x4, #48, #16
  add x9, x28, x9
  stp x8, x9, [x7, #16]
  ubfx x8, x5, #0, #16
  add x8, x28, x8
  ubfx x9, x5, #16, #16
  add x9, x28, x9
  stp x8, x9, [x7, #32]
  ubfx x8, x5, #32, #16
  add x8, x28, x8
  ubfx x9, x5, #48, #16
  add x9, x28, x9
  stp x8, x9, [x7, #48]
  ubfx x8, x6, #0, #16
  add x8, x28, x8
  ubfx x9, x6, #16, #16
  add x9, x28, x9
  stp x8, x9, [x7, #64]
  ubfx x8, x6, #32, #16
  add x8, x28, x8
  ubfx x9, x6, #48, #16
  add x9, x28, x9
  stp x8, x9, [x7, #80]
FASTP_ADR x8, Lm_times384s_list0
  sub x8, x27, x8
FASTP_ADR x9, Lm_times384s_limb
  add x9, x9, x8, lsl #3
  prfm pldl2keep, [x27, #256]
  prfm pldl2keep, [x9, #0]
  prfm pldl2keep, [x9, #64]
  prfm pldl2keep, [x9, #128]
  prfm pldl2keep, [x9, #192]
  prfm pldl2keep, [x9, #256]
  prfm pldl2keep, [x9, #320]
  prfm pldl2keep, [x9, #384]
  prfm pldl2keep, [x9, #448]
Lm_times384s_three:
  ldr x2, [x28, #2568]
  ldr x4, [x28, #2600]
  ldr x5, [x28, #2576]
  ldr x6, [x28, #2608]
  ldp q0, q1, [x2, #0]
  ldp q2, q3, [x2, #32]
  ldp q4, q5, [x4, #0]
  ldp q6, q7, [x4, #32]
  ldp q8, q9, [x5, #32]
  ldp q10, q11, [x6, #32]
  ldr x7, [x28, #2584]
  ldr x8, [x28, #2616]
  ldr x9, [x28, #2632]
  ldr x10, [x28, #2640]
  ldp q12, q13, [x5, #0]
  ldp q14, q15, [x6, #0]
  ldp q16, q17, [x7, #0]
  ldp q18, q19, [x8, #0]
  ldp q20, q21, [x7, #32]
  zip1 v22.2d, v0.2d, v4.2d
  ldp q23, q24, [x8, #32]
  zip2 v25.2d, v3.2d, v7.2d
  zip2 v26.2d, v9.2d, v11.2d
  zip2 v27.2d, v0.2d, v4.2d
  zip1 v28.2d, v1.2d, v5.2d
  zip2 v29.2d, v1.2d, v5.2d
  zip1 v30.2d, v9.2d, v11.2d
  zip1 v31.2d, v2.2d, v6.2d
  zip2 v0.2d, v2.2d, v6.2d
  zip1 v4.2d, v3.2d, v7.2d
  mul z1.d, z25.d, z26.d
  zip1 v5.2d, v8.2d, v10.2d
  zip2 v9.2d, v8.2d, v10.2d
  shl v11.2d, v25.2d, #12
  mul z2.d, z25.d, z30.d
  ldr x11, [x9, #56]
  ldr x12, [x10, #56]
  shl v6.2d, v4.2d, #12
  zip1 v3.2d, v12.2d, v14.2d
  zip2 v7.2d, v12.2d, v14.2d
  zip1 v8.2d, v13.2d, v15.2d
  ldr x13, [x9, #40]
  ldr x14, [x10, #48]
  zip2 v10.2d, v13.2d, v15.2d
  sqrdmulh z12.d, z11.d, z26.d
  zip1 v14.2d, v16.2d, v18.2d
  zip2 v13.2d, v16.2d, v18.2d
  ldr x15, [x10, #40]
  zip1 v15.2d, v17.2d, v19.2d
  zip2 v16.2d, v17.2d, v19.2d
  zip1 v18.2d, v20.2d, v23.2d
  sqrdmulh z17.d, z11.d, z30.d
  ldr x16, [x9, #48]
  ldr x17, [x10, #32]
  zip2 v19.2d, v20.2d, v23.2d
  zip1 v11.2d, v21.2d, v24.2d
  zip2 v20.2d, v21.2d, v24.2d
  mul z23.d, z4.d, z30.d
  str q14, [x28, #0]
  sqrdmulh z21.d, z6.d, z30.d
  ldr x19, [x9, #32]
  shl v24.2d, v0.2d, #12
  sqrdmlah z17.d, z6.d, z26.d
  lsl x20, x11, #12
  mul x21, x11, x12
  mla z23.d, p0/m, z0.d, z9.d
  ldr x22, [x28, #2648]
  lsl x23, x13, #12
  smulh x24, x20, x12
  mul x25, x11, x14
  sqrdmlah z21.d, z24.d, z9.d
  lsl x26, x16, #12
  lsl x30, x19, #12
  smulh x2, x20, x14
  smulh x4, x23, x15
  str q13, [x28, #16]
  mul z14.d, z0.d, z5.d
  mul x5, x13, x17
  sub x6, x19, x16
  mul x7, x16, x14
  smulh x8, x26, x14
  smulh x20, x26, x12
  sqrdmulh z6.d, z24.d, z5.d
  smulh x26, x23, x17
  madd x23, x16, x12, x25
  madd x25, x13, x15, x7
  add x7, x8, x4
  str q15, [x28, #32]
  mul z13.d, z31.d, z5.d
  add x8, x2, x20
  str q16, [x28, #48]
  shl v24.2d, v31.2d, #12
  str q18, [x28, #64]
  sub v15.2d, v0.2d, v25.2d
  mla z2.d, p0/m, z4.d, z26.d
  mul x4, x19, x17
  smulh x2, x30, x15
  smulh x20, x30, x17
  str q19, [x28, #80]
  sub v16.2d, v26.2d, v9.2d
  mla z14.d, p0/m, z31.d, z9.d
  str q11, [x28, #96]
  sub v18.2d, v31.2d, v4.2d
  str q20, [x28, #112]
  sub v19.2d, v30.2d, v5.2d
  shl v11.2d, v15.2d, #12
  sqrdmlah z6.d, z24.d, z9.d
  madd x30, x19, x15, x5
  add x5, x26, x2
  add x26, x25, x4
  add x2, x7, x20
  sqrdmulh z20.d, z24.d, z5.d
  add v24.2d, v23.2d, v1.2d
  str x20, [x28, #128]
  add x20, x23, x30
  str x4, [x28, #144]
  add x4, x8, x5
  str q26, [x28, #160]
  shl v26.2d, v18.2d, #12
  add x25, x25, x21
  add x7, x7, x24
  add v23.2d, v23.2d, v13.2d
  str x5, [x28, #176]
  sub x5, x14, x17
  str x30, [x28, #192]
  sub x30, x13, x11
  str x12, [x28, #208]
  sub x12, x12, x15
  str x14, [x28, #224]
  lsl x14, x30, #12
  mla z24.d, p0/m, z15.d, z16.d
  str q13, [x28, #240]
  add v13.2d, v21.2d, v12.2d
  str x11, [x28, #256]
  lsl x11, x6, #12
  madd x25, x30, x12, x25
  str x15, [x28, #272]
  smulh x15, x14, x12
  madd x30, x30, x5, x20
  mla z23.d, p0/m, z18.d, z19.d
  str q14, [x28, #288]
  add v14.2d, v2.2d, v14.2d
  smulh x20, x14, x5
  madd x14, x6, x5, x26
  smulh x26, x11, x5
  madd x5, x6, x12, x30
  str q6, [x28, #304]
  add v6.2d, v17.2d, v6.2d
  sqrdmlah z13.d, z11.d, z16.d
  str x25, [x28, #320]
  add x6, x7, x15
  smulh x30, x11, x12
  sub v31.2d, v22.2d, v31.2d
  add v21.2d, v21.2d, v20.2d
  mla z14.d, p0/m, z15.d, z19.d
  str x23, [x28, #336]
  sub x7, x23, x8, lsl #52
  str x8, [x28, #352]
  str x21, [x28, #368]
  add x15, x4, x20
  sqrdmlah z6.d, z11.d, z19.d
  sub x11, x25, x6, lsl #52
  sub x12, x21, x24, lsl #52
  str x5, [x28, #384]
  str x6, [x28, #400]
  str q31, [x28, #416]
  sqrdmlah z21.d, z26.d, z19.d
  str x24, [x28, #432]
  add x23, x2, x26
  lsl x4, x24, #4
  str x4, [x28, #448]
  add x20, x15, x30
  mla z14.d, p0/m, z18.d, z16.d
  add x25, x7, x6, lsl #4
  ldr x21, [x9, #0]
  add x5, x12, x8, lsl #4
  add x2, x11, x20, lsl #4
  sqrdmlah z6.d, z26.d, z16.d
  shl v15.2d, v13.2d, #51
  str x25, [x28, #464]
  str x20, [x28, #480]
  ldr x26, [x9, #8]
  ldr x24, [x9, #16]
  str x2, [x28, #496]
  sub v11.2d, v5.2d, v3.2d
  str x5, [x28, #512]
  ldr x4, [x9, #24]
  ldr x15, [x10, #0]
  str q24, [x28, #528]
  sub v31.2d, v24.2d, v15.2d
  shl v19.2d, v17.2d, #51
  ldr x30, [x10, #8]
  ldr x7, [x10, #16]
  ldr x6, [x10, #24]
  str q2, [x28, #544]
  str q11, [x28, #560]
  shl v18.2d, v29.2d, #12
  sub x12, x21, x19
  str q12, [x28, #576]
  str q14, [x28, #592]
  shl v26.2d, v12.2d, #51
  sub v16.2d, v2.2d, v19.2d
  mul z5.d, z29.d, z10.d
  sub x8, x26, x13
  sub x11, x24, x16
  shl v24.2d, v12.2d, #3
  adr z15.d, [z31.d, z6.d, lsl #3]
  str q6, [x28, #608]
  sqrdmulh z11.d, z18.d, z10.d
  str x12, [x28, #624]
  lsl x25, x24, #12
  str q17, [x28, #640]
  str q1, [x28, #656]
  sub v14.2d, v1.2d, v26.2d
  mul z2.d, z29.d, z8.d
  sub x20, x17, x15
  ldr x2, [x28, #272]
  sub x5, x2, x30
  sub v19.2d, v27.2d, v0.2d
  str q24, [x28, #272]
  shl v12.2d, v28.2d, #12
  sqrdmulh z31.d, z18.d, z8.d
  ldr x9, [x28, #256]
  sub x10, x4, x9
  str x8, [x28, #256]
  str x11, [x28, #672]
  str q13, [x28, #688]
  adr z6.d, [z16.d, z13.d, lsl #3]
  mul z1.d, z28.d, z8.d
  lsl x19, x4, #12
  ldr x13, [x28, #224]
  sub x16, x13, x7
  ldr x12, [x28, #208]
  sub x17, x12, x6
  sub v26.2d, v9.2d, v7.2d
  str q19, [x28, #224]
  sqrdmulh z0.d, z12.d, z8.d
  str x20, [x28, #208]
  str x5, [x28, #704]
  mul x2, x4, x6
  smulh x9, x19, x6
  shl v24.2d, v27.2d, #12
  sqrdmlah z31.d, z12.d, z10.d
  str x16, [x28, #720]
  str x10, [x28, #736]
  mul x8, x4, x7
  smulh x11, x19, x7
  lsl x13, x26, #12
  mla z1.d, p0/m, z27.d, z7.d
  lsl x12, x21, #12
  str x17, [x28, #752]
  mul x20, x24, x7
  smulh x5, x25, x7
  smulh x16, x25, x6
  sqrdmlah z0.d, z24.d, z7.d
  sub x10, x7, x15
  add x19, x14, x2
  add x17, x23, x9
  sub x25, x26, x4
  madd x7, x24, x6, x8
  sqrdmulh z18.d, z24.d, z3.d
  sub x14, x21, x24
  sub x23, x6, x30
  madd x4, x26, x30, x20
  str q15, [x28, #768]
  shl v16.2d, v22.2d, #12
  mla z2.d, p0/m, z28.d, z10.d
  mul x8, x26, x15
  add x24, x11, x16
  sub v13.2d, v28.2d, v4.2d
  sub v9.2d, v30.2d, v8.2d
  str q26, [x28, #784]
  mul z19.d, z27.d, z3.d
  smulh x6, x13, x30
  smulh x20, x13, x15
  madd x26, x21, x30, x8
  sub v12.2d, v29.2d, v25.2d
  ldr q24, [x28, #160]
  sub v15.2d, v24.2d, v10.2d
  sqrdmlah z18.d, z16.d, z7.d
  mul x11, x21, x15
  ldr x16, [x28, #192]
  add x13, x16, x7
  add x8, x5, x6
  adr z4.d, [z14.d, z17.d, lsl #3]
  add v30.2d, v1.2d, v5.2d
  sqrdmulh z26.d, z16.d, z3.d
  smulh x21, x12, x15
  smulh x16, x12, x30
  add x5, x4, x2
  sub v25.2d, v27.2d, v29.2d
  add v24.2d, v0.2d, v11.2d
  mla z19.d, p0/m, z22.d, z7.d
  ldr x6, [x28, #176]
  add x15, x6, x24
  lsl x12, x25, #12
  str q13, [x28, #160]
  str q9, [x28, #192]
  sub v14.2d, v10.2d, v7.2d
  ldr q17, [x28, #240]
  add v16.2d, v17.2d, v30.2d
  str q6, [x28, #176]
  str q12, [x28, #240]
  sub v27.2d, v22.2d, v28.2d
  shl v29.2d, v25.2d, #12
  mul z13.d, z22.d, z3.d
  add v9.2d, v20.2d, v24.2d
  add x30, x7, x26
  str q4, [x28, #800]
  str q15, [x28, #816]
  sub v10.2d, v8.2d, v3.2d
  mla z16.d, p0/m, z25.d, z14.d
  add v7.2d, v31.2d, v18.2d
  add x2, x8, x9
  ldr x6, [x28, #144]
  add x7, x6, x5
  lsl x9, x14, #12
  shl v17.2d, v27.2d, #12
  sqrdmlah z9.d, z29.d, z14.d
  add v30.2d, v0.2d, v26.2d
  add x6, x4, x11
  add v6.2d, v23.2d, v5.2d
  ldr q12, [x28, #544]
  ldr q28, [x28, #640]
  add v22.2d, v2.2d, v19.2d
  sqrdmlah z7.d, z29.d, z10.d
  ldr x5, [x28, #128]
  add x4, x5, x2
  madd x5, x25, x23, x7
  add v20.2d, v21.2d, v11.2d
  ldr q24, [x28, #656]
  ldr q4, [x28, #576]
  sqrdmlah z30.d, z17.d, z10.d
  smulh x2, x12, x23
  smulh x7, x12, x10
  add x12, x20, x16
  ldr q15, [x28, #528]
  add v8.2d, v1.2d, v13.2d
  mla z22.d, p0/m, z25.d, z10.d
  add x20, x8, x21
  madd x16, x25, x10, x30
  smulh x8, x9, x10
  ldr q3, [x28, #688]
  smulh x25, x9, x23
  sqrdmlah z7.d, z17.d, z14.d
  ldr q0, [x28, #304]
  add v23.2d, v0.2d, v31.2d
  ldr q5, [x28, #288]
  add v29.2d, v5.2d, v2.2d
  ldr q21, [x28, #416]
  ldr q11, [x28, #560]
  ldr q1, [x28, #240]
  mla z8.d, p0/m, z27.d, z10.d
  ldr x30, [x28, #320]
  add x9, x24, x12
  ldr q25, [x28, #192]
  add x24, x4, x2
  shl v17.2d, v18.2d, #51
  mla z22.d, p0/m, z27.d, z14.d
  madd x4, x14, x10, x6
  add v0.2d, v29.2d, v12.2d
  add v31.2d, v23.2d, v28.2d
  add v5.2d, v23.2d, v18.2d
  shl v2.2d, v26.2d, #51
  ldr q10, [x28, #160]
  add x2, x5, x11
  add v27.2d, v6.2d, v24.2d
  add v14.2d, v20.2d, v4.2d
  ldr q12, [x28, #592]
  sub v28.2d, v19.2d, v17.2d
  shl v23.2d, v30.2d, #51
  ldr x10, [x28, #400]
  sub x6, x11, x21, lsl #52
  add v24.2d, v29.2d, v19.2d
  sub v4.2d, v13.2d, v2.2d
  add v17.2d, v16.2d, v13.2d
  shl v29.2d, v7.2d, #51
  add v19.2d, v16.2d, v15.2d
  add v2.2d, v9.2d, v3.2d
  ldr q13, [x28, #224]
  ldr q16, [x28, #816]
  adr z15.d, [z28.d, z26.d, lsl #3]
  sub v3.2d, v8.2d, v23.2d
  add x11, x9, x7
  add v28.2d, v9.2d, v26.2d
  str q4, [x28, #144]
  shl v23.2d, v1.2d, #12
  mul z9.d, z21.d, z11.d
  sub v26.2d, v22.2d, v29.2d
  add x9, x20, x8
  str q15, [x28, #544]
  ldr q4, [x28, #784]
  add v29.2d, v20.2d, v30.2d
  mul z15.d, z1.d, z25.d
  adr z20.d, [z3.d, z18.d, lsl #3]
  madd x7, x14, x23, x16
  add x20, x24, x21
  add v3.2d, v6.2d, v8.2d
  shl v18.2d, v10.2d, #12
  adr z6.d, [z26.d, z30.d, lsl #3]
  sqrdmulh z8.d, z23.d, z25.d
  add x8, x13, x26
  ldr x14, [x28, #336]
  add v26.2d, v22.2d, v12.2d
  ldr q30, [x28, #608]
  str q20, [x28, #640]
  mul z22.d, z10.d, z25.d
  add x23, x15, x12
  add x16, x11, x25
  add x11, x5, x30
  ldr x25, [x28, #352]
  str q6, [x28, #128]
  sqrdmulh z12.d, z18.d, z25.d
  sub x5, x26, x12, lsl #52
  add x30, x24, x10
  sub x26, x4, x9, lsl #52
  ldr x24, [x28, #368]
  shl v20.2d, v13.2d, #12
  mla z15.d, p0/m, z10.d, z16.d
  str x6, [x28, #656]
  add x10, x5, x21, lsl #4
  add x6, x13, x14
  ldr x5, [x28, #736]
  ldr x21, [x28, #752]
  sqrdmlah z8.d, z18.d, z16.d
  ldr x13, [x28, #432]
  add x14, x26, x12, lsl #4
  add x26, x15, x25
  ldr x12, [x28, #672]
  ldr x15, [x28, #720]
  sqrdmlah z12.d, z20.d, z4.d
  add x25, x19, x4
  add x4, x19, x24
  ldr x19, [x28, #384]
  str x10, [x28, #576]
  shl v6.2d, v21.2d, #12
  mul z18.d, z13.d, z11.d
  sub x24, x7, x16, lsl #52
  add x10, x24, x9, lsl #4
  add x24, x17, x9
  str x14, [x28, #528]
  ldr x9, [x28, #256]
  sqrdmulh z20.d, z20.d, z11.d
  add x14, x17, x13
  ldr x17, [x28, #480]
  str x10, [x28, #688]
  ldr x13, [x28, #704]
  sub v25.2d, v25.2d, v11.2d
  sqrdmulh z11.d, z6.d, z11.d
  sub v10.2d, v21.2d, v10.2d
  mla z18.d, p0/m, z21.d, z4.d
  add x10, x7, x19
  ldr x7, [x28, #208]
  ldr x19, [x28, #624]
  str x23, [x28, #304]
  lsl x23, x5, #12
  str x8, [x28, #288]
  mul x8, x5, x21
  sqrdmlah z20.d, z6.d, z4.d
  add v21.2d, v7.2d, v30.2d
  add x17, x16, x17
  str x16, [x28, #416]
  lsl x16, x12, #12
  str x17, [x28, #560]
  smulh x17, x23, x21
  str x30, [x28, #240]
  mul x30, x5, x15
  smulh x23, x23, x15
  str x10, [x28, #320]
  mul x10, x12, x15
  str x5, [x28, #192]
  smulh x5, x16, x15
  madd x30, x12, x21, x30
  smulh x16, x16, x21
  madd x10, x9, x13, x10
  sub x12, x19, x12
  add x23, x23, x16
  lsl x16, x9, #12
  str x12, [x28, #160]
  lsl x12, x19, #12
  str x21, [x28, #400]
  smulh x21, x16, x13
  sqrdmulh z6.d, z23.d, z16.d
  smulh x16, x16, x7
  add x6, x6, x30
  add x5, x5, x21
  mla z22.d, p0/m, z13.d, z4.d
  sub v30.2d, v13.2d, v1.2d
  sub v23.2d, v16.2d, v4.2d
  mul x21, x9, x7
  str x6, [x28, #224]
  mul x6, x19, x7
  mul z13.d, z1.d, z16.d
  add v4.2d, v12.2d, v11.2d
  add v1.2d, v15.2d, v18.2d
  add v16.2d, v8.2d, v20.2d
  str x9, [x28, #816]
  smulh x9, x12, x7
  smulh x12, x12, x13
  add x26, x26, x23
  sub x15, x15, x7
  add x7, x4, x8
  madd x4, x19, x13, x21
  add x19, x10, x8
  add x21, x11, x19
  str q7, [x28, #784]
  shl v7.2d, v30.2d, #12
  add v29.2d, v29.2d, v4.2d
  add v4.2d, v26.2d, v1.2d
  add v26.2d, v21.2d, v16.2d
  add x8, x10, x6
  add x11, x2, x6
  add x19, x20, x9
  add x10, x5, x9
  add x2, x5, x17
  add x6, x14, x17
  add x20, x16, x12
  add x9, x25, x8
  add x5, x24, x10
  add v1.2d, v17.2d, v9.2d
  add x14, x30, x4
  sqrdmlah z26.d, z7.d, z25.d
  ldr x17, [x28, #816]
  ldr x16, [x28, #192]
  sub x12, x17, x16
  ldr x25, [x28, #400]
  sub x8, x25, x13
  add x24, x23, x20
  add v21.2d, v14.2d, v6.2d
  add v16.2d, v12.2d, v6.2d
  shl v17.2d, v10.2d, #12
  ldr x10, [x28, #320]
  add x30, x10, x14
  ldr x17, [x28, #240]
  add x16, x17, x2
  ldr x25, [x28, #288]
  add x13, x25, x4
  lsl x23, x12, #12
  madd x10, x12, x8, x21
  mla z4.d, p0/m, z30.d, z25.d
  ldr x14, [x28, #560]
  add x17, x14, x24
  ldr x2, [x28, #304]
  add x25, x2, x20
  ldr x4, [x28, #160]
  lsl x21, x4, #12
  smulh x14, x23, x8
  madd x24, x12, x15, x30
  sqrdmlah z26.d, z17.d, z23.d
  smulh x2, x23, x15
  madd x20, x4, x15, x9
  smulh x12, x21, x15
  smulh x30, x21, x8
  ldr x23, [x28, #384]
  add x9, x16, x14
  madd x15, x4, x8, x24
  ldr x21, [x28, #480]
  add x16, x17, x2
  sub x14, x7, x6, lsl #52
  ldr x4, [x28, #224]
  sub x8, x4, x26, lsl #52
  mla z4.d, p0/m, z10.d, z23.d
  sub x24, x10, x9, lsl #52
  sub x17, x13, x25, lsl #52
  sub x2, x11, x19, lsl #52
  ldr x7, [x28, #448]
  add v14.2d, v27.2d, v13.2d
  add v12.2d, v22.2d, v13.2d
  add x4, x14, x26, lsl #4
  add x10, x8, x9, lsl #4
  add v6.2d, v22.2d, v9.2d
  ldr q27, [x28, #608]
  add v13.2d, v2.2d, v16.2d
  sqrdmlah z29.d, z17.d, z25.d
  ldr x13, [x28, #688]
  ldr x11, [x28, #512]
  add v22.2d, v0.2d, v15.2d
  add v9.2d, v19.2d, v12.2d
  ldr q2, [x28, #112]
  shl v16.2d, v26.2d, #51
  add x14, x5, x12
  add x26, x16, x30
  add v17.2d, v31.2d, v8.2d
  add v0.2d, v3.2d, v6.2d
  ldr q15, [x28, #592]
  sqrdmlah z13.d, z7.d, z23.d
  ldr x8, [x28, #528]
  shl v19.2d, v21.2d, #51
  add v12.2d, v28.2d, v11.2d
  ldr q31, [x28, #272]
  ldr x9, [x28, #464]
  sub v8.2d, v4.2d, v16.2d
  ldr x5, [x28, #576]
  shl v3.2d, v17.2d, #51
  add v6.2d, v5.2d, v20.2d
  ldr q7, [x28, #800]
  ldr x12, [x28, #496]
  mla z9.d, p0/m, z30.d, z23.d
  sub x16, x23, x21, lsl #52
  sub v28.2d, v14.2d, v19.2d
  shl v11.2d, v12.2d, #51
  ldr q4, [x28, #176]
  mla z0.d, p0/m, z10.d, z25.d
  adr z16.d, [z8.d, z29.d, lsl #3]
  add x30, x24, x26, lsl #4
  sub x23, x15, x26, lsl #52
  add v5.2d, v24.2d, v18.2d
  sub v20.2d, v22.2d, v3.2d
  shl v30.2d, v27.2d, #51
  shl v23.2d, v6.2d, #51
  adr z14.d, [z28.d, z17.d, lsl #3]
  ldr q19, [x28, #128]
  shl v10.2d, v29.2d, #51
  ldr q25, [x28, #80]
  shl v8.2d, v13.2d, #51
  add v24.2d, v16.2d, v2.2d
  ldr q18, [x28, #96]
  sub v22.2d, v1.2d, v11.2d
  ldr q3, [x28, #64]
  movi v27.2d, #0xffffffffffffffff
  sub v28.2d, v15.2d, v30.2d
  sub v17.2d, v5.2d, v23.2d
  ldr q29, [x28, #640]
  ldr q16, [x28, #48]
  adr z2.d, [z20.d, z13.d, lsl #3]
  shl v1.2d, v31.2d, #32
  sub v11.2d, v9.2d, v8.2d
  add v15.2d, v24.2d, v31.2d
  ldr q30, [x28, #768]
  ldr q5, [x28, #32]
  ldr q23, [x28, #784]
  adr z20.d, [z22.d, z23.d, lsl #3]
  shl v13.2d, v7.2d, #32
  ushr v9.2d, v27.2d, #16
  sub v8.2d, v0.2d, v10.2d
  ldr x21, [x28, #656]
  ldr x24, [x22, #56]
  sub v24.2d, v4.2d, v31.2d
  adr z22.d, [z17.d, z12.d, lsl #3]
  adr z23.d, [z11.d, z26.d, lsl #3]
  add v27.2d, v15.2d, v4.2d
  adr z0.d, [z28.d, z21.d, lsl #3]
  ldr q10, [x28, #544]
  ldr q17, [x28, #144]
  add v12.2d, v2.2d, v31.2d
  and v11.16b, v1.16b, v9.16b
  adr z26.d, [z8.d, z6.d, lsl #3]
  ldr q15, [x28, #16]
  ldr q28, [x28, #0]
  and v21.16b, v13.16b, v9.16b
  add v2.2d, v22.2d, v25.2d
  add v1.2d, v23.2d, v7.2d
  ssra v24.2d, v27.2d, #32
  sub x15, x20, x14, lsl #52
  add x26, x17, x19, lsl #4
  ssra v14.2d, v31.2d, #16
  add v8.2d, v20.2d, v3.2d
  add v6.2d, v12.2d, v11.2d
  add v13.2d, v26.2d, v18.2d
  ldr x20, [x28, #416]
  add x17, x2, x20, lsl #4
  ldr x19, [x22, #48]
  ldr x2, [x22, #40]
  add v22.2d, v19.2d, v16.2d
  add v25.2d, v2.2d, v4.2d
  add v23.2d, v1.2d, v21.2d
  add x20, x4, x7, asr #16
  add x4, x10, x7
  add v31.2d, v29.2d, v5.2d
  add v20.2d, v8.2d, v30.2d
  ssra v6.2d, v7.2d, #16
  add v3.2d, v13.2d, v7.2d
  add x10, x30, x11
  add x30, x16, x6, lsl #4
  sub v12.2d, v30.2d, v7.2d
  sub v11.2d, v0.2d, v4.2d
  add v26.2d, v25.2d, v0.2d
  ssra v23.2d, v24.2d, #16
  add x16, x23, x14, lsl #4
  ldr x6, [x22, #32]
  sub v18.2d, v14.2d, v30.2d
  add v19.2d, v20.2d, v14.2d
  add v16.2d, v22.2d, v0.2d
  add v2.2d, v3.2d, v30.2d
  ldr x23, [x22, #24]
  add x14, x15, x25, lsl #4
  add v1.2d, v10.2d, v15.2d
  add v21.2d, v17.2d, v28.2d
  add v29.2d, v31.2d, v14.2d
  ssra v11.2d, v26.2d, #32
  add x15, x16, x24
  add x25, x26, x2
  add v5.2d, v16.2d, v6.2d
  sub v8.2d, v6.2d, v0.2d
  ssra v12.2d, v2.2d, #32
  ssra v18.2d, v19.2d, #32
  ldr x16, [x22, #16]
  ldr x24, [x22, #8]
  add v13.2d, v1.2d, v6.2d
  neg v7.2d, v6.2d
  add v4.2d, v29.2d, v23.2d
  sub v25.2d, v23.2d, v14.2d
  ldr x26, [x22, #0]
  add x2, x14, x19
  ubfiz x22, x7, #32, #16
  add x14, x4, x22
  add x19, x14, x11, asr #16
  ssra v8.2d, v5.2d, #32
  ubfiz x4, x11, #32, #16
  add x22, x10, x4
  add x14, x17, x6
  add x10, x13, x23
  ssra v7.2d, v13.2d, #32
  ssra v25.2d, v4.2d, #32
  add x4, x15, x7
  add x17, x4, x9
  sub x6, x9, x7
  add x13, x2, x11
  trn1 v20.4s, v26.4s, v11.4s
  trn1 v22.4s, v2.4s, v12.4s
  add x23, x8, x16
  add x15, x5, x24
  add x4, x21, x26
  trn1 v3.4s, v19.4s, v18.4s
  add v30.2d, v21.2d, v23.2d
  neg v10.2d, v23.2d
  add x7, x6, x17, asr #32
  and x2, x17, #0xffffffff
  trn1 v15.4s, v27.4s, v24.4s
  and v17.16b, v20.16b, v9.16b
  trn1 v28.4s, v5.4s, v8.4s
  and v31.16b, v22.16b, v9.16b
  sub x8, x12, x11
  add x16, x13, x12
  and v16.16b, v3.16b, v9.16b
  trn1 v0.4s, v13.4s, v7.4s
  ssra v10.2d, v30.2d, #32
  trn1 v1.4s, v4.4s, v25.4s
  add x5, x25, x9
  add x24, x5, x30
  sub x21, x30, x9
  and v6.16b, v15.16b, v9.16b
  ssra v31.2d, v11.2d, #16
  and v29.16b, v28.16b, v9.16b
  add x26, x14, x12
  add x6, x8, x16, asr #32
  ssra v17.2d, v18.2d, #16
  and v14.16b, v0.16b, v9.16b
  ssra v16.2d, v8.2d, #16
  and v26.16b, v1.16b, v9.16b
  and x17, x16, #0xffffffff
  add x11, x21, x24, asr #32
  and x13, x24, #0xffffffff
  add x25, x26, x20
  ssra v6.2d, v12.2d, #16
  ssra v29.2d, v25.2d, #16
  sub x5, x20, x12
  ubfiz x9, x7, #32, #16
  add x14, x22, x7, asr #16
  trn1 v2.4s, v30.4s, v10.4s
  ssra v14.2d, v10.2d, #16
  ssra v26.2d, v7.2d, #16
  add x8, x5, x25, asr #32
  and x16, x25, #0xffffffff
  add x21, x10, x30
  sub x24, x19, x30
  orr x26, x2, x9
  add x12, x21, x19
  add x22, x23, x20
  add x7, x15, x19
  ubfiz x5, x6, #32, #16
  add x25, x24, x12, asr #32
  neg x10, x19
  and v19.16b, v2.16b, v9.16b
  add x30, x22, x14
  add x2, x10, x7, asr #32
  sub x9, x14, x20
  add x21, x9, x30, asr #32
  add x23, x4, x14
  ldr x15, [x28, #2560]
  neg x24, x14
  ldr x19, [x28, #2592]
  zip1 v21.2d, v16.2d, v17.2d
  zip1 v23.2d, v31.2d, v6.2d
  zip1 v27.2d, v19.2d, v14.2d
  zip1 v24.2d, v26.2d, v29.2d
  add x22, x24, x23, asr #32
  ldr x10, [x28, #2624]
  zip2 v20.2d, v16.2d, v17.2d
  zip2 v5.2d, v31.2d, v6.2d
  zip2 v22.2d, v19.2d, v14.2d
  zip2 v3.2d, v26.2d, v29.2d
  add x20, x26, x6, asr #16
  and x9, x12, #0xffffffff
  and x4, x7, #0xffffffff
  ubfiz x14, x2, #32, #16
  stp q27, q24, [x15, #0]
  stp q21, q23, [x15, #32]
  and x24, x30, #0xffffffff
  ubfiz x26, x25, #32, #16
  orr x6, x4, x14
  ubfiz x12, x21, #32, #16
  stp q22, q3, [x19, #0]
  stp q20, q5, [x19, #32]
  ubfiz x7, x11, #32, #16
  orr x15, x17, x5
  ubfiz x30, x8, #32, #16
  orr x4, x9, x26
  orr x14, x24, x12
  add x19, x6, x22, asr #16
  orr x17, x13, x7
  orr x5, x16, x30
  and x9, x23, #0xffffffff
  add x26, x4, x21, asr #16
  ubfiz x24, x22, #32, #16
  add x12, x14, x2, asr #16
  add x6, x15, x11, asr #16
  add x13, x17, x8, asr #16
  add x7, x5, x25, asr #16
  orr x16, x9, x24
  str x16, [x10, #0]
  str x19, [x10, #8]
  str x12, [x10, #16]
  str x26, [x10, #24]
  str x7, [x10, #32]
  str x13, [x10, #40]
  str x6, [x10, #48]
  str x20, [x10, #56]
  b Lm_times384s_row
Lm_times384s_done:
  mov x30, x29
  ret
FASTP_RODATA times_sve
  .p2align 4, 0x0
Lm_times384s_pool:
  .byte 11, 12, 10, 11, 9, 10, 9, 10, 8, 9, 7, 8, 6, 7, 6, 7
  .byte 5, 6, 4, 5, 3, 4, 3, 4, 2, 3, 1, 2, 0, 1, 0, 1
  .byte 254, 0, 252, 0, 250, 0, 0, 0, 254, 0, 252, 0, 250, 0, 0, 0
  .quad 0xecec196accc52973
  .quad 0x581a0db248b0a77a
  .quad 0xc7634d81f4372ddf
  .quad 0xffffffffffffffff
  .quad 0xffffffffffffffff
  .quad 0xffffffffffffffff
Lm_times384s_list0:
  .quad 0x419447e16c1
  .quad 0xca0243024302470, 0xca00b6023f024b0, 0xca00b6023f024b0
  .quad 0x419449616c1
  .quad 0x41944961841
  .quad 0xca02470247024f0, 0xca00b6023b02530, 0xca00c2024b02570
  .quad 0x61944761541
  .quad 0xffa19449e15c1
  .quad 0xae00aa023b02470, 0xae00aa023b02470, 0xae00aa023b02470
  .quad 0xca02470247024b0, 0xca02470247024b0, 0xca02470247024b0
  .quad 0xffd0014a649649e3
  .quad 0xffa0024a649616c1
  .quad 0x41944ae1741
  .quad 0x819449e1841
  .quad 0xca024f024f025b0, 0xba00b60247025f0, 0xca00c2023f02630
  .quad 0xff40044a64961541
  .quad 0x41944b616c1
  .quad 0xca00aa025b02470, 0xca00b60253024f0, 0xca0243026302670
  .quad 0xffefff49e48e15c1
  .quad 0x419448e16c1
  .quad 0xae025f025f024b0, 0xca00b6025702530, 0xca00b6025702530
  .quad 0xfff1944be14c1
  .quad 0xffe00249649e1541
  .quad 0xfff1944a615c1
  .quad 0xfff00149649e1641
  .quad 0x200249e48e16c1
  .quad 0xffe00149616c16c1
  .quad 0xae00aa00a6025b0, 0xca00b600b202630, 0xca00b600b202630
  .quad 0x21944b61541
  .quad 0x26300aa025f02570, 0xca025b025b02470, 0xca025b025b02470
  .quad 0x419448e16c1
  .quad 0x419448e1841
  .quad 0xca02570257025f0, 0xca00b6024b02630, 0xca00c20247026b0
  .quad 0xffd0014c64be4963
  .quad 0x10014be4ae48e1
  .quad 0xffd0014c648e48e3
  .quad 0xca024b024b026f0, 0xca024b024b026f0, 0xca024b024b026f0
  .quad 0x2fff4d64be15c1
  .quad 0xfff0014de15c15c1
  .quad 0xae02470247024b0, 0xae02470247024b0, 0xae02470247024b0
  .quad 0x41944961841
  .quad 0xca024b024b02470, 0xca024b024b02730, 0xca00c2025b02770
  .quad 0x10014964ae14c1
  .quad 0x2fff4de4be15c1
  .quad 0xfff00148e15c15c1
  .quad 0xff80044c64be16c1
  .quad 0x41944e61841
  .quad 0xae00a600a6025b0, 0xca00b60273027b0, 0xca00c20273027f0
  .quad 0x41944e61841
  .quad 0xca025b025b02570, 0xca02770277026f0, 0xca00c2026302470
  .quad 0xffd0014f64ae4be3
  .quad 0x10014ae4b64c61
  .quad 0xffd0014f64c64c63
  .quad 0xca025f025f02830, 0xca026f024f02870, 0xca0273024b028b0
  .quad 0x2fff4fe4ae15c1
  .quad 0xfff00150615c15c1
  .quad 0xfff00150e4f61641
  .quad 0xffe0014f64ae16c1
  .quad 0xfff00150e16c16c1
  .quad 0xae02630263025f0, 0xca00b600b2024f0, 0xca026f0277024b0
  .quad 0xffc0024f64ae1841
  .quad 0xffe00148e1841841
  .quad 0xca025f025f02730, 0xca025f025f02630, 0xca00c2024f026f0
  .quad 0x10014be4b614c1
  .quad 0x2fff5064ae15c1
  .quad 0xfff0014e615c15c1
  .quad 0xff80044f64ae16c1
  .quad 0x41944c61841
  .quad 0xae00a600a6028f0, 0xca00b6026302930, 0xca00c2026302970
  .quad 0x1019451616c1
  .quad 0xca028f028f025b0, 0xca00b6026b02830, 0xca024b025302730
  .quad 0xffd0015264b64c63
  .quad 0x10014b651e4d61
  .quad 0xffd0015264d64d63
  .quad 0xca02630263028b0, 0xca026f026f02530, 0xca02770267024b0
  .quad 0x2fff52e4b615c1
  .quad 0xfff00151615c15c1
  .quad 0xae026b026b02630, 0xca0253026f02670, 0xca0253026f02670
  .quad 0x41944c61541
  .quad 0xca00aa025f02770, 0xca02630263026b0, 0xca0263026302970
  .quad 0xffe0014f64ae16c1
  .quad 0xfff00148e16c16c1
  .quad 0x10014c651e17c1
  .quad 0x2fff5164b618c1
  .quad 0xfff0014d618c18c1
  .quad 0xca026f0277029b0, 0xca00b60277029f0, 0xc600be00be02a30
  .quad 0xffe0014f64ae16c1
  .quad 0xfff00150e16c16c1
  .quad 0xfff00150e4f61841
  .quad 0xca029b029b026f0, 0xca00b6029f028f0, 0xca00c2029f02630
  .quad 0xff80045264b61841
  .quad 0xca024f0277028b0, 0xca02a302a3026b0, 0xca00c20297029f0
  .quad 0xffd00153e4d64ee3
  .quad 0x10014d654649e1
  .quad 0xffd00153e49e49e3
  .quad 0xffe0014f64ae1841
  .quad 0xca026f0287025b0, 0xca026f024702930, 0xca00c2026f02a30
  .quad 0xfffffe4e64fe16c1
  .quad 0x1ffe4e64fe1841
  .quad 0xca026f027b02870, 0xca00b6028f02470, 0xca00c2028f02570
  .quad 0xfff0014e64be1541
  .quad 0xfff0015064be16c1
  .quad 0x10015064be1841
  .quad 0xca00aa0263027b0, 0xca00b6028b028f0, 0xca00c2028b027f0
  .quad 0xffe00153e4d616c1
  .quad 0xffffff50e4b618c1
  .quad 0xca0253029f028b0, 0xca00b6025302a70, 0xc60247024702ab0
  .quad 0xffffff50e4b615c1
  .quad 0xffffff5464b61741
  .quad 0x10014e64be1841
  .quad 0xae0257025702530, 0xba027b027b029f0, 0xca00c2026302af0
  .quad 0xffffff54652615c1
  .quad 0xffffff5465261741
  .quad 0xffffff5464b618c1
  .quad 0xae028f028f02870, 0xba027f027f02630, 0xc602af02af025f0
  .quad 0xfff00152651614c1
  .quad 0xfff0014a65161541
  .quad 0xfff0014b654e1641
  .quad 0xfff00152654e16c1
  .quad 0xfff00155654e17c1
  .quad 0xfff0014c654e1841
  .quad 0xca00aa00a602a30, 0xca00b600b202b30, 0xca00c200be02b70
  .quad 0xfff00153e54e14c1
  .quad 0xfff00150e54e1541
  .quad 0xfff0014b65161641
  .quad 0xfff00155651617c1
  .quad 0xca00aa00a602bb0, 0xca02a300b202bf0, 0xca02b300be02c30
  .quad 0xfff0014a654e14c1
  .quad 0xfff0014be54e1641
  .quad 0xca02b700a602c70, 0xca02bb00b202cb0, 0xca02c302bf02cf0
  .quad 0x419452e16c1
  .quad 0xca02cb02c702d30, 0xca00b6029702d70, 0xca0277027702db0
  .quad 0xca026f029b02970, 0xca02c302d302770, 0xca02bf02d302df0
  .quad 0x2fff5ae4d618c1
  .quad 0xfff0015b618c18c1
  .quad 0xca02cb02cf026f0, 0xca02c702cf02c30, 0xc6024f024f02bf0
  .quad 0xca0297027302cb0, 0xca0297028302c70, 0xca02d302cf024f0
  .quad 0xfff0014b65161541
  .quad 0xfff00155651616c1
  .quad 0xfff0014a654e1841
  .quad 0xca00aa0277026b0, 0xca00b602df02db0, 0xca00c2026f02730
  .quad 0xfff0014be54e1541
  .quad 0xfff1945ae1641
  .quad 0x21944ce16c1
  .quad 0xca00aa02c302830, 0xca00b600b202970, 0xca026702bf02cf0
  .quad 0xffe0025564b61541
  .quad 0xfff19459615c1
  .quad 0xffe0024a64b616c1
  .quad 0xffe00253e4b61841
  .quad 0xfff19459618c1
  .quad 0xae00aa024702d30, 0x2cb00b6025702d70, 0xc600c2027b02bf0
  .quad 0xffe0024be4b61541
  .quad 0xffe00250e52616c1
  .quad 0xfff19458e1741
  .quad 0xffe0024c65261841
  .quad 0x2cb00aa02af02670, 0xba00b6028f02470, 0x2c700c2027f02570
  .quad 0xfff0014a651616c1
  .quad 0xfff0015265161841
  .quad 0xca02a30277027b0, 0xca00b6026b02af0, 0xca00c2026b028f0
  .quad 0xfff00152654e16c1
  .quad 0xfff0014b654e1841
  .quad 0xca02b302df027f0, 0xca00b602db02770, 0xca00c202db02a30
  .quad 0xfff0014c654e16c1
  .quad 0xfff00155654e1841
  .quad 0xca02b7026f026b0, 0xca00b6027302df0, 0xca00c2027302b30
  .quad 0xfff00150e54e16c1
  .quad 0xfff00153e54e1841
  .quad 0xca02bb02c302db0, 0xca00b60283026f0, 0xca00c2028302b70
  .quad 0x419449e1541
  .quad 0xfff00159652e16c1
  .quad 0x100159652e1841
  .quad 0xca00aa024f02730, 0xca00b6027b02c30, 0xca00c2027b02bb0
  .quad 0x21944e61541
  .quad 0xca00aa024f02830, 0xca0273025b013f0, 0xca0273029301470
  .quad 0xca02730253014f0, 0xca027302ab01570, 0xca02730263015f0
  .quad 0xca0273025f01670, 0xca0273029f016f0, 0xca0273028701770
  .quad 0xfff00158e52e1841
  .quad 0xca0273028b027b0, 0xca027302a7025b0, 0xca00c202af02930
  .quad 0x100158e52e1541
  .quad 0xfff0015ae52e16c1
  .quad 0x10015ae52e1841
  .quad 0xca00aa02af02530, 0xca00b6028f02ab0, 0xca00c2028f02630
  .quad 0xfff0015a652e1541
  .quad 0x10015a652e16c1
  .quad 0xfff00159659e1841
  .quad 0xca00aa027f025f0, 0xca00b6027f029f0, 0xca00c2027702870
  .quad 0x100159659e1541
  .quad 0xfff00158e59e16c1
  .quad 0x100158e59e1841
  .quad 0xca00aa0277028b0, 0xca00b602a302a70, 0xca00c202a302730
  .quad 0xfff0015ae59e1541
  .quad 0x10015ae59e16c1
  .quad 0xfff0015a659e1841
  .quad 0xca00aa026b02af0, 0xca00b6026b028f0, 0xca00c202df027f0
  .quad 0x10015a659e1541
  .quad 0xfff0014ae59e16c1
  .quad 0x10014ae59e1841
  .quad 0xca00aa02df02970, 0xca00b602b302770, 0xca00c202b302a30
  .quad 0xfff0014ce59e1541
  .quad 0x10014ce59e16c1
  .quad 0xfff00157e59e1841
  .quad 0xca00aa02db026b0, 0xca00b602db02df0, 0xca00c2026f02b30
  .quad 0x100157e59e1541
  .quad 0xfff00148e59e16c1
  .quad 0x100148e59e1841
  .quad 0xca00aa026f02db0, 0xca00b602b702e30, 0xca00c202b702e70
  .quad 0xca029b024b026f0, 0xca028302cb013b0, 0xca028302c701430
  .quad 0xca028302d7014b0, 0xca028302d301530, 0xca02830257015b0
  .quad 0xca0283026701630, 0xca028302bf016b0, 0xca0283024701730
  .quad 0xffffff4f627e15c1
  .quad 0xffffff4f627e1741
  .quad 0xffffff4f628e18c1
  .quad 0xae02c302c3019f0, 0xba02bb02bb01970, 0xc60293029301a70
  .quad 0xffffff4f628e15c1
  .quad 0xffffff4f629e1741
  .quad 0xffffff4f629e18c1
  .quad 0xae02530253018f0, 0xba02ab02ab01af0, 0xc60263026301870
  .quad 0xffffff4f62ae15c1
  .quad 0xffffff4f62ae1741
  .quad 0xffffff4b627e18c1
  .quad 0xae025f025f01b70, 0xba029f029f017f0, 0xc60287028701ff0
  .quad 0xffffff4b627e15c1
  .quad 0xffffff4b628e1741
  .quad 0xffffff4b628e18c1
  .quad 0xae028b028b01f70, 0xba02a702a702070, 0xc60273027301ef0
  .quad 0xffffff4b629e15c1
  .quad 0xffffff4b629e1741
  .quad 0xffffff4b62ae18c1
  .quad 0xae02af02af020f0, 0xba028f028f01e70, 0xc6027f027f02170
  .quad 0xffffff4b62ae15c1
  .quad 0xffffff4b62be1741
  .quad 0xffffff4b62be18c1
  .quad 0xae0297029701df0, 0xba02770277021f0, 0xc602a302a301d70
  .quad 0xffffff4b62ce15c1
  .quad 0xffffff4b62ce1741
  .quad 0xffffff4b62de18c1
  .quad 0xae026b026b02270, 0xba02df02df01cf0, 0xc602b302b3022f0
  .quad 0xffffff4b62de15c1
  .quad 0xffffff4b62ee1741
  .quad 0xffffff4b62ee18c1
  .quad 0xae02db02db01c70, 0xba02e302e302370, 0xc602e702e701bf0
  .quad 0xffe00233e27e1541
  .quad 0xfff19427615c1
  .quad 0xffe00232e27e16c1
  .quad 0xffe00234e28e1841
  .quad 0xfff19428618c1
  .quad 0xae00aa02c3019b0, 0x13b00b602bb01930, 0xc600c2029301a30
  .quad 0xffe00231e28e1541
  .quad 0xffe00235e29e16c1
  .quad 0xfff1942961741
  .quad 0xffe00230e29e1841
  .quad 0x14300aa0253018b0, 0xba00b602ab01ab0, 0x14b00c2026301830
  .quad 0xffe00236e2ae1541
  .quad 0xfff1942a615c1
  .quad 0xffe0022fe2ae16c1
  .quad 0xffe0023fe27e1841
  .quad 0xfff19427618c1
  .quad 0xae00aa025f01b30, 0x15300b6029f017b0, 0xc600c2028701fb0
  .quad 0xffe0023ee27e1541
  .quad 0xffe00240e28e16c1
  .quad 0xfff1942861741
  .quad 0xffe0023de28e1841
  .quad 0x13b00aa028b01f30, 0xba00b602a702030, 0x14300c2027301eb0
  .quad 0xffe00241e29e1541
  .quad 0xfff19429615c1
  .quad 0xffe0023ce29e16c1
  .quad 0xffe00242e2ae1841
  .quad 0xfff1942a618c1
  .quad 0xae00aa02af020b0, 0x14b00b6028f01e30, 0xc600c2027f02130
  .quad 0xffe0023be2ae1541
  .quad 0xffe00243e2be16c1
  .quad 0xfff1942b61741
  .quad 0xffe0023ae2be1841
  .quad 0x15300aa029701db0, 0xba00b60277021b0, 0x15b00c202a301d30
  .quad 0xffe00244e2ce1541
  .quad 0xfff1942c615c1
  .quad 0xffe00239e2ce16c1
  .quad 0xffe00245e2de1841
  .quad 0xfff1942d618c1
  .quad 0xae00aa026b02230, 0x16300b602df01cb0, 0xc600c202b3022b0
  .quad 0xffe00238e2de1541
  .quad 0xffe00246e2ee16c1
  .quad 0xfff1942e61741
  .quad 0xffe00237e2ee1841
  .quad 0x16b00aa02db01c30, 0xba00b602e302330, 0x17300c202e701bb0
  .quad 0x219449e1541
  .quad 0xca00aa026f00ce0, 0xca00aa026f00ce0, 0xca00aa026f00ce0
  .quad 0
Lm_times384s_list1:
  .quad 0x91941a41641
  .quad 0x31941a417c1
  .quad 0xfff19427e1841
  .quad 0xca00ce00ce01530, 0xca013b00b201470, 0xca00c200be01430
  .quad 0x1e61941a41641
  .quad 0x31941a417c1
  .quad 0x11941a41841
  .quad 0xca013b014701570, 0xca015300b2015b0, 0xca00c200be014f0
  .quad 0xfff1942a614c1
  .quad 0x61942ae15c1
  .quad 0xae015b00a6014b0, 0xae015b00a6014b0, 0xae015b00a6014b0
  .quad 0
Lm_times384s_list2:
  .quad 0xc1941a414c1
  .quad 0x619419c1841
  .quad 0xca013b00a6014b0, 0xca013f0157014f0, 0xca00c2014301530
  .quad 0
