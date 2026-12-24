#include "fastp_asm_a64.h"
/* Written by gen.py; do not edit. */
FASTP_TEXT times_384
Lm_fastp384_core_mul_a64_v2:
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
  sub sp, sp, #3, lsl #12
  sub sp, sp, #1472
  str x0, [sp, #640]
  str x1, [sp, #648]
  mov x0, x2
  add x1, sp, #1, lsl #12
  add x1, x1, #3520
  ldr q0, [x0, #0]
  str q0, [x1, #0]
  ldr q0, [x0, #16]
  str q0, [x1, #16]
  ldr q0, [x0, #32]
  str q0, [x1, #32]
  ldr q0, [x0, #48]
  str q0, [x1, #48]
  ldr q0, [x0, #64]
  str q0, [x1, #64]
  ldr q0, [x0, #80]
  str q0, [x1, #80]
  ldr q0, [x0, #96]
  str q0, [x1, #96]
  ldr q0, [x0, #112]
  str q0, [x1, #112]
  ldr q0, [x0, #128]
  str q0, [x1, #128]
Lm_times384_first:
  str x0, [sp, #576]
  add x0, sp, #288
  ldr x1, [sp, #576]
  add x1, x1, #96
  bl Lm_times384_square
  add x0, sp, #0
  ldr x1, [sp, #576]
  ldp q0, q1, [x1]
  ldr q2, [x1, #32]
  stp q0, q1, [x0]
  str q2, [x0, #32]
  add x0, sp, #48
  ldr x1, [sp, #576]
  add x1, x1, #48
  ldr x2, [sp, #576]
  add x2, x2, #48
  bl Lm_times384_plus
  add x0, sp, #336
  ldr x1, [sp, #576]
  add x2, sp, #288
  bl Lm_times384_sub
  add x0, sp, #288
  ldr x1, [sp, #576]
  add x2, sp, #288
  bl Lm_times384_plus
  add x0, sp, #288
  add x1, sp, #336
  add x2, sp, #288
  bl Lm_times384_mul
  add x0, sp, #336
  add x1, sp, #288
  add x2, sp, #288
  bl Lm_times384_plus
  add x0, sp, #144
  add x1, sp, #336
  add x2, sp, #288
  bl Lm_times384_plus
  ldr x0, [sp, #576]
Lm_times384_first_end:
  mov x9, #1
  stp x9, xzr, [sp, #96]
  stp xzr, xzr, [sp, #112]
  stp xzr, xzr, [sp, #128]
  add x0, sp, #1472
  add x1, sp, #2, lsl #12
  add x1, x1, #2352
  bl Lm_times384_keep
  add x0, sp, #1472
Lm_times384_triple:
  str x0, [sp, #576]
  add x0, sp, #288
  add x1, sp, #0
  ldr x2, [sp, #576]
  bl Lm_times384_sub
  add x0, sp, #336
  add x1, sp, #48
  ldr x2, [sp, #576]
  add x2, x2, #48
  bl Lm_times384_plus
  add x0, sp, #384
  add x1, sp, #288
  bl Lm_times384_square
  add x0, sp, #432
  add x1, sp, #336
  bl Lm_times384_half
  add x0, sp, #1168
  add x1, sp, #96
  add x2, sp, #288
  bl Lm_times384_mul
  add x0, sp, #288
  add x1, sp, #288
  add x2, sp, #384
  bl Lm_times384_mul
  ldr x0, [sp, #576]
  ldr x1, [sp, #576]
  add x2, sp, #384
  bl Lm_times384_mul
  ldr x0, [sp, #576]
  add x0, x0, #48
  ldr x1, [sp, #576]
  add x1, x1, #48
  add x2, sp, #288
  bl Lm_times384_mul
  add x0, sp, #384
  add x1, sp, #432
  bl Lm_times384_square
  add x0, sp, #384
  add x1, sp, #384
  add x2, sp, #288
  bl Lm_times384_sub
  add x0, sp, #384
  add x1, sp, #384
  ldr x2, [sp, #576]
  bl Lm_times384_sub
  add x0, sp, #0
  add x1, sp, #384
  ldr x2, [sp, #576]
  bl Lm_times384_sub
  add x0, sp, #384
  add x1, sp, #0
  ldr x2, [sp, #576]
  bl Lm_times384_sub
  add x0, sp, #336
  add x1, sp, #336
  add x2, sp, #384
  bl Lm_times384_mul
  add x0, sp, #48
  add x1, sp, #336
  ldr x2, [sp, #576]
  add x2, x2, #48
  bl Lm_times384_sub
  add x0, sp, #288
  add x1, sp, #384
  add x2, sp, #288
  bl Lm_times384_sub
  add x0, sp, #288
  add x1, sp, #384
  add x2, sp, #288
  bl Lm_times384_mul
  add x0, sp, #432
  add x1, sp, #432
  add x2, sp, #48
  bl Lm_times384_mul
  add x0, sp, #144
  add x1, sp, #288
  add x2, sp, #432
  bl Lm_times384_plus
  ldr x0, [sp, #576]
Lm_times384_triple_end:
  mov x9, #1
  stp x9, xzr, [sp, #96]
  stp xzr, xzr, [sp, #112]
  stp xzr, xzr, [sp, #128]
  add x0, sp, #1, lsl #12
  add x0, x0, #3664
  add x1, sp, #2, lsl #12
  add x1, x1, #48
  mov x27, #4
Lm_times384_keep4:
  bl Lm_times384_keep
  add x0, x0, #96
  add x1, x1, #48
  sub x27, x27, #1
  cbnz x27, Lm_times384_keep4
  add x0, sp, #0
  add x1, sp, #1, lsl #12
  add x1, x1, #4048
  ldr q0, [x0, #0]
  str q0, [x1, #0]
  ldr q0, [x0, #16]
  str q0, [x1, #16]
  ldr q0, [x0, #32]
  str q0, [x1, #32]
  ldr q0, [x0, #48]
  str q0, [x1, #48]
  ldr q0, [x0, #64]
  str q0, [x1, #64]
  ldr q0, [x0, #80]
  str q0, [x1, #80]
  add x0, sp, #1, lsl #12
  add x0, x0, #3856
  add x1, sp, #2, lsl #12
  add x1, x1, #192
  bl Lm_times384_rescale
  add x0, sp, #2, lsl #12
  add x0, x0, #144
  add x1, sp, #2, lsl #12
  add x1, x1, #144
  add x2, sp, #2, lsl #12
  add x2, x2, #192
  bl Lm_times384_mul
  add x0, sp, #1, lsl #12
  add x0, x0, #3760
  add x1, sp, #2, lsl #12
  add x1, x1, #144
  bl Lm_times384_rescale
  add x0, sp, #2, lsl #12
  add x0, x0, #96
  add x1, sp, #2, lsl #12
  add x1, x1, #96
  add x2, sp, #2, lsl #12
  add x2, x2, #144
  bl Lm_times384_mul
  add x0, sp, #1, lsl #12
  add x0, x0, #3664
  add x1, sp, #2, lsl #12
  add x1, x1, #96
  bl Lm_times384_rescale
  add x0, sp, #2, lsl #12
  add x0, x0, #48
  add x1, sp, #2, lsl #12
  add x1, x1, #48
  add x2, sp, #2, lsl #12
  add x2, x2, #96
  bl Lm_times384_mul
  add x0, sp, #1472
  add x1, sp, #96
  bl Lm_times384_rescale
  add x0, sp, #1168
  add x1, sp, #1168
  add x2, sp, #96
  bl Lm_times384_mul
  add x0, sp, #1, lsl #12
  add x0, x0, #3664
  add x1, sp, #1568
  ldr q0, [x0, #0]
  str q0, [x1, #0]
  ldr q0, [x0, #16]
  str q0, [x1, #16]
  ldr q0, [x0, #32]
  str q0, [x1, #32]
  ldr q0, [x0, #48]
  str q0, [x1, #48]
  ldr q0, [x0, #64]
  str q0, [x1, #64]
  ldr q0, [x0, #80]
  str q0, [x1, #80]
  add x0, sp, #2, lsl #12
  add x0, x0, #240
  add x1, sp, #1, lsl #12
  add x1, x1, #3760
  add x2, sp, #1472
  bl Lm_times384_sub
  add x0, sp, #2, lsl #12
  add x0, x0, #288
  add x1, sp, #1, lsl #12
  add x1, x1, #3856
  add x2, sp, #1472
  mov x27, #2
Lm_times384_sub2:
  bl Lm_times384_sub
  add x0, x0, #48
  add x2, x2, #96
  sub x27, x27, #1
  cbnz x27, Lm_times384_sub2
  add x0, sp, #2, lsl #12
  add x0, x0, #240
  add x1, sp, #2, lsl #12
  add x1, x1, #816
  ldr q0, [x0, #0]
  str q0, [x1, #0]
  ldr q0, [x0, #16]
  str q0, [x1, #16]
  ldr q0, [x0, #32]
  str q0, [x1, #32]
  add x0, sp, #2, lsl #12
  add x0, x0, #336
  add x1, sp, #2, lsl #12
  add x1, x1, #1488
  ldr q0, [x0, #0]
  str q0, [x1, #0]
  ldr q0, [x0, #16]
  str q0, [x1, #16]
  ldr q0, [x0, #32]
  str q0, [x1, #32]
  add x0, sp, #2, lsl #12
  add x0, x0, #864
  add x1, sp, #2, lsl #12
  add x1, x1, #816
  add x2, sp, #2, lsl #12
  add x2, x2, #288
  add x3, sp, #2, lsl #12
  add x3, x3, #1440
  add x4, sp, #2, lsl #12
  add x4, x4, #1488
  add x5, sp, #2, lsl #12
  add x5, x5, #288
  bl Lm_times384_pair
  add x0, sp, #2, lsl #12
  add x0, x0, #240
  add x1, sp, #2, lsl #12
  add x1, x1, #1440
  bl Lm_times384_powers
  add x0, sp, #2, lsl #12
  add x0, x0, #1440
  add x1, sp, #2, lsl #12
  add x1, x1, #240
  ldr q0, [x0, #0]
  str q0, [x1, #0]
  ldr q0, [x0, #16]
  str q0, [x1, #16]
  ldr q0, [x0, #32]
  str q0, [x1, #32]
  add x0, sp, #2, lsl #12
  add x0, x0, #864
  add x1, sp, #2, lsl #12
  add x1, x1, #336
  ldr q0, [x0, #0]
  str q0, [x1, #0]
  ldr q0, [x0, #16]
  str q0, [x1, #16]
  ldr q0, [x0, #32]
  str q0, [x1, #32]
  add x0, sp, #2, lsl #12
  add x0, x0, #288
  add x1, sp, #2, lsl #12
  add x1, x1, #816
  add x2, sp, #2, lsl #12
  add x2, x2, #1488
  bl Lm_times384_mul
  add x0, sp, #1472
  add x1, sp, #2, lsl #12
  add x1, x1, #1968
  mov x27, #2
Lm_times384_scale2:
  bl Lm_times384_scale
  add x0, x0, #96
  add x1, x1, #48
  sub x27, x27, #1
  cbnz x27, Lm_times384_scale2
  add x0, sp, #1, lsl #12
  add x0, x0, #3952
  add x1, sp, #2, lsl #12
  add x1, x1, #2352
  bl Lm_times384_scale
  add x0, sp, #1, lsl #12
  add x0, x0, #4048
  add x1, sp, #2, lsl #12
  add x1, x1, #2352
  bl Lm_times384_scale
  add x0, sp, #1, lsl #12
  add x0, x0, #3760
Lm_times384_centre1:
  str x0, [sp, #576]
  add x0, sp, #288
  ldr x1, [sp, #576]
  add x2, sp, #1216
  bl Lm_times384_mul
  add x0, sp, #1312
  add x1, sp, #288
  bl Lm_times384_minus
  add x0, sp, #1360
  ldr x1, [sp, #576]
  add x1, x1, #48
  bl Lm_times384_minus
  ldr x0, [sp, #576]
Lm_times384_centre1_end:
  add x0, sp, #1760
  add x1, sp, #1664
  add x2, sp, #1472
  add x3, sp, #2, lsl #12
  add x3, x3, #240
  add x4, sp, #2, lsl #12
  add x4, x4, #1968
  bl Lm_times384_both
  add x0, sp, #1, lsl #12
  add x0, x0, #3856
Lm_times384_centre2:
  str x0, [sp, #576]
  add x0, sp, #288
  ldr x1, [sp, #576]
  add x2, sp, #1216
  bl Lm_times384_mul
  add x0, sp, #1312
  add x1, sp, #288
  bl Lm_times384_minus
  add x0, sp, #1360
  ldr x1, [sp, #576]
  add x1, x1, #48
  ldp q0, q1, [x1]
  ldr q2, [x1, #32]
  stp q0, q1, [x0]
  str q2, [x0, #32]
  ldr x0, [sp, #576]
Lm_times384_centre2_end:
  add x0, sp, #2048
  add x1, sp, #1952
  add x2, sp, #1472
  add x3, sp, #2, lsl #12
  add x3, x3, #288
  add x4, sp, #2, lsl #12
  add x4, x4, #1968
  mov x27, #2
Lm_times384_both2:
  bl Lm_times384_both
  add x0, x0, #96
  sub x1, x1, #96
  add x2, x2, #96
  add x3, x3, #48
  add x4, x4, #48
  sub x27, x27, #1
  cbnz x27, Lm_times384_both2
  add x0, sp, #2, lsl #12
  add x0, x0, #240
  add x1, sp, #1, lsl #12
  add x1, x1, #3952
  add x2, sp, #1472
  mov x27, #4
Lm_times384_sub4:
  bl Lm_times384_sub
  add x0, x0, #48
  add x2, x2, #96
  sub x27, x27, #1
  cbnz x27, Lm_times384_sub4
  add x0, sp, #2, lsl #12
  add x0, x0, #432
  add x1, sp, #1, lsl #12
  add x1, x1, #4048
  add x2, sp, #1472
  mov x27, #8
Lm_times384_sub8:
  bl Lm_times384_sub
  add x0, x0, #48
  add x2, x2, #96
  sub x27, x27, #1
  cbnz x27, Lm_times384_sub8
  add x0, sp, #2, lsl #12
  add x0, x0, #240
  add x1, sp, #2, lsl #12
  add x1, x1, #816
  ldr q0, [x0, #0]
  str q0, [x1, #0]
  ldr q0, [x0, #16]
  str q0, [x1, #16]
  ldr q0, [x0, #32]
  str q0, [x1, #32]
  add x0, sp, #2, lsl #12
  add x0, x0, #768
  add x1, sp, #2, lsl #12
  add x1, x1, #1920
  ldr q0, [x0, #0]
  str q0, [x1, #0]
  ldr q0, [x0, #16]
  str q0, [x1, #16]
  ldr q0, [x0, #32]
  str q0, [x1, #32]
  add x0, sp, #2, lsl #12
  add x0, x0, #864
  add x1, sp, #2, lsl #12
  add x1, x1, #816
  add x2, sp, #2, lsl #12
  add x2, x2, #288
  add x3, sp, #2, lsl #12
  add x3, x3, #1872
  add x4, sp, #2, lsl #12
  add x4, x4, #1920
  add x5, sp, #2, lsl #12
  add x5, x5, #720
  mov x27, #10
Lm_times384_pair10:
  bl Lm_times384_pair
  add x0, x0, #48
  add x1, x1, #48
  add x2, x2, #48
  sub x3, x3, #48
  sub x4, x4, #48
  sub x5, x5, #48
  sub x27, x27, #1
  cbnz x27, Lm_times384_pair10
  add x0, sp, #2, lsl #12
  add x0, x0, #240
  add x1, sp, #2, lsl #12
  add x1, x1, #1440
  bl Lm_times384_powers
  add x0, sp, #2, lsl #12
  add x0, x0, #1440
  add x1, sp, #2, lsl #12
  add x1, x1, #240
  ldr q0, [x0, #0]
  str q0, [x1, #0]
  ldr q0, [x0, #16]
  str q0, [x1, #16]
  ldr q0, [x0, #32]
  str q0, [x1, #32]
  add x0, sp, #2, lsl #12
  add x0, x0, #1296
  add x1, sp, #2, lsl #12
  add x1, x1, #768
  ldr q0, [x0, #0]
  str q0, [x1, #0]
  ldr q0, [x0, #16]
  str q0, [x1, #16]
  ldr q0, [x0, #32]
  str q0, [x1, #32]
  add x0, sp, #2, lsl #12
  add x0, x0, #288
  add x1, sp, #2, lsl #12
  add x1, x1, #816
  add x2, sp, #2, lsl #12
  add x2, x2, #1488
  add x3, sp, #2, lsl #12
  add x3, x3, #336
  add x4, sp, #2, lsl #12
  add x4, x4, #864
  add x5, sp, #2, lsl #12
  add x5, x5, #1536
  mov x27, #5
Lm_times384_pair5:
  bl Lm_times384_pair
  add x0, x0, #96
  add x1, x1, #96
  add x2, x2, #96
  add x3, x3, #96
  add x4, x4, #96
  add x5, x5, #96
  sub x27, x27, #1
  cbnz x27, Lm_times384_pair5
  add x0, sp, #1472
  add x1, sp, #2, lsl #12
  add x1, x1, #1968
  mov x27, #8
Lm_times384_scale8:
  bl Lm_times384_scale
  add x0, x0, #96
  add x1, x1, #48
  sub x27, x27, #1
  cbnz x27, Lm_times384_scale8
  add x0, sp, #1, lsl #12
  add x0, x0, #3952
Lm_times384_centre3:
  str x0, [sp, #576]
  add x0, sp, #288
  ldr x1, [sp, #576]
  add x2, sp, #1216
  bl Lm_times384_mul
  add x0, sp, #1312
  add x1, sp, #288
  bl Lm_times384_minus
  add x0, sp, #1360
  ldr x1, [sp, #576]
  add x1, x1, #48
  bl Lm_times384_minus
  ldr x0, [sp, #576]
Lm_times384_centre3_end:
  add x0, sp, #2624
  add x1, sp, #2528
  add x2, sp, #1472
  add x3, sp, #2, lsl #12
  add x3, x3, #240
  add x4, sp, #2, lsl #12
  add x4, x4, #1968
  mov x27, #4
Lm_times384_both4:
  bl Lm_times384_both
  add x0, x0, #96
  sub x1, x1, #96
  add x2, x2, #96
  add x3, x3, #48
  add x4, x4, #48
  sub x27, x27, #1
  cbnz x27, Lm_times384_both4
  add x0, sp, #1, lsl #12
  add x0, x0, #4048
Lm_times384_centre4:
  str x0, [sp, #576]
  add x0, sp, #288
  ldr x1, [sp, #576]
  add x2, sp, #1216
  bl Lm_times384_mul
  add x0, sp, #1312
  add x1, sp, #288
  bl Lm_times384_minus
  add x0, sp, #1360
  ldr x1, [sp, #576]
  add x1, x1, #48
  ldp q0, q1, [x1]
  ldr q2, [x1, #32]
  stp q0, q1, [x0]
  str q2, [x0, #32]
  ldr x0, [sp, #576]
Lm_times384_centre4_end:
  add x0, sp, #3776
  add x1, sp, #3680
  add x2, sp, #1472
  add x3, sp, #2, lsl #12
  add x3, x3, #432
  add x4, sp, #2, lsl #12
  add x4, x4, #1968
  mov x27, #8
Lm_times384_both8:
  bl Lm_times384_both
  add x0, x0, #96
  sub x1, x1, #96
  add x2, x2, #96
  add x3, x3, #48
  add x4, x4, #48
  sub x27, x27, #1
  cbnz x27, Lm_times384_both8
  add x0, sp, #1168
  add x1, sp, #1168
  add x2, sp, #1, lsl #12
  add x2, x2, #3616
  bl Lm_times384_mul
  add x0, sp, #1520
  add x1, sp, #1520
  mov x27, #32
Lm_times384_raise32:
  bl Lm_times384_raise
  add x0, x0, #96
  add x1, x1, #96
  sub x27, x27, #1
  cbnz x27, Lm_times384_raise32
Lm_times384_raised:
  add x0, sp, #1472
  add x1, sp, #1, lsl #12
  add x1, x1, #448
  mov x3, #6
Lm_times384_planes:
  ldr q0, [x0, #0]
  ldr q1, [x0, #96]
  ldr q2, [x0, #192]
  ldr q3, [x0, #288]
  ldr q4, [x0, #384]
  ldr q5, [x0, #480]
  ldr q6, [x0, #576]
  ldr q7, [x0, #672]
  ldr q8, [x0, #768]
  ldr q9, [x0, #864]
  ldr q10, [x0, #960]
  ldr q11, [x0, #1056]
  ldr q12, [x0, #1152]
  ldr q13, [x0, #1248]
  ldr q14, [x0, #1344]
  ldr q15, [x0, #1440]
  zip1 v29.16b, v0.16b, v1.16b
  zip2 v1.16b, v0.16b, v1.16b
  zip1 v0.16b, v2.16b, v3.16b
  zip2 v3.16b, v2.16b, v3.16b
  zip1 v2.16b, v4.16b, v5.16b
  zip2 v5.16b, v4.16b, v5.16b
  zip1 v4.16b, v6.16b, v7.16b
  zip2 v7.16b, v6.16b, v7.16b
  zip1 v6.16b, v8.16b, v9.16b
  zip2 v9.16b, v8.16b, v9.16b
  zip1 v8.16b, v10.16b, v11.16b
  zip2 v11.16b, v10.16b, v11.16b
  zip1 v10.16b, v12.16b, v13.16b
  zip2 v13.16b, v12.16b, v13.16b
  zip1 v12.16b, v14.16b, v15.16b
  zip2 v15.16b, v14.16b, v15.16b
  zip1 v14.8h, v29.8h, v0.8h
  zip2 v0.8h, v29.8h, v0.8h
  zip1 v29.8h, v2.8h, v4.8h
  zip2 v4.8h, v2.8h, v4.8h
  zip1 v2.8h, v6.8h, v8.8h
  zip2 v8.8h, v6.8h, v8.8h
  zip1 v6.8h, v10.8h, v12.8h
  zip2 v12.8h, v10.8h, v12.8h
  zip1 v10.4s, v14.4s, v29.4s
  zip2 v29.4s, v14.4s, v29.4s
  zip1 v14.4s, v2.4s, v6.4s
  zip2 v6.4s, v2.4s, v6.4s
  zip1 v2.2d, v10.2d, v14.2d
  zip2 v14.2d, v10.2d, v14.2d
  zip1 v10.2d, v29.2d, v6.2d
  zip2 v6.2d, v29.2d, v6.2d
  zip1 v29.4s, v0.4s, v4.4s
  zip2 v4.4s, v0.4s, v4.4s
  zip1 v0.4s, v8.4s, v12.4s
  zip2 v12.4s, v8.4s, v12.4s
  zip1 v8.2d, v29.2d, v0.2d
  zip2 v0.2d, v29.2d, v0.2d
  zip1 v29.2d, v4.2d, v12.2d
  zip2 v12.2d, v4.2d, v12.2d
  zip1 v4.8h, v1.8h, v3.8h
  zip2 v3.8h, v1.8h, v3.8h
  zip1 v1.8h, v5.8h, v7.8h
  zip2 v7.8h, v5.8h, v7.8h
  zip1 v5.8h, v9.8h, v11.8h
  zip2 v11.8h, v9.8h, v11.8h
  zip1 v9.8h, v13.8h, v15.8h
  zip2 v15.8h, v13.8h, v15.8h
  zip1 v13.4s, v4.4s, v1.4s
  zip2 v1.4s, v4.4s, v1.4s
  zip1 v4.4s, v5.4s, v9.4s
  zip2 v9.4s, v5.4s, v9.4s
  zip1 v5.2d, v13.2d, v4.2d
  zip2 v4.2d, v13.2d, v4.2d
  zip1 v13.2d, v1.2d, v9.2d
  zip2 v9.2d, v1.2d, v9.2d
  zip1 v1.4s, v3.4s, v7.4s
  zip2 v7.4s, v3.4s, v7.4s
  zip1 v3.4s, v11.4s, v15.4s
  zip2 v15.4s, v11.4s, v15.4s
  zip1 v11.2d, v1.2d, v3.2d
  zip2 v3.2d, v1.2d, v3.2d
  zip1 v1.2d, v7.2d, v15.2d
  zip2 v15.2d, v7.2d, v15.2d
  str q2, [x1, #0]
  str q14, [x1, #32]
  str q10, [x1, #64]
  str q6, [x1, #96]
  str q8, [x1, #128]
  str q0, [x1, #160]
  str q29, [x1, #192]
  str q12, [x1, #224]
  str q5, [x1, #256]
  str q4, [x1, #288]
  str q13, [x1, #320]
  str q9, [x1, #352]
  str q11, [x1, #384]
  str q3, [x1, #416]
  str q1, [x1, #448]
  str q15, [x1, #480]
  ldr q0, [x0, #1536]
  ldr q1, [x0, #1632]
  ldr q2, [x0, #1728]
  ldr q3, [x0, #1824]
  ldr q4, [x0, #1920]
  ldr q5, [x0, #2016]
  ldr q6, [x0, #2112]
  ldr q7, [x0, #2208]
  ldr q8, [x0, #2304]
  ldr q9, [x0, #2400]
  ldr q10, [x0, #2496]
  ldr q11, [x0, #2592]
  ldr q12, [x0, #2688]
  ldr q13, [x0, #2784]
  ldr q14, [x0, #2880]
  ldr q15, [x0, #2976]
  zip1 v29.16b, v0.16b, v1.16b
  zip2 v1.16b, v0.16b, v1.16b
  zip1 v0.16b, v2.16b, v3.16b
  zip2 v3.16b, v2.16b, v3.16b
  zip1 v2.16b, v4.16b, v5.16b
  zip2 v5.16b, v4.16b, v5.16b
  zip1 v4.16b, v6.16b, v7.16b
  zip2 v7.16b, v6.16b, v7.16b
  zip1 v6.16b, v8.16b, v9.16b
  zip2 v9.16b, v8.16b, v9.16b
  zip1 v8.16b, v10.16b, v11.16b
  zip2 v11.16b, v10.16b, v11.16b
  zip1 v10.16b, v12.16b, v13.16b
  zip2 v13.16b, v12.16b, v13.16b
  zip1 v12.16b, v14.16b, v15.16b
  zip2 v15.16b, v14.16b, v15.16b
  zip1 v14.8h, v29.8h, v0.8h
  zip2 v0.8h, v29.8h, v0.8h
  zip1 v29.8h, v2.8h, v4.8h
  zip2 v4.8h, v2.8h, v4.8h
  zip1 v2.8h, v6.8h, v8.8h
  zip2 v8.8h, v6.8h, v8.8h
  zip1 v6.8h, v10.8h, v12.8h
  zip2 v12.8h, v10.8h, v12.8h
  zip1 v10.4s, v14.4s, v29.4s
  zip2 v29.4s, v14.4s, v29.4s
  zip1 v14.4s, v2.4s, v6.4s
  zip2 v6.4s, v2.4s, v6.4s
  zip1 v2.2d, v10.2d, v14.2d
  zip2 v14.2d, v10.2d, v14.2d
  zip1 v10.2d, v29.2d, v6.2d
  zip2 v6.2d, v29.2d, v6.2d
  zip1 v29.4s, v0.4s, v4.4s
  zip2 v4.4s, v0.4s, v4.4s
  zip1 v0.4s, v8.4s, v12.4s
  zip2 v12.4s, v8.4s, v12.4s
  zip1 v8.2d, v29.2d, v0.2d
  zip2 v0.2d, v29.2d, v0.2d
  zip1 v29.2d, v4.2d, v12.2d
  zip2 v12.2d, v4.2d, v12.2d
  zip1 v4.8h, v1.8h, v3.8h
  zip2 v3.8h, v1.8h, v3.8h
  zip1 v1.8h, v5.8h, v7.8h
  zip2 v7.8h, v5.8h, v7.8h
  zip1 v5.8h, v9.8h, v11.8h
  zip2 v11.8h, v9.8h, v11.8h
  zip1 v9.8h, v13.8h, v15.8h
  zip2 v15.8h, v13.8h, v15.8h
  zip1 v13.4s, v4.4s, v1.4s
  zip2 v1.4s, v4.4s, v1.4s
  zip1 v4.4s, v5.4s, v9.4s
  zip2 v9.4s, v5.4s, v9.4s
  zip1 v5.2d, v13.2d, v4.2d
  zip2 v4.2d, v13.2d, v4.2d
  zip1 v13.2d, v1.2d, v9.2d
  zip2 v9.2d, v1.2d, v9.2d
  zip1 v1.4s, v3.4s, v7.4s
  zip2 v7.4s, v3.4s, v7.4s
  zip1 v3.4s, v11.4s, v15.4s
  zip2 v15.4s, v11.4s, v15.4s
  zip1 v11.2d, v1.2d, v3.2d
  zip2 v3.2d, v1.2d, v3.2d
  zip1 v1.2d, v7.2d, v15.2d
  zip2 v15.2d, v7.2d, v15.2d
  str q2, [x1, #16]
  str q14, [x1, #48]
  str q10, [x1, #80]
  str q6, [x1, #112]
  str q8, [x1, #144]
  str q0, [x1, #176]
  str q29, [x1, #208]
  str q12, [x1, #240]
  str q5, [x1, #272]
  str q4, [x1, #304]
  str q13, [x1, #336]
  str q9, [x1, #368]
  str q11, [x1, #400]
  str q3, [x1, #432]
  str q1, [x1, #464]
  str q15, [x1, #496]
  add x0, x0, #16
  add x1, x1, #512
  sub x3, x3, #1
  cbnz x3, Lm_times384_planes
Lm_times384_digits:
  ldr x1, [sp, #648]
  ldp x8, x9, [x1, #0]
  ldp x10, x11, [x1, #16]
  ldp x12, x13, [x1, #32]
  movz x14, #0x2973, lsl #0
  movk x14, #0xccc5, lsl #16
  movk x14, #0x196a, lsl #32
  movk x14, #0xecec, lsl #48
  movz x15, #0xa77a, lsl #0
  movk x15, #0x48b0, lsl #16
  movk x15, #0xdb2, lsl #32
  movk x15, #0x581a, lsl #48
  movz x16, #0x2ddf, lsl #0
  movk x16, #0xf437, lsl #16
  movk x16, #0x4d81, lsl #32
  movk x16, #0xc763, lsl #48
  movz x17, #0xffff, lsl #0
  movk x17, #0xffff, lsl #16
  movk x17, #0xffff, lsl #32
  movk x17, #0xffff, lsl #48
  movz x19, #0xffff, lsl #0
  movk x19, #0xffff, lsl #16
  movk x19, #0xffff, lsl #32
  movk x19, #0xffff, lsl #48
  movz x20, #0xffff, lsl #0
  movk x20, #0xffff, lsl #16
  movk x20, #0xffff, lsl #32
  movk x20, #0xffff, lsl #48
  subs x21, x14, x8
  sbcs x22, x15, x9
  sbcs x23, x16, x10
  sbcs x24, x17, x11
  sbcs x25, x19, x12
  sbcs x26, x20, x13
  ands xzr, x8, #1
  csinv x7, xzr, xzr, ne
  csel x8, x8, x21, ne
  csel x9, x9, x22, ne
  csel x10, x10, x23, ne
  csel x11, x11, x24, ne
  csel x12, x12, x25, ne
  csel x13, x13, x26, ne
  sub x14, x14, #102
  eor x14, x14, x8
  eor x15, x15, x9
  eor x16, x16, x10
  eor x17, x17, x11
  eor x19, x19, x12
  eor x20, x20, x13
  orr x14, x14, x15
  orr x14, x14, x16
  orr x14, x14, x17
  orr x14, x14, x19
  orr x14, x14, x20
  subs xzr, x14, #0
  csinv x7, x7, x7, ne
  mov x1, #204
  csel x1, xzr, x1, ne
  add x8, x8, x1
  extr x8, x9, x8, #1
  extr x9, x10, x9, #1
  extr x10, x11, x10, #1
  extr x11, x12, x11, #1
  extr x12, x13, x12, #1
  lsr x13, x13, #1
  orr x13, x13, #0x8000000000000000
Lm_times384_bytes:
  ubfx x1, x8, #0, #48
  and x2, x1, #63
  ubfx x3, x1, #6, #6
  orr x2, x2, x3, lsl #8
  ubfx x3, x1, #12, #6
  orr x2, x2, x3, lsl #16
  ubfx x3, x1, #18, #6
  orr x2, x2, x3, lsl #24
  ubfx x3, x1, #24, #6
  orr x2, x2, x3, lsl #32
  ubfx x3, x1, #30, #6
  orr x2, x2, x3, lsl #40
  ubfx x3, x1, #36, #6
  orr x2, x2, x3, lsl #48
  ubfx x3, x1, #42, #6
  orr x2, x2, x3, lsl #56
  str x2, [sp, #1408]
  extr x1, x9, x8, #48
  and x1, x1, #0xffffffffffff
  and x2, x1, #63
  ubfx x3, x1, #6, #6
  orr x2, x2, x3, lsl #8
  ubfx x3, x1, #12, #6
  orr x2, x2, x3, lsl #16
  ubfx x3, x1, #18, #6
  orr x2, x2, x3, lsl #24
  ubfx x3, x1, #24, #6
  orr x2, x2, x3, lsl #32
  ubfx x3, x1, #30, #6
  orr x2, x2, x3, lsl #40
  ubfx x3, x1, #36, #6
  orr x2, x2, x3, lsl #48
  ubfx x3, x1, #42, #6
  orr x2, x2, x3, lsl #56
  str x2, [sp, #1416]
  extr x1, x10, x9, #32
  and x1, x1, #0xffffffffffff
  and x2, x1, #63
  ubfx x3, x1, #6, #6
  orr x2, x2, x3, lsl #8
  ubfx x3, x1, #12, #6
  orr x2, x2, x3, lsl #16
  ubfx x3, x1, #18, #6
  orr x2, x2, x3, lsl #24
  ubfx x3, x1, #24, #6
  orr x2, x2, x3, lsl #32
  ubfx x3, x1, #30, #6
  orr x2, x2, x3, lsl #40
  ubfx x3, x1, #36, #6
  orr x2, x2, x3, lsl #48
  ubfx x3, x1, #42, #6
  orr x2, x2, x3, lsl #56
  str x2, [sp, #1424]
  ubfx x1, x10, #16, #48
  and x2, x1, #63
  ubfx x3, x1, #6, #6
  orr x2, x2, x3, lsl #8
  ubfx x3, x1, #12, #6
  orr x2, x2, x3, lsl #16
  ubfx x3, x1, #18, #6
  orr x2, x2, x3, lsl #24
  ubfx x3, x1, #24, #6
  orr x2, x2, x3, lsl #32
  ubfx x3, x1, #30, #6
  orr x2, x2, x3, lsl #40
  ubfx x3, x1, #36, #6
  orr x2, x2, x3, lsl #48
  ubfx x3, x1, #42, #6
  orr x2, x2, x3, lsl #56
  str x2, [sp, #1432]
  ubfx x1, x11, #0, #48
  and x2, x1, #63
  ubfx x3, x1, #6, #6
  orr x2, x2, x3, lsl #8
  ubfx x3, x1, #12, #6
  orr x2, x2, x3, lsl #16
  ubfx x3, x1, #18, #6
  orr x2, x2, x3, lsl #24
  ubfx x3, x1, #24, #6
  orr x2, x2, x3, lsl #32
  ubfx x3, x1, #30, #6
  orr x2, x2, x3, lsl #40
  ubfx x3, x1, #36, #6
  orr x2, x2, x3, lsl #48
  ubfx x3, x1, #42, #6
  orr x2, x2, x3, lsl #56
  str x2, [sp, #1440]
  extr x1, x12, x11, #48
  and x1, x1, #0xffffffffffff
  and x2, x1, #63
  ubfx x3, x1, #6, #6
  orr x2, x2, x3, lsl #8
  ubfx x3, x1, #12, #6
  orr x2, x2, x3, lsl #16
  ubfx x3, x1, #18, #6
  orr x2, x2, x3, lsl #24
  ubfx x3, x1, #24, #6
  orr x2, x2, x3, lsl #32
  ubfx x3, x1, #30, #6
  orr x2, x2, x3, lsl #40
  ubfx x3, x1, #36, #6
  orr x2, x2, x3, lsl #48
  ubfx x3, x1, #42, #6
  orr x2, x2, x3, lsl #56
  str x2, [sp, #1448]
  extr x1, x13, x12, #32
  and x1, x1, #0xffffffffffff
  and x2, x1, #63
  ubfx x3, x1, #6, #6
  orr x2, x2, x3, lsl #8
  ubfx x3, x1, #12, #6
  orr x2, x2, x3, lsl #16
  ubfx x3, x1, #18, #6
  orr x2, x2, x3, lsl #24
  ubfx x3, x1, #24, #6
  orr x2, x2, x3, lsl #32
  ubfx x3, x1, #30, #6
  orr x2, x2, x3, lsl #40
  ubfx x3, x1, #36, #6
  orr x2, x2, x3, lsl #48
  ubfx x3, x1, #42, #6
  orr x2, x2, x3, lsl #56
  str x2, [sp, #1456]
  ubfx x1, x13, #16, #48
  and x2, x1, #63
  ubfx x3, x1, #6, #6
  orr x2, x2, x3, lsl #8
  ubfx x3, x1, #12, #6
  orr x2, x2, x3, lsl #16
  ubfx x3, x1, #18, #6
  orr x2, x2, x3, lsl #24
  ubfx x3, x1, #24, #6
  orr x2, x2, x3, lsl #32
  ubfx x3, x1, #30, #6
  orr x2, x2, x3, lsl #40
  ubfx x3, x1, #36, #6
  orr x2, x2, x3, lsl #48
  ubfx x3, x1, #42, #6
  orr x2, x2, x3, lsl #56
  str x2, [sp, #1464]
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
Lm_times384_rows:
  dup v20.16b, w7
  movi v21.8h, #255
  eor v20.16b, v20.16b, v21.16b
  movi v21.16b, #32
  movi v22.16b, #31
  add x0, sp, #1, lsl #12
  add x0, x0, #3520
  ldr q17, [sp, #1408]
  cmtst v18.16b, v17.16b, v21.16b
  not v18.16b, v18.16b
  eor v17.16b, v17.16b, v18.16b
  and v19.16b, v17.16b, v22.16b
  add x1, sp, #1, lsl #12
  add x1, x1, #448
  movi v23.16b, #0
  bl Lm_times384_look
  eor v23.16b, v18.16b, v20.16b
  bl Lm_times384_look
  add x0, x0, #1440
  ldr q17, [sp, #1424]
  cmtst v18.16b, v17.16b, v21.16b
  not v18.16b, v18.16b
  eor v17.16b, v17.16b, v18.16b
  and v19.16b, v17.16b, v22.16b
  add x1, sp, #1, lsl #12
  add x1, x1, #448
  movi v23.16b, #0
  bl Lm_times384_look
  eor v23.16b, v18.16b, v20.16b
  bl Lm_times384_look
  add x0, x0, #1440
  ldr q17, [sp, #1440]
  cmtst v18.16b, v17.16b, v21.16b
  not v18.16b, v18.16b
  eor v17.16b, v17.16b, v18.16b
  and v19.16b, v17.16b, v22.16b
  add x1, sp, #1, lsl #12
  add x1, x1, #448
  movi v23.16b, #0
  bl Lm_times384_look
  eor v23.16b, v18.16b, v20.16b
  bl Lm_times384_look
  add x0, x0, #1440
  ins v20.b[15], v20.b[14]
  ldr q17, [sp, #1456]
  cmtst v18.16b, v17.16b, v21.16b
  not v18.16b, v18.16b
  eor v17.16b, v17.16b, v18.16b
  and v19.16b, v17.16b, v22.16b
  add x1, sp, #1, lsl #12
  add x1, x1, #448
  movi v23.16b, #0
  bl Lm_times384_look
  eor v23.16b, v18.16b, v20.16b
  bl Lm_times384_look
  add x0, x0, #1440
Lm_times384_chain:
Lm_times384_rows_end:
  add x0, sp, #3, lsl #12
  add x0, x0, #1376
  str x0, [sp, #624]
  mov x9, #1
  stp x9, xzr, [sp, #96]
  stp xzr, xzr, [sp, #112]
  stp xzr, xzr, [sp, #128]
  stp xzr, xzr, [sp, #144]
  stp xzr, xzr, [sp, #160]
  stp xzr, xzr, [sp, #176]
  mov x9, #0
  stp x9, xzr, [sp, #240]
  stp xzr, xzr, [sp, #256]
  str xzr, [sp, #272]
  eor x9, x9, #0x5555555555555555
  str x9, [sp, #280]
Lm_times384_start:
  str x0, [sp, #576]
  add x0, sp, #48
  ldr x1, [sp, #576]
  add x1, x1, #48
  bl Lm_times384_unh
  add x0, sp, #0
  ldr x1, [sp, #576]
  ldp q0, q1, [x1]
  ldr q2, [x1, #32]
  stp q0, q1, [x0]
  str q2, [x0, #32]
  add x0, sp, #288
  add x1, sp, #1168
  bl Lm_times384_square
  add x0, sp, #336
  ldr x1, [sp, #576]
  add x2, sp, #288
  bl Lm_times384_sub
  add x0, sp, #288
  ldr x1, [sp, #576]
  add x2, sp, #288
  bl Lm_times384_plus
  add x0, sp, #288
  add x1, sp, #336
  add x2, sp, #288
  bl Lm_times384_mul
  add x0, sp, #336
  add x1, sp, #288
  add x2, sp, #288
  bl Lm_times384_plus
  add x0, sp, #192
  add x1, sp, #336
  add x2, sp, #288
  bl Lm_times384_plus
  ldr x0, [sp, #576]
Lm_times384_start_end:
Lm_times384_window:
  ldr x0, [sp, #624]
  sub x0, x0, #96
  mov x1, #6
  str x0, [sp, #624]
  str x1, [sp, #632]
  b Lm_times384_twice
  .p2align 5
Lm_times384_double:
  str x1, [sp, #632]
Lm_times384_tangent:
  ldr x2, [sp, #1232]
  ldr x4, [sp, #1240]
  mul x5, x2, x4
  umulh x6, x2, x4
  ldr x7, [sp, #1216]
  ldr x8, [sp, #1224]
  mul x9, x8, x4
  umulh x10, x8, x4
  adds x11, x5, x10
  ldr x12, [sp, #1248]
  ldr x13, [sp, #1256]
  mul x14, x2, x12
  adcs x15, x6, x14
  umulh x16, x2, x12
  adc x17, xzr, x16
  mul x19, x8, x2
  umulh x20, x8, x2
  adds x21, x9, x20
  mul x22, x8, x12
  adcs x23, x11, x22
  umulh x24, x8, x12
  adcs x25, x15, x24
  mul x26, x4, x12
  adcs x30, x17, x26
  umulh x0, x4, x12
  adc x1, xzr, x0
  mul x3, x7, x2
  umulh x27, x7, x2
  adds x28, x19, x27
  mul x29, x7, x12
  adcs x5, x21, x29
  umulh x10, x7, x12
  adcs x6, x23, x10
  mul x14, x8, x13
  adcs x16, x25, x14
  umulh x9, x8, x13
  adcs x20, x30, x9
  mul x11, x4, x13
  adcs x22, x1, x11
  umulh x15, x4, x13
  adc x24, xzr, x15
  mul x17, x7, x8
  umulh x26, x7, x8
  adds x0, x3, x26
  mul x19, x7, x4
  adcs x27, x28, x19
  umulh x21, x7, x4
  adcs x29, x5, x21
  mul x23, x7, x13
  adcs x10, x6, x23
  umulh x25, x7, x13
  adcs x14, x16, x25
  mul x30, x2, x13
  adcs x9, x20, x30
  umulh x1, x2, x13
  adcs x11, x22, x1
  mul x15, x12, x13
  adcs x3, x24, x15
  umulh x26, x12, x13
  adc x28, xzr, x26
  mul x19, x7, x7
  lsl x5, x17, #1
  umulh x21, x7, x7
  adds x6, x5, x21
  lsr x23, x17, #63
  orr x16, x23, x0, lsl #1
  mul x25, x8, x8
  adcs x20, x16, x25
  lsr x30, x0, #63
  orr x22, x30, x27, lsl #1
  umulh x1, x8, x8
  adcs x24, x22, x1
  lsr x15, x27, #63
  orr x26, x15, x29, lsl #1
  mul x7, x2, x2
  adcs x5, x26, x7
  lsr x21, x29, #63
  orr x17, x21, x10, lsl #1
  umulh x23, x2, x2
  adcs x16, x17, x23
  lsr x25, x10, #63
  orr x0, x25, x14, lsl #1
  mul x30, x4, x4
  adcs x8, x0, x30
  lsr x22, x14, #63
  orr x1, x22, x9, lsl #1
  umulh x27, x4, x4
  adcs x15, x1, x27
  lsr x26, x9, #63
  orr x7, x26, x11, lsl #1
  mul x29, x12, x12
  adcs x21, x7, x29
  lsr x2, x11, #63
  orr x17, x2, x3, lsl #1
  umulh x23, x12, x12
  adcs x10, x17, x23
  lsr x25, x3, #63
  orr x0, x25, x28, lsl #1
  mul x30, x13, x13
  adcs x14, x0, x30
  lsr x22, x28, #63
  umulh x4, x13, x13
  adc x1, x22, x4
  stp x19, x6, [sp, #192]
  stp x20, x24, [sp, #208]
  stp x5, x16, [sp, #224]
  stp x8, x15, [sp, #240]
  stp x21, x10, [sp, #256]
  eor x27, x1, #0x5555555555555555
  stp x14, x27, [sp, #272]
Lm_times384_tangent_end:
Lm_times384_twice:
  ldp x2, x4, [sp, #64]
  mul x5, x2, x4
  umulh x6, x2, x4
  ldp x7, x8, [sp, #48]
  mul x9, x8, x4
  umulh x10, x8, x4
  adds x11, x5, x10
  ldp x12, x13, [sp, #80]
  mul x14, x2, x12
  adcs x15, x6, x14
  umulh x16, x2, x12
  adc x17, xzr, x16
  mul x19, x8, x2
  umulh x20, x8, x2
  adds x21, x9, x20
  mul x22, x8, x12
  adcs x23, x11, x22
  umulh x24, x8, x12
  adcs x25, x15, x24
  mul x26, x4, x12
  adcs x30, x17, x26
  umulh x0, x4, x12
  adc x1, xzr, x0
  mul x3, x7, x2
  umulh x27, x7, x2
  adds x28, x19, x27
  mul x29, x7, x12
  adcs x5, x21, x29
  umulh x10, x7, x12
  adcs x6, x23, x10
  mul x14, x8, x13
  adcs x16, x25, x14
  umulh x9, x8, x13
  adcs x20, x30, x9
  mul x11, x4, x13
  adcs x22, x1, x11
  umulh x15, x4, x13
  adc x24, xzr, x15
  mul x17, x7, x8
  umulh x26, x7, x8
  adds x0, x3, x26
  mul x19, x7, x4
  adcs x27, x28, x19
  umulh x21, x7, x4
  adcs x29, x5, x21
  mul x23, x7, x13
  adcs x10, x6, x23
  umulh x25, x7, x13
  adcs x14, x16, x25
  mul x30, x2, x13
  adcs x9, x20, x30
  umulh x1, x2, x13
  adcs x11, x22, x1
  mul x15, x12, x13
  adcs x3, x24, x15
  umulh x26, x12, x13
  adc x28, xzr, x26
  mul x19, x7, x7
  lsl x5, x17, #1
  umulh x21, x7, x7
  adds x6, x5, x21
  lsr x23, x17, #63
  orr x16, x23, x0, lsl #1
  mul x25, x8, x8
  adcs x20, x16, x25
  lsr x30, x0, #63
  orr x22, x30, x27, lsl #1
  umulh x1, x8, x8
  adcs x24, x22, x1
  lsr x15, x27, #63
  orr x26, x15, x29, lsl #1
  mul x7, x2, x2
  adcs x5, x26, x7
  lsr x21, x29, #63
  orr x17, x21, x10, lsl #1
  umulh x23, x2, x2
  adcs x16, x17, x23
  lsr x25, x10, #63
  orr x0, x25, x14, lsl #1
  mul x30, x4, x4
  adcs x8, x0, x30
  lsr x22, x14, #63
  orr x1, x22, x9, lsl #1
  umulh x27, x4, x4
  adcs x15, x1, x27
  lsr x26, x9, #63
  orr x7, x26, x11, lsl #1
  mul x29, x12, x12
  adcs x21, x7, x29
  lsr x2, x11, #63
  orr x17, x2, x3, lsl #1
  umulh x23, x12, x12
  adcs x10, x17, x23
  lsr x25, x3, #63
  orr x0, x25, x28, lsl #1
  mul x30, x13, x13
  adcs x14, x0, x30
  lsr x22, x28, #63
  umulh x4, x13, x13
  adc x1, x22, x4
  mov x27, #0x1
  adds x9, x24, x10
  adcs x26, x5, x14
  adcs x7, x16, x1
  adcs x29, x8, x14
  adcs x11, x15, x1
  adc x2, xzr, xzr
  lsl x12, x10, #32
  lsr x17, x10, #32
  orr x23, x17, x14, lsl #32
  lsr x3, x14, #32
  orr x25, x3, x1, lsl #32
  lsr x0, x1, #32
  ldp x30, x28, [sp, #176]
  ldp x13, x22, [sp, #48]
  umulh x4, x28, x13
  ldp x24, x5, [sp, #144]
  mul x16, x24, x13
  mul x8, x5, x13
  ldp x15, x17, [sp, #160]
  mul x14, x15, x13
  mul x3, x17, x13
  mul x1, x30, x13
  str x16, [sp, #656]
  mul x16, x28, x13
  subs x9, x9, x12
  sbcs x12, x12, x23
  sbcs x23, x23, x25
  sbcs x25, x25, x0
  sbc x0, x0, xzr
  str x9, [sp, #672]
  umulh x9, x24, x13
  adds x8, x8, x9
  umulh x9, x5, x13
  adcs x14, x14, x9
  umulh x9, x15, x13
  adcs x3, x3, x9
  umulh x9, x17, x13
  adcs x1, x1, x9
  umulh x9, x30, x13
  adcs x13, x16, x9
  adc x16, x4, xzr
  adds x9, x23, x10
  adcs x4, x25, x27
  adc x23, x0, xzr
  umulh x10, x28, x22
  mul x25, x24, x22
  adds x27, x8, x25
  mul x0, x5, x22
  adcs x8, x14, x0
  mul x25, x15, x22
  adcs x14, x3, x25
  mul x0, x17, x22
  adcs x3, x1, x0
  mul x25, x30, x22
  adcs x1, x13, x25
  mul x0, x28, x22
  adcs x13, x16, x0
  adc x25, x10, xzr
  adds x16, x26, x12
  adcs x0, x7, x9
  adcs x10, x29, x4
  adcs x26, x11, x23
  adcs x12, x21, x2
  adc x7, xzr, xzr
  adds x9, x19, x10
  adcs x29, x6, x26
  adcs x4, x20, x12
  ldr x11, [sp, #672]
  adcs x23, x11, x26
  adcs x21, x16, x12
  adc x2, x7, xzr
  lsl x19, x10, #32
  lsr x6, x10, #32
  orr x20, x6, x26, lsl #32
  lsr x11, x26, #32
  orr x16, x11, x12, lsl #32
  lsr x6, x12, #32
  orr x26, x6, x7, lsl #32
  umulh x11, x24, x22
  adds x12, x8, x11
  umulh x6, x5, x22
  adcs x8, x14, x6
  umulh x11, x15, x22
  adcs x14, x3, x11
  umulh x6, x17, x22
  adcs x3, x1, x6
  umulh x11, x30, x22
  adcs x1, x13, x11
  adc x6, x25, xzr
  subs x22, x9, x19
  sbcs x13, x19, x20
  sbcs x11, x20, x16
  sbcs x25, x16, x26
  sbc x9, x26, xzr
  ldp x19, x20, [sp, #64]
  umulh x16, x28, x19
  mul x26, x24, x19
  adds x12, x12, x26
  mul x26, x5, x19
  adcs x8, x8, x26
  mul x26, x15, x19
  adcs x14, x14, x26
  mul x26, x17, x19
  adcs x3, x3, x26
  mul x26, x30, x19
  adcs x1, x1, x26
  mul x26, x28, x19
  adcs x6, x6, x26
  adc x26, x16, xzr
  adds x16, x11, x10
  adcs x11, x25, x7
  adc x10, x9, xzr
  umulh x25, x24, x19
  adds x7, x8, x25
  umulh x9, x5, x19
  adcs x8, x14, x9
  umulh x25, x15, x19
  adcs x14, x3, x25
  umulh x9, x17, x19
  adcs x3, x1, x9
  umulh x25, x30, x19
  adcs x1, x6, x25
  adc x9, x26, xzr
  adds x19, x29, x13
  adcs x6, x4, x16
  adcs x25, x23, x11
  adcs x26, x21, x10
  adcs x29, x0, x2
  csinv x13, xzr, xzr, cs
  lsr x4, x13, #32
  sub x16, xzr, x4
  lsr x23, x13, #63
  subs x11, x22, x16
  sbcs x21, x19, x4
  sbcs x10, x6, x23
  sbcs x0, x25, xzr
  sbcs x2, x26, xzr
  sbc x13, x29, xzr
  stp x11, x21, [sp, #288]
  stp x10, x0, [sp, #304]
  stp x2, x13, [sp, #320]
  umulh x22, x28, x20
  mul x16, x24, x20
  adds x19, x7, x16
  mul x4, x5, x20
  adcs x6, x8, x4
  mul x23, x15, x20
  adcs x25, x14, x23
  mul x26, x17, x20
  adcs x29, x3, x26
  mul x7, x30, x20
  adcs x16, x1, x7
  mul x8, x28, x20
  adcs x4, x9, x8
  adc x14, x22, xzr
  umulh x23, x24, x20
  adds x3, x6, x23
  umulh x26, x5, x20
  adcs x1, x25, x26
  umulh x7, x15, x20
  adcs x9, x29, x7
  umulh x8, x17, x20
  adcs x22, x16, x8
  umulh x6, x30, x20
  adcs x23, x4, x6
  adc x25, x14, xzr
  ldp x26, x29, [sp, #80]
  umulh x7, x28, x26
  mul x16, x24, x26
  adds x8, x3, x16
  mul x20, x5, x26
  adcs x4, x1, x20
  mul x6, x15, x26
  adcs x14, x9, x6
  mul x3, x17, x26
  adcs x16, x22, x3
  mul x1, x30, x26
  adcs x20, x23, x1
  mul x9, x28, x26
  adcs x6, x25, x9
  adc x22, x7, xzr
  umulh x3, x24, x26
  adds x23, x4, x3
  umulh x1, x5, x26
  adcs x25, x14, x1
  umulh x9, x15, x26
  adcs x7, x16, x9
  umulh x4, x17, x26
  adcs x3, x20, x4
  umulh x14, x30, x26
  adcs x1, x6, x14
  adc x16, x22, xzr
  umulh x9, x28, x29
  mul x20, x24, x29
  adds x4, x23, x20
  mul x26, x5, x29
  adcs x6, x25, x26
  mul x14, x15, x29
  adcs x22, x7, x14
  mul x23, x17, x29
  adcs x20, x3, x23
  mul x25, x30, x29
  adcs x26, x1, x25
  mul x7, x28, x29
  adcs x14, x16, x7
  adc x3, x9, xzr
  umulh x23, x24, x29
  adds x1, x6, x23
  umulh x25, x5, x29
  adcs x28, x22, x25
  umulh x16, x15, x29
  adcs x7, x20, x16
  umulh x9, x17, x29
  adcs x24, x26, x9
  umulh x6, x30, x29
  adcs x23, x14, x6
  adc x5, x3, xzr
  ldp x22, x25, [sp, #192]
  ldr x15, [sp, #656]
  adds x20, x15, x22
  adcs x16, x27, x25
  ldp x17, x26, [sp, #208]
  adcs x9, x12, x17
  adcs x30, x19, x26
  ldp x29, x14, [sp, #224]
  adcs x6, x8, x29
  adcs x3, x4, x14
  ldp x15, x22, [sp, #240]
  adcs x27, x1, x15
  adcs x25, x28, x22
  ldp x12, x17, [sp, #256]
  adcs x19, x7, x12
  adcs x26, x24, x17
  ldp x8, x29, [sp, #272]
  eor x4, x29, #0x5555555555555555
  adcs x14, x23, x8
  adcs x1, x5, x4
  adc x15, xzr, xzr
  add x28, x15, #1
  adds x22, x30, x26
  adcs x7, x6, x14
  adcs x12, x3, x1
  adcs x24, x27, x14
  adcs x17, x25, x1
  adc x29, x15, xzr
  lsl x23, x26, #32
  lsr x8, x26, #32
  orr x5, x8, x14, lsl #32
  lsr x4, x14, #32
  orr x30, x4, x1, lsl #32
  lsr x6, x1, #32
  orr x3, x6, x15, lsl #32
  ldp x27, x25, [sp, #32]
  umulh x8, x25, x11
  ldp x14, x4, [sp, #0]
  mul x1, x14, x11
  mul x6, x4, x11
  str x1, [sp, #672]
  ldp x15, x1, [sp, #16]
  str x13, [sp, #656]
  mul x13, x15, x11
  str x2, [sp, #688]
  mul x2, x1, x11
  str x0, [sp, #704]
  mul x0, x27, x11
  str x10, [sp, #720]
  mul x10, x25, x11
  subs x22, x22, x23
  sbcs x23, x23, x5
  sbcs x5, x5, x30
  sbcs x30, x30, x3
  sbc x3, x3, xzr
  str x22, [sp, #736]
  umulh x22, x14, x11
  adds x6, x6, x22
  umulh x22, x4, x11
  adcs x13, x13, x22
  umulh x22, x15, x11
  adcs x2, x2, x22
  umulh x22, x1, x11
  adcs x0, x0, x22
  umulh x22, x27, x11
  adcs x11, x10, x22
  adc x10, x8, xzr
  adds x22, x5, x26
  adcs x8, x30, x28
  adc x5, x3, xzr
  adds x26, x7, x23
  adcs x30, x12, x22
  adcs x28, x24, x8
  adcs x3, x17, x5
  adcs x7, x19, x29
  adc x23, xzr, xzr
  umulh x12, x25, x21
  mul x22, x14, x21
  adds x24, x6, x22
  mul x8, x4, x21
  adcs x17, x13, x8
  mul x5, x15, x21
  adcs x19, x2, x5
  mul x29, x1, x21
  adcs x6, x0, x29
  mul x22, x27, x21
  adcs x13, x11, x22
  mul x8, x25, x21
  adcs x2, x10, x8
  adc x5, x12, xzr
  adds x0, x20, x28
  adcs x29, x16, x3
  adcs x11, x9, x7
  ldr x22, [sp, #736]
  adcs x10, x22, x3
  adcs x8, x26, x7
  adc x12, x23, xzr
  lsl x20, x28, #32
  lsr x16, x28, #32
  orr x9, x16, x3, lsl #32
  lsr x22, x3, #32
  orr x26, x22, x7, lsl #32
  lsr x16, x7, #32
  orr x3, x16, x23, lsl #32
  umulh x22, x14, x21
  adds x7, x17, x22
  umulh x16, x4, x21
  adcs x17, x19, x16
  umulh x22, x15, x21
  adcs x19, x6, x22
  umulh x16, x1, x21
  adcs x6, x13, x16
  umulh x22, x27, x21
  adcs x13, x2, x22
  adc x16, x5, xzr
  subs x21, x0, x20
  sbcs x2, x20, x9
  sbcs x22, x9, x26
  sbcs x5, x26, x3
  sbc x0, x3, xzr
  adds x20, x22, x28
  adcs x9, x5, x23
  adc x26, x0, xzr
  ldr x3, [sp, #720]
  umulh x22, x25, x3
  mul x28, x14, x3
  adds x5, x7, x28
  mul x23, x4, x3
  adcs x0, x17, x23
  mul x7, x15, x3
  adcs x28, x19, x7
  mul x17, x1, x3
  adcs x23, x6, x17
  mul x19, x27, x3
  adcs x7, x13, x19
  mul x6, x25, x3
  adcs x17, x16, x6
  adc x13, x22, xzr
  adds x19, x29, x2
  adcs x16, x11, x20
  adcs x6, x10, x9
  adcs x22, x8, x26
  adcs x29, x30, x12
  csinv x2, xzr, xzr, cs
  lsr x11, x2, #32
  sub x20, xzr, x11
  lsr x10, x2, #63
  umulh x9, x14, x3
  adds x8, x0, x9
  umulh x26, x4, x3
  adcs x30, x28, x26
  umulh x12, x15, x3
  adcs x2, x23, x12
  umulh x0, x1, x3
  adcs x9, x7, x0
  umulh x28, x27, x3
  adcs x26, x17, x28
  adc x23, x13, xzr
  subs x12, x21, x20
  sbcs x7, x19, x11
  sbcs x0, x16, x10
  sbcs x3, x6, xzr
  sbcs x17, x22, xzr
  sbc x28, x29, xzr
  stp x12, x7, [sp, #144]
  stp x0, x3, [sp, #160]
  stp x17, x28, [sp, #176]
  ldr x13, [sp, #704]
  umulh x21, x25, x13
  mul x20, x14, x13
  adds x19, x8, x20
  mul x11, x4, x13
  adcs x16, x30, x11
  mul x10, x15, x13
  adcs x6, x2, x10
  mul x22, x1, x13
  adcs x29, x9, x22
  mul x8, x27, x13
  adcs x20, x26, x8
  mul x30, x25, x13
  adcs x11, x23, x30
  adc x2, x21, xzr
  umulh x10, x14, x13
  adds x9, x16, x10
  umulh x22, x4, x13
  adcs x26, x6, x22
  umulh x8, x15, x13
  adcs x23, x29, x8
  umulh x30, x1, x13
  adcs x21, x20, x30
  umulh x16, x27, x13
  adcs x10, x11, x16
  adc x6, x2, xzr
  ldr x22, [sp, #688]
  umulh x29, x25, x22
  mul x8, x14, x22
  adds x20, x9, x8
  mul x30, x4, x22
  adcs x13, x26, x30
  mul x11, x15, x22
  adcs x16, x23, x11
  mul x2, x1, x22
  adcs x9, x21, x2
  mul x8, x27, x22
  adcs x26, x10, x8
  mul x30, x25, x22
  adcs x23, x6, x30
  adc x11, x29, xzr
  umulh x21, x14, x22
  adds x2, x13, x21
  umulh x10, x4, x22
  adcs x8, x16, x10
  umulh x6, x15, x22
  adcs x30, x9, x6
  umulh x29, x1, x22
  adcs x13, x26, x29
  umulh x21, x27, x22
  adcs x16, x23, x21
  adc x10, x11, xzr
  ldr x9, [sp, #656]
  umulh x6, x25, x9
  mul x26, x14, x9
  adds x29, x2, x26
  mul x22, x4, x9
  adcs x23, x8, x22
  mul x21, x15, x9
  adcs x11, x30, x21
  mul x2, x1, x9
  adcs x26, x13, x2
  mul x8, x27, x9
  adcs x22, x16, x8
  mul x30, x25, x9
  adcs x21, x10, x30
  adc x13, x6, xzr
  umulh x2, x14, x9
  adds x16, x23, x2
  umulh x8, x4, x9
  adcs x25, x11, x8
  umulh x10, x15, x9
  adcs x30, x26, x10
  umulh x6, x1, x9
  adcs x14, x22, x6
  umulh x23, x27, x9
  adcs x2, x21, x23
  adc x4, x13, xzr
  mov x11, #0x1
  adds x8, x19, x14
  adcs x15, x20, x2
  adcs x26, x29, x4
  adcs x10, x16, x2
  adcs x1, x25, x4
  adc x22, xzr, xzr
  lsl x6, x14, #32
  lsr x27, x14, #32
  orr x9, x27, x2, lsl #32
  lsr x21, x2, #32
  orr x23, x21, x4, lsl #32
  lsr x13, x4, #32
  mul x19, x0, x3
  umulh x20, x0, x3
  subs x29, x8, x6
  sbcs x16, x6, x9
  sbcs x25, x9, x23
  sbcs x27, x23, x13
  sbc x2, x13, xzr
  adds x21, x25, x14
  adcs x4, x27, x11
  adc x8, x2, xzr
  adds x6, x15, x16
  adcs x9, x26, x21
  adcs x23, x10, x4
  adcs x13, x1, x8
  adcs x25, x30, x22
  adc x14, xzr, xzr
  mul x27, x7, x3
  umulh x11, x7, x3
  adds x2, x19, x11
  mul x15, x0, x17
  adcs x16, x20, x15
  umulh x26, x0, x17
  adc x21, xzr, x26
  ldr x10, [sp, #672]
  adds x4, x10, x23
  adcs x1, x24, x13
  adcs x8, x5, x25
  adcs x30, x29, x13
  adcs x22, x6, x25
  adc x19, x14, xzr
  lsl x11, x23, #32
  lsr x20, x23, #32
  orr x15, x20, x13, lsl #32
  lsr x26, x13, #32
  orr x10, x26, x25, lsl #32
  lsr x24, x25, #32
  orr x5, x24, x14, lsl #32
  subs x29, x4, x11
  sbcs x6, x11, x15
  sbcs x20, x15, x10
  sbcs x13, x10, x5
  sbc x26, x5, xzr
  adds x25, x20, x23
  adcs x24, x13, x14
  adc x4, x26, xzr
  mul x11, x7, x0
  umulh x15, x7, x0
  adds x10, x27, x15
  mul x5, x7, x17
  adcs x20, x2, x5
  umulh x23, x7, x17
  adcs x13, x16, x23
  mul x14, x3, x17
  adcs x26, x21, x14
  umulh x27, x3, x17
  adc x15, xzr, x27
  adds x2, x1, x6
  adcs x5, x8, x25
  adcs x16, x30, x24
  adcs x23, x22, x4
  adcs x21, x9, x19
  csinv x14, xzr, xzr, cc
  lsr x27, x14, #32
  lsl x1, x14, #32
  lsl x6, x14, #1
  subs x8, x27, x29
  sbcs x25, x1, x2
  sbcs x30, x6, x5
  sbcs x24, x14, x16
  sbcs x22, x14, x23
  sbc x4, x14, x21
  stp x8, x25, [sp, #336]
  stp x30, x24, [sp, #352]
  stp x22, x4, [sp, #368]
  mul x9, x12, x0
  umulh x19, x12, x0
  adds x27, x11, x19
  mul x29, x12, x17
  adcs x1, x10, x29
  umulh x2, x12, x17
  adcs x6, x20, x2
  mul x5, x7, x28
  adcs x16, x13, x5
  umulh x23, x7, x28
  adcs x14, x26, x23
  mul x21, x3, x28
  adcs x11, x15, x21
  umulh x19, x3, x28
  adc x10, xzr, x19
  mul x29, x12, x7
  umulh x20, x12, x7
  adds x2, x9, x20
  mul x13, x12, x3
  adcs x5, x27, x13
  umulh x26, x12, x3
  adcs x23, x1, x26
  mul x15, x12, x28
  adcs x21, x6, x15
  umulh x19, x12, x28
  adcs x9, x16, x19
  mul x20, x0, x28
  adcs x27, x14, x20
  umulh x13, x0, x28
  adcs x1, x11, x13
  mul x26, x17, x28
  adcs x6, x10, x26
  umulh x15, x17, x28
  adc x16, xzr, x15
  mul x19, x12, x12
  lsl x14, x29, #1
  umulh x20, x12, x12
  adds x11, x14, x20
  lsr x13, x29, #63
  orr x10, x13, x2, lsl #1
  mul x26, x7, x7
  adcs x15, x10, x26
  lsr x12, x2, #63
  orr x14, x12, x5, lsl #1
  umulh x20, x7, x7
  adcs x29, x14, x20
  lsr x13, x5, #63
  orr x10, x13, x23, lsl #1
  mul x26, x0, x0
  adcs x2, x10, x26
  lsr x12, x23, #63
  orr x7, x12, x21, lsl #1
  umulh x14, x0, x0
  adcs x20, x7, x14
  lsr x5, x21, #63
  orr x13, x5, x9, lsl #1
  mul x10, x3, x3
  adcs x26, x13, x10
  lsr x23, x9, #63
  orr x12, x23, x27, lsl #1
  umulh x0, x3, x3
  adcs x7, x12, x0
  lsr x14, x27, #63
  orr x21, x14, x1, lsl #1
  mul x5, x17, x17
  adcs x13, x21, x5
  lsr x10, x1, #63
  orr x9, x10, x6, lsl #1
  umulh x23, x17, x17
  adcs x3, x9, x23
  lsr x12, x6, #63
  orr x0, x12, x16, lsl #1
  mul x27, x28, x28
  adcs x14, x0, x27
  lsr x21, x16, #63
  umulh x5, x28, x28
  adc x1, x21, x5
  mov x10, #0x1
  lsr x17, x4, #63
  add x9, x10, x17
  lsl x23, x8, #1
  adds x6, x19, x23
  lsr x12, x8, #63
  orr x0, x12, x25, lsl #1
  adcs x27, x11, x0
  lsr x16, x25, #63
  orr x28, x16, x30, lsl #1
  adcs x21, x15, x28
  lsr x5, x30, #63
  orr x10, x5, x24, lsl #1
  adcs x17, x29, x10
  lsr x19, x24, #63
  orr x23, x19, x22, lsl #1
  adcs x8, x2, x23
  lsr x12, x22, #63
  orr x11, x12, x4, lsl #1
  adcs x0, x20, x11
  adc x25, x9, xzr
  adds x16, x17, x3
  adcs x15, x8, x14
  adcs x28, x0, x1
  adcs x30, x26, x14
  adcs x5, x7, x1
  adc x29, xzr, xzr
  lsl x10, x3, #32
  lsr x24, x3, #32
  orr x19, x24, x14, lsl #32
  lsr x2, x14, #32
  orr x23, x2, x1, lsl #32
  lsr x22, x1, #32
  ldp x12, x4, [sp, #128]
  ldp x20, x11, [sp, #48]
  umulh x9, x4, x20
  ldp x17, x8, [sp, #96]
  mul x0, x17, x20
  mul x26, x8, x20
  ldp x7, x24, [sp, #112]
  mul x14, x7, x20
  mul x2, x24, x20
  mul x1, x12, x20
  str x0, [sp, #736]
  mul x0, x4, x20
  subs x16, x16, x10
  sbcs x10, x10, x19
  sbcs x19, x19, x23
  sbcs x23, x23, x22
  sbc x22, x22, xzr
  str x16, [sp, #720]
  umulh x16, x17, x20
  adds x26, x26, x16
  umulh x16, x8, x20
  adcs x14, x14, x16
  umulh x16, x7, x20
  adcs x2, x2, x16
  umulh x16, x24, x20
  adcs x1, x1, x16
  umulh x16, x12, x20
  adcs x20, x0, x16
  adc x0, x9, xzr
  adds x16, x19, x3
  adcs x9, x23, x25
  adc x19, x22, xzr
  adds x3, x15, x10
  adcs x23, x28, x16
  adcs x25, x30, x9
  adcs x22, x5, x19
  adcs x15, x13, x29
  adc x10, xzr, xzr
  umulh x28, x4, x11
  mul x16, x17, x11
  adds x30, x26, x16
  mul x9, x8, x11
  adcs x5, x14, x9
  mul x19, x7, x11
  adcs x13, x2, x19
  mul x29, x24, x11
  adcs x26, x1, x29
  mul x16, x12, x11
  adcs x14, x20, x16
  mul x9, x4, x11
  adcs x2, x0, x9
  adc x19, x28, xzr
  adds x1, x6, x25
  adcs x29, x27, x22
  adcs x20, x21, x15
  ldr x16, [sp, #720]
  adcs x0, x16, x22
  adcs x9, x3, x15
  adc x28, x10, xzr
  lsl x6, x25, #32
  lsr x27, x25, #32
  orr x21, x27, x22, lsl #32
  lsr x16, x22, #32
  orr x3, x16, x15, lsl #32
  lsr x27, x15, #32
  orr x22, x27, x10, lsl #32
  umulh x16, x17, x11
  adds x15, x5, x16
  umulh x27, x8, x11
  adcs x5, x13, x27
  umulh x16, x7, x11
  adcs x13, x26, x16
  umulh x27, x24, x11
  adcs x26, x14, x27
  umulh x16, x12, x11
  adcs x14, x2, x16
  adc x27, x19, xzr
  subs x11, x1, x6
  sbcs x2, x6, x21
  sbcs x16, x21, x3
  sbcs x19, x3, x22
  sbc x1, x22, xzr
  adds x6, x16, x25
  adcs x21, x19, x10
  adc x3, x1, xzr
  ldp x22, x16, [sp, #64]
  umulh x25, x4, x22
  mul x19, x17, x22
  adds x10, x15, x19
  mul x1, x8, x22
  adcs x15, x5, x1
  mul x19, x7, x22
  adcs x5, x13, x19
  mul x1, x24, x22
  adcs x13, x26, x1
  mul x19, x12, x22
  adcs x26, x14, x19
  mul x1, x4, x22
  adcs x14, x27, x1
  adc x19, x25, xzr
  adds x27, x29, x2
  adcs x1, x20, x6
  adcs x25, x0, x21
  adcs x29, x9, x3
  adcs x2, x23, x28
  csinv x20, xzr, xzr, cs
  lsr x6, x20, #32
  sub x0, xzr, x6
  lsr x21, x20, #63
  umulh x9, x17, x22
  adds x3, x15, x9
  umulh x23, x8, x22
  adcs x28, x5, x23
  umulh x20, x7, x22
  adcs x15, x13, x20
  umulh x9, x24, x22
  adcs x5, x26, x9
  umulh x23, x12, x22
  adcs x13, x14, x23
  adc x20, x19, xzr
  subs x26, x11, x0
  sbcs x9, x27, x6
  sbcs x22, x1, x21
  sbcs x14, x25, xzr
  sbcs x23, x29, xzr
  sbc x19, x2, xzr
  stp x26, x9, [sp, #0]
  stp x22, x14, [sp, #16]
  stp x23, x19, [sp, #32]
  umulh x11, x4, x16
  mul x0, x17, x16
  adds x27, x3, x0
  mul x6, x8, x16
  adcs x1, x28, x6
  mul x21, x7, x16
  adcs x25, x15, x21
  mul x29, x24, x16
  adcs x2, x5, x29
  mul x3, x12, x16
  adcs x0, x13, x3
  mul x28, x4, x16
  adcs x6, x20, x28
  adc x15, x11, xzr
  umulh x21, x17, x16
  adds x5, x1, x21
  umulh x29, x8, x16
  adcs x13, x25, x29
  umulh x3, x7, x16
  adcs x20, x2, x3
  umulh x28, x24, x16
  adcs x11, x0, x28
  umulh x1, x12, x16
  adcs x21, x6, x1
  adc x25, x15, xzr
  ldp x29, x2, [sp, #80]
  umulh x3, x4, x29
  mul x0, x17, x29
  adds x28, x5, x0
  mul x16, x8, x29
  adcs x6, x13, x16
  mul x1, x7, x29
  adcs x15, x20, x1
  mul x5, x24, x29
  adcs x0, x11, x5
  mul x13, x12, x29
  adcs x16, x21, x13
  mul x20, x4, x29
  adcs x1, x25, x20
  adc x11, x3, xzr
  umulh x5, x17, x29
  adds x21, x6, x5
  umulh x13, x8, x29
  adcs x25, x15, x13
  umulh x20, x7, x29
  adcs x3, x0, x20
  umulh x6, x24, x29
  adcs x5, x16, x6
  umulh x15, x12, x29
  adcs x13, x1, x15
  adc x0, x11, xzr
  umulh x20, x4, x2
  mul x16, x17, x2
  adds x6, x21, x16
  mul x29, x8, x2
  adcs x1, x25, x29
  mul x15, x7, x2
  adcs x11, x3, x15
  mul x21, x24, x2
  adcs x16, x5, x21
  mul x25, x12, x2
  adcs x29, x13, x25
  mul x3, x4, x2
  adcs x15, x0, x3
  adc x5, x20, xzr
  umulh x21, x17, x2
  adds x13, x1, x21
  umulh x25, x8, x2
  adcs x4, x11, x25
  umulh x0, x7, x2
  adcs x3, x16, x0
  umulh x20, x24, x2
  adcs x17, x29, x20
  umulh x1, x12, x2
  adcs x21, x15, x1
  adc x8, x5, xzr
  mov x11, #0x1
  adds x25, x27, x17
  adcs x7, x28, x21
  adcs x16, x6, x8
  adcs x0, x13, x21
  adcs x24, x4, x8
  adc x29, xzr, xzr
  lsl x20, x17, #32
  lsr x12, x17, #32
  orr x2, x12, x21, lsl #32
  lsr x15, x21, #32
  orr x1, x15, x8, lsl #32
  lsr x5, x8, #32
  ldp x27, x28, [sp, #336]
  adds x6, x26, x27
  adcs x13, x9, x28
  ldp x4, x12, [sp, #352]
  adcs x21, x22, x4
  adcs x15, x14, x12
  ldp x8, x26, [sp, #368]
  adcs x27, x23, x8
  adcs x9, x19, x26
  csinv x28, xzr, xzr, cc
  lsr x22, x28, #32
  sub x4, xzr, x22
  lsr x14, x28, #63
  adds x12, x6, x4
  adcs x23, x13, x22
  adcs x8, x21, x14
  adcs x19, x15, xzr
  adcs x26, x27, xzr
  adc x28, x9, xzr
  str x12, [sp, #1216]
  str x23, [sp, #1224]
  str x8, [sp, #1232]
  str x19, [sp, #1240]
  str x26, [sp, #1248]
  str x28, [sp, #1256]
  subs x6, x25, x20
  sbcs x4, x20, x2
  sbcs x13, x2, x1
  sbcs x22, x1, x5
  sbc x21, x5, xzr
  ldp x14, x15, [sp, #304]
  mul x27, x14, x15
  umulh x9, x14, x15
  adds x25, x13, x17
  adcs x20, x22, x11
  adc x2, x21, xzr
  ldp x1, x5, [sp, #288]
  mul x13, x5, x15
  umulh x17, x5, x15
  adds x22, x27, x17
  ldp x11, x21, [sp, #320]
  mul x27, x14, x11
  adcs x17, x9, x27
  umulh x9, x14, x11
  adc x27, xzr, x9
  adds x9, x7, x4
  adcs x7, x16, x25
  adcs x4, x0, x20
  adcs x16, x24, x2
  adcs x25, x3, x29
  adc x0, xzr, xzr
  mul x20, x5, x14
  umulh x24, x5, x14
  adds x2, x13, x24
  mul x3, x5, x11
  adcs x29, x22, x3
  umulh x13, x5, x11
  adcs x24, x17, x13
  mul x22, x15, x11
  adcs x3, x27, x22
  umulh x17, x15, x11
  adc x13, xzr, x17
  ldr x27, [sp, #736]
  adds x22, x27, x4
  adcs x17, x30, x16
  adcs x27, x10, x25
  adcs x30, x6, x16
  adcs x10, x9, x25
  adc x6, x0, xzr
  lsl x9, x4, #32
  str x28, [sp, #704]
  lsr x28, x4, #32
  orr x28, x28, x16, lsl #32
  lsr x16, x16, #32
  orr x16, x16, x25, lsl #32
  lsr x25, x25, #32
  orr x25, x25, x0, lsl #32
  str x26, [sp, #688]
  mul x26, x1, x14
  str x19, [sp, #656]
  umulh x19, x1, x14
  adds x20, x20, x19
  mul x19, x1, x11
  adcs x2, x2, x19
  umulh x19, x1, x11
  adcs x29, x29, x19
  mul x19, x5, x21
  adcs x24, x24, x19
  umulh x19, x5, x21
  adcs x3, x3, x19
  mul x19, x15, x21
  adcs x13, x13, x19
  umulh x19, x15, x21
  adc x19, xzr, x19
  subs x22, x22, x9
  sbcs x9, x9, x28
  sbcs x28, x28, x16
  sbcs x16, x16, x25
  sbc x25, x25, xzr
  str x8, [sp, #672]
  mul x8, x1, x5
  umulh x5, x1, x5
  adds x26, x26, x5
  mul x5, x1, x15
  adcs x20, x20, x5
  umulh x5, x1, x15
  adcs x15, x2, x5
  mul x2, x1, x21
  adcs x5, x29, x2
  umulh x29, x1, x21
  adcs x2, x24, x29
  mul x1, x14, x21
  adcs x24, x3, x1
  umulh x29, x14, x21
  adcs x3, x13, x29
  mul x1, x11, x21
  adcs x14, x19, x1
  umulh x13, x11, x21
  adc x29, xzr, x13
  adds x19, x28, x4
  adcs x1, x16, x0
  adc x11, x25, xzr
  ldp x21, x13, [sp, #176]
  umulh x28, x13, x12
  ldp x4, x16, [sp, #144]
  mul x0, x4, x12
  mul x25, x16, x12
  str x0, [sp, #720]
  str x29, [sp, #736]
  ldp x0, x29, [sp, #160]
  str x14, [sp, #752]
  mul x14, x0, x12
  str x3, [sp, #768]
  mul x3, x29, x12
  str x24, [sp, #784]
  mul x24, x21, x12
  str x2, [sp, #800]
  mul x2, x13, x12
  str x5, [sp, #816]
  umulh x5, x4, x12
  adds x25, x25, x5
  umulh x5, x16, x12
  adcs x14, x14, x5
  umulh x5, x0, x12
  adcs x3, x3, x5
  umulh x5, x29, x12
  adcs x24, x24, x5
  umulh x5, x21, x12
  adcs x12, x2, x5
  adc x2, x28, xzr
  adds x5, x17, x9
  adcs x28, x27, x19
  adcs x17, x30, x1
  adcs x9, x10, x11
  adcs x27, x7, x6
  csinv x19, xzr, xzr, cs
  lsr x30, x19, #32
  sub x1, xzr, x30
  lsr x10, x19, #63
  umulh x11, x13, x23
  mul x7, x4, x23
  adds x6, x25, x7
  mul x19, x16, x23
  adcs x25, x14, x19
  mul x7, x0, x23
  adcs x14, x3, x7
  mul x19, x29, x23
  adcs x3, x24, x19
  mul x7, x21, x23
  adcs x24, x12, x7
  mul x19, x13, x23
  adcs x12, x2, x19
  adc x7, x11, xzr
  subs x2, x22, x1
  sbcs x19, x5, x30
  sbcs x11, x28, x10
  sbcs x22, x17, xzr
  sbcs x1, x9, xzr
  sbc x5, x27, xzr
  stp x2, x19, [sp, #96]
  stp x11, x22, [sp, #112]
  stp x1, x5, [sp, #128]
  umulh x30, x4, x23
  adds x28, x25, x30
  umulh x10, x16, x23
  adcs x17, x14, x10
  umulh x9, x0, x23
  adcs x27, x3, x9
  umulh x2, x29, x23
  adcs x19, x24, x2
  umulh x11, x21, x23
  adcs x22, x12, x11
  adc x1, x7, xzr
  ldr x5, [sp, #672]
  umulh x25, x13, x5
  mul x30, x4, x5
  adds x14, x28, x30
  mul x10, x16, x5
  adcs x3, x17, x10
  mul x9, x0, x5
  adcs x24, x27, x9
  mul x2, x29, x5
  adcs x23, x19, x2
  mul x12, x21, x5
  adcs x11, x22, x12
  mul x7, x13, x5
  adcs x28, x1, x7
  adc x30, x25, xzr
  umulh x17, x4, x5
  adds x10, x3, x17
  umulh x27, x16, x5
  adcs x9, x24, x27
  umulh x19, x0, x5
  adcs x2, x23, x19
  umulh x22, x29, x5
  adcs x12, x11, x22
  umulh x1, x21, x5
  adcs x7, x28, x1
  adc x25, x30, xzr
  ldr x3, [sp, #656]
  umulh x17, x13, x3
  mul x24, x4, x3
  adds x27, x10, x24
  mul x23, x16, x3
  adcs x19, x9, x23
  mul x11, x0, x3
  adcs x22, x2, x11
  mul x5, x29, x3
  adcs x28, x12, x5
  mul x1, x21, x3
  adcs x30, x7, x1
  mul x10, x13, x3
  adcs x24, x25, x10
  adc x9, x17, xzr
  umulh x23, x4, x3
  adds x2, x19, x23
  umulh x11, x16, x3
  adcs x12, x22, x11
  umulh x5, x0, x3
  adcs x7, x28, x5
  umulh x1, x29, x3
  adcs x25, x30, x1
  umulh x10, x21, x3
  adcs x17, x24, x10
  adc x19, x9, xzr
  ldr x23, [sp, #688]
  umulh x22, x13, x23
  mul x11, x4, x23
  adds x28, x2, x11
  mul x5, x16, x23
  adcs x30, x12, x5
  mul x1, x0, x23
  adcs x3, x7, x1
  mul x24, x29, x23
  adcs x10, x25, x24
  mul x9, x21, x23
  adcs x2, x17, x9
  mul x11, x13, x23
  adcs x12, x19, x11
  adc x5, x22, xzr
  umulh x7, x4, x23
  adds x1, x30, x7
  umulh x25, x16, x23
  adcs x24, x3, x25
  umulh x17, x0, x23
  adcs x9, x10, x17
  umulh x19, x29, x23
  adcs x11, x2, x19
  umulh x22, x21, x23
  adcs x30, x12, x22
  adc x7, x5, xzr
  ldr x3, [sp, #704]
  umulh x25, x13, x3
  mul x10, x4, x3
  adds x17, x1, x10
  mul x2, x16, x3
  adcs x19, x24, x2
  mul x23, x0, x3
  adcs x12, x9, x23
  mul x22, x29, x3
  adcs x5, x11, x22
  mul x1, x21, x3
  adcs x10, x30, x1
  mul x24, x13, x3
  adcs x2, x7, x24
  adc x9, x25, xzr
  umulh x23, x4, x3
  adds x11, x19, x23
  umulh x22, x16, x3
  adcs x30, x12, x22
  umulh x1, x0, x3
  adcs x13, x5, x1
  umulh x7, x29, x3
  adcs x24, x10, x7
  umulh x25, x21, x3
  adcs x4, x2, x25
  adc x19, x9, xzr
  adds x23, x8, x6
  adcs x16, x26, x14
  adcs x12, x20, x27
  adcs x22, x15, x28
  ldr x0, [sp, #816]
  adcs x5, x0, x17
  ldr x1, [sp, #800]
  adcs x29, x1, x11
  ldr x10, [sp, #784]
  adcs x7, x10, x30
  ldr x21, [sp, #768]
  adcs x3, x21, x13
  ldr x2, [sp, #752]
  adcs x25, x2, x24
  ldr x9, [sp, #736]
  adcs x8, x9, x4
  adcs x6, xzr, x19
  adc x26, xzr, xzr
  lsr x14, x6, #63
  orr x20, x14, x26, lsl #1
  ldr x27, [sp, #720]
  lsl x15, x27, #1
  ldp x28, x0, [sp, #288]
  mul x17, x28, x28
  adds x1, x15, x17
  lsr x11, x27, #63
  orr x10, x11, x23, lsl #1
  umulh x30, x28, x28
  adcs x21, x10, x30
  lsr x13, x23, #63
  orr x2, x13, x16, lsl #1
  mul x24, x0, x0
  adcs x9, x2, x24
  lsr x4, x16, #63
  orr x19, x4, x12, lsl #1
  umulh x14, x0, x0
  adcs x26, x19, x14
  lsr x15, x12, #63
  orr x17, x15, x22, lsl #1
  ldp x27, x11, [sp, #304]
  mul x28, x27, x27
  adcs x10, x17, x28
  lsr x30, x22, #63
  orr x23, x30, x5, lsl #1
  umulh x13, x27, x27
  adcs x2, x23, x13
  lsr x24, x5, #63
  orr x16, x24, x29, lsl #1
  mul x4, x11, x11
  adcs x0, x16, x4
  lsr x19, x29, #63
  orr x14, x19, x7, lsl #1
  umulh x12, x11, x11
  adcs x15, x14, x12
  lsr x17, x7, #63
  orr x28, x17, x3, lsl #1
  ldp x22, x30, [sp, #320]
  mul x27, x22, x22
  adcs x23, x28, x27
  lsr x13, x3, #63
  orr x5, x13, x25, lsl #1
  umulh x24, x22, x22
  adcs x16, x5, x24
  lsr x4, x25, #63
  orr x29, x4, x8, lsl #1
  mul x19, x30, x30
  adcs x11, x29, x19
  lsr x14, x8, #63
  orr x12, x14, x6, lsl #1
  umulh x7, x30, x30
  adcs x17, x12, x7
  adc x28, x20, xzr
  add x27, x28, #1
  adds x3, x26, x16
  adcs x13, x10, x11
  adcs x22, x2, x17
  adcs x5, x0, x11
  adcs x24, x15, x17
  adc x25, x28, xzr
  lsl x4, x16, #32
  lsr x29, x16, #32
  orr x19, x29, x11, lsl #32
  lsr x8, x11, #32
  orr x14, x8, x17, lsl #32
  lsr x6, x17, #32
  orr x30, x6, x28, lsl #32
  subs x12, x3, x4
  sbcs x7, x4, x19
  sbcs x20, x19, x14
  sbcs x26, x14, x30
  sbc x10, x30, xzr
  adds x2, x20, x16
  adcs x0, x26, x27
  adc x15, x10, xzr
  adds x29, x13, x7
  adcs x11, x22, x2
  adcs x8, x5, x0
  adcs x17, x24, x15
  adcs x6, x23, x25
  adc x28, xzr, xzr
  adds x3, x1, x8
  adcs x4, x21, x17
  adcs x19, x9, x6
  adcs x14, x12, x17
  adcs x30, x29, x6
  adc x20, x28, xzr
  lsl x16, x8, #32
  lsr x26, x8, #32
  orr x27, x26, x17, lsl #32
  lsr x10, x17, #32
  orr x13, x10, x6, lsl #32
  lsr x7, x6, #32
  orr x22, x7, x28, lsl #32
  subs x2, x3, x16
  sbcs x5, x16, x27
  sbcs x0, x27, x13
  sbcs x24, x13, x22
  sbc x15, x22, xzr
  adds x23, x0, x8
  adcs x25, x24, x28
  adc x1, x15, xzr
  adds x21, x4, x5
  adcs x9, x19, x23
  adcs x12, x14, x25
  adcs x29, x30, x1
  adcs x26, x11, x20
  csinv x17, xzr, xzr, cs
  lsr x10, x17, #32
  sub x6, xzr, x10
  lsr x7, x17, #63
  subs x3, x2, x6
  sbcs x16, x21, x10
  sbcs x27, x9, x7
  sbcs x13, x12, xzr
  sbcs x22, x29, xzr
  sbc x0, x26, xzr
  stp x3, x16, [sp, #48]
  stp x27, x13, [sp, #64]
  stp x22, x0, [sp, #80]
Lm_times384_twice_end:
  ldr x1, [sp, #632]
  sub x1, x1, #1
  cbnz x1, Lm_times384_double
Lm_times384_add:
  ldp x2, x4, [sp, #112]
  mul x5, x2, x4
  umulh x6, x2, x4
  ldp x7, x8, [sp, #96]
  mul x9, x8, x4
  umulh x10, x8, x4
  adds x11, x5, x10
  ldp x12, x13, [sp, #128]
  mul x14, x2, x12
  adcs x15, x6, x14
  umulh x16, x2, x12
  adc x17, xzr, x16
  mul x19, x8, x2
  umulh x20, x8, x2
  adds x21, x9, x20
  mul x22, x8, x12
  adcs x23, x11, x22
  umulh x24, x8, x12
  adcs x25, x15, x24
  mul x26, x4, x12
  adcs x30, x17, x26
  umulh x0, x4, x12
  adc x1, xzr, x0
  mul x3, x7, x2
  umulh x27, x7, x2
  adds x28, x19, x27
  mul x29, x7, x12
  adcs x5, x21, x29
  umulh x10, x7, x12
  adcs x6, x23, x10
  mul x14, x8, x13
  adcs x16, x25, x14
  umulh x9, x8, x13
  adcs x20, x30, x9
  mul x11, x4, x13
  adcs x22, x1, x11
  umulh x15, x4, x13
  adc x24, xzr, x15
  mul x17, x7, x8
  umulh x26, x7, x8
  adds x0, x3, x26
  mul x19, x7, x4
  adcs x27, x28, x19
  umulh x21, x7, x4
  adcs x29, x5, x21
  mul x23, x7, x13
  adcs x10, x6, x23
  umulh x25, x7, x13
  adcs x14, x16, x25
  mul x30, x2, x13
  adcs x9, x20, x30
  umulh x1, x2, x13
  adcs x11, x22, x1
  mul x15, x12, x13
  adcs x3, x24, x15
  umulh x26, x12, x13
  adc x28, xzr, x26
  mul x19, x7, x7
  lsl x5, x17, #1
  umulh x21, x7, x7
  adds x6, x5, x21
  lsr x23, x17, #63
  orr x16, x23, x0, lsl #1
  mul x25, x8, x8
  adcs x20, x16, x25
  lsr x30, x0, #63
  orr x22, x30, x27, lsl #1
  umulh x1, x8, x8
  adcs x24, x22, x1
  lsr x15, x27, #63
  orr x26, x15, x29, lsl #1
  mul x7, x2, x2
  adcs x5, x26, x7
  lsr x21, x29, #63
  orr x17, x21, x10, lsl #1
  umulh x23, x2, x2
  adcs x16, x17, x23
  lsr x25, x10, #63
  orr x0, x25, x14, lsl #1
  mul x30, x4, x4
  adcs x8, x0, x30
  lsr x22, x14, #63
  orr x1, x22, x9, lsl #1
  umulh x27, x4, x4
  adcs x15, x1, x27
  lsr x26, x9, #63
  orr x7, x26, x11, lsl #1
  mul x29, x12, x12
  adcs x21, x7, x29
  lsr x2, x11, #63
  orr x17, x2, x3, lsl #1
  umulh x23, x12, x12
  adcs x10, x17, x23
  lsr x25, x3, #63
  orr x0, x25, x28, lsl #1
  mul x30, x13, x13
  adcs x14, x0, x30
  lsr x22, x28, #63
  umulh x4, x13, x13
  adc x1, x22, x4
  mov x27, #0x1
  adds x9, x24, x10
  adcs x26, x5, x14
  adcs x7, x16, x1
  adcs x29, x8, x14
  adcs x11, x15, x1
  adc x2, xzr, xzr
  lsl x12, x10, #32
  lsr x17, x10, #32
  orr x23, x17, x14, lsl #32
  lsr x3, x14, #32
  orr x25, x3, x1, lsl #32
  lsr x0, x1, #32
  subs x30, x9, x12
  sbcs x28, x12, x23
  sbcs x13, x23, x25
  sbcs x22, x25, x0
  sbc x4, x0, xzr
  adds x24, x13, x10
  adcs x5, x22, x27
  adc x16, x4, xzr
  adds x8, x26, x28
  adcs x15, x7, x24
  adcs x17, x29, x5
  adcs x14, x11, x16
  adcs x3, x21, x2
  adc x1, xzr, xzr
  adds x9, x19, x17
  adcs x12, x6, x14
  adcs x23, x20, x3
  adcs x25, x30, x14
  adcs x0, x8, x3
  adc x13, x1, xzr
  lsl x10, x17, #32
  lsr x22, x17, #32
  orr x27, x22, x14, lsl #32
  lsr x4, x14, #32
  orr x26, x4, x3, lsl #32
  lsr x28, x3, #32
  orr x7, x28, x1, lsl #32
  subs x24, x9, x10
  sbcs x29, x10, x27
  sbcs x5, x27, x26
  sbcs x11, x26, x7
  sbc x16, x7, xzr
  adds x21, x5, x17
  adcs x2, x11, x1
  adc x19, x16, xzr
  adds x6, x12, x29
  adcs x20, x23, x21
  adcs x30, x25, x2
  adcs x8, x0, x19
  adcs x22, x15, x13
  csinv x14, xzr, xzr, cs
  lsr x4, x14, #32
  sub x3, xzr, x4
  lsr x28, x14, #63
  subs x9, x24, x3
  sbcs x10, x6, x4
  sbcs x27, x20, x28
  sbcs x26, x30, xzr
  sbcs x7, x8, xzr
  sbc x5, x22, xzr
  stp x9, x10, [sp, #288]
  stp x27, x26, [sp, #304]
  stp x7, x5, [sp, #320]
  ldr x17, [sp, #624]
  ldp x11, x1, [x17, #0]
  umulh x16, x5, x11
  mul x12, x9, x11
  mul x29, x10, x11
  mul x23, x27, x11
  mul x21, x26, x11
  mul x25, x7, x11
  mul x2, x5, x11
  umulh x0, x9, x11
  adds x19, x29, x0
  umulh x15, x10, x11
  adcs x13, x23, x15
  umulh x14, x27, x11
  adcs x24, x21, x14
  umulh x3, x26, x11
  adcs x6, x25, x3
  umulh x4, x7, x11
  adcs x20, x2, x4
  adc x28, x16, xzr
  umulh x30, x5, x1
  mul x8, x9, x1
  adds x22, x19, x8
  mul x29, x10, x1
  adcs x0, x13, x29
  mul x23, x27, x1
  adcs x15, x24, x23
  mul x21, x26, x1
  adcs x14, x6, x21
  mul x25, x7, x1
  adcs x3, x20, x25
  mul x11, x5, x1
  adcs x2, x28, x11
  adc x4, x30, xzr
  umulh x16, x9, x1
  adds x19, x0, x16
  umulh x8, x10, x1
  adcs x13, x15, x8
  umulh x29, x27, x1
  adcs x24, x14, x29
  umulh x23, x26, x1
  adcs x6, x3, x23
  umulh x21, x7, x1
  adcs x20, x2, x21
  adc x25, x4, xzr
  ldp x28, x11, [x17, #16]
  umulh x30, x5, x28
  mul x0, x9, x28
  adds x16, x19, x0
  mul x15, x10, x28
  adcs x8, x13, x15
  mul x14, x27, x28
  adcs x29, x24, x14
  mul x3, x26, x28
  adcs x23, x6, x3
  mul x1, x7, x28
  adcs x2, x20, x1
  mul x21, x5, x28
  adcs x4, x25, x21
  adc x19, x30, xzr
  umulh x0, x9, x28
  adds x13, x8, x0
  umulh x15, x10, x28
  adcs x24, x29, x15
  umulh x14, x27, x28
  adcs x6, x23, x14
  umulh x3, x26, x28
  adcs x20, x2, x3
  umulh x1, x7, x28
  adcs x25, x4, x1
  adc x21, x19, xzr
  umulh x30, x5, x11
  mul x8, x9, x11
  adds x0, x13, x8
  mul x29, x10, x11
  adcs x15, x24, x29
  mul x23, x27, x11
  adcs x14, x6, x23
  mul x2, x26, x11
  adcs x3, x20, x2
  mul x28, x7, x11
  adcs x4, x25, x28
  mul x1, x5, x11
  adcs x19, x21, x1
  adc x13, x30, xzr
  umulh x8, x9, x11
  adds x24, x15, x8
  umulh x29, x10, x11
  adcs x6, x14, x29
  umulh x23, x27, x11
  adcs x20, x3, x23
  umulh x2, x26, x11
  adcs x25, x4, x2
  umulh x28, x7, x11
  adcs x21, x19, x28
  adc x1, x13, xzr
  ldp x30, x15, [x17, #32]
  umulh x8, x5, x30
  mul x14, x9, x30
  adds x29, x24, x14
  mul x3, x10, x30
  adcs x23, x6, x3
  mul x4, x27, x30
  adcs x2, x20, x4
  mul x11, x26, x30
  adcs x19, x25, x11
  mul x28, x7, x30
  adcs x13, x21, x28
  mul x17, x5, x30
  adcs x24, x1, x17
  adc x14, x8, xzr
  umulh x6, x9, x30
  adds x3, x23, x6
  umulh x20, x10, x30
  adcs x4, x2, x20
  umulh x25, x27, x30
  adcs x11, x19, x25
  umulh x21, x26, x30
  adcs x28, x13, x21
  umulh x1, x7, x30
  adcs x17, x24, x1
  adc x8, x14, xzr
  umulh x23, x5, x15
  mul x6, x9, x15
  adds x2, x3, x6
  mul x20, x10, x15
  adcs x19, x4, x20
  mul x25, x27, x15
  adcs x13, x11, x25
  mul x21, x26, x15
  adcs x30, x28, x21
  mul x24, x7, x15
  adcs x1, x17, x24
  mul x14, x5, x15
  adcs x3, x8, x14
  adc x6, x23, xzr
  umulh x4, x9, x15
  adds x20, x19, x4
  umulh x11, x10, x15
  adcs x25, x13, x11
  umulh x28, x27, x15
  adcs x21, x30, x28
  umulh x17, x26, x15
  adcs x24, x1, x17
  umulh x5, x7, x15
  adcs x8, x3, x5
  adc x14, x6, xzr
  mov x23, #0x1
  ldp x9, x19, [sp, #0]
  subs x4, x12, x9
  sbcs x10, x22, x19
  ldp x13, x11, [sp, #16]
  sbcs x27, x16, x13
  sbcs x30, x0, x11
  ldp x28, x26, [sp, #32]
  sbcs x1, x29, x28
  sbcs x17, x2, x26
  sbc x7, x23, xzr
  adds x15, x30, x24
  adcs x3, x1, x8
  adcs x5, x17, x14
  adcs x6, x20, x8
  adcs x12, x25, x14
  adc x9, xzr, xzr
  lsl x22, x24, #32
  lsr x19, x24, #32
  orr x16, x19, x8, lsl #32
  lsr x13, x8, #32
  orr x0, x13, x14, lsl #32
  lsr x11, x14, #32
  ldp x29, x28, [sp, #128]
  ldp x2, x26, [sp, #288]
  umulh x23, x28, x2
  ldp x30, x1, [sp, #96]
  mul x17, x30, x2
  mul x20, x1, x2
  ldp x25, x19, [sp, #112]
  mul x8, x25, x2
  mul x13, x19, x2
  mul x14, x29, x2
  str x17, [sp, #656]
  mul x17, x28, x2
  subs x15, x15, x22
  sbcs x22, x22, x16
  sbcs x16, x16, x0
  sbcs x0, x0, x11
  sbc x11, x11, xzr
  str x15, [sp, #672]
  umulh x15, x30, x2
  adds x20, x20, x15
  umulh x15, x1, x2
  adcs x8, x8, x15
  umulh x15, x25, x2
  adcs x13, x13, x15
  umulh x15, x19, x2
  adcs x14, x14, x15
  umulh x15, x29, x2
  adcs x2, x17, x15
  adc x17, x23, xzr
  adds x15, x16, x24
  adcs x23, x0, x7
  adc x16, x11, xzr
  adds x24, x3, x22
  adcs x0, x5, x15
  adcs x7, x6, x23
  adcs x11, x12, x16
  adcs x3, x21, x9
  adc x22, xzr, xzr
  umulh x5, x28, x26
  mul x15, x30, x26
  adds x6, x20, x15
  mul x23, x1, x26
  adcs x12, x8, x23
  mul x16, x25, x26
  adcs x21, x13, x16
  mul x9, x19, x26
  adcs x20, x14, x9
  mul x15, x29, x26
  adcs x8, x2, x15
  mul x23, x28, x26
  adcs x13, x17, x23
  adc x16, x5, xzr
  adds x14, x4, x7
  adcs x9, x10, x11
  adcs x2, x27, x3
  ldr x15, [sp, #672]
  adcs x17, x15, x11
  adcs x23, x24, x3
  adc x5, x22, xzr
  lsl x4, x7, #32
  lsr x10, x7, #32
  orr x27, x10, x11, lsl #32
  lsr x15, x11, #32
  orr x24, x15, x3, lsl #32
  lsr x10, x3, #32
  orr x11, x10, x22, lsl #32
  umulh x15, x30, x26
  adds x3, x12, x15
  umulh x10, x1, x26
  adcs x12, x21, x10
  umulh x15, x25, x26
  adcs x21, x20, x15
  umulh x10, x19, x26
  adcs x20, x8, x10
  umulh x15, x29, x26
  adcs x8, x13, x15
  adc x10, x16, xzr
  subs x26, x14, x4
  sbcs x13, x4, x27
  sbcs x15, x27, x24
  sbcs x16, x24, x11
  sbc x14, x11, xzr
  adds x4, x15, x7
  adcs x27, x16, x22
  adc x24, x14, xzr
  ldp x11, x15, [sp, #304]
  umulh x7, x28, x11
  mul x16, x30, x11
  adds x22, x3, x16
  mul x14, x1, x11
  adcs x3, x12, x14
  mul x16, x25, x11
  adcs x12, x21, x16
  mul x14, x19, x11
  adcs x21, x20, x14
  mul x16, x29, x11
  adcs x20, x8, x16
  mul x14, x28, x11
  adcs x8, x10, x14
  adc x16, x7, xzr
  adds x10, x9, x13
  adcs x14, x2, x4
  adcs x7, x17, x27
  adcs x9, x23, x24
  adcs x13, x0, x5
  csinv x2, xzr, xzr, cs
  lsr x4, x2, #32
  sub x17, xzr, x4
  lsr x27, x2, #63
  umulh x23, x30, x11
  adds x24, x3, x23
  umulh x0, x1, x11
  adcs x5, x12, x0
  umulh x2, x25, x11
  adcs x3, x21, x2
  umulh x23, x19, x11
  adcs x12, x20, x23
  umulh x0, x29, x11
  adcs x21, x8, x0
  adc x2, x16, xzr
  subs x20, x26, x17
  sbcs x23, x10, x4
  sbcs x11, x14, x27
  sbcs x8, x7, xzr
  sbcs x0, x9, xzr
  sbc x16, x13, xzr
  stp x20, x23, [sp, #336]
  stp x11, x8, [sp, #352]
  stp x0, x16, [sp, #368]
  umulh x26, x28, x15
  mul x17, x30, x15
  adds x10, x24, x17
  mul x4, x1, x15
  adcs x14, x5, x4
  mul x27, x25, x15
  adcs x7, x3, x27
  mul x9, x19, x15
  adcs x13, x12, x9
  mul x24, x29, x15
  adcs x17, x21, x24
  mul x5, x28, x15
  adcs x4, x2, x5
  adc x3, x26, xzr
  umulh x27, x30, x15
  adds x12, x14, x27
  umulh x9, x1, x15
  adcs x21, x7, x9
  umulh x24, x25, x15
  adcs x2, x13, x24
  umulh x5, x19, x15
  adcs x26, x17, x5
  umulh x14, x29, x15
  adcs x27, x4, x14
  adc x7, x3, xzr
  ldp x9, x13, [sp, #320]
  umulh x24, x28, x9
  mul x17, x30, x9
  adds x5, x12, x17
  mul x15, x1, x9
  adcs x4, x21, x15
  mul x14, x25, x9
  adcs x3, x2, x14
  mul x12, x19, x9
  adcs x17, x26, x12
  mul x21, x29, x9
  adcs x15, x27, x21
  mul x2, x28, x9
  adcs x14, x7, x2
  adc x26, x24, xzr
  umulh x12, x30, x9
  adds x27, x4, x12
  umulh x21, x1, x9
  adcs x7, x3, x21
  umulh x2, x25, x9
  adcs x24, x17, x2
  umulh x4, x19, x9
  adcs x12, x15, x4
  umulh x3, x29, x9
  adcs x21, x14, x3
  adc x17, x26, xzr
  umulh x2, x28, x13
  mul x15, x30, x13
  adds x4, x27, x15
  mul x9, x1, x13
  adcs x14, x7, x9
  mul x3, x25, x13
  adcs x26, x24, x3
  mul x27, x19, x13
  adcs x15, x12, x27
  mul x7, x29, x13
  adcs x9, x21, x7
  mul x24, x28, x13
  adcs x3, x17, x24
  adc x12, x2, xzr
  umulh x27, x30, x13
  adds x21, x14, x27
  umulh x7, x1, x13
  adcs x28, x26, x7
  umulh x17, x25, x13
  adcs x24, x15, x17
  umulh x2, x19, x13
  adcs x30, x9, x2
  umulh x14, x29, x13
  adcs x27, x3, x14
  adc x1, x12, xzr
  mov x26, #0x1
  adds x7, x10, x30
  adcs x25, x5, x27
  adcs x15, x4, x1
  adcs x17, x21, x27
  adcs x19, x28, x1
  adc x9, xzr, xzr
  lsl x2, x30, #32
  lsr x29, x30, #32
  orr x13, x29, x27, lsl #32
  lsr x3, x27, #32
  orr x14, x3, x1, lsl #32
  lsr x12, x1, #32
  mul x10, x11, x8
  umulh x5, x11, x8
  subs x4, x7, x2
  sbcs x21, x2, x13
  sbcs x28, x13, x14
  sbcs x29, x14, x12
  sbc x27, x12, xzr
  adds x3, x28, x30
  adcs x1, x29, x26
  adc x7, x27, xzr
  adds x2, x25, x21
  adcs x13, x15, x3
  adcs x14, x17, x1
  adcs x12, x19, x7
  adcs x28, x24, x9
  adc x30, xzr, xzr
  mul x29, x23, x8
  umulh x26, x23, x8
  adds x27, x10, x26
  mul x25, x11, x0
  adcs x21, x5, x25
  umulh x15, x11, x0
  adc x3, xzr, x15
  ldr x17, [sp, #656]
  adds x1, x17, x14
  adcs x19, x6, x12
  adcs x7, x22, x28
  adcs x24, x4, x12
  adcs x9, x2, x28
  adc x10, x30, xzr
  lsl x26, x14, #32
  lsr x5, x14, #32
  orr x25, x5, x12, lsl #32
  lsr x15, x12, #32
  orr x17, x15, x28, lsl #32
  lsr x6, x28, #32
  orr x22, x6, x30, lsl #32
  subs x4, x1, x26
  sbcs x2, x26, x25
  sbcs x5, x25, x17
  sbcs x12, x17, x22
  sbc x15, x22, xzr
  adds x28, x5, x14
  adcs x6, x12, x30
  adc x1, x15, xzr
  mul x26, x23, x11
  umulh x25, x23, x11
  adds x17, x29, x25
  mul x22, x23, x0
  adcs x5, x27, x22
  umulh x14, x23, x0
  adcs x12, x21, x14
  mul x30, x8, x0
  adcs x15, x3, x30
  umulh x29, x8, x0
  adc x25, xzr, x29
  adds x27, x19, x2
  adcs x22, x7, x28
  adcs x21, x24, x6
  adcs x14, x9, x1
  adcs x3, x13, x10
  csinv x30, xzr, xzr, cs
  lsr x29, x30, #32
  sub x19, xzr, x29
  lsr x2, x30, #63
  subs x7, x4, x19
  sbcs x28, x27, x29
  sbcs x24, x22, x2
  sbcs x6, x21, xzr
  sbcs x9, x14, xzr
  sbc x1, x3, xzr
  mul x13, x20, x11
  umulh x10, x20, x11
  adds x30, x26, x10
  mul x4, x20, x0
  adcs x19, x17, x4
  umulh x27, x20, x0
  adcs x29, x5, x27
  mul x22, x23, x16
  adcs x2, x12, x22
  umulh x21, x23, x16
  adcs x14, x15, x21
  mul x3, x8, x16
  adcs x26, x25, x3
  umulh x10, x8, x16
  adc x17, xzr, x10
  mul x4, x20, x23
  umulh x5, x20, x23
  adds x27, x13, x5
  mul x12, x20, x8
  adcs x22, x30, x12
  umulh x15, x20, x8
  adcs x21, x19, x15
  mul x25, x20, x16
  adcs x3, x29, x25
  umulh x10, x20, x16
  adcs x13, x2, x10
  mul x5, x11, x16
  adcs x30, x14, x5
  umulh x12, x11, x16
  adcs x19, x26, x12
  mul x15, x0, x16
  adcs x29, x17, x15
  umulh x25, x0, x16
  adc x2, xzr, x25
  mul x10, x20, x20
  lsl x14, x4, #1
  umulh x5, x20, x20
  adds x26, x14, x5
  lsr x12, x4, #63
  orr x17, x12, x27, lsl #1
  mul x15, x23, x23
  adcs x25, x17, x15
  lsr x20, x27, #63
  orr x14, x20, x22, lsl #1
  umulh x5, x23, x23
  adcs x4, x14, x5
  lsr x12, x22, #63
  orr x17, x12, x21, lsl #1
  mul x15, x11, x11
  adcs x27, x17, x15
  lsr x20, x21, #63
  orr x23, x20, x3, lsl #1
  umulh x14, x11, x11
  adcs x5, x23, x14
  lsr x22, x3, #63
  orr x12, x22, x13, lsl #1
  mul x17, x8, x8
  adcs x15, x12, x17
  lsr x21, x13, #63
  orr x20, x21, x30, lsl #1
  umulh x11, x8, x8
  adcs x23, x20, x11
  lsr x14, x30, #63
  orr x3, x14, x19, lsl #1
  mul x22, x0, x0
  adcs x12, x3, x22
  lsr x17, x19, #63
  orr x13, x17, x29, lsl #1
  umulh x21, x0, x0
  adcs x8, x13, x21
  lsr x20, x29, #63
  orr x11, x20, x2, lsl #1
  mul x30, x16, x16
  adcs x14, x11, x30
  lsr x3, x2, #63
  umulh x22, x16, x16
  adc x19, x3, x22
  mov x17, #0x1
  adds x0, x4, x8
  adcs x13, x27, x14
  adcs x21, x5, x19
  adcs x29, x15, x14
  adcs x20, x23, x19
  adc x11, xzr, xzr
  lsl x30, x8, #32
  lsr x2, x8, #32
  orr x16, x2, x14, lsl #32
  lsr x3, x14, #32
  orr x22, x3, x19, lsl #32
  lsr x4, x19, #32
  ldr x27, [sp, #624]
  ldp x5, x15, [x27, #48]
  mov x23, #0xffffffff80000000
  subs x2, x5, x23
  mov x14, #0x800000007fffffff
  sbcs x3, x15, x14
  ldp x19, x5, [x27, #64]
  sbcs x23, x19, xzr
  sbcs x15, x5, xzr
  ldp x14, x19, [x27, #80]
  sbcs x5, x14, xzr
  sbc x27, x19, xzr
  subs x14, x0, x30
  sbcs x19, x30, x16
  sbcs x0, x16, x22
  sbcs x30, x22, x4
  sbc x16, x4, xzr
  umulh x22, x1, x2
  mul x4, x7, x2
  str x4, [sp, #672]
  mul x4, x28, x2
  str x27, [sp, #656]
  mul x27, x24, x2
  str x5, [sp, #688]
  mul x5, x6, x2
  str x15, [sp, #704]
  mul x15, x9, x2
  str x23, [sp, #720]
  mul x23, x1, x2
  adds x0, x0, x8
  adcs x8, x30, x17
  adc x30, x16, xzr
  umulh x17, x7, x2
  adds x16, x4, x17
  umulh x4, x28, x2
  adcs x17, x27, x4
  umulh x27, x24, x2
  adcs x4, x5, x27
  umulh x5, x6, x2
  adcs x27, x15, x5
  umulh x15, x9, x2
  adcs x5, x23, x15
  adc x2, x22, xzr
  adds x23, x13, x19
  adcs x15, x21, x0
  adcs x22, x29, x8
  adcs x13, x20, x30
  adcs x19, x12, x11
  adc x21, xzr, xzr
  umulh x0, x1, x3
  mul x29, x7, x3
  adds x8, x16, x29
  mul x20, x28, x3
  adcs x30, x17, x20
  mul x12, x24, x3
  adcs x11, x4, x12
  mul x16, x6, x3
  adcs x29, x27, x16
  mul x17, x9, x3
  adcs x20, x5, x17
  mul x4, x1, x3
  adcs x12, x2, x4
  adc x27, x0, xzr
  adds x16, x10, x22
  adcs x5, x26, x13
  adcs x17, x25, x19
  adcs x2, x14, x13
  adcs x4, x23, x19
  adc x0, x21, xzr
  lsl x10, x22, #32
  lsr x26, x22, #32
  orr x25, x26, x13, lsl #32
  lsr x14, x13, #32
  orr x23, x14, x19, lsl #32
  lsr x26, x19, #32
  orr x13, x26, x21, lsl #32
  subs x14, x16, x10
  sbcs x19, x10, x25
  sbcs x26, x25, x23
  sbcs x16, x23, x13
  sbc x10, x13, xzr
  umulh x25, x7, x3
  adds x23, x30, x25
  umulh x13, x28, x3
  adcs x30, x11, x13
  umulh x25, x24, x3
  adcs x11, x29, x25
  umulh x13, x6, x3
  adcs x29, x20, x13
  umulh x25, x9, x3
  adcs x20, x12, x25
  adc x13, x27, xzr
  adds x3, x26, x22
  adcs x12, x16, x21
  adc x25, x10, xzr
  ldr x27, [sp, #720]
  umulh x26, x1, x27
  mul x22, x7, x27
  adds x16, x23, x22
  mul x21, x28, x27
  adcs x10, x30, x21
  mul x23, x24, x27
  adcs x22, x11, x23
  mul x30, x6, x27
  adcs x21, x29, x30
  mul x11, x9, x27
  adcs x23, x20, x11
  mul x29, x1, x27
  adcs x30, x13, x29
  adc x20, x26, xzr
  adds x11, x5, x19
  adcs x13, x17, x3
  adcs x29, x2, x12
  adcs x26, x4, x25
  adcs x5, x15, x0
  csinv x19, xzr, xzr, cs
  lsr x17, x19, #32
  sub x3, xzr, x17
  lsr x2, x19, #63
  umulh x12, x7, x27
  adds x4, x10, x12
  umulh x25, x28, x27
  adcs x15, x22, x25
  umulh x0, x24, x27
  adcs x19, x21, x0
  umulh x10, x6, x27
  adcs x12, x23, x10
  umulh x22, x9, x27
  adcs x25, x30, x22
  adc x21, x20, xzr
  subs x0, x14, x3
  sbcs x23, x11, x17
  sbcs x10, x13, x2
  sbcs x27, x29, xzr
  sbcs x30, x26, xzr
  sbc x22, x5, xzr
  stp x0, x23, [sp, #384]
  stp x10, x27, [sp, #400]
  stp x30, x22, [sp, #416]
  ldr x20, [sp, #704]
  umulh x14, x1, x20
  mul x3, x7, x20
  adds x11, x4, x3
  mul x17, x28, x20
  adcs x13, x15, x17
  mul x2, x24, x20
  adcs x29, x19, x2
  mul x26, x6, x20
  adcs x5, x12, x26
  mul x4, x9, x20
  adcs x3, x25, x4
  mul x15, x1, x20
  adcs x17, x21, x15
  adc x19, x14, xzr
  umulh x2, x7, x20
  adds x12, x13, x2
  umulh x26, x28, x20
  adcs x25, x29, x26
  umulh x4, x24, x20
  adcs x21, x5, x4
  umulh x15, x6, x20
  adcs x14, x3, x15
  umulh x13, x9, x20
  adcs x2, x17, x13
  adc x29, x19, xzr
  ldr x26, [sp, #688]
  umulh x5, x1, x26
  mul x4, x7, x26
  adds x3, x12, x4
  mul x15, x28, x26
  adcs x20, x25, x15
  mul x17, x24, x26
  adcs x13, x21, x17
  mul x19, x6, x26
  adcs x12, x14, x19
  mul x4, x9, x26
  adcs x25, x2, x4
  mul x15, x1, x26
  adcs x21, x29, x15
  adc x17, x5, xzr
  umulh x14, x7, x26
  adds x19, x20, x14
  umulh x2, x28, x26
  adcs x4, x13, x2
  umulh x29, x24, x26
  adcs x15, x12, x29
  umulh x5, x6, x26
  adcs x20, x25, x5
  umulh x14, x9, x26
  adcs x13, x21, x14
  adc x2, x17, xzr
  ldr x12, [sp, #656]
  umulh x29, x1, x12
  mul x25, x7, x12
  adds x5, x19, x25
  mul x26, x28, x12
  adcs x21, x4, x26
  mul x14, x24, x12
  adcs x17, x15, x14
  mul x19, x6, x12
  adcs x25, x20, x19
  mul x4, x9, x12
  adcs x26, x13, x4
  mul x15, x1, x12
  adcs x14, x2, x15
  adc x20, x29, xzr
  umulh x19, x7, x12
  adds x13, x21, x19
  umulh x4, x28, x12
  adcs x1, x17, x4
  umulh x2, x24, x12
  adcs x15, x25, x2
  umulh x29, x6, x12
  adcs x7, x26, x29
  umulh x21, x9, x12
  adcs x19, x14, x21
  adc x28, x20, xzr
  mov x17, #0x1
  ldp x4, x24, [sp, #48]
  ldr x25, [sp, #672]
  subs x2, x25, x4
  sbcs x6, x8, x24
  ldp x26, x29, [sp, #64]
  sbcs x9, x16, x26
  sbcs x12, x11, x29
  ldp x14, x21, [sp, #80]
  sbcs x20, x3, x14
  sbcs x25, x5, x21
  sbc x4, x17, xzr
  adds x8, x12, x7
  adcs x24, x20, x19
  adcs x16, x25, x28
  adcs x26, x13, x19
  adcs x11, x1, x28
  adc x29, xzr, xzr
  lsl x3, x7, #32
  lsr x14, x7, #32
  orr x5, x14, x19, lsl #32
  lsr x21, x19, #32
  orr x17, x21, x28, lsl #32
  lsr x12, x28, #32
  ldp x20, x25, [sp, #32]
  umulh x13, x25, x0
  ldp x1, x14, [sp, #0]
  mul x19, x1, x0
  mul x21, x14, x0
  str x19, [sp, #720]
  ldp x28, x19, [sp, #16]
  str x22, [sp, #704]
  mul x22, x28, x0
  str x30, [sp, #688]
  mul x30, x19, x0
  str x27, [sp, #656]
  mul x27, x20, x0
  str x10, [sp, #672]
  mul x10, x25, x0
  subs x8, x8, x3
  sbcs x3, x3, x5
  sbcs x5, x5, x17
  sbcs x17, x17, x12
  sbc x12, x12, xzr
  str x8, [sp, #736]
  umulh x8, x1, x0
  adds x21, x21, x8
  umulh x8, x14, x0
  adcs x22, x22, x8
  umulh x8, x28, x0
  adcs x30, x30, x8
  umulh x8, x19, x0
  adcs x27, x27, x8
  umulh x8, x20, x0
  adcs x0, x10, x8
  adc x10, x13, xzr
  adds x8, x5, x7
  adcs x13, x17, x4
  adc x5, x12, xzr
  adds x7, x24, x3
  adcs x17, x16, x8
  adcs x4, x26, x13
  adcs x12, x11, x5
  adcs x24, x15, x29
  adc x3, xzr, xzr
  umulh x16, x25, x23
  mul x8, x1, x23
  adds x26, x21, x8
  mul x13, x14, x23
  adcs x11, x22, x13
  mul x5, x28, x23
  adcs x15, x30, x5
  mul x29, x19, x23
  adcs x21, x27, x29
  mul x8, x20, x23
  adcs x22, x0, x8
  mul x13, x25, x23
  adcs x30, x10, x13
  adc x5, x16, xzr
  adds x27, x2, x4
  adcs x29, x6, x12
  adcs x0, x9, x24
  ldr x8, [sp, #736]
  adcs x10, x8, x12
  adcs x13, x7, x24
  adc x16, x3, xzr
  lsl x2, x4, #32
  lsr x6, x4, #32
  orr x9, x6, x12, lsl #32
  lsr x8, x12, #32
  orr x7, x8, x24, lsl #32
  lsr x6, x24, #32
  orr x12, x6, x3, lsl #32
  umulh x8, x1, x23
  adds x24, x11, x8
  umulh x6, x14, x23
  adcs x11, x15, x6
  umulh x8, x28, x23
  adcs x15, x21, x8
  umulh x6, x19, x23
  adcs x21, x22, x6
  umulh x8, x20, x23
  adcs x22, x30, x8
  adc x6, x5, xzr
  subs x23, x27, x2
  sbcs x30, x2, x9
  sbcs x8, x9, x7
  sbcs x5, x7, x12
  sbc x27, x12, xzr
  adds x2, x8, x4
  adcs x9, x5, x3
  adc x7, x27, xzr
  ldr x12, [sp, #672]
  umulh x8, x25, x12
  mul x4, x1, x12
  adds x5, x24, x4
  mul x3, x14, x12
  adcs x27, x11, x3
  mul x24, x28, x12
  adcs x4, x15, x24
  mul x11, x19, x12
  adcs x3, x21, x11
  mul x15, x20, x12
  adcs x24, x22, x15
  mul x21, x25, x12
  adcs x11, x6, x21
  adc x22, x8, xzr
  adds x15, x29, x30
  adcs x6, x0, x2
  adcs x21, x10, x9
  adcs x8, x13, x7
  adcs x29, x17, x16
  csinv x30, xzr, xzr, cs
  lsr x0, x30, #32
  sub x2, xzr, x0
  lsr x10, x30, #63
  umulh x9, x1, x12
  adds x13, x27, x9
  umulh x7, x14, x12
  adcs x17, x4, x7
  umulh x16, x28, x12
  adcs x30, x3, x16
  umulh x27, x19, x12
  adcs x9, x24, x27
  umulh x4, x20, x12
  adcs x7, x11, x4
  adc x3, x22, xzr
  subs x16, x23, x2
  sbcs x24, x15, x0
  sbcs x27, x6, x10
  sbcs x12, x21, xzr
  sbcs x11, x8, xzr
  sbc x4, x29, xzr
  stp x16, x24, [sp, #288]
  stp x27, x12, [sp, #304]
  stp x11, x4, [sp, #320]
  ldr x22, [sp, #656]
  umulh x23, x25, x22
  mul x2, x1, x22
  adds x15, x13, x2
  mul x0, x14, x22
  adcs x6, x17, x0
  mul x10, x28, x22
  adcs x21, x30, x10
  mul x8, x19, x22
  adcs x29, x9, x8
  mul x13, x20, x22
  adcs x2, x7, x13
  mul x17, x25, x22
  adcs x0, x3, x17
  adc x30, x23, xzr
  umulh x10, x1, x22
  adds x9, x6, x10
  umulh x8, x14, x22
  adcs x7, x21, x8
  umulh x13, x28, x22
  adcs x3, x29, x13
  umulh x17, x19, x22
  adcs x23, x2, x17
  umulh x6, x20, x22
  adcs x10, x0, x6
  adc x21, x30, xzr
  ldr x8, [sp, #688]
  umulh x29, x25, x8
  mul x13, x1, x8
  adds x2, x9, x13
  mul x17, x14, x8
  adcs x22, x7, x17
  mul x0, x28, x8
  adcs x6, x3, x0
  mul x30, x19, x8
  adcs x9, x23, x30
  mul x13, x20, x8
  adcs x7, x10, x13
  mul x17, x25, x8
  adcs x3, x21, x17
  adc x0, x29, xzr
  umulh x23, x1, x8
  adds x30, x22, x23
  umulh x10, x14, x8
  adcs x13, x6, x10
  umulh x21, x28, x8
  adcs x17, x9, x21
  umulh x29, x19, x8
  adcs x22, x7, x29
  umulh x23, x20, x8
  adcs x6, x3, x23
  adc x10, x0, xzr
  ldr x9, [sp, #704]
  umulh x21, x25, x9
  mul x7, x1, x9
  adds x29, x30, x7
  mul x8, x14, x9
  adcs x3, x13, x8
  mul x23, x28, x9
  adcs x0, x17, x23
  mul x30, x19, x9
  adcs x7, x22, x30
  mul x13, x20, x9
  adcs x8, x6, x13
  mul x17, x25, x9
  adcs x23, x10, x17
  adc x22, x21, xzr
  umulh x30, x1, x9
  adds x6, x3, x30
  umulh x13, x14, x9
  adcs x25, x0, x13
  umulh x10, x28, x9
  adcs x17, x7, x10
  umulh x21, x19, x9
  adcs x1, x8, x21
  umulh x3, x20, x9
  adcs x30, x23, x3
  adc x14, x22, xzr
  mov x0, #0x1
  adds x13, x15, x1
  adcs x28, x2, x30
  adcs x7, x29, x14
  adcs x10, x6, x30
  adcs x19, x25, x14
  adc x8, xzr, xzr
  lsl x21, x1, #32
  lsr x20, x1, #32
  orr x9, x20, x30, lsl #32
  lsr x23, x30, #32
  orr x3, x23, x14, lsl #32
  lsr x22, x14, #32
  ldp x15, x2, [sp, #368]
  ldp x29, x6, [sp, #384]
  umulh x25, x2, x29
  ldp x20, x30, [sp, #336]
  mul x23, x20, x29
  mul x14, x30, x29
  str x4, [sp, #736]
  str x11, [sp, #672]
  ldp x4, x11, [sp, #352]
  str x12, [sp, #656]
  mul x12, x4, x29
  str x27, [sp, #688]
  mul x27, x11, x29
  str x24, [sp, #704]
  mul x24, x15, x29
  str x16, [sp, #752]
  mul x16, x2, x29
  subs x13, x13, x21
  sbcs x21, x21, x9
  sbcs x9, x9, x3
  sbcs x3, x3, x22
  sbc x22, x22, xzr
  str x23, [sp, #768]
  umulh x23, x20, x29
  adds x14, x14, x23
  umulh x23, x30, x29
  adcs x12, x12, x23
  umulh x23, x4, x29
  adcs x27, x27, x23
  umulh x23, x11, x29
  adcs x24, x24, x23
  umulh x23, x15, x29
  adcs x29, x16, x23
  adc x16, x25, xzr
  adds x23, x9, x1
  adcs x25, x3, x0
  adc x9, x22, xzr
  adds x1, x28, x21
  adcs x3, x7, x23
  adcs x0, x10, x25
  adcs x22, x19, x9
  adcs x28, x17, x8
  adc x21, xzr, xzr
  umulh x7, x2, x6
  mul x23, x20, x6
  adds x10, x14, x23
  mul x25, x30, x6
  adcs x19, x12, x25
  mul x9, x4, x6
  adcs x17, x27, x9
  mul x8, x11, x6
  adcs x14, x24, x8
  mul x23, x15, x6
  adcs x12, x29, x23
  mul x25, x2, x6
  adcs x27, x16, x25
  adc x9, x7, xzr
  ldr x24, [sp, #720]
  adds x8, x24, x0
  adcs x29, x26, x22
  adcs x23, x5, x28
  adcs x16, x13, x22
  adcs x25, x1, x28
  adc x7, x21, xzr
  lsl x24, x0, #32
  lsr x26, x0, #32
  orr x5, x26, x22, lsl #32
  lsr x13, x22, #32
  orr x1, x13, x28, lsl #32
  lsr x26, x28, #32
  orr x22, x26, x21, lsl #32
  umulh x13, x20, x6
  adds x28, x19, x13
  umulh x26, x30, x6
  adcs x19, x17, x26
  umulh x13, x4, x6
  adcs x17, x14, x13
  umulh x26, x11, x6
  adcs x14, x12, x26
  umulh x13, x15, x6
  adcs x12, x27, x13
  adc x26, x9, xzr
  subs x6, x8, x24
  sbcs x27, x24, x5
  sbcs x13, x5, x1
  sbcs x9, x1, x22
  sbc x8, x22, xzr
  adds x24, x13, x0
  adcs x5, x9, x21
  adc x1, x8, xzr
  ldp x22, x13, [sp, #400]
  umulh x0, x2, x22
  mul x9, x20, x22
  adds x21, x28, x9
  mul x8, x30, x22
  adcs x28, x19, x8
  mul x9, x4, x22
  adcs x19, x17, x9
  mul x8, x11, x22
  adcs x17, x14, x8
  mul x9, x15, x22
  adcs x14, x12, x9
  mul x8, x2, x22
  adcs x12, x26, x8
  adc x9, x0, xzr
  adds x26, x29, x27
  adcs x8, x23, x24
  adcs x0, x16, x5
  adcs x29, x25, x1
  adcs x27, x3, x7
  csinv x23, xzr, xzr, cc
  lsr x24, x23, #32
  lsl x16, x23, #32
  lsl x5, x23, #1
  umulh x25, x20, x22
  adds x1, x28, x25
  umulh x3, x30, x22
  adcs x7, x19, x3
  umulh x28, x4, x22
  adcs x25, x17, x28
  umulh x19, x11, x22
  adcs x3, x14, x19
  umulh x17, x15, x22
  adcs x28, x12, x17
  adc x14, x9, xzr
  subs x19, x24, x6
  sbcs x22, x16, x26
  sbcs x12, x5, x8
  sbcs x17, x23, x0
  sbcs x9, x23, x29
  sbc x24, x23, x27
  stp x19, x22, [sp, #432]
  stp x12, x17, [sp, #448]
  stp x9, x24, [sp, #464]
  umulh x6, x2, x13
  mul x16, x20, x13
  adds x26, x1, x16
  mul x5, x30, x13
  adcs x8, x7, x5
  mul x0, x4, x13
  adcs x29, x25, x0
  mul x23, x11, x13
  adcs x27, x3, x23
  mul x1, x15, x13
  adcs x16, x28, x1
  mul x7, x2, x13
  adcs x5, x14, x7
  adc x25, x6, xzr
  umulh x0, x20, x13
  adds x3, x8, x0
  umulh x23, x30, x13
  adcs x28, x29, x23
  umulh x1, x4, x13
  adcs x14, x27, x1
  umulh x7, x11, x13
  adcs x6, x16, x7
  umulh x8, x15, x13
  adcs x0, x5, x8
  adc x29, x25, xzr
  ldp x23, x27, [sp, #416]
  umulh x1, x2, x23
  mul x16, x20, x23
  adds x7, x3, x16
  mul x13, x30, x23
  adcs x5, x28, x13
  mul x8, x4, x23
  adcs x25, x14, x8
  mul x3, x11, x23
  adcs x16, x6, x3
  mul x28, x15, x23
  adcs x13, x0, x28
  mul x14, x2, x23
  adcs x8, x29, x14
  adc x6, x1, xzr
  umulh x3, x20, x23
  adds x0, x5, x3
  umulh x28, x30, x23
  adcs x29, x25, x28
  umulh x14, x4, x23
  adcs x1, x16, x14
  umulh x5, x11, x23
  adcs x3, x13, x5
  umulh x25, x15, x23
  adcs x28, x8, x25
  adc x16, x6, xzr
  umulh x14, x2, x27
  mul x13, x20, x27
  adds x5, x0, x13
  mul x23, x30, x27
  adcs x8, x29, x23
  mul x25, x4, x27
  adcs x6, x1, x25
  mul x0, x11, x27
  adcs x13, x3, x0
  mul x29, x15, x27
  adcs x23, x28, x29
  mul x1, x2, x27
  adcs x25, x16, x1
  adc x3, x14, xzr
  umulh x0, x20, x27
  adds x28, x8, x0
  umulh x29, x30, x27
  adcs x2, x6, x29
  umulh x16, x4, x27
  adcs x1, x13, x16
  umulh x14, x11, x27
  adcs x20, x23, x14
  umulh x8, x15, x27
  adcs x0, x25, x8
  adc x30, x3, xzr
  mov x6, #0x1
  adds x29, x26, x20
  adcs x4, x7, x0
  adcs x13, x5, x30
  adcs x16, x28, x0
  adcs x11, x2, x30
  adc x23, xzr, xzr
  lsl x14, x20, #32
  lsr x15, x20, #32
  orr x27, x15, x0, lsl #32
  lsr x25, x0, #32
  orr x8, x25, x30, lsl #32
  lsr x3, x30, #32
  ldp x26, x7, [sp, #128]
  ldp x5, x28, [sp, #336]
  umulh x2, x7, x5
  ldp x15, x0, [sp, #96]
  mul x25, x15, x5
  mul x30, x0, x5
  str x19, [sp, #720]
  str x22, [sp, #784]
  ldp x19, x22, [sp, #112]
  str x12, [sp, #800]
  mul x12, x19, x5
  str x17, [sp, #816]
  mul x17, x22, x5
  str x9, [sp, #832]
  mul x9, x26, x5
  str x24, [sp, #848]
  mul x24, x7, x5
  subs x29, x29, x14
  sbcs x14, x14, x27
  sbcs x27, x27, x8
  sbcs x8, x8, x3
  sbc x3, x3, xzr
  str x25, [sp, #864]
  umulh x25, x15, x5
  adds x30, x30, x25
  umulh x25, x0, x5
  adcs x12, x12, x25
  umulh x25, x19, x5
  adcs x17, x17, x25
  umulh x25, x22, x5
  adcs x9, x9, x25
  umulh x25, x26, x5
  adcs x5, x24, x25
  adc x24, x2, xzr
  adds x25, x27, x20
  adcs x2, x8, x6
  adc x27, x3, xzr
  adds x20, x4, x14
  adcs x8, x13, x25
  adcs x6, x16, x2
  adcs x3, x11, x27
  adcs x4, x1, x23
  adc x14, xzr, xzr
  umulh x13, x7, x28
  mul x25, x15, x28
  adds x16, x30, x25
  mul x2, x0, x28
  adcs x11, x12, x2
  mul x27, x19, x28
  adcs x1, x17, x27
  mul x23, x22, x28
  adcs x30, x9, x23
  mul x25, x26, x28
  adcs x12, x5, x25
  mul x2, x7, x28
  adcs x17, x24, x2
  adc x27, x13, xzr
  ldr x9, [sp, #768]
  adds x23, x9, x6
  adcs x5, x10, x3
  adcs x25, x21, x4
  adcs x24, x29, x3
  adcs x2, x20, x4
  adc x13, x14, xzr
  lsl x9, x6, #32
  lsr x10, x6, #32
  orr x21, x10, x3, lsl #32
  lsr x29, x3, #32
  orr x20, x29, x4, lsl #32
  lsr x10, x4, #32
  orr x3, x10, x14, lsl #32
  umulh x29, x15, x28
  adds x4, x11, x29
  umulh x10, x0, x28
  adcs x11, x1, x10
  umulh x29, x19, x28
  adcs x1, x30, x29
  umulh x10, x22, x28
  adcs x30, x12, x10
  umulh x29, x26, x28
  adcs x12, x17, x29
  adc x10, x27, xzr
  subs x28, x23, x9
  sbcs x17, x9, x21
  sbcs x29, x21, x20
  sbcs x27, x20, x3
  sbc x23, x3, xzr
  adds x9, x29, x6
  adcs x21, x27, x14
  adc x20, x23, xzr
  ldp x3, x29, [sp, #352]
  umulh x6, x7, x3
  mul x27, x15, x3
  adds x14, x4, x27
  mul x23, x0, x3
  adcs x4, x11, x23
  mul x27, x19, x3
  adcs x11, x1, x27
  mul x23, x22, x3
  adcs x1, x30, x23
  mul x27, x26, x3
  adcs x30, x12, x27
  mul x23, x7, x3
  adcs x12, x10, x23
  adc x27, x6, xzr
  adds x10, x5, x17
  adcs x23, x25, x9
  adcs x6, x24, x21
  adcs x5, x2, x20
  adcs x17, x8, x13
  csinv x25, xzr, xzr, cs
  lsr x9, x25, #32
  sub x24, xzr, x9
  lsr x21, x25, #63
  umulh x2, x15, x3
  adds x20, x4, x2
  umulh x8, x0, x3
  adcs x13, x11, x8
  umulh x25, x19, x3
  adcs x4, x1, x25
  umulh x2, x22, x3
  adcs x11, x30, x2
  umulh x8, x26, x3
  adcs x1, x12, x8
  adc x25, x27, xzr
  subs x30, x28, x24
  sbcs x2, x10, x9
  sbcs x3, x23, x21
  sbcs x12, x6, xzr
  sbcs x8, x5, xzr
  sbc x27, x17, xzr
  stp x30, x2, [sp, #384]
  stp x3, x12, [sp, #400]
  stp x8, x27, [sp, #416]
  umulh x28, x7, x29
  mul x24, x15, x29
  adds x10, x20, x24
  mul x9, x0, x29
  adcs x23, x13, x9
  mul x21, x19, x29
  adcs x6, x4, x21
  mul x5, x22, x29
  adcs x17, x11, x5
  mul x20, x26, x29
  adcs x24, x1, x20
  mul x13, x7, x29
  adcs x9, x25, x13
  adc x4, x28, xzr
  umulh x21, x15, x29
  adds x11, x23, x21
  umulh x5, x0, x29
  adcs x1, x6, x5
  umulh x20, x19, x29
  adcs x25, x17, x20
  umulh x13, x22, x29
  adcs x28, x24, x13
  umulh x23, x26, x29
  adcs x21, x9, x23
  adc x6, x4, xzr
  ldp x5, x17, [sp, #368]
  umulh x20, x7, x5
  mul x24, x15, x5
  adds x13, x11, x24
  mul x29, x0, x5
  adcs x9, x1, x29
  mul x23, x19, x5
  adcs x4, x25, x23
  mul x11, x22, x5
  adcs x24, x28, x11
  mul x1, x26, x5
  adcs x29, x21, x1
  mul x25, x7, x5
  adcs x23, x6, x25
  adc x28, x20, xzr
  umulh x11, x15, x5
  adds x21, x9, x11
  umulh x1, x0, x5
  adcs x6, x4, x1
  umulh x25, x19, x5
  adcs x20, x24, x25
  umulh x9, x22, x5
  adcs x11, x29, x9
  umulh x4, x26, x5
  adcs x1, x23, x4
  adc x24, x28, xzr
  umulh x25, x7, x17
  mul x29, x15, x17
  adds x9, x21, x29
  mul x5, x0, x17
  adcs x23, x6, x5
  mul x4, x19, x17
  adcs x28, x20, x4
  mul x21, x22, x17
  adcs x29, x11, x21
  mul x6, x26, x17
  adcs x5, x1, x6
  mul x20, x7, x17
  adcs x4, x24, x20
  adc x11, x25, xzr
  umulh x21, x15, x17
  adds x1, x23, x21
  umulh x6, x0, x17
  adcs x7, x28, x6
  umulh x24, x19, x17
  adcs x20, x29, x24
  umulh x25, x22, x17
  adcs x15, x5, x25
  umulh x23, x26, x17
  adcs x21, x4, x23
  adc x0, x11, xzr
  mov x28, #0x1
  adds x6, x10, x15
  adcs x19, x13, x21
  adcs x29, x9, x0
  adcs x24, x1, x21
  adcs x22, x7, x0
  adc x5, xzr, xzr
  lsl x25, x15, #32
  lsr x26, x15, #32
  orr x17, x26, x21, lsl #32
  lsr x4, x21, #32
  orr x23, x4, x0, lsl #32
  lsr x11, x0, #32
  ldr x10, [sp, #752]
  sbfx x13, x10, #0, #1
  lsr x9, x13, #32
  lsl x1, x13, #32
  lsl x7, x13, #1
  subs x26, x6, x25
  sbcs x21, x25, x17
  sbcs x4, x17, x23
  sbcs x0, x23, x11
  sbc x6, x11, xzr
  adds x25, x4, x15
  adcs x17, x0, x28
  adc x23, x6, xzr
  adds x11, x10, x9
  ldr x4, [sp, #704]
  adcs x15, x4, x1
  ldr x0, [sp, #688]
  adcs x28, x0, x7
  ldr x6, [sp, #656]
  adcs x10, x6, x13
  ldr x9, [sp, #672]
  adcs x4, x9, x13
  ldr x1, [sp, #736]
  adcs x0, x1, x13
  adc x7, xzr, xzr
  extr x6, x15, x11, #1
  extr x9, x28, x15, #1
  extr x1, x10, x28, #1
  extr x13, x4, x10, #1
  extr x11, x0, x4, #1
  extr x15, x7, x0, #1
  stp x6, x9, [sp, #144]
  stp x1, x13, [sp, #160]
  stp x11, x15, [sp, #176]
  adds x28, x19, x21
  adcs x10, x29, x25
  adcs x4, x24, x17
  adcs x7, x22, x23
  adcs x0, x20, x5
  adc x19, xzr, xzr
  ldr x21, [sp, #864]
  adds x29, x21, x4
  adcs x25, x16, x7
  adcs x24, x14, x0
  adcs x17, x26, x7
  adcs x22, x28, x0
  adc x23, x19, xzr
  lsl x20, x4, #32
  lsr x5, x4, #32
  orr x21, x5, x7, lsl #32
  lsr x16, x7, #32
  orr x14, x16, x0, lsl #32
  lsr x26, x0, #32
  orr x28, x26, x19, lsl #32
  mul x5, x1, x13
  ldr x7, [sp, #848]
  adds x16, x7, x5
  umulh x0, x1, x13
  adc x26, xzr, x0
  subs x7, x29, x20
  sbcs x5, x20, x21
  sbcs x0, x21, x14
  sbcs x29, x14, x28
  sbc x20, x28, xzr
  adds x21, x0, x4
  adcs x14, x29, x19
  adc x28, x20, xzr
  mul x0, x9, x13
  ldr x4, [sp, #832]
  adds x29, x4, x0
  umulh x19, x9, x13
  adcs x20, x16, x19
  mul x4, x1, x11
  adcs x0, x26, x4
  umulh x16, x1, x11
  adc x19, xzr, x16
  adds x26, x25, x5
  adcs x4, x24, x21
  adcs x16, x17, x14
  adcs x25, x22, x28
  adcs x5, x10, x23
  csinv x24, xzr, xzr, cs
  lsr x21, x24, #32
  sub x17, xzr, x21
  lsr x14, x24, #63
  subs x22, x7, x17
  sbcs x28, x26, x21
  sbcs x10, x4, x14
  sbcs x23, x16, xzr
  sbcs x24, x25, xzr
  sbc x7, x5, xzr
  stp x22, x28, [sp, #96]
  stp x10, x23, [sp, #112]
  stp x24, x7, [sp, #128]
  mul x17, x9, x1
  ldr x26, [sp, #816]
  adds x21, x26, x17
  umulh x4, x9, x1
  adcs x14, x29, x4
  mul x16, x9, x11
  adcs x25, x20, x16
  umulh x5, x9, x11
  adcs x22, x0, x5
  mul x28, x13, x11
  adcs x10, x19, x28
  umulh x23, x13, x11
  adc x24, xzr, x23
  mul x7, x6, x1
  ldr x26, [sp, #800]
  adds x17, x26, x7
  umulh x29, x6, x1
  adcs x4, x21, x29
  mul x20, x6, x11
  adcs x16, x14, x20
  umulh x0, x6, x11
  adcs x5, x25, x0
  mul x19, x9, x15
  adcs x28, x22, x19
  umulh x23, x9, x15
  adcs x26, x10, x23
  mul x7, x13, x15
  adcs x21, x24, x7
  umulh x29, x13, x15
  adc x14, xzr, x29
  mul x20, x6, x9
  ldr x25, [sp, #784]
  adds x0, x25, x20
  umulh x22, x6, x9
  adcs x19, x17, x22
  mul x10, x6, x13
  adcs x23, x4, x10
  umulh x24, x6, x13
  adcs x7, x16, x24
  mul x29, x6, x15
  adcs x25, x5, x29
  umulh x20, x6, x15
  adcs x17, x28, x20
  mul x22, x1, x15
  adcs x4, x26, x22
  umulh x10, x1, x15
  adcs x16, x21, x10
  mul x24, x11, x15
  adcs x5, x14, x24
  umulh x29, x11, x15
  adc x28, xzr, x29
  ldr x20, [sp, #720]
  lsl x26, x20, #1
  mul x22, x6, x6
  adds x21, x26, x22
  lsr x10, x20, #63
  orr x14, x10, x0, lsl #1
  umulh x24, x6, x6
  adcs x29, x14, x24
  lsr x26, x0, #63
  orr x22, x26, x19, lsl #1
  mul x20, x9, x9
  adcs x10, x22, x20
  lsr x6, x19, #63
  orr x14, x6, x23, lsl #1
  umulh x24, x9, x9
  adcs x0, x14, x24
  lsr x26, x23, #63
  orr x22, x26, x7, lsl #1
  mul x20, x1, x1
  adcs x19, x22, x20
  lsr x6, x7, #63
  orr x9, x6, x25, lsl #1
  umulh x14, x1, x1
  adcs x24, x9, x14
  lsr x23, x25, #63
  orr x26, x23, x17, lsl #1
  mul x22, x13, x13
  adcs x20, x26, x22
  lsr x7, x17, #63
  orr x6, x7, x4, lsl #1
  umulh x1, x13, x13
  adcs x9, x6, x1
  lsr x14, x4, #63
  orr x25, x14, x16, lsl #1
  mul x23, x11, x11
  adcs x26, x25, x23
  lsr x22, x16, #63
  orr x17, x22, x5, lsl #1
  umulh x7, x11, x11
  adcs x13, x17, x7
  lsr x6, x5, #63
  orr x1, x6, x28, lsl #1
  mul x4, x15, x15
  adcs x14, x1, x4
  lsr x25, x28, #63
  umulh x23, x15, x15
  adc x16, x25, x23
  mov x22, #0x1
  subs x11, x21, x30
  sbcs x17, x29, x2
  sbcs x7, x10, x3
  sbcs x5, x0, x12
  sbcs x6, x19, x8
  sbcs x1, x24, x27
  sbc x4, x22, xzr
  adds x28, x5, x13
  adcs x15, x6, x14
  adcs x25, x1, x16
  adcs x23, x20, x14
  adcs x21, x9, x16
  adc x30, xzr, xzr
  lsl x29, x13, #32
  lsr x2, x13, #32
  orr x10, x2, x14, lsl #32
  lsr x3, x14, #32
  orr x0, x3, x16, lsl #32
  lsr x12, x16, #32
  ldp x19, x8, [sp, #416]
  ldp x24, x27, [sp, #48]
  umulh x22, x8, x24
  ldp x5, x6, [sp, #384]
  mul x1, x5, x24
  mul x20, x6, x24
  ldp x9, x2, [sp, #400]
  mul x14, x9, x24
  mul x3, x2, x24
  mul x16, x19, x24
  str x1, [sp, #768]
  mul x1, x8, x24
  subs x28, x28, x29
  sbcs x29, x29, x10
  sbcs x10, x10, x0
  sbcs x0, x0, x12
  sbc x12, x12, xzr
  str x28, [sp, #752]
  umulh x28, x5, x24
  adds x20, x20, x28
  umulh x28, x6, x24
  adcs x14, x14, x28
  umulh x28, x9, x24
  adcs x3, x3, x28
  umulh x28, x2, x24
  adcs x16, x16, x28
  umulh x28, x19, x24
  adcs x24, x1, x28
  adc x1, x22, xzr
  adds x28, x10, x13
  adcs x22, x0, x4
  adc x10, x12, xzr
  adds x13, x15, x29
  adcs x0, x25, x28
  adcs x4, x23, x22
  adcs x12, x21, x10
  adcs x15, x26, x30
  adc x29, xzr, xzr
  umulh x25, x8, x27
  mul x28, x5, x27
  adds x23, x20, x28
  mul x22, x6, x27
  adcs x21, x14, x22
  mul x10, x9, x27
  adcs x26, x3, x10
  mul x30, x2, x27
  adcs x20, x16, x30
  mul x28, x19, x27
  adcs x14, x24, x28
  mul x22, x8, x27
  adcs x3, x1, x22
  adc x10, x25, xzr
  adds x16, x11, x4
  adcs x30, x17, x12
  adcs x24, x7, x15
  ldr x28, [sp, #752]
  adcs x1, x28, x12
  adcs x22, x13, x15
  adc x25, x29, xzr
  lsl x11, x4, #32
  lsr x17, x4, #32
  orr x7, x17, x12, lsl #32
  lsr x28, x12, #32
  orr x13, x28, x15, lsl #32
  lsr x17, x15, #32
  orr x12, x17, x29, lsl #32
  umulh x28, x5, x27
  adds x15, x21, x28
  umulh x17, x6, x27
  adcs x21, x26, x17
  umulh x28, x9, x27
  adcs x26, x20, x28
  umulh x17, x2, x27
  adcs x20, x14, x17
  umulh x28, x19, x27
  adcs x14, x3, x28
  adc x17, x10, xzr
  subs x27, x16, x11
  sbcs x3, x11, x7
  sbcs x28, x7, x13
  sbcs x10, x13, x12
  sbc x16, x12, xzr
  adds x11, x28, x4
  adcs x7, x10, x29
  adc x13, x16, xzr
  ldp x12, x28, [sp, #64]
  umulh x4, x8, x12
  mul x10, x5, x12
  adds x29, x15, x10
  mul x16, x6, x12
  adcs x15, x21, x16
  mul x10, x9, x12
  adcs x21, x26, x10
  mul x16, x2, x12
  adcs x26, x20, x16
  mul x10, x19, x12
  adcs x20, x14, x10
  mul x16, x8, x12
  adcs x14, x17, x16
  adc x10, x4, xzr
  adds x17, x30, x3
  adcs x16, x24, x11
  adcs x4, x1, x7
  adcs x30, x22, x13
  adcs x3, x0, x25
  csinv x24, xzr, xzr, cs
  lsr x11, x24, #32
  sub x1, xzr, x11
  lsr x7, x24, #63
  umulh x22, x5, x12
  adds x13, x15, x22
  umulh x0, x6, x12
  adcs x25, x21, x0
  umulh x24, x9, x12
  adcs x15, x26, x24
  umulh x22, x2, x12
  adcs x21, x20, x22
  umulh x0, x19, x12
  adcs x26, x14, x0
  adc x24, x10, xzr
  subs x20, x27, x1
  sbcs x22, x17, x11
  sbcs x12, x16, x7
  sbcs x14, x4, xzr
  sbcs x0, x30, xzr
  sbc x10, x3, xzr
  stp x20, x22, [sp, #0]
  stp x12, x14, [sp, #16]
  stp x0, x10, [sp, #32]
  umulh x27, x8, x28
  mul x1, x5, x28
  adds x17, x13, x1
  mul x11, x6, x28
  adcs x16, x25, x11
  mul x7, x9, x28
  adcs x4, x15, x7
  mul x30, x2, x28
  adcs x3, x21, x30
  mul x13, x19, x28
  adcs x1, x26, x13
  mul x25, x8, x28
  adcs x11, x24, x25
  adc x15, x27, xzr
  umulh x7, x5, x28
  adds x21, x16, x7
  umulh x30, x6, x28
  adcs x26, x4, x30
  umulh x13, x9, x28
  adcs x24, x3, x13
  umulh x25, x2, x28
  adcs x27, x1, x25
  umulh x16, x19, x28
  adcs x7, x11, x16
  adc x4, x15, xzr
  ldp x30, x3, [sp, #80]
  umulh x13, x8, x30
  mul x1, x5, x30
  adds x25, x21, x1
  mul x28, x6, x30
  adcs x11, x26, x28
  mul x16, x9, x30
  adcs x15, x24, x16
  mul x21, x2, x30
  adcs x1, x27, x21
  mul x26, x19, x30
  adcs x28, x7, x26
  mul x24, x8, x30
  adcs x16, x4, x24
  adc x27, x13, xzr
  umulh x21, x5, x30
  adds x7, x11, x21
  umulh x26, x6, x30
  adcs x4, x15, x26
  umulh x24, x9, x30
  adcs x13, x1, x24
  umulh x11, x2, x30
  adcs x21, x28, x11
  umulh x15, x19, x30
  adcs x26, x16, x15
  adc x1, x27, xzr
  umulh x24, x8, x3
  mul x28, x5, x3
  adds x11, x7, x28
  mul x30, x6, x3
  adcs x16, x4, x30
  mul x15, x9, x3
  adcs x27, x13, x15
  mul x7, x2, x3
  adcs x28, x21, x7
  mul x4, x19, x3
  adcs x30, x26, x4
  mul x13, x8, x3
  adcs x15, x1, x13
  adc x21, x24, xzr
  umulh x7, x5, x3
  adds x26, x16, x7
  umulh x4, x6, x3
  adcs x8, x27, x4
  umulh x1, x9, x3
  adcs x13, x28, x1
  umulh x24, x2, x3
  adcs x5, x30, x24
  umulh x16, x19, x3
  adcs x7, x15, x16
  adc x6, x21, xzr
  ldp x27, x4, [sp, #432]
  adds x9, x20, x27
  adcs x28, x22, x4
  ldp x1, x2, [sp, #448]
  adcs x30, x12, x1
  adcs x24, x14, x2
  ldp x19, x3, [sp, #464]
  adcs x15, x0, x19
  adcs x16, x10, x3
  csinv x21, xzr, xzr, cc
  lsr x20, x21, #32
  sub x27, xzr, x20
  lsr x22, x21, #63
  adds x4, x9, x27
  adcs x12, x28, x20
  adcs x1, x30, x22
  adcs x14, x24, xzr
  adcs x2, x15, xzr
  adc x0, x16, xzr
  stp x4, x12, [sp, #336]
  stp x1, x14, [sp, #352]
  stp x2, x0, [sp, #368]
  ldp x19, x10, [sp, #320]
  umulh x3, x10, x4
  ldp x21, x9, [sp, #288]
  mul x27, x21, x4
  mul x28, x9, x4
  ldp x20, x30, [sp, #304]
  mul x22, x20, x4
  mul x24, x30, x4
  mul x15, x19, x4
  mul x16, x10, x4
  str x6, [sp, #704]
  umulh x6, x21, x4
  adds x28, x28, x6
  umulh x6, x9, x4
  adcs x22, x22, x6
  umulh x6, x20, x4
  adcs x24, x24, x6
  umulh x6, x30, x4
  adcs x15, x15, x6
  umulh x6, x19, x4
  adcs x4, x16, x6
  adc x16, x3, xzr
  umulh x6, x10, x12
  mul x3, x21, x12
  adds x28, x28, x3
  mul x3, x9, x12
  adcs x22, x22, x3
  mul x3, x20, x12
  adcs x24, x24, x3
  mul x3, x30, x12
  adcs x15, x15, x3
  mul x3, x19, x12
  adcs x4, x4, x3
  mul x3, x10, x12
  adcs x16, x16, x3
  adc x3, x6, xzr
  umulh x6, x21, x12
  adds x22, x22, x6
  umulh x6, x9, x12
  adcs x24, x24, x6
  umulh x6, x20, x12
  adcs x15, x15, x6
  umulh x6, x30, x12
  adcs x4, x4, x6
  umulh x6, x19, x12
  adcs x12, x16, x6
  adc x16, x3, xzr
  umulh x6, x10, x1
  mul x3, x21, x1
  adds x22, x22, x3
  mul x3, x9, x1
  adcs x24, x24, x3
  mul x3, x20, x1
  adcs x15, x15, x3
  mul x3, x30, x1
  adcs x4, x4, x3
  mul x3, x19, x1
  adcs x12, x12, x3
  mul x3, x10, x1
  adcs x16, x16, x3
  adc x3, x6, xzr
  umulh x6, x21, x1
  adds x24, x24, x6
  umulh x6, x9, x1
  adcs x15, x15, x6
  umulh x6, x20, x1
  adcs x4, x4, x6
  umulh x6, x30, x1
  adcs x12, x12, x6
  umulh x6, x19, x1
  adcs x1, x16, x6
  adc x16, x3, xzr
  umulh x6, x10, x14
  mul x3, x21, x14
  adds x24, x24, x3
  mul x3, x9, x14
  adcs x15, x15, x3
  mul x3, x20, x14
  adcs x4, x4, x3
  mul x3, x30, x14
  adcs x12, x12, x3
  mul x3, x19, x14
  adcs x1, x1, x3
  mul x3, x10, x14
  adcs x16, x16, x3
  adc x3, x6, xzr
  umulh x6, x21, x14
  adds x15, x15, x6
  umulh x6, x9, x14
  adcs x4, x4, x6
  umulh x6, x20, x14
  adcs x12, x12, x6
  umulh x6, x30, x14
  adcs x1, x1, x6
  umulh x6, x19, x14
  adcs x14, x16, x6
  adc x16, x3, xzr
  umulh x6, x10, x2
  mul x3, x21, x2
  adds x15, x15, x3
  mul x3, x9, x2
  adcs x4, x4, x3
  mul x3, x20, x2
  adcs x12, x12, x3
  mul x3, x30, x2
  adcs x1, x1, x3
  mul x3, x19, x2
  adcs x14, x14, x3
  mul x3, x10, x2
  adcs x16, x16, x3
  adc x3, x6, xzr
  umulh x6, x21, x2
  adds x4, x4, x6
  umulh x6, x9, x2
  adcs x12, x12, x6
  umulh x6, x20, x2
  adcs x1, x1, x6
  umulh x6, x30, x2
  adcs x14, x14, x6
  umulh x6, x19, x2
  adcs x2, x16, x6
  adc x16, x3, xzr
  umulh x6, x10, x0
  mul x3, x21, x0
  adds x4, x4, x3
  mul x3, x9, x0
  adcs x12, x12, x3
  mul x3, x20, x0
  adcs x1, x1, x3
  mul x3, x30, x0
  adcs x14, x14, x3
  mul x3, x19, x0
  adcs x2, x2, x3
  mul x3, x10, x0
  adcs x10, x16, x3
  adc x16, x6, xzr
  umulh x3, x21, x0
  adds x6, x12, x3
  umulh x21, x9, x0
  adcs x12, x1, x21
  umulh x3, x20, x0
  adcs x9, x14, x3
  umulh x1, x30, x0
  adcs x21, x2, x1
  umulh x20, x19, x0
  adcs x14, x10, x20
  adc x3, x16, xzr
  ldr x30, [sp, #768]
  adds x2, x27, x30
  adcs x1, x28, x23
  adcs x19, x22, x29
  adcs x0, x24, x17
  adcs x10, x15, x25
  adcs x20, x4, x11
  adcs x16, x6, x26
  adcs x27, x12, x8
  adcs x30, x9, x13
  adcs x28, x21, x5
  adcs x23, x14, x7
  ldr x22, [sp, #704]
  adcs x29, x3, x22
  adc x24, xzr, xzr
  add x17, x24, #1
  adds x15, x0, x28
  adcs x25, x10, x23
  adcs x4, x20, x29
  adcs x11, x16, x23
  adcs x6, x27, x29
  adc x26, x24, xzr
  lsl x12, x28, #32
  lsr x8, x28, #32
  orr x9, x8, x23, lsl #32
  lsr x13, x23, #32
  orr x21, x13, x29, lsl #32
  lsr x5, x29, #32
  orr x14, x5, x24, lsl #32
  ldp x7, x3, [sp, #336]
  ldp x22, x0, [sp, #384]
  subs x10, x7, x22
  sbcs x20, x3, x0
  ldp x16, x27, [sp, #352]
  ldp x8, x23, [sp, #400]
  sbcs x13, x16, x8
  sbcs x29, x27, x23
  ldp x5, x24, [sp, #368]
  ldp x7, x22, [sp, #416]
  sbcs x3, x5, x7
  sbcs x0, x24, x22
  csinv x16, xzr, xzr, cs
  lsr x8, x16, #32
  sub x27, xzr, x8
  lsr x23, x16, #63
  subs x5, x15, x12
  sbcs x7, x12, x9
  sbcs x24, x9, x21
  sbcs x22, x21, x14
  sbc x16, x14, xzr
  subs x15, x10, x27
  sbcs x12, x20, x8
  sbcs x9, x13, x23
  sbcs x21, x29, xzr
  sbcs x14, x3, xzr
  sbc x10, x0, xzr
  adds x27, x24, x28
  adcs x20, x22, x17
  adc x8, x16, xzr
  ldp x13, x23, [sp, #368]
  umulh x29, x23, x15
  ldp x3, x0, [sp, #336]
  mul x24, x3, x15
  mul x28, x0, x15
  ldp x22, x17, [sp, #352]
  mul x16, x22, x15
  str x24, [sp, #688]
  mul x24, x17, x15
  str x10, [sp, #656]
  mul x10, x13, x15
  str x14, [sp, #672]
  mul x14, x23, x15
  adds x25, x25, x7
  adcs x7, x4, x27
  adcs x4, x11, x20
  adcs x27, x6, x8
  adcs x11, x30, x26
  adc x20, xzr, xzr
  umulh x6, x3, x15
  adds x8, x28, x6
  umulh x30, x0, x15
  adcs x26, x16, x30
  umulh x28, x22, x15
  adcs x6, x24, x28
  umulh x16, x17, x15
  adcs x30, x10, x16
  umulh x24, x13, x15
  adcs x28, x14, x24
  adc x10, x29, xzr
  adds x16, x2, x4
  adcs x15, x1, x27
  adcs x14, x19, x11
  adcs x24, x5, x27
  adcs x29, x25, x11
  adc x2, x20, xzr
  lsl x1, x4, #32
  lsr x19, x4, #32
  orr x5, x19, x27, lsl #32
  lsr x25, x27, #32
  orr x19, x25, x11, lsl #32
  lsr x27, x11, #32
  orr x25, x27, x20, lsl #32
  subs x11, x16, x1
  sbcs x27, x1, x5
  sbcs x16, x5, x19
  sbcs x1, x19, x25
  sbc x5, x25, xzr
  umulh x19, x23, x12
  mul x25, x3, x12
  adds x8, x8, x25
  mul x25, x0, x12
  adcs x26, x26, x25
  mul x25, x22, x12
  adcs x6, x6, x25
  mul x25, x17, x12
  adcs x30, x30, x25
  mul x25, x13, x12
  adcs x28, x28, x25
  mul x25, x23, x12
  adcs x10, x10, x25
  adc x25, x19, xzr
  adds x19, x16, x4
  adcs x16, x1, x20
  adc x4, x5, xzr
  umulh x1, x3, x12
  adds x20, x26, x1
  umulh x5, x0, x12
  adcs x26, x6, x5
  umulh x1, x22, x12
  adcs x6, x30, x1
  umulh x5, x17, x12
  adcs x30, x28, x5
  umulh x1, x13, x12
  adcs x28, x10, x1
  adc x5, x25, xzr
  adds x12, x15, x27
  adcs x10, x14, x19
  adcs x1, x24, x16
  adcs x25, x29, x4
  adcs x15, x7, x2
  csinv x27, xzr, xzr, cs
  lsr x14, x27, #32
  sub x19, xzr, x14
  lsr x24, x27, #63
  umulh x16, x23, x9
  mul x29, x3, x9
  adds x4, x20, x29
  mul x7, x0, x9
  adcs x2, x26, x7
  mul x27, x22, x9
  adcs x20, x6, x27
  mul x29, x17, x9
  adcs x26, x30, x29
  mul x7, x13, x9
  adcs x6, x28, x7
  mul x27, x23, x9
  adcs x30, x5, x27
  adc x29, x16, xzr
  subs x28, x11, x19
  sbcs x7, x12, x14
  sbcs x5, x10, x24
  sbcs x27, x1, xzr
  sbcs x16, x25, xzr
  sbc x11, x15, xzr
  stp x28, x7, [sp, #48]
  stp x5, x27, [sp, #64]
  stp x16, x11, [sp, #80]
  umulh x19, x3, x9
  adds x12, x2, x19
  umulh x14, x0, x9
  adcs x10, x20, x14
  umulh x24, x22, x9
  adcs x1, x26, x24
  umulh x25, x17, x9
  adcs x15, x6, x25
  umulh x28, x13, x9
  adcs x7, x30, x28
  adc x5, x29, xzr
  umulh x27, x23, x21
  mul x16, x3, x21
  adds x11, x12, x16
  mul x2, x0, x21
  adcs x19, x10, x2
  mul x20, x22, x21
  adcs x14, x1, x20
  mul x26, x17, x21
  adcs x24, x15, x26
  mul x6, x13, x21
  adcs x25, x7, x6
  mul x9, x23, x21
  adcs x30, x5, x9
  adc x28, x27, xzr
  umulh x29, x3, x21
  adds x12, x19, x29
  umulh x16, x0, x21
  adcs x10, x14, x16
  umulh x2, x22, x21
  adcs x1, x24, x2
  umulh x20, x17, x21
  adcs x15, x25, x20
  umulh x26, x13, x21
  adcs x7, x30, x26
  adc x6, x28, xzr
  ldr x5, [sp, #672]
  umulh x9, x23, x5
  mul x27, x3, x5
  adds x19, x12, x27
  mul x29, x0, x5
  adcs x14, x10, x29
  mul x16, x22, x5
  adcs x24, x1, x16
  mul x2, x17, x5
  adcs x25, x15, x2
  mul x20, x13, x5
  adcs x21, x7, x20
  mul x30, x23, x5
  adcs x26, x6, x30
  adc x28, x9, xzr
  umulh x12, x3, x5
  adds x27, x14, x12
  umulh x10, x0, x5
  adcs x29, x24, x10
  umulh x1, x22, x5
  adcs x16, x25, x1
  umulh x15, x17, x5
  adcs x2, x21, x15
  umulh x7, x13, x5
  adcs x20, x26, x7
  adc x6, x28, xzr
  ldr x30, [sp, #656]
  umulh x9, x23, x30
  mul x14, x3, x30
  adds x12, x27, x14
  mul x24, x0, x30
  adcs x10, x29, x24
  mul x25, x22, x30
  adcs x1, x16, x25
  mul x21, x17, x30
  adcs x15, x2, x21
  mul x5, x13, x30
  adcs x26, x20, x5
  mul x7, x23, x30
  adcs x28, x6, x7
  adc x27, x9, xzr
  umulh x14, x3, x30
  adds x29, x10, x14
  umulh x24, x0, x30
  adcs x16, x1, x24
  umulh x25, x22, x30
  adcs x2, x15, x25
  umulh x21, x17, x30
  adcs x20, x26, x21
  umulh x5, x13, x30
  adcs x23, x28, x5
  adc x6, x27, xzr
  ldr x7, [sp, #688]
  stp x7, x8, [sp, #192]
  stp x4, x11, [sp, #208]
  stp x19, x12, [sp, #224]
  stp x29, x16, [sp, #240]
  stp x2, x20, [sp, #256]
  eor x9, x6, #0x5555555555555555
  stp x23, x9, [sp, #272]
Lm_times384_add_end:
  add x1, sp, #1, lsl #12
  add x1, x1, #3520
  ldr x0, [sp, #624]
  sub x0, x0, x1
  cbnz x0, Lm_times384_window
  ldr x0, [sp, #640]
Lm_times384_last:
  str x0, [sp, #576]
  ldr x0, [sp, #576]
  add x1, sp, #0
  ldp q0, q1, [x1]
  ldr q2, [x1, #32]
  stp q0, q1, [x0]
  str q2, [x0, #32]
  ldr x0, [sp, #576]
  add x0, x0, #48
  add x1, sp, #48
  bl Lm_times384_half
  ldr x0, [sp, #576]
  add x0, x0, #96
  add x1, sp, #96
  add x2, sp, #1168
  bl Lm_times384_mul
  ldr x0, [sp, #576]
Lm_times384_last_end:
  b Lm_times384_end
Lm_times384_keep:
  mov x28, x30
Lm_times384_keep_calls:
  str x0, [sp, #576]
  str x1, [sp, #584]
  ldr x0, [sp, #584]
  add x1, sp, #48
  ldp q0, q1, [x1]
  ldr q2, [x1, #32]
  stp q0, q1, [x0]
  str q2, [x0, #32]
  add x0, sp, #288
  add x1, sp, #48
  bl Lm_times384_square
  add x0, sp, #336
  add x1, sp, #144
  bl Lm_times384_square
  ldr x0, [sp, #576]
  add x1, sp, #0
  add x2, sp, #288
  bl Lm_times384_mul
  add x0, sp, #96
  add x1, sp, #96
  add x2, sp, #48
  bl Lm_times384_mul
  ldr x0, [sp, #576]
  add x0, x0, #48
  add x1, sp, #288
  bl Lm_times384_square
  add x0, sp, #336
  add x1, sp, #336
  ldr x2, [sp, #576]
  bl Lm_times384_sub
  add x0, sp, #0
  add x1, sp, #336
  ldr x2, [sp, #576]
  bl Lm_times384_sub
  add x0, sp, #336
  add x1, sp, #0
  ldr x2, [sp, #576]
  bl Lm_times384_sub
  add x0, sp, #288
  add x1, sp, #144
  add x2, sp, #336
  bl Lm_times384_mul
  add x0, sp, #288
  add x1, sp, #288
  add x2, sp, #288
  bl Lm_times384_plus
  add x0, sp, #48
  add x1, sp, #288
  ldr x2, [sp, #576]
  add x2, x2, #48
  bl Lm_times384_plus
  add x0, sp, #336
  add x1, sp, #336
  bl Lm_times384_square
  add x0, sp, #288
  add x1, sp, #144
  add x2, sp, #48
  bl Lm_times384_mul
  add x0, sp, #144
  add x1, sp, #336
  add x2, sp, #288
  bl Lm_times384_plus
  ldr x0, [sp, #576]
  ldr x1, [sp, #584]
Lm_times384_keep_calls_end:
  mov x30, x28
  ret
Lm_times384_rescale:
  mov x28, x30
Lm_times384_rescale_calls:
  str x0, [sp, #576]
  str x1, [sp, #584]
  add x0, sp, #288
  ldr x1, [sp, #584]
  bl Lm_times384_square
  ldr x0, [sp, #576]
  ldr x1, [sp, #576]
  add x2, sp, #288
  bl Lm_times384_mul
  add x0, sp, #288
  add x1, sp, #288
  ldr x2, [sp, #584]
  bl Lm_times384_mul
  ldr x0, [sp, #576]
  add x0, x0, #48
  ldr x1, [sp, #576]
  add x1, x1, #48
  add x2, sp, #288
  bl Lm_times384_mul
  ldr x0, [sp, #576]
  ldr x1, [sp, #584]
Lm_times384_rescale_calls_end:
  mov x30, x28
  ret
Lm_times384_pair:
  mov x28, x30
Lm_times384_pair_calls:
  str x0, [sp, #576]
  str x1, [sp, #584]
  str x2, [sp, #592]
  str x3, [sp, #600]
  str x4, [sp, #608]
  str x5, [sp, #616]
  ldr x0, [sp, #576]
  ldr x1, [sp, #584]
  ldr x2, [sp, #592]
  bl Lm_times384_mul
  ldr x0, [sp, #600]
  ldr x1, [sp, #608]
  ldr x2, [sp, #616]
  bl Lm_times384_mul
  ldr x0, [sp, #576]
  ldr x1, [sp, #584]
  ldr x2, [sp, #592]
  ldr x3, [sp, #600]
  ldr x4, [sp, #608]
  ldr x5, [sp, #616]
Lm_times384_pair_calls_end:
  mov x30, x28
  ret
Lm_times384_powers:
  mov x28, x30
Lm_times384_powers_calls:
  str x0, [sp, #576]
  str x1, [sp, #584]
  add x0, sp, #288
  ldr x1, [sp, #576]
  ldr x2, [sp, #584]
  bl Lm_times384_mul
  add x0, sp, #288
  add x1, sp, #288
  add x2, sp, #288
  bl Lm_times384_plus
  add x0, sp, #1216
  add x1, sp, #288
  bl Lm_times384_square
  add x0, sp, #1168
  add x1, sp, #1168
  add x2, sp, #288
  bl Lm_times384_mul
  add x0, sp, #1264
  add x1, sp, #288
  add x2, sp, #1216
  bl Lm_times384_mul
  ldr x0, [sp, #576]
  ldr x1, [sp, #584]
Lm_times384_powers_calls_end:
  mov x30, x28
  ret
Lm_times384_scale:
  mov x28, x30
Lm_times384_scale_calls:
  str x0, [sp, #576]
  str x1, [sp, #584]
  ldr x0, [sp, #584]
  ldr x1, [sp, #576]
  add x1, x1, #48
  ldp q0, q1, [x1]
  ldr q2, [x1, #32]
  stp q0, q1, [x0]
  str q2, [x0, #32]
  ldr x0, [sp, #576]
  ldr x1, [sp, #576]
  add x2, sp, #1216
  bl Lm_times384_mul
  ldr x0, [sp, #576]
  add x0, x0, #48
  ldr x1, [sp, #576]
  add x1, x1, #48
  add x2, sp, #1264
  bl Lm_times384_mul
  ldr x0, [sp, #576]
  ldr x1, [sp, #584]
Lm_times384_scale_calls_end:
  mov x30, x28
  ret
Lm_times384_both:
  mov x28, x30
Lm_times384_both_calls:
  str x0, [sp, #576]
  str x1, [sp, #584]
  str x2, [sp, #592]
  str x3, [sp, #600]
  str x4, [sp, #608]
  add x0, sp, #288
  add x1, sp, #1360
  ldr x2, [sp, #608]
  bl Lm_times384_sub
  add x0, sp, #288
  ldr x1, [sp, #600]
  add x2, sp, #288
  bl Lm_times384_mul
  add x0, sp, #336
  add x1, sp, #1360
  ldr x2, [sp, #608]
  bl Lm_times384_plus
  add x0, sp, #336
  ldr x1, [sp, #600]
  add x2, sp, #336
  bl Lm_times384_mul
  add x0, sp, #384
  add x1, sp, #288
  bl Lm_times384_square
  add x0, sp, #384
  add x1, sp, #384
  add x2, sp, #1312
  bl Lm_times384_plus
  ldr x0, [sp, #576]
  add x1, sp, #384
  ldr x2, [sp, #592]
  bl Lm_times384_sub
  add x0, sp, #384
  add x1, sp, #336
  bl Lm_times384_square
  add x0, sp, #384
  add x1, sp, #384
  add x2, sp, #1312
  bl Lm_times384_plus
  ldr x0, [sp, #584]
  add x1, sp, #384
  ldr x2, [sp, #592]
  bl Lm_times384_sub
  add x0, sp, #384
  ldr x1, [sp, #592]
  ldr x2, [sp, #576]
  bl Lm_times384_sub
  add x0, sp, #384
  add x1, sp, #288
  add x2, sp, #384
  bl Lm_times384_mul
  add x0, sp, #384
  add x1, sp, #384
  add x2, sp, #384
  bl Lm_times384_plus
  ldr x0, [sp, #576]
  add x0, x0, #48
  add x1, sp, #384
  ldr x2, [sp, #592]
  add x2, x2, #48
  bl Lm_times384_sub
  add x0, sp, #384
  ldr x1, [sp, #592]
  ldr x2, [sp, #584]
  bl Lm_times384_sub
  add x0, sp, #384
  add x1, sp, #336
  add x2, sp, #384
  bl Lm_times384_mul
  add x0, sp, #384
  add x1, sp, #384
  add x2, sp, #384
  bl Lm_times384_plus
  ldr x0, [sp, #584]
  add x0, x0, #48
  add x1, sp, #384
  ldr x2, [sp, #592]
  add x2, x2, #48
  bl Lm_times384_plus
  ldr x0, [sp, #576]
  ldr x1, [sp, #584]
  ldr x2, [sp, #592]
  ldr x3, [sp, #600]
  ldr x4, [sp, #608]
Lm_times384_both_calls_end:
  mov x30, x28
  ret
Lm_times384_mul:
  ldp x4, x5, [x1, #32]
  ldp x6, x7, [x2, #0]
  umulh x8, x5, x6
  ldp x9, x10, [x1, #0]
  mul x11, x9, x6
  mul x12, x10, x6
  ldp x13, x14, [x1, #16]
  mul x15, x13, x6
  mul x16, x14, x6
  mul x17, x4, x6
  mul x19, x5, x6
  umulh x20, x9, x6
  adds x21, x12, x20
  umulh x22, x10, x6
  adcs x23, x15, x22
  umulh x24, x13, x6
  adcs x25, x16, x24
  umulh x26, x14, x6
  adcs x3, x17, x26
  umulh x29, x4, x6
  adcs x12, x19, x29
  adc x20, x8, xzr
  umulh x15, x5, x7
  mul x22, x9, x7
  adds x16, x21, x22
  mul x24, x10, x7
  adcs x17, x23, x24
  mul x26, x13, x7
  adcs x6, x25, x26
  mul x19, x14, x7
  adcs x29, x3, x19
  mul x8, x4, x7
  adcs x21, x12, x8
  mul x22, x5, x7
  adcs x23, x20, x22
  adc x24, x15, xzr
  umulh x25, x9, x7
  adds x26, x17, x25
  umulh x3, x10, x7
  adcs x19, x6, x3
  umulh x12, x13, x7
  adcs x8, x29, x12
  umulh x20, x14, x7
  adcs x22, x21, x20
  umulh x15, x4, x7
  adcs x17, x23, x15
  adc x25, x24, xzr
  ldp x6, x3, [x2, #16]
  umulh x29, x5, x6
  mul x12, x9, x6
  adds x21, x26, x12
  mul x20, x10, x6
  adcs x7, x19, x20
  mul x23, x13, x6
  adcs x15, x8, x23
  mul x24, x14, x6
  adcs x26, x22, x24
  mul x12, x4, x6
  adcs x19, x17, x12
  mul x20, x5, x6
  adcs x8, x25, x20
  adc x23, x29, xzr
  umulh x22, x9, x6
  adds x24, x7, x22
  umulh x17, x10, x6
  adcs x12, x15, x17
  umulh x25, x13, x6
  adcs x20, x26, x25
  umulh x29, x14, x6
  adcs x7, x19, x29
  umulh x22, x4, x6
  adcs x15, x8, x22
  adc x17, x23, xzr
  umulh x26, x5, x3
  mul x25, x9, x3
  adds x19, x24, x25
  mul x29, x10, x3
  adcs x6, x12, x29
  mul x8, x13, x3
  adcs x22, x20, x8
  mul x23, x14, x3
  adcs x24, x7, x23
  mul x25, x4, x3
  adcs x12, x15, x25
  mul x29, x5, x3
  adcs x20, x17, x29
  adc x8, x26, xzr
  umulh x7, x9, x3
  adds x23, x6, x7
  umulh x15, x10, x3
  adcs x25, x22, x15
  umulh x17, x13, x3
  adcs x29, x24, x17
  umulh x26, x14, x3
  adcs x6, x12, x26
  umulh x7, x4, x3
  adcs x22, x20, x7
  adc x15, x8, xzr
  ldp x24, x17, [x2, #32]
  umulh x12, x5, x24
  mul x26, x9, x24
  adds x3, x23, x26
  mul x20, x10, x24
  adcs x7, x25, x20
  mul x8, x13, x24
  adcs x23, x29, x8
  mul x26, x14, x24
  adcs x25, x6, x26
  mul x20, x4, x24
  adcs x29, x22, x20
  mul x8, x5, x24
  adcs x6, x15, x8
  adc x26, x12, xzr
  umulh x22, x9, x24
  adds x20, x7, x22
  umulh x15, x10, x24
  adcs x8, x23, x15
  umulh x12, x13, x24
  adcs x7, x25, x12
  umulh x22, x14, x24
  adcs x23, x29, x22
  umulh x15, x4, x24
  adcs x25, x6, x15
  adc x12, x26, xzr
  umulh x29, x5, x17
  mul x22, x9, x17
  adds x24, x20, x22
  mul x6, x10, x17
  adcs x15, x8, x6
  mul x26, x13, x17
  adcs x20, x7, x26
  mul x22, x14, x17
  adcs x8, x23, x22
  mul x6, x4, x17
  adcs x7, x25, x6
  mul x26, x5, x17
  adcs x23, x12, x26
  adc x22, x29, xzr
  umulh x25, x9, x17
  adds x6, x15, x25
  umulh x5, x10, x17
  adcs x12, x20, x5
  umulh x26, x13, x17
  adcs x29, x8, x26
  umulh x9, x14, x17
  adcs x15, x7, x9
  umulh x25, x4, x17
  adcs x10, x23, x25
  adc x20, x22, xzr
  mov x5, #0x1
  adds x13, x19, x15
  adcs x8, x3, x10
  adcs x26, x24, x20
  adcs x14, x6, x10
  adcs x7, x12, x20
  adc x9, xzr, xzr
  lsl x4, x15, #32
  lsr x17, x15, #32
  orr x23, x17, x10, lsl #32
  lsr x25, x10, #32
  orr x22, x25, x20, lsl #32
  lsr x19, x20, #32
  subs x3, x13, x4
  sbcs x24, x4, x23
  sbcs x6, x23, x22
  sbcs x12, x22, x19
  sbc x17, x19, xzr
  adds x10, x6, x15
  adcs x25, x12, x5
  adc x20, x17, xzr
  adds x13, x8, x24
  adcs x4, x26, x10
  adcs x23, x14, x25
  adcs x22, x7, x20
  adcs x19, x29, x9
  adc x6, xzr, xzr
  adds x15, x11, x23
  adcs x12, x16, x22
  adcs x5, x21, x19
  adcs x17, x3, x22
  adcs x8, x13, x19
  adc x24, x6, xzr
  lsl x26, x23, #32
  lsr x10, x23, #32
  orr x14, x10, x22, lsl #32
  lsr x25, x22, #32
  orr x7, x25, x19, lsl #32
  lsr x20, x19, #32
  orr x29, x20, x6, lsl #32
  subs x9, x15, x26
  sbcs x11, x26, x14
  sbcs x16, x14, x7
  sbcs x21, x7, x29
  sbc x3, x29, xzr
  adds x13, x16, x23
  adcs x10, x21, x6
  adc x22, x3, xzr
  adds x25, x12, x11
  adcs x19, x5, x13
  adcs x20, x17, x10
  adcs x15, x8, x22
  adcs x26, x4, x24
  csinv x14, xzr, xzr, cs
  lsr x7, x14, #32
  sub x29, xzr, x7
  lsr x16, x14, #63
  subs x23, x9, x29
  sbcs x21, x25, x7
  sbcs x6, x19, x16
  sbcs x3, x20, xzr
  sbcs x12, x15, xzr
  sbc x11, x26, xzr
  stp x23, x21, [x0, #0]
  stp x6, x3, [x0, #16]
  stp x12, x11, [x0, #32]
Lm_times384_mul_end:
  ret
Lm_times384_square:
  ldp x2, x4, [x1, #16]
  mul x5, x2, x4
  umulh x6, x2, x4
  ldp x7, x8, [x1, #0]
  mul x9, x8, x4
  umulh x10, x8, x4
  adds x11, x5, x10
  ldp x12, x13, [x1, #32]
  mul x14, x2, x12
  adcs x15, x6, x14
  umulh x16, x2, x12
  adc x17, xzr, x16
  mul x19, x8, x2
  umulh x20, x8, x2
  adds x21, x9, x20
  mul x22, x8, x12
  adcs x23, x11, x22
  umulh x24, x8, x12
  adcs x25, x15, x24
  mul x26, x4, x12
  adcs x3, x17, x26
  umulh x29, x4, x12
  adc x5, xzr, x29
  mul x10, x7, x2
  umulh x6, x7, x2
  adds x14, x19, x6
  mul x16, x7, x12
  adcs x9, x21, x16
  umulh x20, x7, x12
  adcs x11, x23, x20
  mul x22, x8, x13
  adcs x15, x25, x22
  umulh x24, x8, x13
  adcs x17, x3, x24
  mul x26, x4, x13
  adcs x29, x5, x26
  umulh x19, x4, x13
  adc x6, xzr, x19
  mul x21, x7, x8
  umulh x16, x7, x8
  adds x23, x10, x16
  mul x20, x7, x4
  adcs x25, x14, x20
  umulh x22, x7, x4
  adcs x3, x9, x22
  mul x24, x7, x13
  adcs x5, x11, x24
  umulh x26, x7, x13
  adcs x19, x15, x26
  mul x10, x2, x13
  adcs x16, x17, x10
  umulh x14, x2, x13
  adcs x20, x29, x14
  mul x9, x12, x13
  adcs x22, x6, x9
  umulh x11, x12, x13
  adc x24, xzr, x11
  mul x15, x7, x7
  lsl x26, x21, #1
  umulh x17, x7, x7
  adds x10, x26, x17
  lsr x29, x21, #63
  orr x14, x29, x23, lsl #1
  mul x6, x8, x8
  adcs x9, x14, x6
  lsr x11, x23, #63
  orr x7, x11, x25, lsl #1
  umulh x26, x8, x8
  adcs x17, x7, x26
  lsr x21, x25, #63
  orr x29, x21, x3, lsl #1
  mul x14, x2, x2
  adcs x6, x29, x14
  lsr x23, x3, #63
  orr x11, x23, x5, lsl #1
  umulh x8, x2, x2
  adcs x7, x11, x8
  lsr x26, x5, #63
  orr x25, x26, x19, lsl #1
  mul x21, x4, x4
  adcs x29, x25, x21
  lsr x14, x19, #63
  orr x3, x14, x16, lsl #1
  umulh x23, x4, x4
  adcs x2, x3, x23
  lsr x11, x16, #63
  orr x8, x11, x20, lsl #1
  mul x5, x12, x12
  adcs x26, x8, x5
  lsr x25, x20, #63
  orr x21, x25, x22, lsl #1
  umulh x19, x12, x12
  adcs x14, x21, x19
  lsr x4, x22, #63
  orr x3, x4, x24, lsl #1
  mul x23, x13, x13
  adcs x16, x3, x23
  lsr x11, x24, #63
  umulh x8, x13, x13
  adc x5, x11, x8
  mov x20, #0x1
  adds x25, x17, x14
  adcs x12, x6, x16
  adcs x21, x7, x5
  adcs x19, x29, x16
  adcs x22, x2, x5
  adc x4, xzr, xzr
  lsl x3, x14, #32
  lsr x23, x14, #32
  orr x24, x23, x16, lsl #32
  lsr x13, x16, #32
  orr x11, x13, x5, lsl #32
  lsr x8, x5, #32
  subs x17, x25, x3
  sbcs x6, x3, x24
  sbcs x7, x24, x11
  sbcs x29, x11, x8
  sbc x2, x8, xzr
  adds x23, x7, x14
  adcs x16, x29, x20
  adc x13, x2, xzr
  adds x5, x12, x6
  adcs x25, x21, x23
  adcs x3, x19, x16
  adcs x24, x22, x13
  adcs x11, x26, x4
  adc x8, xzr, xzr
  adds x7, x15, x3
  adcs x14, x10, x24
  adcs x29, x9, x11
  adcs x20, x17, x24
  adcs x2, x5, x11
  adc x12, x8, xzr
  lsl x6, x3, #32
  lsr x21, x3, #32
  orr x23, x21, x24, lsl #32
  lsr x19, x24, #32
  orr x16, x19, x11, lsl #32
  lsr x22, x11, #32
  orr x13, x22, x8, lsl #32
  subs x26, x7, x6
  sbcs x4, x6, x23
  sbcs x15, x23, x16
  sbcs x10, x16, x13
  sbc x9, x13, xzr
  adds x17, x15, x3
  adcs x5, x10, x8
  adc x21, x9, xzr
  adds x24, x14, x4
  adcs x19, x29, x17
  adcs x11, x20, x5
  adcs x22, x2, x21
  adcs x7, x25, x12
  csinv x6, xzr, xzr, cs
  lsr x23, x6, #32
  sub x16, xzr, x23
  lsr x13, x6, #63
  subs x15, x26, x16
  sbcs x3, x24, x23
  sbcs x10, x19, x13
  sbcs x8, x11, xzr
  sbcs x9, x22, xzr
  sbc x14, x7, xzr
  stp x15, x3, [x0, #0]
  stp x10, x8, [x0, #16]
  stp x9, x14, [x0, #32]
Lm_times384_square_end:
  ret
Lm_times384_plus:
  ldp x4, x5, [x1, #0]
  ldp x6, x7, [x2, #0]
  adds x8, x4, x6
  adcs x9, x5, x7
  ldp x10, x11, [x1, #16]
  ldp x12, x13, [x2, #16]
  adcs x14, x10, x12
  adcs x15, x11, x13
  ldp x16, x17, [x1, #32]
  ldp x19, x20, [x2, #32]
  adcs x21, x16, x19
  adcs x22, x17, x20
  adc x23, xzr, xzr
  mov x24, #0xffffffff
  subs x25, x8, x24
  mov x26, #0xffffffff00000000
  sbcs x3, x9, x26
  mov x29, #0xfffffffffffffffe
  sbcs x4, x14, x29
  mov x6, #0xffffffffffffffff
  sbcs x5, x15, x6
  sbcs x7, x21, x6
  sbcs x10, x22, x6
  sbcs xzr, x23, xzr
  csel x12, x8, x25, cc
  csel x11, x9, x3, cc
  csel x13, x14, x4, cc
  csel x16, x15, x5, cc
  csel x19, x21, x7, cc
  csel x17, x22, x10, cc
  stp x12, x11, [x0, #0]
  stp x13, x16, [x0, #16]
  stp x19, x17, [x0, #32]
Lm_times384_plus_end:
  ret
Lm_times384_sub:
  ldp x4, x5, [x1, #0]
  ldp x6, x7, [x2, #0]
  subs x8, x4, x6
  sbcs x9, x5, x7
  ldp x10, x11, [x1, #16]
  ldp x12, x13, [x2, #16]
  sbcs x14, x10, x12
  sbcs x15, x11, x13
  ldp x16, x17, [x1, #32]
  ldp x19, x20, [x2, #32]
  sbcs x21, x16, x19
  sbcs x22, x17, x20
  csinv x23, xzr, xzr, cs
  lsr x24, x23, #32
  sub x25, xzr, x24
  lsr x26, x23, #63
  subs x3, x8, x25
  sbcs x29, x9, x24
  sbcs x4, x14, x26
  sbcs x6, x15, xzr
  sbcs x5, x21, xzr
  sbc x7, x22, xzr
  stp x3, x29, [x0, #0]
  stp x4, x6, [x0, #16]
  stp x5, x7, [x0, #32]
Lm_times384_sub_end:
  ret
Lm_times384_minus:
  ldp x2, x4, [x1, #0]
  subs x5, xzr, x2
  sbcs x6, xzr, x4
  ldp x7, x8, [x1, #16]
  sbcs x9, xzr, x7
  sbcs x10, xzr, x8
  ldp x11, x12, [x1, #32]
  sbcs x13, xzr, x11
  sbcs x14, xzr, x12
  csinv x15, xzr, xzr, cs
  lsr x16, x15, #32
  sub x17, xzr, x16
  lsr x19, x15, #63
  subs x20, x5, x17
  sbcs x21, x6, x16
  sbcs x22, x9, x19
  sbcs x23, x10, xzr
  sbcs x24, x13, xzr
  sbc x25, x14, xzr
  stp x20, x21, [x0, #0]
  stp x22, x23, [x0, #16]
  stp x24, x25, [x0, #32]
Lm_times384_minus_end:
  ret
Lm_times384_half:
  ldp x2, x4, [x1, #0]
  sbfx x5, x2, #0, #1
  lsr x6, x5, #32
  lsl x7, x5, #32
  lsl x8, x5, #1
  adds x9, x2, x6
  adcs x10, x4, x7
  ldp x11, x12, [x1, #16]
  adcs x13, x11, x8
  adcs x14, x12, x5
  ldp x15, x16, [x1, #32]
  adcs x17, x15, x5
  adcs x19, x16, x5
  adc x20, xzr, xzr
  extr x21, x10, x9, #1
  extr x22, x13, x10, #1
  extr x23, x14, x13, #1
  extr x24, x17, x14, #1
  extr x25, x19, x17, #1
  extr x26, x20, x19, #1
  stp x21, x22, [x0, #0]
  stp x23, x24, [x0, #16]
  stp x25, x26, [x0, #32]
Lm_times384_half_end:
  ret
Lm_times384_unh:
  ldp x2, x4, [x1, #0]
  mov x5, #0xffffffff80000000
  subs x6, x2, x5
  mov x7, #0x800000007fffffff
  sbcs x8, x4, x7
  ldp x9, x10, [x1, #16]
  sbcs x11, x9, xzr
  sbcs x12, x10, xzr
  ldp x13, x14, [x1, #32]
  sbcs x15, x13, xzr
  sbc x16, x14, xzr
  stp x6, x8, [x0, #0]
  stp x11, x12, [x0, #16]
  stp x15, x16, [x0, #32]
Lm_times384_unh_end:
  ret
Lm_times384_raise:
  ldp x2, x4, [x1, #0]
  mov x5, #0xffffffff80000000
  adds x6, x2, x5
  mov x7, #0x800000007fffffff
  adcs x8, x4, x7
  ldp x9, x10, [x1, #16]
  adcs x11, x9, xzr
  adcs x12, x10, xzr
  ldp x13, x14, [x1, #32]
  adcs x15, x13, xzr
  adc x16, x14, xzr
  stp x6, x8, [x0, #0]
  stp x11, x12, [x0, #16]
  stp x15, x16, [x0, #32]
Lm_times384_raise_end:
  ret
Lm_times384_look:
  mov x3, #3
Lm_times384_piece:
  ldp q24, q25, [x1], #32
  tbl v0.16b, {v24.16b, v25.16b}, v19.16b
  eor v0.16b, v0.16b, v23.16b
  ldp q26, q27, [x1], #32
  tbl v1.16b, {v26.16b, v27.16b}, v19.16b
  eor v1.16b, v1.16b, v23.16b
  ldp q24, q25, [x1], #32
  tbl v2.16b, {v24.16b, v25.16b}, v19.16b
  eor v2.16b, v2.16b, v23.16b
  ldp q26, q27, [x1], #32
  tbl v3.16b, {v26.16b, v27.16b}, v19.16b
  eor v3.16b, v3.16b, v23.16b
  ldp q24, q25, [x1], #32
  tbl v4.16b, {v24.16b, v25.16b}, v19.16b
  eor v4.16b, v4.16b, v23.16b
  ldp q26, q27, [x1], #32
  tbl v5.16b, {v26.16b, v27.16b}, v19.16b
  eor v5.16b, v5.16b, v23.16b
  ldp q24, q25, [x1], #32
  tbl v6.16b, {v24.16b, v25.16b}, v19.16b
  eor v6.16b, v6.16b, v23.16b
  ldp q26, q27, [x1], #32
  tbl v7.16b, {v26.16b, v27.16b}, v19.16b
  eor v7.16b, v7.16b, v23.16b
  ldp q24, q25, [x1], #32
  tbl v8.16b, {v24.16b, v25.16b}, v19.16b
  eor v8.16b, v8.16b, v23.16b
  ldp q26, q27, [x1], #32
  tbl v9.16b, {v26.16b, v27.16b}, v19.16b
  eor v9.16b, v9.16b, v23.16b
  ldp q24, q25, [x1], #32
  tbl v10.16b, {v24.16b, v25.16b}, v19.16b
  eor v10.16b, v10.16b, v23.16b
  ldp q26, q27, [x1], #32
  tbl v11.16b, {v26.16b, v27.16b}, v19.16b
  eor v11.16b, v11.16b, v23.16b
  ldp q24, q25, [x1], #32
  tbl v12.16b, {v24.16b, v25.16b}, v19.16b
  eor v12.16b, v12.16b, v23.16b
  ldp q26, q27, [x1], #32
  tbl v13.16b, {v26.16b, v27.16b}, v19.16b
  eor v13.16b, v13.16b, v23.16b
  ldp q24, q25, [x1], #32
  tbl v14.16b, {v24.16b, v25.16b}, v19.16b
  eor v14.16b, v14.16b, v23.16b
  ldp q26, q27, [x1], #32
  tbl v15.16b, {v26.16b, v27.16b}, v19.16b
  eor v15.16b, v15.16b, v23.16b
  zip1 v29.16b, v0.16b, v1.16b
  zip2 v1.16b, v0.16b, v1.16b
  zip1 v0.16b, v2.16b, v3.16b
  zip2 v3.16b, v2.16b, v3.16b
  zip1 v2.16b, v4.16b, v5.16b
  zip2 v5.16b, v4.16b, v5.16b
  zip1 v4.16b, v6.16b, v7.16b
  zip2 v7.16b, v6.16b, v7.16b
  zip1 v6.16b, v8.16b, v9.16b
  zip2 v9.16b, v8.16b, v9.16b
  zip1 v8.16b, v10.16b, v11.16b
  zip2 v11.16b, v10.16b, v11.16b
  zip1 v10.16b, v12.16b, v13.16b
  zip2 v13.16b, v12.16b, v13.16b
  zip1 v12.16b, v14.16b, v15.16b
  zip2 v15.16b, v14.16b, v15.16b
  zip1 v14.8h, v29.8h, v0.8h
  zip2 v0.8h, v29.8h, v0.8h
  zip1 v29.8h, v2.8h, v4.8h
  zip2 v4.8h, v2.8h, v4.8h
  zip1 v2.8h, v6.8h, v8.8h
  zip2 v8.8h, v6.8h, v8.8h
  zip1 v6.8h, v10.8h, v12.8h
  zip2 v12.8h, v10.8h, v12.8h
  zip1 v10.4s, v14.4s, v29.4s
  zip2 v29.4s, v14.4s, v29.4s
  zip1 v14.4s, v2.4s, v6.4s
  zip2 v6.4s, v2.4s, v6.4s
  zip1 v2.2d, v10.2d, v14.2d
  zip2 v14.2d, v10.2d, v14.2d
  zip1 v10.2d, v29.2d, v6.2d
  zip2 v6.2d, v29.2d, v6.2d
  zip1 v29.4s, v0.4s, v4.4s
  zip2 v4.4s, v0.4s, v4.4s
  zip1 v0.4s, v8.4s, v12.4s
  zip2 v12.4s, v8.4s, v12.4s
  zip1 v8.2d, v29.2d, v0.2d
  zip2 v0.2d, v29.2d, v0.2d
  zip1 v29.2d, v4.2d, v12.2d
  zip2 v12.2d, v4.2d, v12.2d
  zip1 v4.8h, v1.8h, v3.8h
  zip2 v3.8h, v1.8h, v3.8h
  zip1 v1.8h, v5.8h, v7.8h
  zip2 v7.8h, v5.8h, v7.8h
  zip1 v5.8h, v9.8h, v11.8h
  zip2 v11.8h, v9.8h, v11.8h
  zip1 v9.8h, v13.8h, v15.8h
  zip2 v15.8h, v13.8h, v15.8h
  zip1 v13.4s, v4.4s, v1.4s
  zip2 v1.4s, v4.4s, v1.4s
  zip1 v4.4s, v5.4s, v9.4s
  zip2 v9.4s, v5.4s, v9.4s
  zip1 v5.2d, v13.2d, v4.2d
  zip2 v4.2d, v13.2d, v4.2d
  zip1 v13.2d, v1.2d, v9.2d
  zip2 v9.2d, v1.2d, v9.2d
  zip1 v1.4s, v3.4s, v7.4s
  zip2 v7.4s, v3.4s, v7.4s
  zip1 v3.4s, v11.4s, v15.4s
  zip2 v15.4s, v11.4s, v15.4s
  zip1 v11.2d, v1.2d, v3.2d
  zip2 v3.2d, v1.2d, v3.2d
  zip1 v1.2d, v7.2d, v15.2d
  zip2 v15.2d, v7.2d, v15.2d
  str q2, [x0, #0]
  str q14, [x0, #96]
  str q10, [x0, #192]
  str q6, [x0, #288]
  str q8, [x0, #384]
  str q0, [x0, #480]
  str q29, [x0, #576]
  str q12, [x0, #672]
  str q5, [x0, #768]
  str q4, [x0, #864]
  str q13, [x0, #960]
  str q9, [x0, #1056]
  str q11, [x0, #1152]
  str q3, [x0, #1248]
  str q1, [x0, #1344]
  str q15, [x0, #1440]
  add x0, x0, #16
  sub x3, x3, #1
  cbnz x3, Lm_times384_piece
  ret
Lm_times384_end:
  add sp, sp, #3, lsl #12
  add sp, sp, #1472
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
