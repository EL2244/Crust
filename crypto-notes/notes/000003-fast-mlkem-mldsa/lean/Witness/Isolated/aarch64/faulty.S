#include "fastp_asm_a64.h"
#@ x18
/* The entry and copy code of edge_a64.S, each with one fault. */

FASTP_TEXT enter_tbz
/* Skips the barriers if DIT is clear. */
FASTP_LOCAL enter_tbz
  mrs x0, s3_3_c4_c2_5
  tbz x0, #24, Lenter_tbz_bare
  .inst 0xd503415f // msr dit, #1
  dsb nsh
  isb
  ret
Lenter_tbz_bare:
  .inst 0xd503415f // msr dit, #1
  ret
FASTP_END enter_tbz

FASTP_TEXT enter_cbz
/* The same. */
FASTP_LOCAL enter_cbz
  mrs x0, s3_3_c4_c2_5
  cbz x0, Lenter_cbz_bare
  .inst 0xd503415f // msr dit, #1
  dsb nsh
  isb
  ret
Lenter_cbz_bare:
  .inst 0xd503415f // msr dit, #1
  ret
FASTP_END enter_cbz

FASTP_TEXT enter_bne
/* Skips the barriers if Z is clear. */
FASTP_LOCAL enter_bne
  mrs x0, s3_3_c4_c2_5
  b.ne Lenter_bne_bare
  .inst 0xd503415f // msr dit, #1
  dsb nsh
  isb
  ret
Lenter_bne_bare:
  .inst 0xd503415f // msr dit, #1
  ret
FASTP_END enter_bne

FASTP_TEXT enter_bl
/* Sets DIT in a call, before the barriers. */
FASTP_LOCAL enter_bl
  mrs x0, s3_3_c4_c2_5
  bl Lenter_bl_bare
  .inst 0xd503415f // msr dit, #1
  dsb nsh
  isb
  ret
Lenter_bl_bare:
  .inst 0xd503415f // msr dit, #1
  ret
FASTP_END enter_bl

FASTP_TEXT copy_stays
/* Does not return. */
FASTP_LOCAL copy_stays
  add x3, x1, x2
  ldp q0, q1, [x3, #-32]
  add x3, x0, x2
Lcopy_stays_more:
  ldp q2, q3, [x1], #32
  sub x2, x2, #32
  stp q2, q3, [x0], #32
  cmp x2, #32
  b.hi Lcopy_stays_more
  stp q0, q1, [x3, #-32]
Lcopy_stays_here:
  b Lcopy_stays_here
FASTP_END copy_stays

FASTP_TEXT copy_lends
/* Changes x18 and restores it. */
FASTP_LOCAL copy_lends
  mov x4, x18
  movz x18, #0
  mov x18, x4
  add x3, x1, x2
  ldp q0, q1, [x3, #-32]
  add x3, x0, x2
Lcopy_lends_more:
  ldp q2, q3, [x1], #32
  sub x2, x2, #32
  stp q2, q3, [x0], #32
  cmp x2, #32
  b.hi Lcopy_lends_more
  stp q0, q1, [x3, #-32]
  ret
FASTP_END copy_lends

FASTP_TEXT copy_rounds
/* Changes FPCR and restores it. */
FASTP_LOCAL copy_rounds
  mrs x4, fpcr
  movz x5, #64, lsl #16
  msr fpcr, x5
  msr fpcr, x4
  add x3, x1, x2
  ldp q0, q1, [x3, #-32]
  add x3, x0, x2
Lcopy_rounds_more:
  ldp q2, q3, [x1], #32
  sub x2, x2, #32
  stp q2, q3, [x0], #32
  cmp x2, #32
  b.hi Lcopy_rounds_more
  stp q0, q1, [x3, #-32]
  ret
FASTP_END copy_rounds

FASTP_TEXT copy_clears
/* Clears DIT and restores it. */
FASTP_LOCAL copy_clears
  mrs x4, s3_3_c4_c2_5
  msr s3_3_c4_c2_5, xzr
  msr s3_3_c4_c2_5, x4
  add x3, x1, x2
  ldp q0, q1, [x3, #-32]
  add x3, x0, x2
Lcopy_clears_more:
  ldp q2, q3, [x1], #32
  sub x2, x2, #32
  stp q2, q3, [x0], #32
  cmp x2, #32
  b.hi Lcopy_clears_more
  stp q0, q1, [x3, #-32]
  ret
FASTP_END copy_clears
