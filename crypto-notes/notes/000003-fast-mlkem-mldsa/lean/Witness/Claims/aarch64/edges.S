#include "fastp_asm_a64.h"
#@ x18
/* The entry and copy code of edge_a64.S, each with a fault. */

FASTP_TEXT enter_clobbers
FASTP_LOCAL enter_clobbers
  mrs x0, s3_3_c4_c2_5
  .inst 0xd503415f // msr dit, #1
  mov x1, x0
  ret
FASTP_END enter_clobbers

FASTP_TEXT enter_stores
FASTP_LOCAL enter_stores
  mrs x0, s3_3_c4_c2_5
  .inst 0xd503415f // msr dit, #1
  str x0, [x1]
  ret
FASTP_END enter_stores

FASTP_TEXT enter_wanders
FASTP_LOCAL enter_wanders
  mrs x0, s3_3_c4_c2_5
  .inst 0xd503415f // msr dit, #1
Lenter_wanders_here:
  b Lenter_wanders_here
FASTP_END enter_wanders

FASTP_TEXT enter_forgets
FASTP_LOCAL enter_forgets
  movz x0, #0
  .inst 0xd503415f // msr dit, #1
  ret
FASTP_END enter_forgets

FASTP_TEXT enter_skips
/* Jumps over the barrier. */
FASTP_LOCAL enter_skips
  mrs x0, s3_3_c4_c2_5
  .inst 0xd503415f // msr dit, #1
  b Lenter_skips_end
  isb
Lenter_skips_end:
  ret
FASTP_END enter_skips

FASTP_TEXT enter_lends
FASTP_LOCAL enter_lends
  mov x0, x18
  movz x18, #0
  mov x18, x0
  ret
FASTP_END enter_lends

FASTP_TEXT copy_slips
FASTP_LOCAL copy_slips
  add x3, x1, x2
  ldp q0, q1, [x3, #-32]
  add x3, x0, x2
Lcopy_slips_more:
  ldp q2, q3, [x1], #32
  sub x2, x2, #32
  stp q2, q3, [x0], #32
  cmp x2, #32
  b.hi Lcopy_slips_more
  stp q0, q1, [x3, #-32]
  sub sp, sp, #16
  ret
FASTP_END copy_slips
