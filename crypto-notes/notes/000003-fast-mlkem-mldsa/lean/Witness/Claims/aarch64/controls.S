#include "fastp_asm_a64.h"
#@ x18
/* void f(uint64_t out[2], const uint64_t pair[2], uint64_t k): out[0] = pair[k & 1]. */

FASTP_TEXT pick_good
/* Correct. */
FASTP_LOCAL pick_good
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  ret
FASTP_END pick_good

FASTP_TEXT pick_saves
/* Correct; it keeps x19, x30 and d8 on the stack. */
FASTP_LOCAL pick_saves
  stp x19, x30, [sp, #-32]!
  str d8, [sp, #16]
  mov x19, xzr
  mov x30, xzr
  movi v8.2d, #0
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  ldr d8, [sp, #16]
  ldp x19, x30, [sp], #32
  ret
FASTP_END pick_saves

FASTP_TEXT pick_shifts
/* Shifts secrets in a vector register. */
FASTP_LOCAL pick_shifts
  ldr q0, [x1]
  ushr v0.8h, v0.8h, #1
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  ret
FASTP_END pick_shifts

FASTP_TEXT pick_branches
/* Branches on k. */
FASTP_LOCAL pick_branches
  ldp x3, x4, [x1]
  tbz x2, #0, Lpick_branches_keep
  mov x3, x4
Lpick_branches_keep:
  str x3, [x0]
  ret
FASTP_END pick_branches

FASTP_TEXT pick_indexes
/* Loads at an address that depends on k. */
FASTP_LOCAL pick_indexes
  and x2, x2, #1
  ldr x3, [x1, x2, lsl #3]
  str x3, [x0]
  ret
FASTP_END pick_indexes

FASTP_TEXT pick_rounds
/* Uses a rounding shift, which is not listed under DIT, on secrets. */
FASTP_LOCAL pick_rounds
  ldr q0, [x1]
  urshr v0.8h, v0.8h, #1
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  ret
FASTP_END pick_rounds

FASTP_TEXT pick_moves
/* Moves a secret from a general to a vector register. */
FASTP_LOCAL pick_moves
  fmov d0, x2
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  ret
FASTP_END pick_moves

FASTP_TEXT pick_overruns
/* Writes after the first buffer. */
FASTP_LOCAL pick_overruns
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  str x3, [x0, #16]
  ret
FASTP_END pick_overruns

FASTP_TEXT pick_overreads
/* Reads after the second buffer. */
FASTP_LOCAL pick_overreads
  ldr x5, [x1, #16]
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  ret
FASTP_END pick_overreads

FASTP_TEXT pick_defaces
/* Stores into the buffer that is only to be read. */
FASTP_LOCAL pick_defaces
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  str x4, [x1, #8]
  ret
FASTP_END pick_defaces

FASTP_TEXT pick_smears
/* Writes the second word of the first buffer. */
FASTP_LOCAL pick_smears
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  str x3, [x0, #8]
  ret
FASTP_END pick_smears

FASTP_TEXT pick_forgets
/* Does not restore x19. */
FASTP_LOCAL pick_forgets
  mov x19, xzr
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  ret
FASTP_END pick_forgets

FASTP_TEXT pick_drops
/* Does not restore d8. */
FASTP_LOCAL pick_drops
  movi v8.2d, #0
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  ret
FASTP_END pick_drops

FASTP_TEXT pick_takes
/* Changes the platform register. */
FASTP_LOCAL pick_takes
  mov x18, xzr
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  ret
FASTP_END pick_takes

FASTP_TEXT pick_resets
/* Writes FPCR. */
FASTP_LOCAL pick_resets
  msr fpcr, xzr
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  ret
FASTP_END pick_resets

FASTP_TEXT pick_clears
/* Leaves DIT clear. */
FASTP_LOCAL pick_clears
  msr s3_3_c4_c2_5, xzr
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  ret
FASTP_END pick_clears

FASTP_TEXT pick_toggles
/* Clears DIT and writes back the value read. */
FASTP_LOCAL pick_toggles
  mrs x9, s3_3_c4_c2_5
  msr s3_3_c4_c2_5, xzr
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  msr s3_3_c4_c2_5, x9
  ret
FASTP_END pick_toggles

FASTP_TEXT pick_slips
/* Returns with sp 16 bytes too low. */
FASTP_LOCAL pick_slips
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  sub sp, sp, #16
  ret
FASTP_END pick_slips

FASTP_TEXT pick_wanders
/* Returns to another address. */
FASTP_LOCAL pick_wanders
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  add x30, x30, #4
  ret
FASTP_END pick_wanders

FASTP_TEXT pick_hangs
/* Does not end. */
FASTP_LOCAL pick_hangs
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
Lpick_hangs_again:
  b Lpick_hangs_again
FASTP_END pick_hangs

FASTP_TEXT pick_traps
/* Accesses the stack while sp is not a multiple of 16. */
FASTP_LOCAL pick_traps
  sub sp, sp, #8
  str x2, [sp]
  add sp, sp, #8
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  ret
FASTP_END pick_traps

FASTP_TEXT pick_swaps
/* Picks the other word. */
FASTP_LOCAL pick_swaps
  ldp x3, x4, [x1]
  tst x2, #1
  csel x3, x4, x3, eq
  str x3, [x0]
  ret
FASTP_END pick_swaps

FASTP_TEXT pick_idles
/* Writes nothing. */
FASTP_LOCAL pick_idles
  ret
FASTP_END pick_idles

/* uint64_t f(const uint64_t *const at[1]): returns at[0][1]. */

FASTP_TEXT follow_good
/* Correct. */
FASTP_LOCAL follow_good
  ldr x1, [x0]
  ldr x0, [x1, #8]
  ret
FASTP_END follow_good

FASTP_TEXT follow_early
/* Also reads at[0][0]. */
FASTP_LOCAL follow_early
  ldr x1, [x0]
  ldp x2, x0, [x1]
  ret
FASTP_END follow_early

FASTP_TEXT follow_twice
/* Prefetches from the address at[0][1]. */
FASTP_LOCAL follow_twice
  ldr x1, [x0]
  ldr x0, [x1, #8]
  prfm pldl1keep, [x0]
  ret
FASTP_END follow_twice

FASTP_TEXT follow_short
/* Returns the pointer. */
FASTP_LOCAL follow_short
  ldr x0, [x0]
  ret
FASTP_END follow_short
