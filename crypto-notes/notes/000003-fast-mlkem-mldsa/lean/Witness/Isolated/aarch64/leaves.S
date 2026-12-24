#include "fastp_asm_a64.h"
/* Further routines with one fault, and pieces that Leaves.lean joins with the code of edge_a64.S. */

FASTP_TEXT enter_shifts
/* Returns DIT in bit 23. */
FASTP_LOCAL enter_shifts
  mrs x0, s3_3_c4_c2_5
  lsr x0, x0, #1
  .inst 0xd503415f // msr dit, #1
  ret
FASTP_END enter_shifts

FASTP_TEXT enter_looks
/* Branches on the return address. */
FASTP_LOCAL enter_looks
  tbz x30, #2, Lenter_looks_even
  nop
Lenter_looks_even:
  ret
FASTP_END enter_looks

FASTP_TEXT piece_byte
/* Piece: returns the low byte of the result. */
FASTP_LOCAL piece_byte
  and w0, w0, #255
  ret
FASTP_END piece_byte

FASTP_TEXT piece_doubles
/* Piece: moves bit 23 of the saved value to bit 24. */
FASTP_LOCAL piece_doubles
  add x0, x0, x0
  ret
FASTP_END piece_doubles

FASTP_TEXT piece_compares
/* Piece: sets the flags from x2. */
FASTP_LOCAL piece_compares
  cmp x2, #0
  ret
FASTP_END piece_compares

FASTP_TEXT piece_no_z
/* Piece: clears Z. */
FASTP_LOCAL piece_no_z
  ccmp x1, x1, #2, ne
  ret
FASTP_END piece_no_z

FASTP_TEXT piece_no_c
/* Piece: clears C. */
FASTP_LOCAL piece_no_c
  ccmp x1, x1, #4, ne
  ret
FASTP_END piece_no_c

FASTP_TEXT piece_sets_n
/* Piece: sets N. */
FASTP_LOCAL piece_sets_n
  ccmp x1, x1, #14, ne
  ret
FASTP_END piece_sets_n

FASTP_TEXT piece_sets_v
/* Piece: sets V. */
FASTP_LOCAL piece_sets_v
  ccmp x1, x1, #7, ne
  ret
FASTP_END piece_sets_v

FASTP_TEXT piece_moves
/* Piece: moves the low half of v0 to the high half. */
FASTP_LOCAL piece_moves
  movi v1.2d, #0
  ext v0.16b, v1.16b, v0.16b, #8
  ret
FASTP_END piece_moves

FASTP_TEXT copy_reads
/* Reads the stack. */
FASTP_LOCAL copy_reads
  ldr x4, [sp]
  add x3, x1, x2
  ldp q0, q1, [x3, #-32]
  add x3, x0, x2
Lcopy_reads_more:
  ldp q2, q3, [x1], #32
  sub x2, x2, #32
  stp q2, q3, [x0], #32
  cmp x2, #32
  b.hi Lcopy_reads_more
  stp q0, q1, [x3, #-32]
  ret
FASTP_END copy_reads

FASTP_TEXT enter_returns
/* Returns before it sets the mode. The last routine of the file. */
FASTP_LOCAL enter_returns
  mrs x0, s3_3_c4_c2_5
  ret
  .inst 0xd503415f // msr dit, #1
  dsb nsh
  isb
FASTP_END enter_returns
