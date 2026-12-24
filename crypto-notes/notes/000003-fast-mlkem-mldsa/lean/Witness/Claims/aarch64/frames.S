#include "fastp_asm_a64.h"
/* As pick_good in controls.S. */

FASTP_TEXT pick_above
/* Keeps k in a frame. */
FASTP_LOCAL pick_above
  sub sp, sp, #16
  str x2, [sp]
  ldp x3, x4, [x1]
  ldr x2, [sp]
  add sp, sp, #16
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  ret
FASTP_END pick_above

FASTP_TEXT pick_below
/* Keeps k below sp. */
FASTP_LOCAL pick_below
  stur x2, [sp, #-16]
  ldp x3, x4, [x1]
  ldur x2, [sp, #-16]
  tst x2, #1
  csel x3, x4, x3, ne
  str x3, [x0]
  ret
FASTP_END pick_below
