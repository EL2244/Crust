import Gen.X86.FrodoRowsAsAvx2
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `frodo_rows_as_avx2`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- The code between the landing pad and the return. -/
def frodo_rows_as_avx2_prog : prog :=
  .seq (.seq (.run frodo_as2_start) <|
    .loop 14 270 <|
      .seq (.run frodo_as2_head) <|
      .seq (.loop 54 150 <|
        .run frodo_as2_step) <|
      .run frodo_as2_end) <|
  .run frodo_leave_vex

/-- The code is the program, and the stack pointer and the arguments decide its addresses and
its jumps. -/
theorem frodo_rows_as_avx2_ok :
    routine_ok frodo_rows_as_avx2_tmc frodo_rows_as_avx2_prog 273 6 = true := by
  decide +kernel

end FrodoAsm.X86
