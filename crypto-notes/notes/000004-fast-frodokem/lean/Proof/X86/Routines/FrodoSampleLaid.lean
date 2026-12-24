import Gen.X86.FrodoSample
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `frodo_sample`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- A list of instructions, of length 13. -/
def frodo_sample_0 : List instruction := [
  ADD (R 2) (R 7), VPBROADCASTW (Y 4) (InMem M16 (A 6 0)), VPBROADCASTW (Y 5) (InMem M16 (A 6 2)),
  VPBROADCASTW (Y 6) (InMem M16 (A 6 4)), VPBROADCASTW (Y 7) (InMem M16 (A 6 6)),
  VPBROADCASTW (Y 8) (InMem M16 (A 6 8)), VPBROADCASTW (Y 9) (InMem M16 (A 6 10)),
  VPBROADCASTW (Y 10) (InMem M16 (A 6 12)), VPBROADCASTW (Y 11) (InMem M16 (A 6 14)),
  VPBROADCASTW (Y 12) (InMem M16 (A 6 16)), VPBROADCASTW (Y 13) (InMem M16 (A 6 18)),
  VPBROADCASTW (Y 14) (InMem M16 (A 6 20)), VPBROADCASTW (Y 15) (InMem M16 (A 6 22))]

/-- A list of instructions, of length 32. -/
def frodo_sample_1 : List instruction := [
  VMOVDQU (Y 0) (InMem M256 (A 7 0)), VPSRLW (Y 1) (Y 0) (Imm8 1), VPSLLW (Y 0) (Y 0) (Imm8 15),
  VPSRAW (Y 0) (Y 0) (Imm8 15), VPCMPGTW (Y 2) (Y 1) (Y 4), VPCMPGTW (Y 3) (Y 1) (Y 5),
  VPADDW (Y 2) (Y 2) (Y 3), VPCMPGTW (Y 3) (Y 1) (Y 6), VPADDW (Y 2) (Y 2) (Y 3),
  VPCMPGTW (Y 3) (Y 1) (Y 7), VPADDW (Y 2) (Y 2) (Y 3), VPCMPGTW (Y 3) (Y 1) (Y 8),
  VPADDW (Y 2) (Y 2) (Y 3), VPCMPGTW (Y 3) (Y 1) (Y 9), VPADDW (Y 2) (Y 2) (Y 3),
  VPCMPGTW (Y 3) (Y 1) (Y 10), VPADDW (Y 2) (Y 2) (Y 3), VPCMPGTW (Y 3) (Y 1) (Y 11),
  VPADDW (Y 2) (Y 2) (Y 3), VPCMPGTW (Y 3) (Y 1) (Y 12), VPADDW (Y 2) (Y 2) (Y 3),
  VPCMPGTW (Y 3) (Y 1) (Y 13), VPADDW (Y 2) (Y 2) (Y 3), VPCMPGTW (Y 3) (Y 1) (Y 14),
  VPADDW (Y 2) (Y 2) (Y 3), VPCMPGTW (Y 3) (Y 1) (Y 15), VPADDW (Y 2) (Y 2) (Y 3),
  VPSUBW (Y 2) (Y 0) (Y 2), VPXOR (Y 2) (Y 2) (Y 0), VMOVDQU (InMem M256 (A 7 0)) (Y 2),
  ADD (R 7) (Imm8 32), CMP (R 7) (R 2)]

/-- The code between the landing pad and the return. -/
def frodo_sample_prog : prog :=
  .seq (.run frodo_sample_0) <|
  .seq (.loop 74 218 <|
    .run frodo_sample_1) <|
  .run frodo_leave_vex

/-- The code is the program, and the stack pointer and the arguments decide its addresses and
its jumps. -/
theorem frodo_sample_ok :
    routine_ok frodo_sample_tmc frodo_sample_prog 221 3 = true := by
  decide +kernel

end FrodoAsm.X86
