import Gen.X86.FrodoRowsSaVl
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `frodo_rows_sa_vl`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- A list of instructions, of length 5. -/
def frodo_rows_sa_vl_0 : List instruction := [
  ADD (R 1) (R 1), LEA (R 9) (AX 6 1 3 0), LEA (R 11) (AX 2 1 0 0),
  VPTERNLOGQ (Y 31) (Y 31) (Y 31) (Imm8 0xff), VPSRLD (Y 31) (Y 31) (Imm8 16)]

/-- A list of instructions, of length 30. -/
def frodo_rows_sa_vl_1 : List instruction := [
  MOV (R 0) (R 2), LEA (R 10) (AX 2 8 0 0), VMOVDQU64 (Y 24) (InMem M256 (A 0 0)),
  VMOVDQU64 (Y 25) (InMem M256 (A 10 0)), VPSLLD (Y 16) (Y 25) (Imm8 16),
  VPSRLD (Y 17) (Y 24) (Imm8 16), VPTERNLOGQ (Y 16) (Y 24) (Y 31) (Imm8 0xd8),
  VPTERNLOGQ (Y 17) (Y 25) (Y 31) (Imm8 0xe4), VMOVDQU64 (Y 24) (InMem M256 (AX 0 8 1 0)),
  VMOVDQU64 (Y 25) (InMem M256 (AX 10 8 1 0)), VPSLLD (Y 18) (Y 25) (Imm8 16),
  VPSRLD (Y 19) (Y 24) (Imm8 16), VPTERNLOGQ (Y 18) (Y 24) (Y 31) (Imm8 0xd8),
  VPTERNLOGQ (Y 19) (Y 25) (Y 31) (Imm8 0xe4), LEA (R 0) (AX 0 8 2 0), LEA (R 10) (AX 10 8 2 0),
  VMOVDQU64 (Y 24) (InMem M256 (A 0 0)), VMOVDQU64 (Y 25) (InMem M256 (A 10 0)),
  VPSLLD (Y 20) (Y 25) (Imm8 16), VPSRLD (Y 21) (Y 24) (Imm8 16),
  VPTERNLOGQ (Y 20) (Y 24) (Y 31) (Imm8 0xd8), VPTERNLOGQ (Y 21) (Y 25) (Y 31) (Imm8 0xe4),
  VMOVDQU64 (Y 24) (InMem M256 (AX 0 8 1 0)), VMOVDQU64 (Y 25) (InMem M256 (AX 10 8 1 0)),
  VPSLLD (Y 22) (Y 25) (Imm8 16), VPSRLD (Y 23) (Y 24) (Imm8 16),
  VPTERNLOGQ (Y 22) (Y 24) (Y 31) (Imm8 0xd8), VPTERNLOGQ (Y 23) (Y 25) (Y 31) (Imm8 0xe4),
  MOV (R 0) (R 6), MOV (R 10) (R 7)]

/-- A list of instructions, of length 20. -/
def frodo_rows_sa_vl_2 : List instruction := [
  VMOVDQU64 (Y 0) (InMem M256 (A 10 0)), VPSRLD (Y 1) (Y 0) (Imm8 16),
  VPBROADCASTD (Y 8) (InMem M32 (A 0 0)), VPDPWSSD (Y 0) (Y 16) (Y 8), VPDPWSSD (Y 1) (Y 17) (Y 8),
  VPBROADCASTD (Y 9) (InMem M32 (A 0 4)), VPDPWSSD (Y 0) (Y 18) (Y 9), VPDPWSSD (Y 1) (Y 19) (Y 9),
  VPBROADCASTD (Y 10) (InMem M32 (A 0 8)), VPDPWSSD (Y 0) (Y 20) (Y 10),
  VPDPWSSD (Y 1) (Y 21) (Y 10), VPBROADCASTD (Y 11) (InMem M32 (A 0 12)),
  VPDPWSSD (Y 0) (Y 22) (Y 11), VPDPWSSD (Y 1) (Y 23) (Y 11), VPSLLD (Y 1) (Y 1) (Imm8 16),
  VPTERNLOGQ (Y 0) (Y 1) (Y 31) (Imm8 0xe4), VMOVDQU64 (InMem M256 (A 10 0)) (Y 0),
  ADD (R 0) (R 1), ADD (R 10) (R 1), CMP (R 0) (R 9)]

/-- A list of instructions, of length 3. -/
def frodo_rows_sa_vl_3 : List instruction := [
  ADD (R 7) (Imm8 32), ADD (R 2) (Imm8 32), CMP (R 2) (R 11)]

/-- The code between the landing pad and the return. -/
def frodo_rows_sa_vl_prog : prog :=
  .seq (.run frodo_rows_sa_vl_0) <|
  .seq (.loop 25 338 <|
    .seq (.run frodo_rows_sa_vl_1) <|
    .seq (.loop 210 321 <|
      .run frodo_rows_sa_vl_2) <|
    .run frodo_rows_sa_vl_3) <|
  .run frodo_leave_evex

/-- The code is the program, and the stack pointer and the arguments decide its addresses and
its jumps. -/
theorem frodo_rows_sa_vl_ok :
    routine_ok frodo_rows_sa_vl_tmc frodo_rows_sa_vl_prog 437 5 = true := by
  decide +kernel

end FrodoAsm.X86
