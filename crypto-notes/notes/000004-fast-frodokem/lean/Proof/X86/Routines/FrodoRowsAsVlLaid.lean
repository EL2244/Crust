import Gen.X86.FrodoRowsAsVl
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `frodo_rows_as_vl`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- A list of instructions, of length 4. -/
def frodo_rows_as_vl_0 : List instruction := [
  ADD (R 1) (R 1), SHR (R 9) (Imm8 1), VPTERNLOGQ (Y 31) (Y 31) (Y 31) (Imm8 0xff),
  VPSRLD (Y 31) (Y 31) (Imm8 16)]

/-- A list of instructions, of length 20. -/
def frodo_rows_as_vl_1 : List instruction := [
  VMOVDQA64 (Y 30) (Y 0), LEA (R 10) (AX 6 1 1 0), LEA (R 0) (AX 2 8 1 0), VPXOR (X 0) (X 0) (X 0),
  VPXOR (X 1) (X 1) (X 1), VPXOR (X 2) (X 2) (X 2), VPXOR (X 3) (X 3) (X 3),
  VPXOR (X 4) (X 4) (X 4), VPXOR (X 5) (X 5) (X 5), VPXOR (X 6) (X 6) (X 6),
  VPXOR (X 7) (X 7) (X 7), VPXOR (X 8) (X 8) (X 8), VPXOR (X 9) (X 9) (X 9),
  VPXOR (X 10) (X 10) (X 10), VPXOR (X 11) (X 11) (X 11), VPXOR (X 12) (X 12) (X 12),
  VPXOR (X 13) (X 13) (X 13), VPXOR (X 14) (X 14) (X 14), VPXOR (X 15) (X 15) (X 15),
  LEA (R 11) (AX 2 1 0 0)]

/-- A list of instructions, of length 29. -/
def frodo_rows_as_vl_2 : List instruction := [
  VMOVDQU64 (Y 16) (InMem M256 (A 2 0)), VMOVDQU64 (Y 17) (InMem M256 (AX 2 8 0 0)),
  VMOVDQU64 (Y 18) (InMem M256 (A 0 0)), VMOVDQU64 (Y 19) (InMem M256 (AX 0 8 0 0)),
  VMOVDQU64 (Y 20) (InMem M256 (A 6 0)), VPDPWSSD (Y 0) (Y 16) (Y 20),
  VPDPWSSD (Y 4) (Y 17) (Y 20), VPDPWSSD (Y 8) (Y 18) (Y 20), VPDPWSSD (Y 12) (Y 19) (Y 20),
  VMOVDQU64 (Y 21) (InMem M256 (AX 6 1 0 0)), VPDPWSSD (Y 1) (Y 16) (Y 21),
  VPDPWSSD (Y 5) (Y 17) (Y 21), VPDPWSSD (Y 9) (Y 18) (Y 21), VPDPWSSD (Y 13) (Y 19) (Y 21),
  VMOVDQU64 (Y 22) (InMem M256 (A 10 0)), VPDPWSSD (Y 2) (Y 16) (Y 22),
  VPDPWSSD (Y 6) (Y 17) (Y 22), VPDPWSSD (Y 10) (Y 18) (Y 22), VPDPWSSD (Y 14) (Y 19) (Y 22),
  VMOVDQU64 (Y 23) (InMem M256 (AX 10 1 0 0)), VPDPWSSD (Y 3) (Y 16) (Y 23),
  VPDPWSSD (Y 7) (Y 17) (Y 23), VPDPWSSD (Y 11) (Y 18) (Y 23), VPDPWSSD (Y 15) (Y 19) (Y 23),
  ADD (R 6) (Imm8 32), ADD (R 10) (Imm8 32), ADD (R 2) (Imm8 32), ADD (R 0) (Imm8 32),
  CMP (R 2) (R 11)]

/-- A list of instructions, of length 43. -/
def frodo_rows_as_vl_3 : List instruction := [
  VPSLLD (Y 1) (Y 1) (Imm8 16), VPTERNLOGQ (Y 0) (Y 1) (Y 31) (Imm8 0xe4),
  VPSLLD (Y 3) (Y 3) (Imm8 16), VPTERNLOGQ (Y 2) (Y 3) (Y 31) (Imm8 0xe4),
  VPSLLD (Y 5) (Y 5) (Imm8 16), VPTERNLOGQ (Y 4) (Y 5) (Y 31) (Imm8 0xe4),
  VPSLLD (Y 7) (Y 7) (Imm8 16), VPTERNLOGQ (Y 6) (Y 7) (Y 31) (Imm8 0xe4),
  VPSLLD (Y 9) (Y 9) (Imm8 16), VPTERNLOGQ (Y 8) (Y 9) (Y 31) (Imm8 0xe4),
  VPSLLD (Y 11) (Y 11) (Imm8 16), VPTERNLOGQ (Y 10) (Y 11) (Y 31) (Imm8 0xe4),
  VPSLLD (Y 13) (Y 13) (Imm8 16), VPTERNLOGQ (Y 12) (Y 13) (Y 31) (Imm8 0xe4),
  VPSLLD (Y 15) (Y 15) (Imm8 16), VPTERNLOGQ (Y 14) (Y 15) (Y 31) (Imm8 0xe4),
  VPUNPCKLDQ (Y 1) (Y 0) (Y 2), VPUNPCKHDQ (Y 0) (Y 0) (Y 2), VPADDW (Y 0) (Y 0) (Y 1),
  VPUNPCKLDQ (Y 5) (Y 4) (Y 6), VPUNPCKHDQ (Y 4) (Y 4) (Y 6), VPADDW (Y 4) (Y 4) (Y 5),
  VPUNPCKLDQ (Y 9) (Y 8) (Y 10), VPUNPCKHDQ (Y 8) (Y 8) (Y 10), VPADDW (Y 8) (Y 8) (Y 9),
  VPUNPCKLDQ (Y 13) (Y 12) (Y 14), VPUNPCKHDQ (Y 12) (Y 12) (Y 14), VPADDW (Y 12) (Y 12) (Y 13),
  VPUNPCKLQDQ (Y 1) (Y 0) (Y 8), VPUNPCKHQDQ (Y 0) (Y 0) (Y 8), VPADDW (Y 0) (Y 0) (Y 1),
  VPUNPCKLQDQ (Y 5) (Y 4) (Y 12), VPUNPCKHQDQ (Y 4) (Y 4) (Y 12), VPADDW (Y 4) (Y 4) (Y 5),
  VSHUFI64X2 (Y 1) (Y 0) (Y 4) (Imm8 0), VSHUFI64X2 (Y 0) (Y 0) (Y 4) (Imm8 3),
  VPADDW (Y 0) (Y 0) (Y 1), LEA (R 6) (AX 10 1 0 0), SUB (R 2) (R 1), SUB (R 9) (Imm8 1),
  MOV (R 11) (R 9), AND (R 11) (Imm8 1), CMP (R 11) (Imm8 0)]

/-- A list of instructions, of length 10. -/
def frodo_rows_as_vl_4 : List instruction := [
  VPUNPCKLQDQ (Y 2) (Y 30) (Y 0), VPUNPCKHQDQ (Y 3) (Y 30) (Y 0),
  VMOVDQU64 (InMem M256 (A 7 0)) (Y 2), VMOVDQU64 (InMem M256 (A 7 32)) (Y 3), MOV (R 11) (R 1),
  SHL (R 11) (Imm8 3), SUB (R 6) (R 11), LEA (R 2) (AX 2 8 2 0), ADD (R 7) (Imm8 64),
  CMP (R 9) (Imm8 0)]

/-- The code between the landing pad and the return. -/
def frodo_rows_as_vl_prog : prog :=
  .seq (.run frodo_rows_as_vl_0) <|
  .seq (.loop 20 564 <|
    .seq (.loop 20 511 <|
      .seq (.run frodo_rows_as_vl_1) <|
      .seq (.loop 110 283 <|
        .run frodo_rows_as_vl_2) <|
      .run frodo_rows_as_vl_3) <|
    .run frodo_rows_as_vl_4) <|
  .run frodo_leave_evex

/-- The code is the program, and the stack pointer and the arguments decide its addresses and
its jumps. -/
theorem frodo_rows_as_vl_ok :
    routine_ok frodo_rows_as_vl_tmc frodo_rows_as_vl_prog 663 6 = true := by
  decide +kernel

end FrodoAsm.X86
