import Gen.X86.FrodoRowsAsVnni
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `frodo_rows_as_vnni`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- A list of instructions, of length 4. -/
def frodo_as5_start : List instruction := [
  ADD (R 1) (R 1), SHR (R 9) (Imm8 1), VPTERNLOGQ (Z 31) (Z 31) (Z 31) (Imm8 0xff),
  VPSRLD (Z 31) (Z 31) (Imm8 16)]

/-- A list of instructions, of length 22. -/
def frodo_as5_head : List instruction := [
  VMOVDQA64 (Z 30) (Z 0), LEA (R 10) (AX 6 1 1 0), LEA (R 0) (AX 2 8 1 0), VPXOR (X 0) (X 0) (X 0),
  VPXOR (X 1) (X 1) (X 1), VPXOR (X 2) (X 2) (X 2), VPXOR (X 3) (X 3) (X 3),
  VPXOR (X 4) (X 4) (X 4), VPXOR (X 5) (X 5) (X 5), VPXOR (X 6) (X 6) (X 6),
  VPXOR (X 7) (X 7) (X 7), VPXOR (X 8) (X 8) (X 8), VPXOR (X 9) (X 9) (X 9),
  VPXOR (X 10) (X 10) (X 10), VPXOR (X 11) (X 11) (X 11), VPXOR (X 12) (X 12) (X 12),
  VPXOR (X 13) (X 13) (X 13), VPXOR (X 14) (X 14) (X 14), VPXOR (X 15) (X 15) (X 15),
  MOV (R 11) (R 1), AND (R 11) (Imm8 32), CMP (R 11) (Imm8 0)]

/-- A list of instructions, of length 28. -/
def frodo_as5v_odd : List instruction := [
  VMOVDQU64 (Y 16) (InMem M256 (A 2 0)), VMOVDQU64 (Y 17) (InMem M256 (AX 2 8 0 0)),
  VMOVDQU64 (Y 18) (InMem M256 (A 0 0)), VMOVDQU64 (Y 19) (InMem M256 (AX 0 8 0 0)),
  VMOVDQU64 (Y 20) (InMem M256 (A 6 0)), VPDPWSSD (Z 0) (Z 16) (Z 20),
  VPDPWSSD (Z 4) (Z 17) (Z 20), VPDPWSSD (Z 8) (Z 18) (Z 20), VPDPWSSD (Z 12) (Z 19) (Z 20),
  VMOVDQU64 (Y 21) (InMem M256 (AX 6 1 0 0)), VPDPWSSD (Z 1) (Z 16) (Z 21),
  VPDPWSSD (Z 5) (Z 17) (Z 21), VPDPWSSD (Z 9) (Z 18) (Z 21), VPDPWSSD (Z 13) (Z 19) (Z 21),
  VMOVDQU64 (Y 22) (InMem M256 (A 10 0)), VPDPWSSD (Z 2) (Z 16) (Z 22),
  VPDPWSSD (Z 6) (Z 17) (Z 22), VPDPWSSD (Z 10) (Z 18) (Z 22), VPDPWSSD (Z 14) (Z 19) (Z 22),
  VMOVDQU64 (Y 23) (InMem M256 (AX 10 1 0 0)), VPDPWSSD (Z 3) (Z 16) (Z 23),
  VPDPWSSD (Z 7) (Z 17) (Z 23), VPDPWSSD (Z 11) (Z 18) (Z 23), VPDPWSSD (Z 15) (Z 19) (Z 23),
  ADD (R 6) (Imm8 32), ADD (R 10) (Imm8 32), ADD (R 2) (Imm8 32), ADD (R 0) (Imm8 32)]

/-- A list of instructions, of length 4. -/
def frodo_as5_mid : List instruction := [
  MOV (R 11) (R 1), SHR (R 11) (Imm8 6), SHL (R 11) (Imm8 6), ADD (R 11) (R 2)]

/-- A list of instructions, of length 29. -/
def frodo_as5v_step : List instruction := [
  VMOVDQU64 (Z 16) (InMem M512 (A 2 0)), VMOVDQU64 (Z 17) (InMem M512 (AX 2 8 0 0)),
  VMOVDQU64 (Z 18) (InMem M512 (A 0 0)), VMOVDQU64 (Z 19) (InMem M512 (AX 0 8 0 0)),
  VMOVDQU64 (Z 20) (InMem M512 (A 6 0)), VPDPWSSD (Z 0) (Z 16) (Z 20),
  VPDPWSSD (Z 4) (Z 17) (Z 20), VPDPWSSD (Z 8) (Z 18) (Z 20), VPDPWSSD (Z 12) (Z 19) (Z 20),
  VMOVDQU64 (Z 21) (InMem M512 (AX 6 1 0 0)), VPDPWSSD (Z 1) (Z 16) (Z 21),
  VPDPWSSD (Z 5) (Z 17) (Z 21), VPDPWSSD (Z 9) (Z 18) (Z 21), VPDPWSSD (Z 13) (Z 19) (Z 21),
  VMOVDQU64 (Z 22) (InMem M512 (A 10 0)), VPDPWSSD (Z 2) (Z 16) (Z 22),
  VPDPWSSD (Z 6) (Z 17) (Z 22), VPDPWSSD (Z 10) (Z 18) (Z 22), VPDPWSSD (Z 14) (Z 19) (Z 22),
  VMOVDQU64 (Z 23) (InMem M512 (AX 10 1 0 0)), VPDPWSSD (Z 3) (Z 16) (Z 23),
  VPDPWSSD (Z 7) (Z 17) (Z 23), VPDPWSSD (Z 11) (Z 18) (Z 23), VPDPWSSD (Z 15) (Z 19) (Z 23),
  ADD (R 6) (Imm8 64), ADD (R 10) (Imm8 64), ADD (R 2) (Imm8 64), ADD (R 0) (Imm8 64),
  CMP (R 2) (R 11)]

/-- A list of instructions, of length 43. -/
def frodo_as5_end : List instruction := [
  VPSLLD (Z 1) (Z 1) (Imm8 16), VPTERNLOGQ (Z 0) (Z 1) (Z 31) (Imm8 0xe4),
  VPSLLD (Z 3) (Z 3) (Imm8 16), VPTERNLOGQ (Z 2) (Z 3) (Z 31) (Imm8 0xe4),
  VPSLLD (Z 5) (Z 5) (Imm8 16), VPTERNLOGQ (Z 4) (Z 5) (Z 31) (Imm8 0xe4),
  VPSLLD (Z 7) (Z 7) (Imm8 16), VPTERNLOGQ (Z 6) (Z 7) (Z 31) (Imm8 0xe4),
  VPSLLD (Z 9) (Z 9) (Imm8 16), VPTERNLOGQ (Z 8) (Z 9) (Z 31) (Imm8 0xe4),
  VPSLLD (Z 11) (Z 11) (Imm8 16), VPTERNLOGQ (Z 10) (Z 11) (Z 31) (Imm8 0xe4),
  VPSLLD (Z 13) (Z 13) (Imm8 16), VPTERNLOGQ (Z 12) (Z 13) (Z 31) (Imm8 0xe4),
  VPSLLD (Z 15) (Z 15) (Imm8 16), VPTERNLOGQ (Z 14) (Z 15) (Z 31) (Imm8 0xe4),
  VPUNPCKLDQ (Z 1) (Z 0) (Z 2), VPUNPCKHDQ (Z 0) (Z 0) (Z 2), VPADDW (Z 0) (Z 0) (Z 1),
  VPUNPCKLDQ (Z 5) (Z 4) (Z 6), VPUNPCKHDQ (Z 4) (Z 4) (Z 6), VPADDW (Z 4) (Z 4) (Z 5),
  VPUNPCKLDQ (Z 9) (Z 8) (Z 10), VPUNPCKHDQ (Z 8) (Z 8) (Z 10), VPADDW (Z 8) (Z 8) (Z 9),
  VPUNPCKLDQ (Z 13) (Z 12) (Z 14), VPUNPCKHDQ (Z 12) (Z 12) (Z 14), VPADDW (Z 12) (Z 12) (Z 13),
  VPUNPCKLQDQ (Z 1) (Z 0) (Z 8), VPUNPCKHQDQ (Z 0) (Z 0) (Z 8), VPADDW (Z 0) (Z 0) (Z 1),
  VPUNPCKLQDQ (Z 5) (Z 4) (Z 12), VPUNPCKHQDQ (Z 4) (Z 4) (Z 12), VPADDW (Z 4) (Z 4) (Z 5),
  VSHUFI64X2 (Z 1) (Z 0) (Z 4) (Imm8 0x88), VSHUFI64X2 (Z 0) (Z 0) (Z 4) (Imm8 0xdd),
  VPADDW (Z 0) (Z 0) (Z 1), LEA (R 6) (AX 10 1 0 0), SUB (R 2) (R 1), SUB (R 9) (Imm8 1),
  MOV (R 11) (R 9), AND (R 11) (Imm8 1), CMP (R 11) (Imm8 0)]

/-- A list of instructions, of length 12. -/
def frodo_as5_store : List instruction := [
  VPUNPCKLQDQ (Z 2) (Z 30) (Z 0), VPUNPCKHQDQ (Z 3) (Z 30) (Z 0),
  VSHUFI64X2 (Z 1) (Z 2) (Z 3) (Imm8 0x88), VSHUFI64X2 (Z 2) (Z 2) (Z 3) (Imm8 0xdd),
  VPADDW (Z 2) (Z 2) (Z 1), VMOVDQU64 (InMem M512 (A 7 0)) (Z 2), MOV (R 11) (R 1),
  SHL (R 11) (Imm8 3), SUB (R 6) (R 11), LEA (R 2) (AX 2 8 2 0), ADD (R 7) (Imm8 64),
  CMP (R 9) (Imm8 0)]

/-- The code between the landing pad and the return. -/
def frodo_rows_as_vnni_prog : prog :=
  .seq (.run frodo_as5_start) <|
  .seq (.loop 20 808 <|
    .seq (.loop 20 742 <|
      .seq (.run frodo_as5_head) <|
      .seq (.skip false 123 287 <|
        .run frodo_as5v_odd) <|
      .seq (.run frodo_as5_mid) <|
      .seq (.loop 301 474 <|
        .run frodo_as5v_step) <|
      .run frodo_as5_end) <|
    .run frodo_as5_store) <|
  .run frodo_leave_evex

/-- The code is the program, and the stack pointer and the arguments decide its addresses and
its jumps. -/
theorem frodo_rows_as_vnni_ok :
    routine_ok frodo_rows_as_vnni_tmc frodo_rows_as_vnni_prog 907 6 = true := by
  decide +kernel

end FrodoAsm.X86
