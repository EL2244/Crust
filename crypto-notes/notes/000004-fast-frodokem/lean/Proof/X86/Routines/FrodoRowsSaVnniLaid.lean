import Gen.X86.FrodoRowsSaVnni
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `frodo_rows_sa_vnni`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- A list of instructions, of length 8. -/
def frodo_sa5_start : List instruction := [
  ADD (R 1) (R 1), LEA (R 9) (AX 6 1 3 0), LEA (R 11) (AX 2 1 0 0),
  VPTERNLOGQ (Z 31) (Z 31) (Z 31) (Imm8 0xff), VPSRLD (Z 31) (Z 31) (Imm8 16), MOV (R 0) (R 1),
  AND (R 0) (Imm8 32), CMP (R 0) (Imm8 0)]

/-- A list of instructions, of length 30. -/
def frodo_sa5_head_ymm : List instruction := [
  MOV (R 0) (R 2), LEA (R 10) (AX 2 8 0 0), VMOVDQU64 (Y 24) (InMem M256 (A 0 0)),
  VMOVDQU64 (Y 25) (InMem M256 (A 10 0)), VPSLLD (Z 16) (Z 25) (Imm8 16),
  VPSRLD (Z 17) (Z 24) (Imm8 16), VPTERNLOGQ (Z 16) (Z 24) (Z 31) (Imm8 0xd8),
  VPTERNLOGQ (Z 17) (Z 25) (Z 31) (Imm8 0xe4), VMOVDQU64 (Y 24) (InMem M256 (AX 0 8 1 0)),
  VMOVDQU64 (Y 25) (InMem M256 (AX 10 8 1 0)), VPSLLD (Z 18) (Z 25) (Imm8 16),
  VPSRLD (Z 19) (Z 24) (Imm8 16), VPTERNLOGQ (Z 18) (Z 24) (Z 31) (Imm8 0xd8),
  VPTERNLOGQ (Z 19) (Z 25) (Z 31) (Imm8 0xe4), LEA (R 0) (AX 0 8 2 0), LEA (R 10) (AX 10 8 2 0),
  VMOVDQU64 (Y 24) (InMem M256 (A 0 0)), VMOVDQU64 (Y 25) (InMem M256 (A 10 0)),
  VPSLLD (Z 20) (Z 25) (Imm8 16), VPSRLD (Z 21) (Z 24) (Imm8 16),
  VPTERNLOGQ (Z 20) (Z 24) (Z 31) (Imm8 0xd8), VPTERNLOGQ (Z 21) (Z 25) (Z 31) (Imm8 0xe4),
  VMOVDQU64 (Y 24) (InMem M256 (AX 0 8 1 0)), VMOVDQU64 (Y 25) (InMem M256 (AX 10 8 1 0)),
  VPSLLD (Z 22) (Z 25) (Imm8 16), VPSRLD (Z 23) (Z 24) (Imm8 16),
  VPTERNLOGQ (Z 22) (Z 24) (Z 31) (Imm8 0xd8), VPTERNLOGQ (Z 23) (Z 25) (Z 31) (Imm8 0xe4),
  MOV (R 0) (R 6), MOV (R 10) (R 7)]

/-- A list of instructions, of length 20. -/
def frodo_sa5v_row_ymm : List instruction := [
  VMOVDQU64 (Y 0) (InMem M256 (A 10 0)), VPSRLD (Z 1) (Z 0) (Imm8 16),
  VPBROADCASTD (Z 8) (InMem M32 (A 0 0)), VPDPWSSD (Z 0) (Z 16) (Z 8), VPDPWSSD (Z 1) (Z 17) (Z 8),
  VPBROADCASTD (Z 9) (InMem M32 (A 0 4)), VPDPWSSD (Z 0) (Z 18) (Z 9), VPDPWSSD (Z 1) (Z 19) (Z 9),
  VPBROADCASTD (Z 10) (InMem M32 (A 0 8)), VPDPWSSD (Z 0) (Z 20) (Z 10),
  VPDPWSSD (Z 1) (Z 21) (Z 10), VPBROADCASTD (Z 11) (InMem M32 (A 0 12)),
  VPDPWSSD (Z 0) (Z 22) (Z 11), VPDPWSSD (Z 1) (Z 23) (Z 11), VPSLLD (Z 1) (Z 1) (Imm8 16),
  VPTERNLOGQ (Z 0) (Z 1) (Z 31) (Imm8 0xe4), VMOVDQU64 (InMem M256 (A 10 0)) (Y 0),
  ADD (R 0) (R 1), ADD (R 10) (R 1), CMP (R 0) (R 9)]

/-- A list of instructions, of length 2. -/
def frodo_sa5_end_ymm : List instruction := [
  ADD (R 7) (Imm8 32), ADD (R 2) (Imm8 32)]

/-- A list of instructions, of length 30. -/
def frodo_sa5_head_zmm : List instruction := [
  MOV (R 0) (R 2), LEA (R 10) (AX 2 8 0 0), VMOVDQU64 (Z 24) (InMem M512 (A 0 0)),
  VMOVDQU64 (Z 25) (InMem M512 (A 10 0)), VPSLLD (Z 16) (Z 25) (Imm8 16),
  VPSRLD (Z 17) (Z 24) (Imm8 16), VPTERNLOGQ (Z 16) (Z 24) (Z 31) (Imm8 0xd8),
  VPTERNLOGQ (Z 17) (Z 25) (Z 31) (Imm8 0xe4), VMOVDQU64 (Z 24) (InMem M512 (AX 0 8 1 0)),
  VMOVDQU64 (Z 25) (InMem M512 (AX 10 8 1 0)), VPSLLD (Z 18) (Z 25) (Imm8 16),
  VPSRLD (Z 19) (Z 24) (Imm8 16), VPTERNLOGQ (Z 18) (Z 24) (Z 31) (Imm8 0xd8),
  VPTERNLOGQ (Z 19) (Z 25) (Z 31) (Imm8 0xe4), LEA (R 0) (AX 0 8 2 0), LEA (R 10) (AX 10 8 2 0),
  VMOVDQU64 (Z 24) (InMem M512 (A 0 0)), VMOVDQU64 (Z 25) (InMem M512 (A 10 0)),
  VPSLLD (Z 20) (Z 25) (Imm8 16), VPSRLD (Z 21) (Z 24) (Imm8 16),
  VPTERNLOGQ (Z 20) (Z 24) (Z 31) (Imm8 0xd8), VPTERNLOGQ (Z 21) (Z 25) (Z 31) (Imm8 0xe4),
  VMOVDQU64 (Z 24) (InMem M512 (AX 0 8 1 0)), VMOVDQU64 (Z 25) (InMem M512 (AX 10 8 1 0)),
  VPSLLD (Z 22) (Z 25) (Imm8 16), VPSRLD (Z 23) (Z 24) (Imm8 16),
  VPTERNLOGQ (Z 22) (Z 24) (Z 31) (Imm8 0xd8), VPTERNLOGQ (Z 23) (Z 25) (Z 31) (Imm8 0xe4),
  MOV (R 0) (R 6), MOV (R 10) (R 7)]

/-- A list of instructions, of length 20. -/
def frodo_sa5v_row_zmm : List instruction := [
  VMOVDQU64 (Z 0) (InMem M512 (A 10 0)), VPSRLD (Z 1) (Z 0) (Imm8 16),
  VPBROADCASTD (Z 8) (InMem M32 (A 0 0)), VPDPWSSD (Z 0) (Z 16) (Z 8), VPDPWSSD (Z 1) (Z 17) (Z 8),
  VPBROADCASTD (Z 9) (InMem M32 (A 0 4)), VPDPWSSD (Z 0) (Z 18) (Z 9), VPDPWSSD (Z 1) (Z 19) (Z 9),
  VPBROADCASTD (Z 10) (InMem M32 (A 0 8)), VPDPWSSD (Z 0) (Z 20) (Z 10),
  VPDPWSSD (Z 1) (Z 21) (Z 10), VPBROADCASTD (Z 11) (InMem M32 (A 0 12)),
  VPDPWSSD (Z 0) (Z 22) (Z 11), VPDPWSSD (Z 1) (Z 23) (Z 11), VPSLLD (Z 1) (Z 1) (Imm8 16),
  VPTERNLOGQ (Z 0) (Z 1) (Z 31) (Imm8 0xe4), VMOVDQU64 (InMem M512 (A 10 0)) (Z 0),
  ADD (R 0) (R 1), ADD (R 10) (R 1), CMP (R 0) (R 9)]

/-- A list of instructions, of length 3. -/
def frodo_sa5_end_zmm : List instruction := [
  ADD (R 7) (Imm8 64), ADD (R 2) (Imm8 64), CMP (R 2) (R 11)]

/-- The code between the landing pad and the return. -/
def frodo_rows_sa_vnni_prog : prog :=
  .seq (.run frodo_sa5_start) <|
  .seq (.skip false 42 354 <|
    .seq (.run frodo_sa5_head_ymm) <|
    .seq (.loop 227 346 <|
      .run frodo_sa5v_row_ymm) <|
    .run frodo_sa5_end_ymm) <|
  .seq (.loop 354 675 <|
    .seq (.run frodo_sa5_head_zmm) <|
    .seq (.loop 539 658 <|
      .run frodo_sa5v_row_zmm) <|
    .run frodo_sa5_end_zmm) <|
  .run frodo_leave_evex

/-- The code is the program, and the stack pointer and the arguments decide its addresses and
its jumps. -/
theorem frodo_rows_sa_vnni_ok :
    routine_ok frodo_rows_sa_vnni_tmc frodo_rows_sa_vnni_prog 774 5 = true := by
  decide +kernel

end FrodoAsm.X86
