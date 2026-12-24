import Gen.X86.FrodoAesAsVl
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `frodo_aes_as_vl`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- A list of instructions, of length 10. -/
def frodo_as_vl_shape : List instruction := [
  MOV (R 5) (R 9), SUB (R 5) (Imm8 1), SHR (R 5) (Imm8 4), MOV (E 10) (Imm32 13108),
  IMUL (R 5) (R 10), SHR (R 5) (Imm8 16), XOR (E 10) (E 10), MOV (R 11) (R 9), SHL (R 11) (Imm8 3),
  MOV (E 12) (Imm32 64)]

/-- A list of instructions, of length 11. -/
def frodo_as_vl_keys : List instruction := [
  VBROADCASTI32X4 (Y 31) (InMem M128 (A 2 48)), VBROADCASTI32X4 (Y 30) (InMem M128 (A 2 64)),
  VBROADCASTI32X4 (Y 29) (InMem M128 (A 2 80)), VBROADCASTI32X4 (Y 28) (InMem M128 (A 2 96)),
  VBROADCASTI32X4 (Y 27) (InMem M128 (A 2 112)), VBROADCASTI32X4 (Y 0) (InMem M128 (A 2 128)),
  VMOVDQU64 (InMem M256 (A 14 5568)) (Y 0), VBROADCASTI32X4 (Y 0) (InMem M128 (A 2 144)),
  VMOVDQU64 (InMem M256 (A 14 5632)) (Y 0), VBROADCASTI32X4 (Y 0) (InMem M128 (A 2 160)),
  VMOVDQU64 (InMem M256 (A 14 5696)) (Y 0)]

/-- A list of instructions, of length 61. -/
def frodo_as_vl_head : List instruction := [
  VMOVDQU64 (Y 24) (InMem M256 (AX 14 8 0 30720)), VMOVDQU64 (Y 25) (InMem M256 (AX 14 8 0 30752)),
  VPXOR (X 0) (X 0) (X 0), VPXOR (X 1) (X 1) (X 1), VPXOR (X 2) (X 2) (X 2),
  VPXOR (X 3) (X 3) (X 3), VPXOR (X 4) (X 4) (X 4), VPXOR (X 5) (X 5) (X 5),
  VPXOR (X 6) (X 6) (X 6), VPXOR (X 7) (X 7) (X 7), VPXOR (X 8) (X 8) (X 8),
  VPXOR (X 9) (X 9) (X 9), VPXOR (X 10) (X 10) (X 10), VPXOR (X 11) (X 11) (X 11),
  VPXOR (X 12) (X 12) (X 12), VPXOR (X 13) (X 13) (X 13), VPXOR (X 14) (X 14) (X 14),
  VPXOR (X 15) (X 15) (X 15), VBROADCASTI32X4 (Y 19) (InMem M128 (A 14 27904)),
  VPXORQ (Y 18) (Y 19) (Y 24), VPXORQ (Y 19) (Y 19) (Y 25), VAESENC (Y 18) (Y 18) (Y 31),
  VAESENC (Y 19) (Y 19) (Y 31), VAESENC (Y 18) (Y 18) (Y 30), VAESENC (Y 19) (Y 19) (Y 30),
  VAESENC (Y 18) (Y 18) (Y 29), VAESENC (Y 19) (Y 19) (Y 29), VAESENC (Y 20) (Y 18) (Y 28),
  VAESENC (Y 21) (Y 19) (Y 28), VAESENC (Y 20) (Y 20) (Y 27), VAESENC (Y 21) (Y 21) (Y 27),
  VAESENC (Y 20) (Y 20) (InMem M256 (A 14 5568)), VAESENC (Y 21) (Y 21) (InMem M256 (A 14 5568)),
  VAESENC (Y 22) (Y 20) (InMem M256 (A 14 5632)), VAESENC (Y 23) (Y 21) (InMem M256 (A 14 5632)),
  VAESENCLAST (Y 16) (Y 22) (InMem M256 (A 14 5696)),
  VAESENCLAST (Y 17) (Y 23) (InMem M256 (A 14 5696)),
  VBROADCASTI32X4 (Y 19) (InMem M128 (A 14 27920)), VPXORQ (Y 18) (Y 19) (Y 24),
  VPXORQ (Y 19) (Y 19) (Y 25), VAESENC (Y 18) (Y 18) (Y 31), VAESENC (Y 19) (Y 19) (Y 31),
  VAESENC (Y 18) (Y 18) (Y 30), VAESENC (Y 19) (Y 19) (Y 30), VAESENC (Y 18) (Y 18) (Y 29),
  VAESENC (Y 19) (Y 19) (Y 29), VAESENC (Y 20) (Y 18) (Y 28), VAESENC (Y 21) (Y 19) (Y 28),
  VAESENC (Y 20) (Y 20) (Y 27), VAESENC (Y 21) (Y 21) (Y 27),
  VAESENC (Y 20) (Y 20) (InMem M256 (A 14 5568)), VAESENC (Y 21) (Y 21) (InMem M256 (A 14 5568)),
  VBROADCASTI32X4 (Y 19) (InMem M128 (A 14 27936)), VPXORQ (Y 18) (Y 19) (Y 24),
  VPXORQ (Y 19) (Y 19) (Y 25), VAESENC (Y 18) (Y 18) (Y 31), VAESENC (Y 19) (Y 19) (Y 31),
  VAESENC (Y 18) (Y 18) (Y 30), VAESENC (Y 19) (Y 19) (Y 30), VAESENC (Y 18) (Y 18) (Y 29),
  VAESENC (Y 19) (Y 19) (Y 29)]

/-- A list of instructions, of length 43. -/
def frodo_as_vl_step : List instruction := [
  VAESENC (Y 22) (Y 20) (InMem M256 (A 14 5632)), VAESENC (Y 23) (Y 21) (InMem M256 (A 14 5632)),
  VAESENC (Y 20) (Y 18) (Y 28), VAESENC (Y 21) (Y 19) (Y 28), VAESENC (Y 20) (Y 20) (Y 27),
  VAESENC (Y 21) (Y 21) (Y 27), VBROADCASTI32X4 (Y 19) (InMem M128 (AX 14 7 0 27952)),
  VPXORQ (Y 18) (Y 19) (Y 24), VAESENC (Y 20) (Y 20) (InMem M256 (A 14 5568)),
  VAESENC (Y 21) (Y 21) (InMem M256 (A 14 5568)), VPXORQ (Y 19) (Y 19) (Y 25),
  VAESENC (Y 18) (Y 18) (Y 31), VAESENC (Y 19) (Y 19) (Y 31), VAESENC (Y 18) (Y 18) (Y 30),
  VAESENC (Y 19) (Y 19) (Y 30), VAESENC (Y 18) (Y 18) (Y 29), VAESENC (Y 19) (Y 19) (Y 29),
  VBROADCASTI32X4 (Y 26) (InMem M128 (AX 14 7 0 6400)), VPDPWSSD (Y 0) (Y 16) (Y 26),
  VPDPWSSD (Y 8) (Y 17) (Y 26), VBROADCASTI32X4 (Y 26) (InMem M128 (AX 14 7 0 9088)),
  VPDPWSSD (Y 1) (Y 16) (Y 26), VPDPWSSD (Y 9) (Y 17) (Y 26),
  VBROADCASTI32X4 (Y 26) (InMem M128 (AX 14 7 0 11776)), VPDPWSSD (Y 2) (Y 16) (Y 26),
  VPDPWSSD (Y 10) (Y 17) (Y 26), VBROADCASTI32X4 (Y 26) (InMem M128 (AX 14 7 0 14464)),
  VPDPWSSD (Y 3) (Y 16) (Y 26), VPDPWSSD (Y 11) (Y 17) (Y 26),
  VBROADCASTI32X4 (Y 26) (InMem M128 (AX 14 7 0 17152)), VPDPWSSD (Y 4) (Y 16) (Y 26),
  VPDPWSSD (Y 12) (Y 17) (Y 26), VBROADCASTI32X4 (Y 26) (InMem M128 (AX 14 7 0 19840)),
  VPDPWSSD (Y 5) (Y 16) (Y 26), VPDPWSSD (Y 13) (Y 17) (Y 26),
  VBROADCASTI32X4 (Y 26) (InMem M128 (AX 14 7 0 22528)), VPDPWSSD (Y 6) (Y 16) (Y 26),
  VPDPWSSD (Y 14) (Y 17) (Y 26), VBROADCASTI32X4 (Y 26) (InMem M128 (AX 14 7 0 25216)),
  VPDPWSSD (Y 7) (Y 16) (Y 26), VPDPWSSD (Y 15) (Y 17) (Y 26),
  VAESENCLAST (Y 16) (Y 22) (InMem M256 (A 14 5696)),
  VAESENCLAST (Y 17) (Y 23) (InMem M256 (A 14 5696))]

/-- A list of instructions, of length 41. -/
def frodo_as_vl_end : List instruction := [
  ADD (R 7) (R 8), VPUNPCKLWD (Y 16) (Y 0) (Y 1), VPUNPCKHWD (Y 0) (Y 0) (Y 1),
  VPADDW (Y 0) (Y 16) (Y 0), VPUNPCKLWD (Y 16) (Y 2) (Y 3), VPUNPCKHWD (Y 2) (Y 2) (Y 3),
  VPADDW (Y 2) (Y 16) (Y 2), VPUNPCKLWD (Y 16) (Y 4) (Y 5), VPUNPCKHWD (Y 4) (Y 4) (Y 5),
  VPADDW (Y 4) (Y 16) (Y 4), VPUNPCKLWD (Y 16) (Y 6) (Y 7), VPUNPCKHWD (Y 6) (Y 6) (Y 7),
  VPADDW (Y 6) (Y 16) (Y 6), VPUNPCKLDQ (Y 16) (Y 0) (Y 2), VPUNPCKHDQ (Y 0) (Y 0) (Y 2),
  VPADDW (Y 0) (Y 16) (Y 0), VPUNPCKLDQ (Y 16) (Y 4) (Y 6), VPUNPCKHDQ (Y 4) (Y 4) (Y 6),
  VPADDW (Y 4) (Y 16) (Y 4), VPUNPCKLQDQ (Y 0) (Y 0) (Y 4), VMOVDQU64 (InMem M256 (A 7 0)) (Y 0),
  VPUNPCKLWD (Y 16) (Y 8) (Y 9), VPUNPCKHWD (Y 8) (Y 8) (Y 9), VPADDW (Y 8) (Y 8) (Y 16),
  VPUNPCKLWD (Y 16) (Y 10) (Y 11), VPUNPCKHWD (Y 10) (Y 10) (Y 11), VPADDW (Y 10) (Y 10) (Y 16),
  VPUNPCKLWD (Y 16) (Y 12) (Y 13), VPUNPCKHWD (Y 12) (Y 12) (Y 13), VPADDW (Y 12) (Y 12) (Y 16),
  VPUNPCKLWD (Y 16) (Y 14) (Y 15), VPUNPCKHWD (Y 14) (Y 14) (Y 15), VPADDW (Y 14) (Y 14) (Y 16),
  VPUNPCKLDQ (Y 16) (Y 8) (Y 10), VPUNPCKHDQ (Y 8) (Y 8) (Y 10), VPADDW (Y 8) (Y 8) (Y 16),
  VPUNPCKLDQ (Y 16) (Y 12) (Y 14), VPUNPCKHDQ (Y 12) (Y 12) (Y 14), VPADDW (Y 12) (Y 12) (Y 16),
  VPUNPCKLQDQ (Y 8) (Y 8) (Y 12), VMOVDQU64 (InMem M256 (A 7 32)) (Y 8)]

/-- The code between the landing pad and the return. -/
def frodo_aes_as_vl_prog : prog :=
  .seq (.run frodo_aes_enter) <|
  .seq (.put 0 3) <|
  .seq (.put 1 5) <|
  .seq (.put 2 12) <|
  .seq (.put 3 13) <|
  .seq (.put 4 14) <|
  .seq (.put 5 15) <|
  .seq (.run frodo_aes_unpack) <|
  .seq (.run frodo_as_vl_shape) <|
  .seq (.put 6 7) <|
  .seq (.put 7 10) <|
  .seq (.put 8 11) <|
  .seq (.put 9 3) <|
  .seq (.put 10 5) <|
  .seq (.put 11 1) <|
  .seq (.put 12 0) <|
  .seq (.put 13 9) <|
  .seq (.put 14 12) <|
  .seq (.put 15 6) <|
  .seq (.put 16 2) <|
  .seq (.put 17 14) <|
  .seq (.run frodo_aes_constants) <|
  .seq (.seq (.run frodo_aes_f_start) <|
    .seq (.loop 613 654 <|
      .run frodo_aes_f) <|
    .seq (.run frodo_aes_g_start) <|
    .loop 670 713 <|
      .run frodo_aes_g) <|
  .seq (.seq (.seq (.run frodo_zmm_copy_start) <|
      .loop 715 868 <|
        .run frodo_zmm_copy) <|
    .run frodo_as_vl_keys) <|
  .seq (.loop 954 5238 <|
    .seq (.get 8 7 26) <|
    .seq (.get 0 16 26) <|
    .seq (.run frodo_as_vl_head) <|
    .seq (.get 6 17 26) <|
    .seq (.get 9 9 26) <|
    .seq (.get 10 10 26) <|
    .seq (.run frodo_aes_count) <|
    .seq (.put 9 9) <|
    .seq (.run frodo_aes_scale4) <|
    .seq (.run frodo_aes_compare) <|
    .seq (.skip false 1466 4527 <|
      .loop 1466 4527 <|
        .seq (.seq (.run frodo_as_vl_step) <|
          .run frodo_aes_index4) <|
        .seq (.run frodo_ride_theta) <|
        .seq (.seq (.run frodo_as_vl_step) <|
          .run frodo_aes_index4) <|
        .seq (.run frodo_ride_rho0) <|
        .seq (.run frodo_ride_chi0) <|
        .seq (.run frodo_ride_rho1) <|
        .seq (.seq (.run frodo_as_vl_step) <|
          .run frodo_aes_index4) <|
        .seq (.run frodo_ride_chi1) <|
        .seq (.run frodo_ride_rho2) <|
        .seq (.seq (.run frodo_as_vl_step) <|
          .run frodo_aes_index4) <|
        .seq (.run frodo_ride_chi2) <|
        .seq (.run frodo_ride_rho3) <|
        .seq (.run frodo_ride_chi3) <|
        .seq (.seq (.run frodo_as_vl_step) <|
          .run frodo_aes_index4) <|
        .seq (.run frodo_ride_rho4) <|
        .seq (.run frodo_ride_chi4) <|
        .seq (.run frodo_ride_end) <|
        .seq (.skip true 4042 4518 <|
          .seq (.get 13 11 26) <|
          .seq (.get 9 12 26) <|
          .seq (.run frodo_ride_copy) <|
          .seq (.skip true 4451 4507 <|
            .run frodo_ride_more) <|
          .seq (.run frodo_ride_next) <|
          .put 11 13) <|
        .run frodo_aes_compare) <|
    .seq (.put 17 6) <|
    .seq (.get 15 13 26) <|
    .seq (.loop 4549 4889 <|
      .seq (.seq (.run frodo_as_vl_step) <|
        .run frodo_aes_index4) <|
      .run frodo_aes_compare) <|
    .seq (.get 8 7 26) <|
    .seq (.get 7 6 26) <|
    .seq (.get 6 15 26) <|
    .seq (.get 1 13 26) <|
    .seq (.run frodo_as_vl_end) <|
    .seq (.get 8 7 26) <|
    .seq (.get 10 14 26) <|
    .seq (.get 11 8 26) <|
    .seq (.run frodo_aes_advance64) <|
    .seq (.put 7 8) <|
    .seq (.put 14 10) <|
    .run frodo_aes_last) <|
  .seq (.get 3 0 26) <|
  .seq (.get 5 1 26) <|
  .seq (.get 12 2 26) <|
  .seq (.get 13 3 26) <|
  .seq (.get 14 4 26) <|
  .seq (.get 15 5 26) <|
  .seq (.run frodo_aes_leave) <|
  .run frodo_leave_evex

/-- The code is the program, and the stack pointer and the arguments decide its addresses and
its jumps. -/
theorem frodo_aes_as_vl_ok :
    routine_ok frodo_aes_as_vl_tmc frodo_aes_as_vl_prog 5427 6 = true := by
  decide +kernel

end FrodoAsm.X86
