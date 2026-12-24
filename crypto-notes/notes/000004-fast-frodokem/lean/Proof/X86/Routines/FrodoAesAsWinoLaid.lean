import Gen.X86.FrodoAesAsWino
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `frodo_aes_as_wino`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- A list of instructions, of length 10. -/
def frodo_as_wino_shape : List instruction := [
  MOV (R 5) (R 9), SUB (R 5) (Imm8 1), SHR (R 5) (Imm8 4), MOV (E 10) (Imm32 13108),
  IMUL (R 5) (R 10), SHR (R 5) (Imm8 16), XOR (E 10) (E 10), MOV (R 11) (R 9), SHL (R 11) (Imm8 3),
  MOV (E 12) (Imm32 128)]

/-- A list of instructions, of length 8. -/
def frodo_as_wino_keys : List instruction := [
  VBROADCASTI32X4 (Z 31) (InMem M128 (A 2 48)), VBROADCASTI32X4 (Z 30) (InMem M128 (A 2 64)),
  VBROADCASTI32X4 (Z 29) (InMem M128 (A 2 80)), VBROADCASTI32X4 (Z 28) (InMem M128 (A 2 96)),
  VBROADCASTI32X4 (Z 27) (InMem M128 (A 2 112)), VBROADCASTI32X4 (Z 26) (InMem M128 (A 2 128)),
  VBROADCASTI32X4 (Z 25) (InMem M128 (A 2 144)), VBROADCASTI32X4 (Z 24) (InMem M128 (A 2 160))]

/-- A list of instructions, of length 26. -/
def frodo_as_wino_sums : List instruction := [
  VPBROADCASTQ (Z 9) (InMem M64 (AX 14 7 0 6400)),
  VPBROADCASTQ (Z 10) (InMem M64 (AX 14 7 0 6408)), VPDPWSSD (Z 0) (Z 10) (Z 9),
  VPBROADCASTQ (Z 9) (InMem M64 (AX 14 7 0 9088)),
  VPBROADCASTQ (Z 10) (InMem M64 (AX 14 7 0 9096)), VPDPWSSD (Z 1) (Z 10) (Z 9),
  VPBROADCASTQ (Z 9) (InMem M64 (AX 14 7 0 11776)),
  VPBROADCASTQ (Z 10) (InMem M64 (AX 14 7 0 11784)), VPDPWSSD (Z 2) (Z 10) (Z 9),
  VPBROADCASTQ (Z 9) (InMem M64 (AX 14 7 0 14464)),
  VPBROADCASTQ (Z 10) (InMem M64 (AX 14 7 0 14472)), VPDPWSSD (Z 3) (Z 10) (Z 9),
  VPBROADCASTQ (Z 9) (InMem M64 (AX 14 7 0 17152)),
  VPBROADCASTQ (Z 10) (InMem M64 (AX 14 7 0 17160)), VPDPWSSD (Z 4) (Z 10) (Z 9),
  VPBROADCASTQ (Z 9) (InMem M64 (AX 14 7 0 19840)),
  VPBROADCASTQ (Z 10) (InMem M64 (AX 14 7 0 19848)), VPDPWSSD (Z 5) (Z 10) (Z 9),
  VPBROADCASTQ (Z 9) (InMem M64 (AX 14 7 0 22528)),
  VPBROADCASTQ (Z 10) (InMem M64 (AX 14 7 0 22536)), VPDPWSSD (Z 6) (Z 10) (Z 9),
  VPBROADCASTQ (Z 9) (InMem M64 (AX 14 7 0 25216)),
  VPBROADCASTQ (Z 10) (InMem M64 (AX 14 7 0 25224)), VPDPWSSD (Z 7) (Z 10) (Z 9),
  ADD (R 7) (Imm8 16), CMP (R 7) (R 9)]

/-- A list of instructions, of length 65. -/
def frodo_as_wino_head : List instruction := [
  VMOVDQU64 (Z 19) (InMem M512 (AX 14 8 0 30720)), VMOVDQU64 (Z 20) (InMem M512 (AX 14 8 0 30784)),
  VMOVDQU64 (Z 0) (InMem M512 (A 14 5760)), VMOVDQU64 (Z 1) (InMem M512 (A 14 5824)),
  VMOVDQU64 (Z 2) (InMem M512 (A 14 5888)), VMOVDQU64 (Z 3) (InMem M512 (A 14 5952)),
  VMOVDQU64 (Z 4) (InMem M512 (A 14 6016)), VMOVDQU64 (Z 5) (InMem M512 (A 14 6080)),
  VMOVDQU64 (Z 6) (InMem M512 (A 14 6144)), VMOVDQU64 (Z 7) (InMem M512 (A 14 6208)),
  VPXOR (X 8) (X 8) (X 8), VBROADCASTI32X4 (Z 12) (InMem M128 (A 14 27904)),
  VPXORQ (Z 11) (Z 12) (Z 19), VPXORQ (Z 12) (Z 12) (Z 20), VAESENC (Z 11) (Z 11) (Z 31),
  VAESENC (Z 12) (Z 12) (Z 31), VAESENC (Z 11) (Z 11) (Z 30), VAESENC (Z 12) (Z 12) (Z 30),
  VAESENC (Z 13) (Z 11) (Z 29), VAESENC (Z 14) (Z 12) (Z 29), VAESENC (Z 13) (Z 13) (Z 28),
  VAESENC (Z 14) (Z 14) (Z 28), VAESENC (Z 15) (Z 13) (Z 27), VAESENC (Z 16) (Z 14) (Z 27),
  VAESENC (Z 15) (Z 15) (Z 26), VAESENC (Z 16) (Z 16) (Z 26), VAESENC (Z 17) (Z 15) (Z 25),
  VAESENC (Z 18) (Z 16) (Z 25), VAESENCLAST (Z 17) (Z 17) (Z 24), VAESENCLAST (Z 18) (Z 18) (Z 24),
  VPUNPCKLQDQ (Z 9) (Z 17) (Z 18), VPUNPCKHQDQ (Z 10) (Z 17) (Z 18),
  VBROADCASTI32X4 (Z 12) (InMem M128 (A 14 27920)), VPXORQ (Z 11) (Z 12) (Z 19),
  VPXORQ (Z 12) (Z 12) (Z 20), VAESENC (Z 11) (Z 11) (Z 31), VAESENC (Z 12) (Z 12) (Z 31),
  VAESENC (Z 11) (Z 11) (Z 30), VAESENC (Z 12) (Z 12) (Z 30), VAESENC (Z 13) (Z 11) (Z 29),
  VAESENC (Z 14) (Z 12) (Z 29), VAESENC (Z 13) (Z 13) (Z 28), VAESENC (Z 14) (Z 14) (Z 28),
  VAESENC (Z 15) (Z 13) (Z 27), VAESENC (Z 16) (Z 14) (Z 27), VAESENC (Z 15) (Z 15) (Z 26),
  VAESENC (Z 16) (Z 16) (Z 26), VBROADCASTI32X4 (Z 12) (InMem M128 (A 14 27936)),
  VPXORQ (Z 11) (Z 12) (Z 19), VPXORQ (Z 12) (Z 12) (Z 20), VAESENC (Z 11) (Z 11) (Z 31),
  VAESENC (Z 12) (Z 12) (Z 31), VAESENC (Z 11) (Z 11) (Z 30), VAESENC (Z 12) (Z 12) (Z 30),
  VAESENC (Z 13) (Z 11) (Z 29), VAESENC (Z 14) (Z 12) (Z 29), VAESENC (Z 13) (Z 13) (Z 28),
  VAESENC (Z 14) (Z 14) (Z 28), VBROADCASTI32X4 (Z 12) (InMem M128 (A 14 27952)),
  VPXORQ (Z 11) (Z 12) (Z 19), VPXORQ (Z 12) (Z 12) (Z 20), VAESENC (Z 11) (Z 11) (Z 31),
  VAESENC (Z 12) (Z 12) (Z 31), VAESENC (Z 11) (Z 11) (Z 30), VAESENC (Z 12) (Z 12) (Z 30)]

/-- A list of instructions, of length 62. -/
def frodo_as_wino_step : List instruction := [
  VAESENC (Z 17) (Z 15) (Z 25), VAESENC (Z 18) (Z 16) (Z 25), VAESENC (Z 15) (Z 13) (Z 27),
  VAESENC (Z 16) (Z 14) (Z 27), VAESENC (Z 13) (Z 11) (Z 29), VAESENC (Z 14) (Z 12) (Z 29),
  VAESENCLAST (Z 17) (Z 17) (Z 24), VAESENCLAST (Z 18) (Z 18) (Z 24), VAESENC (Z 15) (Z 15) (Z 26),
  VPBROADCASTQ (Z 21) (InMem M64 (AX 14 7 0 6408)), VPADDW (Z 21) (Z 21) (Z 9),
  VPBROADCASTQ (Z 22) (InMem M64 (AX 14 7 0 6400)), VPADDW (Z 22) (Z 22) (Z 10),
  VPDPWSSD (Z 0) (Z 22) (Z 21), VPBROADCASTQ (Z 21) (InMem M64 (AX 14 7 0 9096)),
  VPADDW (Z 21) (Z 21) (Z 9), VPBROADCASTQ (Z 22) (InMem M64 (AX 14 7 0 9088)),
  VPADDW (Z 22) (Z 22) (Z 10), VPDPWSSD (Z 1) (Z 22) (Z 21),
  VPBROADCASTQ (Z 21) (InMem M64 (AX 14 7 0 11784)), VPADDW (Z 21) (Z 21) (Z 9),
  VPBROADCASTQ (Z 22) (InMem M64 (AX 14 7 0 11776)), VPADDW (Z 22) (Z 22) (Z 10),
  VPDPWSSD (Z 2) (Z 22) (Z 21), VPBROADCASTQ (Z 21) (InMem M64 (AX 14 7 0 14472)),
  VPADDW (Z 21) (Z 21) (Z 9), VPBROADCASTQ (Z 22) (InMem M64 (AX 14 7 0 14464)),
  VPADDW (Z 22) (Z 22) (Z 10), VPDPWSSD (Z 3) (Z 22) (Z 21), VAESENC (Z 16) (Z 16) (Z 26),
  VAESENC (Z 13) (Z 13) (Z 28), VAESENC (Z 14) (Z 14) (Z 28),
  VBROADCASTI32X4 (Z 12) (InMem M128 (AX 14 7 0 27968)), VPXORQ (Z 11) (Z 12) (Z 19),
  VPXORQ (Z 12) (Z 12) (Z 20), VAESENC (Z 11) (Z 11) (Z 31), VAESENC (Z 12) (Z 12) (Z 31),
  VAESENC (Z 11) (Z 11) (Z 30), VAESENC (Z 12) (Z 12) (Z 30),
  VPBROADCASTQ (Z 21) (InMem M64 (AX 14 7 0 17160)), VPADDW (Z 21) (Z 21) (Z 9),
  VPBROADCASTQ (Z 22) (InMem M64 (AX 14 7 0 17152)), VPADDW (Z 22) (Z 22) (Z 10),
  VPDPWSSD (Z 4) (Z 22) (Z 21), VPBROADCASTQ (Z 21) (InMem M64 (AX 14 7 0 19848)),
  VPADDW (Z 21) (Z 21) (Z 9), VPBROADCASTQ (Z 22) (InMem M64 (AX 14 7 0 19840)),
  VPADDW (Z 22) (Z 22) (Z 10), VPDPWSSD (Z 5) (Z 22) (Z 21),
  VPBROADCASTQ (Z 21) (InMem M64 (AX 14 7 0 22536)), VPADDW (Z 21) (Z 21) (Z 9),
  VPBROADCASTQ (Z 22) (InMem M64 (AX 14 7 0 22528)), VPADDW (Z 22) (Z 22) (Z 10),
  VPDPWSSD (Z 6) (Z 22) (Z 21), VPBROADCASTQ (Z 21) (InMem M64 (AX 14 7 0 25224)),
  VPADDW (Z 21) (Z 21) (Z 9), VPBROADCASTQ (Z 22) (InMem M64 (AX 14 7 0 25216)),
  VPADDW (Z 22) (Z 22) (Z 10), VPDPWSSD (Z 7) (Z 22) (Z 21), VPDPWSSD (Z 8) (Z 10) (Z 9),
  VPUNPCKLQDQ (Z 9) (Z 17) (Z 18), VPUNPCKHQDQ (Z 10) (Z 17) (Z 18)]

/-- A list of instructions, of length 33. -/
def frodo_as_wino_end : List instruction := [
  ADD (R 7) (R 8), VPSUBW (Z 0) (Z 0) (Z 8), VPSUBW (Z 1) (Z 1) (Z 8), VPSUBW (Z 2) (Z 2) (Z 8),
  VPSUBW (Z 3) (Z 3) (Z 8), VPSUBW (Z 4) (Z 4) (Z 8), VPSUBW (Z 5) (Z 5) (Z 8),
  VPSUBW (Z 6) (Z 6) (Z 8), VPSUBW (Z 7) (Z 7) (Z 8), VPUNPCKLWD (Z 9) (Z 0) (Z 1),
  VPUNPCKLWD (Z 10) (Z 2) (Z 3), VPUNPCKLWD (Z 11) (Z 4) (Z 5), VPUNPCKLWD (Z 12) (Z 6) (Z 7),
  VPUNPCKLDQ (Z 16) (Z 9) (Z 10), VPUNPCKHDQ (Z 9) (Z 9) (Z 10), VPADDW (Z 9) (Z 9) (Z 16),
  VPUNPCKLDQ (Z 16) (Z 11) (Z 12), VPUNPCKHDQ (Z 11) (Z 11) (Z 12), VPADDW (Z 11) (Z 11) (Z 16),
  VPUNPCKLQDQ (Z 9) (Z 9) (Z 11), VMOVDQU64 (InMem M512 (A 7 0)) (Z 9),
  VPUNPCKHWD (Z 9) (Z 0) (Z 1), VPUNPCKHWD (Z 10) (Z 2) (Z 3), VPUNPCKHWD (Z 11) (Z 4) (Z 5),
  VPUNPCKHWD (Z 12) (Z 6) (Z 7), VPUNPCKLDQ (Z 16) (Z 9) (Z 10), VPUNPCKHDQ (Z 9) (Z 9) (Z 10),
  VPADDW (Z 9) (Z 9) (Z 16), VPUNPCKLDQ (Z 16) (Z 11) (Z 12), VPUNPCKHDQ (Z 11) (Z 11) (Z 12),
  VPADDW (Z 11) (Z 11) (Z 16), VPUNPCKLQDQ (Z 9) (Z 9) (Z 11),
  VMOVDQU64 (InMem M512 (A 7 64)) (Z 9)]

/-- The code between the landing pad and the return. -/
def frodo_aes_as_wino_prog : prog :=
  .seq (.run frodo_aes_enter) <|
  .seq (.put 0 3) <|
  .seq (.put 1 5) <|
  .seq (.put 2 12) <|
  .seq (.put 3 13) <|
  .seq (.put 4 14) <|
  .seq (.put 5 15) <|
  .seq (.run frodo_aes_unpack) <|
  .seq (.run frodo_as_wino_shape) <|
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
    .seq (.run frodo_as_wino_keys) <|
    .seq (.run frodo_wino_start) <|
    .seq (.loop 963 1200 <|
      .run frodo_as_wino_sums) <|
    .run frodo_wino_negated) <|
  .seq (.loop 1304 6368 <|
    .seq (.get 8 7 21) <|
    .seq (.get 0 16 21) <|
    .seq (.run frodo_as_wino_head) <|
    .seq (.get 6 17 21) <|
    .seq (.get 9 9 21) <|
    .seq (.get 10 10 21) <|
    .seq (.run frodo_aes_count) <|
    .seq (.put 9 9) <|
    .seq (.run frodo_aes_scale4) <|
    .seq (.run frodo_aes_compare) <|
    .seq (.skip false 1843 5554 <|
      .loop 1843 5554 <|
        .seq (.seq (.run frodo_as_wino_step) <|
          .run frodo_aes_index4) <|
        .seq (.run frodo_ride_theta) <|
        .seq (.seq (.run frodo_as_wino_step) <|
          .run frodo_aes_index4) <|
        .seq (.run frodo_ride_rho0) <|
        .seq (.run frodo_ride_chi0) <|
        .seq (.run frodo_ride_rho1) <|
        .seq (.seq (.run frodo_as_wino_step) <|
          .run frodo_aes_index4) <|
        .seq (.run frodo_ride_chi1) <|
        .seq (.run frodo_ride_rho2) <|
        .seq (.seq (.run frodo_as_wino_step) <|
          .run frodo_aes_index4) <|
        .seq (.run frodo_ride_chi2) <|
        .seq (.run frodo_ride_rho3) <|
        .seq (.run frodo_ride_chi3) <|
        .seq (.seq (.run frodo_as_wino_step) <|
          .run frodo_aes_index4) <|
        .seq (.run frodo_ride_rho4) <|
        .seq (.run frodo_ride_chi4) <|
        .seq (.run frodo_ride_end) <|
        .seq (.skip true 5069 5545 <|
          .seq (.get 13 11 21) <|
          .seq (.get 9 12 21) <|
          .seq (.run frodo_ride_copy) <|
          .seq (.skip true 5478 5534 <|
            .run frodo_ride_more) <|
          .seq (.run frodo_ride_next) <|
          .put 11 13) <|
        .run frodo_aes_compare) <|
    .seq (.put 17 6) <|
    .seq (.get 15 13 21) <|
    .seq (.loop 5576 6046 <|
      .seq (.seq (.run frodo_as_wino_step) <|
        .run frodo_aes_index4) <|
      .run frodo_aes_compare) <|
    .seq (.get 8 7 21) <|
    .seq (.get 7 6 21) <|
    .seq (.get 6 15 21) <|
    .seq (.get 1 13 21) <|
    .seq (.run frodo_as_wino_end) <|
    .seq (.get 8 7 21) <|
    .seq (.get 10 14 21) <|
    .seq (.get 11 8 21) <|
    .seq (.run frodo_aes_advance128) <|
    .seq (.put 7 8) <|
    .seq (.put 14 10) <|
    .run frodo_aes_last) <|
  .seq (.get 3 0 21) <|
  .seq (.get 5 1 21) <|
  .seq (.get 12 2 21) <|
  .seq (.get 13 3 21) <|
  .seq (.get 14 4 21) <|
  .seq (.get 15 5 21) <|
  .seq (.run frodo_aes_leave) <|
  .run frodo_leave_evex

/-- The code is the program, and the stack pointer and the arguments decide its addresses and
its jumps. -/
theorem frodo_aes_as_wino_ok :
    routine_ok frodo_aes_as_wino_tmc frodo_aes_as_wino_prog 6557 6 = true := by
  decide +kernel

end FrodoAsm.X86
