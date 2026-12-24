import Gen.X86.FrodoAesSaVl
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `frodo_aes_sa_vl`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- A list of instructions, of length 9. -/
def frodo_sa_vl_shape : List instruction := [
  MOV (R 5) (R 9), SUB (R 5) (Imm8 1), SHR (R 5) (Imm8 3), MOV (E 10) (Imm32 13108),
  IMUL (R 5) (R 10), SHR (R 5) (Imm8 16), XOR (E 10) (E 10), MOV (R 11) (R 9),
  MOV (E 12) (Imm32 32)]

/-- A list of instructions, of length 10. -/
def frodo_sa_vl_keys : List instruction := [
  VBROADCASTI32X4 (Y 31) (InMem M128 (A 2 48)), VBROADCASTI32X4 (Y 30) (InMem M128 (A 2 64)),
  VBROADCASTI32X4 (Y 29) (InMem M128 (A 2 80)), VBROADCASTI32X4 (Y 28) (InMem M128 (A 2 96)),
  VBROADCASTI32X4 (Y 27) (InMem M128 (A 2 112)), VBROADCASTI32X4 (Y 26) (InMem M128 (A 2 128)),
  VBROADCASTI32X4 (Y 0) (InMem M128 (A 2 144)), VMOVDQU64 (InMem M256 (A 14 5632)) (Y 0),
  VBROADCASTI32X4 (Y 0) (InMem M128 (A 2 160)), VMOVDQU64 (InMem M256 (A 14 5696)) (Y 0)]

/-- A list of instructions, of length 65. -/
def frodo_sa_vl_head : List instruction := [
  VMOVDQU64 (Y 24) (InMem M256 (AX 14 8 0 27904)), VPXOR (X 0) (X 0) (X 0),
  VPXOR (X 1) (X 1) (X 1), VPXOR (X 2) (X 2) (X 2), VPXOR (X 3) (X 3) (X 3),
  VPXOR (X 4) (X 4) (X 4), VPXOR (X 5) (X 5) (X 5), VPXOR (X 6) (X 6) (X 6),
  VPXOR (X 7) (X 7) (X 7), VPXOR (X 8) (X 8) (X 8), VPXOR (X 9) (X 9) (X 9),
  VPXOR (X 10) (X 10) (X 10), VPXOR (X 11) (X 11) (X 11), VPXOR (X 12) (X 12) (X 12),
  VPXOR (X 13) (X 13) (X 13), VPXOR (X 14) (X 14) (X 14), VPXOR (X 15) (X 15) (X 15),
  VBROADCASTI32X4 (Y 18) (InMem M128 (A 14 30720)), VPXORQ (Y 18) (Y 18) (Y 24),
  VBROADCASTI32X4 (Y 19) (InMem M128 (A 14 30736)), VPXORQ (Y 19) (Y 19) (Y 24),
  VAESENC (Y 18) (Y 18) (Y 31), VAESENC (Y 19) (Y 19) (Y 31), VAESENC (Y 18) (Y 18) (Y 30),
  VAESENC (Y 19) (Y 19) (Y 30), VAESENC (Y 18) (Y 18) (Y 29), VAESENC (Y 19) (Y 19) (Y 29),
  VAESENC (Y 20) (Y 18) (Y 28), VAESENC (Y 21) (Y 19) (Y 28), VAESENC (Y 20) (Y 20) (Y 27),
  VAESENC (Y 21) (Y 21) (Y 27), VAESENC (Y 20) (Y 20) (Y 26), VAESENC (Y 21) (Y 21) (Y 26),
  VAESENC (Y 22) (Y 20) (InMem M256 (A 14 5632)), VAESENC (Y 23) (Y 21) (InMem M256 (A 14 5632)),
  VAESENCLAST (Y 22) (Y 22) (InMem M256 (A 14 5696)),
  VAESENCLAST (Y 23) (Y 23) (InMem M256 (A 14 5696)), VPUNPCKLWD (Y 16) (Y 22) (Y 23),
  VPUNPCKHWD (Y 17) (Y 22) (Y 23), VBROADCASTI32X4 (Y 18) (InMem M128 (A 14 30752)),
  VPXORQ (Y 18) (Y 18) (Y 24), VBROADCASTI32X4 (Y 19) (InMem M128 (A 14 30768)),
  VPXORQ (Y 19) (Y 19) (Y 24), VAESENC (Y 18) (Y 18) (Y 31), VAESENC (Y 19) (Y 19) (Y 31),
  VAESENC (Y 18) (Y 18) (Y 30), VAESENC (Y 19) (Y 19) (Y 30), VAESENC (Y 18) (Y 18) (Y 29),
  VAESENC (Y 19) (Y 19) (Y 29), VAESENC (Y 20) (Y 18) (Y 28), VAESENC (Y 21) (Y 19) (Y 28),
  VAESENC (Y 20) (Y 20) (Y 27), VAESENC (Y 21) (Y 21) (Y 27), VAESENC (Y 20) (Y 20) (Y 26),
  VAESENC (Y 21) (Y 21) (Y 26), VBROADCASTI32X4 (Y 18) (InMem M128 (A 14 30784)),
  VPXORQ (Y 18) (Y 18) (Y 24), VBROADCASTI32X4 (Y 19) (InMem M128 (A 14 30800)),
  VPXORQ (Y 19) (Y 19) (Y 24), VAESENC (Y 18) (Y 18) (Y 31), VAESENC (Y 19) (Y 19) (Y 31),
  VAESENC (Y 18) (Y 18) (Y 30), VAESENC (Y 19) (Y 19) (Y 30), VAESENC (Y 18) (Y 18) (Y 29),
  VAESENC (Y 19) (Y 19) (Y 29)]

/-- A list of instructions, of length 92. -/
def frodo_sa_vl_step : List instruction := [
  VAESENC (Y 22) (Y 20) (InMem M256 (A 14 5632)), VAESENC (Y 23) (Y 21) (InMem M256 (A 14 5632)),
  VAESENC (Y 20) (Y 18) (Y 28), VAESENC (Y 21) (Y 19) (Y 28),
  VAESENCLAST (Y 22) (Y 22) (InMem M256 (A 14 5696)),
  VAESENCLAST (Y 23) (Y 23) (InMem M256 (A 14 5696)), VAESENC (Y 20) (Y 20) (Y 27),
  VAESENC (Y 21) (Y 21) (Y 27), VBROADCASTI32X4 (Y 18) (InMem M128 (AX 14 7 3 30816)),
  VPXORQ (Y 18) (Y 18) (Y 24), VAESENC (Y 20) (Y 20) (Y 26), VAESENC (Y 21) (Y 21) (Y 26),
  VBROADCASTI32X4 (Y 19) (InMem M128 (AX 14 7 3 30832)), VPXORQ (Y 19) (Y 19) (Y 24),
  VAESENC (Y 18) (Y 18) (Y 31), VAESENC (Y 19) (Y 19) (Y 31), VAESENC (Y 18) (Y 18) (Y 30),
  VAESENC (Y 19) (Y 19) (Y 30), VAESENC (Y 18) (Y 18) (Y 29), VAESENC (Y 19) (Y 19) (Y 29),
  VPBROADCASTD (Y 25) (InMem M32 (AX 14 7 0 6400)), VPDPWSSD (Y 0) (Y 16) (Y 25),
  VPDPWSSD (Y 8) (Y 17) (Y 25), VPBROADCASTD (Y 25) (InMem M32 (AX 14 7 0 9088)),
  VPDPWSSD (Y 1) (Y 16) (Y 25), VPDPWSSD (Y 9) (Y 17) (Y 25),
  VPBROADCASTD (Y 25) (InMem M32 (AX 14 7 0 11776)), VPDPWSSD (Y 2) (Y 16) (Y 25),
  VPDPWSSD (Y 10) (Y 17) (Y 25), VPBROADCASTD (Y 25) (InMem M32 (AX 14 7 0 14464)),
  VPDPWSSD (Y 3) (Y 16) (Y 25), VPDPWSSD (Y 11) (Y 17) (Y 25),
  VPBROADCASTD (Y 25) (InMem M32 (AX 14 7 0 17152)), VPDPWSSD (Y 4) (Y 16) (Y 25),
  VPDPWSSD (Y 12) (Y 17) (Y 25), VPBROADCASTD (Y 25) (InMem M32 (AX 14 7 0 19840)),
  VPDPWSSD (Y 5) (Y 16) (Y 25), VPDPWSSD (Y 13) (Y 17) (Y 25),
  VPBROADCASTD (Y 25) (InMem M32 (AX 14 7 0 22528)), VPDPWSSD (Y 6) (Y 16) (Y 25),
  VPDPWSSD (Y 14) (Y 17) (Y 25), VPBROADCASTD (Y 25) (InMem M32 (AX 14 7 0 25216)),
  VPDPWSSD (Y 7) (Y 16) (Y 25), VPDPWSSD (Y 15) (Y 17) (Y 25), VPUNPCKLWD (Y 16) (Y 22) (Y 23),
  VPUNPCKHWD (Y 17) (Y 22) (Y 23), VAESENC (Y 22) (Y 20) (InMem M256 (A 14 5632)),
  VAESENC (Y 23) (Y 21) (InMem M256 (A 14 5632)), VAESENC (Y 20) (Y 18) (Y 28),
  VAESENC (Y 21) (Y 19) (Y 28), VAESENCLAST (Y 22) (Y 22) (InMem M256 (A 14 5696)),
  VAESENCLAST (Y 23) (Y 23) (InMem M256 (A 14 5696)), VAESENC (Y 20) (Y 20) (Y 27),
  VAESENC (Y 21) (Y 21) (Y 27), VBROADCASTI32X4 (Y 18) (InMem M128 (AX 14 7 3 30848)),
  VPXORQ (Y 18) (Y 18) (Y 24), VAESENC (Y 20) (Y 20) (Y 26), VAESENC (Y 21) (Y 21) (Y 26),
  VBROADCASTI32X4 (Y 19) (InMem M128 (AX 14 7 3 30864)), VPXORQ (Y 19) (Y 19) (Y 24),
  VAESENC (Y 18) (Y 18) (Y 31), VAESENC (Y 19) (Y 19) (Y 31), VAESENC (Y 18) (Y 18) (Y 30),
  VAESENC (Y 19) (Y 19) (Y 30), VAESENC (Y 18) (Y 18) (Y 29), VAESENC (Y 19) (Y 19) (Y 29),
  VPBROADCASTD (Y 25) (InMem M32 (AX 14 7 0 6404)), VPDPWSSD (Y 0) (Y 16) (Y 25),
  VPDPWSSD (Y 8) (Y 17) (Y 25), VPBROADCASTD (Y 25) (InMem M32 (AX 14 7 0 9092)),
  VPDPWSSD (Y 1) (Y 16) (Y 25), VPDPWSSD (Y 9) (Y 17) (Y 25),
  VPBROADCASTD (Y 25) (InMem M32 (AX 14 7 0 11780)), VPDPWSSD (Y 2) (Y 16) (Y 25),
  VPDPWSSD (Y 10) (Y 17) (Y 25), VPBROADCASTD (Y 25) (InMem M32 (AX 14 7 0 14468)),
  VPDPWSSD (Y 3) (Y 16) (Y 25), VPDPWSSD (Y 11) (Y 17) (Y 25),
  VPBROADCASTD (Y 25) (InMem M32 (AX 14 7 0 17156)), VPDPWSSD (Y 4) (Y 16) (Y 25),
  VPDPWSSD (Y 12) (Y 17) (Y 25), VPBROADCASTD (Y 25) (InMem M32 (AX 14 7 0 19844)),
  VPDPWSSD (Y 5) (Y 16) (Y 25), VPDPWSSD (Y 13) (Y 17) (Y 25),
  VPBROADCASTD (Y 25) (InMem M32 (AX 14 7 0 22532)), VPDPWSSD (Y 6) (Y 16) (Y 25),
  VPDPWSSD (Y 14) (Y 17) (Y 25), VPBROADCASTD (Y 25) (InMem M32 (AX 14 7 0 25220)),
  VPDPWSSD (Y 7) (Y 16) (Y 25), VPDPWSSD (Y 15) (Y 17) (Y 25), VPUNPCKLWD (Y 16) (Y 22) (Y 23),
  VPUNPCKHWD (Y 17) (Y 22) (Y 23)]

/-- A list of instructions, of length 57. -/
def frodo_sa_vl_end : List instruction := [
  ADD (R 7) (R 8), VPUNPCKLWD (Y 16) (Y 0) (Y 8), VPUNPCKHWD (Y 8) (Y 0) (Y 8),
  VPUNPCKLWD (Y 0) (Y 16) (Y 8), VPUNPCKHWD (Y 8) (Y 16) (Y 8), VPUNPCKLWD (Y 0) (Y 0) (Y 8),
  VMOVDQU64 (InMem M256 (A 7 0)) (Y 0), ADD (R 7) (R 1), VPUNPCKLWD (Y 16) (Y 1) (Y 9),
  VPUNPCKHWD (Y 9) (Y 1) (Y 9), VPUNPCKLWD (Y 1) (Y 16) (Y 9), VPUNPCKHWD (Y 9) (Y 16) (Y 9),
  VPUNPCKLWD (Y 1) (Y 1) (Y 9), VMOVDQU64 (InMem M256 (A 7 0)) (Y 1), ADD (R 7) (R 1),
  VPUNPCKLWD (Y 16) (Y 2) (Y 10), VPUNPCKHWD (Y 10) (Y 2) (Y 10), VPUNPCKLWD (Y 2) (Y 16) (Y 10),
  VPUNPCKHWD (Y 10) (Y 16) (Y 10), VPUNPCKLWD (Y 2) (Y 2) (Y 10),
  VMOVDQU64 (InMem M256 (A 7 0)) (Y 2), ADD (R 7) (R 1), VPUNPCKLWD (Y 16) (Y 3) (Y 11),
  VPUNPCKHWD (Y 11) (Y 3) (Y 11), VPUNPCKLWD (Y 3) (Y 16) (Y 11), VPUNPCKHWD (Y 11) (Y 16) (Y 11),
  VPUNPCKLWD (Y 3) (Y 3) (Y 11), VMOVDQU64 (InMem M256 (A 7 0)) (Y 3), ADD (R 7) (R 1),
  VPUNPCKLWD (Y 16) (Y 4) (Y 12), VPUNPCKHWD (Y 12) (Y 4) (Y 12), VPUNPCKLWD (Y 4) (Y 16) (Y 12),
  VPUNPCKHWD (Y 12) (Y 16) (Y 12), VPUNPCKLWD (Y 4) (Y 4) (Y 12),
  VMOVDQU64 (InMem M256 (A 7 0)) (Y 4), ADD (R 7) (R 1), VPUNPCKLWD (Y 16) (Y 5) (Y 13),
  VPUNPCKHWD (Y 13) (Y 5) (Y 13), VPUNPCKLWD (Y 5) (Y 16) (Y 13), VPUNPCKHWD (Y 13) (Y 16) (Y 13),
  VPUNPCKLWD (Y 5) (Y 5) (Y 13), VMOVDQU64 (InMem M256 (A 7 0)) (Y 5), ADD (R 7) (R 1),
  VPUNPCKLWD (Y 16) (Y 6) (Y 14), VPUNPCKHWD (Y 14) (Y 6) (Y 14), VPUNPCKLWD (Y 6) (Y 16) (Y 14),
  VPUNPCKHWD (Y 14) (Y 16) (Y 14), VPUNPCKLWD (Y 6) (Y 6) (Y 14),
  VMOVDQU64 (InMem M256 (A 7 0)) (Y 6), ADD (R 7) (R 1), VPUNPCKLWD (Y 16) (Y 7) (Y 15),
  VPUNPCKHWD (Y 15) (Y 7) (Y 15), VPUNPCKLWD (Y 7) (Y 16) (Y 15), VPUNPCKHWD (Y 15) (Y 16) (Y 15),
  VPUNPCKLWD (Y 7) (Y 7) (Y 15), VMOVDQU64 (InMem M256 (A 7 0)) (Y 7), ADD (R 7) (R 1)]

/-- The code between the landing pad and the return. -/
def frodo_aes_sa_vl_prog : prog :=
  .seq (.run frodo_aes_enter) <|
  .seq (.put 0 3) <|
  .seq (.put 1 5) <|
  .seq (.put 2 12) <|
  .seq (.put 3 13) <|
  .seq (.put 4 14) <|
  .seq (.put 5 15) <|
  .seq (.run frodo_aes_unpack) <|
  .seq (.run frodo_sa_vl_shape) <|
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
    .seq (.loop 609 650 <|
      .run frodo_aes_f) <|
    .seq (.run frodo_aes_g_start) <|
    .loop 666 709 <|
      .run frodo_aes_g) <|
  .seq (.seq (.seq (.run frodo_zmm_copy_start) <|
      .loop 711 864 <|
        .run frodo_zmm_copy) <|
    .run frodo_sa_vl_keys) <|
  .seq (.loop 940 7457 <|
    .seq (.get 8 7 25) <|
    .seq (.get 0 16 25) <|
    .seq (.run frodo_sa_vl_head) <|
    .seq (.get 6 17 25) <|
    .seq (.get 9 9 25) <|
    .seq (.get 10 10 25) <|
    .seq (.run frodo_aes_count) <|
    .seq (.put 9 9) <|
    .seq (.run frodo_aes_scale3) <|
    .seq (.run frodo_aes_compare) <|
    .seq (.skip false 1467 6313 <|
      .loop 1467 6313 <|
        .seq (.seq (.run frodo_sa_vl_step) <|
          .run frodo_aes_index3) <|
        .seq (.run frodo_ride_theta) <|
        .seq (.seq (.run frodo_sa_vl_step) <|
          .run frodo_aes_index3) <|
        .seq (.run frodo_ride_rho0) <|
        .seq (.run frodo_ride_chi0) <|
        .seq (.run frodo_ride_rho1) <|
        .seq (.seq (.run frodo_sa_vl_step) <|
          .run frodo_aes_index3) <|
        .seq (.run frodo_ride_chi1) <|
        .seq (.run frodo_ride_rho2) <|
        .seq (.seq (.run frodo_sa_vl_step) <|
          .run frodo_aes_index3) <|
        .seq (.run frodo_ride_chi2) <|
        .seq (.run frodo_ride_rho3) <|
        .seq (.run frodo_ride_chi3) <|
        .seq (.seq (.run frodo_sa_vl_step) <|
          .run frodo_aes_index3) <|
        .seq (.run frodo_ride_rho4) <|
        .seq (.run frodo_ride_chi4) <|
        .seq (.run frodo_ride_end) <|
        .seq (.skip true 5828 6304 <|
          .seq (.get 13 11 25) <|
          .seq (.get 9 12 25) <|
          .seq (.run frodo_ride_copy) <|
          .seq (.skip true 6237 6293 <|
            .run frodo_ride_more) <|
          .seq (.run frodo_ride_next) <|
          .put 11 13) <|
        .run frodo_aes_compare) <|
    .seq (.put 17 6) <|
    .seq (.get 15 13 25) <|
    .seq (.loop 6335 7032 <|
      .seq (.seq (.run frodo_sa_vl_step) <|
        .run frodo_aes_index3) <|
      .run frodo_aes_compare) <|
    .seq (.get 8 7 25) <|
    .seq (.get 7 6 25) <|
    .seq (.get 6 15 25) <|
    .seq (.get 1 13 25) <|
    .seq (.run frodo_sa_vl_end) <|
    .seq (.get 8 7 25) <|
    .seq (.get 10 14 25) <|
    .seq (.get 11 8 25) <|
    .seq (.run frodo_aes_advance32) <|
    .seq (.put 7 8) <|
    .seq (.put 14 10) <|
    .run frodo_aes_last) <|
  .seq (.get 3 0 25) <|
  .seq (.get 5 1 25) <|
  .seq (.get 12 2 25) <|
  .seq (.get 13 3 25) <|
  .seq (.get 14 4 25) <|
  .seq (.get 15 5 25) <|
  .seq (.run frodo_aes_leave) <|
  .run frodo_leave_evex

/-- The code is the program, and the stack pointer and the arguments decide its addresses and
its jumps. -/
theorem frodo_aes_sa_vl_ok :
    routine_ok frodo_aes_sa_vl_tmc frodo_aes_sa_vl_prog 7646 6 = true := by
  decide +kernel

end FrodoAsm.X86
