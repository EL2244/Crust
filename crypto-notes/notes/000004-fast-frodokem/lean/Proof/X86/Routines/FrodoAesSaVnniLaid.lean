import Gen.X86.FrodoAesSaVnni
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `frodo_aes_sa_vnni`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- A list of instructions, of length 12. -/
def frodo_sa_vnni_shape : List instruction := [
  MOV (R 5) (R 9), SUB (R 5) (Imm8 1), SHR (R 5) (Imm8 2), MOV (E 10) (Imm32 13108),
  IMUL (R 5) (R 10), SHR (R 5) (Imm8 16), XOR (E 10) (E 10), MOV (R 11) (R 9), MOV (R 12) (R 9),
  SUB (R 12) (Imm8 1), AND (R 12) (Imm8 63), ADD (R 12) (Imm8 1)]

/-- A list of instructions, of length 8. -/
def frodo_sa_vnni_keys : List instruction := [
  VBROADCASTI32X4 (Z 31) (InMem M128 (A 2 48)), VBROADCASTI32X4 (Z 30) (InMem M128 (A 2 64)),
  VBROADCASTI32X4 (Z 29) (InMem M128 (A 2 80)), VBROADCASTI32X4 (Z 28) (InMem M128 (A 2 96)),
  VBROADCASTI32X4 (Z 27) (InMem M128 (A 2 112)), VBROADCASTI32X4 (Z 26) (InMem M128 (A 2 128)),
  VBROADCASTI32X4 (Z 25) (InMem M128 (A 2 144)), VBROADCASTI32X4 (Z 24) (InMem M128 (A 2 160))]

/-- A list of instructions, of length 53. -/
def frodo_sa_vnni_head : List instruction := [
  VMOVDQU64 (Z 22) (InMem M512 (AX 14 8 0 27904)), VPXOR (X 0) (X 0) (X 0),
  VPXOR (X 1) (X 1) (X 1), VPXOR (X 2) (X 2) (X 2), VPXOR (X 3) (X 3) (X 3),
  VPXOR (X 4) (X 4) (X 4), VPXOR (X 5) (X 5) (X 5), VPXOR (X 6) (X 6) (X 6),
  VPXOR (X 7) (X 7) (X 7), VPXOR (X 8) (X 8) (X 8), VPXOR (X 9) (X 9) (X 9),
  VPXOR (X 10) (X 10) (X 10), VPXOR (X 11) (X 11) (X 11), VPXOR (X 12) (X 12) (X 12),
  VPXOR (X 13) (X 13) (X 13), VPXOR (X 14) (X 14) (X 14), VPXOR (X 15) (X 15) (X 15),
  VBROADCASTI32X4 (Z 18) (InMem M128 (A 14 30720)), VPXORQ (Z 18) (Z 18) (Z 22),
  VBROADCASTI32X4 (Z 19) (InMem M128 (A 14 30736)), VPXORQ (Z 19) (Z 19) (Z 22),
  VAESENC (Z 18) (Z 18) (Z 31), VAESENC (Z 19) (Z 19) (Z 31), VAESENC (Z 18) (Z 18) (Z 30),
  VAESENC (Z 19) (Z 19) (Z 30), VAESENC (Z 18) (Z 18) (Z 29), VAESENC (Z 19) (Z 19) (Z 29),
  VAESENC (Z 18) (Z 18) (Z 28), VAESENC (Z 19) (Z 19) (Z 28), VAESENC (Z 18) (Z 18) (Z 27),
  VAESENC (Z 19) (Z 19) (Z 27), VAESENC (Z 20) (Z 18) (Z 26), VAESENC (Z 21) (Z 19) (Z 26),
  VAESENC (Z 20) (Z 20) (Z 25), VAESENC (Z 21) (Z 21) (Z 25), VAESENCLAST (Z 20) (Z 20) (Z 24),
  VAESENCLAST (Z 21) (Z 21) (Z 24), VPUNPCKLWD (Z 16) (Z 20) (Z 21),
  VPUNPCKHWD (Z 17) (Z 20) (Z 21), VBROADCASTI32X4 (Z 18) (InMem M128 (A 14 30752)),
  VPXORQ (Z 18) (Z 18) (Z 22), VBROADCASTI32X4 (Z 19) (InMem M128 (A 14 30768)),
  VPXORQ (Z 19) (Z 19) (Z 22), VAESENC (Z 18) (Z 18) (Z 31), VAESENC (Z 19) (Z 19) (Z 31),
  VAESENC (Z 18) (Z 18) (Z 30), VAESENC (Z 19) (Z 19) (Z 30), VAESENC (Z 18) (Z 18) (Z 29),
  VAESENC (Z 19) (Z 19) (Z 29), VAESENC (Z 18) (Z 18) (Z 28), VAESENC (Z 19) (Z 19) (Z 28),
  VAESENC (Z 18) (Z 18) (Z 27), VAESENC (Z 19) (Z 19) (Z 27)]

/-- A list of instructions, of length 1. -/
def frodo_aes_scale2 : List instruction := [
  SHL (R 15) (Imm8 2)]

/-- A list of instructions, of length 46. -/
def frodo_sa_vnni_step : List instruction := [
  VAESENC (Z 20) (Z 18) (Z 26), VAESENC (Z 21) (Z 19) (Z 26), VAESENC (Z 20) (Z 20) (Z 25),
  VAESENC (Z 21) (Z 21) (Z 25), VBROADCASTI32X4 (Z 18) (InMem M128 (AX 14 7 3 30784)),
  VPXORQ (Z 18) (Z 18) (Z 22), VAESENCLAST (Z 20) (Z 20) (Z 24), VAESENCLAST (Z 21) (Z 21) (Z 24),
  VBROADCASTI32X4 (Z 19) (InMem M128 (AX 14 7 3 30800)), VPXORQ (Z 19) (Z 19) (Z 22),
  VAESENC (Z 18) (Z 18) (Z 31), VAESENC (Z 19) (Z 19) (Z 31), VAESENC (Z 18) (Z 18) (Z 30),
  VAESENC (Z 19) (Z 19) (Z 30), VAESENC (Z 18) (Z 18) (Z 29), VAESENC (Z 19) (Z 19) (Z 29),
  VAESENC (Z 18) (Z 18) (Z 28), VAESENC (Z 19) (Z 19) (Z 28), VAESENC (Z 18) (Z 18) (Z 27),
  VAESENC (Z 19) (Z 19) (Z 27), VPBROADCASTD (Z 23) (InMem M32 (AX 14 7 0 6400)),
  VPDPWSSD (Z 0) (Z 16) (Z 23), VPDPWSSD (Z 8) (Z 17) (Z 23),
  VPBROADCASTD (Z 23) (InMem M32 (AX 14 7 0 9088)), VPDPWSSD (Z 1) (Z 16) (Z 23),
  VPDPWSSD (Z 9) (Z 17) (Z 23), VPBROADCASTD (Z 23) (InMem M32 (AX 14 7 0 11776)),
  VPDPWSSD (Z 2) (Z 16) (Z 23), VPDPWSSD (Z 10) (Z 17) (Z 23),
  VPBROADCASTD (Z 23) (InMem M32 (AX 14 7 0 14464)), VPDPWSSD (Z 3) (Z 16) (Z 23),
  VPDPWSSD (Z 11) (Z 17) (Z 23), VPBROADCASTD (Z 23) (InMem M32 (AX 14 7 0 17152)),
  VPDPWSSD (Z 4) (Z 16) (Z 23), VPDPWSSD (Z 12) (Z 17) (Z 23),
  VPBROADCASTD (Z 23) (InMem M32 (AX 14 7 0 19840)), VPDPWSSD (Z 5) (Z 16) (Z 23),
  VPDPWSSD (Z 13) (Z 17) (Z 23), VPBROADCASTD (Z 23) (InMem M32 (AX 14 7 0 22528)),
  VPDPWSSD (Z 6) (Z 16) (Z 23), VPDPWSSD (Z 14) (Z 17) (Z 23),
  VPBROADCASTD (Z 23) (InMem M32 (AX 14 7 0 25216)), VPDPWSSD (Z 7) (Z 16) (Z 23),
  VPDPWSSD (Z 15) (Z 17) (Z 23), VPUNPCKLWD (Z 16) (Z 20) (Z 21), VPUNPCKHWD (Z 17) (Z 20) (Z 21)]

/-- A list of instructions, of length 1. -/
def frodo_aes_index2 : List instruction := [
  ADD (R 7) (Imm8 4)]

/-- A list of instructions, of length 57. -/
def frodo_sa_zmm_end : List instruction := [
  ADD (R 7) (R 8), VPUNPCKLWD (Z 16) (Z 0) (Z 8), VPUNPCKHWD (Z 8) (Z 0) (Z 8),
  VPUNPCKLWD (Z 0) (Z 16) (Z 8), VPUNPCKHWD (Z 8) (Z 16) (Z 8), VPUNPCKLWD (Z 0) (Z 0) (Z 8),
  VMOVDQU64 (InMem M512 (A 7 0)) (Z 0), ADD (R 7) (R 1), VPUNPCKLWD (Z 16) (Z 1) (Z 9),
  VPUNPCKHWD (Z 9) (Z 1) (Z 9), VPUNPCKLWD (Z 1) (Z 16) (Z 9), VPUNPCKHWD (Z 9) (Z 16) (Z 9),
  VPUNPCKLWD (Z 1) (Z 1) (Z 9), VMOVDQU64 (InMem M512 (A 7 0)) (Z 1), ADD (R 7) (R 1),
  VPUNPCKLWD (Z 16) (Z 2) (Z 10), VPUNPCKHWD (Z 10) (Z 2) (Z 10), VPUNPCKLWD (Z 2) (Z 16) (Z 10),
  VPUNPCKHWD (Z 10) (Z 16) (Z 10), VPUNPCKLWD (Z 2) (Z 2) (Z 10),
  VMOVDQU64 (InMem M512 (A 7 0)) (Z 2), ADD (R 7) (R 1), VPUNPCKLWD (Z 16) (Z 3) (Z 11),
  VPUNPCKHWD (Z 11) (Z 3) (Z 11), VPUNPCKLWD (Z 3) (Z 16) (Z 11), VPUNPCKHWD (Z 11) (Z 16) (Z 11),
  VPUNPCKLWD (Z 3) (Z 3) (Z 11), VMOVDQU64 (InMem M512 (A 7 0)) (Z 3), ADD (R 7) (R 1),
  VPUNPCKLWD (Z 16) (Z 4) (Z 12), VPUNPCKHWD (Z 12) (Z 4) (Z 12), VPUNPCKLWD (Z 4) (Z 16) (Z 12),
  VPUNPCKHWD (Z 12) (Z 16) (Z 12), VPUNPCKLWD (Z 4) (Z 4) (Z 12),
  VMOVDQU64 (InMem M512 (A 7 0)) (Z 4), ADD (R 7) (R 1), VPUNPCKLWD (Z 16) (Z 5) (Z 13),
  VPUNPCKHWD (Z 13) (Z 5) (Z 13), VPUNPCKLWD (Z 5) (Z 16) (Z 13), VPUNPCKHWD (Z 13) (Z 16) (Z 13),
  VPUNPCKLWD (Z 5) (Z 5) (Z 13), VMOVDQU64 (InMem M512 (A 7 0)) (Z 5), ADD (R 7) (R 1),
  VPUNPCKLWD (Z 16) (Z 6) (Z 14), VPUNPCKHWD (Z 14) (Z 6) (Z 14), VPUNPCKLWD (Z 6) (Z 16) (Z 14),
  VPUNPCKHWD (Z 14) (Z 16) (Z 14), VPUNPCKLWD (Z 6) (Z 6) (Z 14),
  VMOVDQU64 (InMem M512 (A 7 0)) (Z 6), ADD (R 7) (R 1), VPUNPCKLWD (Z 16) (Z 7) (Z 15),
  VPUNPCKHWD (Z 15) (Z 7) (Z 15), VPUNPCKLWD (Z 7) (Z 16) (Z 15), VPUNPCKHWD (Z 15) (Z 16) (Z 15),
  VPUNPCKLWD (Z 7) (Z 7) (Z 15), VMOVDQU64 (InMem M512 (A 7 0)) (Z 7), ADD (R 7) (R 1)]

/-- The code between the landing pad and the return. -/
def frodo_aes_sa_vnni_prog : prog :=
  .seq (.run frodo_aes_enter) <|
  .seq (.put 0 3) <|
  .seq (.put 1 5) <|
  .seq (.put 2 12) <|
  .seq (.put 3 13) <|
  .seq (.put 4 14) <|
  .seq (.put 5 15) <|
  .seq (.run frodo_aes_unpack) <|
  .seq (.run frodo_sa_vnni_shape) <|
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
    .seq (.loop 618 659 <|
      .run frodo_aes_f) <|
    .seq (.run frodo_aes_g_start) <|
    .loop 675 718 <|
      .run frodo_aes_g) <|
  .seq (.seq (.seq (.run frodo_zmm_copy_start) <|
      .loop 720 873 <|
        .run frodo_zmm_copy) <|
    .run frodo_sa_vnni_keys) <|
  .seq (.loop 929 5218 <|
    .seq (.get 8 7 23) <|
    .seq (.get 0 16 23) <|
    .seq (.run frodo_sa_vnni_head) <|
    .seq (.get 6 17 23) <|
    .seq (.get 9 9 23) <|
    .seq (.get 10 10 23) <|
    .seq (.run frodo_aes_count) <|
    .seq (.put 9 9) <|
    .seq (.run frodo_aes_scale2) <|
    .seq (.run frodo_aes_compare) <|
    .seq (.skip false 1360 4416 <|
      .loop 1360 4416 <|
        .seq (.seq (.run frodo_sa_vnni_step) <|
          .run frodo_aes_index2) <|
        .seq (.run frodo_ride_theta) <|
        .seq (.seq (.run frodo_sa_vnni_step) <|
          .run frodo_aes_index2) <|
        .seq (.run frodo_ride_rho0) <|
        .seq (.run frodo_ride_chi0) <|
        .seq (.run frodo_ride_rho1) <|
        .seq (.seq (.run frodo_sa_vnni_step) <|
          .run frodo_aes_index2) <|
        .seq (.run frodo_ride_chi1) <|
        .seq (.run frodo_ride_rho2) <|
        .seq (.seq (.run frodo_sa_vnni_step) <|
          .run frodo_aes_index2) <|
        .seq (.run frodo_ride_chi2) <|
        .seq (.run frodo_ride_rho3) <|
        .seq (.run frodo_ride_chi3) <|
        .seq (.seq (.run frodo_sa_vnni_step) <|
          .run frodo_aes_index2) <|
        .seq (.run frodo_ride_rho4) <|
        .seq (.run frodo_ride_chi4) <|
        .seq (.run frodo_ride_end) <|
        .seq (.skip true 3931 4407 <|
          .seq (.get 13 11 23) <|
          .seq (.get 9 12 23) <|
          .seq (.run frodo_ride_copy) <|
          .seq (.skip true 4340 4396 <|
            .run frodo_ride_more) <|
          .seq (.run frodo_ride_next) <|
          .put 11 13) <|
        .run frodo_aes_compare) <|
    .seq (.put 17 6) <|
    .seq (.get 15 13 23) <|
    .seq (.loop 4438 4777 <|
      .seq (.seq (.run frodo_sa_vnni_step) <|
        .run frodo_aes_index2) <|
      .run frodo_aes_compare) <|
    .seq (.get 8 7 23) <|
    .seq (.get 7 6 23) <|
    .seq (.get 6 15 23) <|
    .seq (.get 1 13 23) <|
    .seq (.run frodo_sa_zmm_end) <|
    .seq (.get 8 7 23) <|
    .seq (.get 10 14 23) <|
    .seq (.get 11 8 23) <|
    .seq (.run frodo_aes_advance64) <|
    .seq (.put 7 8) <|
    .seq (.put 14 10) <|
    .run frodo_aes_last) <|
  .seq (.get 3 0 23) <|
  .seq (.get 5 1 23) <|
  .seq (.get 12 2 23) <|
  .seq (.get 13 3 23) <|
  .seq (.get 14 4 23) <|
  .seq (.get 15 5 23) <|
  .seq (.run frodo_aes_leave) <|
  .run frodo_leave_evex

/-- The code is the program, and the stack pointer and the arguments decide its addresses and
its jumps. -/
theorem frodo_aes_sa_vnni_ok :
    routine_ok frodo_aes_sa_vnni_tmc frodo_aes_sa_vnni_prog 5407 6 = true := by
  decide +kernel

end FrodoAsm.X86
