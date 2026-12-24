import Gen.X86.FrodoAesSaWino
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `frodo_aes_sa_wino`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- A list of instructions, of length 9. -/
def frodo_sa_wino_shape : List instruction := [
  MOV (R 5) (R 9), SUB (R 5) (Imm8 1), SHR (R 5) (Imm8 3), MOV (E 10) (Imm32 13108),
  IMUL (R 5) (R 10), SHR (R 5) (Imm8 16), XOR (E 10) (E 10), MOV (R 11) (R 9),
  MOV (E 12) (Imm32 32)]

/-- A list of instructions, of length 40. -/
def frodo_sa_wino_keys : List instruction := [
  VBROADCASTI32X4 (Z 31) (InMem M128 (A 2 48)), VBROADCASTI32X4 (Z 30) (InMem M128 (A 2 64)),
  VBROADCASTI32X4 (Z 29) (InMem M128 (A 2 80)), VBROADCASTI32X4 (Z 28) (InMem M128 (A 2 96)),
  VBROADCASTI32X4 (Z 27) (InMem M128 (A 2 112)), VBROADCASTI32X4 (Z 26) (InMem M128 (A 2 128)),
  VBROADCASTI32X4 (Z 25) (InMem M128 (A 2 144)), VBROADCASTI32X4 (Z 24) (InMem M128 (A 2 160)),
  MOV (R 0) (Imm64 0x9000100080000), MOV (InMem M64 (A 14 6272)) (R 0),
  MOV (R 0) (Imm64 0xb0003000a0002), MOV (InMem M64 (A 14 6280)) (R 0),
  MOV (R 0) (Imm64 0xd0005000c0004), MOV (InMem M64 (A 14 6288)) (R 0),
  MOV (R 0) (Imm64 0xf0007000e0006), MOV (InMem M64 (A 14 6296)) (R 0),
  MOV (R 0) (Imm64 0x29002100280020), MOV (InMem M64 (A 14 6304)) (R 0),
  MOV (R 0) (Imm64 0x2b0023002a0022), MOV (InMem M64 (A 14 6312)) (R 0),
  MOV (R 0) (Imm64 0x2d0025002c0024), MOV (InMem M64 (A 14 6320)) (R 0),
  MOV (R 0) (Imm64 0x2f0027002e0026), MOV (InMem M64 (A 14 6328)) (R 0),
  MOV (R 0) (Imm64 0x19001100180010), MOV (InMem M64 (A 14 6336)) (R 0),
  MOV (R 0) (Imm64 0x1b0013001a0012), MOV (InMem M64 (A 14 6344)) (R 0),
  MOV (R 0) (Imm64 0x1d0015001c0014), MOV (InMem M64 (A 14 6352)) (R 0),
  MOV (R 0) (Imm64 0x1f0017001e0016), MOV (InMem M64 (A 14 6360)) (R 0),
  MOV (R 0) (Imm64 0x39003100380030), MOV (InMem M64 (A 14 6368)) (R 0),
  MOV (R 0) (Imm64 0x3b0033003a0032), MOV (InMem M64 (A 14 6376)) (R 0),
  MOV (R 0) (Imm64 0x3d0035003c0034), MOV (InMem M64 (A 14 6384)) (R 0),
  MOV (R 0) (Imm64 0x3f0037003e0036), MOV (InMem M64 (A 14 6392)) (R 0)]

/-- A list of instructions, of length 26. -/
def frodo_sa_wino_sums : List instruction := [
  VPBROADCASTD (Z 9) (InMem M32 (AX 14 7 0 6400)),
  VPBROADCASTD (Z 10) (InMem M32 (AX 14 7 0 6404)), VPDPWSSD (Z 0) (Z 10) (Z 9),
  VPBROADCASTD (Z 9) (InMem M32 (AX 14 7 0 9088)),
  VPBROADCASTD (Z 10) (InMem M32 (AX 14 7 0 9092)), VPDPWSSD (Z 1) (Z 10) (Z 9),
  VPBROADCASTD (Z 9) (InMem M32 (AX 14 7 0 11776)),
  VPBROADCASTD (Z 10) (InMem M32 (AX 14 7 0 11780)), VPDPWSSD (Z 2) (Z 10) (Z 9),
  VPBROADCASTD (Z 9) (InMem M32 (AX 14 7 0 14464)),
  VPBROADCASTD (Z 10) (InMem M32 (AX 14 7 0 14468)), VPDPWSSD (Z 3) (Z 10) (Z 9),
  VPBROADCASTD (Z 9) (InMem M32 (AX 14 7 0 17152)),
  VPBROADCASTD (Z 10) (InMem M32 (AX 14 7 0 17156)), VPDPWSSD (Z 4) (Z 10) (Z 9),
  VPBROADCASTD (Z 9) (InMem M32 (AX 14 7 0 19840)),
  VPBROADCASTD (Z 10) (InMem M32 (AX 14 7 0 19844)), VPDPWSSD (Z 5) (Z 10) (Z 9),
  VPBROADCASTD (Z 9) (InMem M32 (AX 14 7 0 22528)),
  VPBROADCASTD (Z 10) (InMem M32 (AX 14 7 0 22532)), VPDPWSSD (Z 6) (Z 10) (Z 9),
  VPBROADCASTD (Z 9) (InMem M32 (AX 14 7 0 25216)),
  VPBROADCASTD (Z 10) (InMem M32 (AX 14 7 0 25220)), VPDPWSSD (Z 7) (Z 10) (Z 9),
  ADD (R 7) (Imm8 8), CMP (R 7) (R 9)]

/-- A list of instructions, of length 63. -/
def frodo_sa_wino_head : List instruction := [
  VBROADCASTI32X4 (Z 19) (InMem M128 (AX 14 8 0 27904)),
  VBROADCASTI32X4 (Z 20) (InMem M128 (AX 14 8 0 27920)), VMOVDQU64 (Z 0) (InMem M512 (A 14 5760)),
  VMOVDQU64 (Z 1) (InMem M512 (A 14 5824)), VMOVDQU64 (Z 2) (InMem M512 (A 14 5888)),
  VMOVDQU64 (Z 3) (InMem M512 (A 14 5952)), VMOVDQU64 (Z 4) (InMem M512 (A 14 6016)),
  VMOVDQU64 (Z 5) (InMem M512 (A 14 6080)), VMOVDQU64 (Z 6) (InMem M512 (A 14 6144)),
  VMOVDQU64 (Z 7) (InMem M512 (A 14 6208)), VPXOR (X 8) (X 8) (X 8),
  VPXORQ (Z 11) (Z 19) (InMem M512 (A 14 30720)), VPXORQ (Z 12) (Z 20) (InMem M512 (A 14 30720)),
  VAESENC (Z 11) (Z 11) (Z 31), VAESENC (Z 12) (Z 12) (Z 31), VAESENC (Z 11) (Z 11) (Z 30),
  VAESENC (Z 12) (Z 12) (Z 30), VAESENC (Z 13) (Z 11) (Z 29), VAESENC (Z 14) (Z 12) (Z 29),
  VAESENC (Z 13) (Z 13) (Z 28), VAESENC (Z 14) (Z 14) (Z 28), VAESENC (Z 15) (Z 13) (Z 27),
  VAESENC (Z 16) (Z 14) (Z 27), VAESENC (Z 15) (Z 15) (Z 26), VAESENC (Z 16) (Z 16) (Z 26),
  VAESENC (Z 17) (Z 15) (Z 25), VAESENC (Z 18) (Z 16) (Z 25), VAESENCLAST (Z 17) (Z 17) (Z 24),
  VAESENCLAST (Z 18) (Z 18) (Z 24), VMOVDQU64 (Z 9) (InMem M512 (A 14 6272)),
  VPERMI2W (Z 9) (Z 17) (Z 18), VMOVDQU64 (Z 10) (InMem M512 (A 14 6336)),
  VPERMI2W (Z 10) (Z 17) (Z 18), VPXORQ (Z 11) (Z 19) (InMem M512 (A 14 30784)),
  VPXORQ (Z 12) (Z 20) (InMem M512 (A 14 30784)), VAESENC (Z 11) (Z 11) (Z 31),
  VAESENC (Z 12) (Z 12) (Z 31), VAESENC (Z 11) (Z 11) (Z 30), VAESENC (Z 12) (Z 12) (Z 30),
  VAESENC (Z 13) (Z 11) (Z 29), VAESENC (Z 14) (Z 12) (Z 29), VAESENC (Z 13) (Z 13) (Z 28),
  VAESENC (Z 14) (Z 14) (Z 28), VAESENC (Z 15) (Z 13) (Z 27), VAESENC (Z 16) (Z 14) (Z 27),
  VAESENC (Z 15) (Z 15) (Z 26), VAESENC (Z 16) (Z 16) (Z 26),
  VPXORQ (Z 11) (Z 19) (InMem M512 (A 14 30848)), VPXORQ (Z 12) (Z 20) (InMem M512 (A 14 30848)),
  VAESENC (Z 11) (Z 11) (Z 31), VAESENC (Z 12) (Z 12) (Z 31), VAESENC (Z 11) (Z 11) (Z 30),
  VAESENC (Z 12) (Z 12) (Z 30), VAESENC (Z 13) (Z 11) (Z 29), VAESENC (Z 14) (Z 12) (Z 29),
  VAESENC (Z 13) (Z 13) (Z 28), VAESENC (Z 14) (Z 14) (Z 28),
  VPXORQ (Z 11) (Z 19) (InMem M512 (A 14 30912)), VPXORQ (Z 12) (Z 20) (InMem M512 (A 14 30912)),
  VAESENC (Z 11) (Z 11) (Z 31), VAESENC (Z 12) (Z 12) (Z 31), VAESENC (Z 11) (Z 11) (Z 30),
  VAESENC (Z 12) (Z 12) (Z 30)]

/-- A list of instructions, of length 63. -/
def frodo_sa_wino_step : List instruction := [
  VAESENC (Z 17) (Z 15) (Z 25), VAESENC (Z 18) (Z 16) (Z 25), VAESENC (Z 15) (Z 13) (Z 27),
  VAESENC (Z 16) (Z 14) (Z 27), VAESENC (Z 13) (Z 11) (Z 29), VAESENC (Z 14) (Z 12) (Z 29),
  VAESENCLAST (Z 17) (Z 17) (Z 24), VAESENCLAST (Z 18) (Z 18) (Z 24), VAESENC (Z 15) (Z 15) (Z 26),
  VPBROADCASTD (Z 21) (InMem M32 (AX 14 7 0 6404)), VPADDW (Z 21) (Z 21) (Z 9),
  VPBROADCASTD (Z 22) (InMem M32 (AX 14 7 0 6400)), VPADDW (Z 22) (Z 22) (Z 10),
  VPDPWSSD (Z 0) (Z 22) (Z 21), VPBROADCASTD (Z 21) (InMem M32 (AX 14 7 0 9092)),
  VPADDW (Z 21) (Z 21) (Z 9), VPBROADCASTD (Z 22) (InMem M32 (AX 14 7 0 9088)),
  VPADDW (Z 22) (Z 22) (Z 10), VPDPWSSD (Z 1) (Z 22) (Z 21),
  VPBROADCASTD (Z 21) (InMem M32 (AX 14 7 0 11780)), VPADDW (Z 21) (Z 21) (Z 9),
  VPBROADCASTD (Z 22) (InMem M32 (AX 14 7 0 11776)), VPADDW (Z 22) (Z 22) (Z 10),
  VPDPWSSD (Z 2) (Z 22) (Z 21), VPBROADCASTD (Z 21) (InMem M32 (AX 14 7 0 14468)),
  VPADDW (Z 21) (Z 21) (Z 9), VPBROADCASTD (Z 22) (InMem M32 (AX 14 7 0 14464)),
  VPADDW (Z 22) (Z 22) (Z 10), VPDPWSSD (Z 3) (Z 22) (Z 21), VAESENC (Z 16) (Z 16) (Z 26),
  VAESENC (Z 13) (Z 13) (Z 28), VAESENC (Z 14) (Z 14) (Z 28),
  VPXORQ (Z 11) (Z 19) (InMem M512 (AX 14 7 3 30976)),
  VPXORQ (Z 12) (Z 20) (InMem M512 (AX 14 7 3 30976)), VAESENC (Z 11) (Z 11) (Z 31),
  VAESENC (Z 12) (Z 12) (Z 31), VAESENC (Z 11) (Z 11) (Z 30), VAESENC (Z 12) (Z 12) (Z 30),
  VPBROADCASTD (Z 21) (InMem M32 (AX 14 7 0 17156)), VPADDW (Z 21) (Z 21) (Z 9),
  VPBROADCASTD (Z 22) (InMem M32 (AX 14 7 0 17152)), VPADDW (Z 22) (Z 22) (Z 10),
  VPDPWSSD (Z 4) (Z 22) (Z 21), VPBROADCASTD (Z 21) (InMem M32 (AX 14 7 0 19844)),
  VPADDW (Z 21) (Z 21) (Z 9), VPBROADCASTD (Z 22) (InMem M32 (AX 14 7 0 19840)),
  VPADDW (Z 22) (Z 22) (Z 10), VPDPWSSD (Z 5) (Z 22) (Z 21),
  VPBROADCASTD (Z 21) (InMem M32 (AX 14 7 0 22532)), VPADDW (Z 21) (Z 21) (Z 9),
  VPBROADCASTD (Z 22) (InMem M32 (AX 14 7 0 22528)), VPADDW (Z 22) (Z 22) (Z 10),
  VPDPWSSD (Z 6) (Z 22) (Z 21), VPBROADCASTD (Z 21) (InMem M32 (AX 14 7 0 25220)),
  VPADDW (Z 21) (Z 21) (Z 9), VPBROADCASTD (Z 22) (InMem M32 (AX 14 7 0 25216)),
  VPADDW (Z 22) (Z 22) (Z 10), VPDPWSSD (Z 7) (Z 22) (Z 21), VPDPWSSD (Z 8) (Z 10) (Z 9),
  VMOVDQU64 (Z 9) (InMem M512 (A 14 6272)), VPERMI2W (Z 9) (Z 17) (Z 18),
  VMOVDQU64 (Z 10) (InMem M512 (A 14 6336)), VPERMI2W (Z 10) (Z 17) (Z 18)]

/-- A list of instructions, of length 33. -/
def frodo_sa_wino_end : List instruction := [
  ADD (R 7) (R 8), VPSUBW (Z 0) (Z 0) (Z 8), VPSUBW (Z 1) (Z 1) (Z 8), VPSUBW (Z 2) (Z 2) (Z 8),
  VPSUBW (Z 3) (Z 3) (Z 8), VPSUBW (Z 4) (Z 4) (Z 8), VPSUBW (Z 5) (Z 5) (Z 8),
  VPSUBW (Z 6) (Z 6) (Z 8), VPSUBW (Z 7) (Z 7) (Z 8), VPMOVDW (Y 0) (Z 0),
  VMOVDQU (InMem M256 (A 7 0)) (Y 0), ADD (R 7) (R 1), VPMOVDW (Y 1) (Z 1),
  VMOVDQU (InMem M256 (A 7 0)) (Y 1), ADD (R 7) (R 1), VPMOVDW (Y 2) (Z 2),
  VMOVDQU (InMem M256 (A 7 0)) (Y 2), ADD (R 7) (R 1), VPMOVDW (Y 3) (Z 3),
  VMOVDQU (InMem M256 (A 7 0)) (Y 3), ADD (R 7) (R 1), VPMOVDW (Y 4) (Z 4),
  VMOVDQU (InMem M256 (A 7 0)) (Y 4), ADD (R 7) (R 1), VPMOVDW (Y 5) (Z 5),
  VMOVDQU (InMem M256 (A 7 0)) (Y 5), ADD (R 7) (R 1), VPMOVDW (Y 6) (Z 6),
  VMOVDQU (InMem M256 (A 7 0)) (Y 6), ADD (R 7) (R 1), VPMOVDW (Y 7) (Z 7),
  VMOVDQU (InMem M256 (A 7 0)) (Y 7), ADD (R 7) (R 1)]

/-- The code between the landing pad and the return. -/
def frodo_aes_sa_wino_prog : prog :=
  .seq (.run frodo_aes_enter) <|
  .seq (.put 0 3) <|
  .seq (.put 1 5) <|
  .seq (.put 2 12) <|
  .seq (.put 3 13) <|
  .seq (.put 4 14) <|
  .seq (.put 5 15) <|
  .seq (.run frodo_aes_unpack) <|
  .seq (.run frodo_sa_wino_shape) <|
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
    .seq (.run frodo_sa_wino_keys) <|
    .seq (.run frodo_wino_start) <|
    .seq (.loop 1231 1468 <|
      .run frodo_sa_wino_sums) <|
    .run frodo_wino_negated) <|
  .seq (.loop 1572 6679 <|
    .seq (.get 8 7 21) <|
    .seq (.get 0 16 21) <|
    .seq (.run frodo_sa_wino_head) <|
    .seq (.get 6 17 21) <|
    .seq (.get 9 9 21) <|
    .seq (.get 10 10 21) <|
    .seq (.run frodo_aes_count) <|
    .seq (.put 9 9) <|
    .seq (.run frodo_aes_scale3) <|
    .seq (.run frodo_aes_compare) <|
    .seq (.skip false 2117 5893 <|
      .loop 2117 5893 <|
        .seq (.seq (.run frodo_sa_wino_step) <|
          .run frodo_aes_index3) <|
        .seq (.run frodo_ride_theta) <|
        .seq (.seq (.run frodo_sa_wino_step) <|
          .run frodo_aes_index3) <|
        .seq (.run frodo_ride_rho0) <|
        .seq (.run frodo_ride_chi0) <|
        .seq (.run frodo_ride_rho1) <|
        .seq (.seq (.run frodo_sa_wino_step) <|
          .run frodo_aes_index3) <|
        .seq (.run frodo_ride_chi1) <|
        .seq (.run frodo_ride_rho2) <|
        .seq (.seq (.run frodo_sa_wino_step) <|
          .run frodo_aes_index3) <|
        .seq (.run frodo_ride_chi2) <|
        .seq (.run frodo_ride_rho3) <|
        .seq (.run frodo_ride_chi3) <|
        .seq (.seq (.run frodo_sa_wino_step) <|
          .run frodo_aes_index3) <|
        .seq (.run frodo_ride_rho4) <|
        .seq (.run frodo_ride_chi4) <|
        .seq (.run frodo_ride_end) <|
        .seq (.skip true 5408 5884 <|
          .seq (.get 13 11 21) <|
          .seq (.get 9 12 21) <|
          .seq (.run frodo_ride_copy) <|
          .seq (.skip true 5817 5873 <|
            .run frodo_ride_more) <|
          .seq (.run frodo_ride_next) <|
          .put 11 13) <|
        .run frodo_aes_compare) <|
    .seq (.put 17 6) <|
    .seq (.get 15 13 21) <|
    .seq (.loop 5915 6398 <|
      .seq (.seq (.run frodo_sa_wino_step) <|
        .run frodo_aes_index3) <|
      .run frodo_aes_compare) <|
    .seq (.get 8 7 21) <|
    .seq (.get 7 6 21) <|
    .seq (.get 6 15 21) <|
    .seq (.get 1 13 21) <|
    .seq (.run frodo_sa_wino_end) <|
    .seq (.get 8 7 21) <|
    .seq (.get 10 14 21) <|
    .seq (.get 11 8 21) <|
    .seq (.run frodo_aes_advance32) <|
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
theorem frodo_aes_sa_wino_ok :
    routine_ok frodo_aes_sa_wino_tmc frodo_aes_sa_wino_prog 6868 6 = true := by
  decide +kernel

end FrodoAsm.X86
