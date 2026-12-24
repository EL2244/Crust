import Proof.X86.WideProg

/-!
# Lists of instructions of FrodoKEM's routines

The lists that several routines have. Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- A list of instructions, of length 2. -/
def frodo_aes_advance128 : List instruction := [
  ADD (R 8) (R 10), MOV (E 10) (Imm32 128)]

/-- A list of instructions, of length 2. -/
def frodo_aes_advance32 : List instruction := [
  ADD (R 8) (R 10), MOV (E 10) (Imm32 32)]

/-- A list of instructions, of length 2. -/
def frodo_aes_advance64 : List instruction := [
  ADD (R 8) (R 10), MOV (E 10) (Imm32 64)]

/-- A list of instructions, of length 1. -/
def frodo_aes_compare : List instruction := [
  CMP (R 7) (R 15)]

/-- A list of instructions, of length 48. -/
def frodo_aes_constants : List instruction := [
  MOV (R 0) (Imm64 0x1), MOV (InMem M64 (A 14 200)) (R 0), MOV (R 0) (Imm64 0x8082),
  MOV (InMem M64 (A 14 408)) (R 0), MOV (R 0) (Imm64 0x800000000000808a),
  MOV (InMem M64 (A 14 616)) (R 0), MOV (R 0) (Imm64 0x8000000080008000),
  MOV (InMem M64 (A 14 824)) (R 0), MOV (R 0) (Imm64 0x808b), MOV (InMem M64 (A 14 1032)) (R 0),
  MOV (R 0) (Imm64 0x80000001), MOV (InMem M64 (A 14 1240)) (R 0),
  MOV (R 0) (Imm64 0x8000000080008081), MOV (InMem M64 (A 14 1448)) (R 0),
  MOV (R 0) (Imm64 0x8000000000008009), MOV (InMem M64 (A 14 1656)) (R 0), MOV (R 0) (Imm64 0x8a),
  MOV (InMem M64 (A 14 1864)) (R 0), MOV (R 0) (Imm64 0x88), MOV (InMem M64 (A 14 2072)) (R 0),
  MOV (R 0) (Imm64 0x80008009), MOV (InMem M64 (A 14 2280)) (R 0), MOV (R 0) (Imm64 0x8000000a),
  MOV (InMem M64 (A 14 2488)) (R 0), MOV (R 0) (Imm64 0x8000808b),
  MOV (InMem M64 (A 14 2696)) (R 0), MOV (R 0) (Imm64 0x800000000000008b),
  MOV (InMem M64 (A 14 2904)) (R 0), MOV (R 0) (Imm64 0x8000000000008089),
  MOV (InMem M64 (A 14 3112)) (R 0), MOV (R 0) (Imm64 0x8000000000008003),
  MOV (InMem M64 (A 14 3320)) (R 0), MOV (R 0) (Imm64 0x8000000000008002),
  MOV (InMem M64 (A 14 3528)) (R 0), MOV (R 0) (Imm64 0x8000000000000080),
  MOV (InMem M64 (A 14 3736)) (R 0), MOV (R 0) (Imm64 0x800a), MOV (InMem M64 (A 14 3944)) (R 0),
  MOV (R 0) (Imm64 0x800000008000000a), MOV (InMem M64 (A 14 4152)) (R 0),
  MOV (R 0) (Imm64 0x8000000080008081), MOV (InMem M64 (A 14 4360)) (R 0),
  MOV (R 0) (Imm64 0x8000000000008080), MOV (InMem M64 (A 14 4568)) (R 0),
  MOV (R 0) (Imm64 0x80000001), MOV (InMem M64 (A 14 4776)) (R 0),
  MOV (R 0) (Imm64 0x8000000080008008), MOV (InMem M64 (A 14 4984)) (R 0)]

/-- A list of instructions, of length 9. -/
def frodo_aes_count : List instruction := [
  XOR (E 7) (E 7), MOV (R 11) (R 9), SUB (R 11) (R 10), MOV (R 15) (R 11), SAR (R 15) (Imm8 63),
  AND (R 15) (R 11), ADD (R 15) (R 10), SUB (R 9) (R 15), LEA (R 15) (AX 15 15 2 0)]

/-- A list of instructions, of length 1. -/
def frodo_aes_enter : List instruction := [
  SUB (R 4) (Imm32 144)]

/-- A list of instructions, of length 8. -/
def frodo_aes_f : List instruction := [
  VMOVD (X 0) (E 0), VPXOR (X 0) (X 0) (X 1), VAESENC (X 0) (X 0) (X 2), VAESENC (X 0) (X 0) (X 3),
  VMOVDQU (InMem M128 (AX 14 1 0 30720)) (X 0), ADD (R 0) (Imm8 1), ADD (R 1) (Imm8 16),
  CMP (R 1) (R 15)]

/-- A list of instructions, of length 7. -/
def frodo_aes_f_start : List instruction := [
  VMOVDQU (X 1) (InMem M128 (A 2 0)), VMOVDQU (X 2) (InMem M128 (A 2 16)),
  VMOVDQU (X 3) (InMem M128 (A 2 32)), MOV (R 15) (R 9), SHL (R 15) (Imm8 3), XOR (E 0) (E 0),
  XOR (E 1) (E 1)]

/-- A list of instructions, of length 8. -/
def frodo_aes_g : List instruction := [
  VMOVD (X 0) (E 0), VPXOR (X 0) (X 0) (X 1), VAESENC (X 0) (X 0) (X 2), VAESENC (X 0) (X 0) (X 3),
  VMOVDQU (InMem M128 (AX 14 1 0 27904)) (X 0), ADD (R 0) (Imm32 524288), ADD (R 1) (Imm8 16),
  CMP (R 1) (R 15)]

/-- A list of instructions, of length 4. -/
def frodo_aes_g_start : List instruction := [
  VPXOR (X 3) (X 3) (InMem M128 (A 14 30720)), MOV (R 15) (R 9), XOR (E 0) (E 0), XOR (E 1) (E 1)]

/-- A list of instructions, of length 1. -/
def frodo_aes_index3 : List instruction := [
  ADD (R 7) (Imm8 8)]

/-- A list of instructions, of length 1. -/
def frodo_aes_index4 : List instruction := [
  ADD (R 7) (Imm8 16)]

/-- A list of instructions, of length 1. -/
def frodo_aes_index5 : List instruction := [
  ADD (R 7) (Imm8 32)]

/-- A list of instructions, of length 1. -/
def frodo_aes_last : List instruction := [
  CMP (R 8) (R 11)]

/-- A list of instructions, of length 1. -/
def frodo_aes_leave : List instruction := [
  ADD (R 4) (Imm32 144)]

/-- A list of instructions, of length 1. -/
def frodo_aes_scale3 : List instruction := [
  SHL (R 15) (Imm8 3)]

/-- A list of instructions, of length 1. -/
def frodo_aes_scale4 : List instruction := [
  SHL (R 15) (Imm8 4)]

/-- A list of instructions, of length 1. -/
def frodo_aes_scale5 : List instruction := [
  SHL (R 15) (Imm8 5)]

/-- A list of instructions, of length 10. -/
def frodo_aes_unpack : List instruction := [
  MOV (R 14) (R 8), MOV (R 0) (R 9), SHR (R 0) (Imm8 32), MOV (R 3) (R 9), SHL (R 3) (Imm8 32),
  SHR (R 3) (Imm8 48), LEA (R 3) (AX 3 3 1 0), SHL (R 3) (Imm8 3), SHL (R 9) (Imm8 48),
  SHR (R 9) (Imm8 47)]

/-- A list of instructions, of length 12. -/
def frodo_aesni_head : List instruction := [
  VMOVDQU (X 8) (InMem M128 (A 0 48)), VMOVDQU (X 9) (InMem M128 (A 0 64)),
  VMOVDQU (X 10) (InMem M128 (A 0 80)), VMOVDQU (X 11) (InMem M128 (A 0 96)),
  VMOVDQU (X 12) (InMem M128 (A 0 112)), VMOVDQU (X 13) (InMem M128 (A 0 128)),
  VMOVDQU (X 14) (InMem M128 (A 0 144)), VMOVDQU (X 15) (InMem M128 (A 0 160)),
  VMOVDQU (X 4) (InMem M128 (AX 14 8 0 30720)), VMOVDQU (X 5) (InMem M128 (AX 14 8 0 30736)),
  VMOVDQU (X 6) (InMem M128 (AX 14 8 0 30752)), VMOVDQU (X 7) (InMem M128 (AX 14 8 0 30768))]

/-- A list of instructions, of length 10. -/
def frodo_aesni_shape : List instruction := [
  MOV (R 5) (R 9), SUB (R 5) (Imm8 1), SHR (R 5) (Imm8 4), MOV (E 10) (Imm32 13108),
  IMUL (R 5) (R 10), SHR (R 5) (Imm8 16), XOR (E 10) (E 10), MOV (R 11) (R 9), SHL (R 11) (Imm8 3),
  MOV (E 12) (Imm32 64)]

/-- A list of instructions, of length 41. -/
def frodo_aesni_step : List instruction := [
  VMOVDQU (X 3) (InMem M128 (AX 14 7 0 27904)), VPXOR (X 0) (X 3) (X 4), VPXOR (X 1) (X 3) (X 5),
  VPXOR (X 2) (X 3) (X 6), VPXOR (X 3) (X 3) (X 7), VAESENC (X 0) (X 0) (X 8),
  VAESENC (X 1) (X 1) (X 8), VAESENC (X 2) (X 2) (X 8), VAESENC (X 3) (X 3) (X 8),
  VAESENC (X 0) (X 0) (X 9), VAESENC (X 1) (X 1) (X 9), VAESENC (X 2) (X 2) (X 9),
  VAESENC (X 3) (X 3) (X 9), VAESENC (X 0) (X 0) (X 10), VAESENC (X 1) (X 1) (X 10),
  VAESENC (X 2) (X 2) (X 10), VAESENC (X 3) (X 3) (X 10), VAESENC (X 0) (X 0) (X 11),
  VAESENC (X 1) (X 1) (X 11), VAESENC (X 2) (X 2) (X 11), VAESENC (X 3) (X 3) (X 11),
  VAESENC (X 0) (X 0) (X 12), VAESENC (X 1) (X 1) (X 12), VAESENC (X 2) (X 2) (X 12),
  VAESENC (X 3) (X 3) (X 12), VAESENC (X 0) (X 0) (X 13), VAESENC (X 1) (X 1) (X 13),
  VAESENC (X 2) (X 2) (X 13), VAESENC (X 3) (X 3) (X 13), VAESENC (X 0) (X 0) (X 14),
  VAESENC (X 1) (X 1) (X 14), VAESENC (X 2) (X 2) (X 14), VAESENC (X 3) (X 3) (X 14),
  VAESENCLAST (X 0) (X 0) (X 15), VAESENCLAST (X 1) (X 1) (X 15), VAESENCLAST (X 2) (X 2) (X 15),
  VAESENCLAST (X 3) (X 3) (X 15), VMOVDQU (InMem M128 (AX 14 7 0 6400)) (X 0),
  VMOVDQU (InMem M128 (AX 14 7 0 9088)) (X 1), VMOVDQU (InMem M128 (AX 14 7 0 11776)) (X 2),
  VMOVDQU (InMem M128 (AX 14 7 0 14464)) (X 3)]

/-- A list of instructions, of length 29. -/
def frodo_as2_end : List instruction := [
  VPUNPCKLWD (Y 8) (Y 0) (Y 1), VPUNPCKHWD (Y 0) (Y 0) (Y 1), VPADDW (Y 0) (Y 8) (Y 0),
  VPUNPCKLWD (Y 8) (Y 2) (Y 3), VPUNPCKHWD (Y 2) (Y 2) (Y 3), VPADDW (Y 2) (Y 8) (Y 2),
  VPUNPCKLWD (Y 8) (Y 4) (Y 5), VPUNPCKHWD (Y 4) (Y 4) (Y 5), VPADDW (Y 4) (Y 8) (Y 4),
  VPUNPCKLWD (Y 8) (Y 6) (Y 7), VPUNPCKHWD (Y 6) (Y 6) (Y 7), VPADDW (Y 6) (Y 8) (Y 6),
  VPUNPCKLDQ (Y 8) (Y 0) (Y 2), VPUNPCKHDQ (Y 0) (Y 0) (Y 2), VPADDW (Y 0) (Y 8) (Y 0),
  VPUNPCKLDQ (Y 8) (Y 4) (Y 6), VPUNPCKHDQ (Y 4) (Y 4) (Y 6), VPADDW (Y 4) (Y 8) (Y 4),
  VPUNPCKLQDQ (Y 8) (Y 0) (Y 4), VPUNPCKHQDQ (Y 0) (Y 0) (Y 4), VPADDW (Y 0) (Y 8) (Y 0),
  VEXTRACTI128 (X 8) (Y 0) (Imm8 1), VPADDW (X 0) (X 8) (X 0), VMOVDQU (InMem M128 (A 7 0)) (X 0),
  SUB (R 6) (R 1), SUB (R 2) (R 1), ADD (R 2) (R 8), ADD (R 7) (Imm8 16), CMP (R 7) (R 9)]

/-- A list of instructions, of length 10. -/
def frodo_as2_head : List instruction := [
  VPXOR (X 0) (X 0) (X 0), VPXOR (X 1) (X 1) (X 1), VPXOR (X 2) (X 2) (X 2),
  VPXOR (X 3) (X 3) (X 3), VPXOR (X 4) (X 4) (X 4), VPXOR (X 5) (X 5) (X 5),
  VPXOR (X 6) (X 6) (X 6), VPXOR (X 7) (X 7) (X 7), LEA (R 11) (AX 6 1 2 0),
  LEA (R 0) (AX 6 1 0 0)]

/-- A list of instructions, of length 4. -/
def frodo_as2_start : List instruction := [
  ADD (R 1) (R 1), LEA (R 10) (AX 1 1 1 0), SHL (R 9) (Imm8 4), ADD (R 9) (R 7)]

/-- A list of instructions, of length 21. -/
def frodo_as2_step : List instruction := [
  VMOVDQU (Y 8) (InMem M256 (A 2 0)), VPMULLW (Y 9) (Y 8) (InMem M256 (A 6 0)),
  VPADDW (Y 0) (Y 9) (Y 0), VPMULLW (Y 9) (Y 8) (InMem M256 (AX 6 1 0 0)),
  VPADDW (Y 1) (Y 9) (Y 1), VPMULLW (Y 9) (Y 8) (InMem M256 (AX 6 1 1 0)),
  VPADDW (Y 2) (Y 9) (Y 2), VPMULLW (Y 9) (Y 8) (InMem M256 (AX 6 10 0 0)),
  VPADDW (Y 3) (Y 9) (Y 3), VPMULLW (Y 9) (Y 8) (InMem M256 (A 11 0)), VPADDW (Y 4) (Y 9) (Y 4),
  VPMULLW (Y 9) (Y 8) (InMem M256 (AX 11 1 0 0)), VPADDW (Y 5) (Y 9) (Y 5),
  VPMULLW (Y 9) (Y 8) (InMem M256 (AX 11 1 1 0)), VPADDW (Y 6) (Y 9) (Y 6),
  VPMULLW (Y 9) (Y 8) (InMem M256 (AX 11 10 0 0)), VPADDW (Y 7) (Y 9) (Y 7), ADD (R 6) (Imm8 32),
  ADD (R 11) (Imm8 32), ADD (R 2) (Imm8 32), CMP (R 6) (R 0)]

/-- A list of instructions, of length 17. -/
def frodo_leave_evex : List instruction := [
  VPXORQ (X 16) (X 16) (X 16), VPXORQ (X 17) (X 17) (X 17), VPXORQ (X 18) (X 18) (X 18),
  VPXORQ (X 19) (X 19) (X 19), VPXORQ (X 20) (X 20) (X 20), VPXORQ (X 21) (X 21) (X 21),
  VPXORQ (X 22) (X 22) (X 22), VPXORQ (X 23) (X 23) (X 23), VPXORQ (X 24) (X 24) (X 24),
  VPXORQ (X 25) (X 25) (X 25), VPXORQ (X 26) (X 26) (X 26), VPXORQ (X 27) (X 27) (X 27),
  VPXORQ (X 28) (X 28) (X 28), VPXORQ (X 29) (X 29) (X 29), VPXORQ (X 30) (X 30) (X 30),
  VPXORQ (X 31) (X 31) (X 31), VZEROUPPER]

/-- A list of instructions, of length 1. -/
def frodo_leave_vex : List instruction := [
  VZEROUPPER]

/-- A list of instructions, of length 16. -/
def frodo_ride_chi0 : List instruction := [
  ANDN (R 13) (R 3) (R 1), XOR (R 13) (R 0), XOR (R 13) (InMem M64 (A 6 200)),
  MOV (InMem M64 (A 6 208)) (R 13), ANDN (R 13) (R 1) (R 2), XOR (R 13) (R 3),
  MOV (InMem M64 (A 6 216)) (R 13), ANDN (R 13) (R 2) (R 5), XOR (R 13) (R 1),
  MOV (InMem M64 (A 6 224)) (R 13), ANDN (R 13) (R 5) (R 0), XOR (R 13) (R 2),
  MOV (InMem M64 (A 6 232)) (R 13), ANDN (R 13) (R 0) (R 3), XOR (R 13) (R 5),
  MOV (InMem M64 (A 6 240)) (R 13)]

/-- A list of instructions, of length 15. -/
def frodo_ride_chi1 : List instruction := [
  ANDN (R 13) (R 3) (R 1), XOR (R 13) (R 0), MOV (InMem M64 (A 6 248)) (R 13),
  ANDN (R 13) (R 1) (R 2), XOR (R 13) (R 3), MOV (InMem M64 (A 6 256)) (R 13),
  ANDN (R 13) (R 2) (R 5), XOR (R 13) (R 1), MOV (InMem M64 (A 6 264)) (R 13),
  ANDN (R 13) (R 5) (R 0), XOR (R 13) (R 2), MOV (InMem M64 (A 6 272)) (R 13),
  ANDN (R 13) (R 0) (R 3), XOR (R 13) (R 5), MOV (InMem M64 (A 6 280)) (R 13)]

/-- A list of instructions, of length 15. -/
def frodo_ride_chi2 : List instruction := [
  ANDN (R 13) (R 3) (R 1), XOR (R 13) (R 0), MOV (InMem M64 (A 6 288)) (R 13),
  ANDN (R 13) (R 1) (R 2), XOR (R 13) (R 3), MOV (InMem M64 (A 6 296)) (R 13),
  ANDN (R 13) (R 2) (R 5), XOR (R 13) (R 1), MOV (InMem M64 (A 6 304)) (R 13),
  ANDN (R 13) (R 5) (R 0), XOR (R 13) (R 2), MOV (InMem M64 (A 6 312)) (R 13),
  ANDN (R 13) (R 0) (R 3), XOR (R 13) (R 5), MOV (InMem M64 (A 6 320)) (R 13)]

/-- A list of instructions, of length 15. -/
def frodo_ride_chi3 : List instruction := [
  ANDN (R 13) (R 3) (R 1), XOR (R 13) (R 0), MOV (InMem M64 (A 6 328)) (R 13),
  ANDN (R 13) (R 1) (R 2), XOR (R 13) (R 3), MOV (InMem M64 (A 6 336)) (R 13),
  ANDN (R 13) (R 2) (R 5), XOR (R 13) (R 1), MOV (InMem M64 (A 6 344)) (R 13),
  ANDN (R 13) (R 5) (R 0), XOR (R 13) (R 2), MOV (InMem M64 (A 6 352)) (R 13),
  ANDN (R 13) (R 0) (R 3), XOR (R 13) (R 5), MOV (InMem M64 (A 6 360)) (R 13)]

/-- A list of instructions, of length 15. -/
def frodo_ride_chi4 : List instruction := [
  ANDN (R 13) (R 3) (R 1), XOR (R 13) (R 0), MOV (InMem M64 (A 6 368)) (R 13),
  ANDN (R 13) (R 1) (R 2), XOR (R 13) (R 3), MOV (InMem M64 (A 6 376)) (R 13),
  ANDN (R 13) (R 2) (R 5), XOR (R 13) (R 1), MOV (InMem M64 (A 6 384)) (R 13),
  ANDN (R 13) (R 5) (R 0), XOR (R 13) (R 2), MOV (InMem M64 (A 6 392)) (R 13),
  ANDN (R 13) (R 0) (R 3), XOR (R 13) (R 5), MOV (InMem M64 (A 6 400)) (R 13)]

/-- A list of instructions, of length 68. -/
def frodo_ride_copy : List instruction := [
  MOV (R 8) (InMem M64 (A 14 4992)), MOV (InMem M64 (A 14 0)) (R 8),
  MOV (InMem M64 (A 13 0)) (R 8), MOV (R 8) (InMem M64 (A 14 5000)),
  MOV (InMem M64 (A 14 8)) (R 8), MOV (InMem M64 (A 13 8)) (R 8),
  MOV (R 8) (InMem M64 (A 14 5008)), MOV (InMem M64 (A 14 16)) (R 8),
  MOV (InMem M64 (A 13 16)) (R 8), MOV (R 8) (InMem M64 (A 14 5016)),
  MOV (InMem M64 (A 14 24)) (R 8), MOV (InMem M64 (A 13 24)) (R 8),
  MOV (R 8) (InMem M64 (A 14 5024)), MOV (InMem M64 (A 14 32)) (R 8),
  MOV (InMem M64 (A 13 32)) (R 8), MOV (R 8) (InMem M64 (A 14 5032)),
  MOV (InMem M64 (A 14 40)) (R 8), MOV (InMem M64 (A 13 40)) (R 8),
  MOV (R 8) (InMem M64 (A 14 5040)), MOV (InMem M64 (A 14 48)) (R 8),
  MOV (InMem M64 (A 13 48)) (R 8), MOV (R 8) (InMem M64 (A 14 5048)),
  MOV (InMem M64 (A 14 56)) (R 8), MOV (InMem M64 (A 13 56)) (R 8),
  MOV (R 8) (InMem M64 (A 14 5056)), MOV (InMem M64 (A 14 64)) (R 8),
  MOV (InMem M64 (A 13 64)) (R 8), MOV (R 8) (InMem M64 (A 14 5064)),
  MOV (InMem M64 (A 14 72)) (R 8), MOV (InMem M64 (A 13 72)) (R 8),
  MOV (R 8) (InMem M64 (A 14 5072)), MOV (InMem M64 (A 14 80)) (R 8),
  MOV (InMem M64 (A 13 80)) (R 8), MOV (R 8) (InMem M64 (A 14 5080)),
  MOV (InMem M64 (A 14 88)) (R 8), MOV (InMem M64 (A 13 88)) (R 8),
  MOV (R 8) (InMem M64 (A 14 5088)), MOV (InMem M64 (A 14 96)) (R 8),
  MOV (InMem M64 (A 13 96)) (R 8), MOV (R 8) (InMem M64 (A 14 5096)),
  MOV (InMem M64 (A 14 104)) (R 8), MOV (InMem M64 (A 13 104)) (R 8),
  MOV (R 8) (InMem M64 (A 14 5104)), MOV (InMem M64 (A 14 112)) (R 8),
  MOV (InMem M64 (A 13 112)) (R 8), MOV (R 8) (InMem M64 (A 14 5112)),
  MOV (InMem M64 (A 14 120)) (R 8), MOV (InMem M64 (A 13 120)) (R 8),
  MOV (R 8) (InMem M64 (A 14 5120)), MOV (InMem M64 (A 14 128)) (R 8),
  MOV (InMem M64 (A 13 128)) (R 8), MOV (R 8) (InMem M64 (A 14 5128)),
  MOV (InMem M64 (A 14 136)) (R 8), MOV (R 8) (InMem M64 (A 14 5136)),
  MOV (InMem M64 (A 14 144)) (R 8), MOV (R 8) (InMem M64 (A 14 5144)),
  MOV (InMem M64 (A 14 152)) (R 8), MOV (R 8) (InMem M64 (A 14 5152)),
  MOV (InMem M64 (A 14 160)) (R 8), MOV (R 8) (InMem M64 (A 14 5160)),
  MOV (InMem M64 (A 14 168)) (R 8), MOV (R 8) (InMem M64 (A 14 5168)),
  MOV (InMem M64 (A 14 176)) (R 8), MOV (R 8) (InMem M64 (A 14 5176)),
  MOV (InMem M64 (A 14 184)) (R 8), MOV (R 8) (InMem M64 (A 14 5184)),
  MOV (InMem M64 (A 14 192)) (R 8), CMP (R 9) (Imm32 168)]

/-- A list of instructions, of length 3. -/
def frodo_ride_end : List instruction := [
  ADD (R 6) (Imm32 208), LEA (R 13) (A 14 4992), CMP (R 6) (R 13)]

/-- A list of instructions, of length 8. -/
def frodo_ride_more : List instruction := [
  MOV (R 8) (InMem M64 (A 14 136)), MOV (InMem M64 (A 13 136)) (R 8),
  MOV (R 8) (InMem M64 (A 14 144)), MOV (InMem M64 (A 13 144)) (R 8),
  MOV (R 8) (InMem M64 (A 14 152)), MOV (InMem M64 (A 13 152)) (R 8),
  MOV (R 8) (InMem M64 (A 14 160)), MOV (InMem M64 (A 13 160)) (R 8)]

/-- A list of instructions, of length 2. -/
def frodo_ride_next : List instruction := [
  ADD (R 13) (R 9), MOV (R 6) (R 14)]

/-- A list of instructions, of length 14. -/
def frodo_ride_rho0 : List instruction := [
  MOV (R 0) (InMem M64 (A 6 0)), XOR (R 0) (R 8), MOV (R 3) (InMem M64 (A 6 48)), XOR (R 3) (R 9),
  RORX (R 3) (R 3) (Imm8 20), MOV (R 1) (InMem M64 (A 6 96)), XOR (R 1) (R 10),
  RORX (R 1) (R 1) (Imm8 21), MOV (R 2) (InMem M64 (A 6 144)), XOR (R 2) (R 11),
  RORX (R 2) (R 2) (Imm8 43), MOV (R 5) (InMem M64 (A 6 192)), XOR (R 5) (R 12),
  RORX (R 5) (R 5) (Imm8 50)]

/-- A list of instructions, of length 15. -/
def frodo_ride_rho1 : List instruction := [
  MOV (R 0) (InMem M64 (A 6 24)), XOR (R 0) (R 11), RORX (R 0) (R 0) (Imm8 36),
  MOV (R 3) (InMem M64 (A 6 72)), XOR (R 3) (R 12), RORX (R 3) (R 3) (Imm8 44),
  MOV (R 1) (InMem M64 (A 6 80)), XOR (R 1) (R 8), RORX (R 1) (R 1) (Imm8 61),
  MOV (R 2) (InMem M64 (A 6 128)), XOR (R 2) (R 9), RORX (R 2) (R 2) (Imm8 19),
  MOV (R 5) (InMem M64 (A 6 176)), XOR (R 5) (R 10), RORX (R 5) (R 5) (Imm8 3)]

/-- A list of instructions, of length 15. -/
def frodo_ride_rho2 : List instruction := [
  MOV (R 0) (InMem M64 (A 6 8)), XOR (R 0) (R 9), RORX (R 0) (R 0) (Imm8 63),
  MOV (R 3) (InMem M64 (A 6 56)), XOR (R 3) (R 10), RORX (R 3) (R 3) (Imm8 58),
  MOV (R 1) (InMem M64 (A 6 104)), XOR (R 1) (R 11), RORX (R 1) (R 1) (Imm8 39),
  MOV (R 2) (InMem M64 (A 6 152)), XOR (R 2) (R 12), RORX (R 2) (R 2) (Imm8 56),
  MOV (R 5) (InMem M64 (A 6 160)), XOR (R 5) (R 8), RORX (R 5) (R 5) (Imm8 46)]

/-- A list of instructions, of length 15. -/
def frodo_ride_rho3 : List instruction := [
  MOV (R 0) (InMem M64 (A 6 32)), XOR (R 0) (R 12), RORX (R 0) (R 0) (Imm8 37),
  MOV (R 3) (InMem M64 (A 6 40)), XOR (R 3) (R 8), RORX (R 3) (R 3) (Imm8 28),
  MOV (R 1) (InMem M64 (A 6 88)), XOR (R 1) (R 9), RORX (R 1) (R 1) (Imm8 54),
  MOV (R 2) (InMem M64 (A 6 136)), XOR (R 2) (R 10), RORX (R 2) (R 2) (Imm8 49),
  MOV (R 5) (InMem M64 (A 6 184)), XOR (R 5) (R 11), RORX (R 5) (R 5) (Imm8 8)]

/-- A list of instructions, of length 15. -/
def frodo_ride_rho4 : List instruction := [
  MOV (R 0) (InMem M64 (A 6 16)), XOR (R 0) (R 10), RORX (R 0) (R 0) (Imm8 2),
  MOV (R 3) (InMem M64 (A 6 64)), XOR (R 3) (R 11), RORX (R 3) (R 3) (Imm8 9),
  MOV (R 1) (InMem M64 (A 6 112)), XOR (R 1) (R 12), RORX (R 1) (R 1) (Imm8 25),
  MOV (R 2) (InMem M64 (A 6 120)), XOR (R 2) (R 8), RORX (R 2) (R 2) (Imm8 23),
  MOV (R 5) (InMem M64 (A 6 168)), XOR (R 5) (R 9), RORX (R 5) (R 5) (Imm8 62)]

/-- A list of instructions, of length 35. -/
def frodo_ride_theta : List instruction := [
  MOV (R 0) (InMem M64 (A 6 0)), MOV (R 3) (InMem M64 (A 6 8)), MOV (R 1) (InMem M64 (A 6 16)),
  MOV (R 2) (InMem M64 (A 6 24)), MOV (R 5) (InMem M64 (A 6 32)), XOR (R 0) (InMem M64 (A 6 40)),
  XOR (R 3) (InMem M64 (A 6 48)), XOR (R 1) (InMem M64 (A 6 56)), XOR (R 2) (InMem M64 (A 6 64)),
  XOR (R 5) (InMem M64 (A 6 72)), XOR (R 0) (InMem M64 (A 6 80)), XOR (R 3) (InMem M64 (A 6 88)),
  XOR (R 1) (InMem M64 (A 6 96)), XOR (R 2) (InMem M64 (A 6 104)), XOR (R 5) (InMem M64 (A 6 112)),
  XOR (R 0) (InMem M64 (A 6 120)), XOR (R 3) (InMem M64 (A 6 128)),
  XOR (R 1) (InMem M64 (A 6 136)), XOR (R 2) (InMem M64 (A 6 144)),
  XOR (R 5) (InMem M64 (A 6 152)), XOR (R 0) (InMem M64 (A 6 160)),
  XOR (R 3) (InMem M64 (A 6 168)), XOR (R 1) (InMem M64 (A 6 176)),
  XOR (R 2) (InMem M64 (A 6 184)), XOR (R 5) (InMem M64 (A 6 192)), RORX (R 8) (R 3) (Imm8 63),
  XOR (R 8) (R 5), RORX (R 9) (R 1) (Imm8 63), XOR (R 9) (R 0), RORX (R 10) (R 2) (Imm8 63),
  XOR (R 10) (R 3), RORX (R 11) (R 5) (Imm8 63), XOR (R 11) (R 1), RORX (R 12) (R 0) (Imm8 63),
  XOR (R 12) (R 2)]

/-- A list of instructions, of length 2. -/
def frodo_rows8_count : List instruction := [
  ADD (R 0) (Imm8 16), CMP (R 0) (Imm32 192)]

/-- A list of instructions, of length 4. -/
def frodo_sa2_end : List instruction := [
  ADD (R 7) (R 1), SUB (R 2) (R 1), LEA (R 6) (AX 6 1 1 0), CMP (R 7) (R 9)]

/-- A list of instructions, of length 13. -/
def frodo_sa2_head : List instruction := [
  VPBROADCASTQ (Y 8) (InMem M64 (A 6 0)), VPUNPCKLWD (Y 8) (Y 8) (Y 8),
  VPSHUFD (Y 0) (Y 8) (Imm8 0x0), VPSHUFD (Y 1) (Y 8) (Imm8 0x55), VPSHUFD (Y 2) (Y 8) (Imm8 0xaa),
  VPSHUFD (Y 3) (Y 8) (Imm8 0xff), VPBROADCASTQ (Y 8) (InMem M64 (AX 6 1 0 0)),
  VPUNPCKLWD (Y 8) (Y 8) (Y 8), VPSHUFD (Y 4) (Y 8) (Imm8 0x0), VPSHUFD (Y 5) (Y 8) (Imm8 0x55),
  VPSHUFD (Y 6) (Y 8) (Imm8 0xaa), VPSHUFD (Y 7) (Y 8) (Imm8 0xff), LEA (R 0) (AX 7 1 0 0)]

/-- A list of instructions, of length 3. -/
def frodo_sa2_start : List instruction := [
  ADD (R 1) (R 1), LEA (R 10) (AX 8 8 1 0), LEA (R 9) (AX 7 1 3 0)]

/-- A list of instructions, of length 24. -/
def frodo_sa2_step : List instruction := [
  VPMULLW (Y 11) (Y 0) (InMem M256 (A 2 0)), VPADDW (Y 8) (Y 11) (InMem M256 (A 7 0)),
  VPMULLW (Y 11) (Y 4) (InMem M256 (A 2 0)), VPADDW (Y 9) (Y 11) (InMem M256 (AX 7 1 0 0)),
  VMOVDQU (Y 10) (InMem M256 (AX 2 8 0 0)), VPMULLW (Y 11) (Y 10) (Y 1), VPADDW (Y 8) (Y 8) (Y 11),
  VPMULLW (Y 11) (Y 10) (Y 5), VPADDW (Y 9) (Y 9) (Y 11), VMOVDQU (Y 10) (InMem M256 (AX 2 8 1 0)),
  VPMULLW (Y 11) (Y 10) (Y 2), VPADDW (Y 8) (Y 8) (Y 11), VPMULLW (Y 11) (Y 10) (Y 6),
  VPADDW (Y 9) (Y 9) (Y 11), VMOVDQU (Y 10) (InMem M256 (AX 2 10 0 0)),
  VPMULLW (Y 11) (Y 10) (Y 3), VPADDW (Y 8) (Y 8) (Y 11), VPMULLW (Y 11) (Y 10) (Y 7),
  VPADDW (Y 9) (Y 9) (Y 11), VMOVDQU (InMem M256 (A 7 0)) (Y 8),
  VMOVDQU (InMem M256 (AX 7 1 0 0)) (Y 9), ADD (R 7) (Imm8 32), ADD (R 2) (Imm8 32),
  CMP (R 7) (R 0)]

/-- A list of instructions, of length 12. -/
def frodo_vaes_head : List instruction := [
  VBROADCASTI128 (Y 8) (InMem M128 (A 0 48)), VBROADCASTI128 (Y 9) (InMem M128 (A 0 64)),
  VBROADCASTI128 (Y 10) (InMem M128 (A 0 80)), VBROADCASTI128 (Y 11) (InMem M128 (A 0 96)),
  VBROADCASTI128 (Y 12) (InMem M128 (A 0 112)), VBROADCASTI128 (Y 13) (InMem M128 (A 0 128)),
  VBROADCASTI128 (Y 14) (InMem M128 (A 0 144)), VBROADCASTI128 (Y 15) (InMem M128 (A 0 160)),
  VBROADCASTI128 (Y 4) (InMem M128 (AX 14 8 0 30720)),
  VBROADCASTI128 (Y 5) (InMem M128 (AX 14 8 0 30736)),
  VBROADCASTI128 (Y 6) (InMem M128 (AX 14 8 0 30752)),
  VBROADCASTI128 (Y 7) (InMem M128 (AX 14 8 0 30768))]

/-- A list of instructions, of length 10. -/
def frodo_vaes_shape : List instruction := [
  MOV (R 5) (R 9), SUB (R 5) (Imm8 1), SHR (R 5) (Imm8 5), MOV (E 10) (Imm32 13108),
  IMUL (R 5) (R 10), SHR (R 5) (Imm8 16), XOR (E 10) (E 10), MOV (R 11) (R 9), SHL (R 11) (Imm8 3),
  MOV (E 12) (Imm32 64)]

/-- A list of instructions, of length 41. -/
def frodo_vaes_step : List instruction := [
  VMOVDQU (Y 3) (InMem M256 (AX 14 7 0 27904)), VPXOR (Y 0) (Y 3) (Y 4), VPXOR (Y 1) (Y 3) (Y 5),
  VPXOR (Y 2) (Y 3) (Y 6), VPXOR (Y 3) (Y 3) (Y 7), VAESENC (Y 0) (Y 0) (Y 8),
  VAESENC (Y 1) (Y 1) (Y 8), VAESENC (Y 2) (Y 2) (Y 8), VAESENC (Y 3) (Y 3) (Y 8),
  VAESENC (Y 0) (Y 0) (Y 9), VAESENC (Y 1) (Y 1) (Y 9), VAESENC (Y 2) (Y 2) (Y 9),
  VAESENC (Y 3) (Y 3) (Y 9), VAESENC (Y 0) (Y 0) (Y 10), VAESENC (Y 1) (Y 1) (Y 10),
  VAESENC (Y 2) (Y 2) (Y 10), VAESENC (Y 3) (Y 3) (Y 10), VAESENC (Y 0) (Y 0) (Y 11),
  VAESENC (Y 1) (Y 1) (Y 11), VAESENC (Y 2) (Y 2) (Y 11), VAESENC (Y 3) (Y 3) (Y 11),
  VAESENC (Y 0) (Y 0) (Y 12), VAESENC (Y 1) (Y 1) (Y 12), VAESENC (Y 2) (Y 2) (Y 12),
  VAESENC (Y 3) (Y 3) (Y 12), VAESENC (Y 0) (Y 0) (Y 13), VAESENC (Y 1) (Y 1) (Y 13),
  VAESENC (Y 2) (Y 2) (Y 13), VAESENC (Y 3) (Y 3) (Y 13), VAESENC (Y 0) (Y 0) (Y 14),
  VAESENC (Y 1) (Y 1) (Y 14), VAESENC (Y 2) (Y 2) (Y 14), VAESENC (Y 3) (Y 3) (Y 14),
  VAESENCLAST (Y 0) (Y 0) (Y 15), VAESENCLAST (Y 1) (Y 1) (Y 15), VAESENCLAST (Y 2) (Y 2) (Y 15),
  VAESENCLAST (Y 3) (Y 3) (Y 15), VMOVDQU (InMem M256 (AX 14 7 0 6400)) (Y 0),
  VMOVDQU (InMem M256 (AX 14 7 0 9088)) (Y 1), VMOVDQU (InMem M256 (AX 14 7 0 11776)) (Y 2),
  VMOVDQU (InMem M256 (AX 14 7 0 14464)) (Y 3)]

/-- A list of instructions, of length 5. -/
def frodo_vex_as_call : List instruction := [
  ADD (R 7) (R 8), MOV (E 9) (Imm32 4), LEA (R 2) (A 14 6400), SHR (R 1) (Imm8 1),
  MOV (E 8) (Imm32 2688)]

/-- A list of instructions, of length 2. -/
def frodo_vex_init : List instruction := [
  LEA (R 0) (AX 7 9 3 0), VPXOR (X 0) (X 0) (X 0)]

/-- A list of instructions, of length 5. -/
def frodo_vex_sa_call : List instruction := [
  SHR (R 8) (Imm8 3), ADD (R 6) (R 8), LEA (R 2) (A 14 6400), SHR (R 1) (Imm8 1),
  MOV (E 8) (Imm32 2688)]

/-- A list of instructions, of length 3. -/
def frodo_vex_zero : List instruction := [
  VMOVDQU (InMem M256 (A 7 0)) (Y 0), ADD (R 7) (Imm8 32), CMP (R 7) (R 0)]

/-- A list of instructions, of length 16. -/
def frodo_wino_negated : List instruction := [
  VPSUBW (Z 0) (Z 8) (Z 0), VMOVDQU64 (InMem M512 (A 14 5760)) (Z 0), VPSUBW (Z 1) (Z 8) (Z 1),
  VMOVDQU64 (InMem M512 (A 14 5824)) (Z 1), VPSUBW (Z 2) (Z 8) (Z 2),
  VMOVDQU64 (InMem M512 (A 14 5888)) (Z 2), VPSUBW (Z 3) (Z 8) (Z 3),
  VMOVDQU64 (InMem M512 (A 14 5952)) (Z 3), VPSUBW (Z 4) (Z 8) (Z 4),
  VMOVDQU64 (InMem M512 (A 14 6016)) (Z 4), VPSUBW (Z 5) (Z 8) (Z 5),
  VMOVDQU64 (InMem M512 (A 14 6080)) (Z 5), VPSUBW (Z 6) (Z 8) (Z 6),
  VMOVDQU64 (InMem M512 (A 14 6144)) (Z 6), VPSUBW (Z 7) (Z 8) (Z 7),
  VMOVDQU64 (InMem M512 (A 14 6208)) (Z 7)]

/-- A list of instructions, of length 10. -/
def frodo_wino_start : List instruction := [
  VPXOR (X 0) (X 0) (X 0), VPXOR (X 1) (X 1) (X 1), VPXOR (X 2) (X 2) (X 2),
  VPXOR (X 3) (X 3) (X 3), VPXOR (X 4) (X 4) (X 4), VPXOR (X 5) (X 5) (X 5),
  VPXOR (X 6) (X 6) (X 6), VPXOR (X 7) (X 7) (X 7), VPXOR (X 8) (X 8) (X 8), XOR (E 7) (E 7)]

/-- A list of instructions, of length 27. -/
def frodo_zmm_copy : List instruction := [
  LEA (R 0) (AX 6 7 0 0), VMOVDQU (Y 0) (InMem M256 (A 0 0)),
  VMOVDQU (InMem M256 (AX 14 7 0 6400)) (Y 0), ADD (R 0) (R 9), VMOVDQU (Y 0) (InMem M256 (A 0 0)),
  VMOVDQU (InMem M256 (AX 14 7 0 9088)) (Y 0), ADD (R 0) (R 9), VMOVDQU (Y 0) (InMem M256 (A 0 0)),
  VMOVDQU (InMem M256 (AX 14 7 0 11776)) (Y 0), ADD (R 0) (R 9),
  VMOVDQU (Y 0) (InMem M256 (A 0 0)), VMOVDQU (InMem M256 (AX 14 7 0 14464)) (Y 0),
  ADD (R 0) (R 9), VMOVDQU (Y 0) (InMem M256 (A 0 0)),
  VMOVDQU (InMem M256 (AX 14 7 0 17152)) (Y 0), ADD (R 0) (R 9),
  VMOVDQU (Y 0) (InMem M256 (A 0 0)), VMOVDQU (InMem M256 (AX 14 7 0 19840)) (Y 0),
  ADD (R 0) (R 9), VMOVDQU (Y 0) (InMem M256 (A 0 0)),
  VMOVDQU (InMem M256 (AX 14 7 0 22528)) (Y 0), ADD (R 0) (R 9),
  VMOVDQU (Y 0) (InMem M256 (A 0 0)), VMOVDQU (InMem M256 (AX 14 7 0 25216)) (Y 0),
  ADD (R 0) (R 9), ADD (R 7) (Imm8 32), CMP (R 7) (R 9)]

/-- A list of instructions, of length 1. -/
def frodo_zmm_copy_start : List instruction := [
  XOR (E 7) (E 7)]

end FrodoAsm.X86
