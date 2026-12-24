import Gen.X86.Sha3KeccakF1600X2Avx2
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `sha3_keccak_f1600_x2_avx2`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- A list of instructions, of length 4. -/
def frodo_x2_enter : List instruction := [
  SUB (R 4) (Imm32 832), LEA (R 10) (A 4 31), SHR (R 10) (Imm8 5), SHL (R 10) (Imm8 5)]

/-- A list of instructions, of length 71. -/
def frodo_x2_load : List instruction := [
  VMOVDQU (X 5) (InMem M128 (A 7 0)), VMOVDQU (X 6) (InMem M128 (A 7 200)),
  VPUNPCKLQDQ (Y 0) (Y 5) (Y 6), VMOVDQU (InMem M128 (A 10 640)) (X 0),
  VPUNPCKHQDQ (Y 1) (Y 5) (Y 6), VMOVDQU (InMem M128 (A 10 656)) (X 1),
  VMOVDQU (X 5) (InMem M128 (A 7 40)), VINSERTI128 (Y 5) (Y 5) (InMem M128 (A 7 80)) (Imm8 1),
  VMOVDQU (X 6) (InMem M128 (A 7 240)), VINSERTI128 (Y 6) (Y 6) (InMem M128 (A 7 280)) (Imm8 1),
  VPUNPCKLQDQ (Y 7) (Y 5) (Y 6), VMOVDQU (InMem M256 (A 10 0)) (Y 7), VPXOR (Y 0) (Y 0) (Y 7),
  VPUNPCKHQDQ (Y 7) (Y 5) (Y 6), VMOVDQU (InMem M256 (A 10 32)) (Y 7), VPXOR (Y 1) (Y 1) (Y 7),
  VMOVDQU (X 5) (InMem M128 (A 7 120)), VINSERTI128 (Y 5) (Y 5) (InMem M128 (A 7 160)) (Imm8 1),
  VMOVDQU (X 6) (InMem M128 (A 7 320)), VINSERTI128 (Y 6) (Y 6) (InMem M128 (A 7 360)) (Imm8 1),
  VPUNPCKLQDQ (Y 7) (Y 5) (Y 6), VMOVDQU (InMem M256 (A 10 160)) (Y 7), VPXOR (Y 0) (Y 0) (Y 7),
  VPUNPCKHQDQ (Y 7) (Y 5) (Y 6), VMOVDQU (InMem M256 (A 10 192)) (Y 7), VPXOR (Y 1) (Y 1) (Y 7),
  VMOVDQU (X 5) (InMem M128 (A 7 16)), VMOVDQU (X 6) (InMem M128 (A 7 216)),
  VPUNPCKLQDQ (Y 2) (Y 5) (Y 6), VMOVDQU (InMem M128 (A 10 672)) (X 2),
  VPUNPCKHQDQ (Y 3) (Y 5) (Y 6), VMOVDQU (InMem M128 (A 10 688)) (X 3),
  VMOVDQU (X 5) (InMem M128 (A 7 56)), VINSERTI128 (Y 5) (Y 5) (InMem M128 (A 7 96)) (Imm8 1),
  VMOVDQU (X 6) (InMem M128 (A 7 256)), VINSERTI128 (Y 6) (Y 6) (InMem M128 (A 7 296)) (Imm8 1),
  VPUNPCKLQDQ (Y 7) (Y 5) (Y 6), VMOVDQU (InMem M256 (A 10 64)) (Y 7), VPXOR (Y 2) (Y 2) (Y 7),
  VPUNPCKHQDQ (Y 7) (Y 5) (Y 6), VMOVDQU (InMem M256 (A 10 96)) (Y 7), VPXOR (Y 3) (Y 3) (Y 7),
  VMOVDQU (X 5) (InMem M128 (A 7 136)), VINSERTI128 (Y 5) (Y 5) (InMem M128 (A 7 176)) (Imm8 1),
  VMOVDQU (X 6) (InMem M128 (A 7 336)), VINSERTI128 (Y 6) (Y 6) (InMem M128 (A 7 376)) (Imm8 1),
  VPUNPCKLQDQ (Y 7) (Y 5) (Y 6), VMOVDQU (InMem M256 (A 10 224)) (Y 7), VPXOR (Y 2) (Y 2) (Y 7),
  VPUNPCKHQDQ (Y 7) (Y 5) (Y 6), VMOVDQU (InMem M256 (A 10 256)) (Y 7), VPXOR (Y 3) (Y 3) (Y 7),
  VMOVDQU (X 5) (InMem M128 (A 7 24)), VMOVDQU (X 6) (InMem M128 (A 7 224)),
  VPUNPCKHQDQ (Y 4) (Y 5) (Y 6), VMOVDQU (InMem M128 (A 10 704)) (X 4),
  VMOVDQU (X 5) (InMem M128 (A 7 64)), VINSERTI128 (Y 5) (Y 5) (InMem M128 (A 7 104)) (Imm8 1),
  VMOVDQU (X 6) (InMem M128 (A 7 264)), VINSERTI128 (Y 6) (Y 6) (InMem M128 (A 7 304)) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (Y 6), VMOVDQU (InMem M256 (A 10 128)) (Y 7), VPXOR (Y 4) (Y 4) (Y 7),
  VMOVDQU (X 5) (InMem M128 (A 7 144)), VINSERTI128 (Y 5) (Y 5) (InMem M128 (A 7 184)) (Imm8 1),
  VMOVDQU (X 6) (InMem M128 (A 7 344)), VINSERTI128 (Y 6) (Y 6) (InMem M128 (A 7 384)) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (Y 6), VMOVDQU (InMem M256 (A 10 288)) (Y 7), VPXOR (Y 4) (Y 4) (Y 7),
  XOR (E 0) (E 0)]

/-- A list of instructions, of length 169. -/
def frodo_x2_even : List instruction := [
  VPERM2I128 (Y 12) (Y 2) (Y 0) (Imm8 0x21), VPBLENDD (Y 7) (Y 2) (Y 0) (Imm8 0xf0),
  VPERM2I128 (Y 13) (Y 3) (Y 1) (Imm8 0x21), VPERM2I128 (Y 14) (Y 4) (Y 2) (Imm8 0x21),
  VPBLENDD (Y 5) (Y 0) (Y 3) (Imm8 0xf0), VPERM2I128 (Y 11) (Y 1) (Y 4) (Imm8 0x21),
  VPBLENDD (Y 8) (Y 3) (Y 1) (Imm8 0xf0), VPBLENDD (Y 9) (Y 4) (Y 2) (Imm8 0xf0),
  VPXOR (Y 12) (Y 12) (Y 7), VPBLENDD (Y 6) (Y 1) (Y 4) (Imm8 0xf0),
  VPERM2I128 (Y 10) (Y 0) (Y 3) (Imm8 0x21), VPXOR (Y 14) (Y 14) (Y 9), VPXOR (Y 13) (Y 13) (Y 8),
  VPXOR (Y 11) (Y 11) (Y 6), VPSRLQ (Y 1) (Y 12) (Imm8 63), VPSRLQ (Y 0) (Y 11) (Imm8 63),
  VPSRLQ (Y 3) (Y 14) (Imm8 63), VPSLLQ (Y 6) (Y 12) (Imm8 1), VPXOR (Y 10) (Y 10) (Y 5),
  VPXOR (Y 0) (Y 14) (Y 0), VPSLLQ (Y 5) (Y 11) (Imm8 1), VPSLLQ (Y 7) (Y 13) (Imm8 1),
  VPSRLQ (Y 2) (Y 13) (Imm8 63), VPSRLQ (Y 4) (Y 10) (Imm8 63), VPXOR (Y 2) (Y 11) (Y 2),
  VPSLLQ (Y 9) (Y 10) (Imm8 1), VMOVDQU (X 11) (InMem M128 (A 10 128)), VPXOR (Y 7) (Y 7) (Y 2),
  VPXOR (Y 5) (Y 5) (Y 0), VPSLLQ (Y 8) (Y 14) (Imm8 1), VPXOR (Y 3) (Y 12) (Y 3),
  VPXOR (Y 1) (Y 10) (Y 1), VINSERTI128 (Y 11) (Y 11) (InMem M128 (A 10 64)) (Imm8 1),
  VPXOR (Y 4) (Y 13) (Y 4), VPXOR (Y 8) (Y 8) (Y 3), VPXOR (Y 9) (Y 9) (Y 4),
  VMOVDQU (X 10) (InMem M128 (A 10 688)), VPXOR (Y 11) (Y 11) (Y 9),
  VINSERTI128 (Y 10) (Y 10) (InMem M128 (A 10 656)) (Imm8 1), VPXOR (Y 10) (Y 10) (Y 8),
  VMOVDQU (X 13) (InMem M128 (A 10 192)),
  VINSERTI128 (Y 13) (Y 13) (InMem M128 (A 10 288)) (Imm8 1), VPXOR (Y 6) (Y 6) (Y 1),
  VPSLLVQ (Y 1) (Y 11) (InMem M256 (A 2 64)), VPSRLVQ (Y 11) (Y 11) (InMem M256 (A 2 96)),
  VPSLLVQ (Y 0) (Y 10) (InMem M256 (A 2 0)), VMOVDQU (X 14) (InMem M128 (A 10 240)),
  VPSRLVQ (Y 10) (Y 10) (InMem M256 (A 2 32)), VMOVDQU (X 12) (InMem M128 (A 10 16)),
  VINSERTI128 (Y 12) (Y 12) (InMem M128 (A 10 112)) (Imm8 1),
  VINSERTI128 (Y 14) (Y 14) (InMem M128 (A 10 176)) (Imm8 1), VPXOR (Y 13) (Y 13) (Y 6),
  VPXOR (Y 12) (Y 12) (Y 5), VPSLLVQ (Y 2) (Y 12) (InMem M256 (A 2 128)),
  VPSRLVQ (Y 12) (Y 12) (InMem M256 (A 2 160)), VPOR (Y 11) (Y 11) (Y 1),
  VPXOR (Y 14) (Y 14) (Y 7), VPOR (Y 12) (Y 12) (Y 2), VPSLLVQ (Y 3) (Y 13) (InMem M256 (A 2 192)),
  VPSRLVQ (Y 13) (Y 13) (InMem M256 (A 2 224)), VPSLLVQ (Y 4) (Y 14) (InMem M256 (A 2 256)),
  VPSRLVQ (Y 14) (Y 14) (InMem M256 (A 2 288)), VPOR (Y 14) (Y 14) (Y 4), VPOR (Y 13) (Y 13) (Y 3),
  VPOR (Y 10) (Y 10) (Y 0), VPANDN (Y 4) (Y 10) (Y 11), VPANDN (Y 1) (Y 12) (Y 13),
  VPANDN (Y 3) (Y 14) (Y 10), VPANDN (Y 0) (Y 11) (Y 12), VPXOR (Y 1) (Y 11) (Y 1),
  VPXOR (Y 0) (Y 10) (Y 0), VMOVDQU (X 11) (InMem M128 (A 10 0)),
  VMOVDQU (InMem M256 (A 10 352)) (Y 1), VMOVDQU (X 10) (InMem M128 (A 10 704)),
  VINSERTI128 (Y 11) (Y 11) (InMem M128 (A 10 96)) (Imm8 1), VPXOR (Y 3) (Y 13) (Y 3),
  VINSERTI128 (Y 10) (Y 10) (InMem M128 (A 10 672)) (Imm8 1), VPANDN (Y 2) (Y 13) (Y 14),
  VPXOR (Y 10) (Y 10) (Y 9), VMOVDQU (InMem M256 (A 10 320)) (Y 0), VPXOR (Y 11) (Y 11) (Y 5),
  VPXOR (Y 2) (Y 12) (Y 2), VMOVDQU (X 12) (InMem M128 (A 10 48)),
  VMOVDQU (X 13) (InMem M128 (A 10 224)),
  VINSERTI128 (Y 13) (Y 13) (InMem M128 (A 10 160)) (Imm8 1),
  VPSLLVQ (Y 15) (Y 10) (InMem M256 (A 2 320)),
  VINSERTI128 (Y 12) (Y 12) (InMem M128 (A 10 144)) (Imm8 1),
  VPSRLVQ (Y 10) (Y 10) (InMem M256 (A 2 352)), VPXOR (Y 12) (Y 12) (Y 6),
  VPOR (Y 10) (Y 10) (Y 15), VPSLLVQ (Y 15) (Y 11) (InMem M256 (A 2 384)),
  VPXOR (Y 13) (Y 13) (Y 7), VPSRLVQ (Y 11) (Y 11) (InMem M256 (A 2 416)),
  VMOVDQU (InMem M256 (A 10 384)) (Y 2), VPXOR (Y 4) (Y 14) (Y 4), VPOR (Y 11) (Y 11) (Y 15),
  VMOVDQU (X 14) (InMem M128 (A 10 272)),
  VINSERTI128 (Y 14) (Y 14) (InMem M128 (A 10 208)) (Imm8 1),
  VPSLLVQ (Y 15) (Y 12) (InMem M256 (A 2 448)), VPSRLVQ (Y 12) (Y 12) (InMem M256 (A 2 480)),
  VPOR (Y 12) (Y 12) (Y 15), VPXOR (Y 14) (Y 14) (Y 8),
  VPSLLVQ (Y 15) (Y 13) (InMem M256 (A 2 512)), VPSRLVQ (Y 13) (Y 13) (InMem M256 (A 2 544)),
  VPOR (Y 13) (Y 13) (Y 15), VPSLLVQ (Y 15) (Y 14) (InMem M256 (A 2 576)),
  VPSRLVQ (Y 14) (Y 14) (InMem M256 (A 2 608)), VMOVDQU (InMem M256 (A 10 416)) (Y 3),
  VPOR (Y 14) (Y 14) (Y 15), VPANDN (Y 15) (Y 11) (Y 12), VPXOR (Y 15) (Y 15) (Y 10),
  VMOVDQU (InMem M256 (A 10 480)) (Y 15), VPXOR (Y 0) (Y 15) (Y 0), VPANDN (Y 15) (Y 12) (Y 13),
  VPXOR (Y 15) (Y 15) (Y 11), VMOVDQU (InMem M256 (A 10 512)) (Y 15), VPXOR (Y 1) (Y 15) (Y 1),
  VPANDN (Y 15) (Y 13) (Y 14), VMOVDQU (InMem M256 (A 10 448)) (Y 4), VPXOR (Y 15) (Y 15) (Y 12),
  VMOVDQU (InMem M256 (A 10 544)) (Y 15), VPXOR (Y 2) (Y 15) (Y 2), VPANDN (Y 15) (Y 14) (Y 10),
  VPXOR (X 12) (X 7) (InMem M128 (A 10 80)), VPXOR (Y 15) (Y 15) (Y 13), VPXOR (Y 3) (Y 15) (Y 3),
  VPXOR (X 13) (X 8) (InMem M128 (A 10 256)), VMOVDQU (InMem M256 (A 10 576)) (Y 15),
  VPANDN (Y 15) (Y 10) (Y 11), VPXOR (X 11) (X 6) (InMem M128 (A 10 32)),
  VPSLLQ (Y 7) (Y 12) (Imm8 43), VPSLLQ (Y 6) (Y 11) (Imm8 44), VPSRLQ (Y 11) (Y 11) (Imm8 20),
  VPSRLQ (Y 12) (Y 12) (Imm8 21), VPSLLQ (Y 8) (Y 13) (Imm8 21), VPXOR (Y 15) (Y 15) (Y 14),
  VPXOR (X 14) (X 9) (InMem M128 (A 10 304)), VPSRLQ (Y 13) (Y 13) (Imm8 43),
  VPXOR (X 10) (X 5) (InMem M128 (A 10 640)), VPOR (Y 12) (Y 12) (Y 7),
  VMOVDQU (InMem M256 (A 10 608)) (Y 15), VPSLLQ (Y 9) (Y 14) (Imm8 14), VPOR (Y 11) (Y 11) (Y 6),
  VPSRLQ (Y 14) (Y 14) (Imm8 50), VPOR (Y 14) (Y 14) (Y 9), VPXOR (Y 4) (Y 15) (Y 4),
  VPBROADCASTQ (Y 15) (InMem M64 (AX 6 0 0 0)), VPOR (Y 13) (Y 13) (Y 8),
  VPANDN (Y 5) (Y 11) (Y 12), VPANDN (Y 6) (Y 12) (Y 13), VPXOR (X 5) (X 10) (X 5),
  VPXOR (X 6) (X 11) (X 6), VPANDN (Y 8) (Y 14) (Y 10), VPXOR (X 5) (X 15) (X 5),
  VMOVDQU (InMem M128 (A 10 736)) (X 6), VPXOR (X 8) (X 8) (X 13), VPANDN (Y 9) (Y 10) (Y 11),
  VPXOR (Y 1) (Y 1) (Y 6), VMOVDQU (InMem M128 (A 10 768)) (X 8), VPANDN (Y 7) (Y 13) (Y 14),
  VMOVDQU (InMem M128 (A 10 720)) (X 5), VPXOR (X 7) (X 12) (X 7), VPXOR (Y 3) (Y 8) (Y 3),
  VPXOR (Y 2) (Y 2) (Y 7), VPXOR (X 9) (X 9) (X 14), VMOVDQU (InMem M128 (A 10 752)) (X 7),
  VMOVDQU (InMem M128 (A 10 784)) (X 9), VPXOR (Y 4) (Y 9) (Y 4), VPXOR (Y 0) (Y 0) (Y 5)]

/-- A list of instructions, of length 169. -/
def frodo_x2_odd : List instruction := [
  VPERM2I128 (Y 12) (Y 2) (Y 0) (Imm8 0x21), VPBLENDD (Y 7) (Y 2) (Y 0) (Imm8 0xf0),
  VPERM2I128 (Y 13) (Y 3) (Y 1) (Imm8 0x21), VPERM2I128 (Y 14) (Y 4) (Y 2) (Imm8 0x21),
  VPBLENDD (Y 5) (Y 0) (Y 3) (Imm8 0xf0), VPERM2I128 (Y 11) (Y 1) (Y 4) (Imm8 0x21),
  VPBLENDD (Y 8) (Y 3) (Y 1) (Imm8 0xf0), VPBLENDD (Y 9) (Y 4) (Y 2) (Imm8 0xf0),
  VPXOR (Y 12) (Y 12) (Y 7), VPBLENDD (Y 6) (Y 1) (Y 4) (Imm8 0xf0),
  VPERM2I128 (Y 10) (Y 0) (Y 3) (Imm8 0x21), VPXOR (Y 14) (Y 14) (Y 9), VPXOR (Y 13) (Y 13) (Y 8),
  VPXOR (Y 11) (Y 11) (Y 6), VPSRLQ (Y 1) (Y 12) (Imm8 63), VPSRLQ (Y 0) (Y 11) (Imm8 63),
  VPSRLQ (Y 3) (Y 14) (Imm8 63), VPSLLQ (Y 6) (Y 12) (Imm8 1), VPXOR (Y 10) (Y 10) (Y 5),
  VPXOR (Y 0) (Y 14) (Y 0), VPSLLQ (Y 5) (Y 11) (Imm8 1), VPSLLQ (Y 7) (Y 13) (Imm8 1),
  VPSRLQ (Y 2) (Y 13) (Imm8 63), VPSRLQ (Y 4) (Y 10) (Imm8 63), VPXOR (Y 2) (Y 11) (Y 2),
  VPSLLQ (Y 9) (Y 10) (Imm8 1), VMOVDQU (X 11) (InMem M128 (A 10 448)), VPXOR (Y 7) (Y 7) (Y 2),
  VPXOR (Y 5) (Y 5) (Y 0), VPSLLQ (Y 8) (Y 14) (Imm8 1), VPXOR (Y 3) (Y 12) (Y 3),
  VPXOR (Y 1) (Y 10) (Y 1), VINSERTI128 (Y 11) (Y 11) (InMem M128 (A 10 384)) (Imm8 1),
  VPXOR (Y 4) (Y 13) (Y 4), VPXOR (Y 8) (Y 8) (Y 3), VPXOR (Y 9) (Y 9) (Y 4),
  VMOVDQU (X 10) (InMem M128 (A 10 768)), VPXOR (Y 11) (Y 11) (Y 9),
  VINSERTI128 (Y 10) (Y 10) (InMem M128 (A 10 736)) (Imm8 1), VPXOR (Y 10) (Y 10) (Y 8),
  VMOVDQU (X 13) (InMem M128 (A 10 512)),
  VINSERTI128 (Y 13) (Y 13) (InMem M128 (A 10 608)) (Imm8 1), VPXOR (Y 6) (Y 6) (Y 1),
  VPSLLVQ (Y 1) (Y 11) (InMem M256 (A 2 64)), VPSRLVQ (Y 11) (Y 11) (InMem M256 (A 2 96)),
  VPSLLVQ (Y 0) (Y 10) (InMem M256 (A 2 0)), VMOVDQU (X 14) (InMem M128 (A 10 560)),
  VPSRLVQ (Y 10) (Y 10) (InMem M256 (A 2 32)), VMOVDQU (X 12) (InMem M128 (A 10 336)),
  VINSERTI128 (Y 12) (Y 12) (InMem M128 (A 10 432)) (Imm8 1),
  VINSERTI128 (Y 14) (Y 14) (InMem M128 (A 10 496)) (Imm8 1), VPXOR (Y 13) (Y 13) (Y 6),
  VPXOR (Y 12) (Y 12) (Y 5), VPSLLVQ (Y 2) (Y 12) (InMem M256 (A 2 128)),
  VPSRLVQ (Y 12) (Y 12) (InMem M256 (A 2 160)), VPOR (Y 11) (Y 11) (Y 1),
  VPXOR (Y 14) (Y 14) (Y 7), VPOR (Y 12) (Y 12) (Y 2), VPSLLVQ (Y 3) (Y 13) (InMem M256 (A 2 192)),
  VPSRLVQ (Y 13) (Y 13) (InMem M256 (A 2 224)), VPSLLVQ (Y 4) (Y 14) (InMem M256 (A 2 256)),
  VPSRLVQ (Y 14) (Y 14) (InMem M256 (A 2 288)), VPOR (Y 14) (Y 14) (Y 4), VPOR (Y 13) (Y 13) (Y 3),
  VPOR (Y 10) (Y 10) (Y 0), VPANDN (Y 4) (Y 10) (Y 11), VPANDN (Y 1) (Y 12) (Y 13),
  VPANDN (Y 3) (Y 14) (Y 10), VPANDN (Y 0) (Y 11) (Y 12), VPXOR (Y 1) (Y 11) (Y 1),
  VPXOR (Y 0) (Y 10) (Y 0), VMOVDQU (X 11) (InMem M128 (A 10 320)),
  VMOVDQU (InMem M256 (A 10 32)) (Y 1), VMOVDQU (X 10) (InMem M128 (A 10 784)),
  VINSERTI128 (Y 11) (Y 11) (InMem M128 (A 10 416)) (Imm8 1), VPXOR (Y 3) (Y 13) (Y 3),
  VINSERTI128 (Y 10) (Y 10) (InMem M128 (A 10 752)) (Imm8 1), VPANDN (Y 2) (Y 13) (Y 14),
  VPXOR (Y 10) (Y 10) (Y 9), VMOVDQU (InMem M256 (A 10 0)) (Y 0), VPXOR (Y 11) (Y 11) (Y 5),
  VPXOR (Y 2) (Y 12) (Y 2), VMOVDQU (X 12) (InMem M128 (A 10 368)),
  VMOVDQU (X 13) (InMem M128 (A 10 544)),
  VINSERTI128 (Y 13) (Y 13) (InMem M128 (A 10 480)) (Imm8 1),
  VPSLLVQ (Y 15) (Y 10) (InMem M256 (A 2 320)),
  VINSERTI128 (Y 12) (Y 12) (InMem M128 (A 10 464)) (Imm8 1),
  VPSRLVQ (Y 10) (Y 10) (InMem M256 (A 2 352)), VPXOR (Y 12) (Y 12) (Y 6),
  VPOR (Y 10) (Y 10) (Y 15), VPSLLVQ (Y 15) (Y 11) (InMem M256 (A 2 384)),
  VPXOR (Y 13) (Y 13) (Y 7), VPSRLVQ (Y 11) (Y 11) (InMem M256 (A 2 416)),
  VMOVDQU (InMem M256 (A 10 64)) (Y 2), VPXOR (Y 4) (Y 14) (Y 4), VPOR (Y 11) (Y 11) (Y 15),
  VMOVDQU (X 14) (InMem M128 (A 10 592)),
  VINSERTI128 (Y 14) (Y 14) (InMem M128 (A 10 528)) (Imm8 1),
  VPSLLVQ (Y 15) (Y 12) (InMem M256 (A 2 448)), VPSRLVQ (Y 12) (Y 12) (InMem M256 (A 2 480)),
  VPOR (Y 12) (Y 12) (Y 15), VPXOR (Y 14) (Y 14) (Y 8),
  VPSLLVQ (Y 15) (Y 13) (InMem M256 (A 2 512)), VPSRLVQ (Y 13) (Y 13) (InMem M256 (A 2 544)),
  VPOR (Y 13) (Y 13) (Y 15), VPSLLVQ (Y 15) (Y 14) (InMem M256 (A 2 576)),
  VPSRLVQ (Y 14) (Y 14) (InMem M256 (A 2 608)), VMOVDQU (InMem M256 (A 10 96)) (Y 3),
  VPOR (Y 14) (Y 14) (Y 15), VPANDN (Y 15) (Y 11) (Y 12), VPXOR (Y 15) (Y 15) (Y 10),
  VMOVDQU (InMem M256 (A 10 160)) (Y 15), VPXOR (Y 0) (Y 15) (Y 0), VPANDN (Y 15) (Y 12) (Y 13),
  VPXOR (Y 15) (Y 15) (Y 11), VMOVDQU (InMem M256 (A 10 192)) (Y 15), VPXOR (Y 1) (Y 15) (Y 1),
  VPANDN (Y 15) (Y 13) (Y 14), VMOVDQU (InMem M256 (A 10 128)) (Y 4), VPXOR (Y 15) (Y 15) (Y 12),
  VMOVDQU (InMem M256 (A 10 224)) (Y 15), VPXOR (Y 2) (Y 15) (Y 2), VPANDN (Y 15) (Y 14) (Y 10),
  VPXOR (X 12) (X 7) (InMem M128 (A 10 400)), VPXOR (Y 15) (Y 15) (Y 13), VPXOR (Y 3) (Y 15) (Y 3),
  VPXOR (X 13) (X 8) (InMem M128 (A 10 576)), VMOVDQU (InMem M256 (A 10 256)) (Y 15),
  VPANDN (Y 15) (Y 10) (Y 11), VPXOR (X 11) (X 6) (InMem M128 (A 10 352)),
  VPSLLQ (Y 7) (Y 12) (Imm8 43), VPSLLQ (Y 6) (Y 11) (Imm8 44), VPSRLQ (Y 11) (Y 11) (Imm8 20),
  VPSRLQ (Y 12) (Y 12) (Imm8 21), VPSLLQ (Y 8) (Y 13) (Imm8 21), VPXOR (Y 15) (Y 15) (Y 14),
  VPXOR (X 14) (X 9) (InMem M128 (A 10 624)), VPSRLQ (Y 13) (Y 13) (Imm8 43),
  VPXOR (X 10) (X 5) (InMem M128 (A 10 720)), VPOR (Y 12) (Y 12) (Y 7),
  VMOVDQU (InMem M256 (A 10 288)) (Y 15), VPSLLQ (Y 9) (Y 14) (Imm8 14), VPOR (Y 11) (Y 11) (Y 6),
  VPSRLQ (Y 14) (Y 14) (Imm8 50), VPOR (Y 14) (Y 14) (Y 9), VPXOR (Y 4) (Y 15) (Y 4),
  VPBROADCASTQ (Y 15) (InMem M64 (AX 6 0 0 8)), VPOR (Y 13) (Y 13) (Y 8),
  VPANDN (Y 5) (Y 11) (Y 12), VPANDN (Y 6) (Y 12) (Y 13), VPXOR (X 5) (X 10) (X 5),
  VPXOR (X 6) (X 11) (X 6), VPANDN (Y 8) (Y 14) (Y 10), VPXOR (X 5) (X 15) (X 5),
  VMOVDQU (InMem M128 (A 10 656)) (X 6), VPXOR (X 8) (X 8) (X 13), VPANDN (Y 9) (Y 10) (Y 11),
  VPXOR (Y 1) (Y 1) (Y 6), VMOVDQU (InMem M128 (A 10 688)) (X 8), VPANDN (Y 7) (Y 13) (Y 14),
  VMOVDQU (InMem M128 (A 10 640)) (X 5), VPXOR (X 7) (X 12) (X 7), VPXOR (Y 3) (Y 8) (Y 3),
  VPXOR (Y 2) (Y 2) (Y 7), VPXOR (X 9) (X 9) (X 14), VMOVDQU (InMem M128 (A 10 672)) (X 7),
  VMOVDQU (InMem M128 (A 10 704)) (X 9), VPXOR (Y 4) (Y 9) (Y 4), VPXOR (Y 0) (Y 0) (Y 5)]

/-- A list of instructions, of length 66. -/
def frodo_x2_store : List instruction := [
  VMOVDQU (X 5) (InMem M128 (A 10 640)), VMOVDQU (X 6) (InMem M128 (A 10 656)),
  VPUNPCKLQDQ (Y 7) (Y 5) (Y 6), VMOVDQU (InMem M128 (A 7 0)) (X 7), VPUNPCKHQDQ (Y 7) (Y 5) (Y 6),
  VMOVDQU (InMem M128 (A 7 200)) (X 7), VMOVDQU (Y 5) (InMem M256 (A 10 0)),
  VMOVDQU (Y 6) (InMem M256 (A 10 32)), VPUNPCKLQDQ (Y 7) (Y 5) (Y 6),
  VMOVDQU (InMem M128 (A 7 40)) (X 7), VEXTRACTI128 (InMem M128 (A 7 80)) (Y 7) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (Y 6), VMOVDQU (InMem M128 (A 7 240)) (X 7),
  VEXTRACTI128 (InMem M128 (A 7 280)) (Y 7) (Imm8 1), VMOVDQU (Y 5) (InMem M256 (A 10 160)),
  VMOVDQU (Y 6) (InMem M256 (A 10 192)), VPUNPCKLQDQ (Y 7) (Y 5) (Y 6),
  VMOVDQU (InMem M128 (A 7 120)) (X 7), VEXTRACTI128 (InMem M128 (A 7 160)) (Y 7) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (Y 6), VMOVDQU (InMem M128 (A 7 320)) (X 7),
  VEXTRACTI128 (InMem M128 (A 7 360)) (Y 7) (Imm8 1), VMOVDQU (X 5) (InMem M128 (A 10 672)),
  VMOVDQU (X 6) (InMem M128 (A 10 688)), VPUNPCKLQDQ (Y 7) (Y 5) (Y 6),
  VMOVDQU (InMem M128 (A 7 16)) (X 7), VPUNPCKHQDQ (Y 7) (Y 5) (Y 6),
  VMOVDQU (InMem M128 (A 7 216)) (X 7), VMOVDQU (Y 5) (InMem M256 (A 10 64)),
  VMOVDQU (Y 6) (InMem M256 (A 10 96)), VPUNPCKLQDQ (Y 7) (Y 5) (Y 6),
  VMOVDQU (InMem M128 (A 7 56)) (X 7), VEXTRACTI128 (InMem M128 (A 7 96)) (Y 7) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (Y 6), VMOVDQU (InMem M128 (A 7 256)) (X 7),
  VEXTRACTI128 (InMem M128 (A 7 296)) (Y 7) (Imm8 1), VMOVDQU (Y 5) (InMem M256 (A 10 224)),
  VMOVDQU (Y 6) (InMem M256 (A 10 256)), VPUNPCKLQDQ (Y 7) (Y 5) (Y 6),
  VMOVDQU (InMem M128 (A 7 136)) (X 7), VEXTRACTI128 (InMem M128 (A 7 176)) (Y 7) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (Y 6), VMOVDQU (InMem M128 (A 7 336)) (X 7),
  VEXTRACTI128 (InMem M128 (A 7 376)) (Y 7) (Imm8 1), VMOVDQU (X 5) (InMem M128 (A 10 688)),
  VMOVDQU (X 6) (InMem M128 (A 10 704)), VPUNPCKLQDQ (Y 7) (Y 5) (Y 6),
  VMOVDQU (InMem M128 (A 7 24)) (X 7), VPUNPCKHQDQ (Y 7) (Y 5) (Y 6),
  VMOVDQU (InMem M128 (A 7 224)) (X 7), VMOVDQU (Y 5) (InMem M256 (A 10 96)),
  VMOVDQU (Y 6) (InMem M256 (A 10 128)), VPUNPCKLQDQ (Y 7) (Y 5) (Y 6),
  VMOVDQU (InMem M128 (A 7 64)) (X 7), VEXTRACTI128 (InMem M128 (A 7 104)) (Y 7) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (Y 6), VMOVDQU (InMem M128 (A 7 264)) (X 7),
  VEXTRACTI128 (InMem M128 (A 7 304)) (Y 7) (Imm8 1), VMOVDQU (Y 5) (InMem M256 (A 10 256)),
  VMOVDQU (Y 6) (InMem M256 (A 10 288)), VPUNPCKLQDQ (Y 7) (Y 5) (Y 6),
  VMOVDQU (InMem M128 (A 7 144)) (X 7), VEXTRACTI128 (InMem M128 (A 7 184)) (Y 7) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (Y 6), VMOVDQU (InMem M128 (A 7 344)) (X 7),
  VEXTRACTI128 (InMem M128 (A 7 384)) (Y 7) (Imm8 1)]

/-- A list of instructions, of length 1. -/
def frodo_x2_leave : List instruction := [
  ADD (R 4) (Imm32 832)]

/-- The code between the landing pad and the return. -/
def sha3_keccak_f1600_x2_avx2_prog : prog :=
  .seq (.run frodo_x2_enter) <|
  .seq (.run frodo_x2_load) <|
  .seq (.loop 477 2588 <|
    .seq (.run frodo_x2_even) <|
    .seq (.run frodo_x2_odd) <|
    .run frodo_rows8_count) <|
  .seq (.run frodo_x2_store) <|
  .seq (.run frodo_x2_leave) <|
  .run frodo_leave_vex

/-- The code is the program, and the stack pointer and the arguments decide its addresses and
its jumps. -/
theorem sha3_keccak_f1600_x2_avx2_ok :
    routine_ok sha3_keccak_f1600_x2_avx2_tmc sha3_keccak_f1600_x2_avx2_prog 3049 3 = true := by
  decide +kernel

end FrodoAsm.X86
