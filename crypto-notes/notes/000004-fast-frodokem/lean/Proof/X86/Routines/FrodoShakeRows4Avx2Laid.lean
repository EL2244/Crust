import Gen.X86.FrodoShakeRows4Avx2
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `frodo_shake_rows4_avx2`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- A list of instructions, of length 16. -/
def frodo_shake_rows4_avx2_0 : List instruction := [
  SUB (R 4) (Imm32 1696), LEA (R 10) (A 4 31), SHR (R 10) (Imm8 5), SHL (R 10) (Imm8 5),
  MOV (R 0) (Imm64 0x605040302010007), MOV (InMem M64 (A 10 1600)) (R 0),
  MOV (InMem M64 (A 10 1616)) (R 0), MOV (R 0) (Imm64 0xe0d0c0b0a09080f),
  MOV (InMem M64 (A 10 1608)) (R 0), MOV (InMem M64 (A 10 1624)) (R 0),
  MOV (R 0) (Imm64 0x7060504030201), MOV (InMem M64 (A 10 1632)) (R 0),
  MOV (InMem M64 (A 10 1648)) (R 0), MOV (R 0) (Imm64 0x80f0e0d0c0b0a09),
  MOV (InMem M64 (A 10 1640)) (R 0), MOV (InMem M64 (A 10 1656)) (R 0)]

/-- A list of instructions, of length 48. -/
def frodo_rows4a_lanes : List instruction := [
  MOV (R 0) (InMem M64 (A 6 0)), SHL (R 0) (Imm8 16), ADD (R 0) (R 1),
  MOV (InMem M64 (A 10 0)) (R 0), ADD (R 0) (Imm8 1), MOV (InMem M64 (A 10 8)) (R 0),
  ADD (R 0) (Imm8 1), MOV (InMem M64 (A 10 16)) (R 0), ADD (R 0) (Imm8 1),
  MOV (InMem M64 (A 10 24)) (R 0), ADD (R 0) (Imm8 1), VPBROADCASTQ (Y 1) (InMem M64 (A 6 6)),
  MOV (R 0) (InMem M64 (A 6 8)), SHR (R 0) (Imm8 48), ADD (R 0) (Imm32 0x1f0000),
  VMOVQ (X 2) (R 0), VPBROADCASTQ (Y 2) (X 2), MOV (R 0) (Imm64 0x8000000000000000),
  VMOVQ (X 0) (R 0), VPBROADCASTQ (Y 0) (X 0), VPXOR (X 3) (X 3) (X 3), VPXOR (X 4) (X 4) (X 4),
  VMOVDQU (InMem M256 (A 10 32)) (Y 1), VMOVDQU (InMem M256 (A 10 64)) (Y 2),
  VMOVDQU (InMem M256 (A 10 96)) (Y 3), VMOVDQU (InMem M256 (A 10 128)) (Y 3),
  VMOVDQU (InMem M256 (A 10 160)) (Y 3), VMOVDQU (InMem M256 (A 10 192)) (Y 3),
  VMOVDQU (InMem M256 (A 10 224)) (Y 3), VMOVDQU (InMem M256 (A 10 256)) (Y 3),
  VMOVDQU (InMem M256 (A 10 288)) (Y 3), VMOVDQU (InMem M256 (A 10 320)) (Y 3),
  VMOVDQU (InMem M256 (A 10 352)) (Y 3), VMOVDQU (InMem M256 (A 10 384)) (Y 3),
  VMOVDQU (InMem M256 (A 10 416)) (Y 3), VMOVDQU (InMem M256 (A 10 448)) (Y 3),
  VMOVDQU (InMem M256 (A 10 480)) (Y 3), VMOVDQU (InMem M256 (A 10 512)) (Y 3),
  VMOVDQU (InMem M256 (A 10 544)) (Y 3), VMOVDQU (InMem M256 (A 10 576)) (Y 3),
  VMOVDQU (InMem M256 (A 10 608)) (Y 3), VMOVDQU (InMem M256 (A 10 640)) (Y 0),
  VMOVDQU (InMem M256 (A 10 672)) (Y 3), VMOVDQU (InMem M256 (A 10 704)) (Y 3),
  VMOVDQU (InMem M256 (A 10 736)) (Y 3), VMOVDQU (InMem M256 (A 10 768)) (Y 3),
  VPXOR (Y 0) (Y 0) (InMem M256 (A 10 0)), XOR (E 1) (E 1)]

/-- A list of instructions, of length 1. -/
def frodo_shake_rows4_avx2_2 : List instruction := [
  XOR (E 0) (E 0)]

/-- A list of instructions, of length 210. -/
def frodo_rows4a_even : List instruction := [
  VPSRLQ (Y 10) (Y 1) (Imm8 63), VPSLLQ (Y 5) (Y 1) (Imm8 1), VPXOR (Y 10) (Y 10) (Y 4),
  VPXOR (Y 5) (Y 10) (Y 5), VPSRLQ (Y 11) (Y 2) (Imm8 63), VPSLLQ (Y 6) (Y 2) (Imm8 1),
  VPXOR (Y 11) (Y 11) (Y 0), VPXOR (Y 6) (Y 11) (Y 6), VPSRLQ (Y 12) (Y 3) (Imm8 63),
  VPSLLQ (Y 7) (Y 3) (Imm8 1), VPXOR (Y 12) (Y 12) (Y 1), VPXOR (Y 7) (Y 12) (Y 7),
  VPSRLQ (Y 13) (Y 4) (Imm8 63), VPSLLQ (Y 8) (Y 4) (Imm8 1), VPXOR (Y 13) (Y 13) (Y 2),
  VPXOR (Y 8) (Y 8) (Y 13), VPSRLQ (Y 14) (Y 0) (Imm8 63), VPSLLQ (Y 9) (Y 0) (Imm8 1),
  VPXOR (Y 14) (Y 14) (Y 3), VPXOR (Y 9) (Y 9) (Y 14), VPXOR (Y 10) (Y 5) (InMem M256 (A 10 0)),
  VPXOR (Y 11) (Y 6) (InMem M256 (A 10 192)), VPSLLQ (Y 2) (Y 11) (Imm8 44),
  VPSRLQ (Y 11) (Y 11) (Imm8 20), VPOR (Y 11) (Y 11) (Y 2),
  VPXOR (Y 12) (Y 7) (InMem M256 (A 10 384)), VPSLLQ (Y 3) (Y 12) (Imm8 43),
  VPSRLQ (Y 12) (Y 12) (Imm8 21), VPOR (Y 12) (Y 12) (Y 3),
  VPXOR (Y 13) (Y 8) (InMem M256 (A 10 576)), VPSLLQ (Y 4) (Y 13) (Imm8 21),
  VPSRLQ (Y 13) (Y 13) (Imm8 43), VPOR (Y 13) (Y 13) (Y 4),
  VPXOR (Y 14) (Y 9) (InMem M256 (A 10 768)), VPSLLQ (Y 0) (Y 14) (Imm8 14),
  VPSRLQ (Y 14) (Y 14) (Imm8 50), VPOR (Y 14) (Y 14) (Y 0), VPANDN (Y 0) (Y 11) (Y 12),
  VPXOR (Y 0) (Y 10) (Y 0), VPBROADCASTQ (Y 15) (InMem M64 (AX 2 0 0 0)), VPXOR (Y 0) (Y 15) (Y 0),
  VMOVDQU (InMem M256 (A 10 800)) (Y 0), VPANDN (Y 1) (Y 12) (Y 13), VPXOR (Y 1) (Y 11) (Y 1),
  VMOVDQU (InMem M256 (A 10 832)) (Y 1), VPANDN (Y 2) (Y 13) (Y 14), VPXOR (Y 2) (Y 12) (Y 2),
  VMOVDQU (InMem M256 (A 10 864)) (Y 2), VPANDN (Y 3) (Y 14) (Y 10), VPXOR (Y 3) (Y 13) (Y 3),
  VMOVDQU (InMem M256 (A 10 896)) (Y 3), VPANDN (Y 4) (Y 10) (Y 11), VPXOR (Y 4) (Y 14) (Y 4),
  VMOVDQU (InMem M256 (A 10 928)) (Y 4), VPXOR (Y 10) (Y 8) (InMem M256 (A 10 96)),
  VPSLLQ (Y 15) (Y 10) (Imm8 28), VPSRLQ (Y 10) (Y 10) (Imm8 36), VPOR (Y 10) (Y 10) (Y 15),
  VPXOR (Y 11) (Y 9) (InMem M256 (A 10 288)), VPSLLQ (Y 15) (Y 11) (Imm8 20),
  VPSRLQ (Y 11) (Y 11) (Imm8 44), VPOR (Y 11) (Y 11) (Y 15),
  VPXOR (Y 12) (Y 5) (InMem M256 (A 10 320)), VPSLLQ (Y 15) (Y 12) (Imm8 3),
  VPSRLQ (Y 12) (Y 12) (Imm8 61), VPOR (Y 12) (Y 12) (Y 15),
  VPXOR (Y 13) (Y 6) (InMem M256 (A 10 512)), VPSLLQ (Y 15) (Y 13) (Imm8 45),
  VPSRLQ (Y 13) (Y 13) (Imm8 19), VPOR (Y 13) (Y 13) (Y 15),
  VPXOR (Y 14) (Y 7) (InMem M256 (A 10 704)), VPSLLQ (Y 15) (Y 14) (Imm8 61),
  VPSRLQ (Y 14) (Y 14) (Imm8 3), VPOR (Y 14) (Y 14) (Y 15), VPANDN (Y 15) (Y 11) (Y 12),
  VPXOR (Y 15) (Y 15) (Y 10), VMOVDQU (InMem M256 (A 10 960)) (Y 15), VPXOR (Y 0) (Y 15) (Y 0),
  VPANDN (Y 15) (Y 12) (Y 13), VPXOR (Y 15) (Y 15) (Y 11), VMOVDQU (InMem M256 (A 10 992)) (Y 15),
  VPXOR (Y 1) (Y 15) (Y 1), VPANDN (Y 15) (Y 13) (Y 14), VPXOR (Y 15) (Y 15) (Y 12),
  VMOVDQU (InMem M256 (A 10 1024)) (Y 15), VPXOR (Y 2) (Y 15) (Y 2), VPANDN (Y 15) (Y 14) (Y 10),
  VPXOR (Y 15) (Y 15) (Y 13), VMOVDQU (InMem M256 (A 10 1056)) (Y 15), VPXOR (Y 3) (Y 15) (Y 3),
  VPANDN (Y 15) (Y 10) (Y 11), VPXOR (Y 15) (Y 15) (Y 14), VMOVDQU (InMem M256 (A 10 1088)) (Y 15),
  VPXOR (Y 4) (Y 15) (Y 4), VPXOR (Y 10) (Y 6) (InMem M256 (A 10 32)),
  VPSLLQ (Y 15) (Y 10) (Imm8 1), VPSRLQ (Y 10) (Y 10) (Imm8 63), VPOR (Y 10) (Y 10) (Y 15),
  VPXOR (Y 11) (Y 7) (InMem M256 (A 10 224)), VPSLLQ (Y 15) (Y 11) (Imm8 6),
  VPSRLQ (Y 11) (Y 11) (Imm8 58), VPOR (Y 11) (Y 11) (Y 15),
  VPXOR (Y 12) (Y 8) (InMem M256 (A 10 416)), VPSLLQ (Y 15) (Y 12) (Imm8 25),
  VPSRLQ (Y 12) (Y 12) (Imm8 39), VPOR (Y 12) (Y 12) (Y 15),
  VPXOR (Y 13) (Y 9) (InMem M256 (A 10 608)), VPSHUFB (Y 13) (Y 13) (InMem M256 (A 10 1600)),
  VPXOR (Y 14) (Y 5) (InMem M256 (A 10 640)), VPSLLQ (Y 15) (Y 14) (Imm8 18),
  VPSRLQ (Y 14) (Y 14) (Imm8 46), VPOR (Y 14) (Y 14) (Y 15), VPANDN (Y 15) (Y 11) (Y 12),
  VPXOR (Y 15) (Y 15) (Y 10), VMOVDQU (InMem M256 (A 10 1120)) (Y 15), VPXOR (Y 0) (Y 15) (Y 0),
  VPANDN (Y 15) (Y 12) (Y 13), VPXOR (Y 15) (Y 15) (Y 11), VMOVDQU (InMem M256 (A 10 1152)) (Y 15),
  VPXOR (Y 1) (Y 15) (Y 1), VPANDN (Y 15) (Y 13) (Y 14), VPXOR (Y 15) (Y 15) (Y 12),
  VMOVDQU (InMem M256 (A 10 1184)) (Y 15), VPXOR (Y 2) (Y 15) (Y 2), VPANDN (Y 15) (Y 14) (Y 10),
  VPXOR (Y 15) (Y 15) (Y 13), VMOVDQU (InMem M256 (A 10 1216)) (Y 15), VPXOR (Y 3) (Y 15) (Y 3),
  VPANDN (Y 15) (Y 10) (Y 11), VPXOR (Y 15) (Y 15) (Y 14), VMOVDQU (InMem M256 (A 10 1248)) (Y 15),
  VPXOR (Y 4) (Y 15) (Y 4), VPXOR (Y 10) (Y 9) (InMem M256 (A 10 128)),
  VPSLLQ (Y 15) (Y 10) (Imm8 27), VPSRLQ (Y 10) (Y 10) (Imm8 37), VPOR (Y 10) (Y 10) (Y 15),
  VPXOR (Y 11) (Y 5) (InMem M256 (A 10 160)), VPSLLQ (Y 15) (Y 11) (Imm8 36),
  VPSRLQ (Y 11) (Y 11) (Imm8 28), VPOR (Y 11) (Y 11) (Y 15),
  VPXOR (Y 12) (Y 6) (InMem M256 (A 10 352)), VPSLLQ (Y 15) (Y 12) (Imm8 10),
  VPSRLQ (Y 12) (Y 12) (Imm8 54), VPOR (Y 12) (Y 12) (Y 15),
  VPXOR (Y 13) (Y 7) (InMem M256 (A 10 544)), VPSLLQ (Y 15) (Y 13) (Imm8 15),
  VPSRLQ (Y 13) (Y 13) (Imm8 49), VPOR (Y 13) (Y 13) (Y 15),
  VPXOR (Y 14) (Y 8) (InMem M256 (A 10 736)), VPSHUFB (Y 14) (Y 14) (InMem M256 (A 10 1632)),
  VPANDN (Y 15) (Y 11) (Y 12), VPXOR (Y 15) (Y 15) (Y 10), VMOVDQU (InMem M256 (A 10 1280)) (Y 15),
  VPXOR (Y 0) (Y 15) (Y 0), VPANDN (Y 15) (Y 12) (Y 13), VPXOR (Y 15) (Y 15) (Y 11),
  VMOVDQU (InMem M256 (A 10 1312)) (Y 15), VPXOR (Y 1) (Y 15) (Y 1), VPANDN (Y 15) (Y 13) (Y 14),
  VPXOR (Y 15) (Y 15) (Y 12), VMOVDQU (InMem M256 (A 10 1344)) (Y 15), VPXOR (Y 2) (Y 15) (Y 2),
  VPANDN (Y 15) (Y 14) (Y 10), VPXOR (Y 15) (Y 15) (Y 13), VMOVDQU (InMem M256 (A 10 1376)) (Y 15),
  VPXOR (Y 3) (Y 15) (Y 3), VPANDN (Y 15) (Y 10) (Y 11), VPXOR (Y 15) (Y 15) (Y 14),
  VMOVDQU (InMem M256 (A 10 1408)) (Y 15), VPXOR (Y 4) (Y 15) (Y 4),
  VPXOR (Y 10) (Y 7) (InMem M256 (A 10 64)), VPSLLQ (Y 15) (Y 10) (Imm8 62),
  VPSRLQ (Y 10) (Y 10) (Imm8 2), VPOR (Y 10) (Y 10) (Y 15),
  VPXOR (Y 11) (Y 8) (InMem M256 (A 10 256)), VPSLLQ (Y 15) (Y 11) (Imm8 55),
  VPSRLQ (Y 11) (Y 11) (Imm8 9), VPOR (Y 11) (Y 11) (Y 15),
  VPXOR (Y 12) (Y 9) (InMem M256 (A 10 448)), VPSLLQ (Y 15) (Y 12) (Imm8 39),
  VPSRLQ (Y 12) (Y 12) (Imm8 25), VPOR (Y 12) (Y 12) (Y 15),
  VPXOR (Y 13) (Y 5) (InMem M256 (A 10 480)), VPSLLQ (Y 15) (Y 13) (Imm8 41),
  VPSRLQ (Y 13) (Y 13) (Imm8 23), VPOR (Y 13) (Y 13) (Y 15),
  VPXOR (Y 14) (Y 6) (InMem M256 (A 10 672)), VPSLLQ (Y 15) (Y 14) (Imm8 2),
  VPSRLQ (Y 14) (Y 14) (Imm8 62), VPOR (Y 14) (Y 14) (Y 15), VPANDN (Y 5) (Y 11) (Y 12),
  VPXOR (Y 5) (Y 10) (Y 5), VMOVDQU (InMem M256 (A 10 1440)) (Y 5), VPXOR (Y 0) (Y 0) (Y 5),
  VPANDN (Y 6) (Y 12) (Y 13), VPXOR (Y 6) (Y 11) (Y 6), VMOVDQU (InMem M256 (A 10 1472)) (Y 6),
  VPXOR (Y 1) (Y 1) (Y 6), VPANDN (Y 7) (Y 13) (Y 14), VPXOR (Y 7) (Y 12) (Y 7),
  VMOVDQU (InMem M256 (A 10 1504)) (Y 7), VPXOR (Y 2) (Y 2) (Y 7), VPANDN (Y 8) (Y 14) (Y 10),
  VPXOR (Y 8) (Y 8) (Y 13), VMOVDQU (InMem M256 (A 10 1536)) (Y 8), VPXOR (Y 3) (Y 8) (Y 3),
  VPANDN (Y 9) (Y 10) (Y 11), VPXOR (Y 9) (Y 9) (Y 14), VMOVDQU (InMem M256 (A 10 1568)) (Y 9),
  VPXOR (Y 4) (Y 9) (Y 4)]

/-- A list of instructions, of length 210. -/
def frodo_rows4a_odd : List instruction := [
  VPSRLQ (Y 10) (Y 1) (Imm8 63), VPSLLQ (Y 5) (Y 1) (Imm8 1), VPXOR (Y 10) (Y 10) (Y 4),
  VPXOR (Y 5) (Y 10) (Y 5), VPSRLQ (Y 11) (Y 2) (Imm8 63), VPSLLQ (Y 6) (Y 2) (Imm8 1),
  VPXOR (Y 11) (Y 11) (Y 0), VPXOR (Y 6) (Y 11) (Y 6), VPSRLQ (Y 12) (Y 3) (Imm8 63),
  VPSLLQ (Y 7) (Y 3) (Imm8 1), VPXOR (Y 12) (Y 12) (Y 1), VPXOR (Y 7) (Y 12) (Y 7),
  VPSRLQ (Y 13) (Y 4) (Imm8 63), VPSLLQ (Y 8) (Y 4) (Imm8 1), VPXOR (Y 13) (Y 13) (Y 2),
  VPXOR (Y 8) (Y 8) (Y 13), VPSRLQ (Y 14) (Y 0) (Imm8 63), VPSLLQ (Y 9) (Y 0) (Imm8 1),
  VPXOR (Y 14) (Y 14) (Y 3), VPXOR (Y 9) (Y 9) (Y 14), VPXOR (Y 10) (Y 5) (InMem M256 (A 10 800)),
  VPXOR (Y 11) (Y 6) (InMem M256 (A 10 992)), VPSLLQ (Y 2) (Y 11) (Imm8 44),
  VPSRLQ (Y 11) (Y 11) (Imm8 20), VPOR (Y 11) (Y 11) (Y 2),
  VPXOR (Y 12) (Y 7) (InMem M256 (A 10 1184)), VPSLLQ (Y 3) (Y 12) (Imm8 43),
  VPSRLQ (Y 12) (Y 12) (Imm8 21), VPOR (Y 12) (Y 12) (Y 3),
  VPXOR (Y 13) (Y 8) (InMem M256 (A 10 1376)), VPSLLQ (Y 4) (Y 13) (Imm8 21),
  VPSRLQ (Y 13) (Y 13) (Imm8 43), VPOR (Y 13) (Y 13) (Y 4),
  VPXOR (Y 14) (Y 9) (InMem M256 (A 10 1568)), VPSLLQ (Y 0) (Y 14) (Imm8 14),
  VPSRLQ (Y 14) (Y 14) (Imm8 50), VPOR (Y 14) (Y 14) (Y 0), VPANDN (Y 0) (Y 11) (Y 12),
  VPXOR (Y 0) (Y 10) (Y 0), VPBROADCASTQ (Y 15) (InMem M64 (AX 2 0 0 8)), VPXOR (Y 0) (Y 15) (Y 0),
  VMOVDQU (InMem M256 (A 10 0)) (Y 0), VPANDN (Y 1) (Y 12) (Y 13), VPXOR (Y 1) (Y 11) (Y 1),
  VMOVDQU (InMem M256 (A 10 32)) (Y 1), VPANDN (Y 2) (Y 13) (Y 14), VPXOR (Y 2) (Y 12) (Y 2),
  VMOVDQU (InMem M256 (A 10 64)) (Y 2), VPANDN (Y 3) (Y 14) (Y 10), VPXOR (Y 3) (Y 13) (Y 3),
  VMOVDQU (InMem M256 (A 10 96)) (Y 3), VPANDN (Y 4) (Y 10) (Y 11), VPXOR (Y 4) (Y 14) (Y 4),
  VMOVDQU (InMem M256 (A 10 128)) (Y 4), VPXOR (Y 10) (Y 8) (InMem M256 (A 10 896)),
  VPSLLQ (Y 15) (Y 10) (Imm8 28), VPSRLQ (Y 10) (Y 10) (Imm8 36), VPOR (Y 10) (Y 10) (Y 15),
  VPXOR (Y 11) (Y 9) (InMem M256 (A 10 1088)), VPSLLQ (Y 15) (Y 11) (Imm8 20),
  VPSRLQ (Y 11) (Y 11) (Imm8 44), VPOR (Y 11) (Y 11) (Y 15),
  VPXOR (Y 12) (Y 5) (InMem M256 (A 10 1120)), VPSLLQ (Y 15) (Y 12) (Imm8 3),
  VPSRLQ (Y 12) (Y 12) (Imm8 61), VPOR (Y 12) (Y 12) (Y 15),
  VPXOR (Y 13) (Y 6) (InMem M256 (A 10 1312)), VPSLLQ (Y 15) (Y 13) (Imm8 45),
  VPSRLQ (Y 13) (Y 13) (Imm8 19), VPOR (Y 13) (Y 13) (Y 15),
  VPXOR (Y 14) (Y 7) (InMem M256 (A 10 1504)), VPSLLQ (Y 15) (Y 14) (Imm8 61),
  VPSRLQ (Y 14) (Y 14) (Imm8 3), VPOR (Y 14) (Y 14) (Y 15), VPANDN (Y 15) (Y 11) (Y 12),
  VPXOR (Y 15) (Y 15) (Y 10), VMOVDQU (InMem M256 (A 10 160)) (Y 15), VPXOR (Y 0) (Y 15) (Y 0),
  VPANDN (Y 15) (Y 12) (Y 13), VPXOR (Y 15) (Y 15) (Y 11), VMOVDQU (InMem M256 (A 10 192)) (Y 15),
  VPXOR (Y 1) (Y 15) (Y 1), VPANDN (Y 15) (Y 13) (Y 14), VPXOR (Y 15) (Y 15) (Y 12),
  VMOVDQU (InMem M256 (A 10 224)) (Y 15), VPXOR (Y 2) (Y 15) (Y 2), VPANDN (Y 15) (Y 14) (Y 10),
  VPXOR (Y 15) (Y 15) (Y 13), VMOVDQU (InMem M256 (A 10 256)) (Y 15), VPXOR (Y 3) (Y 15) (Y 3),
  VPANDN (Y 15) (Y 10) (Y 11), VPXOR (Y 15) (Y 15) (Y 14), VMOVDQU (InMem M256 (A 10 288)) (Y 15),
  VPXOR (Y 4) (Y 15) (Y 4), VPXOR (Y 10) (Y 6) (InMem M256 (A 10 832)),
  VPSLLQ (Y 15) (Y 10) (Imm8 1), VPSRLQ (Y 10) (Y 10) (Imm8 63), VPOR (Y 10) (Y 10) (Y 15),
  VPXOR (Y 11) (Y 7) (InMem M256 (A 10 1024)), VPSLLQ (Y 15) (Y 11) (Imm8 6),
  VPSRLQ (Y 11) (Y 11) (Imm8 58), VPOR (Y 11) (Y 11) (Y 15),
  VPXOR (Y 12) (Y 8) (InMem M256 (A 10 1216)), VPSLLQ (Y 15) (Y 12) (Imm8 25),
  VPSRLQ (Y 12) (Y 12) (Imm8 39), VPOR (Y 12) (Y 12) (Y 15),
  VPXOR (Y 13) (Y 9) (InMem M256 (A 10 1408)), VPSHUFB (Y 13) (Y 13) (InMem M256 (A 10 1600)),
  VPXOR (Y 14) (Y 5) (InMem M256 (A 10 1440)), VPSLLQ (Y 15) (Y 14) (Imm8 18),
  VPSRLQ (Y 14) (Y 14) (Imm8 46), VPOR (Y 14) (Y 14) (Y 15), VPANDN (Y 15) (Y 11) (Y 12),
  VPXOR (Y 15) (Y 15) (Y 10), VMOVDQU (InMem M256 (A 10 320)) (Y 15), VPXOR (Y 0) (Y 15) (Y 0),
  VPANDN (Y 15) (Y 12) (Y 13), VPXOR (Y 15) (Y 15) (Y 11), VMOVDQU (InMem M256 (A 10 352)) (Y 15),
  VPXOR (Y 1) (Y 15) (Y 1), VPANDN (Y 15) (Y 13) (Y 14), VPXOR (Y 15) (Y 15) (Y 12),
  VMOVDQU (InMem M256 (A 10 384)) (Y 15), VPXOR (Y 2) (Y 15) (Y 2), VPANDN (Y 15) (Y 14) (Y 10),
  VPXOR (Y 15) (Y 15) (Y 13), VMOVDQU (InMem M256 (A 10 416)) (Y 15), VPXOR (Y 3) (Y 15) (Y 3),
  VPANDN (Y 15) (Y 10) (Y 11), VPXOR (Y 15) (Y 15) (Y 14), VMOVDQU (InMem M256 (A 10 448)) (Y 15),
  VPXOR (Y 4) (Y 15) (Y 4), VPXOR (Y 10) (Y 9) (InMem M256 (A 10 928)),
  VPSLLQ (Y 15) (Y 10) (Imm8 27), VPSRLQ (Y 10) (Y 10) (Imm8 37), VPOR (Y 10) (Y 10) (Y 15),
  VPXOR (Y 11) (Y 5) (InMem M256 (A 10 960)), VPSLLQ (Y 15) (Y 11) (Imm8 36),
  VPSRLQ (Y 11) (Y 11) (Imm8 28), VPOR (Y 11) (Y 11) (Y 15),
  VPXOR (Y 12) (Y 6) (InMem M256 (A 10 1152)), VPSLLQ (Y 15) (Y 12) (Imm8 10),
  VPSRLQ (Y 12) (Y 12) (Imm8 54), VPOR (Y 12) (Y 12) (Y 15),
  VPXOR (Y 13) (Y 7) (InMem M256 (A 10 1344)), VPSLLQ (Y 15) (Y 13) (Imm8 15),
  VPSRLQ (Y 13) (Y 13) (Imm8 49), VPOR (Y 13) (Y 13) (Y 15),
  VPXOR (Y 14) (Y 8) (InMem M256 (A 10 1536)), VPSHUFB (Y 14) (Y 14) (InMem M256 (A 10 1632)),
  VPANDN (Y 15) (Y 11) (Y 12), VPXOR (Y 15) (Y 15) (Y 10), VMOVDQU (InMem M256 (A 10 480)) (Y 15),
  VPXOR (Y 0) (Y 15) (Y 0), VPANDN (Y 15) (Y 12) (Y 13), VPXOR (Y 15) (Y 15) (Y 11),
  VMOVDQU (InMem M256 (A 10 512)) (Y 15), VPXOR (Y 1) (Y 15) (Y 1), VPANDN (Y 15) (Y 13) (Y 14),
  VPXOR (Y 15) (Y 15) (Y 12), VMOVDQU (InMem M256 (A 10 544)) (Y 15), VPXOR (Y 2) (Y 15) (Y 2),
  VPANDN (Y 15) (Y 14) (Y 10), VPXOR (Y 15) (Y 15) (Y 13), VMOVDQU (InMem M256 (A 10 576)) (Y 15),
  VPXOR (Y 3) (Y 15) (Y 3), VPANDN (Y 15) (Y 10) (Y 11), VPXOR (Y 15) (Y 15) (Y 14),
  VMOVDQU (InMem M256 (A 10 608)) (Y 15), VPXOR (Y 4) (Y 15) (Y 4),
  VPXOR (Y 10) (Y 7) (InMem M256 (A 10 864)), VPSLLQ (Y 15) (Y 10) (Imm8 62),
  VPSRLQ (Y 10) (Y 10) (Imm8 2), VPOR (Y 10) (Y 10) (Y 15),
  VPXOR (Y 11) (Y 8) (InMem M256 (A 10 1056)), VPSLLQ (Y 15) (Y 11) (Imm8 55),
  VPSRLQ (Y 11) (Y 11) (Imm8 9), VPOR (Y 11) (Y 11) (Y 15),
  VPXOR (Y 12) (Y 9) (InMem M256 (A 10 1248)), VPSLLQ (Y 15) (Y 12) (Imm8 39),
  VPSRLQ (Y 12) (Y 12) (Imm8 25), VPOR (Y 12) (Y 12) (Y 15),
  VPXOR (Y 13) (Y 5) (InMem M256 (A 10 1280)), VPSLLQ (Y 15) (Y 13) (Imm8 41),
  VPSRLQ (Y 13) (Y 13) (Imm8 23), VPOR (Y 13) (Y 13) (Y 15),
  VPXOR (Y 14) (Y 6) (InMem M256 (A 10 1472)), VPSLLQ (Y 15) (Y 14) (Imm8 2),
  VPSRLQ (Y 14) (Y 14) (Imm8 62), VPOR (Y 14) (Y 14) (Y 15), VPANDN (Y 5) (Y 11) (Y 12),
  VPXOR (Y 5) (Y 10) (Y 5), VMOVDQU (InMem M256 (A 10 640)) (Y 5), VPXOR (Y 0) (Y 0) (Y 5),
  VPANDN (Y 6) (Y 12) (Y 13), VPXOR (Y 6) (Y 11) (Y 6), VMOVDQU (InMem M256 (A 10 672)) (Y 6),
  VPXOR (Y 1) (Y 1) (Y 6), VPANDN (Y 7) (Y 13) (Y 14), VPXOR (Y 7) (Y 12) (Y 7),
  VMOVDQU (InMem M256 (A 10 704)) (Y 7), VPXOR (Y 2) (Y 2) (Y 7), VPANDN (Y 8) (Y 14) (Y 10),
  VPXOR (Y 8) (Y 8) (Y 13), VMOVDQU (InMem M256 (A 10 736)) (Y 8), VPXOR (Y 3) (Y 8) (Y 3),
  VPANDN (Y 9) (Y 10) (Y 11), VPXOR (Y 9) (Y 9) (Y 14), VMOVDQU (InMem M256 (A 10 768)) (Y 9),
  VPXOR (Y 4) (Y 9) (Y 4)]

/-- A list of instructions, of length 81. -/
def frodo_shake_rows4_avx2_6 : List instruction := [
  LEA (R 6) (AX 7 9 0 0), VMOVDQU (Y 5) (InMem M256 (A 10 0)),
  VPUNPCKLQDQ (Y 6) (Y 5) (InMem M256 (A 10 32)), VMOVDQU (InMem M128 (A 7 0)) (X 6),
  VEXTRACTI128 (InMem M128 (AX 7 9 1 0)) (Y 6) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (InMem M256 (A 10 32)), VMOVDQU (InMem M128 (A 6 0)) (X 7),
  VEXTRACTI128 (InMem M128 (AX 6 9 1 0)) (Y 7) (Imm8 1), VMOVDQU (Y 5) (InMem M256 (A 10 64)),
  VPUNPCKLQDQ (Y 6) (Y 5) (InMem M256 (A 10 96)), VMOVDQU (InMem M128 (A 7 16)) (X 6),
  VEXTRACTI128 (InMem M128 (AX 7 9 1 16)) (Y 6) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (InMem M256 (A 10 96)), VMOVDQU (InMem M128 (A 6 16)) (X 7),
  VEXTRACTI128 (InMem M128 (AX 6 9 1 16)) (Y 7) (Imm8 1), VMOVDQU (Y 5) (InMem M256 (A 10 128)),
  VPUNPCKLQDQ (Y 6) (Y 5) (InMem M256 (A 10 160)), VMOVDQU (InMem M128 (A 7 32)) (X 6),
  VEXTRACTI128 (InMem M128 (AX 7 9 1 32)) (Y 6) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (InMem M256 (A 10 160)), VMOVDQU (InMem M128 (A 6 32)) (X 7),
  VEXTRACTI128 (InMem M128 (AX 6 9 1 32)) (Y 7) (Imm8 1), VMOVDQU (Y 5) (InMem M256 (A 10 192)),
  VPUNPCKLQDQ (Y 6) (Y 5) (InMem M256 (A 10 224)), VMOVDQU (InMem M128 (A 7 48)) (X 6),
  VEXTRACTI128 (InMem M128 (AX 7 9 1 48)) (Y 6) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (InMem M256 (A 10 224)), VMOVDQU (InMem M128 (A 6 48)) (X 7),
  VEXTRACTI128 (InMem M128 (AX 6 9 1 48)) (Y 7) (Imm8 1), VMOVDQU (Y 5) (InMem M256 (A 10 256)),
  VPUNPCKLQDQ (Y 6) (Y 5) (InMem M256 (A 10 288)), VMOVDQU (InMem M128 (A 7 64)) (X 6),
  VEXTRACTI128 (InMem M128 (AX 7 9 1 64)) (Y 6) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (InMem M256 (A 10 288)), VMOVDQU (InMem M128 (A 6 64)) (X 7),
  VEXTRACTI128 (InMem M128 (AX 6 9 1 64)) (Y 7) (Imm8 1), VMOVDQU (Y 5) (InMem M256 (A 10 320)),
  VPUNPCKLQDQ (Y 6) (Y 5) (InMem M256 (A 10 352)), VMOVDQU (InMem M128 (A 7 80)) (X 6),
  VEXTRACTI128 (InMem M128 (AX 7 9 1 80)) (Y 6) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (InMem M256 (A 10 352)), VMOVDQU (InMem M128 (A 6 80)) (X 7),
  VEXTRACTI128 (InMem M128 (AX 6 9 1 80)) (Y 7) (Imm8 1), VMOVDQU (Y 5) (InMem M256 (A 10 384)),
  VPUNPCKLQDQ (Y 6) (Y 5) (InMem M256 (A 10 416)), VMOVDQU (InMem M128 (A 7 96)) (X 6),
  VEXTRACTI128 (InMem M128 (AX 7 9 1 96)) (Y 6) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (InMem M256 (A 10 416)), VMOVDQU (InMem M128 (A 6 96)) (X 7),
  VEXTRACTI128 (InMem M128 (AX 6 9 1 96)) (Y 7) (Imm8 1), VMOVDQU (Y 5) (InMem M256 (A 10 448)),
  VPUNPCKLQDQ (Y 6) (Y 5) (InMem M256 (A 10 480)), VMOVDQU (InMem M128 (A 7 112)) (X 6),
  VEXTRACTI128 (InMem M128 (AX 7 9 1 112)) (Y 6) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (InMem M256 (A 10 480)), VMOVDQU (InMem M128 (A 6 112)) (X 7),
  VEXTRACTI128 (InMem M128 (AX 6 9 1 112)) (Y 7) (Imm8 1), VMOVDQU (Y 5) (InMem M256 (A 10 512)),
  VPUNPCKLQDQ (Y 6) (Y 5) (InMem M256 (A 10 544)), VMOVDQU (InMem M128 (A 7 128)) (X 6),
  VEXTRACTI128 (InMem M128 (AX 7 9 1 128)) (Y 6) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (InMem M256 (A 10 544)), VMOVDQU (InMem M128 (A 6 128)) (X 7),
  VEXTRACTI128 (InMem M128 (AX 6 9 1 128)) (Y 7) (Imm8 1), VMOVDQU (Y 5) (InMem M256 (A 10 576)),
  VPUNPCKLQDQ (Y 6) (Y 5) (InMem M256 (A 10 608)), VMOVDQU (InMem M128 (A 7 144)) (X 6),
  VEXTRACTI128 (InMem M128 (AX 7 9 1 144)) (Y 6) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (InMem M256 (A 10 608)), VMOVDQU (InMem M128 (A 6 144)) (X 7),
  VEXTRACTI128 (InMem M128 (AX 6 9 1 144)) (Y 7) (Imm8 1), VMOVDQU (Y 5) (InMem M256 (A 10 640)),
  VPUNPCKLQDQ (Y 6) (Y 5) (InMem M256 (A 10 672)), VMOVDQU (InMem M128 (A 7 160)) (X 6),
  VEXTRACTI128 (InMem M128 (AX 7 9 1 160)) (Y 6) (Imm8 1),
  VPUNPCKHQDQ (Y 7) (Y 5) (InMem M256 (A 10 672)), VMOVDQU (InMem M128 (A 6 160)) (X 7),
  VEXTRACTI128 (InMem M128 (AX 6 9 1 160)) (Y 7) (Imm8 1), ADD (R 7) (Imm32 168),
  ADD (R 1) (Imm8 1), CMP (R 1) (R 8)]

/-- A list of instructions, of length 1. -/
def frodo_shake_rows4_avx2_7 : List instruction := [
  ADD (R 4) (Imm32 1696)]

/-- The code between the landing pad and the return. -/
def frodo_shake_rows4_avx2_prog : prog :=
  .seq (.run frodo_shake_rows4_avx2_0) <|
  .seq (.run frodo_rows4a_lanes) <|
  .seq (.loop 429 3566 <|
    .seq (.run frodo_shake_rows4_avx2_2) <|
    .seq (.loop 431 2946 <|
      .seq (.run frodo_rows4a_even) <|
      .seq (.run frodo_rows4a_odd) <|
      .run frodo_rows8_count) <|
    .run frodo_shake_rows4_avx2_6) <|
  .seq (.run frodo_shake_rows4_avx2_7) <|
  .run frodo_leave_vex

/-- The code is the program, and the stack pointer and the arguments decide its addresses and
its jumps. -/
theorem frodo_shake_rows4_avx2_ok :
    routine_ok frodo_shake_rows4_avx2_tmc frodo_shake_rows4_avx2_prog 3576 6 = true := by
  decide +kernel

end FrodoAsm.X86
