import Gen.X86.FrodoShakeRows4Vl
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `frodo_shake_rows4_vl`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- A list of instructions, of length 41. -/
def frodo_shake_rows4_vl_0 : List instruction := [
  MOV (R 0) (InMem M64 (A 6 0)), SHL (R 0) (Imm8 16), ADD (R 0) (R 1),
  MOV (InMem M64 (A 7 0)) (R 0), ADD (R 0) (Imm8 1), MOV (InMem M64 (A 7 8)) (R 0),
  ADD (R 0) (Imm8 1), MOV (InMem M64 (A 7 16)) (R 0), ADD (R 0) (Imm8 1),
  MOV (InMem M64 (A 7 24)) (R 0), ADD (R 0) (Imm8 1), VMOVDQU64 (Y 0) (InMem M256 (A 7 0)),
  VPBROADCASTQ (Y 1) (InMem M64 (A 6 6)), MOV (R 0) (InMem M64 (A 6 8)), SHR (R 0) (Imm8 48),
  ADD (R 0) (Imm32 0x1f0000), VPBROADCASTQ (Y 2) (R 0), VPXORQ (X 3) (X 3) (X 3),
  VPXORQ (X 4) (X 4) (X 4), VPXORQ (X 5) (X 5) (X 5), VPXORQ (X 6) (X 6) (X 6),
  VPXORQ (X 7) (X 7) (X 7), VPXORQ (X 8) (X 8) (X 8), VPXORQ (X 9) (X 9) (X 9),
  VPXORQ (X 10) (X 10) (X 10), VPXORQ (X 11) (X 11) (X 11), VPXORQ (X 12) (X 12) (X 12),
  VPXORQ (X 13) (X 13) (X 13), VPXORQ (X 14) (X 14) (X 14), VPXORQ (X 15) (X 15) (X 15),
  VPXORQ (X 16) (X 16) (X 16), VPXORQ (X 17) (X 17) (X 17), VPXORQ (X 18) (X 18) (X 18),
  VPXORQ (X 19) (X 19) (X 19), VPXORQ (X 21) (X 21) (X 21), VPXORQ (X 22) (X 22) (X 22),
  VPXORQ (X 23) (X 23) (X 23), VPXORQ (X 24) (X 24) (X 24), MOV (R 0) (Imm64 0x8000000000000000),
  VPBROADCASTQ (Y 20) (R 0), XOR (E 1) (E 1)]

/-- A list of instructions, of length 1. -/
def frodo_shake_rows4_vl_1 : List instruction := [
  XOR (E 0) (E 0)]

/-- A list of instructions, of length 110. -/
def frodo_rows4_even : List instruction := [
  VMOVDQA64 (Y 26) (Y 1), VPTERNLOGQ (Y 26) (Y 6) (Y 11) (Imm8 0x96), VMOVDQA64 (Y 25) (Y 0),
  VPTERNLOGQ (Y 25) (Y 5) (Y 10) (Imm8 0x96), VMOVDQA64 (Y 28) (Y 3), VMOVDQA64 (Y 29) (Y 4),
  VPTERNLOGQ (Y 25) (Y 15) (Y 20) (Imm8 0x96), VMOVDQA64 (Y 27) (Y 2),
  VPTERNLOGQ (Y 27) (Y 7) (Y 12) (Imm8 0x96), VPTERNLOGQ (Y 28) (Y 8) (Y 13) (Imm8 0x96),
  VPTERNLOGQ (Y 29) (Y 9) (Y 14) (Imm8 0x96), VPTERNLOGQ (Y 26) (Y 16) (Y 21) (Imm8 0x96),
  VPTERNLOGQ (Y 27) (Y 17) (Y 22) (Imm8 0x96), VPROLQ (Y 31) (Y 27) (Imm8 1),
  VPXORQ (Y 31) (Y 31) (Y 25), VPROLQ (Y 30) (Y 26) (Imm8 1),
  VPTERNLOGQ (Y 29) (Y 19) (Y 24) (Imm8 0x96), VPTERNLOGQ (Y 28) (Y 18) (Y 23) (Imm8 0x96),
  VPXORQ (Y 30) (Y 30) (Y 29), VPROLQ (Y 25) (Y 25) (Imm8 1), VPROLQ (Y 29) (Y 29) (Imm8 1),
  VPXORQ (Y 29) (Y 29) (Y 27), VPXORQ (Y 18) (Y 18) (Y 29), VPXORQ (Y 25) (Y 25) (Y 28),
  VPROLQ (Y 28) (Y 28) (Imm8 1), VPXORQ (Y 28) (Y 28) (Y 26), VPXORQ (Y 12) (Y 12) (Y 28),
  VPXORQ (Y 26) (Y 0) (Y 30), VPXORQ (Y 6) (Y 6) (Y 31), VPROLQ (Y 27) (Y 6) (Imm8 44),
  VPROLQ (Y 6) (Y 18) (Imm8 21), VPXORQ (Y 24) (Y 24) (Y 25), VPROLQ (Y 18) (Y 24) (Imm8 14),
  VPBROADCASTQ (Y 0) (InMem M64 (AX 2 0 0 0)), VPXORQ (Y 0) (Y 0) (Y 26),
  VPROLQ (Y 24) (Y 12) (Imm8 43), VPTERNLOGQ (Y 0) (Y 27) (Y 24) (Imm8 0xd2),
  VMOVDQA64 (Y 12) (Y 27), VPTERNLOGQ (Y 12) (Y 24) (Y 6) (Imm8 0xd2),
  VPTERNLOGQ (Y 24) (Y 6) (Y 18) (Imm8 0xd2), VPTERNLOGQ (Y 6) (Y 18) (Y 26) (Imm8 0xd2),
  VPXORQ (Y 22) (Y 22) (Y 28), VPXORQ (Y 10) (Y 10) (Y 30),
  VPTERNLOGQ (Y 18) (Y 26) (Y 27) (Imm8 0xd2), VPXORQ (Y 3) (Y 3) (Y 29),
  VPROLQ (Y 26) (Y 3) (Imm8 28), VPXORQ (Y 16) (Y 16) (Y 31), VPXORQ (Y 9) (Y 9) (Y 25),
  VPROLQ (Y 3) (Y 9) (Imm8 20), VPROLQ (Y 9) (Y 22) (Imm8 61), VMOVDQA64 (Y 27) (Y 3),
  VPROLQ (Y 22) (Y 16) (Imm8 45), VMOVDQA64 (Y 16) (Y 26), VPROLQ (Y 10) (Y 10) (Imm8 3),
  VPTERNLOGQ (Y 16) (Y 27) (Y 10) (Imm8 0xd2), VPTERNLOGQ (Y 3) (Y 10) (Y 22) (Imm8 0xd2),
  VPXORQ (Y 1) (Y 1) (Y 31), VPXORQ (Y 20) (Y 20) (Y 30), VPXORQ (Y 13) (Y 13) (Y 29),
  VPTERNLOGQ (Y 10) (Y 22) (Y 9) (Imm8 0xd2), VPXORQ (Y 19) (Y 19) (Y 25),
  VPTERNLOGQ (Y 22) (Y 9) (Y 26) (Imm8 0xd2), VPTERNLOGQ (Y 9) (Y 26) (Y 27) (Imm8 0xd2),
  VPROLQ (Y 26) (Y 1) (Imm8 1), VPROLQ (Y 1) (Y 13) (Imm8 25), VPROLQ (Y 20) (Y 20) (Imm8 18),
  VPROLQ (Y 13) (Y 19) (Imm8 8), VPXORQ (Y 7) (Y 7) (Y 28), VPROLQ (Y 19) (Y 7) (Imm8 6),
  VMOVDQA64 (Y 7) (Y 26), VMOVDQA64 (Y 27) (Y 19), VPTERNLOGQ (Y 7) (Y 27) (Y 1) (Imm8 0xd2),
  VPTERNLOGQ (Y 19) (Y 1) (Y 13) (Imm8 0xd2), VPTERNLOGQ (Y 1) (Y 13) (Y 20) (Imm8 0xd2),
  VPTERNLOGQ (Y 13) (Y 20) (Y 26) (Imm8 0xd2), VPTERNLOGQ (Y 20) (Y 26) (Y 27) (Imm8 0xd2),
  VPXORQ (Y 11) (Y 11) (Y 31), VPXORQ (Y 4) (Y 4) (Y 25), VPROLQ (Y 26) (Y 4) (Imm8 27),
  VPXORQ (Y 17) (Y 17) (Y 28), VPROLQ (Y 4) (Y 17) (Imm8 15), VPROLQ (Y 17) (Y 11) (Imm8 10),
  VPXORQ (Y 5) (Y 5) (Y 30), VPROLQ (Y 5) (Y 5) (Imm8 36), VPXORQ (Y 23) (Y 23) (Y 29),
  VPROLQ (Y 11) (Y 23) (Imm8 56), VMOVDQA64 (Y 23) (Y 26), VMOVDQA64 (Y 27) (Y 5),
  VPTERNLOGQ (Y 23) (Y 27) (Y 17) (Imm8 0xd2), VPXORQ (Y 15) (Y 15) (Y 30),
  VPXORQ (Y 8) (Y 8) (Y 29), VPTERNLOGQ (Y 5) (Y 17) (Y 4) (Imm8 0xd2),
  VPTERNLOGQ (Y 17) (Y 4) (Y 11) (Imm8 0xd2), VPTERNLOGQ (Y 4) (Y 11) (Y 26) (Imm8 0xd2),
  VPTERNLOGQ (Y 11) (Y 26) (Y 27) (Imm8 0xd2), VPXORQ (Y 14) (Y 14) (Y 25),
  VPXORQ (Y 2) (Y 2) (Y 28), VPROLQ (Y 26) (Y 2) (Imm8 62), VPXORQ (Y 21) (Y 21) (Y 31),
  VPROLQ (Y 2) (Y 21) (Imm8 2), VPROLQ (Y 21) (Y 8) (Imm8 55), VPROLQ (Y 8) (Y 14) (Imm8 39),
  VMOVDQA64 (Y 14) (Y 26), VMOVDQA64 (Y 27) (Y 21), VPTERNLOGQ (Y 14) (Y 27) (Y 8) (Imm8 0xd2),
  VPROLQ (Y 15) (Y 15) (Imm8 41), VPTERNLOGQ (Y 21) (Y 8) (Y 15) (Imm8 0xd2),
  VPTERNLOGQ (Y 8) (Y 15) (Y 2) (Imm8 0xd2), VPTERNLOGQ (Y 15) (Y 2) (Y 26) (Imm8 0xd2),
  VPTERNLOGQ (Y 2) (Y 26) (Y 27) (Imm8 0xd2)]

/-- A list of instructions, of length 110. -/
def frodo_rows4_odd : List instruction := [
  VMOVDQA64 (Y 26) (Y 12), VPTERNLOGQ (Y 26) (Y 3) (Y 19) (Imm8 0x96), VMOVDQA64 (Y 25) (Y 0),
  VPTERNLOGQ (Y 25) (Y 16) (Y 7) (Imm8 0x96), VMOVDQA64 (Y 28) (Y 6), VMOVDQA64 (Y 29) (Y 18),
  VPTERNLOGQ (Y 25) (Y 23) (Y 14) (Imm8 0x96), VMOVDQA64 (Y 27) (Y 24),
  VPTERNLOGQ (Y 27) (Y 10) (Y 1) (Imm8 0x96), VPTERNLOGQ (Y 28) (Y 22) (Y 13) (Imm8 0x96),
  VPTERNLOGQ (Y 29) (Y 9) (Y 20) (Imm8 0x96), VPTERNLOGQ (Y 26) (Y 5) (Y 21) (Imm8 0x96),
  VPTERNLOGQ (Y 27) (Y 17) (Y 8) (Imm8 0x96), VPROLQ (Y 31) (Y 27) (Imm8 1),
  VPXORQ (Y 31) (Y 31) (Y 25), VPROLQ (Y 30) (Y 26) (Imm8 1),
  VPTERNLOGQ (Y 29) (Y 11) (Y 2) (Imm8 0x96), VPTERNLOGQ (Y 28) (Y 4) (Y 15) (Imm8 0x96),
  VPXORQ (Y 30) (Y 30) (Y 29), VPROLQ (Y 25) (Y 25) (Imm8 1), VPROLQ (Y 29) (Y 29) (Imm8 1),
  VPXORQ (Y 29) (Y 29) (Y 27), VPXORQ (Y 4) (Y 4) (Y 29), VPXORQ (Y 25) (Y 25) (Y 28),
  VPROLQ (Y 28) (Y 28) (Imm8 1), VPXORQ (Y 28) (Y 28) (Y 26), VPXORQ (Y 1) (Y 1) (Y 28),
  VPXORQ (Y 26) (Y 0) (Y 30), VPXORQ (Y 3) (Y 3) (Y 31), VPROLQ (Y 27) (Y 3) (Imm8 44),
  VPROLQ (Y 3) (Y 4) (Imm8 21), VPXORQ (Y 2) (Y 2) (Y 25), VPROLQ (Y 4) (Y 2) (Imm8 14),
  VPBROADCASTQ (Y 0) (InMem M64 (AX 2 0 0 8)), VPXORQ (Y 0) (Y 0) (Y 26),
  VPROLQ (Y 2) (Y 1) (Imm8 43), VPTERNLOGQ (Y 0) (Y 27) (Y 2) (Imm8 0xd2), VMOVDQA64 (Y 1) (Y 27),
  VPTERNLOGQ (Y 1) (Y 2) (Y 3) (Imm8 0xd2), VPTERNLOGQ (Y 2) (Y 3) (Y 4) (Imm8 0xd2),
  VPTERNLOGQ (Y 3) (Y 4) (Y 26) (Imm8 0xd2), VPXORQ (Y 8) (Y 8) (Y 28), VPXORQ (Y 7) (Y 7) (Y 30),
  VPTERNLOGQ (Y 4) (Y 26) (Y 27) (Imm8 0xd2), VPXORQ (Y 6) (Y 6) (Y 29),
  VPROLQ (Y 26) (Y 6) (Imm8 28), VPXORQ (Y 5) (Y 5) (Y 31), VPXORQ (Y 9) (Y 9) (Y 25),
  VPROLQ (Y 6) (Y 9) (Imm8 20), VPROLQ (Y 9) (Y 8) (Imm8 61), VMOVDQA64 (Y 27) (Y 6),
  VPROLQ (Y 8) (Y 5) (Imm8 45), VMOVDQA64 (Y 5) (Y 26), VPROLQ (Y 7) (Y 7) (Imm8 3),
  VPTERNLOGQ (Y 5) (Y 27) (Y 7) (Imm8 0xd2), VPTERNLOGQ (Y 6) (Y 7) (Y 8) (Imm8 0xd2),
  VPXORQ (Y 12) (Y 12) (Y 31), VPXORQ (Y 14) (Y 14) (Y 30), VPXORQ (Y 13) (Y 13) (Y 29),
  VPTERNLOGQ (Y 7) (Y 8) (Y 9) (Imm8 0xd2), VPXORQ (Y 11) (Y 11) (Y 25),
  VPTERNLOGQ (Y 8) (Y 9) (Y 26) (Imm8 0xd2), VPTERNLOGQ (Y 9) (Y 26) (Y 27) (Imm8 0xd2),
  VPROLQ (Y 26) (Y 12) (Imm8 1), VPROLQ (Y 12) (Y 13) (Imm8 25), VPROLQ (Y 14) (Y 14) (Imm8 18),
  VPROLQ (Y 13) (Y 11) (Imm8 8), VPXORQ (Y 10) (Y 10) (Y 28), VPROLQ (Y 11) (Y 10) (Imm8 6),
  VMOVDQA64 (Y 10) (Y 26), VMOVDQA64 (Y 27) (Y 11), VPTERNLOGQ (Y 10) (Y 27) (Y 12) (Imm8 0xd2),
  VPTERNLOGQ (Y 11) (Y 12) (Y 13) (Imm8 0xd2), VPTERNLOGQ (Y 12) (Y 13) (Y 14) (Imm8 0xd2),
  VPTERNLOGQ (Y 13) (Y 14) (Y 26) (Imm8 0xd2), VPTERNLOGQ (Y 14) (Y 26) (Y 27) (Imm8 0xd2),
  VPXORQ (Y 19) (Y 19) (Y 31), VPXORQ (Y 18) (Y 18) (Y 25), VPROLQ (Y 26) (Y 18) (Imm8 27),
  VPXORQ (Y 17) (Y 17) (Y 28), VPROLQ (Y 18) (Y 17) (Imm8 15), VPROLQ (Y 17) (Y 19) (Imm8 10),
  VPXORQ (Y 16) (Y 16) (Y 30), VPROLQ (Y 16) (Y 16) (Imm8 36), VPXORQ (Y 15) (Y 15) (Y 29),
  VPROLQ (Y 19) (Y 15) (Imm8 56), VMOVDQA64 (Y 15) (Y 26), VMOVDQA64 (Y 27) (Y 16),
  VPTERNLOGQ (Y 15) (Y 27) (Y 17) (Imm8 0xd2), VPXORQ (Y 23) (Y 23) (Y 30),
  VPXORQ (Y 22) (Y 22) (Y 29), VPTERNLOGQ (Y 16) (Y 17) (Y 18) (Imm8 0xd2),
  VPTERNLOGQ (Y 17) (Y 18) (Y 19) (Imm8 0xd2), VPTERNLOGQ (Y 18) (Y 19) (Y 26) (Imm8 0xd2),
  VPTERNLOGQ (Y 19) (Y 26) (Y 27) (Imm8 0xd2), VPXORQ (Y 20) (Y 20) (Y 25),
  VPXORQ (Y 24) (Y 24) (Y 28), VPROLQ (Y 26) (Y 24) (Imm8 62), VPXORQ (Y 21) (Y 21) (Y 31),
  VPROLQ (Y 24) (Y 21) (Imm8 2), VPROLQ (Y 21) (Y 22) (Imm8 55), VPROLQ (Y 22) (Y 20) (Imm8 39),
  VMOVDQA64 (Y 20) (Y 26), VMOVDQA64 (Y 27) (Y 21), VPTERNLOGQ (Y 20) (Y 27) (Y 22) (Imm8 0xd2),
  VPROLQ (Y 23) (Y 23) (Imm8 41), VPTERNLOGQ (Y 21) (Y 22) (Y 23) (Imm8 0xd2),
  VPTERNLOGQ (Y 22) (Y 23) (Y 24) (Imm8 0xd2), VPTERNLOGQ (Y 23) (Y 24) (Y 26) (Imm8 0xd2),
  VPTERNLOGQ (Y 24) (Y 26) (Y 27) (Imm8 0xd2)]

/-- A list of instructions, of length 70. -/
def frodo_shake_rows4_vl_5 : List instruction := [
  LEA (R 6) (AX 7 9 0 0), VPUNPCKLQDQ (Y 30) (Y 0) (Y 1), VMOVDQU64 (InMem M128 (A 7 0)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 0)) (Y 30) (Imm8 1), VPUNPCKHQDQ (Y 31) (Y 0) (Y 1),
  VMOVDQU64 (InMem M128 (A 6 0)) (X 31), VEXTRACTI32X4 (InMem M128 (AX 6 9 1 0)) (Y 31) (Imm8 1),
  VPUNPCKLQDQ (Y 30) (Y 2) (Y 3), VMOVDQU64 (InMem M128 (A 7 16)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 16)) (Y 30) (Imm8 1), VPUNPCKHQDQ (Y 31) (Y 2) (Y 3),
  VMOVDQU64 (InMem M128 (A 6 16)) (X 31), VEXTRACTI32X4 (InMem M128 (AX 6 9 1 16)) (Y 31) (Imm8 1),
  VPUNPCKLQDQ (Y 30) (Y 4) (Y 5), VMOVDQU64 (InMem M128 (A 7 32)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 32)) (Y 30) (Imm8 1), VPUNPCKHQDQ (Y 31) (Y 4) (Y 5),
  VMOVDQU64 (InMem M128 (A 6 32)) (X 31), VEXTRACTI32X4 (InMem M128 (AX 6 9 1 32)) (Y 31) (Imm8 1),
  VPUNPCKLQDQ (Y 30) (Y 6) (Y 7), VMOVDQU64 (InMem M128 (A 7 48)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 48)) (Y 30) (Imm8 1), VPUNPCKHQDQ (Y 31) (Y 6) (Y 7),
  VMOVDQU64 (InMem M128 (A 6 48)) (X 31), VEXTRACTI32X4 (InMem M128 (AX 6 9 1 48)) (Y 31) (Imm8 1),
  VPUNPCKLQDQ (Y 30) (Y 8) (Y 9), VMOVDQU64 (InMem M128 (A 7 64)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 64)) (Y 30) (Imm8 1), VPUNPCKHQDQ (Y 31) (Y 8) (Y 9),
  VMOVDQU64 (InMem M128 (A 6 64)) (X 31), VEXTRACTI32X4 (InMem M128 (AX 6 9 1 64)) (Y 31) (Imm8 1),
  VPUNPCKLQDQ (Y 30) (Y 10) (Y 11), VMOVDQU64 (InMem M128 (A 7 80)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 80)) (Y 30) (Imm8 1), VPUNPCKHQDQ (Y 31) (Y 10) (Y 11),
  VMOVDQU64 (InMem M128 (A 6 80)) (X 31), VEXTRACTI32X4 (InMem M128 (AX 6 9 1 80)) (Y 31) (Imm8 1),
  VPUNPCKLQDQ (Y 30) (Y 12) (Y 13), VMOVDQU64 (InMem M128 (A 7 96)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 96)) (Y 30) (Imm8 1), VPUNPCKHQDQ (Y 31) (Y 12) (Y 13),
  VMOVDQU64 (InMem M128 (A 6 96)) (X 31), VEXTRACTI32X4 (InMem M128 (AX 6 9 1 96)) (Y 31) (Imm8 1),
  VPUNPCKLQDQ (Y 30) (Y 14) (Y 15), VMOVDQU64 (InMem M128 (A 7 112)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 112)) (Y 30) (Imm8 1), VPUNPCKHQDQ (Y 31) (Y 14) (Y 15),
  VMOVDQU64 (InMem M128 (A 6 112)) (X 31),
  VEXTRACTI32X4 (InMem M128 (AX 6 9 1 112)) (Y 31) (Imm8 1), VPUNPCKLQDQ (Y 30) (Y 16) (Y 17),
  VMOVDQU64 (InMem M128 (A 7 128)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 128)) (Y 30) (Imm8 1), VPUNPCKHQDQ (Y 31) (Y 16) (Y 17),
  VMOVDQU64 (InMem M128 (A 6 128)) (X 31),
  VEXTRACTI32X4 (InMem M128 (AX 6 9 1 128)) (Y 31) (Imm8 1), VPUNPCKLQDQ (Y 30) (Y 18) (Y 19),
  VMOVDQU64 (InMem M128 (A 7 144)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 144)) (Y 30) (Imm8 1), VPUNPCKHQDQ (Y 31) (Y 18) (Y 19),
  VMOVDQU64 (InMem M128 (A 6 144)) (X 31),
  VEXTRACTI32X4 (InMem M128 (AX 6 9 1 144)) (Y 31) (Imm8 1), VPUNPCKLQDQ (Y 30) (Y 20) (Y 21),
  VMOVDQU64 (InMem M128 (A 7 160)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 160)) (Y 30) (Imm8 1), VPUNPCKHQDQ (Y 31) (Y 20) (Y 21),
  VMOVDQU64 (InMem M128 (A 6 160)) (X 31),
  VEXTRACTI32X4 (InMem M128 (AX 6 9 1 160)) (Y 31) (Imm8 1), ADD (R 7) (Imm32 168),
  ADD (R 1) (Imm8 1), CMP (R 1) (R 8)]

/-- The code between the landing pad and the return. -/
def frodo_shake_rows4_vl_prog : prog :=
  .seq (.run frodo_shake_rows4_vl_0) <|
  .seq (.loop 217 2188 <|
    .seq (.run frodo_shake_rows4_vl_1) <|
    .seq (.loop 219 1684 <|
      .seq (.run frodo_rows4_even) <|
      .seq (.run frodo_rows4_odd) <|
      .run frodo_rows8_count) <|
    .run frodo_shake_rows4_vl_5) <|
  .run frodo_leave_evex

/-- The code is the program, and the stack pointer and the arguments decide its addresses and
its jumps. -/
theorem frodo_shake_rows4_vl_ok :
    routine_ok frodo_shake_rows4_vl_tmc frodo_shake_rows4_vl_prog 2287 6 = true := by
  decide +kernel

end FrodoAsm.X86
