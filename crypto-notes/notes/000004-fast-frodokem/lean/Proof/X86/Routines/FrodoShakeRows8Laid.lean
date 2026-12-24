import Gen.X86.FrodoShakeRows8
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `frodo_shake_rows8`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- A list of instructions, of length 49. -/
def frodo_shake_rows8_0 : List instruction := [
  MOV (R 0) (InMem M64 (A 6 0)), SHL (R 0) (Imm8 16), ADD (R 0) (R 1),
  MOV (InMem M64 (A 7 0)) (R 0), ADD (R 0) (Imm8 1), MOV (InMem M64 (A 7 8)) (R 0),
  ADD (R 0) (Imm8 1), MOV (InMem M64 (A 7 16)) (R 0), ADD (R 0) (Imm8 1),
  MOV (InMem M64 (A 7 24)) (R 0), ADD (R 0) (Imm8 1), MOV (InMem M64 (A 7 32)) (R 0),
  ADD (R 0) (Imm8 1), MOV (InMem M64 (A 7 40)) (R 0), ADD (R 0) (Imm8 1),
  MOV (InMem M64 (A 7 48)) (R 0), ADD (R 0) (Imm8 1), MOV (InMem M64 (A 7 56)) (R 0),
  ADD (R 0) (Imm8 1), VMOVDQU64 (Z 0) (InMem M512 (A 7 0)), VPBROADCASTQ (Z 1) (InMem M64 (A 6 6)),
  MOV (R 0) (InMem M64 (A 6 8)), SHR (R 0) (Imm8 48), ADD (R 0) (Imm32 0x1f0000),
  VPBROADCASTQ (Z 2) (R 0), VPXORQ (X 3) (X 3) (X 3), VPXORQ (X 4) (X 4) (X 4),
  VPXORQ (X 5) (X 5) (X 5), VPXORQ (X 6) (X 6) (X 6), VPXORQ (X 7) (X 7) (X 7),
  VPXORQ (X 8) (X 8) (X 8), VPXORQ (X 9) (X 9) (X 9), VPXORQ (X 10) (X 10) (X 10),
  VPXORQ (X 11) (X 11) (X 11), VPXORQ (X 12) (X 12) (X 12), VPXORQ (X 13) (X 13) (X 13),
  VPXORQ (X 14) (X 14) (X 14), VPXORQ (X 15) (X 15) (X 15), VPXORQ (X 16) (X 16) (X 16),
  VPXORQ (X 17) (X 17) (X 17), VPXORQ (X 18) (X 18) (X 18), VPXORQ (X 19) (X 19) (X 19),
  VPXORQ (X 21) (X 21) (X 21), VPXORQ (X 22) (X 22) (X 22), VPXORQ (X 23) (X 23) (X 23),
  VPXORQ (X 24) (X 24) (X 24), MOV (R 0) (Imm64 0x8000000000000000), VPBROADCASTQ (Z 20) (R 0),
  XOR (E 1) (E 1)]

/-- A list of instructions, of length 1. -/
def frodo_shake_rows8_1 : List instruction := [
  XOR (E 0) (E 0)]

/-- A list of instructions, of length 110. -/
def frodo_rows8_even : List instruction := [
  VMOVDQA64 (Z 26) (Z 1), VPTERNLOGQ (Z 26) (Z 6) (Z 11) (Imm8 0x96), VMOVDQA64 (Z 25) (Z 0),
  VPTERNLOGQ (Z 25) (Z 5) (Z 10) (Imm8 0x96), VMOVDQA64 (Z 28) (Z 3), VMOVDQA64 (Z 29) (Z 4),
  VPTERNLOGQ (Z 25) (Z 15) (Z 20) (Imm8 0x96), VMOVDQA64 (Z 27) (Z 2),
  VPTERNLOGQ (Z 27) (Z 7) (Z 12) (Imm8 0x96), VPTERNLOGQ (Z 28) (Z 8) (Z 13) (Imm8 0x96),
  VPTERNLOGQ (Z 29) (Z 9) (Z 14) (Imm8 0x96), VPTERNLOGQ (Z 26) (Z 16) (Z 21) (Imm8 0x96),
  VPTERNLOGQ (Z 27) (Z 17) (Z 22) (Imm8 0x96), VPROLQ (Z 31) (Z 27) (Imm8 1),
  VPXORQ (Z 31) (Z 31) (Z 25), VPROLQ (Z 30) (Z 26) (Imm8 1),
  VPTERNLOGQ (Z 29) (Z 19) (Z 24) (Imm8 0x96), VPTERNLOGQ (Z 28) (Z 18) (Z 23) (Imm8 0x96),
  VPXORQ (Z 30) (Z 30) (Z 29), VPROLQ (Z 25) (Z 25) (Imm8 1), VPROLQ (Z 29) (Z 29) (Imm8 1),
  VPXORQ (Z 29) (Z 29) (Z 27), VPXORQ (Z 18) (Z 18) (Z 29), VPXORQ (Z 25) (Z 25) (Z 28),
  VPROLQ (Z 28) (Z 28) (Imm8 1), VPXORQ (Z 28) (Z 28) (Z 26), VPXORQ (Z 12) (Z 12) (Z 28),
  VPXORQ (Z 26) (Z 0) (Z 30), VPXORQ (Z 6) (Z 6) (Z 31), VPROLQ (Z 27) (Z 6) (Imm8 44),
  VPROLQ (Z 6) (Z 18) (Imm8 21), VPXORQ (Z 24) (Z 24) (Z 25), VPROLQ (Z 18) (Z 24) (Imm8 14),
  VPBROADCASTQ (Z 0) (InMem M64 (AX 2 0 0 0)), VPXORQ (Z 0) (Z 0) (Z 26),
  VPROLQ (Z 24) (Z 12) (Imm8 43), VPTERNLOGQ (Z 0) (Z 27) (Z 24) (Imm8 0xd2),
  VMOVDQA64 (Z 12) (Z 27), VPTERNLOGQ (Z 12) (Z 24) (Z 6) (Imm8 0xd2),
  VPTERNLOGQ (Z 24) (Z 6) (Z 18) (Imm8 0xd2), VPTERNLOGQ (Z 6) (Z 18) (Z 26) (Imm8 0xd2),
  VPXORQ (Z 22) (Z 22) (Z 28), VPXORQ (Z 10) (Z 10) (Z 30),
  VPTERNLOGQ (Z 18) (Z 26) (Z 27) (Imm8 0xd2), VPXORQ (Z 3) (Z 3) (Z 29),
  VPROLQ (Z 26) (Z 3) (Imm8 28), VPXORQ (Z 16) (Z 16) (Z 31), VPXORQ (Z 9) (Z 9) (Z 25),
  VPROLQ (Z 3) (Z 9) (Imm8 20), VPROLQ (Z 9) (Z 22) (Imm8 61), VMOVDQA64 (Z 27) (Z 3),
  VPROLQ (Z 22) (Z 16) (Imm8 45), VMOVDQA64 (Z 16) (Z 26), VPROLQ (Z 10) (Z 10) (Imm8 3),
  VPTERNLOGQ (Z 16) (Z 27) (Z 10) (Imm8 0xd2), VPTERNLOGQ (Z 3) (Z 10) (Z 22) (Imm8 0xd2),
  VPXORQ (Z 1) (Z 1) (Z 31), VPXORQ (Z 20) (Z 20) (Z 30), VPXORQ (Z 13) (Z 13) (Z 29),
  VPTERNLOGQ (Z 10) (Z 22) (Z 9) (Imm8 0xd2), VPXORQ (Z 19) (Z 19) (Z 25),
  VPTERNLOGQ (Z 22) (Z 9) (Z 26) (Imm8 0xd2), VPTERNLOGQ (Z 9) (Z 26) (Z 27) (Imm8 0xd2),
  VPROLQ (Z 26) (Z 1) (Imm8 1), VPROLQ (Z 1) (Z 13) (Imm8 25), VPROLQ (Z 20) (Z 20) (Imm8 18),
  VPROLQ (Z 13) (Z 19) (Imm8 8), VPXORQ (Z 7) (Z 7) (Z 28), VPROLQ (Z 19) (Z 7) (Imm8 6),
  VMOVDQA64 (Z 7) (Z 26), VMOVDQA64 (Z 27) (Z 19), VPTERNLOGQ (Z 7) (Z 27) (Z 1) (Imm8 0xd2),
  VPTERNLOGQ (Z 19) (Z 1) (Z 13) (Imm8 0xd2), VPTERNLOGQ (Z 1) (Z 13) (Z 20) (Imm8 0xd2),
  VPTERNLOGQ (Z 13) (Z 20) (Z 26) (Imm8 0xd2), VPTERNLOGQ (Z 20) (Z 26) (Z 27) (Imm8 0xd2),
  VPXORQ (Z 11) (Z 11) (Z 31), VPXORQ (Z 4) (Z 4) (Z 25), VPROLQ (Z 26) (Z 4) (Imm8 27),
  VPXORQ (Z 17) (Z 17) (Z 28), VPROLQ (Z 4) (Z 17) (Imm8 15), VPROLQ (Z 17) (Z 11) (Imm8 10),
  VPXORQ (Z 5) (Z 5) (Z 30), VPROLQ (Z 5) (Z 5) (Imm8 36), VPXORQ (Z 23) (Z 23) (Z 29),
  VPROLQ (Z 11) (Z 23) (Imm8 56), VMOVDQA64 (Z 23) (Z 26), VMOVDQA64 (Z 27) (Z 5),
  VPTERNLOGQ (Z 23) (Z 27) (Z 17) (Imm8 0xd2), VPXORQ (Z 15) (Z 15) (Z 30),
  VPXORQ (Z 8) (Z 8) (Z 29), VPTERNLOGQ (Z 5) (Z 17) (Z 4) (Imm8 0xd2),
  VPTERNLOGQ (Z 17) (Z 4) (Z 11) (Imm8 0xd2), VPTERNLOGQ (Z 4) (Z 11) (Z 26) (Imm8 0xd2),
  VPTERNLOGQ (Z 11) (Z 26) (Z 27) (Imm8 0xd2), VPXORQ (Z 14) (Z 14) (Z 25),
  VPXORQ (Z 2) (Z 2) (Z 28), VPROLQ (Z 26) (Z 2) (Imm8 62), VPXORQ (Z 21) (Z 21) (Z 31),
  VPROLQ (Z 2) (Z 21) (Imm8 2), VPROLQ (Z 21) (Z 8) (Imm8 55), VPROLQ (Z 8) (Z 14) (Imm8 39),
  VMOVDQA64 (Z 14) (Z 26), VMOVDQA64 (Z 27) (Z 21), VPTERNLOGQ (Z 14) (Z 27) (Z 8) (Imm8 0xd2),
  VPROLQ (Z 15) (Z 15) (Imm8 41), VPTERNLOGQ (Z 21) (Z 8) (Z 15) (Imm8 0xd2),
  VPTERNLOGQ (Z 8) (Z 15) (Z 2) (Imm8 0xd2), VPTERNLOGQ (Z 15) (Z 2) (Z 26) (Imm8 0xd2),
  VPTERNLOGQ (Z 2) (Z 26) (Z 27) (Imm8 0xd2)]

/-- A list of instructions, of length 110. -/
def frodo_rows8_odd : List instruction := [
  VMOVDQA64 (Z 26) (Z 12), VPTERNLOGQ (Z 26) (Z 3) (Z 19) (Imm8 0x96), VMOVDQA64 (Z 25) (Z 0),
  VPTERNLOGQ (Z 25) (Z 16) (Z 7) (Imm8 0x96), VMOVDQA64 (Z 28) (Z 6), VMOVDQA64 (Z 29) (Z 18),
  VPTERNLOGQ (Z 25) (Z 23) (Z 14) (Imm8 0x96), VMOVDQA64 (Z 27) (Z 24),
  VPTERNLOGQ (Z 27) (Z 10) (Z 1) (Imm8 0x96), VPTERNLOGQ (Z 28) (Z 22) (Z 13) (Imm8 0x96),
  VPTERNLOGQ (Z 29) (Z 9) (Z 20) (Imm8 0x96), VPTERNLOGQ (Z 26) (Z 5) (Z 21) (Imm8 0x96),
  VPTERNLOGQ (Z 27) (Z 17) (Z 8) (Imm8 0x96), VPROLQ (Z 31) (Z 27) (Imm8 1),
  VPXORQ (Z 31) (Z 31) (Z 25), VPROLQ (Z 30) (Z 26) (Imm8 1),
  VPTERNLOGQ (Z 29) (Z 11) (Z 2) (Imm8 0x96), VPTERNLOGQ (Z 28) (Z 4) (Z 15) (Imm8 0x96),
  VPXORQ (Z 30) (Z 30) (Z 29), VPROLQ (Z 25) (Z 25) (Imm8 1), VPROLQ (Z 29) (Z 29) (Imm8 1),
  VPXORQ (Z 29) (Z 29) (Z 27), VPXORQ (Z 4) (Z 4) (Z 29), VPXORQ (Z 25) (Z 25) (Z 28),
  VPROLQ (Z 28) (Z 28) (Imm8 1), VPXORQ (Z 28) (Z 28) (Z 26), VPXORQ (Z 1) (Z 1) (Z 28),
  VPXORQ (Z 26) (Z 0) (Z 30), VPXORQ (Z 3) (Z 3) (Z 31), VPROLQ (Z 27) (Z 3) (Imm8 44),
  VPROLQ (Z 3) (Z 4) (Imm8 21), VPXORQ (Z 2) (Z 2) (Z 25), VPROLQ (Z 4) (Z 2) (Imm8 14),
  VPBROADCASTQ (Z 0) (InMem M64 (AX 2 0 0 8)), VPXORQ (Z 0) (Z 0) (Z 26),
  VPROLQ (Z 2) (Z 1) (Imm8 43), VPTERNLOGQ (Z 0) (Z 27) (Z 2) (Imm8 0xd2), VMOVDQA64 (Z 1) (Z 27),
  VPTERNLOGQ (Z 1) (Z 2) (Z 3) (Imm8 0xd2), VPTERNLOGQ (Z 2) (Z 3) (Z 4) (Imm8 0xd2),
  VPTERNLOGQ (Z 3) (Z 4) (Z 26) (Imm8 0xd2), VPXORQ (Z 8) (Z 8) (Z 28), VPXORQ (Z 7) (Z 7) (Z 30),
  VPTERNLOGQ (Z 4) (Z 26) (Z 27) (Imm8 0xd2), VPXORQ (Z 6) (Z 6) (Z 29),
  VPROLQ (Z 26) (Z 6) (Imm8 28), VPXORQ (Z 5) (Z 5) (Z 31), VPXORQ (Z 9) (Z 9) (Z 25),
  VPROLQ (Z 6) (Z 9) (Imm8 20), VPROLQ (Z 9) (Z 8) (Imm8 61), VMOVDQA64 (Z 27) (Z 6),
  VPROLQ (Z 8) (Z 5) (Imm8 45), VMOVDQA64 (Z 5) (Z 26), VPROLQ (Z 7) (Z 7) (Imm8 3),
  VPTERNLOGQ (Z 5) (Z 27) (Z 7) (Imm8 0xd2), VPTERNLOGQ (Z 6) (Z 7) (Z 8) (Imm8 0xd2),
  VPXORQ (Z 12) (Z 12) (Z 31), VPXORQ (Z 14) (Z 14) (Z 30), VPXORQ (Z 13) (Z 13) (Z 29),
  VPTERNLOGQ (Z 7) (Z 8) (Z 9) (Imm8 0xd2), VPXORQ (Z 11) (Z 11) (Z 25),
  VPTERNLOGQ (Z 8) (Z 9) (Z 26) (Imm8 0xd2), VPTERNLOGQ (Z 9) (Z 26) (Z 27) (Imm8 0xd2),
  VPROLQ (Z 26) (Z 12) (Imm8 1), VPROLQ (Z 12) (Z 13) (Imm8 25), VPROLQ (Z 14) (Z 14) (Imm8 18),
  VPROLQ (Z 13) (Z 11) (Imm8 8), VPXORQ (Z 10) (Z 10) (Z 28), VPROLQ (Z 11) (Z 10) (Imm8 6),
  VMOVDQA64 (Z 10) (Z 26), VMOVDQA64 (Z 27) (Z 11), VPTERNLOGQ (Z 10) (Z 27) (Z 12) (Imm8 0xd2),
  VPTERNLOGQ (Z 11) (Z 12) (Z 13) (Imm8 0xd2), VPTERNLOGQ (Z 12) (Z 13) (Z 14) (Imm8 0xd2),
  VPTERNLOGQ (Z 13) (Z 14) (Z 26) (Imm8 0xd2), VPTERNLOGQ (Z 14) (Z 26) (Z 27) (Imm8 0xd2),
  VPXORQ (Z 19) (Z 19) (Z 31), VPXORQ (Z 18) (Z 18) (Z 25), VPROLQ (Z 26) (Z 18) (Imm8 27),
  VPXORQ (Z 17) (Z 17) (Z 28), VPROLQ (Z 18) (Z 17) (Imm8 15), VPROLQ (Z 17) (Z 19) (Imm8 10),
  VPXORQ (Z 16) (Z 16) (Z 30), VPROLQ (Z 16) (Z 16) (Imm8 36), VPXORQ (Z 15) (Z 15) (Z 29),
  VPROLQ (Z 19) (Z 15) (Imm8 56), VMOVDQA64 (Z 15) (Z 26), VMOVDQA64 (Z 27) (Z 16),
  VPTERNLOGQ (Z 15) (Z 27) (Z 17) (Imm8 0xd2), VPXORQ (Z 23) (Z 23) (Z 30),
  VPXORQ (Z 22) (Z 22) (Z 29), VPTERNLOGQ (Z 16) (Z 17) (Z 18) (Imm8 0xd2),
  VPTERNLOGQ (Z 17) (Z 18) (Z 19) (Imm8 0xd2), VPTERNLOGQ (Z 18) (Z 19) (Z 26) (Imm8 0xd2),
  VPTERNLOGQ (Z 19) (Z 26) (Z 27) (Imm8 0xd2), VPXORQ (Z 20) (Z 20) (Z 25),
  VPXORQ (Z 24) (Z 24) (Z 28), VPROLQ (Z 26) (Z 24) (Imm8 62), VPXORQ (Z 21) (Z 21) (Z 31),
  VPROLQ (Z 24) (Z 21) (Imm8 2), VPROLQ (Z 21) (Z 22) (Imm8 55), VPROLQ (Z 22) (Z 20) (Imm8 39),
  VMOVDQA64 (Z 20) (Z 26), VMOVDQA64 (Z 27) (Z 21), VPTERNLOGQ (Z 20) (Z 27) (Z 22) (Imm8 0xd2),
  VPROLQ (Z 23) (Z 23) (Imm8 41), VPTERNLOGQ (Z 21) (Z 22) (Z 23) (Imm8 0xd2),
  VPTERNLOGQ (Z 22) (Z 23) (Z 24) (Imm8 0xd2), VPTERNLOGQ (Z 23) (Z 24) (Z 26) (Imm8 0xd2),
  VPTERNLOGQ (Z 24) (Z 26) (Z 27) (Imm8 0xd2)]

/-- A list of instructions, of length 116. -/
def frodo_shake_rows8_5 : List instruction := [
  LEA (R 6) (AX 7 9 0 0), LEA (R 10) (AX 7 9 2 0), LEA (R 11) (AX 6 9 2 0),
  VPUNPCKLQDQ (Z 30) (Z 0) (Z 1), VMOVDQU64 (InMem M128 (A 7 0)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 0)) (Z 30) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 10 0)) (Z 30) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 10 9 1 0)) (Z 30) (Imm8 3), VPUNPCKHQDQ (Z 31) (Z 0) (Z 1),
  VMOVDQU64 (InMem M128 (A 6 0)) (X 31), VEXTRACTI32X4 (InMem M128 (AX 6 9 1 0)) (Z 31) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 11 0)) (Z 31) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 11 9 1 0)) (Z 31) (Imm8 3), VPUNPCKLQDQ (Z 30) (Z 2) (Z 3),
  VMOVDQU64 (InMem M128 (A 7 16)) (X 30), VEXTRACTI32X4 (InMem M128 (AX 7 9 1 16)) (Z 30) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 10 16)) (Z 30) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 10 9 1 16)) (Z 30) (Imm8 3), VPUNPCKHQDQ (Z 31) (Z 2) (Z 3),
  VMOVDQU64 (InMem M128 (A 6 16)) (X 31), VEXTRACTI32X4 (InMem M128 (AX 6 9 1 16)) (Z 31) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 11 16)) (Z 31) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 11 9 1 16)) (Z 31) (Imm8 3), VPUNPCKLQDQ (Z 30) (Z 4) (Z 5),
  VMOVDQU64 (InMem M128 (A 7 32)) (X 30), VEXTRACTI32X4 (InMem M128 (AX 7 9 1 32)) (Z 30) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 10 32)) (Z 30) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 10 9 1 32)) (Z 30) (Imm8 3), VPUNPCKHQDQ (Z 31) (Z 4) (Z 5),
  VMOVDQU64 (InMem M128 (A 6 32)) (X 31), VEXTRACTI32X4 (InMem M128 (AX 6 9 1 32)) (Z 31) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 11 32)) (Z 31) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 11 9 1 32)) (Z 31) (Imm8 3), VPUNPCKLQDQ (Z 30) (Z 6) (Z 7),
  VMOVDQU64 (InMem M128 (A 7 48)) (X 30), VEXTRACTI32X4 (InMem M128 (AX 7 9 1 48)) (Z 30) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 10 48)) (Z 30) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 10 9 1 48)) (Z 30) (Imm8 3), VPUNPCKHQDQ (Z 31) (Z 6) (Z 7),
  VMOVDQU64 (InMem M128 (A 6 48)) (X 31), VEXTRACTI32X4 (InMem M128 (AX 6 9 1 48)) (Z 31) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 11 48)) (Z 31) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 11 9 1 48)) (Z 31) (Imm8 3), VPUNPCKLQDQ (Z 30) (Z 8) (Z 9),
  VMOVDQU64 (InMem M128 (A 7 64)) (X 30), VEXTRACTI32X4 (InMem M128 (AX 7 9 1 64)) (Z 30) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 10 64)) (Z 30) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 10 9 1 64)) (Z 30) (Imm8 3), VPUNPCKHQDQ (Z 31) (Z 8) (Z 9),
  VMOVDQU64 (InMem M128 (A 6 64)) (X 31), VEXTRACTI32X4 (InMem M128 (AX 6 9 1 64)) (Z 31) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 11 64)) (Z 31) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 11 9 1 64)) (Z 31) (Imm8 3), VPUNPCKLQDQ (Z 30) (Z 10) (Z 11),
  VMOVDQU64 (InMem M128 (A 7 80)) (X 30), VEXTRACTI32X4 (InMem M128 (AX 7 9 1 80)) (Z 30) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 10 80)) (Z 30) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 10 9 1 80)) (Z 30) (Imm8 3), VPUNPCKHQDQ (Z 31) (Z 10) (Z 11),
  VMOVDQU64 (InMem M128 (A 6 80)) (X 31), VEXTRACTI32X4 (InMem M128 (AX 6 9 1 80)) (Z 31) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 11 80)) (Z 31) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 11 9 1 80)) (Z 31) (Imm8 3), VPUNPCKLQDQ (Z 30) (Z 12) (Z 13),
  VMOVDQU64 (InMem M128 (A 7 96)) (X 30), VEXTRACTI32X4 (InMem M128 (AX 7 9 1 96)) (Z 30) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 10 96)) (Z 30) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 10 9 1 96)) (Z 30) (Imm8 3), VPUNPCKHQDQ (Z 31) (Z 12) (Z 13),
  VMOVDQU64 (InMem M128 (A 6 96)) (X 31), VEXTRACTI32X4 (InMem M128 (AX 6 9 1 96)) (Z 31) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 11 96)) (Z 31) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 11 9 1 96)) (Z 31) (Imm8 3), VPUNPCKLQDQ (Z 30) (Z 14) (Z 15),
  VMOVDQU64 (InMem M128 (A 7 112)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 112)) (Z 30) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 10 112)) (Z 30) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 10 9 1 112)) (Z 30) (Imm8 3), VPUNPCKHQDQ (Z 31) (Z 14) (Z 15),
  VMOVDQU64 (InMem M128 (A 6 112)) (X 31),
  VEXTRACTI32X4 (InMem M128 (AX 6 9 1 112)) (Z 31) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 11 112)) (Z 31) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 11 9 1 112)) (Z 31) (Imm8 3), VPUNPCKLQDQ (Z 30) (Z 16) (Z 17),
  VMOVDQU64 (InMem M128 (A 7 128)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 128)) (Z 30) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 10 128)) (Z 30) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 10 9 1 128)) (Z 30) (Imm8 3), VPUNPCKHQDQ (Z 31) (Z 16) (Z 17),
  VMOVDQU64 (InMem M128 (A 6 128)) (X 31),
  VEXTRACTI32X4 (InMem M128 (AX 6 9 1 128)) (Z 31) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 11 128)) (Z 31) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 11 9 1 128)) (Z 31) (Imm8 3), VPUNPCKLQDQ (Z 30) (Z 18) (Z 19),
  VMOVDQU64 (InMem M128 (A 7 144)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 144)) (Z 30) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 10 144)) (Z 30) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 10 9 1 144)) (Z 30) (Imm8 3), VPUNPCKHQDQ (Z 31) (Z 18) (Z 19),
  VMOVDQU64 (InMem M128 (A 6 144)) (X 31),
  VEXTRACTI32X4 (InMem M128 (AX 6 9 1 144)) (Z 31) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 11 144)) (Z 31) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 11 9 1 144)) (Z 31) (Imm8 3), VPUNPCKLQDQ (Z 30) (Z 20) (Z 21),
  VMOVDQU64 (InMem M128 (A 7 160)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 160)) (Z 30) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 10 160)) (Z 30) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 10 9 1 160)) (Z 30) (Imm8 3), VPUNPCKHQDQ (Z 31) (Z 20) (Z 21),
  VMOVDQU64 (InMem M128 (A 6 160)) (X 31),
  VEXTRACTI32X4 (InMem M128 (AX 6 9 1 160)) (Z 31) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 11 160)) (Z 31) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 11 9 1 160)) (Z 31) (Imm8 3), ADD (R 7) (Imm32 168),
  ADD (R 1) (Imm8 1), CMP (R 1) (R 8)]

/-- The code between the landing pad and the return. -/
def frodo_shake_rows8_prog : prog :=
  .seq (.run frodo_shake_rows8_0) <|
  .seq (.loop 253 2604 <|
    .seq (.run frodo_shake_rows8_1) <|
    .seq (.loop 255 1722 <|
      .seq (.run frodo_rows8_even) <|
      .seq (.run frodo_rows8_odd) <|
      .run frodo_rows8_count) <|
    .run frodo_shake_rows8_5) <|
  .run frodo_leave_evex

/-- The code is the program, and the stack pointer and the arguments decide its addresses and
its jumps. -/
theorem frodo_shake_rows8_ok :
    routine_ok frodo_shake_rows8_tmc frodo_shake_rows8_prog 2703 6 = true := by
  decide +kernel

end FrodoAsm.X86
