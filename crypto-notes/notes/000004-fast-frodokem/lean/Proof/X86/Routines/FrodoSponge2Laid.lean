import Gen.X86.FrodoSponge2
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `frodo_sponge2`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- A list of instructions, of length 79. -/
def frodo_sponge2_0 : List instruction := [
  MOV (R 10) (R 9), SHR (R 10) (Imm8 16), AND (R 9) (Imm32 255), LEA (R 11) (A 6 1088),
  VMOVQ (X 0) (InMem M64 (A 7 0)), VPINSRQ (X 0) (X 0) (InMem M64 (A 7 40)) (Imm8 1),
  VMOVQ (X 15) (InMem M64 (A 7 200)), VPINSRQ (X 15) (X 15) (InMem M64 (A 7 240)) (Imm8 1),
  VINSERTI128 (Y 0) (Y 0) (X 15) (Imm8 1), VMOVQ (X 1) (InMem M64 (A 7 8)),
  VPINSRQ (X 1) (X 1) (InMem M64 (A 7 48)) (Imm8 1), VMOVQ (X 15) (InMem M64 (A 7 208)),
  VPINSRQ (X 15) (X 15) (InMem M64 (A 7 248)) (Imm8 1), VINSERTI128 (Y 1) (Y 1) (X 15) (Imm8 1),
  VMOVQ (X 2) (InMem M64 (A 7 16)), VPINSRQ (X 2) (X 2) (InMem M64 (A 7 56)) (Imm8 1),
  VMOVQ (X 15) (InMem M64 (A 7 216)), VPINSRQ (X 15) (X 15) (InMem M64 (A 7 256)) (Imm8 1),
  VINSERTI128 (Y 2) (Y 2) (X 15) (Imm8 1), VMOVQ (X 3) (InMem M64 (A 7 24)),
  VPINSRQ (X 3) (X 3) (InMem M64 (A 7 64)) (Imm8 1), VMOVQ (X 15) (InMem M64 (A 7 224)),
  VPINSRQ (X 15) (X 15) (InMem M64 (A 7 264)) (Imm8 1), VINSERTI128 (Y 3) (Y 3) (X 15) (Imm8 1),
  VMOVQ (X 4) (InMem M64 (A 7 32)), VPINSRQ (X 4) (X 4) (InMem M64 (A 7 72)) (Imm8 1),
  VMOVQ (X 15) (InMem M64 (A 7 232)), VPINSRQ (X 15) (X 15) (InMem M64 (A 7 272)) (Imm8 1),
  VINSERTI128 (Y 4) (Y 4) (X 15) (Imm8 1), VMOVQ (X 5) (InMem M64 (A 7 80)),
  VPINSRQ (X 5) (X 5) (InMem M64 (A 7 120)) (Imm8 1), VMOVQ (X 15) (InMem M64 (A 7 280)),
  VPINSRQ (X 15) (X 15) (InMem M64 (A 7 320)) (Imm8 1), VINSERTI128 (Y 5) (Y 5) (X 15) (Imm8 1),
  VMOVQ (X 6) (InMem M64 (A 7 88)), VPINSRQ (X 6) (X 6) (InMem M64 (A 7 128)) (Imm8 1),
  VMOVQ (X 15) (InMem M64 (A 7 288)), VPINSRQ (X 15) (X 15) (InMem M64 (A 7 328)) (Imm8 1),
  VINSERTI128 (Y 6) (Y 6) (X 15) (Imm8 1), VMOVQ (X 7) (InMem M64 (A 7 96)),
  VPINSRQ (X 7) (X 7) (InMem M64 (A 7 136)) (Imm8 1), VMOVQ (X 15) (InMem M64 (A 7 296)),
  VPINSRQ (X 15) (X 15) (InMem M64 (A 7 336)) (Imm8 1), VINSERTI128 (Y 7) (Y 7) (X 15) (Imm8 1),
  VMOVQ (X 8) (InMem M64 (A 7 104)), VPINSRQ (X 8) (X 8) (InMem M64 (A 7 144)) (Imm8 1),
  VMOVQ (X 15) (InMem M64 (A 7 304)), VPINSRQ (X 15) (X 15) (InMem M64 (A 7 344)) (Imm8 1),
  VINSERTI128 (Y 8) (Y 8) (X 15) (Imm8 1), VMOVQ (X 9) (InMem M64 (A 7 112)),
  VPINSRQ (X 9) (X 9) (InMem M64 (A 7 152)) (Imm8 1), VMOVQ (X 15) (InMem M64 (A 7 312)),
  VPINSRQ (X 15) (X 15) (InMem M64 (A 7 352)) (Imm8 1), VINSERTI128 (Y 9) (Y 9) (X 15) (Imm8 1),
  VMOVQ (X 10) (InMem M64 (A 7 160)), VPINSRQ (X 10) (X 10) (InMem M64 (A 7 160)) (Imm8 1),
  VMOVQ (X 15) (InMem M64 (A 7 360)), VPINSRQ (X 15) (X 15) (InMem M64 (A 7 360)) (Imm8 1),
  VINSERTI128 (Y 10) (Y 10) (X 15) (Imm8 1), VMOVQ (X 11) (InMem M64 (A 7 168)),
  VPINSRQ (X 11) (X 11) (InMem M64 (A 7 168)) (Imm8 1), VMOVQ (X 15) (InMem M64 (A 7 368)),
  VPINSRQ (X 15) (X 15) (InMem M64 (A 7 368)) (Imm8 1), VINSERTI128 (Y 11) (Y 11) (X 15) (Imm8 1),
  VMOVQ (X 12) (InMem M64 (A 7 176)), VPINSRQ (X 12) (X 12) (InMem M64 (A 7 176)) (Imm8 1),
  VMOVQ (X 15) (InMem M64 (A 7 376)), VPINSRQ (X 15) (X 15) (InMem M64 (A 7 376)) (Imm8 1),
  VINSERTI128 (Y 12) (Y 12) (X 15) (Imm8 1), VMOVQ (X 13) (InMem M64 (A 7 184)),
  VPINSRQ (X 13) (X 13) (InMem M64 (A 7 184)) (Imm8 1), VMOVQ (X 15) (InMem M64 (A 7 384)),
  VPINSRQ (X 15) (X 15) (InMem M64 (A 7 384)) (Imm8 1), VINSERTI128 (Y 13) (Y 13) (X 15) (Imm8 1),
  VMOVQ (X 14) (InMem M64 (A 7 192)), VPINSRQ (X 14) (X 14) (InMem M64 (A 7 192)) (Imm8 1),
  VMOVQ (X 15) (InMem M64 (A 7 392)), VPINSRQ (X 15) (X 15) (InMem M64 (A 7 392)) (Imm8 1),
  VINSERTI128 (Y 14) (Y 14) (X 15) (Imm8 1)]

/-- A list of instructions, of length 1. -/
def frodo_sponge2_1 : List instruction := [
  CMP (R 9) (Imm8 0)]

/-- A list of instructions, of length 28. -/
def frodo_sponge2_2 : List instruction := [
  VMOVQ (X 15) (InMem M64 (A 2 0)), VPINSRQ (X 15) (X 15) (InMem M64 (A 2 40)) (Imm8 1),
  VPXOR (Y 0) (Y 15) (Y 0), VMOVQ (X 15) (InMem M64 (A 2 8)),
  VPINSRQ (X 15) (X 15) (InMem M64 (A 2 48)) (Imm8 1), VPXOR (Y 1) (Y 15) (Y 1),
  VMOVQ (X 15) (InMem M64 (A 2 16)), VPINSRQ (X 15) (X 15) (InMem M64 (A 2 56)) (Imm8 1),
  VPXOR (Y 2) (Y 15) (Y 2), VMOVQ (X 15) (InMem M64 (A 2 24)),
  VPINSRQ (X 15) (X 15) (InMem M64 (A 2 64)) (Imm8 1), VPXOR (Y 3) (Y 15) (Y 3),
  VMOVQ (X 15) (InMem M64 (A 2 32)), VPINSRQ (X 15) (X 15) (InMem M64 (A 2 72)) (Imm8 1),
  VPXOR (Y 4) (Y 15) (Y 4), VMOVQ (X 15) (InMem M64 (A 2 80)),
  VPINSRQ (X 15) (X 15) (InMem M64 (A 2 120)) (Imm8 1), VPXOR (Y 5) (Y 15) (Y 5),
  VMOVQ (X 15) (InMem M64 (A 2 88)), VPINSRQ (X 15) (X 15) (InMem M64 (A 2 128)) (Imm8 1),
  VPXOR (Y 6) (Y 15) (Y 6), VMOVQ (X 15) (InMem M64 (A 2 96)), VPXOR (Y 7) (Y 15) (Y 7),
  VMOVQ (X 15) (InMem M64 (A 2 104)), VPXOR (Y 8) (Y 8) (Y 15), VMOVQ (X 15) (InMem M64 (A 2 112)),
  VPXOR (Y 9) (Y 9) (Y 15), CMP (R 9) (Imm32 168)]

/-- A list of instructions, of length 10. -/
def frodo_sponge2_3 : List instruction := [
  VPXOR (X 15) (X 15) (X 15), VPINSRQ (X 15) (X 15) (InMem M64 (A 2 136)) (Imm8 1),
  VPXOR (Y 7) (Y 15) (Y 7), VPINSRQ (X 15) (X 15) (InMem M64 (A 2 144)) (Imm8 1),
  VPXOR (Y 8) (Y 8) (Y 15), VPINSRQ (X 15) (X 15) (InMem M64 (A 2 152)) (Imm8 1),
  VPXOR (Y 9) (Y 9) (Y 15), VMOVQ (X 15) (InMem M64 (A 2 160)),
  VPINSRQ (X 15) (X 15) (InMem M64 (A 2 160)) (Imm8 1), VPXOR (Y 10) (Y 10) (Y 15)]

/-- A list of instructions, of length 1. -/
def frodo_sponge2_4 : List instruction := [
  ADD (R 2) (R 9)]

/-- A list of instructions, of length 1. -/
def frodo_sponge2_5 : List instruction := [
  LEA (R 0) (A 6 320)]

/-- A list of instructions, of length 88. -/
def frodo_sponge2_6 : List instruction := [
  VPXORQ (Y 16) (Y 6) (Y 1), VPXORQ (Y 18) (Y 8) (Y 3), VPXORQ (Y 15) (Y 5) (Y 0),
  VPSHUFD (Y 25) (Y 15) (Imm8 0x4e), VPSHUFD (Y 28) (Y 18) (Imm8 0x4e),
  VPTERNLOGQ (Y 28) (Y 18) (Y 13) (Imm8 0x96), VPTERNLOGQ (Y 25) (Y 15) (Y 10) (Imm8 0x96),
  VPSHUFD (Y 26) (Y 16) (Imm8 0x4e), VPTERNLOGQ (Y 26) (Y 16) (Y 11) (Imm8 0x96),
  VPXORQ (Y 19) (Y 9) (Y 4), VPSHUFD (Y 29) (Y 19) (Imm8 0x4e),
  VPTERNLOGQ (Y 29) (Y 19) (Y 14) (Imm8 0x96), VPROLQ (Y 20) (Y 25) (Imm8 1),
  VPROLQ (Y 21) (Y 26) (Imm8 1), VPXORQ (Y 17) (Y 7) (Y 2),
  VPTERNLOGQ (Y 9) (Y 28) (Y 20) (Imm8 0x96), VPTERNLOGQ (Y 0) (Y 29) (Y 21) (Imm8 0x96),
  VPSHUFD (Y 27) (Y 17) (Imm8 0x4e), VPTERNLOGQ (Y 27) (Y 17) (Y 12) (Imm8 0x96),
  VPROLQ (Y 23) (Y 28) (Imm8 1), VPTERNLOGQ (Y 7) (Y 26) (Y 23) (Imm8 0x96),
  VPTERNLOGQ (Y 5) (Y 29) (Y 21) (Imm8 0x96), VPTERNLOGQ (Y 2) (Y 26) (Y 23) (Imm8 0x96),
  VPROLQ (Y 24) (Y 29) (Imm8 1), VPTERNLOGQ (Y 3) (Y 27) (Y 24) (Imm8 0x96),
  VPTERNLOGQ (Y 4) (Y 28) (Y 20) (Imm8 0x96), VPTERNLOGQ (Y 14) (Y 28) (Y 20) (Imm8 0x96),
  VPROLQ (Y 22) (Y 27) (Imm8 1), VPTERNLOGQ (Y 1) (Y 25) (Y 22) (Imm8 0x96),
  VPTERNLOGQ (Y 8) (Y 27) (Y 24) (Imm8 0x96), VPTERNLOGQ (Y 6) (Y 25) (Y 22) (Imm8 0x96),
  VPUNPCKHQDQ (Y 18) (Y 8) (Y 6), VPUNPCKHQDQ (Y 16) (Y 1) (Y 4), VPUNPCKLQDQ (Y 15) (Y 0) (Y 3),
  VPUNPCKLQDQ (Y 17) (Y 7) (Y 5), VPROLVQ (Y 16) (Y 16) (InMem M256 (A 6 32)),
  VPTERNLOGQ (Y 10) (Y 29) (Y 21) (Imm8 0x96), VPUNPCKHQDQ (Y 21) (Y 2) (Y 0),
  VPROLVQ (Y 21) (Y 21) (InMem M256 (A 6 192)), VPROLVQ (Y 15) (Y 15) (InMem M256 (A 6 0)),
  VPROLVQ (Y 17) (Y 17) (InMem M256 (A 6 64)), VPUNPCKLQDQ (Y 20) (Y 1) (Y 4),
  VPROLVQ (Y 1) (Y 18) (InMem M256 (A 6 96)), VPTERNLOGQ (Y 13) (Y 27) (Y 24) (Imm8 0x96),
  VPTERNLOGQ (Y 12) (Y 26) (Y 23) (Imm8 0x96), VPUNPCKHQDQ (Y 23) (Y 9) (Y 7),
  VPUNPCKLQDQ (Y 24) (Y 10) (Y 13), VPTERNLOGQ (Y 11) (Y 25) (Y 22) (Imm8 0x96),
  VPUNPCKLQDQ (Y 22) (Y 8) (Y 6), VPROLVQ (Y 6) (Y 22) (InMem M256 (A 6 224)),
  VPROLVQ (Y 8) (Y 20) (InMem M256 (A 6 160)), VPROLVQ (Y 23) (Y 23) (InMem M256 (A 6 256)),
  VPUNPCKLQDQ (Y 19) (Y 14) (Y 12), VPROLVQ (Y 4) (Y 19) (InMem M256 (A 6 128)),
  VPROLVQ (Y 7) (Y 24) (InMem M256 (A 6 288)), VPXORQ (Y 0) (Y 15) (InMem M256 (A 0 0)),
  VPUNPCKLQDQ (Y 25) (Y 2) (Y 2), VMOVDQA64 (Y 2) (Y 4), VPROLQ (Y 25) (Y 25) (Imm8 62),
  VPUNPCKHQDQ (Y 26) (Y 3) (Y 3), VMOVDQA64 (Y 3) (Y 4), VPTERNLOGQ (Y 3) (Y 1) (Y 15) (Imm8 0xc6),
  VPTERNLOGQ (Y 4) (Y 15) (Y 16) (Imm8 0xd2), VPROLQ (Y 10) (Y 26) (Imm8 55),
  VPTERNLOGQ (Y 0) (Y 16) (Y 17) (Imm8 0xd2), VPTERNLOGQ (Y 2) (Y 17) (Y 1) (Imm8 0x9c),
  VPUNPCKLQDQ (Y 27) (Y 9) (Y 9), VPROLQ (Y 27) (Y 27) (Imm8 39),
  VPTERNLOGQ (Y 1) (Y 16) (Y 17) (Imm8 0x9c), VMOVDQA64 (Y 9) (Y 7),
  VPUNPCKHQDQ (Y 28) (Y 5) (Y 5), VMOVDQA64 (Y 5) (Y 6), VPTERNLOGQ (Y 5) (Y 8) (Y 21) (Imm8 0x9c),
  VPTERNLOGQ (Y 9) (Y 8) (Y 21) (Imm8 0xd2), VPTERNLOGQ (Y 8) (Y 23) (Y 7) (Imm8 0x9c),
  VPTERNLOGQ (Y 7) (Y 6) (Y 23) (Imm8 0x9c), VPTERNLOGQ (Y 6) (Y 21) (Y 23) (Imm8 0xc6),
  VPROLQ (Y 14) (Y 11) (Imm8 2), VMOVDQA64 (Y 13) (Y 14), VPROLQ (Y 11) (Y 28) (Imm8 41),
  VMOVDQA64 (Y 12) (Y 11), VPTERNLOGQ (Y 12) (Y 27) (Y 14) (Imm8 0xc6),
  VPTERNLOGQ (Y 13) (Y 11) (Y 25) (Imm8 0xc6), VPTERNLOGQ (Y 14) (Y 25) (Y 10) (Imm8 0xd2),
  VPTERNLOGQ (Y 11) (Y 10) (Y 27) (Imm8 0x9c), VPTERNLOGQ (Y 10) (Y 25) (Y 27) (Imm8 0xc6),
  ADD (R 0) (Imm8 32), CMP (R 0) (R 11)]

/-- A list of instructions, of length 1. -/
def frodo_sponge2_7 : List instruction := [
  CMP (R 10) (Imm8 0)]

/-- A list of instructions, of length 35. -/
def frodo_sponge2_8 : List instruction := [
  VEXTRACTI128 (X 15) (Y 0) (Imm8 1), VMOVQ (InMem M64 (A 1 0)) (X 15),
  VPUNPCKHQDQ (X 15) (X 15) (X 15), VMOVQ (InMem M64 (A 1 40)) (X 15),
  VEXTRACTI128 (X 15) (Y 1) (Imm8 1), VMOVQ (InMem M64 (A 1 8)) (X 15),
  VPUNPCKHQDQ (X 15) (X 15) (X 15), VMOVQ (InMem M64 (A 1 48)) (X 15),
  VEXTRACTI128 (X 15) (Y 2) (Imm8 1), VMOVQ (InMem M64 (A 1 16)) (X 15),
  VPUNPCKHQDQ (X 15) (X 15) (X 15), VMOVQ (InMem M64 (A 1 56)) (X 15),
  VEXTRACTI128 (X 15) (Y 3) (Imm8 1), VMOVQ (InMem M64 (A 1 24)) (X 15),
  VPUNPCKHQDQ (X 15) (X 15) (X 15), VMOVQ (InMem M64 (A 1 64)) (X 15),
  VEXTRACTI128 (X 15) (Y 4) (Imm8 1), VMOVQ (InMem M64 (A 1 32)) (X 15),
  VPUNPCKHQDQ (X 15) (X 15) (X 15), VMOVQ (InMem M64 (A 1 72)) (X 15),
  VEXTRACTI128 (X 15) (Y 5) (Imm8 1), VMOVQ (InMem M64 (A 1 80)) (X 15),
  VPUNPCKHQDQ (X 15) (X 15) (X 15), VMOVQ (InMem M64 (A 1 120)) (X 15),
  VEXTRACTI128 (X 15) (Y 6) (Imm8 1), VMOVQ (InMem M64 (A 1 88)) (X 15),
  VPUNPCKHQDQ (X 15) (X 15) (X 15), VMOVQ (InMem M64 (A 1 128)) (X 15),
  VEXTRACTI128 (X 15) (Y 7) (Imm8 1), VMOVQ (InMem M64 (A 1 96)) (X 15),
  VEXTRACTI128 (X 15) (Y 8) (Imm8 1), VMOVQ (InMem M64 (A 1 104)) (X 15),
  VEXTRACTI128 (X 15) (Y 9) (Imm8 1), VMOVQ (InMem M64 (A 1 112)) (X 15), CMP (R 10) (Imm32 168)]

/-- A list of instructions, of length 11. -/
def frodo_sponge2_9 : List instruction := [
  VEXTRACTI128 (X 15) (Y 7) (Imm8 1), VPUNPCKHQDQ (X 15) (X 15) (X 15),
  VMOVQ (InMem M64 (A 1 136)) (X 15), VEXTRACTI128 (X 15) (Y 8) (Imm8 1),
  VPUNPCKHQDQ (X 15) (X 15) (X 15), VMOVQ (InMem M64 (A 1 144)) (X 15),
  VEXTRACTI128 (X 15) (Y 9) (Imm8 1), VPUNPCKHQDQ (X 15) (X 15) (X 15),
  VMOVQ (InMem M64 (A 1 152)) (X 15), VEXTRACTI128 (X 15) (Y 10) (Imm8 1),
  VMOVQ (InMem M64 (A 1 160)) (X 15)]

/-- A list of instructions, of length 1. -/
def frodo_sponge2_10 : List instruction := [
  ADD (R 1) (R 10)]

/-- A list of instructions, of length 2. -/
def frodo_sponge2_11 : List instruction := [
  SUB (R 8) (Imm8 1), CMP (R 8) (Imm8 0)]

/-- A list of instructions, of length 85. -/
def frodo_sponge2_12 : List instruction := [
  VMOVQ (InMem M64 (A 7 0)) (X 0), VPUNPCKHQDQ (X 15) (X 0) (X 0),
  VMOVQ (InMem M64 (A 7 40)) (X 15), VEXTRACTI128 (X 15) (Y 0) (Imm8 1),
  VMOVQ (InMem M64 (A 7 200)) (X 15), VPUNPCKHQDQ (X 15) (X 15) (X 15),
  VMOVQ (InMem M64 (A 7 240)) (X 15), VMOVQ (InMem M64 (A 7 8)) (X 1),
  VPUNPCKHQDQ (X 15) (X 1) (X 1), VMOVQ (InMem M64 (A 7 48)) (X 15),
  VEXTRACTI128 (X 15) (Y 1) (Imm8 1), VMOVQ (InMem M64 (A 7 208)) (X 15),
  VPUNPCKHQDQ (X 15) (X 15) (X 15), VMOVQ (InMem M64 (A 7 248)) (X 15),
  VMOVQ (InMem M64 (A 7 16)) (X 2), VPUNPCKHQDQ (X 15) (X 2) (X 2),
  VMOVQ (InMem M64 (A 7 56)) (X 15), VEXTRACTI128 (X 15) (Y 2) (Imm8 1),
  VMOVQ (InMem M64 (A 7 216)) (X 15), VPUNPCKHQDQ (X 15) (X 15) (X 15),
  VMOVQ (InMem M64 (A 7 256)) (X 15), VMOVQ (InMem M64 (A 7 24)) (X 3),
  VPUNPCKHQDQ (X 15) (X 3) (X 3), VMOVQ (InMem M64 (A 7 64)) (X 15),
  VEXTRACTI128 (X 15) (Y 3) (Imm8 1), VMOVQ (InMem M64 (A 7 224)) (X 15),
  VPUNPCKHQDQ (X 15) (X 15) (X 15), VMOVQ (InMem M64 (A 7 264)) (X 15),
  VMOVQ (InMem M64 (A 7 32)) (X 4), VPUNPCKHQDQ (X 15) (X 4) (X 4),
  VMOVQ (InMem M64 (A 7 72)) (X 15), VEXTRACTI128 (X 15) (Y 4) (Imm8 1),
  VMOVQ (InMem M64 (A 7 232)) (X 15), VPUNPCKHQDQ (X 15) (X 15) (X 15),
  VMOVQ (InMem M64 (A 7 272)) (X 15), VMOVQ (InMem M64 (A 7 80)) (X 5),
  VPUNPCKHQDQ (X 15) (X 5) (X 5), VMOVQ (InMem M64 (A 7 120)) (X 15),
  VEXTRACTI128 (X 15) (Y 5) (Imm8 1), VMOVQ (InMem M64 (A 7 280)) (X 15),
  VPUNPCKHQDQ (X 15) (X 15) (X 15), VMOVQ (InMem M64 (A 7 320)) (X 15),
  VMOVQ (InMem M64 (A 7 88)) (X 6), VPUNPCKHQDQ (X 15) (X 6) (X 6),
  VMOVQ (InMem M64 (A 7 128)) (X 15), VEXTRACTI128 (X 15) (Y 6) (Imm8 1),
  VMOVQ (InMem M64 (A 7 288)) (X 15), VPUNPCKHQDQ (X 15) (X 15) (X 15),
  VMOVQ (InMem M64 (A 7 328)) (X 15), VMOVQ (InMem M64 (A 7 96)) (X 7),
  VPUNPCKHQDQ (X 15) (X 7) (X 7), VMOVQ (InMem M64 (A 7 136)) (X 15),
  VEXTRACTI128 (X 15) (Y 7) (Imm8 1), VMOVQ (InMem M64 (A 7 296)) (X 15),
  VPUNPCKHQDQ (X 15) (X 15) (X 15), VMOVQ (InMem M64 (A 7 336)) (X 15),
  VMOVQ (InMem M64 (A 7 104)) (X 8), VPUNPCKHQDQ (X 15) (X 8) (X 8),
  VMOVQ (InMem M64 (A 7 144)) (X 15), VEXTRACTI128 (X 15) (Y 8) (Imm8 1),
  VMOVQ (InMem M64 (A 7 304)) (X 15), VPUNPCKHQDQ (X 15) (X 15) (X 15),
  VMOVQ (InMem M64 (A 7 344)) (X 15), VMOVQ (InMem M64 (A 7 112)) (X 9),
  VPUNPCKHQDQ (X 15) (X 9) (X 9), VMOVQ (InMem M64 (A 7 152)) (X 15),
  VEXTRACTI128 (X 15) (Y 9) (Imm8 1), VMOVQ (InMem M64 (A 7 312)) (X 15),
  VPUNPCKHQDQ (X 15) (X 15) (X 15), VMOVQ (InMem M64 (A 7 352)) (X 15),
  VMOVQ (InMem M64 (A 7 160)) (X 10), VEXTRACTI128 (X 15) (Y 10) (Imm8 1),
  VMOVQ (InMem M64 (A 7 360)) (X 15), VMOVQ (InMem M64 (A 7 168)) (X 11),
  VEXTRACTI128 (X 15) (Y 11) (Imm8 1), VMOVQ (InMem M64 (A 7 368)) (X 15),
  VMOVQ (InMem M64 (A 7 176)) (X 12), VEXTRACTI128 (X 15) (Y 12) (Imm8 1),
  VMOVQ (InMem M64 (A 7 376)) (X 15), VMOVQ (InMem M64 (A 7 184)) (X 13),
  VEXTRACTI128 (X 15) (Y 13) (Imm8 1), VMOVQ (InMem M64 (A 7 384)) (X 15),
  VMOVQ (InMem M64 (A 7 192)) (X 14), VEXTRACTI128 (X 15) (Y 14) (Imm8 1),
  VMOVQ (InMem M64 (A 7 392)) (X 15)]

/-- The code between the landing pad and the return. -/
def frodo_sponge2_prog : prog :=
  .seq (.run frodo_sponge2_0) <|
  .seq (.loop 602 1721 <|
    .seq (.run frodo_sponge2_1) <|
    .seq (.skip false 612 839 <|
      .seq (.run frodo_sponge2_2) <|
      .seq (.skip true 764 836 <|
        .run frodo_sponge2_3) <|
      .run frodo_sponge2_4) <|
    .seq (.run frodo_sponge2_5) <|
    .seq (.loop 846 1432 <|
      .run frodo_sponge2_6) <|
    .seq (.run frodo_sponge2_7) <|
    .seq (.skip false 1442 1707 <|
      .seq (.run frodo_sponge2_8) <|
      .seq (.skip true 1633 1704 <|
        .run frodo_sponge2_9) <|
      .run frodo_sponge2_10) <|
    .run frodo_sponge2_11) <|
  .seq (.run frodo_sponge2_12) <|
  .run frodo_leave_evex

/-- The code is the program, and the stack pointer and the arguments decide its addresses and
its jumps. -/
theorem frodo_sponge2_ok :
    routine_ok frodo_sponge2_tmc frodo_sponge2_prog 2353 6 = true := by
  decide +kernel

end FrodoAsm.X86
