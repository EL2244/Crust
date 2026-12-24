import Gen.X86.Sha3KeccakF1600X1Scalar
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `sha3_keccak_f1600_x1_scalar`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- A list of instructions, of length 2. -/
def frodo_scalar_enter : List instruction := [
  SUB (R 4) (Imm32 256), LEA (R 0) (A 6 192)]

/-- A list of instructions, of length 11. -/
def frodo_scalar_load : List instruction := [
  MOV (R 0) (InMem M64 (A 7 32)), MOV (R 3) (InMem M64 (A 7 88)), MOV (R 1) (InMem M64 (A 7 136)),
  MOV (R 2) (InMem M64 (A 7 160)), MOV (R 5) (InMem M64 (A 7 184)),
  MOV (R 8) (InMem M64 (A 7 192)), MOV (R 9) (InMem M64 (A 7 40)), MOV (R 10) (InMem M64 (A 7 48)),
  MOV (R 11) (InMem M64 (A 7 56)), MOV (R 12) (InMem M64 (A 7 64)),
  MOV (R 13) (InMem M64 (A 7 72))]

/-- A list of instructions, of length 163. -/
def frodo_scalar_even : List instruction := [
  XOR (R 9) (InMem M64 (A 7 120)), XOR (R 10) (InMem M64 (A 7 128)), XOR (R 11) (R 1),
  XOR (R 12) (InMem M64 (A 7 144)), XOR (R 13) (InMem M64 (A 7 152)),
  XOR (R 9) (InMem M64 (A 7 0)), XOR (R 10) (InMem M64 (A 7 8)), XOR (R 11) (InMem M64 (A 7 16)),
  XOR (R 12) (InMem M64 (A 7 24)), XOR (R 13) (R 0), XOR (R 9) (InMem M64 (A 7 80)),
  XOR (R 10) (R 3), XOR (R 11) (InMem M64 (A 7 96)), XOR (R 12) (InMem M64 (A 7 104)),
  XOR (R 13) (InMem M64 (A 7 112)), XOR (R 9) (R 2), XOR (R 10) (InMem M64 (A 7 168)),
  XOR (R 11) (InMem M64 (A 7 176)), XOR (R 12) (R 5), XOR (R 13) (R 8),
  RORX (R 15) (R 12) (Imm8 63), XOR (R 15) (R 10), RORX (R 10) (R 10) (Imm8 63), XOR (R 10) (R 13),
  RORX (R 13) (R 13) (Imm8 63), XOR (R 13) (R 11), RORX (R 11) (R 11) (Imm8 63), XOR (R 11) (R 9),
  RORX (R 9) (R 9) (Imm8 63), XOR (R 9) (R 12), XOR (R 0) (R 9), RORX (R 0) (R 0) (Imm8 37),
  MOV (R 14) (InMem M64 (A 7 40)), XOR (R 14) (R 10), RORX (R 14) (R 14) (Imm8 28),
  XOR (R 3) (R 11), RORX (R 3) (R 3) (Imm8 54), XOR (R 1) (R 15), RORX (R 12) (R 1) (Imm8 49),
  XOR (R 5) (R 13), RORX (R 1) (R 5) (Imm8 8), ANDN (R 5) (R 14) (R 3), XOR (R 5) (R 0),
  MOV (InMem M64 (A 4 176)) (R 5), ANDN (R 5) (R 0) (R 14), XOR (R 5) (R 1),
  MOV (InMem M64 (A 4 208)) (R 5), ANDN (R 0) (R 1) (R 0), XOR (R 0) (R 12),
  MOV (InMem M64 (A 4 200)) (R 0), ANDN (R 1) (R 12) (R 1), XOR (R 1) (R 3),
  ANDN (R 0) (R 3) (R 12), XOR (R 0) (R 14), MOV (InMem M64 (A 4 184)) (R 0),
  MOV (R 14) (InMem M64 (A 7 0)), XOR (R 14) (R 10), MOV (R 0) (InMem M64 (A 7 48)),
  XOR (R 0) (R 11), RORX (R 3) (R 0) (Imm8 20), XOR (R 8) (R 9), RORX (R 8) (R 8) (Imm8 50),
  ANDN (R 0) (R 14) (R 3), XOR (R 0) (R 8), MOV (R 5) (InMem M64 (A 7 144)), XOR (R 5) (R 13),
  RORX (R 5) (R 5) (Imm8 43), ANDN (R 12) (R 8) (R 14), XOR (R 12) (R 5),
  MOV (InMem M64 (A 4 80)) (R 12), MOV (R 12) (InMem M64 (A 7 96)), XOR (R 12) (R 15),
  RORX (R 12) (R 12) (Imm8 21), ANDN (R 8) (R 5) (R 8), XOR (R 8) (R 12),
  MOV (InMem M64 (A 4 72)) (R 8), ANDN (R 8) (R 12) (R 5), XOR (R 8) (R 3),
  MOV (InMem M64 (A 4 64)) (R 8), ANDN (R 3) (R 3) (R 12), XOR (R 3) (R 14),
  XOR (R 3) (InMem M64 (A 6 0)), MOV (InMem M64 (A 4 56)) (R 3), XOR (R 2) (R 10),
  RORX (R 14) (R 2) (Imm8 46), MOV (R 3) (InMem M64 (A 7 8)), XOR (R 3) (R 11),
  RORX (R 3) (R 3) (Imm8 63), MOV (R 8) (InMem M64 (A 7 56)), XOR (R 8) (R 15),
  RORX (R 8) (R 8) (Imm8 58), MOV (R 2) (InMem M64 (A 7 104)), XOR (R 2) (R 13),
  RORX (R 2) (R 2) (Imm8 39), MOV (R 5) (InMem M64 (A 7 152)), XOR (R 5) (R 9),
  RORX (R 5) (R 5) (Imm8 56), ANDN (R 12) (R 3) (R 8), XOR (R 12) (R 14),
  MOV (InMem M64 (A 4 168)) (R 12), ANDN (R 12) (R 14) (R 3), XOR (R 12) (R 5),
  MOV (InMem M64 (A 4 160)) (R 12), ANDN (R 14) (R 5) (R 14), XOR (R 14) (R 2),
  MOV (InMem M64 (A 4 152)) (R 14), ANDN (R 14) (R 2) (R 5), XOR (R 14) (R 8),
  ANDN (R 8) (R 8) (R 2), XOR (R 8) (R 3), MOV (InMem M64 (A 4 136)) (R 8),
  MOV (R 3) (InMem M64 (A 7 120)), XOR (R 3) (R 10), RORX (R 5) (R 3) (Imm8 23),
  MOV (R 3) (InMem M64 (A 7 168)), XOR (R 3) (R 11), RORX (R 2) (R 3) (Imm8 62),
  MOV (R 3) (InMem M64 (A 7 112)), XOR (R 3) (R 9), RORX (R 3) (R 3) (Imm8 25),
  ANDN (R 8) (R 5) (R 2), XOR (R 8) (R 3), MOV (InMem M64 (A 4 232)) (R 8),
  MOV (R 8) (InMem M64 (A 7 64)), XOR (R 8) (R 13), RORX (R 8) (R 8) (Imm8 9),
  ANDN (R 12) (R 3) (R 5), XOR (R 12) (R 8), MOV (InMem M64 (A 4 224)) (R 12),
  MOV (R 12) (InMem M64 (A 7 16)), XOR (R 12) (R 15), RORX (R 12) (R 12) (Imm8 2),
  ANDN (R 3) (R 8) (R 3), XOR (R 3) (R 12), ANDN (R 8) (R 12) (R 8), XOR (R 8) (R 2),
  ANDN (R 2) (R 2) (R 12), XOR (R 2) (R 5), XOR (R 10) (InMem M64 (A 7 80)),
  RORX (R 10) (R 10) (Imm8 61), XOR (R 11) (InMem M64 (A 7 128)), RORX (R 11) (R 11) (Imm8 19),
  XOR (R 9) (InMem M64 (A 7 72)), RORX (R 9) (R 9) (Imm8 44), ANDN (R 5) (R 10) (R 11),
  XOR (R 5) (R 9), MOV (InMem M64 (A 4 104)) (R 5), XOR (R 13) (InMem M64 (A 7 24)),
  RORX (R 12) (R 13) (Imm8 36), ANDN (R 13) (R 9) (R 10), XOR (R 13) (R 12),
  MOV (InMem M64 (A 4 96)) (R 13), XOR (R 15) (InMem M64 (A 7 176)), RORX (R 15) (R 15) (Imm8 3),
  ANDN (R 9) (R 12) (R 9), XOR (R 9) (R 15), MOV (InMem M64 (A 4 128)) (R 9),
  ANDN (R 12) (R 15) (R 12), XOR (R 12) (R 11), MOV (InMem M64 (A 4 120)) (R 12),
  ANDN (R 15) (R 11) (R 15), XOR (R 15) (R 10), MOV (InMem M64 (A 4 112)) (R 15)]

/-- A list of instructions, of length 163. -/
def frodo_scalar_odd : List instruction := [
  XOR (R 13) (InMem M64 (A 4 176)), XOR (R 5) (InMem M64 (A 4 184)), XOR (R 15) (R 1),
  XOR (R 12) (InMem M64 (A 4 200)), XOR (R 9) (InMem M64 (A 4 208)),
  XOR (R 13) (InMem M64 (A 4 56)), XOR (R 5) (InMem M64 (A 4 64)), XOR (R 15) (InMem M64 (A 4 72)),
  XOR (R 12) (InMem M64 (A 4 80)), XOR (R 9) (R 0), XOR (R 13) (InMem M64 (A 4 136)),
  XOR (R 5) (R 14), XOR (R 15) (InMem M64 (A 4 152)), XOR (R 12) (InMem M64 (A 4 160)),
  XOR (R 9) (InMem M64 (A 4 168)), XOR (R 13) (R 3), XOR (R 5) (InMem M64 (A 4 224)),
  XOR (R 15) (InMem M64 (A 4 232)), XOR (R 12) (R 2), XOR (R 9) (R 8),
  RORX (R 11) (R 12) (Imm8 63), XOR (R 11) (R 5), RORX (R 10) (R 5) (Imm8 63), XOR (R 10) (R 9),
  RORX (R 9) (R 9) (Imm8 63), XOR (R 9) (R 15), RORX (R 15) (R 15) (Imm8 63), XOR (R 15) (R 13),
  RORX (R 13) (R 13) (Imm8 63), XOR (R 13) (R 12), XOR (R 0) (R 13), RORX (R 0) (R 0) (Imm8 37),
  MOV (R 5) (InMem M64 (A 4 96)), XOR (R 5) (R 10), RORX (R 5) (R 5) (Imm8 28), XOR (R 14) (R 15),
  RORX (R 12) (R 14) (Imm8 54), XOR (R 1) (R 11), RORX (R 14) (R 1) (Imm8 49), XOR (R 2) (R 9),
  RORX (R 1) (R 2) (Imm8 8), ANDN (R 2) (R 5) (R 12), XOR (R 2) (R 0),
  MOV (InMem M64 (A 7 120)) (R 2), ANDN (R 2) (R 0) (R 5), XOR (R 2) (R 1),
  MOV (InMem M64 (A 7 152)) (R 2), ANDN (R 0) (R 1) (R 0), XOR (R 0) (R 14),
  MOV (InMem M64 (A 7 144)) (R 0), ANDN (R 1) (R 14) (R 1), XOR (R 1) (R 12),
  ANDN (R 0) (R 12) (R 14), XOR (R 0) (R 5), MOV (InMem M64 (A 7 128)) (R 0),
  MOV (R 2) (InMem M64 (A 4 56)), XOR (R 2) (R 10), MOV (R 0) (InMem M64 (A 4 104)),
  XOR (R 0) (R 15), RORX (R 5) (R 0) (Imm8 20), XOR (R 8) (R 13), RORX (R 8) (R 8) (Imm8 50),
  ANDN (R 0) (R 2) (R 5), XOR (R 0) (R 8), MOV (R 12) (InMem M64 (A 4 200)), XOR (R 12) (R 9),
  RORX (R 12) (R 12) (Imm8 43), ANDN (R 14) (R 8) (R 2), XOR (R 14) (R 12),
  MOV (InMem M64 (A 7 24)) (R 14), MOV (R 14) (InMem M64 (A 4 152)), XOR (R 14) (R 11),
  RORX (R 14) (R 14) (Imm8 21), ANDN (R 8) (R 12) (R 8), XOR (R 8) (R 14),
  MOV (InMem M64 (A 7 16)) (R 8), ANDN (R 8) (R 14) (R 12), XOR (R 8) (R 5),
  MOV (InMem M64 (A 7 8)) (R 8), ANDN (R 8) (R 5) (R 14), XOR (R 8) (R 2),
  XOR (R 8) (InMem M64 (A 6 8)), MOV (InMem M64 (A 7 0)) (R 8), XOR (R 3) (R 10),
  RORX (R 3) (R 3) (Imm8 46), MOV (R 2) (InMem M64 (A 4 64)), XOR (R 2) (R 15),
  RORX (R 2) (R 2) (Imm8 63), MOV (R 8) (InMem M64 (A 4 112)), XOR (R 8) (R 11),
  RORX (R 8) (R 8) (Imm8 58), MOV (R 5) (InMem M64 (A 4 160)), XOR (R 5) (R 9),
  RORX (R 5) (R 5) (Imm8 39), MOV (R 12) (InMem M64 (A 4 208)), XOR (R 12) (R 13),
  RORX (R 12) (R 12) (Imm8 56), ANDN (R 14) (R 2) (R 8), XOR (R 14) (R 3),
  MOV (InMem M64 (A 7 112)) (R 14), ANDN (R 14) (R 3) (R 2), XOR (R 14) (R 12),
  MOV (InMem M64 (A 7 104)) (R 14), ANDN (R 3) (R 12) (R 3), XOR (R 3) (R 5),
  MOV (InMem M64 (A 7 96)) (R 3), ANDN (R 3) (R 5) (R 12), XOR (R 3) (R 8), ANDN (R 8) (R 8) (R 5),
  XOR (R 8) (R 2), MOV (InMem M64 (A 7 80)) (R 8), MOV (R 2) (InMem M64 (A 4 176)),
  XOR (R 2) (R 10), RORX (R 12) (R 2) (Imm8 23), MOV (R 2) (InMem M64 (A 4 224)), XOR (R 2) (R 15),
  RORX (R 5) (R 2) (Imm8 62), MOV (R 2) (InMem M64 (A 4 168)), XOR (R 2) (R 13),
  RORX (R 2) (R 2) (Imm8 25), ANDN (R 8) (R 12) (R 5), XOR (R 8) (R 2),
  MOV (InMem M64 (A 7 176)) (R 8), MOV (R 8) (InMem M64 (A 4 120)), XOR (R 8) (R 9),
  RORX (R 8) (R 8) (Imm8 9), ANDN (R 14) (R 2) (R 12), XOR (R 14) (R 8),
  MOV (InMem M64 (A 7 168)) (R 14), MOV (R 14) (InMem M64 (A 4 72)), XOR (R 14) (R 11),
  RORX (R 14) (R 14) (Imm8 2), ANDN (R 2) (R 8) (R 2), XOR (R 2) (R 14), ANDN (R 8) (R 14) (R 8),
  XOR (R 8) (R 5), ANDN (R 5) (R 5) (R 14), XOR (R 5) (R 12), XOR (R 10) (InMem M64 (A 4 136)),
  RORX (R 14) (R 10) (Imm8 61), XOR (R 15) (InMem M64 (A 4 184)), RORX (R 15) (R 15) (Imm8 19),
  XOR (R 13) (InMem M64 (A 4 128)), RORX (R 13) (R 13) (Imm8 44), ANDN (R 10) (R 14) (R 15),
  XOR (R 10) (R 13), MOV (InMem M64 (A 7 48)) (R 10), XOR (R 9) (InMem M64 (A 4 80)),
  RORX (R 12) (R 9) (Imm8 36), ANDN (R 9) (R 13) (R 14), XOR (R 9) (R 12),
  MOV (InMem M64 (A 7 40)) (R 9), XOR (R 11) (InMem M64 (A 4 232)), RORX (R 11) (R 11) (Imm8 3),
  ANDN (R 13) (R 12) (R 13), XOR (R 13) (R 11), MOV (InMem M64 (A 7 72)) (R 13),
  ANDN (R 12) (R 11) (R 12), XOR (R 12) (R 15), MOV (InMem M64 (A 7 64)) (R 12),
  ANDN (R 11) (R 15) (R 11), XOR (R 11) (R 14), MOV (InMem M64 (A 7 56)) (R 11)]

/-- A list of instructions, of length 2. -/
def frodo_scalar_count : List instruction := [
  ADD (R 6) (Imm8 16), CMP (R 6) (R 15)]

/-- A list of instructions, of length 6. -/
def frodo_scalar_store : List instruction := [
  MOV (InMem M64 (A 7 32)) (R 0), MOV (InMem M64 (A 7 88)) (R 3), MOV (InMem M64 (A 7 136)) (R 1),
  MOV (InMem M64 (A 7 160)) (R 2), MOV (InMem M64 (A 7 184)) (R 5),
  MOV (InMem M64 (A 7 192)) (R 8)]

/-- A list of instructions, of length 1. -/
def frodo_scalar_leave : List instruction := [
  ADD (R 4) (Imm32 256)]

/-- The code between the landing pad and the return. -/
def sha3_keccak_f1600_x1_scalar_prog : prog :=
  .seq (.run frodo_scalar_enter) <|
  .seq (.put 0 0) <|
  .seq (.put 1 3) <|
  .seq (.put 2 5) <|
  .seq (.put 3 12) <|
  .seq (.put 4 13) <|
  .seq (.put 5 14) <|
  .seq (.put 6 15) <|
  .seq (.run frodo_scalar_load) <|
  .seq (.loop 104 1675 <|
    .seq (.run frodo_scalar_even) <|
    .seq (.run frodo_scalar_odd) <|
    .seq (.get 15 0 0) <|
    .run frodo_scalar_count) <|
  .seq (.run frodo_scalar_store) <|
  .seq (.get 3 1 0) <|
  .seq (.get 5 2 0) <|
  .seq (.get 12 3 0) <|
  .seq (.get 13 4 0) <|
  .seq (.get 14 5 0) <|
  .seq (.get 15 6 0) <|
  .run frodo_scalar_leave

/-- The code is the program, and the stack pointer and the arguments decide its addresses and
its jumps. -/
theorem sha3_keccak_f1600_x1_scalar_ok :
    routine_ok sha3_keccak_f1600_x1_scalar_tmc sha3_keccak_f1600_x1_scalar_prog 1790 2 = true := by
  decide +kernel

end FrodoAsm.X86
