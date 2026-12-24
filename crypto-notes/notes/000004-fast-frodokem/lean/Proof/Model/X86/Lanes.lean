import Proof.Model.Word

/-! # What vector instructions compute in a lane of 128 bits -/

namespace FrodoAsm.X86

/-- The bits of `a` where `s` has ones, and those of `b` where it has zeros. -/
def choose_bits {n : Nat} (s a b : BitVec n) : BitVec n := s &&& a ||| ~~~s &&& b

/-- The word whose bit `i` is bit `4 d + 2 s1 + s2` of `imm`, for `d`, `s1` and `s2` the bit `i`
of `x`, of `y` and of `z`. The first word chooses a half of the eight rows of the table, the
second a pair in it and the third a row. -/
def truth_table {n : Nat} (imm : BitVec 8) (x y z : BitVec n) : BitVec n :=
  let row (r : Nat) : BitVec n := BitVec.fill n (imm.getLsbD r)
  let pair (r : Nat) : BitVec n := choose_bits z (row (r + 1)) (row r)
  let quad (r : Nat) : BitVec n := choose_bits y (pair (r + 2)) (pair r)
  choose_bits x (quad 4) (quad 0)

theorem getLsbD_truth_table {n : Nat} (imm : BitVec 8) (x y z : BitVec n) (i : Nat) :
    (truth_table imm x y z).getLsbD i = (decide (i < n) && imm.getLsbD
      (4 * (x.getLsbD i).toNat + 2 * (y.getLsbD i).toNat + (z.getLsbD i).toNat)) := by
  by_cases h : i < n
  · simp only [truth_table, choose_bits, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_fill, h, decide_true, Bool.true_and, Bool.and_true]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;>
      simp [-BitVec.getLsbD_eq_getElem]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false h, Bool.false_and]

/-- `f` of each 128-bit lane of two vectors: four lanes at 512 bits, two at 256 bits, and one at any
other width. -/
def lanes128 (f : BitVec 128 → BitVec 128 → BitVec 128) {n : Nat} (x y : BitVec n) : BitVec n :=
  if n = 512 then both4 f x y
  else if n = 256 then both2 f x y
  else zero_ext (f (zero_ext x) (zero_ext y))

/-- The sums of the 16-bit fields. -/
def paddw (x y : BitVec 128) : BitVec 128 :=
  both8 ((· + ·) : BitVec 16 → BitVec 16 → BitVec 16) x y

/-- The sums of the 32-bit fields. -/
def paddd (x y : BitVec 128) : BitVec 128 :=
  both4 ((· + ·) : BitVec 32 → BitVec 32 → BitVec 32) x y

/-- The differences of the 16-bit fields. -/
def psubw (x y : BitVec 128) : BitVec 128 :=
  both8 ((· - ·) : BitVec 16 → BitVec 16 → BitVec 16) x y

/-- The low 16-bit halves and the high halves are multiplied as signed numbers, and the two products
are added modulo `2 ^ 32`. -/
def madd32 (a b : BitVec 32) : BitVec 32 :=
  let half := fun (z : BitVec 32) (p : Nat) => (sign_ext (bits_at z p 16 : BitVec 16) : BitVec 32)
  half a 0 * half b 0 + half a 16 * half b 16

/-- `madd32` of the 32-bit fields. -/
def pmaddwd (x y : BitVec 128) : BitVec 128 := both4 madd32 x y

/-- Ones in each 16-bit field where that of `x` is the greater as a signed number, and zeros in the
others. -/
def pcmpgtw (x y : BitVec 128) : BitVec 128 :=
  of_lanes 8 fun j =>
    BitVec.fill 16 (BitVec.slt (bits_at y (16 * j) 16 : BitVec 16) (bits_at x (16 * j) 16))

theorem bits_at_pcmpgtw (x y : BitVec 128) {j : Nat} (h : j < 8) :
    (bits_at (pcmpgtw x y) (16 * j) 16 : BitVec 16) =
      if (bits_at y (16 * j) 16 : BitVec 16).toInt < (bits_at x (16 * j) 16 : BitVec 16).toInt
      then 0xffff else 0 := by
  rw [pcmpgtw, bits_at_of_lanes 8 _ (by decide) j h, BitVec.slt]
  split <;> simp only [*, decide_true, decide_false] <;> rfl

/-- The four 16-bit fields from bit `p` of `x` and of `y` in turn, that of `x` the lower. -/
def punpckwd (p : Nat) (x y : BitVec 128) : BitVec 128 :=
  let pair := fun i : Nat =>
    (glue (bits_at y (p + 16 * i) 16 : BitVec 16)
      (bits_at x (p + 16 * i) 16 : BitVec 16) : BitVec 32)
  glue (glue (pair 3) (pair 2) : BitVec 64) (glue (pair 1) (pair 0) : BitVec 64)

/-- The two 32-bit fields from bit `p` of `x` and of `y` in turn, that of `x` the lower. -/
def punpckdq (p : Nat) (x y : BitVec 128) : BitVec 128 :=
  let pair := fun i : Nat =>
    (glue (bits_at y (p + 32 * i) 32 : BitVec 32)
      (bits_at x (p + 32 * i) 32 : BitVec 32) : BitVec 64)
  glue (pair 1) (pair 0)

/-- The ways in which the bits of an element move: up, down under zeros, down under copies of the
top bit, and up with the bits that leave at the top entering at the bottom. -/
inductive bit_move where
  | up | down | down_signed | around

/-- An element whose bits move by `k` places. A count from the width of the element leaves zero
after `up` and `down`. -/
def bit_move.apply {w : Nat} (a : BitVec w) (k : Nat) : bit_move → BitVec w
  | up => if k < w then a <<< k else 0#w
  | down => if k < w then a >>> k else 0#w
  | down_signed => a.sshiftRight k
  | around => a.rotateLeft k

theorem bit_move.apply_up {w : Nat} (a : BitVec w) (k : Nat) : apply a k up = a <<< k := by
  rw [apply]
  split
  · rfl
  · exact (BitVec.shiftLeft_eq_zero (by omega)).symm

theorem bit_move.apply_down {w : Nat} (a : BitVec w) (k : Nat) : apply a k down = a >>> k := by
  rw [apply]
  split
  · rfl
  · exact (BitVec.ushiftRight_eq_zero (by omega)).symm

/-- Element `j` of `w` bits is that of `x` with its bits moved by `count j` places. -/
def move_elements (w : Nat) (m : bit_move) (count : Nat → Nat) (x : BitVec 128) : BitVec 128 :=
  of_lanes (128 / w) fun j => m.apply (bits_at x (w * j) w : BitVec w) (count j)

theorem bits_at_move_elements (w : Nat) (m : bit_move) (count : Nat → Nat) (x : BitVec 128)
    {j : Nat} (h : j < 128 / w) :
    (bits_at (move_elements w m count x) (w * j) w : BitVec w) =
      m.apply (bits_at x (w * j) w) (count j) :=
  bits_at_of_lanes _ _ (Nat.div_mul_le_self 128 w) j h

/-- The count that the 64-bit field `j` holds. -/
def count64 (y : BitVec 128) (j : Nat) : Nat := (bits_at y (64 * j) 64 : BitVec 64).toNat

/-- Each 64-bit field rotated left by `k`. -/
def prolq (k : Nat) (x : BitVec 128) : BitVec 128 :=
  move_elements 64 .around (fun _ => k) x

/-- Each 64-bit field of `x` rotated left by the same field of `y` modulo 64. -/
def prolvq (x y : BitVec 128) : BitVec 128 :=
  move_elements 64 .around (count64 y · % 64) x

/-- Each 64-bit field of `x` shifted left by the same field of `y`, and zero from a count of 64. -/
def psllvq (x y : BitVec 128) : BitVec 128 :=
  move_elements 64 .up (count64 y) x

/-- Each 64-bit field of `x` shifted right by the same field of `y`, and zero from a count of 64. -/
def psrlvq (x y : BitVec 128) : BitVec 128 :=
  move_elements 64 .down (count64 y) x

/-- Each 32-bit field shifted left by `k`. -/
def pslld (k : Nat) (x : BitVec 128) : BitVec 128 :=
  move_elements 32 .up (fun _ => k) x

/-- Each 32-bit field shifted right by `k`, with zeros from the top. -/
def psrld (k : Nat) (x : BitVec 128) : BitVec 128 :=
  move_elements 32 .down (fun _ => k) x

/-- Each 32-bit field is the field of `x` that two bits of `imm` select, the low two bits for the
low field. -/
def pshufd (imm : BitVec 8) (x : BitVec 128) : BitVec 128 :=
  of_lanes 4 fun j => (bits_at x (32 * (imm.toNat >>> (2 * j) % 4)) 32 : BitVec 32)

/-- Each 16-bit field is a field of `x` or of `y`. The same field of `ix` has its number in its low
bits, modulo the number of fields, and in the bit above them whether it is of `y`. -/
def permi2w {n : Nat} (ix x y : BitVec n) : BitVec n :=
  lanes128
    (fun a _ => each8
      (fun i : BitVec 16 =>
        (bits_at (if i.toNat / (n / 16) % 2 = 1 then y else x) (16 * (i.toNat % (n / 16))) 16 :
          BitVec 16)) a) ix ix

/-- The 128-bit lanes that `imm` selects. At 512 bits two bits select each lane, of `x` for the low
two and of `y` for the high two. At any other width bit 0 selects the lane of `x` that is the low
lane, and bit 1 the lane of `y` that is the high lane. -/
def shufi64x2 (imm : BitVec 8) {n : Nat} (x y : BitVec n) : BitVec n :=
  let b := if n = 512 then 2 else 1
  of_lanes (2 * b) fun j =>
    (bits_at (if j < b then x else y) (128 * (imm.toNat >>> (b * j) % 2 ^ b)) 128 : BitVec 128)

end FrodoAsm.X86
