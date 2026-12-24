import Lang.KeccakProg
import Lang.KeccakMath
import Lang.Arrays
/-! Keccak-f in the form of the procedures. -/
namespace MlDsa.Lang.Kp
open _root_.Keccak hiding rotl St bits

theorem size_lanes (g : Nat → Nat → Nat) : (lanes g).size = 25 := Array.size_ofFn
theorem rd_lanes (g : Nat → Nat → Nat) {i : Nat} (h : i < 25) : rd (lanes g) i = g (i % 5) (i / 5) := by
  simp [rd, lanes, Array.getD, h]
theorem lane_eq (A : Vec) (x y : Nat) : lane A x y = rd A (x % 5 + 5 * (y % 5)) := rfl
theorem lane_lanes (g : Nat → Nat → Nat) (x y : Nat) : lane (lanes g) x y = g (x % 5) (y % 5) := by
  rw [lane_eq, rd_lanes _ (by omega)]; congr 1 <;> omega
theorem size_round (A : Vec) (i : Nat) : (round A i).size = 25 := by unfold round iota; exact size_lanes _
theorem offsets_eq : offsets = #[0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14] := by decide +kernel

/-- The lanes after one round with constant k. -/
def roundList (a : Vec) (k : Nat) : List Nat :=
  let c0 := rd a 0 ^^^ rd a 5 ^^^ rd a 10 ^^^ rd a 15 ^^^ rd a 20
  let c1 := rd a 1 ^^^ rd a 6 ^^^ rd a 11 ^^^ rd a 16 ^^^ rd a 21
  let c2 := rd a 2 ^^^ rd a 7 ^^^ rd a 12 ^^^ rd a 17 ^^^ rd a 22
  let c3 := rd a 3 ^^^ rd a 8 ^^^ rd a 13 ^^^ rd a 18 ^^^ rd a 23
  let c4 := rd a 4 ^^^ rd a 9 ^^^ rd a 14 ^^^ rd a 19 ^^^ rd a 24
  let d0 := c4 ^^^ rotl .u64 c1 1
  let d1 := c0 ^^^ rotl .u64 c2 1
  let d2 := c1 ^^^ rotl .u64 c3 1
  let d3 := c2 ^^^ rotl .u64 c4 1
  let d4 := c3 ^^^ rotl .u64 c0 1
  let b0 := rotl .u64 (rd a 0 ^^^ d0) 0
  let b1 := rotl .u64 (rd a 6 ^^^ d1) 44
  let b2 := rotl .u64 (rd a 12 ^^^ d2) 43
  let b3 := rotl .u64 (rd a 18 ^^^ d3) 21
  let b4 := rotl .u64 (rd a 24 ^^^ d4) 14
  let b5 := rotl .u64 (rd a 3 ^^^ d3) 28
  let b6 := rotl .u64 (rd a 9 ^^^ d4) 20
  let b7 := rotl .u64 (rd a 10 ^^^ d0) 3
  let b8 := rotl .u64 (rd a 16 ^^^ d1) 45
  let b9 := rotl .u64 (rd a 22 ^^^ d2) 61
  let b10 := rotl .u64 (rd a 1 ^^^ d1) 1
  let b11 := rotl .u64 (rd a 7 ^^^ d2) 6
  let b12 := rotl .u64 (rd a 13 ^^^ d3) 25
  let b13 := rotl .u64 (rd a 19 ^^^ d4) 8
  let b14 := rotl .u64 (rd a 20 ^^^ d0) 18
  let b15 := rotl .u64 (rd a 4 ^^^ d4) 27
  let b16 := rotl .u64 (rd a 5 ^^^ d0) 36
  let b17 := rotl .u64 (rd a 11 ^^^ d1) 10
  let b18 := rotl .u64 (rd a 17 ^^^ d2) 15
  let b19 := rotl .u64 (rd a 23 ^^^ d3) 56
  let b20 := rotl .u64 (rd a 2 ^^^ d2) 62
  let b21 := rotl .u64 (rd a 8 ^^^ d3) 55
  let b22 := rotl .u64 (rd a 14 ^^^ d4) 39
  let b23 := rotl .u64 (rd a 15 ^^^ d0) 41
  let b24 := rotl .u64 (rd a 21 ^^^ d1) 2
  [b0 ^^^ ((b1 ^^^ 18446744073709551615) &&& b2) ^^^ k,
   b1 ^^^ ((b2 ^^^ 18446744073709551615) &&& b3),
   b2 ^^^ ((b3 ^^^ 18446744073709551615) &&& b4),
   b3 ^^^ ((b4 ^^^ 18446744073709551615) &&& b0),
   b4 ^^^ ((b0 ^^^ 18446744073709551615) &&& b1),
   b5 ^^^ ((b6 ^^^ 18446744073709551615) &&& b7),
   b6 ^^^ ((b7 ^^^ 18446744073709551615) &&& b8),
   b7 ^^^ ((b8 ^^^ 18446744073709551615) &&& b9),
   b8 ^^^ ((b9 ^^^ 18446744073709551615) &&& b5),
   b9 ^^^ ((b5 ^^^ 18446744073709551615) &&& b6),
   b10 ^^^ ((b11 ^^^ 18446744073709551615) &&& b12),
   b11 ^^^ ((b12 ^^^ 18446744073709551615) &&& b13),
   b12 ^^^ ((b13 ^^^ 18446744073709551615) &&& b14),
   b13 ^^^ ((b14 ^^^ 18446744073709551615) &&& b10),
   b14 ^^^ ((b10 ^^^ 18446744073709551615) &&& b11),
   b15 ^^^ ((b16 ^^^ 18446744073709551615) &&& b17),
   b16 ^^^ ((b17 ^^^ 18446744073709551615) &&& b18),
   b17 ^^^ ((b18 ^^^ 18446744073709551615) &&& b19),
   b18 ^^^ ((b19 ^^^ 18446744073709551615) &&& b15),
   b19 ^^^ ((b15 ^^^ 18446744073709551615) &&& b16),
   b20 ^^^ ((b21 ^^^ 18446744073709551615) &&& b22),
   b21 ^^^ ((b22 ^^^ 18446744073709551615) &&& b23),
   b22 ^^^ ((b23 ^^^ 18446744073709551615) &&& b24),
   b23 ^^^ ((b24 ^^^ 18446744073709551615) &&& b20),
   b24 ^^^ ((b20 ^^^ 18446744073709551615) &&& b21)]

theorem rd_round (A : Vec) (n i : Nat) (h : i < 25) : rd (round A n) i = (roundList A (roundConstant n)).getD i 0 := by
  unfold round iota
  rw [rd_lanes _ h]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [chi, pi, rho, theta, lane_lanes, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff,
      and_self, and_true, and_false, false_and, if_true, if_false, offsets_eq]
    rfl

theorem round_eq (A : Vec) (n : Nat) : round A n = (roundList A (roundConstant n)).toArray :=
  vec_ext (by rw [size_round]; rfl) fun i h => by rw [rd_round A n i (size_round A n ▸ h), rd_toArray]

theorem roundConstant_lit : (List.range 24).map roundConstant = [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001,
  0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
  0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008] := by decide +kernel
theorem rc_list : keccak_rc.data = ((List.range 24).map roundConstant).toArray := (congrArg List.toArray roundConstant_lit).symm
theorem rd_range (g : Nat → Nat) (i : Nat) (h : i < 24) : rd ((List.range 24).map g).toArray i = g i := by
  rw [rd_toArray, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl
theorem rc_eq (i : Nat) (h : i < 24) : rd keccak_rc.data i = roundConstant i := by
  rw [rc_list]; exact rd_range _ i h

/-- The first n rounds. -/
def rounds (A : Vec) (n : Nat) : Vec := (List.range n).foldl round A
theorem rounds_succ (A : Vec) (n : Nat) : rounds A (n + 1) = round (rounds A n) n := by
  simp [rounds, List.range_succ]

theorem size_xorByte (A : Vec) (p b : Nat) : (xorByte A p b).size = A.size := by simp [xorByte]
theorem xorByte_eq (A : Vec) (p b : Nat) :
    xorByte A p b = wr A (p / 2 ^ 3) (rd A (p / 2 ^ 3) ^^^ b % 2 ^ 8 * 2 ^ (8 * (p % 2 ^ 3))) := by
  refine vec_ext (by simp [xorByte]) fun i h => ?_
  rw [size_xorByte] at h
  rw [rd_wr]
  simp only [rd, xorByte, Array.getD, Array.size_modify, h, dite_true, Array.getInternal_eq_getElem, Array.getElem_modify,
    Nat.shiftLeft_eq, Nat.reducePow]
  by_cases e : i = p / 8
  · subst e; simp [h]
  · simp [e, Ne.symm e]
theorem shift_fits (p b : Nat) : b % 2 ^ 8 * 2 ^ (8 * (p % 2 ^ 3)) < 2 ^ 64 := by
  have h1 : 2 ^ (8 * (p % 2 ^ 3)) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : b % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  calc _ ≤ b % 2 ^ 8 * 2 ^ 56 := Nat.mul_le_mul_left _ h1
    _ < 2 ^ 64 := by omega
theorem byte_eq (A : Vec) (p : Nat) : byte A p = rd A (p / 8) / 2 ^ (8 * (p % 8)) % 256 := by
  rw [byte, Nat.shiftRight_eq_div_pow]; rfl

end MlDsa.Lang.Kp
