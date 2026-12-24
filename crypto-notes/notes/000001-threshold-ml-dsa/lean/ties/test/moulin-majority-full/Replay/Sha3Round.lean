import Refine.MoulinMajorityFull.Proof.Keccak.Spec
import Replay.Sha3
/-! # The fast permutation is Keccak-f[1600] of the specification -/
namespace Replay.Sha3
open Refine.MoulinMajorityFull.Keccak.Spec

def St.vec (s : St) : Refine.MoulinMajorityFull.Keccak.Spec.State := Vector.ofFn fun l => (s.get l.val).toBitVec

theorem get_0 (s : St) : s.get 0 = s.a0 := rfl
theorem get_1 (s : St) : s.get 1 = s.a1 := rfl
theorem get_2 (s : St) : s.get 2 = s.a2 := rfl
theorem get_3 (s : St) : s.get 3 = s.a3 := rfl
theorem get_4 (s : St) : s.get 4 = s.a4 := rfl
theorem get_5 (s : St) : s.get 5 = s.a5 := rfl
theorem get_6 (s : St) : s.get 6 = s.a6 := rfl
theorem get_7 (s : St) : s.get 7 = s.a7 := rfl
theorem get_8 (s : St) : s.get 8 = s.a8 := rfl
theorem get_9 (s : St) : s.get 9 = s.a9 := rfl
theorem get_10 (s : St) : s.get 10 = s.a10 := rfl
theorem get_11 (s : St) : s.get 11 = s.a11 := rfl
theorem get_12 (s : St) : s.get 12 = s.a12 := rfl
theorem get_13 (s : St) : s.get 13 = s.a13 := rfl
theorem get_14 (s : St) : s.get 14 = s.a14 := rfl
theorem get_15 (s : St) : s.get 15 = s.a15 := rfl
theorem get_16 (s : St) : s.get 16 = s.a16 := rfl
theorem get_17 (s : St) : s.get 17 = s.a17 := rfl
theorem get_18 (s : St) : s.get 18 = s.a18 := rfl
theorem get_19 (s : St) : s.get 19 = s.a19 := rfl
theorem get_20 (s : St) : s.get 20 = s.a20 := rfl
theorem get_21 (s : St) : s.get 21 = s.a21 := rfl
theorem get_22 (s : St) : s.get 22 = s.a22 := rfl
theorem get_23 (s : St) : s.get 23 = s.a23 := rfl
theorem get_24 (s : St) : s.get 24 = s.a24 := rfl
theorem get_big (s : St) (l : ℕ) (h : 25 ≤ l) : s.get l = 0 := by
  unfold St.get
  split <;> first | omega | rfl

theorem vec_lane (s : St) (l : ℕ) : Refine.MoulinMajorityFull.Keccak.Spec.lane s.vec l = (s.get l).toBitVec := by
  by_cases h : l < 25
  · simp [Refine.MoulinMajorityFull.Keccak.Spec.lane, St.vec, h]
  · rw [get_big s l (by omega), Refine.MoulinMajorityFull.Keccak.Spec.lane, Vector.getElem?_eq_none (by omega)]; rfl

theorem state_ext {A B : Refine.MoulinMajorityFull.Keccak.Spec.State} (h : ∀ l < 25, Refine.MoulinMajorityFull.Keccak.Spec.lane A l = Refine.MoulinMajorityFull.Keccak.Spec.lane B l) : A = B :=
  Vector.ext fun i hi => by simpa [Refine.MoulinMajorityFull.Keccak.Spec.lane, hi] using h i hi

theorem lane_cells (f : ℕ → ℕ → Lane) {l : ℕ} (h : l < 25) : Refine.MoulinMajorityFull.Keccak.Spec.lane (cells f) l = f (l % 5) (l / 5) := by
  simp [Refine.MoulinMajorityFull.Keccak.Spec.lane, cells, h]
theorem cell_cells (f : ℕ → ℕ → Lane) (x y : ℕ) : cell (cells f) x y = f (x % 5) (y % 5) := by
  rw [cell, lane_cells f (by omega)]; congr 1 <;> omega

theorem rotl_eq (x n : UInt64) (h0 : 0 < n.toNat) (h : n.toNat < 64) : (rotl x n).toBitVec = x.toBitVec.rotateLeft n.toNat := by
  have e : (64 - n).toNat = 64 - n.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact h.le)]; rfl
  have a (m : UInt64) (hm : m.toNat < 64) : (m.toBitVec % 64).toNat = m.toNat := by
    rw [BitVec.toNat_umod]; exact Nat.mod_eq_of_lt hm
  rw [rotl, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.rotateLeft_def,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', a n h, a _ (by omega), e, Nat.mod_eq_of_lt h]

theorem rotl_1 (x : UInt64) : (rotl x 1).toBitVec = x.toBitVec.rotateLeft 1 := rotl_eq x 1 (by decide) (by decide)
theorem rotl_62 (x : UInt64) : (rotl x 62).toBitVec = x.toBitVec.rotateLeft 62 := rotl_eq x 62 (by decide) (by decide)
theorem rotl_28 (x : UInt64) : (rotl x 28).toBitVec = x.toBitVec.rotateLeft 28 := rotl_eq x 28 (by decide) (by decide)
theorem rotl_27 (x : UInt64) : (rotl x 27).toBitVec = x.toBitVec.rotateLeft 27 := rotl_eq x 27 (by decide) (by decide)
theorem rotl_36 (x : UInt64) : (rotl x 36).toBitVec = x.toBitVec.rotateLeft 36 := rotl_eq x 36 (by decide) (by decide)
theorem rotl_44 (x : UInt64) : (rotl x 44).toBitVec = x.toBitVec.rotateLeft 44 := rotl_eq x 44 (by decide) (by decide)
theorem rotl_6 (x : UInt64) : (rotl x 6).toBitVec = x.toBitVec.rotateLeft 6 := rotl_eq x 6 (by decide) (by decide)
theorem rotl_55 (x : UInt64) : (rotl x 55).toBitVec = x.toBitVec.rotateLeft 55 := rotl_eq x 55 (by decide) (by decide)
theorem rotl_20 (x : UInt64) : (rotl x 20).toBitVec = x.toBitVec.rotateLeft 20 := rotl_eq x 20 (by decide) (by decide)
theorem rotl_3 (x : UInt64) : (rotl x 3).toBitVec = x.toBitVec.rotateLeft 3 := rotl_eq x 3 (by decide) (by decide)
theorem rotl_10 (x : UInt64) : (rotl x 10).toBitVec = x.toBitVec.rotateLeft 10 := rotl_eq x 10 (by decide) (by decide)
theorem rotl_43 (x : UInt64) : (rotl x 43).toBitVec = x.toBitVec.rotateLeft 43 := rotl_eq x 43 (by decide) (by decide)
theorem rotl_25 (x : UInt64) : (rotl x 25).toBitVec = x.toBitVec.rotateLeft 25 := rotl_eq x 25 (by decide) (by decide)
theorem rotl_39 (x : UInt64) : (rotl x 39).toBitVec = x.toBitVec.rotateLeft 39 := rotl_eq x 39 (by decide) (by decide)
theorem rotl_41 (x : UInt64) : (rotl x 41).toBitVec = x.toBitVec.rotateLeft 41 := rotl_eq x 41 (by decide) (by decide)
theorem rotl_45 (x : UInt64) : (rotl x 45).toBitVec = x.toBitVec.rotateLeft 45 := rotl_eq x 45 (by decide) (by decide)
theorem rotl_15 (x : UInt64) : (rotl x 15).toBitVec = x.toBitVec.rotateLeft 15 := rotl_eq x 15 (by decide) (by decide)
theorem rotl_21 (x : UInt64) : (rotl x 21).toBitVec = x.toBitVec.rotateLeft 21 := rotl_eq x 21 (by decide) (by decide)
theorem rotl_8 (x : UInt64) : (rotl x 8).toBitVec = x.toBitVec.rotateLeft 8 := rotl_eq x 8 (by decide) (by decide)
theorem rotl_18 (x : UInt64) : (rotl x 18).toBitVec = x.toBitVec.rotateLeft 18 := rotl_eq x 18 (by decide) (by decide)
theorem rotl_2 (x : UInt64) : (rotl x 2).toBitVec = x.toBitVec.rotateLeft 2 := rotl_eq x 2 (by decide) (by decide)
theorem rotl_61 (x : UInt64) : (rotl x 61).toBitVec = x.toBitVec.rotateLeft 61 := rotl_eq x 61 (by decide) (by decide)
theorem rotl_56 (x : UInt64) : (rotl x 56).toBitVec = x.toBitVec.rotateLeft 56 := rotl_eq x 56 (by decide) (by decide)
theorem rotl_14 (x : UInt64) : (rotl x 14).toBitVec = x.toBitVec.rotateLeft 14 := rotl_eq x 14 (by decide) (by decide)
theorem offset_0 : offset 0 0 = 0 := by decide
theorem offset_1 : offset 1 0 = 1 := by decide
theorem offset_2 : offset 2 0 = 62 := by decide
theorem offset_3 : offset 3 0 = 28 := by decide
theorem offset_4 : offset 4 0 = 27 := by decide
theorem offset_5 : offset 0 1 = 36 := by decide
theorem offset_6 : offset 1 1 = 44 := by decide
theorem offset_7 : offset 2 1 = 6 := by decide
theorem offset_8 : offset 3 1 = 55 := by decide
theorem offset_9 : offset 4 1 = 20 := by decide
theorem offset_10 : offset 0 2 = 3 := by decide
theorem offset_11 : offset 1 2 = 10 := by decide
theorem offset_12 : offset 2 2 = 43 := by decide
theorem offset_13 : offset 3 2 = 25 := by decide
theorem offset_14 : offset 4 2 = 39 := by decide
theorem offset_15 : offset 0 3 = 41 := by decide
theorem offset_16 : offset 1 3 = 45 := by decide
theorem offset_17 : offset 2 3 = 15 := by decide
theorem offset_18 : offset 3 3 = 21 := by decide
theorem offset_19 : offset 4 3 = 8 := by decide
theorem offset_20 : offset 0 4 = 18 := by decide
theorem offset_21 : offset 1 4 = 2 := by decide
theorem offset_22 : offset 2 4 = 61 := by decide
theorem offset_23 : offset 3 4 = 56 := by decide
theorem offset_24 : offset 4 4 = 14 := by decide
theorem rotate_zero (x : Lane) : x.rotateLeft 0 = x := by simp [BitVec.rotateLeft_def, BitVec.ushiftRight_eq_zero]

theorem lane_iota (c : Lane) (A : Refine.MoulinMajorityFull.Keccak.Spec.State) (l : ℕ) : Refine.MoulinMajorityFull.Keccak.Spec.lane (iota c A) l = if l = 0 then Refine.MoulinMajorityFull.Keccak.Spec.lane A 0 ^^^ c else Refine.MoulinMajorityFull.Keccak.Spec.lane A l := by
  unfold Refine.MoulinMajorityFull.Keccak.Spec.lane iota
  split
  · subst l; simp
  · rw [Vector.getElem?_set_ne (by omega) (by omega)]

/-- Lane x + 5 y after theta, rho and pi. -/
def moved (A : Refine.MoulinMajorityFull.Keccak.Spec.State) (x y : ℕ) : Lane :=
  (cell A ((x + 3 * y) % 5) x ^^^ (parity A ((x + 3 * y) % 5 + 4) ^^^ (parity A ((x + 3 * y) % 5 + 1)).rotateLeft 1)).rotateLeft
    (offset ((x + 3 * y) % 5) x)
theorem cell_moved (A : Refine.MoulinMajorityFull.Keccak.Spec.State) (x y : ℕ) : cell (pi (rho (theta A))) x y = moved A (x % 5) (y % 5) := by
  simp only [pi, rho, theta, cell_cells, moved, Nat.mod_mod]
theorem lane_round (A : Refine.MoulinMajorityFull.Keccak.Spec.State) (c : Lane) {l : ℕ} (h : l < 25) : Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round A c) l =
    moved A (l % 5) (l / 5) ^^^ (~~~moved A ((l + 1) % 5) (l / 5) &&& moved A ((l + 2) % 5) (l / 5)) ^^^ if l = 0 then c else 0 := by
  have e : l / 5 % 5 = l / 5 := by omega
  rw [Refine.MoulinMajorityFull.Keccak.Spec.round, lane_iota, chi]
  split
  · subst l; rw [lane_cells _ h]; simp only [cell_moved]
  · rw [lane_cells _ h]; simp only [cell_moved, e, Nat.mod_mod, Nat.mod_add_mod, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]

set_option linter.unusedSimpArgs false
theorem round_0 (s : St) (c : UInt64) : (round s c).a0.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 0 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_1 (s : St) (c : UInt64) : (round s c).a1.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 1 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_2 (s : St) (c : UInt64) : (round s c).a2.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 2 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_3 (s : St) (c : UInt64) : (round s c).a3.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 3 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_4 (s : St) (c : UInt64) : (round s c).a4.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 4 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_5 (s : St) (c : UInt64) : (round s c).a5.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 5 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_6 (s : St) (c : UInt64) : (round s c).a6.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 6 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_7 (s : St) (c : UInt64) : (round s c).a7.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 7 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_8 (s : St) (c : UInt64) : (round s c).a8.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 8 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_9 (s : St) (c : UInt64) : (round s c).a9.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 9 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_10 (s : St) (c : UInt64) : (round s c).a10.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 10 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_11 (s : St) (c : UInt64) : (round s c).a11.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 11 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_12 (s : St) (c : UInt64) : (round s c).a12.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 12 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_13 (s : St) (c : UInt64) : (round s c).a13.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 13 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_14 (s : St) (c : UInt64) : (round s c).a14.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 14 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_15 (s : St) (c : UInt64) : (round s c).a15.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 15 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_16 (s : St) (c : UInt64) : (round s c).a16.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 16 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_17 (s : St) (c : UInt64) : (round s c).a17.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 17 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_18 (s : St) (c : UInt64) : (round s c).a18.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 18 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_19 (s : St) (c : UInt64) : (round s c).a19.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 19 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_20 (s : St) (c : UInt64) : (round s c).a20.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 20 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_21 (s : St) (c : UInt64) : (round s c).a21.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 21 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_22 (s : St) (c : UInt64) : (round s c).a22.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 22 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_23 (s : St) (c : UInt64) : (round s c).a23.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 23 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]
theorem round_24 (s : St) (c : UInt64) : (round s c).a24.toBitVec = Refine.MoulinMajorityFull.Keccak.Spec.lane (Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec) 24 := by
  rw [lane_round _ _ (by omega)]
  simp only [moved, parity, cell, vec_lane, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, ↓reduceIte,
    get_0, get_1, get_2, get_3, get_4, get_5, get_6, get_7, get_8, get_9, get_10, get_11, get_12, get_13, get_14, get_15, get_16, get_17, get_18, get_19, get_20, get_21, get_22, get_23, get_24,
    offset_0, offset_1, offset_2, offset_3, offset_4, offset_5, offset_6, offset_7, offset_8, offset_9, offset_10, offset_11, offset_12, offset_13, offset_14, offset_15, offset_16, offset_17, offset_18, offset_19, offset_20, offset_21, offset_22, offset_23, offset_24, rotate_zero, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  simp only [round, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    rotl_1, rotl_62, rotl_28, rotl_27, rotl_36, rotl_44, rotl_6, rotl_55, rotl_20, rotl_3, rotl_10, rotl_43, rotl_25, rotl_39, rotl_41, rotl_45, rotl_15, rotl_21, rotl_8, rotl_18, rotl_2, rotl_61, rotl_56, rotl_14]

theorem round_eq (s : St) (c : UInt64) : (round s c).vec = Refine.MoulinMajorityFull.Keccak.Spec.round s.vec c.toBitVec := by
  refine state_ext fun l hl => ?_
  rw [vec_lane]
  interval_cases l
  · exact round_0 s c
  · exact round_1 s c
  · exact round_2 s c
  · exact round_3 s c
  · exact round_4 s c
  · exact round_5 s c
  · exact round_6 s c
  · exact round_7 s c
  · exact round_8 s c
  · exact round_9 s c
  · exact round_10 s c
  · exact round_11 s c
  · exact round_12 s c
  · exact round_13 s c
  · exact round_14 s c
  · exact round_15 s c
  · exact round_16 s c
  · exact round_17 s c
  · exact round_18 s c
  · exact round_19 s c
  · exact round_20 s c
  · exact round_21 s c
  · exact round_22 s c
  · exact round_23 s c
  · exact round_24 s c

theorem constants : (List.range 24).map constant = [(0x0000000000000001 : UInt64).toBitVec, (0x0000000000008082 : UInt64).toBitVec, (0x800000000000808A : UInt64).toBitVec, (0x8000000080008000 : UInt64).toBitVec, (0x000000000000808B : UInt64).toBitVec, (0x0000000080000001 : UInt64).toBitVec, (0x8000000080008081 : UInt64).toBitVec, (0x8000000000008009 : UInt64).toBitVec, (0x000000000000008A : UInt64).toBitVec, (0x0000000000000088 : UInt64).toBitVec, (0x0000000080008009 : UInt64).toBitVec, (0x000000008000000A : UInt64).toBitVec, (0x000000008000808B : UInt64).toBitVec, (0x800000000000008B : UInt64).toBitVec, (0x8000000000008089 : UInt64).toBitVec, (0x8000000000008003 : UInt64).toBitVec, (0x8000000000008002 : UInt64).toBitVec, (0x8000000000000080 : UInt64).toBitVec, (0x000000000000800A : UInt64).toBitVec, (0x800000008000000A : UInt64).toBitVec, (0x8000000080008081 : UInt64).toBitVec, (0x8000000000008080 : UInt64).toBitVec, (0x0000000080000001 : UInt64).toBitVec, (0x8000000080008008 : UInt64).toBitVec] := by
  decide +kernel

theorem permute_eq (s : St) : (permute s).vec = keccakF s.vec := by
  rewrite [Fips204.Keccak.keccakF_fun]; beta_reduce
  rw [constants]
  simp only [permute, List.foldl_cons, List.foldl_nil, round_eq]
end Replay.Sha3
