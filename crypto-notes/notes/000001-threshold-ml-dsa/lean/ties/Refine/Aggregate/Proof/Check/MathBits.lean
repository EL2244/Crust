import Mathlib
import Refine.Aggregate.Proof.Std

open Finset

namespace Refine.Aggregate.Math.Check

def bitSet (w : ℕ) (xs : List ℕ) : Finset ℕ :=
  {p ∈ range (w * xs.length) | (xs.getD (p / w) 0).testBit (p % w)}

def Below (w : ℕ) (xs : List ℕ) : Prop := ∀ x ∈ xs, x < 2 ^ w

theorem mem_bitSet {w : ℕ} (hw : 0 < w) (xs : List ℕ) (p : ℕ) :
    p ∈ bitSet w xs ↔ (xs.getD (p / w) 0).testBit (p % w) = true := by
  simp only [bitSet, mem_filter, mem_range, and_iff_right_iff_imp]
  intro h
  by_contra hp
  have : xs.length ≤ p / w := (Nat.le_div_iff_mul_le hw).2 (by rw [mul_comm]; omega)
  rw [List.getD_eq_default _ _ this] at h
  simp at h

theorem lt_of_mem_bitSet {w : ℕ} {xs : List ℕ} {p : ℕ} (h : p ∈ bitSet w xs) :
    p < w * xs.length := by
  simpa using (mem_filter.1 h).1

theorem mem_bitSet_add {w : ℕ} (xs : List ℕ) (j : ℕ) {z : ℕ} (hz : z < w) :
    w * j + z ∈ bitSet w xs ↔ (xs.getD j 0).testBit z = true := by
  have hw : 0 < w := by omega
  rw [mem_bitSet hw, Nat.mul_add_div hw, Nat.div_eq_of_lt hz, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
  simp

theorem Below.getD {w : ℕ} {xs : List ℕ} (h : Below w xs) (j : ℕ) : xs.getD j 0 < 2 ^ w := by
  by_cases hj : j < xs.length
  · rw [List.getD_eq_getElem _ _ hj]; exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (by omega)]; positivity

@[simp] theorem bitSet_replicate (w m : ℕ) : bitSet w (List.replicate m 0) = ∅ := by
  ext p
  simp only [bitSet, mem_filter, notMem_empty, iff_false, not_and]
  intro _
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> simp

def orAt (xs : List ℕ) (j v : ℕ) : List ℕ := xs.set j (xs.getD j 0 ||| v)

@[simp] theorem length_orAt (xs : List ℕ) (j v : ℕ) : (orAt xs j v).length = xs.length := by
  simp [orAt]

theorem orAt_of_le {xs : List ℕ} {j : ℕ} (h : xs.length ≤ j) (v : ℕ) : orAt xs j v = xs :=
  List.set_eq_of_length_le h

theorem mem_orAt {w : ℕ} (hw : 0 < w) (xs : List ℕ) (j v p : ℕ) :
    p ∈ bitSet w (orAt xs j v) ↔
      p ∈ bitSet w xs ∨ (j < xs.length ∧ p / w = j ∧ v.testBit (p % w) = true) := by
  rw [mem_bitSet hw, mem_bitSet hw]
  by_cases hj : j < xs.length
  · by_cases hp : p / w = j
    · subst hp
      simp [orAt, List.getD_eq_getElem?_getD, hj, Nat.testBit_or]
    · simp [orAt, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hp), hp]
  · rw [orAt_of_le (by omega)]; simp [hj]

def orByte (ws : List ℕ) (i x : ℕ) : List ℕ := orAt ws (i / 8) (x <<< (8 * (i % 8)))

@[simp] theorem length_orByte (ws : List ℕ) (i x : ℕ) : (orByte ws i x).length = ws.length := by
  simp [orByte]

theorem byte_shift_lt {x : ℕ} (hx : x < 256) (i : ℕ) : x <<< (8 * (i % 8)) < 2 ^ 64 := by
  rw [Nat.shiftLeft_eq]
  have : 2 ^ (8 * (i % 8)) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc x * 2 ^ (8 * (i % 8)) ≤ 255 * 2 ^ 56 := Nat.mul_le_mul (by omega) this
    _ < 2 ^ 64 := by norm_num

theorem mem_orByte (ws : List ℕ) (i : ℕ) {x : ℕ} (hx : x < 256) (p : ℕ) :
    p ∈ bitSet 64 (orByte ws i x) ↔
      p ∈ bitSet 64 ws ∨ (p < 64 * ws.length ∧ p / 8 = i ∧ x.testBit (p % 8) = true) := by
  rw [orByte, mem_orAt (by norm_num), Nat.testBit_shiftLeft]
  apply or_congr_right
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have : p % 64 - 8 * (i % 8) < 8 := by
      by_contra hc
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.1 hc)))] at h4
      simp at h4
    refine ⟨by omega, by omega, ?_⟩
    rwa [show p % 8 = p % 64 - 8 * (i % 8) by omega]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, by omega, by omega, ?_⟩
    rwa [show p % 64 - 8 * (i % 8) = p % 8 by omega]

def setBit (ws : List ℕ) (i : ℕ) : List ℕ := orAt ws (i / 64) (1 <<< (i % 64))

theorem one_shift_lt (i : ℕ) : 1 <<< (i % 64) < 2 ^ 64 := by
  rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt _ (by norm_num))

theorem bitSet_setBit {ws : List ℕ} {i : ℕ} (hi : i < 64 * ws.length) :
    bitSet 64 (setBit ws i) = insert i (bitSet 64 ws) := by
  ext p
  rw [setBit, mem_orAt (by norm_num), mem_insert, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp only [decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · left; omega
  · rintro (h | h)
    · right; omega
    · exact Or.inl h

theorem shift_and_one (x z : ℕ) : (x >>> z) &&& 1 = (x.testBit z).toNat := by
  rw [Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x >>> z) with h | h <;> simp [h]

theorem bit_test (ws : List ℕ) (i : ℕ) :
    (ws.getD (i / 64) 0 >>> (i % 64)) &&& 1 = 1 ↔ i ∈ bitSet 64 ws := by
  rw [shift_and_one, mem_bitSet (by norm_num)]
  cases (ws.getD (i / 64) 0).testBit (i % 64) <;> simp

def byteOf (ws : List ℕ) (i : ℕ) : ℕ := (ws.getD (i / 8) 0 >>> (8 * (i % 8))) &&& 255

theorem byteOf_lt (ws : List ℕ) (i : ℕ) : byteOf ws i < 256 :=
  lt_of_le_of_lt Nat.and_le_right (by norm_num)

theorem testBit_byteOf (ws : List ℕ) (i : ℕ) {z : ℕ} (hz : z < 8) :
    (byteOf ws i).testBit z = true ↔ 8 * i + z ∈ bitSet 64 ws := by
  rw [byteOf, Nat.testBit_and, Nat.testBit_shiftRight, mem_bitSet (by norm_num),
    show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one,
    show (8 * i + z) / 64 = i / 8 by omega, show (8 * i + z) % 64 = 8 * (i % 8) + z by omega]
  simp [hz]

theorem and_not_eq_zero {w x y : ℕ} (hy : y < 2 ^ w) :
    x &&& (2 ^ w - 1 - y) = 0 ↔ ∀ z < w, x.testBit z = true → y.testBit z = true := by
  rw [show 2 ^ w - 1 - y = 2 ^ w - (y + 1) by omega]
  constructor
  · intro h z hz hx
    have := congrArg (fun a => Nat.testBit a z) h
    simpa [Nat.testBit_and, Nat.testBit_two_pow_sub_succ hy, hz, hx] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro z
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_succ hy, Nat.zero_testBit]
    by_cases hz : z < w
    · cases hx : x.testBit z
      · simp
      · simp [h z hz hx]
    · simp [hz]

theorem subset_iff_words {xs ys : List ℕ} (hy : Below 64 ys) :
    bitSet 64 xs ⊆ bitSet 64 ys ↔
      ∀ j < xs.length, xs.getD j 0 &&& (2 ^ 64 - 1 - ys.getD j 0) = 0 := by
  constructor
  · intro h j _
    rw [and_not_eq_zero (hy.getD j)]
    intro z hz hx
    exact (mem_bitSet_add ys j hz).1 (h ((mem_bitSet_add xs j hz).2 hx))
  · intro h p hp
    have hl := lt_of_mem_bitSet hp
    rw [mem_bitSet (by norm_num)] at hp ⊢
    exact (and_not_eq_zero (hy.getD _)).1 (h (p / 64) (by omega)) _ (Nat.mod_lt _ (by norm_num)) hp

end Refine.Aggregate.Math.Check
