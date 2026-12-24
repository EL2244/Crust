import Ogive.Proof.Plan.Circuit
/-! # Numerals, leading ones and subsets of bits -/
noncomputable section
namespace Ogive.Wires
open Classical Finset Function Common

def bit (b : Bool) : ZMod 2 := if b then 1 else 0
theorem bit_val (b : Bool) : (bit b).val = b.toNat := by cases b <;> rfl
theorem bit_eq (a : ZMod 2) : bit (a = 1) = a := by revert a; decide
theorem bit_mul (a b : Bool) : bit a * bit b = bit (a && b) := by revert a b; decide
theorem bit_congr {a b : Bool} (h : a = true ↔ b = true) : bit a = bit b := by rw [Bool.eq_iff_iff.2 h]
theorem numeral_succ (n : ℕ) (x : ℕ → ZMod 2) : numeral (n + 1) x = numeral n x + (x n).val * 2 ^ n := sum_range_succ ..
theorem numeral_succ' (n : ℕ) (x : ℕ → ZMod 2) : numeral (n + 1) x = (x 0).val + 2 * numeral n fun j => x (j + 1) := by
  simp only [numeral, sum_range_succ', mul_sum, pow_zero, mul_one, pow_succ]
  rw [add_comm]; congr 1; exact sum_congr rfl fun _ _ => by ring
theorem numeral_congr {n : ℕ} {x y : ℕ → ZMod 2} (h : ∀ j < n, x j = y j) : numeral n x = numeral n y :=
  sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj)]
theorem numeral_lt (n : ℕ) (x : ℕ → ZMod 2) : numeral n x < 2 ^ n := by
  induction n with
  | zero => simp [numeral]
  | succ n ih => have := ZMod.val_lt (x n); rw [numeral_succ, pow_succ]; nlinarith
theorem numeral_add (a b : ℕ) (x : ℕ → ZMod 2) : numeral (a + b) x = numeral a x + 2 ^ a * numeral b fun j => x (a + j) := by
  simp only [numeral, sum_range_add, mul_sum, pow_add]
  congr 1; exact sum_congr rfl fun _ _ => by ring
theorem numeral_bits {n X : ℕ} (h : X < 2 ^ n) : numeral n (fun b => bit (X.testBit b)) = X := by
  induction n generalizing X with
  | zero => simpa [numeral, eq_comm] using h
  | succ n ih =>
    simp only [numeral_succ', Nat.testBit_succ, ih (show X / 2 < 2 ^ n by omega), bit_val, Nat.toNat_testBit, pow_zero, Nat.div_one]
    omega
theorem testBit_numeral {n j : ℕ} (x : ℕ → ZMod 2) (h : j < n) : bit ((numeral n x).testBit j) = x j := by
  induction n generalizing j x with
  | zero => omega
  | succ n ih =>
    have := ZMod.val_lt (x 0)
    cases j with
    | zero =>
      apply ZMod.val_injective
      rw [bit_val, Nat.toNat_testBit, numeral_succ']; omega
    | succ j => rw [Nat.testBit_succ, numeral_succ', show ((x 0).val + 2 * numeral n fun j => x (j + 1)) / 2 = numeral n fun j => x (j + 1) by omega, ih _ (by omega)]
theorem numeral_inj {n : ℕ} {x y : ℕ → ZMod 2} (h : numeral n x = numeral n y) : ∀ j < n, x j = y j := fun j hj => by
  rw [← testBit_numeral x hj, h, testBit_numeral y hj]

/-- The product of the first j values. -/
def pre (y : ℕ → ZMod 2) (j : ℕ) : ZMod 2 := ∏ i ∈ range j, y i
theorem pre_ones : ∀ (n : ℕ) (y : ℕ → ZMod 2) (j : ℕ), j ≤ n → pre y j = bit (j ≤ ones fun i : Fin n => decide (y i = 1))
  | _, _, 0, _ => by simp [pre, bit]
  | n + 1, y, j + 1, h => by
    have := pre_ones n (fun i => y (i + 1)) j (by omega)
    rw [pre] at this
    rw [pre, prod_range_succ', this, ← bit_eq (y 0), bit_mul]
    refine bit_congr ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (y 0) with e | e <;> simp [ones, List.ofFn_succ, e, bit]
theorem ones_le {n : ℕ} (b : Fin n → Bool) : ones b ≤ n := (List.takeWhile_sublist _).length_le.trans (List.length_ofFn).le
theorem bit_step (j o : ℕ) : bit (j ≤ o) + bit (j + 1 ≤ o) = bit (j = o) := by
  rcases lt_trichotomy j o with h | rfl | h
  · simp [bit, h.le, h.ne, Nat.succ_le_of_lt h, CharTwo.add_self_eq_zero]
  · simp [bit]
  · simp [bit, h.ne', h.not_ge, show ¬ j + 1 ≤ o by omega]
theorem sum_map_range (n : ℕ) (f : ℕ → ZMod 2) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [sum_eq_multiset_sum, range_val, ← Multiset.coe_range, Multiset.map_coe, Multiset.sum_coe]
theorem sum_filter_range (n : ℕ) (p : ℕ → Bool) (f : ℕ → ZMod 2) : (((List.range n).filter p).map f).sum = ∑ i ∈ range n, bit (p i) * f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih, sum_range_succ]; cases h : p n <;> simp [bit, h]
theorem anf_eq (f : ℕ → Bool) (s : ℕ) : bit (anf f s) = ∑ t ∈ range (s + 1), bit (t &&& s == t) * bit (f t) := by
  have a (m : ℕ) : bit (m % 2 == 1) = m := by
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h, ← ZMod.natCast_mod m 2, h] <;> rfl
  have b (n : ℕ) (p q : ℕ → Bool) : (((List.range n).countP fun t => p t && q t : ℕ) : ZMod 2) = ∑ t ∈ range n, bit (p t) * bit (q t) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.countP_append, Nat.cast_add, ih, sum_range_succ]; cases h : p n <;> cases h' : q n <;> simp [bit, h, h']
  rw [anf, a, b]
/-- The normal form gives the function back, on up to four bits. -/
theorem anf_sum {n X : ℕ} (hn : n ≤ 4) (hX : X < 2 ^ n) (f : ℕ → Bool) : ∑ s ∈ range (2 ^ n), bit (anf f s) * bit (s &&& X == s) = bit (f X) := by
  have key : ∀ n ≤ 4, ∀ X < 2 ^ n, ∀ t < 2 ^ n, ∑ s ∈ range (2 ^ n), (if t < s + 1 then bit (t &&& s == t) else 0) * bit (s &&& X == s) = if t = X then 1 else 0 := by
    decide +kernel
  calc _ = ∑ s ∈ range (2 ^ n), ∑ t ∈ range (2 ^ n), (if t < s + 1 then bit (t &&& s == t) else 0) * bit (s &&& X == s) * bit (f t) := by
        refine sum_congr rfl fun s hs => ?_
        rw [anf_eq, sum_mul, ← sum_subset (range_mono (mem_range.1 hs)) fun t _ ht => by rw [if_neg (mt mem_range.2 ht), zero_mul, zero_mul]]
        exact sum_congr rfl fun t ht => by rw [if_pos (mem_range.1 ht)]; ring
    _ = _ := by
        rw [sum_comm, sum_congr rfl fun t ht => by rw [← sum_mul, key n hn X hX t (mem_range.1 ht)]]
        simp [hX]
end Ogive.Wires
