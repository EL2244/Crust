import ExactSeeds.Proof.LinesFold
/-! # Additions of many operands, column by column -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Common ExactSeeds.Lines
open Finset hiding fold

/-- The number of ones among bits. -/
def ones (c : Multiset Bit) : ℕ := (c.map ZMod.val).sum
theorem ones_cons (a : Bit) (c : Multiset Bit) : ones (a ::ₘ c) = a.val + ones c := by simp [ones]
theorem ones_le (c : Multiset Bit) : ones c ≤ c.card := by
  induction c using Multiset.induction_on with
  | empty => simp [ones]
  | cons a c ih => have := val_le_one a; rw [ones_cons, Multiset.card_cons]; omega
theorem esymm_one (c : Multiset Bit) : c.esymm 1 = c.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one]
theorem esymm_two_cons (a : Bit) (c : Multiset Bit) : (a ::ₘ c).esymm 2 = c.esymm 2 + a * c.sum := by
  rw [← esymm_one]
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp, Multiset.prod_cons, Multiset.sum_map_mul_left]
/-- The two low digits of a count are the sum and the sum of products of two. -/
theorem ones_digits (c : Multiset Bit) : bit (ones c) 0 = c.sum ∧ bit (ones c) 1 = c.esymm 2 := by
  induction c using Multiset.induction_on with
  | empty => exact ⟨by decide, by decide⟩
  | cons a c ih =>
    rw [ones_cons, Multiset.sum_cons, esymm_two_cons, ← ih.1, ← ih.2]
    have key : ∀ r < 4, ∀ a : Bit, bit (a.val + r) 0 = a + bit r 0 ∧ bit (a.val + r) 1 = bit r 1 + a * bit r 0 := by decide
    have e0 : bit (ones c) 0 = bit (ones c % 4) 0 := by rw [bit_eq_iff]; omega
    have e1 : bit (ones c) 1 = bit (ones c % 4) 1 := by rw [bit_eq_iff]; omega
    have e2 : bit (a.val + ones c) 0 = bit (a.val + ones c % 4) 0 := by rw [bit_eq_iff]; omega
    have e3 : bit (a.val + ones c) 1 = bit (a.val + ones c % 4) 1 := by rw [bit_eq_iff]; omega
    rw [e0, e1, e2, e3]
    exact key _ (Nat.mod_lt _ (by norm_num)) a
theorem at_cons (x : ℕ × Bit) (s : Columns) (i : ℕ) :
    Columns.at (x ::ₘ s) i = if x.1 = i then x.2 ::ₘ s.at i else s.at i := by
  unfold Columns.at
  split_ifs with h
  · simp [h]
  · simp [h]
/-- The value is the sum over the first `n` columns, up to a multiple of `2^n`. -/
theorem value_columns (s : Columns) (n : ℕ) : ∃ r, s.value = ∑ j ∈ range n, 2 ^ j * ones (s.at j) + 2 ^ n * r := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp [Columns.value, Columns.at, ones]⟩
  | cons x s ih =>
    obtain ⟨r, hr⟩ := ih
    have hv : Columns.value (x ::ₘ s) = x.2.val * 2 ^ x.1 + Columns.value s := by simp [Columns.value]
    have hs : ∀ j, 2 ^ j * ones (Columns.at (x ::ₘ s) j) =
        (if x.1 = j then x.2.val * 2 ^ x.1 else 0) + 2 ^ j * ones (Columns.at s j) := fun j => by
      rw [at_cons]
      split_ifs with h
      · rw [ones_cons, h]; ring
      · simp
    simp only [hv, hs, sum_add_distrib, sum_ite_eq, mem_range]
    split_ifs with h
    · exact ⟨r, by rw [hr]; ring⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      exact ⟨r + x.2.val * 2 ^ k, by rw [hr, hk, pow_add]; ring⟩
theorem step_value {s s' : Columns} (h : Step s s') : s'.value = s.value := by
  cases h with
  | full s i a b c =>
    have h := fullAdder a b c
    simp only [value_add]
    simp only [Columns.value, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
      Multiset.sum_singleton, pow_succ]
    zify at h ⊢
    linear_combination (-2 ^ i) * h
  | pad s i => simp [Columns.value]

theorem manyOperands : ManyOperands := by
  intro s s' h
  have hv : s'.value = s.value := by
    induction h with
    | refl => rfl
    | tail _ h ih => rw [step_value h, ih]
  refine ⟨hv, fun i hi => ?_⟩
  obtain ⟨r, hr⟩ := value_columns s' (i + 2)
  have hlow : ∀ n ≤ i, ∑ j ∈ range n, 2 ^ j * ones (s'.at j) < 2 ^ n := fun n hn => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := Nat.mul_le_mul_left (2 ^ n) ((ones_le _).trans (hi n (by omega)))
      have := ih (by omega)
      rw [sum_range_succ, pow_succ]; omega
  have e : s.value / 2 ^ i = ones (s'.at i) + 2 * ones (s'.at (i + 1)) + 4 * r := by
    rw [← hv, hr, sum_range_succ, sum_range_succ, add_assoc, add_assoc,
      show 2 ^ i * ones (s'.at i) + (2 ^ (i + 1) * ones (s'.at (i + 1)) + 2 ^ (i + 2) * r) =
        2 ^ i * (ones (s'.at i) + 2 * ones (s'.at (i + 1)) + 4 * r) by ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt (hlow i le_rfl), zero_add]
  rw [← (ones_digits _).1, ← (ones_digits _).1, ← (ones_digits _).2, ← bit_div _ i 1, show bit s.value i =
    bit (s.value / 2 ^ i) 0 from (bit_div _ i 0).symm, e]
  generalize ones (s'.at i) = a
  generalize ones (s'.at (i + 1)) = b
  refine ⟨by rw [bit_eq_iff]; omega, ZMod.val_injective 2 ?_⟩
  rw [ZMod.val_add, val_bit, val_bit, val_bit]; omega
end ExactSeeds.Proof
