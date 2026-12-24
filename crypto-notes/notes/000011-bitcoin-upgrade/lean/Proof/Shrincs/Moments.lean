import Mathlib
/-! Factorial moments of the counts of uniform draws. -/
open Finset BigOperators
namespace Upgrade.Shrincs
variable {X K : Type} [Fintype X] [Nonempty X] [DecidableEq K] (f : X → K)

/-- The number of draws that fall on `i`. -/
noncomputable def cnt {Q : ℕ} (D : Fin Q → X) (i : K) : ℕ := ∑ j, if f (D j) = i then 1 else 0

omit [Nonempty X] in
theorem expect_cons {Q : ℕ} (g : (Fin (Q + 1) → X) → ℝ) : 𝔼 D, g D = 𝔼 D : Fin Q → X, 𝔼 x, g (Fin.cons x D) := by
  rw [expect_comm, ← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv fun _ => X) _ _ fun _ => rfl).symm

theorem desc_succ (n a : ℕ) : ((n + 1).descFactorial a : ℝ) = n.descFactorial a + a * n.descFactorial (a - 1) := by
  cases a with
  | zero => simp
  | succ a =>
    rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ, Nat.add_sub_cancel]
    rcases le_or_gt a n with h | h
    · push_cast [h]; ring
    · simp [Nat.descFactorial_of_lt h]

theorem moment {p : ℝ} (hp : ∀ i, 𝔼 x, (if f x = i then 1 else 0 : ℝ) = p) {i i' : K} (ne : i ≠ i') (Q : ℕ) :
    ∀ a b, 𝔼 D : Fin Q → X, ((cnt f D i).descFactorial a * (cnt f D i').descFactorial b : ℝ)
      = Q.descFactorial (a + b) * p ^ (a + b) := by
  induction Q with
  | zero => intro a b; cases a <;> cases b <;> simp [cnt]
  | succ Q ih =>
    intro a b
    have step (D : Fin Q → X) (x : X) :
        ((cnt f (Fin.cons x D : Fin (Q + 1) → X) i).descFactorial a *
          (cnt f (Fin.cons x D : Fin (Q + 1) → X) i').descFactorial b : ℝ) =
        (cnt f D i).descFactorial a * (cnt f D i').descFactorial b
          + (if f x = i then 1 else 0) * (a * ((cnt f D i).descFactorial (a - 1) * (cnt f D i').descFactorial b))
          + (if f x = i' then 1 else 0) * (b * ((cnt f D i).descFactorial a * (cnt f D i').descFactorial (b - 1))) := by
      have (k : K) : cnt f (Fin.cons x D : Fin (Q + 1) → X) k = cnt f D k + if f x = k then 1 else 0 := by
        simp [cnt, Fin.sum_univ_succ, add_comm, -sum_boole]
      rw [this, this]
      by_cases e : f x = i
      · simp [e, ne, desc_succ]; ring
      · by_cases e' : f x = i'
        · simp [e', ne.symm, desc_succ]; ring
        · simp [e, e']
    rw [expect_cons]
    simp only [step, expect_add_distrib, ← expect_mul, hp, Fintype.expect_const, ← mul_expect, ih, desc_succ]
    rcases a with _ | a <;> rcases b with _ | b <;> simp [add_right_comm _ 1, ← add_assoc] <;> ring

/-- Row `k` of the Stirling numbers of the second kind. -/
def row : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => 0 :: List.zipWith (· + ·) (row k) (((row k).tail ++ [0]).mapIdx fun j x => (j + 1) * x)

theorem row_eq (k) : row k = (List.range (k + 1)).map (Nat.stirlingSecond k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [row, ih, List.range_succ_eq_map (n := k + 1)]
    refine congrArg _ (List.ext_getElem (by simp) fun j a b => ?_)
    have : j < k + 1 := by simpa using b
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, List.getElem_mapIdx,
      Nat.stirlingSecond_succ_succ, Nat.succ_eq_add_one, List.getElem_append]
    split_ifs with h
    · simp [add_comm]
    · obtain rfl : j = k := by simp at h; omega
      simp [Nat.stirlingSecond_eq_zero_of_lt]

/-- The mean of `n^a n'^b` for the counts of two cells of probability `p` in `Q` draws. -/
def mom (Q : ℕ) (p : ℚ) (a b : ℕ) : ℚ :=
  ∑ j ∈ range (a + 1), ∑ l ∈ range (b + 1), (row a).getD j 0 * (row b).getD l 0 * (Q.descFactorial (j + l) * p ^ (j + l))

theorem moment_pow {p : ℚ} (hp : ∀ i, 𝔼 x, (if f x = i then 1 else 0 : ℝ) = p) {i i' : K} (ne : i ≠ i') (Q a b : ℕ) :
    𝔼 D : Fin Q → X, ((cnt f D i) ^ a * (cnt f D i') ^ b : ℝ) = mom Q p a b := by
  have (n a : ℕ) : (n : ℝ) ^ a = ∑ j ∈ range (a + 1), ((row a).getD j 0 : ℝ) * n.descFactorial j := by
    rw [← Nat.cast_pow, Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
    push_cast
    exact sum_congr rfl fun j hj => by simp [row_eq, mem_range.1 hj]
  simp only [this, sum_mul_sum, expect_sum_comm, mom]
  push_cast
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [← moment f hp ne, mul_expect]
  exact expect_congr rfl fun _ _ => by ring

/-- The squared distance of `∑ n_i^10` from `b`. -/
theorem spread [Fintype K] [Nontrivial K] {p : ℚ} (hp : ∀ i, 𝔼 x, (if f x = i then 1 else 0 : ℝ) = p) (Q : ℕ) (b : ℝ) :
    𝔼 D : Fin Q → X, (∑ i, (cnt f D i : ℝ) ^ 10 - b) ^ 2 = Fintype.card K * (mom Q p 20 0 +
      (Fintype.card K - 1) * mom Q p 10 10) - 2 * b * (Fintype.card K * mom Q p 10 0) + b ^ 2 := by
  have one (i a) : 𝔼 D : Fin Q → X, (cnt f D i : ℝ) ^ a = mom Q p a 0 := by
    obtain ⟨i', ne⟩ := exists_ne i
    simpa using moment_pow f hp ne.symm Q a 0
  have two (i i') : 𝔼 D : Fin Q → X, ((cnt f D i) ^ 10 * (cnt f D i') ^ 10 : ℝ) =
      mom Q p 10 10 + if i = i' then (mom Q p 20 0 - mom Q p 10 10 : ℝ) else 0 := by
    split_ifs with e
    · simp [e, ← pow_add, one]
    · simp [moment_pow f hp e]
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, sq (∑ _, _), sum_mul_sum, expect_sum_comm, two,
    mul_right_comm 2 _ b, ← mul_expect, one, Fintype.expect_const]
  simp [sum_add_distrib]; ring

theorem spread_value : (2 ^ 45 * (mom (2 ^ 40) (1 / 2 ^ 45) 20 0 + (2 ^ 45 - 1) * mom (2 ^ 40) (1 / 2 ^ 45) 10 10)
    - 2 * (2 ^ 45 * mom (2 ^ 40) (1 / 2 ^ 45) 10 0) * (2 ^ 45 * mom (2 ^ 40) (1 / 2 ^ 45) 10 0)
    + (2 ^ 45 * mom (2 ^ 40) (1 / 2 ^ 45) 10 0) ^ 2 : ℚ) ≤ 2 ^ 62 ∧ mom (2 ^ 40) (1 / 2 ^ 45) 10 0 ≤ 1 := by
  decide +kernel

omit [Nonempty X] in
theorem expect_fst {Y : Type} [Fintype Y] [Nonempty Y] (g : X → ℝ) : 𝔼 x : X × Y, g x.1 = 𝔼 x, g x := by
  rw [← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]

end Upgrade.Shrincs
