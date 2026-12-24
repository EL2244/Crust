import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! The counting steps of Theorem 6, the lower bound on the number of label bits in an entry. -/
open Finset
namespace CollisionCounting

theorem hit_sq {α} [Fintype α] (p : α → ℝ) (S : Finset α) :
    (∑ x ∈ S, p x) ^ 2 ≤ S.card * ∑ x, p x ^ 2 :=
  sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i, Fintype (α i)]

theorem coll_prod (p : ∀ i, α i → ℝ) :
    ∑ x : ∀ i, α i, (∏ i, p i (x i)) ^ 2 = ∏ i, ∑ a, p i a ^ 2 := by
  simp only [← prod_pow]
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-- A product law with collision probabilities ≤ eps i gives (mass of S)^2 ≤ |S| ∏ eps i. -/
theorem prod_hit (p : ∀ i, α i → ℝ) (eps : ι → ℝ) (h : ∀ i, ∑ a, p i a ^ 2 ≤ eps i)
    (S : Finset (∀ i, α i)) : (∑ x ∈ S, ∏ i, p i (x i)) ^ 2 ≤ S.card * ∏ i, eps i := by
  refine (hit_sq _ S).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [coll_prod]
  exact prod_le_prod₀ (fun i _ => sum_nonneg (fun _ _ => sq_nonneg _)) (fun i _ => h i)

/-- If tuples are determined by one of ≤ 2^n secrets and 2^(n+2) ∏ eps ≤ 1, an independent tuple
is consistent with probability ≤ 1/2 (the real one always is). -/
theorem half [∀ i, DecidableEq (α i)] {σ} [Fintype σ] (g : σ → ∀ i, α i) (n : ℕ)
    (hn : Fintype.card σ ≤ 2 ^ n) (p : ∀ i, α i → ℝ) (eps : ι → ℝ)
    (h : ∀ i, ∑ a, p i a ^ 2 ≤ eps i) (he : 2 ^ (n + 2) * ∏ i, eps i ≤ 1) :
    ∑ x ∈ univ.image g, ∏ i, p i (x i) ≤ 1 / 2 := by
  have a := prod_hit p eps h (univ.image g)
  have b : ((univ.image g).card : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (card_image_le.trans (by simpa using hn))
  have c : 0 ≤ ∏ i, eps i :=
    prod_nonneg (fun i _ => (sum_nonneg (fun _ _ => sq_nonneg _)).trans (h i))
  have d := mul_le_mul_of_nonneg_right b c
  have e : (2 : ℝ) ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; norm_num [mul_comm]
  rw [e] at he
  by_contra hc
  nlinarith

/-- Hybrid step: a total gap d over W steps has a step with gap ≥ d / W. -/
theorem hybrid (H : ℕ → ℝ) (W : ℕ) (hW : 0 < W) (d : ℝ) (h : d ≤ H 0 - H W) :
    ∃ i < W, d / W ≤ H i - H (i + 1) := by
  by_contra hc
  have hc' : ∀ i ∈ range W, H i - H (i + 1) < d / W := fun i hi =>
    lt_of_not_ge (fun x => hc ⟨i, mem_range.1 hi, x⟩)
  have := sum_lt_sum_of_nonempty (nonempty_range_iff.2 hW.ne') hc'
  rw [sum_range_sub', sum_const, card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ (by exact_mod_cast hW.ne')] at this
  linarith
#print axioms prod_hit
#print axioms half
#print axioms hybrid
end CollisionCounting
