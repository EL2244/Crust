import Mathlib

open Classical Finset
open scoped ComplexConjugate

namespace Aggregate.Iop.Oracle.Flow

variable {C V B : Type} [Fintype C] [Fintype V] [Fintype B]

theorem layer_cake {X : Type} [Fintype X] (lam f : X → ℝ) (Lv Bd : ℝ) (hL : 0 ≤ Lv)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ Lv)
    (hB : ∀ t ∈ Set.Ioc 0 Lv, |∑ x, (if t ≤ f x then 1 else 0) * lam x| ≤ Bd) :
    |∑ x, f x * lam x| ≤ Lv * Bd := by
  have anti : ∀ x, Antitone fun t : ℝ => if t ≤ f x then (1 : ℝ) else 0 := by
    intro x s t hst
    by_cases h : t ≤ f x
    · simp [h, hst.trans h]
    · simp only [h, if_false]; split_ifs <;> norm_num
  have int : ∀ x a b, IntervalIntegrable (fun t : ℝ => if t ≤ f x then (1 : ℝ) else 0)
      MeasureTheory.volume a b := fun x a b => (anti x).intervalIntegrable
  have one : ∀ x, ∫ t in (0 : ℝ)..Lv, (if t ≤ f x then (1 : ℝ) else 0) = f x := by
    intro x
    rw [← intervalIntegral.integral_add_adjacent_intervals (int x 0 (f x)) (int x (f x) Lv)]
    have p1 : ∫ t in (0 : ℝ)..f x, (if t ≤ f x then (1 : ℝ) else 0) =
        ∫ _ in (0 : ℝ)..f x, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
      rw [Set.uIoc_of_le (hf x).1] at ht
      simp [ht.2]
    have p2 : ∫ t in (f x)..Lv, (if t ≤ f x then (1 : ℝ) else 0) = ∫ _ in (f x)..Lv, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
      rw [Set.uIoc_of_le (hf x).2] at ht
      simp [not_le.mpr ht.1]
    rw [p1, p2]; simp
  have swap : ∑ x, f x * lam x =
      ∫ t in (0 : ℝ)..Lv, ∑ x, (if t ≤ f x then (1 : ℝ) else 0) * lam x := by
    rw [intervalIntegral.integral_finsetSum fun x _ => (int x 0 Lv).mul_const (lam x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_mul_const, one]
  rw [swap]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Lv) (C := Bd)
    (f := fun t => ∑ x, (if t ≤ f x then (1 : ℝ) else 0) * lam x) (fun t ht => by
      rw [Set.uIoc_of_le hL] at ht; exact hB t ht)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hL] at this
  linarith

end Aggregate.Iop.Oracle.Flow
