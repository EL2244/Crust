import Mathlib

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

lemma sum_le_cs (T : Finset ℕ) (ξ w : ℕ → ℝ) (hw : ∀ k ∈ T, 0 < w k) :
    ∑ k ∈ T, ξ k ≤ √((∑ k ∈ T, w k) * ∑ k ∈ T, ξ k ^ 2 / w k) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun k => √(w k)) (fun k => ξ k / √(w k))
  have e1 : ∑ k ∈ T, √(w k) * (ξ k / √(w k)) = ∑ k ∈ T, ξ k :=
    sum_congr rfl fun k hk => by
      have := Real.sqrt_pos.2 (hw k hk); field_simp
  have e2 : ∑ k ∈ T, √(w k) ^ 2 = ∑ k ∈ T, w k :=
    sum_congr rfl fun k hk => Real.sq_sqrt (hw k hk).le
  have e3 : ∑ k ∈ T, (ξ k / √(w k)) ^ 2 = ∑ k ∈ T, ξ k ^ 2 / w k :=
    sum_congr rfl fun k hk => by rw [div_pow, Real.sq_sqrt (hw k hk).le]
  rw [e1, e2, e3] at h
  exact Real.le_sqrt_of_sq_le h

end MoulinTracked.Proof.Signs
