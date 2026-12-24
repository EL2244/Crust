import Mathlib

open MeasureTheory ProbabilityTheory Matrix Finset Set
open scoped NNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad.StepP

namespace RhoP

lemma geom_Icc {X : ℝ} (hX : X ≠ 1) (a : ℕ) :
    ∀ N : ℕ, a ≤ N + 1 → ∑ n ∈ Icc a N, X ^ n + X ^ (N + 1) / (1 - X) = X ^ a / (1 - X) := by
  have h1 : (1 - X) ≠ 0 := sub_ne_zero.2 (Ne.symm hX)
  intro N
  induction N with
  | zero =>
    intro ha
    interval_cases a
    · simp; field_simp; ring
    · simp
  | succ N ih =>
    intro ha
    rcases Nat.lt_or_ge (N + 1) a with h | h
    · have : a = N + 2 := by omega
      subst this
      simp [Finset.Icc_eq_empty (by omega : ¬ (N + 2 ≤ N + 1))]
    · rw [Finset.sum_Icc_succ_top h, ← ih h]
      field_simp
      ring

lemma tail_mono {X Y : ℝ} (h0 : 0 ≤ X) (hXY : X ≤ Y) (hY : Y < 1) (k : ℕ) :
    X ^ k / (1 - X) ≤ Y ^ k / (1 - Y) :=
  div_le_div₀ (pow_nonneg (h0.trans hXY) _) (pow_le_pow_left₀ h0 hXY k) (by linarith) (by linarith)

end RhoP

end Mldsa.LawG.Ad.StepP
