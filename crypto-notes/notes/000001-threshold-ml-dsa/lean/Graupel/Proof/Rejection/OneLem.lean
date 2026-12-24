import Graupel.Proof.Rejection.AsmSpec
import Shared.Gauss.Lemmas.RenyiDefsGraupel
open Shared.MldsaGraupel

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG

lemma Dsh_nonneg {τ μ η : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1 / 2) (hμ : 0 ≤ μ) (hη : 0 ≤ η) :
    0 ≤ Dsh τ μ η := by
  unfold Dsh
  have : 0 ≤ (2 * τ + μ) / (1 - τ) := div_nonneg (by linarith) (by linarith)
  nlinarith

lemma add_sq_le {A B α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (A + B) ^ 2 ≤ (α + β) / α * A ^ 2 + (α + β) / β * B ^ 2 := by
  have : (α + β) / α * A ^ 2 + (α + β) / β * B ^ 2 - (A + B) ^ 2 = (β * A - α * B) ^ 2 / (α * β) := by
    field_simp; ring
  have h2 : 0 ≤ (β * A - α * B) ^ 2 / (α * β) := by positivity
  linarith

lemma S_cut {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] {d d' Q : Y → ℝ}
    (hd : Measurable d) (hQ : Measurable Q) (hd0 : ∀ y, 0 ≤ d y) (hdd : ∀ y, d y ≤ d' y)
    (hQ0 : ∀ y, 0 < Q y) (hQi : Integrable Q ν) {C : Set Y} (hC : MeasurableSet C) (a : ℕ)
    (ha : 0 < a) (hI : IntegrableOn (fun y => Q y * (d' y / Q y) ^ a) C ν) :
    Renyi.S a (ν.withDensity fun y => ENNReal.ofReal (C.indicator d y))
        (ν.withDensity fun y => ENNReal.ofReal (Q y)) ≤
      ENNReal.ofReal (∫ y in C, Q y * (d' y / Q y) ^ a ∂ν) := by
  have hfin : IsFiniteMeasure (ν.withDensity fun y => ENNReal.ofReal (Q y)) :=
    isFiniteMeasure_withDensity_ofReal hQi.2
  have hL : Measurable fun y => ENNReal.ofReal (C.indicator d y / Q y) :=
    ((hd.indicator hC).div hQ).ennreal_ofReal
  rw [Renyi.S_of_eq_withDensity (a : ℝ) hL (by
    rw [← withDensity_mul _ hQ.ennreal_ofReal hL]
    congr 1; funext y
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hQ0 y).le, mul_div_cancel₀ _ (hQ0 y).ne'])]
  rw [lintegral_withDensity_eq_lintegral_mul _ hQ.ennreal_ofReal (hL.pow_const _),
    ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun y =>
      mul_nonneg (hQ0 y).le (pow_nonneg (div_nonneg ((hd0 y).trans (hdd y)) (hQ0 y).le) _)),
    ← lintegral_indicator hC]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ C
  · simp only [Pi.mul_apply, Set.indicator_of_mem hy, ENNReal.rpow_natCast]
    rw [← ENNReal.ofReal_pow (div_nonneg (hd0 y) (hQ0 y).le), ← ENNReal.ofReal_mul (hQ0 y).le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hQ0 y).le)
    exact pow_le_pow_left₀ (div_nonneg (hd0 y) (hQ0 y).le)
      (div_le_div_of_nonneg_right (hdd y) (hQ0 y).le) _
  · simp [Set.indicator_of_notMem hy, ha.ne']

end Mldsa.LawG
