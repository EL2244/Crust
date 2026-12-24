import Shared.Gauss.Lemmas.RenyiDefs
import Moulin.Proof.Renyi.AsmSpec
open Shared.Mldsa

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi

lemma Dsh_bound {τ τ' μ η P Q R E : ℝ} (hτ : τ ≤ τ') (h0 : 0 ≤ τ) (h1 : τ' < 1 / 2) (hμ : 0 ≤ μ)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hE1 : 1 ≤ E) (hE : E ≤ 1 + μ) (hP : |P - E| ≤ τ) (hQ : |Q - 1| ≤ τ)
    (hu : R ≤ (1 + η) * P) (hl : (1 - η) * P ≤ R) : |R / Q - 1| ≤ Dsh τ μ η := by
  obtain ⟨p1, p2⟩ := abs_le.1 hP
  obtain ⟨q1, q2⟩ := abs_le.1 hQ
  have hQ0 : 0 < Q := by linarith
  have ht : 0 < 1 - τ := by linarith
  set d := (2 * τ + μ) / (1 - τ) with hd
  have hd0 : 0 ≤ d := by positivity
  have hdm : d * (1 - τ) = 2 * τ + μ := by rw [hd]; field_simp
  have hdQ : 2 * τ + μ ≤ d * Q := by nlinarith
  have u1 : P ≤ (1 + d) * Q := by nlinarith
  have l1 : (1 - d) * Q ≤ P := by nlinarith
  unfold Dsh
  rw [← hd, abs_le]
  constructor
  · have : (2 - (1 + d) * (1 + η)) * Q ≤ R := by
      have a1 := mul_le_mul_of_nonneg_left l1 (by linarith : 0 ≤ 1 - η)
      have a2 : 0 ≤ d * η * Q := by positivity
      nlinarith
    have := (le_div_iff₀ hQ0).2 this
    linarith
  · have : R ≤ (1 + d) * (1 + η) * Q := by
      have a1 := mul_le_mul_of_nonneg_left u1 (by linarith : 0 ≤ 1 + η)
      nlinarith
    have := (div_le_iff₀ hQ0).2 this
    linarith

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

end Moulin.Proof.Renyi
