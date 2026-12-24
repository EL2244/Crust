import Glaze.Game.Proof.Line.Plan
/-! # Rejection toward a named measure -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy
open Finset hiding image
open Cost.Leak (expNeg squared)
open scoped ENNReal
variable {β X : Type} [MeasurableSpace X] {p : PMF β} {μ ν : Measure X} {R : β → X → Prop} {ε η τ κ a : ℝ≥0∞}

/-- The kept draws follow `ν` on a set `T` that holds all but `τ` of it. -/
theorem Shadows.target [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : Shadows p μ R ε) {φ : X → ℝ≥0∞} (m : Measurable φ) (one : ∀ x, φ x ≤ 1)
    {ok : β → PMF Bool} (hR : ∀ b x, R b x → ok b true ≤ φ x + η ∧ φ x ≤ ok b true + η) {T : Set X} (mT : MeasurableSet T) (hT : ν Tᶜ ≤ τ)
    (e : μ.withDensity φ = κ • ν.restrict T) (k0 : κ ≠ 0) (k1 : κ ≠ ⊤) (ha : a + (ε + η) + κ * τ ≤ κ) (n : ℕ) (last : β) :
    Shadows (retry n p ok last) ν (fun b x => R b x ∧ φ x ≠ 0) ((1 - a) ^ n + 2 * (ε + η) / a + τ) := by
  have mass : ∫⁻ x, φ x ∂μ = κ * ν T := by
    have := congrArg (· Set.univ) e
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul] using this
  have all : ν T + ν Tᶜ = 1 := by rw [measure_add_measure_compl mT, measure_univ]
  have low : a + (ε + η) ≤ ∫⁻ x, φ x ∂μ := by
    rw [mass]
    rcases eq_or_ne τ ⊤ with rfl | t
    · rw [ENNReal.mul_top k0, add_top] at ha; exact (k1 (top_le_iff.1 ha)).elim
    refine ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top k1 t) (ha.trans ?_)
    rw [← mul_add]
    exact le_mul_of_one_le_right zero_le (all ▸ add_le_add le_rfl hT)
  refine (h.reject m one hR low n last).below fun G mG G1 => ?_
  rw [← lintegral_add_compl G mT, e, lintegral_smul_measure, lintegral_smul_measure, mass]
  refine add_le_add ?_ ((lintegral_mono G1).trans (by simpa using hT))
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc]
  refine le_mul_of_one_le_left zero_le ?_
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inr k0) (.inr k1), one_mul]
  exact mul_le_of_le_one_right zero_le prob_le_one

end Glaze.Game.Line
