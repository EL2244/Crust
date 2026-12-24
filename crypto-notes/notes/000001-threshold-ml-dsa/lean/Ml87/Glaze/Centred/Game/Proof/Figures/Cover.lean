import Ml87.Glaze.Centred.Game.Proof.Figures.Plan
import Ml87.Glaze.Centred.Game.Proof.Premises.Shells
-- A copy of `Glaze.Centred.Game.Proof.Figures.Cover` at the constants of ML-DSA-87.
/-! # The covering measure is finite and has all exponential moments, and the functions that it is tested on are tame -/
noncomputable section
namespace Glaze.Game.Qty
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

theorem ends_le {s : ℕ} (h : s < 63) : 0 ≤ lo s ∧ lo s ≤ hi s := by
  have e : ∀ s < 63, lowTable.getD s 0 ≤ highTable.getD s 0 := by decide +kernel
  exact ⟨by unfold lo; positivity, div_le_div_of_nonneg_right (by exact_mod_cast e s h) (by norm_num)⟩

theorem bare_spec : IsProbabilityMeasure bare ∧ 0 ≤ ∫ y, y ∂bare ∧ ∃ M, ∀ᵐ y ∂bare, |y| ≤ M :=
  have h := excessMean' 256 1 (ZMod 32 × ZMod 32) (fun j => lo (shell j.1 j.2)) (fun j => hi (shell j.1 j.2)) zero_le_one
    fun j => ends_le (Prem.shell_lt j.1 j.2)
  ⟨h.1, h.2.1, _, h.2.2⟩
instance : IsProbabilityMeasure bare := bare_spec.1

theorem excess_measurable (l h : ℝ) : Measurable (excess l h) := by unfold excess; fun_prop
instance (b : ℝ) : IsProbabilityMeasure (blur b) := (Measure.isProbabilityMeasure_map_iff (excess_measurable ..).aemeasurable).2 inferInstance
instance (b : ℝ) : IsProbabilityMeasure (worst b) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
instance (b : ℝ) : IsProbabilityMeasure (extreme b) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
theorem two_rpow_ne_top (x : ℝ) : (2 : ℝ≥0∞) ^ x ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top
instance (b : ℝ) : IsFiniteMeasure (cover b) := ⟨by
  simp only [cover, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, (two_rpow_ne_top _).lt_top⟩, (two_rpow_ne_top _).lt_top⟩⟩

theorem integrable_exp_bare (r : ℝ) : Integrable (fun y => exp (r * y)) bare := by
  obtain ⟨M, hM⟩ := bare_spec.2.2
  exact integrable_comp_bdd (f := fun y => exp (r * y)) (by fun_prop) measurable_id hM

theorem integrable_exp_blur (b r : ℝ) : Integrable (fun y => exp (r * y)) (blur b) := by
  rw [blur, integrable_map_measure (by fun_prop) (excess_measurable ..).aemeasurable]
  refine ((integrable_exp_mul_gaussianReal (|r| * 23.6)).add (integrable_exp_mul_gaussianReal (-(|r| * 23.6)))).mono'
    (((excess_measurable ..).const_mul r).exp).aestronglyMeasurable (.of_forall fun x => ?_)
  have h : r * excess 18.25 23.6 x ≤ |r| * 23.6 * |x| := by
    rw [mul_assoc]
    exact (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (abs_excess_le (by norm_num) (by norm_num)) (abs_nonneg r)))
  simp only [Function.comp, Pi.add_apply, Real.norm_of_nonneg (exp_pos _).le]
  rcases abs_choice x with e | e <;> rw [e] at h
  · exact (exp_le_exp.2 h).trans (le_add_of_nonneg_right (exp_pos _).le)
  · exact (exp_le_exp.2 (h.trans_eq (by ring))).trans (le_add_of_nonneg_left (exp_pos _).le)

theorem integrable_exp_worst (b r : ℝ) : Integrable (fun y => exp (r * y)) (worst b) := by
  rw [worst, integrable_map_measure (by fun_prop) (by fun_prop)]
  refine (((integrable_exp_bare (r * b)).mul_prod (integrable_exp_blur b r)).const_mul (exp (r * margin b))).congr (.of_forall fun p => ?_)
  simp only [Function.comp, ← exp_add]; congr 1; ring

theorem integrable_exp_extreme (b r : ℝ) : Integrable (fun y => exp (r * y)) (extreme b) := by
  rw [extreme, integrable_map_measure (by fun_prop) (by fun_prop)]
  refine ((integrable_exp_blur b r).const_mul (exp (r * (margin b + 23.6 * (1 + 2⁻¹ ^ 16) * b)))).congr (.of_forall fun p => ?_)
  simp only [Function.comp, ← exp_add]; congr 1; ring

theorem integrable_exp_cover (b r : ℝ) : Integrable (fun y => exp (r * y)) (cover b) :=
  ((integrable_exp_worst b r).smul_measure (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, two_rpow_ne_top _⟩)).add_measure
    ((integrable_exp_extreme b r).smul_measure (two_rpow_ne_top _))

theorem coverMgf_nonneg (b t : ℝ) : 0 ≤ coverMgf b t := integral_nonneg fun _ => (exp_pos _).le

/-! ## Tame functions -/
theorem Tame.shiftRight {F : ℝ → ℝ} (h : Tame F) (a : ℝ) : Tame fun x => F (x + a) := by
  obtain ⟨c, m, p, C, s, b⟩ := h
  refine ⟨by simpa [Function.comp_def, add_comm] using c.translate_right a, fun x y l => m (by linarith), fun _ => p _,
    C * exp (s * a), s, fun x => (b _).trans_eq ?_⟩
  rw [mul_add, exp_add]; ring

theorem tame_exp {s : ℝ} (h : 0 ≤ s) : Tame fun x => exp (s * x) :=
  ⟨Glaze.Proof.convexOn_exp_mul s, fun _ _ l => exp_le_exp.2 (mul_le_mul_of_nonneg_left l h), fun _ => (exp_pos _).le, 1, s,
    fun _ => (one_mul _).ge⟩

theorem tame_lackLow {s : ℝ} (h : 0.032 ≤ s) (Λ a : ℝ) : Tame fun x => lackLow 128 combTable s Λ (x + a) := by
  have t := combFigures'.2.1
  refine Tame.shiftRight ⟨combConvex' s Λ h, Glaze.Proof.lackLow_mono (by norm_num) t s Λ, Glaze.Proof.lackLow_nonneg s Λ,
    ∫ y, 2 * exp (2 * (y + -Λ)) ∂dither s, 2, fun x => ?_⟩ a
  rw [lackLow, ← integral_mul_const]
  refine integral_mono (Glaze.Proof.integrable_lowMass (by norm_num) t ..)
    (((Glaze.Proof.integrable_exp_dither s (-Λ) 2).const_mul 2).mul_const _) fun y => ?_
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) (Glaze.Proof.low_le (by norm_num) t _)).trans_eq ?_
  simp only [mul_assoc, ← exp_add]; congr 2; ring

end Glaze.Game.Qty
