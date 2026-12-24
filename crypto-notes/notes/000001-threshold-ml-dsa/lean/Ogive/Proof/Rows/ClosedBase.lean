import Ogive.Proof.Plan.Fit
import Rime.Proof.Figures.Normal
/-! # One count as an integral over the score and the dither -/
noncomputable section
namespace Ogive.Ints.One
open Classical Common Real MeasureTheory ProbabilityTheory
open scoped ENNReal
variable (ρ : Row)

theorem u_pos : 0 < ρ.u₁ := div_pos (log_pos one_lt_two) (by positivity)
theorem B_pos (h : 0 < ρ.bnd) : 0 < ρ.B := div_pos (by exact_mod_cast h) (by positivity)
/-- The score in steps, at the standard normal value x. -/
def score (x : ℝ) : ℝ := (ρ.Λ / 3 + ρ.B ^ 2 / 2 + ρ.B * x) / ρ.u₁
theorem le_score (h : 0 < ρ.bnd) (k : ℤ) (x : ℝ) : k ≤ score ρ x ↔ edge ρ k ≤ x := by
  rw [score, edge, le_div_iff₀ (u_pos ρ), div_le_iff₀ (B_pos ρ h)]
  constructor <;> intro h <;> linarith
theorem single : ρ.normalCount 1 = rounded ρ.g ((ρ.Λ / 3 + ρ.B ^ 2 / 2) / ρ.u₁) (ρ.B / ρ.u₁) := by
  simp [Row.normalCount, each]
theorem sum_eq (F : ℤ → ℝ≥0∞) :
    ∑' k, ρ.normalCount 1 k * F k = ∫⁻ x, ∫⁻ U : unitInterval, F ⌊score ρ x + dither ρ.g U⌋ ∂volume ∂gaussianReal 0 1 := by
  have hf : Measurable fun x : ℝ × unitInterval =>
      ⌊(ρ.Λ / 3 + ρ.B ^ 2 / 2) / ρ.u₁ - ρ.B / ρ.u₁ * x.1 + dither ρ.g x.2⌋ := by unfold dither; fun_prop
  have hF := measurable_of_countable F
  have : (gaussianReal 0 1).IsNegInvariant := ⟨by simpa [Measure.neg] using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  rw [single]
  unfold rounded
  simp only [Measure.toPMF_apply, mul_comm _ (F _)]
  rw [← lintegral_countable', lintegral_map hF hf]
  refine (lintegral_prod _ (hF.comp hf).aemeasurable).trans ?_
  rw [← lintegral_neg_eq_self]
  refine lintegral_congr fun x => lintegral_congr fun U => congrArg (fun t : ℝ => F ⌊t + dither ρ.g U⌋) ?_
  rw [score]; ring

theorem dither_eq (U : ℝ) : dither ρ.g U = log (1 + U * (exp ρ.u₁ - 1)) / ρ.u₁ := by
  have e : (2 : ℝ) ^ (1 / 2 ^ ρ.g : ℝ) = exp ρ.u₁ := by rw [rpow_def_of_pos two_pos, Row.u₁, mul_one_div]
  have := log_pos one_lt_two
  rw [dither, e, Row.u₁]; field_simp
theorem dither_mem (U : unitInterval) : 0 ≤ dither ρ.g U ∧ dither ρ.g U ≤ 1 := by
  have u := u_pos ρ
  have r : 0 < exp ρ.u₁ - 1 := sub_pos.2 (one_lt_exp_iff.2 u)
  have U0 := U.2.1; have U1 := U.2.2
  have p : 0 < 1 + (U : ℝ) * (exp ρ.u₁ - 1) := by positivity
  rw [dither_eq, div_le_one u, log_le_iff_le_exp p]
  exact ⟨div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity))) u.le, by nlinarith⟩
/-- The chance that the dither leaves t in its cell. -/
def keep (t : ℝ) : ℝ := (exp (ρ.u₁ * (1 - Int.fract t)) - 1) / (exp ρ.u₁ - 1)
theorem keep_mem (t : ℝ) : 0 ≤ keep ρ t ∧ keep ρ t ≤ 1 := by
  have u := u_pos ρ
  have r : 0 < exp ρ.u₁ - 1 := sub_pos.2 (one_lt_exp_iff.2 u)
  have f0 := Int.fract_nonneg t; have f1 := Int.fract_lt_one t
  exact ⟨div_nonneg (sub_nonneg.2 (one_le_exp (by nlinarith))) r.le,
    (div_le_one r).2 (sub_le_sub_right (exp_le_exp.2 (by nlinarith)) _)⟩
theorem floor_dither (t : ℝ) (U : unitInterval) : ⌊t + dither ρ.g U⌋ = if (U : ℝ) < keep ρ t then ⌊t⌋ else ⌊t⌋ + 1 := by
  have u := u_pos ρ
  have r : 0 < exp ρ.u₁ - 1 := sub_pos.2 (one_lt_exp_iff.2 u)
  have U0 := U.2.1
  have p : 0 < 1 + (U : ℝ) * (exp ρ.u₁ - 1) := by positivity
  obtain ⟨lo, hi⟩ := dither_mem ρ U
  have c : dither ρ.g U < 1 - Int.fract t ↔ (U : ℝ) < keep ρ t := by
    rw [keep, dither_eq, div_lt_iff₀ u, log_lt_iff_lt_exp p, lt_div_iff₀ r, mul_comm (1 - _)]
    constructor <;> intro h <;> linarith
  have f := Int.floor_add_fract t
  have f0 := Int.fract_nonneg t; have f1 := Int.fract_lt_one t
  split_ifs with h
  · rw [Int.floor_eq_iff]; have := c.2 h; constructor <;> linarith
  · rw [Int.floor_eq_iff]; have := not_lt.1 (mt c.1 h); push_cast; constructor <;> linarith
theorem over_dither (F : ℤ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ U : unitInterval, F ⌊t + dither ρ.g U⌋ = F ⌊t⌋ * .ofReal (keep ρ t) + F (⌊t⌋ + 1) * .ofReal (1 - keep ρ t) := by
  let P : unitInterval := ⟨keep ρ t, keep_mem ρ t⟩
  have e (U : unitInterval) : F ⌊t + dither ρ.g U⌋ =
      (Set.Iio P).indicator (fun _ => F ⌊t⌋) U + (Set.Ici P).indicator (fun _ => F (⌊t⌋ + 1)) U := by
    rw [floor_dither]
    by_cases h : U < P
    · rw [if_pos (show (U : ℝ) < keep ρ t from h), Set.indicator_of_mem (show U ∈ Set.Iio P from h),
        Set.indicator_of_notMem (show U ∉ Set.Ici P from not_le.2 h), add_zero]
    · rw [if_neg (show ¬ (U : ℝ) < keep ρ t from h), Set.indicator_of_notMem (show U ∉ Set.Iio P from h),
        Set.indicator_of_mem (show U ∈ Set.Ici P from not_lt.1 h), zero_add]
  simp only [e]
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Iio), lintegral_indicator_const measurableSet_Iio,
    lintegral_indicator_const measurableSet_Ici, unitInterval.volume_Iio, unitInterval.volume_Ici]
end Ogive.Ints.One
