import Ogive.Proof.Plan.Attempt
import Rime.Proof.Figures.Normal
/-! # The dither: a rounded value keeps the mean of its power -/
noncomputable section
namespace Ogive
open Classical Common Real MeasureTheory ProbabilityTheory
open scoped ENNReal
open Rime.Constants (nv nv_exp)

/-- The mean of F at the rounding of t with a uniform point of the dither. -/
def kernel (g : ℕ) (F : ℤ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := ∫⁻ U : unitInterval, F ⌊t + dither g U⌋
theorem measurable_point (g : ℕ) : Measurable fun x : ℝ × unitInterval => ⌊x.1 + dither g x.2⌋ := by unfold dither; fun_prop
theorem measurable_kernel (g : ℕ) (F : ℤ → ℝ≥0∞) : Measurable (kernel g F) :=
  Measurable.lintegral_prod_right' (f := fun x : ℝ × unitInterval => F ⌊x.1 + dither g x.2⌋)
    ((measurable_of_countable F).comp (measurable_point g))
theorem mean_rounded (g : ℕ) (m σ : ℝ) (F : ℤ → ℝ≥0∞) : mean (rounded g m σ) F = nv σ fun u => kernel g F (m - u) := by
  have hf : Measurable fun x : ℝ × unitInterval => ⌊m - σ * x.1 + dither g x.2⌋ := by unfold dither; fun_prop
  have hF := measurable_of_countable F
  unfold mean rounded
  simp only [Measure.toPMF_apply, mul_comm _ (F _)]
  rw [← lintegral_countable', lintegral_map hF hf]
  exact lintegral_prod _ (hF.comp hf).aemeasurable

namespace Row
variable (ρ : Row)
theorem u₁_pos : 0 < ρ.u₁ := div_pos (log_pos one_lt_two) (by positivity)
theorem ϱ_pos : 0 < ρ.ϱ := exp_pos _
theorem ϱ_lt_one : ρ.ϱ < 1 := exp_lt_one_iff.2 (neg_neg_of_pos ρ.u₁_pos) |>.trans_le le_rfl
theorem ϱ_rpow (x : ℝ) : ρ.ϱ ^ x = exp (-(ρ.u₁ * x)) := by rw [ϱ, ← exp_mul, neg_mul]
theorem dither_eq (U : ℝ) : dither ρ.g U = log (1 + U * (exp ρ.u₁ - 1)) / ρ.u₁ := by
  have e : (2 : ℝ) ^ (1 / 2 ^ ρ.g : ℝ) = exp ρ.u₁ := by rw [rpow_def_of_pos two_pos, u₁, mul_one_div]
  have := log_pos one_lt_two
  rw [dither, e, u₁]; field_simp
/-- The rounding stays at the floor below a threshold of the uniform point, and else it rises by one. -/
theorem floor_dither (t : ℝ) (U : unitInterval) : ⌊t + dither ρ.g U⌋ =
    if (U : ℝ) < (exp (ρ.u₁ * (1 - Int.fract t)) - 1) / (exp ρ.u₁ - 1) then ⌊t⌋ else ⌊t⌋ + 1 := by
  have u := ρ.u₁_pos
  have r : 0 < exp ρ.u₁ - 1 := sub_pos.2 (one_lt_exp_iff.2 u)
  have U0 := U.2.1; have U1 := U.2.2
  have p : 0 < 1 + (U : ℝ) * (exp ρ.u₁ - 1) := by positivity
  have lo : 0 ≤ dither ρ.g U := by
    rw [dither_eq]; exact div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity))) u.le
  have hi : dither ρ.g U ≤ 1 := by
    rw [dither_eq, div_le_one u, log_le_iff_le_exp p]; nlinarith
  have c : dither ρ.g U < 1 - Int.fract t ↔ (U : ℝ) < (exp (ρ.u₁ * (1 - Int.fract t)) - 1) / (exp ρ.u₁ - 1) := by
    rw [dither_eq, div_lt_iff₀ u, log_lt_iff_lt_exp p, lt_div_iff₀ r, mul_comm (1 - _)]
    constructor <;> intro h <;> linarith
  have f := Int.floor_add_fract t
  have f0 := Int.fract_nonneg t; have f1 := Int.fract_lt_one t
  split_ifs with h
  · rw [Int.floor_eq_iff]; have := c.2 h; constructor <;> linarith
  · rw [Int.floor_eq_iff]; have := not_lt.1 (mt c.1 h); push_cast; constructor <;> linarith
theorem kernel_pow (t : ℝ) : kernel ρ.g (fun n => .ofReal (ρ.ϱ ^ n)) t = .ofReal (ρ.ϱ ^ t) := by
  have u := ρ.u₁_pos
  have r : 0 < exp ρ.u₁ - 1 := sub_pos.2 (one_lt_exp_iff.2 u)
  have f0 := Int.fract_nonneg t; have f1 := Int.fract_lt_one t
  set p := (exp (ρ.u₁ * (1 - Int.fract t)) - 1) / (exp ρ.u₁ - 1) with hp
  have p0 : 0 ≤ p := div_nonneg (sub_nonneg.2 (one_le_exp (by nlinarith))) r.le
  have p1 : p ≤ 1 := (div_le_one r).2 (sub_le_sub_right (exp_le_exp.2 (by nlinarith)) _)
  let P : unitInterval := ⟨p, p0, p1⟩
  have e (U : unitInterval) : ENNReal.ofReal (ρ.ϱ ^ ⌊t + dither ρ.g U⌋) = (Set.Iio P).indicator (fun _ => .ofReal (ρ.ϱ ^ ⌊t⌋)) U +
      (Set.Ici P).indicator (fun _ => .ofReal (ρ.ϱ ^ (⌊t⌋ + 1))) U := by
    rw [floor_dither, ← hp]
    by_cases h : U < P
    · rw [if_pos (show (U : ℝ) < p from h), Set.indicator_of_mem (show U ∈ Set.Iio P from h),
        Set.indicator_of_notMem (show U ∉ Set.Ici P from not_le.2 h), add_zero]
    · rw [if_neg (show ¬ (U : ℝ) < p from h), Set.indicator_of_notMem (show U ∉ Set.Iio P from h),
        Set.indicator_of_mem (show U ∈ Set.Ici P from not_lt.1 h), zero_add]
  have z (k : ℤ) : 0 ≤ ρ.ϱ ^ k := (zpow_pos ρ.ϱ_pos k).le
  simp only [kernel, e]
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Iio), lintegral_indicator_const measurableSet_Iio,
    lintegral_indicator_const measurableSet_Ici, unitInterval.volume_Iio, unitInterval.volume_Ici, ← ENNReal.ofReal_mul (z _),
    ← ENNReal.ofReal_mul (z _), ← ENNReal.ofReal_add (mul_nonneg (z _) p0) (mul_nonneg (z _) (sub_nonneg.2 p1))]
  refine congrArg _ ?_
  have a : ρ.ϱ * exp ρ.u₁ = 1 := by rw [ϱ, ← exp_add, neg_add_cancel, exp_zero]
  have b : ρ.ϱ ^ t = ρ.ϱ ^ ⌊t⌋ * (ρ.ϱ * exp (ρ.u₁ * (1 - Int.fract t))) := by
    rw [← rpow_intCast, ϱ_rpow, ϱ_rpow, ϱ, ← exp_add, ← exp_add]
    congr 1; nth_rewrite 1 [← Int.floor_add_fract t]; ring
  have c : p * (exp ρ.u₁ - 1) = exp (ρ.u₁ * (1 - Int.fract t)) - 1 := div_mul_cancel₀ _ r.ne'
  rw [b, zpow_add_one₀ ρ.ϱ_pos.ne']
  show ρ.ϱ ^ ⌊t⌋ * p + ρ.ϱ ^ ⌊t⌋ * ρ.ϱ * (1 - p) = _
  linear_combination ρ.ϱ ^ ⌊t⌋ * (ρ.ϱ * c - p * a)
end Row

theorem ditherMean : DitherMean := fun ρ m σ => by
  rw [mean_rounded]
  simp only [Row.kernel_pow, Row.ϱ_rpow]
  have := nv_exp (-(σ * ρ.u₁)) (-(ρ.u₁ * m))
  rw [neg_sq, exp_add] at this
  rw [← this]
  exact lintegral_congr fun z => by congr 2; ring
/-- A real sum against a law, as a mean. -/
theorem tsum_toReal {α : Type} (p : PMF α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) :
    ∑' a, (p a).toReal * φ a = (mean p fun a => .ofReal (φ a)).toReal := by
  rw [mean, ENNReal.tsum_toReal_eq fun a => ENNReal.mul_ne_top (p.apply_ne_top a) ENNReal.ofReal_ne_top]
  exact tsum_congr fun a => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h a)]
theorem dithers : Dithers := fun ρ m σ => by
  rw [tsum_toReal _ fun n => (zpow_pos ρ.ϱ_pos n).le, ditherMean,
    ENNReal.toReal_ofReal (mul_pos (rpow_pos_of_pos ρ.ϱ_pos _) (exp_pos _)).le]
end Ogive
