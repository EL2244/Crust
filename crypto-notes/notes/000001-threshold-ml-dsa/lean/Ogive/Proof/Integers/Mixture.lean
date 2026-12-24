import Ogive.Proof.Integers.MixtureCells
import Common.Tools.Ratio
import Rime.Proof.Figures.NormalGrid
/-! # The exact count lies above a mixture of discrete Gaussians -/
noncomputable section
namespace Ogive.Ints
open Common Common.Gauss Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace Mix

/-- The sum over the second pad value is a Gaussian sum. -/
theorem inner {σ B w : ℝ} (hσ : 1.99 ≤ σ) (hB : 0 < B) (e : B ^ 2 = (-w) ^ 2 * σ ^ 2 + σ ^ 2) (h' : 1.99 ≤ σ * σ / B) (c : ℤ → ℝ) (y : ℝ)
    (n : ℤ) (hc : ∀ j : ℤ, n - c j = y - -w * j) : mean (gauss σ) (fun j => gauss σ (c j) n) ≤
      .ofReal ((1 + 1 / 2 ^ 111) / (1 - 1 / 2 ^ 111) ^ 2 * (rho B y / (B * √(2 * π)))) := by
  have p : 0 < σ := by linarith
  set lo : ℝ := σ * √(2 * π) * (1 - 1 / 2 ^ 111) with hlo
  have l0 : 0 < lo := by rw [hlo]; have : (0 : ℝ) < 1 - 1 / 2 ^ 111 := by norm_num
                         positivity
  have r := rho_pos B y
  have each (j : ℤ) : gauss σ 0 j * gauss σ (c j) n ≤
      .ofReal (rho B y / (lo * lo) * rho (σ * σ / B) (j - -w * σ ^ 2 * y / B ^ 2)) := by
    rw [gauss_apply p.ne', gauss_apply p.ne', ← ENNReal.ofReal_mul (div_pos (rho_pos _ _) (theta_pos p _)).le, sub_zero, hc,
      div_mul_div_comm, Rime.Constants.rho_mul (-w) j y p p e, div_mul_eq_mul_div]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (mul_pos r (rho_pos _ _)).le (by positivity) ?_)
    exact mul_le_mul (Rime.Constants.theta_near hσ _).1 (Rime.Constants.theta_near hσ _).1 l0.le (theta_pos p _).le
  refine (ENNReal.tsum_le_tsum each).trans ?_
  rw [Rime.Constants.tsum_rho (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (Rime.Constants.theta_near h' _).2 (by positivity)).trans (le_of_eq ?_))
  rw [hlo]; field_simp

/-- The law of ⌊C - s ξ + D(U)⌋. -/
def fine {D : ℝ → ℝ} (mD : Measurable D) (C s : ℝ) : PMF ℤ :=
  let μ : Measure (ℝ × unitInterval) := (gaussianReal 0 1).prod volume
  have : IsProbabilityMeasure (μ.map fun x => ⌊C - s * x.1 + D x.2⌋) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2 inferInstance
  (μ.map fun x => ⌊C - s * x.1 + D x.2⌋).toPMF

theorem fine_ratio {σ w : ℝ} (hσ : 2 ^ 56 ≤ σ) (w0 : 0 ≤ w) (w1 : w ≤ 32) {D : ℝ → ℝ} {N : ℕ} [NeZero N] (hD : ContinuousOn D (Icc 0 1))
    (mD : Measurable D) (slow : Slow D N) (C : ℝ) : RatioLe (.ofReal (1 + 1 / 2 ^ 100))
      (do let k ← unif (Fin N); let j ← gauss σ; gauss σ (C - w * j + (mid D N k - 1 / 2))) (fine mD C (σ * √(1 + w ^ 2))) := fun n => by
  have hN := NeZero.pos N
  have p : (0 : ℝ) < N := by exact_mod_cast hN
  have s0 : 0 < σ := lt_of_lt_of_le (by norm_num) hσ
  have r1 : 1 ≤ √(1 + w ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have r2 : √(1 + w ^ 2) ≤ 33 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  set B := σ * √(1 + w ^ 2) with hB
  have B1 : 2 ^ 56 ≤ B := by nlinarith
  have B0 : 0 < B := lt_of_lt_of_le (by norm_num) B1
  have e : B ^ 2 = (-w) ^ 2 * σ ^ 2 + σ ^ 2 := by rw [hB, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h' : 1.99 ≤ σ * σ / B := by rw [le_div_iff₀ B0, hB]; nlinarith
  have c : 1 - 1 / 2 ^ 111 ≤ 1 - 1 / (2 * B ^ 2) := by
    have : (2 : ℝ) ^ 111 ≤ 2 * B ^ 2 := by nlinarith
    gcongr
  have num : (1 + 1 / 2 ^ 111) / (1 - 1 / 2 ^ 111) ^ 2 ≤ (1 + 1 / 2 ^ 100) * (1 - 1 / (2 * B ^ 2)) ^ 2 :=
    le_trans (by norm_num) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) c 2) (by norm_num))
  rw [fine, Measure.toPMF_apply, Measure.map_apply (by fun_prop) (measurableSet_singleton n)]
  refine le_trans ?_ (mul_le_mul_right (fine_mass (le_trans (by norm_num) B1) hN hD mD slow C n) _)
  rw [← mean_ind_eq]
  simp only [mean_bind']
  simp only [mean_ind_eq]
  have step (k : ℕ) := inner (le_trans (by norm_num) hσ) B0 e h' (fun j => C - w * j + (mid D N k - 1 / 2))
    (-(C - n - 1 / 2 + mid D N k)) n fun j => by ring
  refine (mean_mono _ fun (k : Fin N) _ => step k).trans ?_
  have pos (x : ℝ) : 0 ≤ rho B x / (B * √(2 * π)) := (div_pos (rho_pos _ _) (by positivity)).le
  rw [mean_unif, Fintype.card_fin, ← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (by norm_num) (pos _),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos p, ← ENNReal.ofReal_mul (by norm_num), Finset.sum_range, Finset.mul_sum,
    Finset.sum_div]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun k _ => ?_)
  rw [rho_neg]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right num (pos _)) p.le).trans (le_of_eq ?_)
  ring

/-- The dither in units. -/
def scaled (g : ℕ) (u : ℝ) : ℝ := 2 ^ (65 - g) * dither g u
theorem measurable_scaled (g : ℕ) : Measurable (scaled g) := by unfold scaled dither; fun_prop
theorem kappa {g : ℕ} (hg : 3 ≤ g) : 0 ≤ (2 : ℝ) ^ (1 / 2 ^ g : ℝ) - 1 ∧ (2 : ℝ) ^ (1 / 2 ^ g : ℝ) - 1 ≤ 1 / 8 := by
  have a : (1 / 2 ^ g : ℝ) ≤ 1 / 2 ^ 3 := by gcongr; norm_num
  have b := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) (p := 1 / 2 ^ g) (by positivity) (a.trans (by norm_num))
  rw [one_add_one_eq_two] at b
  exact ⟨sub_nonneg.2 (Real.one_le_rpow (by norm_num) (by positivity)), by linarith⟩
theorem continuous_scaled {g : ℕ} (hg : 3 ≤ g) : ContinuousOn (scaled g) (Icc 0 1) := by
  have k := (kappa hg).1
  unfold scaled dither
  refine continuousOn_const.mul (continuousOn_const.mul (ContinuousOn.div_const (ContinuousOn.log (by fun_prop) fun u hu => ?_) _))
  have := mul_nonneg hu.1 k
  linarith
theorem log_slow {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : log a - log b ≤ |a - b| := by
  rw [← Real.log_div (by linarith) (by linarith)]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one (by linarith)]
  exact (div_le_div_of_nonneg_right (le_abs_self _) (by linarith)).trans (div_le_self (abs_nonneg _) hb)
theorem slow_scaled {g : ℕ} (hg : 3 ≤ g) (hg' : g ≤ 65) : Slow (scaled g) (2 ^ 64) := fun u hu v hv => by
  obtain ⟨k0, k1⟩ := kappa hg
  unfold scaled dither
  set κ := (2 : ℝ) ^ (1 / 2 ^ g : ℝ) - 1
  have l := Real.log_two_gt_d9
  have a : 1 ≤ 1 + u * κ := by have := mul_nonneg hu.1 k0; linarith
  have b : 1 ≤ 1 + v * κ := by have := mul_nonneg hv.1 k0; linarith
  have d : |log (1 + u * κ) - log (1 + v * κ)| ≤ |u - v| * κ := by
    have e : |1 + u * κ - (1 + v * κ)| = |u - v| * κ := by rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_nonneg k0]
    exact abs_sub_le_iff.2 ⟨e ▸ log_slow a b, by rw [← e, abs_sub_comm]; exact log_slow b a⟩
  rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hg', ← mul_sub, ← sub_div, abs_mul, abs_div, abs_of_pos (by positivity),
    abs_of_pos (a := log 2) (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have := abs_nonneg (u - v)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left k1 this]

theorem rounded_eq (g : ℕ) (C s : ℝ) :
    rounded g (C / 2 ^ (65 - g)) (s / 2 ^ (65 - g)) = (fine (measurable_scaled g) C s).map fun n : ℤ => n >>> (65 - g) := by
  have m := measurable_scaled g
  refine PMF.toMeasure_injective ?_
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _), rounded, fine, Measure.toPMF_toMeasure, Measure.toPMF_toMeasure,
    Measure.map_map (measurable_of_countable _) (by fun_prop)]
  congr 1; funext x
  rw [Function.comp, Int.shiftRight_eq_div_pow, ← Int.floor_div_natCast, scaled]
  congr 1; push_cast; field_simp
theorem le_ς : 2 ^ 56 ≤ ς := Real.le_sqrt_of_sq_le (by norm_num)
end Mix
open Mix

theorem mixture : Mixture := by
  intro g hg
  have h : 3 ≤ g ∧ g ≤ 65 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; omega
  refine ⟨fun k => mid (scaled g) (2 ^ 64) k - 1 / 2, fun k hk => ?_, fun C w w0 w1 => ?_⟩
  · have := mid_near (by positivity) (continuous_scaled h.1) (slow_scaled h.1 h.2) hk (left_mem_Icc.2 (cell_le _ k))
    rw [Nat.cast_pow, Nat.cast_ofNat, scaled, abs_le] at this
    exact abs_le.2 ⟨by linarith [this.2], by linarith [this.1]⟩
  · have := (fine_ratio le_ς w0 w1 (continuous_scaled h.1) (measurable_scaled g) (slow_scaled h.1 h.2) C).map
      fun n : ℤ => n >>> (65 - g)
    rw [← rounded_eq] at this
    convert this using 1
    exact ext_mean fun φ => by simp only [mean_map, mean_bind', mean_pure']
end Ogive.Ints
