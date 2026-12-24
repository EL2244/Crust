import Ml87.Glaze.Centred.Game.Proof.Fixed.Plan
import Ml87.Glaze.Centred.Game.Proof.Figures.Tables
-- A copy of `Glaze.Centred.Game.Proof.Fixed.ShortRare` at the constants of ML-DSA-87.
/-! # A normal vector of 257 entries is rarely shorter than 6 -/
noncomputable section
namespace Glaze.Game.Fixed
open MeasureTheory ProbabilityTheory Real Pingo.Scores.Proof Glaze.Game.Qty

theorem chi_short : (chiLaw 257).real (Set.Ioc 0 6.0001) ≤ 2 ^ (-209.5 : ℝ) := by
  have o : (0 : ℝ) < odds 128 := Rat.cast_pos.2 (odds_pos _)
  have c : lowerSum 6.0001 1 0 256 ≤ 2⁻¹ ^ 210 * 1.414 * (odds 128 * 1.253314) * expLo (6.0001 ^ 2 / 2) := by decide +kernel
  have c := (Rat.cast_le (K := ℝ)).2 c
  have e := expLo_le (x := 6.0001 ^ 2 / 2) (by positivity)
  have l := (lowerPart_mem (r := 6.0001) (by norm_num) 0 256 (by norm_num)).2
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, Rat.cast_ofScientific, Rat.cast_div] at c e l
  have p : 2⁻¹ ^ 210 * 1.414 ≤ (2 : ℝ) ^ (-209.5 : ℝ) := by
    rw [show (-209.5 : ℝ) = -(210 : ℕ) + 1 / 2 by norm_num, rpow_add two_pos, rpow_neg zero_le_two, rpow_natCast, inv_pow, ← sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le (by norm_num)) (by positivity)
  rw [chi_Ioc (by norm_num) le_rfl (by norm_num), chiTotal_eq, div_le_iff₀ (by positivity)]
  refine l.trans ?_
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  refine c.trans ((mul_le_mul_of_nonneg_left e (by positivity)).trans ?_)
  gcongr
  exact root_mem.1

theorem shortRare : ShortRare := by
  have := chiLaw_prob (n := 257) (by norm_num)
  have := sphereLaw_prob (n := 257) (by norm_num)
  rw [ShortRare, ← polar 257 (by norm_num), Measure.map_apply (by fun_prop) (measurableSet_lt (by fun_prop) (by fun_prop))]
  refine (measure_mono_ae (t := Set.Ioc (0 : ℝ) 6.0001 ×ˢ Set.univ) ?_).trans ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (chi_ae_pos 257),
      Measure.quasiMeasurePreserving_snd.ae (sphereLaw_ae_norm 257)] with ⟨r, u⟩ (r0 : 0 < r) (n : ‖u‖ = 1) (h : ‖r • u‖ < 6.0001)
    rw [norm_smul, n, mul_one, norm_of_nonneg r0.le] at h
    exact ⟨⟨r0, h.le⟩, trivial⟩
  · rw [Measure.prod_prod, measure_univ, mul_one, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal chi_short

end Glaze.Game.Fixed
