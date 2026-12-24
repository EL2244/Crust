import Ml87.Glaze.Joined.Proof.Orders
import Ml87.Glaze.Common.HintMlwe.Proof.Kernel
import Ml87.Glaze.Centred.Game.Proof.Fixed.Tools
import Ml87.Glaze.Centred.Game.Proof.Fixed.DirectionPart
import Ml87.Glaze.Centred.Game.Proof.Fixed.Score
import Ml87.Glaze.Centred.Game.Proof.Fixed.NormalCells
import Ml87.Glaze.Centred.Game.Proof.Fixed.Top
import Ml87.Glaze.Joined.Statement.Fixed
-- A copy of `Glaze.Joined.Proof.Fixed.Mask` at the constants of ML-DSA-87.
/-! # The price of a trial -/
noncomputable section
namespace Glaze.Game.Joined.Fix
open Common hiding Vec
open Common.Gauss MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real
open Fixed.Dir (mean_cells unkept pass_ge inv_le_exp)
open scoped ENNReal NNReal


theorem renyi_le_right {β : Type} {a : ℝ} (ha : 1 < a) {k : ℝ≥0∞} (k0 : k ≠ 0) (kt : k ≠ ⊤) (p : PMF β) {q q' : PMF β} (h : ∀ x, q' x ≤ k * q x) :
    renyi a p q ≤ k ^ (a - 1) * renyi a p q' := by
  rw [renyi, renyi, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have t : k ^ (a - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) kt
  have z : k ^ (a - 1) ≠ 0 := by simp [k0, kt]
  rw [← ENNReal.mul_div_mul_left _ _ z t, ← ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_div_assoc]
  exact mul_le_mul_right (ENNReal.div_le_div_left (ENNReal.rpow_le_rpow (h x) (by linarith)) _) _
/-- A normal value under a Gaussian rounding has the Gaussian density of the summed variance. -/
theorem conv_phi {s σ : ℝ} (hσ : 0 < σ) (e : σ ^ 2 = s ^ 2 + 16 ^ 2) (n : ℝ) : ∫⁻ z, .ofReal (phi1 16 (n - s * z)) ∂gaussianReal 0 1 = .ofReal (phi1 σ n) := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ) = (16 / σ) ^ 2 := ⟨⟨_, by positivity⟩, rfl⟩
  have v0 : v ≠ 0 := fun h => (show (0 : ℝ) < (16 / σ) ^ 2 by positivity).ne' (hv ▸ congrArg NNReal.toReal h)
  have m : Measurable fun z : ℝ => ENNReal.ofReal (phi1 16 (n - s * z)) := by unfold phi1 rho; fun_prop
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF ..) m, ← mul_one (ENNReal.ofReal (phi1 σ n)),
    ← lintegral_gaussianPDF_eq_one (s * n / σ ^ 2) v0, ← lintegral_const_mul _ (measurable_gaussianPDF ..)]
  refine lintegral_congr fun z => ?_
  have p : 0 < √(2 * π) := by positivity
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..), ← ENNReal.ofReal_mul (show 0 ≤ phi1 σ n from div_nonneg (rho_pos ..).le (by positivity))]
  congr 1
  simp only [gaussianPDFReal, phi1, rho, NNReal.coe_one, mul_one, sub_zero, hv]
  rw [sqrt_mul (by positivity) (_ ^ 2), sqrt_sq (by positivity), mul_div_assoc', mul_assoc, ← exp_add, div_mul_eq_mul_div, mul_left_comm, ← exp_add,
    show -z ^ 2 / 2 + -(n - s * z) ^ 2 / (2 * 16 ^ 2) = -n ^ 2 / (2 * σ ^ 2) + -(z - s * n / σ ^ 2) ^ 2 / (2 * (16 / σ) ^ 2) by
      rw [div_pow, e]; field_simp; ring]
  field_simp
theorem mix_le {s σ : ℝ} (hσ : 3 ≤ σ) (e : σ ^ 2 = s ^ 2 + 16 ^ 2) (n : ℤ) : mix (gaussianReal 0 1) (fun z => gauss 16 (s * z)) n ≤ .ofReal (exp (2⁻¹ ^ 108)) * gauss σ 0 n := by
  rw [mix_apply _ fun b => (HintMlwe.measurable_gauss 16 b).comp (measurable_const_mul s)]
  have m : Measurable fun z : ℝ => ENNReal.ofReal (phi1 16 (n - s * z)) := by unfold phi1 rho; fun_prop
  refine (lintegral_mono (g := fun z => .ofReal (1 + 2⁻¹ ^ 109) * .ofReal (phi1 16 (n - s * z))) fun z => ?_).trans ?_
  · have a := (Fixed.gauss_near (s := 16) (by norm_num) (s * z) n).2
    have b : 0 ≤ (gauss 16 (s * z) n).toReal := ENNReal.toReal_nonneg
    beta_reduce
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal (PMF.apply_ne_top (gauss 16 (s * z)) n)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · have a := (Fixed.gauss_near hσ 0 n).1
    rw [lintegral_const_mul _ m, conv_phi (by linarith) e, ← ENNReal.ofReal_toReal (PMF.apply_ne_top (gauss σ 0) n), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (exp_pos _).le]
    rw [sub_zero] at a
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left a (by positivity)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (add_one_le_exp _)) ENNReal.toReal_nonneg
theorem entry_near {T : Trier} {η : ℝ} (h : T.Meets η) :
    renyi 16384 (normalWord.bind fun x => rounded (T.centre x) (T.keep x)) (gauss 7873920) ≤ .ofReal (exp (16383 * (1.005 * 2⁻¹ ^ 95))) := by
  obtain ⟨W, mW, cW, hW⟩ := Fixed.normalCells
  set s := √(7873920 ^ 2 - 16 ^ 2 : ℝ)
  have s0 : 0 ≤ s := sqrt_nonneg _
  have s1 : s ≤ 2 ^ 23 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have pass := pass_ge _ (by positivity) unkept
  have mass (x) : normalWord x ≤ .ofReal (exp (1.00001 * 2⁻¹ ^ 95)) * gaussianReal 0 1 (W ⁻¹' {x}) := by
    have := ((ratioLe_given_of_le pass).mono (inv_le_exp (by positivity) (by norm_num))) x
    rwa [unif_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow, ← cW x] at this
  have kept {x} (hx : x ∈ normalWord.support) : x.Kept := given_passes (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by norm_num)) pass).ne' hx
  have chain := Fixed.chains _ _ _ 16384 normalWord (fun x => (gaussianReal 0 1)[|W ⁻¹' {x}]) (gaussianReal 0 1) (fun _ => .ofReal (exp (1.00001 * 2⁻¹ ^ 95)))
    (fun x => rounded (T.centre x) (T.keep x)) (fun z => gauss 16 (s * z)) (fun _ => .ofReal (exp (2⁻¹ ^ 91 + 16383 * (64 * (1.001 * 2⁻¹ ^ 55) ^ 2)))) (by norm_num)
    ⟨fun x => cond_isProbabilityMeasure (by rw [cW]; simp), measurable_const, fun t ht => (mean_cells mW mass (Set.subset_univ _) ht).trans_eq (by simp)⟩
    (fun b => (HintMlwe.measurable_gauss 16 b).comp (measurable_const_mul s)) measurable_const fun x hx => ae_cond_of_forall_mem (mW (measurableSet_singleton x)) fun z hz => by
      obtain rfl : W z = x := hz
      obtain ⟨c, k⟩ := h.centre _ (kept hx)
      have d : |T.centre (W z) - s * z| ≤ 1.001 * 2⁻¹ ^ 55 := (abs_sub_le _ (s * normalAt (W z)) _).trans ((add_le_add c (show _ ≤ 2 ^ 23 * 2⁻¹ ^ 98 by
        rw [← mul_sub, abs_mul, abs_of_nonneg s0]; exact mul_le_mul s1 ((hW z).1 (kept hx)).1 (abs_nonneg _) (by norm_num))).trans (by norm_num))
      refine (renyi_rounded k _).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _)))
      exact mul_le_mul (by norm_num) (sq_le_sq' (abs_le.1 d).1 (abs_le.1 d).2) (sq_nonneg _) (by norm_num)
  refine (renyi_le_right (by norm_num) (by simp [exp_pos]) ENNReal.ofReal_ne_top _ (mix_le (s := s) (by norm_num) (by rw [sq_sqrt (by norm_num)]; ring))).trans
    ((mul_le_mul_right chain _).trans ?_)
  rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_rpow_of_pos (exp_pos _), ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, ← exp_mul,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by norm_num))
theorem testPriced : TestPriced := by
  refine ⟨fun T η η0 h => ⟨70.4 * 2⁻¹ ^ 95, η, by positivity, η0, le_rfl, (renyi_each_pow (by norm_num) 70 fun _ => entry_near h).trans ?_, fun y z => ?_⟩, ?_⟩
  · rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by norm_num))
  · refine (RatioLe.renyi_le (by norm_num) (h.verdict y z)).trans ?_
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), mul_comm, exp_mul]
    exact ENNReal.ofReal_le_ofReal (rpow_le_rpow (by positivity) (by linarith [add_one_le_exp η]) (by norm_num))
  · rw [show (-87.3 : ℝ) = -0.3 - (87 : ℕ) by norm_num, Fixed.split_rpow]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right (Fixed.le_rpow_of (y := 0.81) 10 3 (by norm_num) (by norm_num) (by norm_num)) (by positivity))

end Glaze.Game.Joined.Fix
