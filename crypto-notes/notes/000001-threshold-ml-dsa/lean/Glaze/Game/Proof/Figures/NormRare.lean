import Glaze.Game.Proof.Figures.SphereTails
import Pingo.Scores.Proof.Product
import Common.Tools.GaussTheta
/-! # A rounded direction is rarely long

A direction with a radius just below 16 is a normal vector near the lattice point of its rounding. Chernoff's inequality for
independent normal coordinates bounds the chance of this event, cell by cell. -/
noncomputable section
namespace Glaze.Game.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest
open Finset hiding image
open scoped ENNReal RealInnerProductSpace Nat

/-- The tilted normal mass of one cell. -/
theorem cell_le (c A : ℝ) {h m : ℝ} (h0 : 0 ≤ h) (m0 : 0 ≤ m + 1 / 2) :
    ∫⁻ y in Set.Icc (c - h) (c + h), .ofReal (exp (A - m * y ^ 2)) ∂gaussianReal 0 1 ≤
      .ofReal (2 * h / √(2 * π) * exp (A - (m + 1 / 2) * c ^ 2 + h ^ 2 / 6 * (-(2 * (m + 1 / 2) * c)) ^ 2)) := by
  set k := m + 1 / 2 with hk
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF _ _)
    (by fun_prop) measurableSet_Icc]
  refine (lintegral_mono (g := fun y => .ofReal ((√(2 * π))⁻¹ * exp (A - k * c ^ 2) * exp (-(2 * k * c) * (y - c)))) fun y => ?_).trans ?_
  · simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, mul_assoc, ← exp_add, ← exp_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
    have := mul_nonneg m0 (sq_nonneg (y - c))
    have : m = k - 1 / 2 := by rw [hk]; ring
    rw [this]; nlinarith
  · rw [← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Icc (by fun_prop)) (.of_forall fun _ => by positivity),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun e => exp (-(2 * k * c) * e)) c, sub_sub_cancel_left, add_sub_cancel_left]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (integral_exp_flat h0 _) (by positivity)).trans_eq ?_)
    rw [exp_add]; ring

/-- The weight of a coordinate: a sum over the widened cells that hold it. -/
def cells (y : ℝ) : ℝ≥0∞ := ∑' a : ℤ, (Set.Icc (a / 256 - 513 / 2 ^ 18 : ℝ) (a / 256 + 513 / 2 ^ 18)).indicator
  (fun y => .ofReal (exp (510.83 * (a / 256) ^ 2 - 511.5 * y ^ 2))) y

theorem measurable_cells : Measurable cells :=
  Measurable.tsum fun _ => Measurable.indicator (by fun_prop) measurableSet_Icc

theorem cells_le : ∫⁻ y, cells y ∂gaussianReal 0 1 ≤ .ofReal 1.002 := by
  have p : 0 < √(2 * π) := by positivity
  unfold cells
  rw [lintegral_tsum fun _ => (Measurable.indicator (by fun_prop) measurableSet_Icc).aemeasurable]
  refine (ENNReal.tsum_le_tsum (g := fun a : ℤ => .ofReal (2 * (513 / 2 ^ 18) / √(2 * π)) *
    .ofReal (exp (-((a : ℝ) - 0) ^ 2 / (2 * 256 ^ 2)))) fun a => ?_).trans ?_
  · rw [lintegral_indicator measurableSet_Icc, ← ENNReal.ofReal_mul (by positivity)]
    refine (cell_le _ _ (by norm_num) (by norm_num)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)))
    nlinarith [sq_nonneg (a : ℝ)]
  · rw [ENNReal.tsum_mul_left, Gauss.tsum_weights (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    have d : Gauss.delta 2 ≤ 2⁻¹ ^ 20 := Gauss.delta_two_le.trans (by
      rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]
      exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (Gauss.theta_mem two_pos (by norm_num) 0).2 (by positivity)).trans ?_)
    calc _ = 2 * (513 / 2 ^ 18) * 256 * (1 + Gauss.delta 2) := by field_simp
      _ ≤ _ := by linarith

set_option exponentiation.threshold 300 in
/-- The chi distribution gives a thin interval below 16 its due mass, up to a small factor. -/
theorem chi_thin : ENNReal.ofReal (2⁻¹ ^ 25) ≤ chiLaw 257 (Set.Ioc (16 - 2⁻¹ ^ 18) 16) := by
  set D : ℝ := 256 ^ 128 * exp (-128) with hD
  have D0 : 0 < D := by positivity
  have up : ∫⁻ r in Set.Ioi 0, ENNReal.ofReal (chiDensity 257 r) ≤ .ofReal (64 * D) := by
    refine (lintegral_mono (g := fun r => .ofReal (3 * D * exp (-(1 / 256) * r ^ 2))) fun r => ENNReal.ofReal_le_ofReal ?_).trans ?_
    · have a : 127 / 128 * r ^ 2 / 256 ≤ exp (127 / 128 * r ^ 2 / 256 - 1) := by linarith [add_one_le_exp (127 / 128 * r ^ 2 / 256 - 1)]
      have b := pow_le_pow_left₀ (by positivity) a 128
      rw [← exp_nat_mul, div_pow, div_le_iff₀ (by positivity), mul_pow, ← pow_mul] at b
      have c : (1 : ℝ) ≤ 3 * (127 / 128) ^ 128 := by norm_num
      have e : exp ((128 : ℕ) * (127 / 128 * r ^ 2 / 256 - 1)) * exp (-r ^ 2 / 2) = exp (-128) * exp (-(1 / 256) * r ^ 2) := by
        rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
      have r0 : 0 ≤ r ^ (2 * 128) := (even_two_mul 128).pow_nonneg r
      rw [chiDensity, hD]
      generalize (256 : ℝ) ^ 128 = P, (127 / 128 : ℝ) ^ 128 = Q at *
      calc r ^ (2 * 128) * exp (-r ^ 2 / 2) ≤ 3 * (Q * r ^ (2 * 128)) * exp (-r ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (exp_pos _).le
        _ ≤ 3 * (exp ((128 : ℕ) * (127 / 128 * r ^ 2 / 256 - 1)) * P) * exp (-r ^ 2 / 2) := by gcongr
        _ = _ := by linear_combination 3 * P * e
    · rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq (by norm_num)).const_mul _).integrableOn
        (.of_forall fun _ => by positivity), integral_const_mul, integral_gaussian_Ioi]
      have : √(π / (1 / 256)) ≤ 32 := sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_le_four]⟩
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have low : ENNReal.ofReal (D / 2 * 2⁻¹ ^ 18) ≤ ∫⁻ r in Set.Ioc (16 - 2⁻¹ ^ 18) 16, ENNReal.ofReal (chiDensity 257 r) := by
    refine le_trans (le_of_eq ?_) (setLIntegral_mono' (f := fun _ => .ofReal (D / 2)) measurableSet_Ioc fun r hr => ENNReal.ofReal_le_ofReal ?_)
    · rw [setLIntegral_const, volume_Ioc, sub_sub_cancel, ENNReal.ofReal_mul (by positivity)]
    · have a : (256 : ℝ) ^ 128 / 2 ≤ r ^ 256 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hr.1.le 256)
      have r0 : 0 < r := lt_trans (by norm_num) hr.1
      have b : exp (-128) ≤ exp (-r ^ 2 / 2) := exp_le_exp.2 (by nlinarith [hr.2])
      rw [chiDensity, hD, mul_div_right_comm]
      exact mul_le_mul a b (exp_pos _).le (by positivity)
  rw [chiLaw, Measure.smul_apply, withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.2 ((Set.Ioc_subset_Ioi_self).trans (Set.Ioi_subset_Ioi (by norm_num))), smul_eq_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul' (ENNReal.inv_le_inv.2 up) low)
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp; norm_num

set_option exponentiation.threshold 300 in
theorem normRare : NormRare := by
  have := chiLaw_prob (n := 257) (by norm_num)
  have := sphereLaw_prob (n := 257) (by norm_num)
  unfold NormRare
  set S := {u : Vec 257 | 4101 ^ 2 < ∑ t, round (2 ^ 12 * u t) ^ 2}
  have m : Measurable fun g : Vec 257 => ∏ t, cells (g t) := Finset.measurable_prod _ fun t _ => measurable_cells.comp (by fun_prop)
  have all : ∫⁻ p, ∏ t, cells ((p.1 • p.2) t) ∂(chiLaw 257).prod (sphereLaw 257) ≤ .ofReal 2 := by
    rw [← lintegral_map m (by fun_prop : Measurable fun p : ℝ × Vec 257 => p.1 • p.2), polar 257 (by norm_num), ← map_pi_eq_stdGaussian,
      lintegral_map m (by fun_prop), Pingo.Scores.Proof.lintegral_pi_prod _ fun _ => measurable_cells]
    refine (prod_le_prod' fun _ _ => cells_le).trans ?_
    rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have near : ∀ᵐ p ∂(chiLaw 257).prod (sphereLaw 257), p ∈ Set.Ioc (16 - 2⁻¹ ^ 18 : ℝ) 16 ×ˢ S →
      ENNReal.ofReal (exp (147 : ℕ)) ≤ ∏ t, cells ((p.1 • p.2) t) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (sphereLaw_ae_norm 257)] with ⟨r, u⟩ (n : ‖u‖ = 1) ⟨hr, hu⟩
    dsimp only at hr hu ⊢
    let a (t : Fin 257) : ℤ := round (2 ^ 12 * u t)
    have one (t : Fin 257) : ENNReal.ofReal (exp (510.83 * (a t / 256) ^ 2 - 511.5 * (r * u t) ^ 2)) ≤ cells ((r • u) t) := by
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (a t))
      have e := abs_le.1 (abs_sub_round (2 ^ 12 * u t))
      have b : |u t| ≤ 1 := by simpa [n] using PiLp.norm_apply_le u t
      have c : |(16 - r) * u t| ≤ 2⁻¹ ^ 18 * 1 := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ⟨by linarith [hr.2, (by norm_num : (0 : ℝ) ≤ 2⁻¹ ^ 18)], by linarith [hr.1]⟩) b (abs_nonneg _) (by norm_num)
      have c := abs_le.1 c
      rw [Set.indicator_of_mem]
      · rfl
      · change r * u t ∈ _
        constructor <;> simp only [a] <;> linarith [e.1, e.2, c.1, c.2]
    refine le_trans ?_ (prod_le_prod' fun t _ => one t)
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum]
    have s : ∑ t, u t ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, n, one_pow]
    have l : (4101 : ℝ) ^ 2 ≤ ∑ t, (a t : ℝ) ^ 2 := by exact_mod_cast (show (4101 : ℤ) ^ 2 < ∑ t, a t ^ 2 from hu).le
    have r0 : 0 < r := lt_trans (by norm_num) hr.1
    have r2 : r ^ 2 ≤ 256 := by nlinarith [hr.2]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    simp only [sum_sub_distrib, div_pow, mul_pow, ← mul_sum, ← sum_div, s]
    push_cast; linarith
  have markov := ((mul_le_mul_right (measure_mono_ae (s := _ ×ˢ S) near) _).trans
    (mul_meas_ge_le_lintegral₀ (m.comp (by fun_prop : Measurable fun p : ℝ × Vec 257 => p.1 • p.2)).aemeasurable _)).trans all
  rw [Measure.prod_prod] at markov
  have big : (2 : ℝ) ^ 206 ≤ exp (147 : ℕ) := by
    rw [← exp_one_pow]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 147)
  have last := (mul_le_mul' (ENNReal.ofReal_le_ofReal big) (mul_le_mul_left chi_thin _)).trans markov
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), show (2 : ℝ) ^ 206 * 2⁻¹ ^ 25 = 2 * 2 ^ 180 by norm_num,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, mul_assoc] at last
  rw [← ENNReal.inv_pow, ENNReal.le_inv_iff_mul_le, mul_comm]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 (last.trans_eq (mul_one _).symm)

end Glaze.Game.Qty
