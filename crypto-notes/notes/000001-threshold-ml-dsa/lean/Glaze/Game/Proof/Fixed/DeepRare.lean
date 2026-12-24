import Glaze.Game.Proof.Fixed.Plan
import Glaze.Game.Proof.Figures.NormRare
/-! # The sphere rarely passes only through the rim of a cube

If no point of the sphere lies deep in the cube around `a`, the inner cube lies inside the sphere or outside it. Chernoff's inequality
for independent normal coordinates bounds the chance of each case, cell by cell. -/
noncomputable section
namespace Glaze.Game.Fixed
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical Glaze.Game.Qty
open Finset hiding image
open scoped ENNReal

/-- The integer `a`, moved away from zero by `3 s/8`. -/
def moved (s : ℝ) (a : ℤ) : ℝ := a + s * a.sign * (3 / 8)

theorem side {a : Fin 257 → ℤ} (h : ¬ Deep a) : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ τ * ∑ t, moved τ (a t) ^ 2 ≤ τ * 2 ^ 24 := by
  by_contra c
  push Not at c
  have c1 := c 1 (.inl rfl)
  have c2 := c (-1) (.inr rfl)
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc (f := fun s => ∑ t, moved s (a t) ^ 2) (a := -1) (b := 1) (by norm_num)
    (by unfold moved; fun_prop) (show 2 ^ 24 ∈ _ from ⟨by linarith, by linarith⟩)
  refine h ⟨WithLp.toLp 2 fun t => moved s (a t) / 2 ^ 12, ?_, fun t => ?_⟩
  · rw [EuclideanSpace.norm_eq, sqrt_eq_one]
    simp only [norm_eq_abs, sq_abs, div_pow, ← sum_div]
    rw [show ∑ t, moved s (a t) ^ 2 = 2 ^ 24 from e]; norm_num
  · have b : |((a t).sign : ℝ)| ≤ 1 := by rcases Int.sign_trichotomy (a t) with e | e | e <;> simp [e]
    rw [mul_div_cancel₀ _ (by norm_num), moved, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)]
    exact mul_le_of_le_one_left (by norm_num) (mul_le_one₀ (abs_le.2 hs) (abs_nonneg _) b)

/-- The tilted normal mass of one cell. -/
theorem tilted_le (c k A M : ℝ) {h : ℝ} (h0 : 0 ≤ h) (hM : ∀ x, |x| ≤ h → k * x ^ 2 ≤ M) :
    ∫⁻ y in Set.Icc (c - h) (c + h), .ofReal (exp ((k + 1 / 2) * y ^ 2 - A)) ∂gaussianReal 0 1 ≤
      .ofReal ((√(2 * π))⁻¹ * exp (k * c ^ 2 - A + M) * ∫ x in (-h)..h, exp (2 * k * c * x)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF _ _)
    (by fun_prop) measurableSet_Icc]
  refine (setLIntegral_mono' (g := fun y => .ofReal ((√(2 * π))⁻¹ * exp (k * c ^ 2 - A + M) * exp (2 * k * c * (y - c))))
    measurableSet_Icc fun y hy => ?_).trans_eq ?_
  · simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, mul_assoc, ← exp_add, ← exp_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
    linarith [hM (y - c) (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)]
  · rw [← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Icc (by fun_prop)) (.of_forall fun _ => by positivity),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun e => exp (2 * k * c * e)) c, sub_sub_cancel_left, add_sub_cancel_left]

theorem integral_tilt {b : ℝ} (hb : b ≠ 0) (h : ℝ) : ∫ x in (-h)..h, exp (b * x) = (exp (|b| * h) - exp (-(|b| * h))) / |b| := by
  rw [intervalIntegral.integral_comp_mul_left exp hb, integral_exp, smul_eq_mul]
  rcases abs_choice b with e | e <;> rw [e] <;> simp only [mul_neg, neg_mul, neg_neg] <;> field_simp
  ring

/-- The bound for the cell of `± n`, without its constant factor. -/
def share (n : ℕ) : ℝ := if n = 0 then 257 / 2 ^ 16 else
  (exp ((2083 * n - 4 * n ^ 2) / 2 ^ 19) - exp ((-14365 * n - 4 * n ^ 2) / 2 ^ 19)) / (8 * n)
/-- The same at 32 bits, rounded up. -/
def shareUp (n : ℕ) : ℤ := if n = 0 then 257 * 2 ^ 16 else ⌈(2 : ℚ) ^ 32 *
  (((1 - (2083 * n - 4 * n ^ 2 : ℚ) / 2 ^ 27)⁻¹ ^ 256 - (1 + (-14365 * n - 4 * n ^ 2 : ℚ) / 2 ^ 27) ^ 256) / (8 * n))⌉

theorem share_le_up {n : ℕ} (h : n ≤ 1279) : share n ≤ shareUp n / 2 ^ 32 := by
  unfold share shareUp
  split_ifs with z
  · norm_num
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero z)
  have n1 : (n : ℝ) ≤ 1279 := by exact_mod_cast h
  have split (x : ℝ) : exp (x / 2 ^ 19) = exp (x / 2 ^ 27) ^ 256 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ (((Rat.cast_le (K := ℝ)).2 (Int.le_ceil _)).trans_eq (Rat.cast_intCast _))
  push_cast
  rw [split, split]
  gcongr
  · rw [le_inv_comm₀ (exp_pos _) (by nlinarith), ← exp_neg]
    linarith [add_one_le_exp (-((2083 * n - 4 * n ^ 2) / 2 ^ 27 : ℝ))]
  · nlinarith
  · linarith [add_one_le_exp ((-14365 * n - 4 * n ^ 2) / 2 ^ 27 : ℝ)]

theorem share_le_far {n : ℕ} (h : 1279 < n) : share n ≤ 2⁻¹ ^ 17 * exp (-(n : ℝ) ^ 2 / (2 * 512 ^ 2)) := by
  have n1 : (1280 : ℝ) ≤ n := by exact_mod_cast h
  have e : (16 : ℝ) ≤ exp 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 4)
  have a : exp 4 * exp ((2083 * n - 4 * n ^ 2) / 2 ^ 19) ≤ exp (-(n : ℝ) ^ 2 / (2 * 512 ^ 2)) := by
    rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
  rw [share, if_neg (by omega), div_le_iff₀ (by positivity)]
  nlinarith [exp_pos ((2083 * n - 4 * n ^ 2) / 2 ^ 19 : ℝ), exp_pos ((-14365 * n - 4 * n ^ 2) / 2 ^ 19 : ℝ),
    exp_pos (-(n : ℝ) ^ 2 / (2 * 512 ^ 2))]

set_option maxRecDepth 100000 in
theorem shareUp_sum : ∑ a ∈ Icc (-1279 : ℤ) 1279, (shareUp a.natAbs).toNat ≤ 119 * 2 ^ 32 / 100 := by decide +kernel

theorem share_sum : ∑' a : ℤ, ENNReal.ofReal (share a.natAbs) ≤ .ofReal 1.21 := by
  refine (ENNReal.tsum_le_tsum (g := fun a : ℤ => (if a ∈ Icc (-1279 : ℤ) 1279 then
    .ofReal (((shareUp a.natAbs).toNat : ℝ) / 2 ^ 32) else 0) + .ofReal (2⁻¹ ^ 17) *
      .ofReal (exp (-((a : ℝ) - 0) ^ 2 / (2 * 512 ^ 2)))) fun a => ?_).trans ?_
  · split_ifs with h
    · refine le_add_right (ENNReal.ofReal_le_ofReal ((share_le_up (by have := mem_Icc.1 h; omega)).trans ?_))
      gcongr
      exact_mod_cast Int.self_le_toNat _
    · rw [zero_add, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((share_le_far (by rw [mem_Icc] at h; omega)).trans_eq ?_)
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, sub_zero]
  · rw [ENNReal.tsum_add, tsum_eq_sum (s := Icc (-1279 : ℤ) 1279) fun a h => if_neg h, sum_congr rfl fun a h => if_pos h,
      ENNReal.tsum_mul_left, Gauss.tsum_weights (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by positivity) (Gauss.theta_pos (by norm_num) _).le), ← sum_div, ← Nat.cast_sum]
    have s : ((∑ a ∈ Icc (-1279 : ℤ) 1279, (shareUp a.natAbs).toNat : ℕ) : ℝ) ≤ 119 * 2 ^ 32 / 100 :=
      (Nat.cast_le.2 shareUp_sum).trans (Nat.cast_div_le.trans_eq (by norm_num))
    have t := (Gauss.theta_mem (a := 1) (s := 512) one_pos (by norm_num) 0).2
    have d := Gauss.delta_lt_one (a := 1) le_rfl
    have d0 := Gauss.delta_nonneg 1
    have r : √(2 * π) ≤ 2.51 := sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d2]⟩
    have r0 := sqrt_nonneg (2 * π)
    refine ENNReal.ofReal_le_ofReal ?_
    generalize ((∑ a ∈ Icc (-1279 : ℤ) 1279, (shareUp a.natAbs).toNat : ℕ) : ℝ) = x at *
    nlinarith

/-- The weight of a coordinate: a sum over the widened cells that hold it. -/
def tilt (τ y : ℝ) : ℝ≥0∞ := ∑' a : ℤ, (Set.Icc (a / 256 - 257 / 2 ^ 17 : ℝ) (a / 256 + 257 / 2 ^ 17)).indicator
  (fun y => .ofReal (exp ((1024 * τ + 1 / 2) * y ^ 2 - (1024 * τ + 1 / 2) * (moved τ a / 256) ^ 2))) y

theorem measurable_tilt (τ : ℝ) : Measurable (tilt τ) :=
  Measurable.tsum fun _ => Measurable.indicator (by fun_prop) measurableSet_Icc

theorem tilt_le {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) : ∫⁻ y, tilt τ y ∂gaussianReal 0 1 ≤ .ofReal 2⁻¹ := by
  unfold tilt
  rw [lintegral_tsum fun _ => (Measurable.indicator (by fun_prop) measurableSet_Icc).aemeasurable]
  refine (ENNReal.tsum_le_tsum (g := fun a : ℤ => .ofReal ((√(2 * π))⁻¹ * exp (1 / 128)) * .ofReal (share a.natAbs)) fun a => ?_).trans ?_
  · rw [lintegral_indicator measurableSet_Icc, ← ENNReal.ofReal_mul (by positivity)]
    refine (tilted_le _ _ _ (max τ 0 / 128) (by norm_num) fun x hx => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · have := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
      rcases hτ with rfl | rfl <;> norm_num <;> nlinarith [sq_nonneg x]
    rw [mul_assoc (√(2 * π))⁻¹, mul_assoc (√(2 * π))⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sqrt_nonneg _))
    by_cases z : a = 0
    · subst z
      rcases hτ with rfl | rfl <;> norm_num [share, moved]
    have a0 : (0 : ℝ) < |(a : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 z)
    have b : |2 * (1024 * τ) * (a / 256 : ℝ)| = 8 * |(a : ℝ)| := by
      rcases hτ with rfl | rfl <;> simp only [abs_mul, abs_div, abs_neg, abs_one, Nat.abs_ofNat] <;> ring
    have m : moved τ a ^ 2 = |(a : ℝ)| ^ 2 + τ * |(a : ℝ)| * (3 / 4) + 9 / 64 := by
      have s1 : (a.sign : ℝ) * a = |(a : ℝ)| := by exact_mod_cast Int.sign_mul_self_eq_abs a
      have s2 : (a.sign : ℝ) ^ 2 = 1 := by
        rcases Int.sign_trichotomy a with e | e | e
        exacts [by simp [e], absurd (Int.sign_eq_zero_iff_zero.1 e) z, by simp [e]]
      have s3 : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
      rw [moved, sq_abs]
      linear_combination τ * (3 / 4) * s1 + 9 / 64 * τ ^ 2 * s2 + 9 / 64 * s3
    rw [integral_tilt (fun e => by rw [e, abs_zero] at b; linarith), b, share, if_neg (by omega), Nat.cast_natAbs, Int.cast_abs,
      div_pow (a : ℝ), div_pow (moved τ a), m, ← sq_abs (a : ℝ), ← mul_div_assoc (exp _), ← mul_div_assoc (exp _)]
    generalize |(a : ℝ)| = n at *
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have e : exp (1 / 128) * (exp ((2083 * n - 4 * n ^ 2) / 2 ^ 19) - exp ((-14365 * n - 4 * n ^ 2) / 2 ^ 19)) =
        exp (1 / 128 + (-6141 * n - 4 * n ^ 2) / 2 ^ 19) * (exp (8 * n * (257 / 2 ^ 17)) - exp (-(8 * n * (257 / 2 ^ 17)))) := by
      simp only [mul_sub, ← exp_add]
      congr 2 <;> ring
    rw [e]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (sub_nonneg.2 (exp_le_exp.2 (by linarith)))
    rcases hτ with rfl | rfl <;> norm_num <;> linarith
  · rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right share_sum _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    have r : 2.5 ≤ √(2 * π) := le_sqrt_of_sq_le (by linarith [pi_gt_d2])
    have e : exp (1 / 128) ≤ 1.01 := (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, inv_mul_le_iff₀ (by linarith)]
    linarith

set_option exponentiation.threshold 300 in
/-- One side. -/
theorem side_rare {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) : sphereLaw 257 {u | ∃ a : Fin 257 → ℤ, τ * ∑ t, moved τ (a t) ^ 2 ≤ τ * 2 ^ 24 ∧
    ∀ t, |2 ^ 12 * u t - a t| ≤ 1 / 2 + 2⁻¹ ^ 60} ≤ .ofReal (2⁻¹ ^ 213) := by
  have := chiLaw_prob (n := 257) (by norm_num)
  have := sphereLaw_prob (n := 257) (by norm_num)
  set S := {u : Vec 257 | ∃ a : Fin 257 → ℤ, τ * ∑ t, moved τ (a t) ^ 2 ≤ τ * 2 ^ 24 ∧ ∀ t, |2 ^ 12 * u t - a t| ≤ 1 / 2 + 2⁻¹ ^ 60}
  have m : Measurable fun g : Vec 257 => ∏ t, tilt τ (g t) :=
    Finset.measurable_prod _ fun t _ => (measurable_tilt τ).comp (by fun_prop)
  have all : ∫⁻ p, ∏ t, tilt τ ((p.1 • p.2) t) ∂(chiLaw 257).prod (sphereLaw 257) ≤ .ofReal (2⁻¹ ^ 257) := by
    rw [← lintegral_map m (by fun_prop : Measurable fun p : ℝ × Vec 257 => p.1 • p.2), polar 257 (by norm_num), ← map_pi_eq_stdGaussian,
      lintegral_map m (by fun_prop), Pingo.Scores.Proof.lintegral_pi_prod _ fun _ => measurable_tilt τ]
    refine (prod_le_prod' fun _ _ => tilt_le hτ).trans_eq ?_
    rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num)]
  have near : ∀ᵐ p ∂(chiLaw 257).prod (sphereLaw 257), p ∈ Set.Ioc (16 - 2⁻¹ ^ 18 : ℝ) 16 ×ˢ S →
      ENNReal.ofReal 2⁻¹ ≤ ∏ t, tilt τ ((p.1 • p.2) t) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (sphereLaw_ae_norm 257)] with ⟨r, u⟩ (n : ‖u‖ = 1) ⟨hr, a, l, ha⟩
    dsimp only at hr ha ⊢
    have one (t : Fin 257) : ENNReal.ofReal (exp ((1024 * τ + 1 / 2) * (r * u t) ^ 2 - (1024 * τ + 1 / 2) * (moved τ (a t) / 256) ^ 2)) ≤
        tilt τ ((r • u) t) := by
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (a t))
      have e := abs_le.1 (ha t)
      have b : |u t| ≤ 1 := by simpa [n] using PiLp.norm_apply_le u t
      have c : |(16 - r) * u t| ≤ 2⁻¹ ^ 18 * 1 := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ⟨by linarith [hr.2, (by norm_num : (0 : ℝ) ≤ 2⁻¹ ^ 18)], by linarith [hr.1]⟩) b (abs_nonneg _) (by norm_num)
      have c := abs_le.1 c
      rw [Set.indicator_of_mem]
      · rfl
      · change r * u t ∈ _
        constructor <;> linarith [e.1, e.2, c.1, c.2]
    refine le_trans ?_ (prod_le_prod' fun t _ => one t)
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum]
    have s : ∑ t, u t ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, n, one_pow]
    have r0 : 0 < r := lt_trans (by norm_num) hr.1
    have r1 : 256 - 2⁻¹ ^ 13 ≤ r ^ 2 := by nlinarith [hr.1]
    have r2 : r ^ 2 ≤ 256 := by nlinarith [hr.2]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (add_one_le_exp _))
    simp only [sum_sub_distrib, div_pow, mul_pow, ← mul_sum, ← sum_div, s]
    rcases hτ with rfl | rfl <;> linarith
  have markov := ((mul_le_mul_right (measure_mono_ae (s := _ ×ˢ S) near) _).trans
    (mul_meas_ge_le_lintegral₀ (m.comp (by fun_prop : Measurable fun p : ℝ × Vec 257 => p.1 • p.2)).aemeasurable _)).trans all
  rw [Measure.prod_prod] at markov
  have last := (mul_le_mul_right (mul_le_mul_left chi_thin _) _).trans markov
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at last
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1 (last.trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem deepRare : DeepRare := by
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add (side_rare (.inl rfl)) (side_rare (.inr rfl))).trans_eq ?_))
  · rintro u ⟨a, h, ha⟩
    obtain ⟨τ, rfl | rfl, l⟩ := side h
    exacts [.inl ⟨a, l, ha⟩, .inr ⟨a, l, ha⟩]
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), show (2⁻¹ : ℝ) ^ 213 + 2⁻¹ ^ 213 = 2⁻¹ ^ 212 by norm_num,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

end Glaze.Game.Fixed
