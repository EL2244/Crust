import Ml87.Glaze.Centred.Game.Proof.Premises.Chi
-- A copy of `Glaze.Centred.Game.Proof.Premises.Marginal` at the constants of ML-DSA-87.
/-! # One coordinate of a uniform direction -/
noncomputable section
namespace Glaze.Game.Prem
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real
open Finset hiding image
open scoped ENNReal

/-- The first coordinate `t` of a standard normal vector is independent of the length `s` of the others. -/
theorem sphere_split (n : ℕ) (hn : 0 < n) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) : ∫⁻ u, ψ (u 0) ∂sphereLaw (n + 1) =
    ∫⁻ s, ∫⁻ t, ψ (t / √(t ^ 2 + s ^ 2)) ∂gaussianReal 0 1 ∂chiLaw n := by
  have m : Measurable fun p : ℝ × ℝ => ψ (p.1 / √(p.1 ^ 2 + p.2 ^ 2)) := by fun_prop
  have m' : Measurable fun p : ℝ × (Fin n → ℝ) => ψ (p.1 / √(p.1 ^ 2 + ‖WithLp.toLp 2 p.2‖ ^ 2)) := by fun_prop
  have m₁ : Measurable fun s => ∫⁻ t, ψ (t / √(t ^ 2 + s ^ 2)) ∂gaussianReal 0 1 := m.lintegral_prod_left'
  have m₂ : Measurable fun x : Vec n => ∫⁻ t, ψ (t / √(t ^ 2 + ‖x‖ ^ 2)) ∂gaussianReal 0 1 := m₁.comp measurable_norm
  rw [← lintegral_norm hn m₁, sphereLaw_eq_map n.succ_pos,
    lintegral_map (by fun_prop) (by fun_prop), ← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian,
    lintegral_map (by fun_prop) (by fun_prop),
    lintegral_map m₂ (by fun_prop),
    ← lintegral_prod_symm _ m'.aemeasurable,
    ← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0).lintegral_comp m']
  refine lintegral_congr fun x => ?_
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  simp [div_eq_inv_mul, Fin.tail]

/-- The change of variable `t = s u / √(1 - u²)`. -/
theorem lintegral_slope {s : ℝ} (hs : 0 < s) (G : ℝ → ℝ → ℝ≥0∞) : ∫⁻ t, G t (t / √(t ^ 2 + s ^ 2)) =
    ∫⁻ u in Set.Ioo (-1) 1, ENNReal.ofReal (s * (√(1 - u ^ 2))⁻¹ ^ 3) * G (s * (u * (√(1 - u ^ 2))⁻¹)) u := by
  have pos {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have back {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
      s * (u * (√(1 - u ^ 2))⁻¹) / √((s * (u * (√(1 - u ^ 2))⁻¹)) ^ 2 + s ^ 2) = u := by
    have a := sqrt_pos.2 (pos hu)
    have b := sq_sqrt (pos hu).le
    generalize √(1 - u ^ 2) = w at a b
    rw [show (s * (u * w⁻¹)) ^ 2 + s ^ 2 = (s * w⁻¹) ^ 2 by field_simp; linarith, sqrt_sq (by positivity)]
    field_simp
  have onto : (fun u => s * (u * (√(1 - u ^ 2))⁻¹)) '' Set.Ioo (-1) 1 = Set.univ := Set.eq_univ_of_forall fun t => by
    have a : 0 < √(t ^ 2 + s ^ 2) := sqrt_pos.2 (by positivity)
    have b := sq_sqrt (show 0 ≤ t ^ 2 + s ^ 2 by positivity)
    generalize √(t ^ 2 + s ^ 2) = w at a b
    refine ⟨t / w, abs_lt.1 ?_, ?_⟩
    · rw [abs_div, abs_of_pos a, div_lt_one a]
      exact abs_lt_of_sq_lt_sq (by nlinarith) a.le
    · dsimp only
      rw [show 1 - (t / w) ^ 2 = (s / w) ^ 2 by field_simp; linarith, sqrt_sq (by positivity)]
      field_simp
  have := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun u => s * (u * (√(1 - u ^ 2))⁻¹))
    (f' := fun u => s * (√(1 - u ^ 2))⁻¹ ^ 3) (s := Set.Ioo (-1) 1) measurableSet_Ioo (fun u hu => ?_)
    (fun u hu v hv e => by rw [← back hu, ← back hv]; dsimp only at e; rw [e]) fun t => G t (t / √(t ^ 2 + s ^ 2))
  · rw [onto, Measure.restrict_univ] at this
    rw [this]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    rw [back hu, abs_of_nonneg (by positivity)]
  · have a := sqrt_pos.2 (pos hu)
    have b := sq_sqrt (pos hu).le
    have d := ((hasDerivAt_id' u).mul
      ((((hasDerivAt_pow 2 u).const_sub 1).sqrt (pos hu).ne').inv a.ne')).const_mul s
    refine (d.congr_deriv ?_).hasDerivWithinAt
    simp only [Pi.inv_apply]
    generalize √(1 - u ^ 2) = w at a b
    field_simp
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    linarith

/-- The density, up to its constant. -/
theorem marginal_shape : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ →
    ∫⁻ u, ψ (u 0) ∂sphereLaw 257 = ∫⁻ t in Set.Ioo (-1) 1, C * .ofReal ((1 - t ^ 2) ^ 127) * ψ t := by
  set I := ∫⁻ r in Set.Ioi 0, ENNReal.ofReal (chiDensity 256 r) with hI
  set J := ∫⁻ r in Set.Ioi 0, ENNReal.ofReal (chiDensity (256 + 1) r) with hJ
  have I0 : I⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (polar_norms (n := 256) (by norm_num)).2.2.1
  refine ⟨I⁻¹ * .ofReal (√(2 * π))⁻¹ * J, ENNReal.mul_ne_top (ENNReal.mul_ne_top I0 ENNReal.ofReal_ne_top)
    (polar_norms (n := 257) (by norm_num)).2.2.2, fun ψ hψ => ?_⟩
  have m : Measurable fun p : ℝ × ℝ => ψ (p.1 / √(p.1 ^ 2 + p.2 ^ 2)) := by fun_prop
  let K : ℝ → ℝ → ℝ≥0∞ := fun s u => .ofReal ((√(2 * π))⁻¹ * (√(1 - u ^ 2))⁻¹ ^ 3) * ψ u *
    .ofReal (s ^ 256 * exp (-((√(1 - u ^ 2))⁻¹ * s) ^ 2 / 2))
  have inner : ∀ s ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (chiDensity 256 s) * ∫⁻ t, ψ (t / √(t ^ 2 + s ^ 2)) ∂gaussianReal 0 1 =
      ∫⁻ u in Set.Ioo (-1) 1, K s u := fun s hs => by
    have s0 : 0 < s := hs
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
    refine (congrArg _ (lintegral_slope s0 fun t u => gaussianPDF 0 1 t * ψ u)).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have a : 0 < √(1 - u ^ 2) := sqrt_pos.2 (by nlinarith [hu.1, hu.2])
    have b := sq_sqrt (show 0 ≤ 1 - u ^ 2 by nlinarith [hu.1, hu.2])
    simp only [K, gaussianPDF, gaussianPDFReal, chiDensity]
    generalize √(1 - u ^ 2) = w at a b
    have e : -(w⁻¹ * s) ^ 2 / 2 = -s ^ 2 / 2 + -(s * (u * w⁻¹) - 0) ^ 2 / (2 * (1 : NNReal)) := by
      push_cast; field_simp; linear_combination s ^ 2 * b
    rw [mul_right_comm _ (ψ u), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), e, exp_add]
    congr 2
    simp only [NNReal.coe_one, mul_one]; ring
  rw [sphere_split 256 (by norm_num) hψ, lintegral_chi _ (m.lintegral_prod_left' (μ := gaussianReal 0 1)),
    setLIntegral_congr_fun measurableSet_Ioi inner, lintegral_lintegral_swap (Measurable.aemeasurable (by unfold K; fun_prop)),
    ← lintegral_const_mul' _ _ I0]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have a : 0 < √(1 - u ^ 2) := sqrt_pos.2 (by nlinarith [hu.1, hu.2])
  have b := sq_sqrt (show 0 ≤ 1 - u ^ 2 by nlinarith [hu.1, hu.2])
  simp only [K]
  rw [lintegral_const_mul _ (by fun_prop), chi_scale 256 (inv_pos.2 a), ← hJ, inv_inv]
  generalize √(1 - u ^ 2) = w at a b
  rw [← b, ENNReal.ofReal_mul (by positivity), show (w ^ 2) ^ 127 = w⁻¹ ^ 3 * w ^ (256 + 1) by field_simp,
    ENNReal.ofReal_mul (p := w⁻¹ ^ 3) (by positivity)]
  ring

/-- The first coordinate of a uniform unit vector of `ℝ²⁵⁷` has the density `c (1 - u²)¹²⁷` on `[-1, 1]`. -/
theorem marginal : ∃ c : ℝ, 0 < c ∧ c ≤ 8.5 ∧ ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ →
    ∫⁻ u, ψ (u 0) ∂sphereLaw 257 = ∫⁻ t in Set.Icc (-1) 1, .ofReal (c * (1 - t ^ 2) ^ 127) * ψ t := by
  obtain ⟨C, hC, h⟩ := marginal_shape
  lift C to NNReal using hC with c
  have law (ψ : ℝ → ℝ≥0∞) (hψ : Measurable ψ) :
      ∫⁻ u, ψ (u 0) ∂sphereLaw 257 = ∫⁻ t in Set.Icc (-1) 1, .ofReal (c * (1 - t ^ 2) ^ 127) * ψ t := by
    simp only [h ψ hψ, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have one := law (fun _ => 1) measurable_const
  haveI := sphereLaw_prob (n := 257) (by norm_num)
  simp only [lintegral_const, measure_univ, mul_one] at one
  refine ⟨c, c.coe_nonneg.lt_of_ne fun e => ?_, ?_, law⟩
  · simp [← e] at one
  · have low : ∫⁻ t in Set.Ioc (-0.088 : ℝ) 0.088, ENNReal.ofReal (c * (1 - 127 * t ^ 2)) ≤ 1 := by
      rw [one]
      refine le_trans (setLIntegral_mono' measurableSet_Ioc fun t ht => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left ?_ c.coe_nonneg)) (lintegral_mono_set fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have := one_add_mul_le_pow (a := -t ^ 2) (by nlinarith [ht.1, ht.2]) 127
      push_cast at this
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => mul_nonneg c.coe_nonneg
        (by linarith [sq_le_sq' ht.1.le ht.2, show (0.088 : ℝ) ^ 2 ≤ 1 / 127 by norm_num])),
      ENNReal.ofReal_le_one, ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const] at low
    norm_num at low
    linarith

end Glaze.Game.Prem
