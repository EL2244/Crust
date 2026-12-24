import Glaze.Proof.Cheaters
/-! # The first coordinate of a uniform unit vector

In dimension `2 m + 3` its density on `(-1, 1)` is `(1 - x²)^m` over the integral of this function. The proof writes a standard
normal vector as its first coordinate and the length of the rest, and changes variables twice. -/
noncomputable section
namespace Pingo.Bound.Size
open MeasureTheory ProbabilityTheory Real Set Glaze
open scoped ENNReal

/-- A vector from its first coordinate and the rest. -/
lemma lintegral_split (n : ℕ) {G : ℝ → ℝ → ℝ≥0∞} (hG : Measurable fun p : ℝ × ℝ => G p.1 p.2) :
    ∫⁻ x : Vec (n + 1), G (x 0) ‖x‖ = ∫⁻ a, ∫⁻ y : Vec n, G a √(a ^ 2 + ‖y‖ ^ 2) := by
  have m1 : Measurable fun x : Vec (n + 1) => G (x 0) ‖x‖ := hG.comp (by fun_prop : Measurable fun x : Vec (n + 1) => (x 0, ‖x‖))
  have m2 : Measurable fun p : ℝ × (Fin n → ℝ) => G p.1 √(p.1 ^ 2 + ‖WithLp.toLp 2 p.2‖ ^ 2) :=
    hG.comp (by fun_prop : Measurable fun p : ℝ × (Fin n → ℝ) => (p.1, √(p.1 ^ 2 + ‖WithLp.toLp 2 p.2‖ ^ 2)))
  rw [← (PiLp.volume_preserving_toLp (Fin (n + 1))).lintegral_comp m1]
  have e : ∀ x : Fin (n + 1) → ℝ, G (WithLp.toLp 2 x 0) ‖WithLp.toLp 2 x‖ =
      (fun p : ℝ × (Fin n → ℝ) => G p.1 √(p.1 ^ 2 + ‖WithLp.toLp 2 p.2‖ ^ 2))
        (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 x) := fun x => by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_succ, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.tail]
  simp_rw [e]
  rw [(volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).lintegral_comp m2, Measure.volume_eq_prod,
    lintegral_prod _ m2.aemeasurable]
  refine lintegral_congr fun a => ?_
  exact (PiLp.volume_preserving_toLp (Fin n)).lintegral_comp (f := fun y : Vec n => G a √(a ^ 2 + ‖y‖ ^ 2))
    (hG.comp (by fun_prop : Measurable fun y : Vec n => (a, √(a ^ 2 + ‖y‖ ^ 2))))

/-- A function of the length alone. -/
lemma lintegral_radial {n : ℕ} (hn : 0 < n) {G : ℝ → ℝ≥0∞} (hG : Measurable G) : ∫⁻ y : Vec n, G ‖y‖ =
    (∫⁻ r in Ioi 0, .ofReal (r ^ (n - 1)) * G r) * (volume : Measure (Vec n)).toSphere univ := by
  rw [lintegral_polar hn (F := fun y => G ‖y‖) (hG.comp measurable_norm), lintegral_prod _ (by fun_prop), finrank_vec,
    ← lintegral_volumeIoiPow _ hG, ← lintegral_const]
  refine lintegral_congr fun u => lintegral_congr fun r => ?_
  rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg r.2.le]

/-- From the length of the rest to the whole length. -/
lemma lintegral_length (m : ℕ) (a : ℝ) (G : ℝ → ℝ≥0∞) : ∫⁻ r in Ioi 0, .ofReal (r ^ (2 * m + 1)) * G √(a ^ 2 + r ^ 2) =
    ∫⁻ R in Ioi |a|, .ofReal ((R ^ 2 - a ^ 2) ^ m * R) * G R := by
  have pos {r : ℝ} (h : 0 < r) : 0 < a ^ 2 + r ^ 2 := by positivity
  have im : (fun r => √(a ^ 2 + r ^ 2)) '' Ioi 0 = Ioi |a| := by
    ext R
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith [pow_pos (show 0 < r from hr) 2])
    · intro hR
      have h0 : 0 < R := (abs_nonneg a).trans_lt hR
      have h1 : 0 < R ^ 2 - a ^ 2 := by nlinarith [sq_abs a, abs_nonneg a, show |a| < R from hR]
      exact ⟨√(R ^ 2 - a ^ 2), sqrt_pos.2 h1, by simp [sq_sqrt h1.le, sqrt_sq h0.le]⟩
  rw [← im, lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun r => r / √(a ^ 2 + r ^ 2)) measurableSet_Ioi]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have h0 : 0 < r := hr
    have h1 := sqrt_pos.2 (pos h0)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (div_pos h0 h1), sq_sqrt (pos h0).le]
    congr 2
    field_simp
    ring
  · intro r hr
    have := ((hasDerivAt_pow 2 r).const_add (a ^ 2)).sqrt (pos hr).ne'
    refine (this.congr_deriv ?_).hasDerivWithinAt
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat, mul_div_mul_left _ _ two_ne_zero]
  · intro r hr r' hr' h
    have := (sqrt_inj (pos hr).le (pos hr').le).1 h
    exact (pow_left_inj₀ (le_of_lt hr) (le_of_lt hr') two_ne_zero).1 (by linarith)

lemma lintegral_scale {R : ℝ} (h : 0 < R) (G : ℝ → ℝ≥0∞) :
    ∫⁻ a in Ioo (-R) R, G a = ∫⁻ x in Ioo (-1) 1, .ofReal R * G (R * x) := by
  have im : (fun x => R * x) '' Ioo (-1) 1 = Ioo (-R) R := by rw [image_mul_left_Ioo h]; simp
  rw [← im, lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun _ => R) measurableSet_Ioo
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul R).hasDerivWithinAt) (mul_right_injective₀ h.ne').injOn,
    abs_of_pos h]

lemma lintegral_proj_some (m : ℕ) : ∃ K : ℝ≥0∞, ∀ F : ℝ → ℝ≥0∞, Measurable F →
    ∫⁻ x, F x ∂projLaw (2 * m + 2) 1 = K * ∫⁻ x in Ioo (-1) 1, .ofReal ((1 - x ^ 2) ^ m) * F x := by
  set c := gaussC (2 * m + 2 + 1)
  set T := (volume : Measure (Vec (2 * m + 2))).toSphere univ
  refine ⟨(∫⁻ R in Ioi 0, .ofReal (R ^ (2 * m + 2)) * .ofReal (c * exp (-R ^ 2 / 2))) * T, fun F hF => ?_⟩
  set G : ℝ → ℝ → ℝ≥0∞ := fun a R => .ofReal (c * exp (-R ^ 2 / 2)) * F (R⁻¹ * a) with hG
  have mG : Measurable fun p : ℝ × ℝ => G p.1 p.2 := by fun_prop
  have e1 : ∫⁻ x, F x ∂projLaw (2 * m + 2) 1 = ∫⁻ x : Vec (2 * m + 2 + 1), G (x 0) ‖x‖ := by
    rw [projLaw, lintegral_map hF (by fun_prop), sphereLaw_eq_map (by omega), lintegral_map (by fun_prop) (by fun_prop),
      stdGaussian_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    simp [hG, c]
  have e2 (a : ℝ) : ∫⁻ y : Vec (2 * m + 2), G a √(a ^ 2 + ‖y‖ ^ 2) =
      (∫⁻ R in Ioi 0, {p : ℝ × ℝ | |p.1| < p.2}.indicator (fun p => .ofReal ((p.2 ^ 2 - p.1 ^ 2) ^ m * p.2) * G p.1 p.2)
        (a, R)) * T := by
    rw [lintegral_radial (by omega) (G := fun r => G a √(a ^ 2 + r ^ 2)) (by fun_prop), show 2 * m + 2 - 1 = 2 * m + 1 from rfl,
      lintegral_length, ← Ioi_inter_Ioi.trans (congrArg Ioi (sup_eq_left.2 (abs_nonneg a))),
      ← Measure.restrict_restrict measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    rfl
  have mI : Measurable ({p : ℝ × ℝ | |p.1| < p.2}.indicator
      fun p => ENNReal.ofReal ((p.2 ^ 2 - p.1 ^ 2) ^ m * p.2) * G p.1 p.2) :=
    Measurable.indicator (by fun_prop) (measurableSet_lt (by fun_prop) (by fun_prop))
  rw [e1, lintegral_split _ mG]
  simp_rw [e2]
  rw [lintegral_mul_const _ mI.lintegral_prod_right', lintegral_lintegral_swap (f := fun a R => {p : ℝ × ℝ | |p.1| < p.2}.indicator
      (fun p => ENNReal.ofReal ((p.2 ^ 2 - p.1 ^ 2) ^ m * p.2) * G p.1 p.2) (a, R)) mI.aemeasurable, mul_right_comm]
  congr 1
  rw [← lintegral_mul_const _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun R hR => ?_
  have h0 : 0 < R := hR
  have e3 : ∀ a, {p : ℝ × ℝ | |p.1| < p.2}.indicator (fun p => .ofReal ((p.2 ^ 2 - p.1 ^ 2) ^ m * p.2) * G p.1 p.2) (a, R) =
      (Ioo (-R) R).indicator (fun a => .ofReal ((R ^ 2 - a ^ 2) ^ m * R) * G a R) a := fun a => by
    simp only [indicator, mem_ofPred_eq, abs_lt, mem_Ioo]
  simp_rw [e3]
  rw [lintegral_indicator measurableSet_Ioo, lintegral_scale h0, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have e4 : ENNReal.ofReal R * .ofReal ((R ^ 2 - (R * x) ^ 2) ^ m * R) = .ofReal (R ^ (2 * m + 2)) * .ofReal ((1 - x ^ 2) ^ m) := by
    rw [← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_mul (by positivity), show R ^ 2 - (R * x) ^ 2 = R ^ 2 * (1 - x ^ 2) by ring,
      mul_pow]
    congr 1; ring
  simp only [hG, inv_mul_cancel_left₀ h0.ne']
  rw [← mul_assoc, e4]
  ring

/-- The integral of `(1 - x²)^m` over `(-1, 1)`. -/
def wallis (m : ℕ) : ℝ := 2 * ∏ i ∈ Finset.range m, (2 * (i : ℝ) + 2) / (2 * i + 3)

lemma wallis_pos (m : ℕ) : 0 < wallis m := by unfold wallis; positivity

lemma lintegral_wallis (m : ℕ) : ∫⁻ x in Ioo (-1 : ℝ) 1, .ofReal ((1 - x ^ 2) ^ m) = .ofReal (wallis m) := by
  have e := integral_sin_pow_odd_mul_cos_pow (a := 0) (b := π) m 0
  simp only [pow_zero, mul_one, one_mul, cos_pi, cos_zero, integral_sin_pow_odd] at e
  rw [wallis, e, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact ((by fun_prop : Continuous fun x : ℝ => (1 - x ^ 2) ^ m).integrableOn_Icc (a := -1) (b := 1)).mono_set
      Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact pow_nonneg (by nlinarith [hx.1, hx.2]) _

/-- **The density.** -/
theorem lintegral_proj (m : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) : ∫⁻ x, F x ∂projLaw (2 * m + 2) 1 =
    .ofReal (wallis m)⁻¹ * ∫⁻ x in Ioo (-1) 1, .ofReal ((1 - x ^ 2) ^ m) * F x := by
  obtain ⟨K, hK⟩ := lintegral_proj_some m
  have := projLaw_prob (2 * m + 2) 1
  have one := hK (fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one, lintegral_wallis] at one
  rw [hK F hF, ENNReal.ofReal_inv_of_pos (wallis_pos m), ENNReal.eq_inv_of_mul_eq_one_left one.symm]

end Pingo.Bound.Size
