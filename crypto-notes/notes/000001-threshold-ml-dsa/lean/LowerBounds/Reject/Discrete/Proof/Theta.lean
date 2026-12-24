import LowerBounds.Reject.Discrete.Statement
import Common.Tools.GaussVec
import Common.Tools.GaussTail
/-! # One coefficient: the normalising sum moves slowly, and two convolutions

The normalising sum of a discrete Gaussian changes little when its centre moves. A discrete Gaussian around a real
Gaussian centre is nearly a wider discrete Gaussian, and a discrete Gaussian plus real noise is nearly a wider real
Gaussian. -/
noncomputable section
namespace LowerBounds.Reject.Discrete
open MeasureTheory ProbabilityTheory Real Common Common.Gauss
open scoped ENNReal NNReal

theorem ripple_pos (σ : ℝ) : 0 < ripple σ := exp_pos _

theorem ripple_le {σ : ℝ} (hσ : 1 / 2 ≤ σ) : ripple σ ≤ 0.0072 := by
  have h1 : ripple σ ≤ exp (-4.9348) := exp_le_exp.2 (by nlinarith [pi_sq_gt, mul_le_mul hσ hσ (by norm_num) (by linarith)])
  refine h1.trans ?_
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num), show (4.9348 : ℝ) = (5 : ℕ) * 1 - 0.0652 by norm_num, exp_sub,
    exp_nat_mul, le_div_iff₀ (exp_pos _)]
  have h2 : exp (0.0652 : ℝ) ≤ 1.0684 := by
    have := Real.exp_bound' (x := 0.0652) (by norm_num) (by norm_num) (n := 2) (by norm_num)
    refine this.trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have h3 : (2.7182818283 : ℝ) ^ 5 ≤ exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 5
  calc (0.0072 : ℝ)⁻¹ * exp 0.0652 ≤ 0.0072⁻¹ * 1.0684 := by gcongr
    _ ≤ 2.7182818283 ^ 5 := by norm_num
    _ ≤ _ := h3

theorem delta_le {σ : ℝ} (hσ : 1 / 2 ≤ σ) : delta σ ≤ 2.015 * ripple σ := by
  have h := delta_le_geom (s := σ) (by linarith)
  have h1 := ripple_le hσ
  have h0 := ripple_pos σ
  change _ ≤ 2 * (ripple σ * (1 - ripple σ)⁻¹) at h
  have : (1 - ripple σ)⁻¹ ≤ 1.0075 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num at h1 ⊢; linarith
  nlinarith

/-- The normalising sum is Lipschitz in the centre. -/
theorem theta_sub_le {s : ℝ} (hs : 1 / 2 ≤ s) (u t : ℝ) :
    theta s (u + t) - theta s u ≤ s * √(2 * π) * (12.75 * ripple s * |t|) := by
  have hs0 : 0 < s := by linarith
  have hq := ripple_le hs
  have hq0 := ripple_pos s
  set q := ripple s with hqd
  set F : ℝ → ℤ → ℂ := fun u n =>
    Complex.exp (-π * ((2 * π * s ^ 2 : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * u) * n) with hF
  have e : ∀ (u : ℝ) (n : ℤ), F u n = (exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) : ℝ) *
      Complex.exp (Complex.I * ((2 * π * u * n : ℝ) : ℂ)) := fun u n => by
    simp only [hF, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  let g : ℤ → ℝ := fun n => 2 * π * |t| * (|(n : ℝ)| * q ^ n.natAbs)
  have hq1 : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; linarith
  have hgN : HasSum (fun n : ℕ => (n : ℝ) * q ^ n) (q / (1 - q) ^ 2) := hasSum_coe_mul_geometric_of_norm_lt_one hq1
  have hg : HasSum g (2 * π * |t| * (q / (1 - q) ^ 2 + q / (1 - q) ^ 2)) := by
    refine HasSum.mul_left _ ?_
    have := HasSum.of_nat_of_neg (f := fun n : ℤ => |(n : ℝ)| * q ^ n.natAbs) (by simpa using hgN) (by simpa using hgN)
    simpa using this
  have hexp : ∀ n : ℤ, exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) ≤ q ^ n.natAbs := fun n => by
    rw [hqd, ripple, ← exp_nat_mul, exp_le_exp]
    have h1 : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : n.natAbs ≤ n.natAbs ^ 2 := Nat.le_self_pow (by norm_num) _
      have h2 : ((n.natAbs ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      rw [← h2]; exact_mod_cast this
    have : 0 ≤ 2 * π ^ 2 * s ^ 2 := by positivity
    nlinarith
  have hd : ∀ n : ℤ, ‖F (u + t) n - F u n‖ ≤ g n := fun n => by
    have e2 : Complex.exp (Complex.I * ((2 * π * (u + t) * n : ℝ) : ℂ)) - Complex.exp (Complex.I * ((2 * π * u * n : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * π * u * n : ℝ) : ℂ)) * (Complex.exp (Complex.I * ((2 * π * t * n : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
    rw [e, e, ← mul_sub, e2, norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (exp_pos _).le]
    have h3 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * t * n)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (show 0 < 2 * π by positivity)] at h3
    calc _ ≤ q ^ n.natAbs * (2 * π * |t| * |(n : ℝ)|) := by gcongr; exact hexp n
      _ = g n := by ring
  have hsum : ∀ u, Summable (F u) := fun u => by
    have hG : Summable fun n : ℤ => q ^ n.natAbs :=
      Summable.of_nat_of_neg (by simpa using summable_geometric_of_norm_lt_one hq1)
        (by simpa using summable_geometric_of_norm_lt_one hq1)
    refine Summable.of_norm_bounded hG fun n => ?_
    rw [e, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
    exact hexp n
  have hc : 0 ≤ s * √(2 * π) := by positivity
  have key : ((theta s (u + t) - theta s u : ℝ) : ℂ) = ((s * √(2 * π) : ℝ) : ℂ) * ∑' n, (F (u + t) n - F u n) := by
    rw [Complex.ofReal_sub, theta_poisson hs0, theta_poisson hs0, (hsum _).tsum_sub (hsum _), mul_sub]
  calc theta s (u + t) - theta s u ≤ ‖((theta s (u + t) - theta s u : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]; exact le_abs_self _
    _ ≤ s * √(2 * π) * (2 * π * |t| * (q / (1 - q) ^ 2 + q / (1 - q) ^ 2)) := by
        rw [key, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left (tsum_of_norm_bounded hg hd) hc
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hc
        have h1 : q / (1 - q) ^ 2 ≤ 1.0146 * q := by
          rw [div_le_iff₀ (by nlinarith)]; nlinarith [mul_pos hq0 hq0]
        have h2 := pi_lt_d4
        have h3 : 2 * π * (q / (1 - q) ^ 2 + q / (1 - q) ^ 2) ≤ 12.75 * q := by
          have : 0 ≤ q / (1 - q) ^ 2 := by positivity
          nlinarith [pi_pos]
        nlinarith [abs_nonneg t]

theorem theta_shift {s : ℝ} (hs : 1 / 2 ≤ s) (u t : ℝ) :
    theta s (u + t) / theta s u ≤ exp (13 * ripple s * |t|) := by
  have hs0 : 0 < s := by linarith
  have h1 := theta_sub_le hs u t
  have h2 := (theta_mem hs0 le_rfl u).1
  have h3 := delta_le hs
  have h4 := ripple_le hs
  have hc : 0 < s * √(2 * π) := by positivity
  have h5 : 0 ≤ ripple s * |t| := mul_nonneg (ripple_pos s).le (abs_nonneg t)
  rw [div_le_iff₀ (theta_pos hs0 u)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (theta_pos hs0 u).le)
  have h6 : s * √(2 * π) * 0.985 ≤ theta s u := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h6 h5]

/-- The moment generating function of a discrete Gaussian with a real centre. -/
theorem mgf_centre {σ : ℝ} (hσ : 1 / 2 ≤ σ) (c t : ℝ) :
    mean (gauss σ c) (fun x => .ofReal (exp (t * x))) ≤
      .ofReal (exp (t * c + t ^ 2 * σ ^ 2 / 2 + 13 * ripple σ * σ ^ 2 * |t|)) := by
  have hs0 : 0 < σ := by linarith
  rw [mean_exp_eq hs0.ne' hs0.ne' c (c + t * σ ^ 2) (t * c + t ^ 2 * σ ^ 2 / 2) _ fun x => by field_simp; ring]
  refine ENNReal.ofReal_le_ofReal ?_
  have := theta_shift hσ c (t * σ ^ 2)
  rw [abs_mul, abs_of_nonneg (sq_nonneg σ)] at this
  rw [mul_div_assoc, exp_add (_ + _), show 13 * ripple σ * σ ^ 2 * |t| = 13 * ripple σ * (|t| * σ ^ 2) by ring]
  gcongr

/-- Two Gaussian weights combine into one in the sum and one in a weighted mean. -/
theorem rho_mul_rho {a b c w : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : c ^ 2 = a ^ 2 + b ^ 2)
    (hw : w * c = a * b) (x y : ℝ) : rho a (x - y) * rho b y = rho c x * rho w (y - b ^ 2 / c ^ 2 * x) := by
  have hw' : w = a * b / c := by field_simp; exact hw
  unfold rho
  rw [← exp_add, ← exp_add, hw', div_pow, mul_pow, h]; congr 1; field_simp; ring

/-- An integer drawn near a real Gaussian centre is nearly a discrete Gaussian. -/
theorem two_step {σ ρ : ℝ} (hσ : 1 / 2 ≤ σ) (hρ : 0 < ρ) (h : 2 * σ ^ 2 ≤ ρ ^ 2) (u : ℤ) :
    ∫⁻ c, gauss σ c u ∂gaussianReal 0 (ρ ^ 2 - σ ^ 2).toNNReal ≤ .ofReal (exp (2.1 * ripple σ)) * gauss ρ 0 u := by
  have hs0 : 0 < σ := by linarith
  have hv : 0 < ρ ^ 2 - σ ^ 2 := by nlinarith
  set b := √(ρ ^ 2 - σ ^ 2) with hbd
  have hb : 0 < b := sqrt_pos.2 hv
  have hb2 : b ^ 2 = ρ ^ 2 - σ ^ 2 := sq_sqrt hv.le
  have hsq : (ρ ^ 2 - σ ^ 2).toNNReal = sq0 b :=
    NNReal.eq (by rw [Real.coe_toNNReal _ hv.le, ← hb2]; rfl)
  have hd := delta_le hσ
  have hq := ripple_le hσ
  have hq0 := ripple_pos σ
  have hd0 := delta_nonneg σ
  have hd1 : 0 < 1 - delta σ := by linarith
  have hπ : 0 < √(2 * π) := by positivity
  set w := σ * b / ρ with hwd
  have hw : 0 < w := by positivity
  have pt : ∀ c, gaussianPDF 0 (sq0 b) c * gauss σ c u ≤
      .ofReal ((1 - delta σ)⁻¹ * phi1 ρ u) * gaussianPDF (b ^ 2 / ρ ^ 2 * u) (sq0 w) c := fun c => by
    rw [gauss_apply hs0.ne', gaussianPDF, gaussianPDF, gaussianPDFReal_eq_phi1 hb, gaussianPDFReal_eq_phi1 hw,
      ← ENNReal.ofReal_mul (phi1_pos hb _).le, ← ENNReal.ofReal_mul (mul_pos (inv_pos.2 hd1) (phi1_pos hρ _)).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (theta_mem hs0 le_rfl c).1
    have h2 := rho_mul_rho hs0 hb hρ (by rw [hb2]; ring) (w := w) (by rw [hwd]; field_simp) u c
    have h3 := rho_pos σ (u - c)
    calc phi1 b (c - 0) * (rho σ (u - c) / theta σ c)
        ≤ phi1 b (c - 0) * (rho σ (u - c) / (σ * √(2 * π) * (1 - delta σ))) := by
          have := (phi1_pos hb (c - 0)).le
          gcongr
      _ = rho σ (u - c) * rho b c / (b * √(2 * π) * (σ * √(2 * π) * (1 - delta σ))) := by
          rw [sub_zero, phi1]; field_simp
      _ = _ := by rw [h2, phi1, phi1, hwd]; field_simp
  have hm : Measurable fun c => gauss σ c u := by
    simp_rw [← ofReal_dpm hs0.ne']; exact (measurable_dpm σ u).ennreal_ofReal
  rw [hsq, gaussianReal_of_var_ne_zero _ (sq0_ne hb),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm]
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one _ (sq0_ne hw), mul_one,
    gauss_apply hρ.ne', ← ENNReal.ofReal_mul (exp_pos _).le, theta_zero_eq hρ, sub_zero]
  refine ENNReal.ofReal_le_ofReal ?_
  have hρ' : 1 / 2 ≤ ρ := by nlinarith
  have hdρ : delta ρ ≤ 0.015 * ripple σ := by
    have h1 : ripple ρ ≤ ripple σ * ripple σ := by
      unfold ripple; rw [← exp_add, exp_le_exp]; nlinarith [sq_nonneg π]
    nlinarith [delta_le hρ']
  have hdρ0 := delta_nonneg ρ
  have key : (1 - delta σ)⁻¹ * (1 + delta ρ) ≤ exp (2.1 * ripple σ) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [inv_mul_le_iff₀ hd1]; nlinarith
  have hr := rho_pos ρ u
  calc (1 - delta σ)⁻¹ * phi1 ρ u = (1 - delta σ)⁻¹ * (1 + delta ρ) * (rho ρ u / (ρ * √(2 * π) * (1 + delta ρ))) := by
        rw [phi1]; field_simp
    _ ≤ _ := by gcongr

/-- A discrete Gaussian plus real Gaussian noise is nearly a real Gaussian. -/
theorem dither_one {s ν c : ℝ} (hs : 3 ≤ s) (hν : 3 ≤ ν) (hc : 0 < c) (h : c ^ 2 = s ^ 2 + ν ^ 2) (x : ℝ) :
    mean (gauss s) (fun y => .ofReal (phi1 ν (x - y))) ≤ .ofReal (exp (1 / 2 ^ 112) * phi1 c x) := by
  have hs0 : 0 < s := by linarith
  have hν0 : 0 < ν := by linarith
  have hπ : 0 < √(2 * π) := by positivity
  set w := ν * s / c with hwd
  have hw : 0 < w := by positivity
  have hw2 : 2 ≤ w := by
    rw [hwd, le_div_iff₀ hc]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h1 : 9 ≤ s ^ 2 := by nlinarith
    have h2 : 9 ≤ ν ^ 2 := by nlinarith
    rw [mul_pow, mul_pow, h]; nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have ht := theta_pos hs0 0
  have e : ∀ y : ℤ, gauss s 0 y * .ofReal (phi1 ν (x - y)) =
      .ofReal (rho c x / (theta s 0 * (ν * √(2 * π)))) * .ofReal (rho w (y - s ^ 2 / c ^ 2 * x)) := fun y => by
    have := rho_pos c x
    have := rho_pos s (y - 0)
    rw [gauss_apply hs0.ne', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), phi1, sub_zero,
      div_mul_div_comm, mul_comm (rho s y), rho_mul_rho hν0 hs0 hc (by rw [h]; ring) (w := w) (by rw [hwd]; field_simp)]
    congr 1; ring
  have hr := rho_pos c x
  rw [mean]
  simp_rw [e]
  rw [ENNReal.tsum_mul_left]
  have e2 := tsum_weights hw.ne' (s ^ 2 / c ^ 2 * x)
  change ∑' y : ℤ, ENNReal.ofReal (rho w (y - s ^ 2 / c ^ 2 * x)) = _ at e2
  rw [e2, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := (theta_mem two_pos hw2 (s ^ 2 / c ^ 2 * x)).2
  have h2 := le_theta_zero hs0
  have h3 : 1 + delta 2 ≤ exp (1 / 2 ^ 112) := by
    have : delta 2 ≤ 1 / 2 ^ 112 := by
      refine delta_two_le.trans ((rpow_le_rpow_of_exponent_le one_le_two (show (-(112.9 : ℝ)) ≤ -((112 : ℕ) : ℝ) by norm_num)).trans (le_of_eq ?_))
      rw [rpow_neg zero_le_two, rpow_natCast, one_div]
    linarith [add_one_le_exp (1 / 2 ^ 112 : ℝ)]
  calc rho c x / (theta s 0 * (ν * √(2 * π))) * theta w (s ^ 2 / c ^ 2 * x)
      ≤ rho c x / (s * √(2 * π) * (ν * √(2 * π))) * (w * √(2 * π) * exp (1 / 2 ^ 112)) := by
        gcongr
        · exact theta_nonneg _ _
        · exact h1.trans (by gcongr)
    _ = _ := by rw [phi1, hwd]; field_simp

end LowerBounds.Reject.Discrete
