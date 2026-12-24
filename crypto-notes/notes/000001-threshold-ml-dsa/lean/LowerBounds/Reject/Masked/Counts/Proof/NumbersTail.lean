import LowerBounds.Reject.Gauss.Proof.Tail
/-! # Integrals over the normal tail -/
noncomputable section
namespace LowerBounds.Reject.Masked.Counts.Numbers
open MeasureTheory ProbabilityTheory Real Set Filter Topology
open LowerBounds.Reject.Gauss
open scoped ENNReal NNReal

/-- An integral over the tail from an antiderivative `-r φ`, where `r` is bounded from 2 on. -/
theorem tail_eq_two {K : ℝ} (r r' : ℝ → ℝ) (hr : ∀ y ∈ Ici K, HasDerivAt r (r' y) y)
    (hm : Measurable fun y => y * r y - r' y) (h0 : ∀ y ∈ Ioi K, 0 ≤ y * r y - r' y)
    (hb : ∀ y, 2 ≤ y → 0 ≤ r y ∧ r y ≤ 2 * y) :
    ∫⁻ y in Ioi K, ENNReal.ofReal (y * r y - r' y) ∂gaussianReal 0 1 = ENNReal.ofReal (r K * phi K) := by
  have hd : ∀ y ∈ Ici K, HasDerivAt (fun y => -(r y * phi y)) ((y * r y - r' y) * phi y) y := fun y hy => by
    have := ((hr y hy).mul (hasDerivAt_phi y)).neg
    exact HasDerivAt.congr_deriv this (by ring)
  have hp : ∀ y ∈ Ioi K, 0 ≤ (y * r y - r' y) * phi y := fun y hy => mul_nonneg (h0 y hy) (phi_pos y).le
  have ht : Tendsto (fun y => -(r y * phi y)) atTop (𝓝 0) := by
    have h2 := tendsto_mul_phi.const_mul 2
    rw [mul_zero] at h2
    have : Tendsto (fun y => r y * phi y) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ h2
      · filter_upwards [eventually_ge_atTop 2] with y hy using mul_nonneg (hb y hy).1 (phi_pos y).le
      · filter_upwards [eventually_ge_atTop 2] with y hy
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hb y hy).2 (phi_pos y).le
    simpa using this.neg
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hp ht
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF _ _) hm.ennreal_ofReal measurableSet_Ioi]
  rw [show r K * phi K = ∫ y in Ioi K, (y * r y - r' y) * phi y by rw [he]; ring,
    ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hp))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), mul_comm]; rfl

theorem hasDerivAt_inv_pow (k : ℕ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun y : ℝ => 1 / y ^ (k + 1)) (-(k + 1) / y ^ (k + 2)) y := by
  have := (hasDerivAt_pow (k + 1) y).inv (pow_ne_zero _ hy)
  simp only [one_div]
  refine HasDerivAt.congr_deriv this ?_
  simp only [Nat.add_sub_cancel]; field_simp; push_cast; ring

/-- Mills's ratio from below, by four terms of its series. -/
theorem mills_ge {K : ℝ} (hK : 2 ≤ K) :
    ENNReal.ofReal ((1 / K - 1 / K ^ 3 + 3 / K ^ 5 - 15 / K ^ 7) * phi K) ≤ gaussianReal 0 1 (Ioi K) := by
  have key : ∀ y : ℝ, 0 < y → y * (1 / y - 1 / y ^ 3 + 3 / y ^ 5 - 15 / y ^ 7) -
      (-1 / y ^ 2 + 3 / y ^ 4 - 15 / y ^ 6 + 105 / y ^ 8) = 1 - 105 / y ^ 8 := fun y hy => by field_simp; ring
  have := tail_eq_two (K := K) (fun y => 1 / y - 1 / y ^ 3 + 3 / y ^ 5 - 15 / y ^ 7)
    (fun y => -1 / y ^ 2 + 3 / y ^ 4 - 15 / y ^ 6 + 105 / y ^ 8) (fun y hy => ?_) (by fun_prop)
    (fun y hy => ?_) (fun y hy => ?_)
  · rw [← this, ← setLIntegral_one]
    refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 < y := by have : K < y := hy; linarith
    rw [key y hy0, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity))
  · have hy0 : y ≠ 0 := by have : K ≤ y := hy; intro h; linarith
    have := (((hasDerivAt_inv_pow 0 hy0).sub (hasDerivAt_inv_pow 2 hy0)).add
      ((hasDerivAt_inv_pow 4 hy0).const_mul 3)).sub ((hasDerivAt_inv_pow 6 hy0).const_mul 15)
    refine (this.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, Pi.add_apply]; ring
  · have hy2 : 2 < y := lt_of_le_of_lt hK hy
    rw [key y (by linarith), sub_nonneg, div_le_one (by positivity)]
    calc (105 : ℝ) ≤ 2 ^ 8 := by norm_num
      _ ≤ y ^ 8 := by gcongr
  · have hy0 : 0 < y := by linarith
    have e : 1 / y - 1 / y ^ 3 + 3 / y ^ 5 - 15 / y ^ 7 = (y ^ 6 - y ^ 4 + 3 * y ^ 2 - 15) / y ^ 7 := by field_simp
    have h2 : 4 ≤ y ^ 2 := by nlinarith
    have h4 : 16 ≤ y ^ 4 := by nlinarith
    have h6 : 4 * y ^ 4 ≤ y ^ 6 := by nlinarith
    have h8 : 4 * y ^ 6 ≤ y ^ 8 := by nlinarith
    have h4' : 4 * y ^ 2 ≤ y ^ 4 := by nlinarith
    simp only [e]
    refine ⟨div_nonneg (by nlinarith) (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]; nlinarith

/-- The fourth inverse moment over the tail, by three terms of its series. -/
theorem inv_four_le {K : ℝ} (hK : 2 ≤ K) : ∫⁻ y in Ioi K, ENNReal.ofReal (1 / y ^ 4) ∂gaussianReal 0 1 ≤
    ENNReal.ofReal ((1 / K ^ 5 - 5 / K ^ 7 + 35 / K ^ 9) * phi K) := by
  have key : ∀ y : ℝ, 0 < y → y * (1 / y ^ 5 - 5 / y ^ 7 + 35 / y ^ 9) -
      (-5 / y ^ 6 + 35 / y ^ 8 - 315 / y ^ 10) = 1 / y ^ 4 + 315 / y ^ 10 := fun y hy => by field_simp; ring
  have := tail_eq_two (K := K) (fun y => 1 / y ^ 5 - 5 / y ^ 7 + 35 / y ^ 9)
    (fun y => -5 / y ^ 6 + 35 / y ^ 8 - 315 / y ^ 10) (fun y hy => ?_) (by fun_prop) (fun y hy => ?_) (fun y hy => ?_)
  · rw [← this]
    refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 < y := by have : K < y := hy; linarith
    rw [key y hy0]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
  · have hy0 : y ≠ 0 := by have : K ≤ y := hy; intro h; linarith
    have := ((hasDerivAt_inv_pow 4 hy0).sub ((hasDerivAt_inv_pow 6 hy0).const_mul 5)).add
      ((hasDerivAt_inv_pow 8 hy0).const_mul 35)
    refine (this.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, Pi.add_apply]; ring
  · have hy2 : 0 < y := by have : K < y := hy; linarith
    rw [key y hy2]; positivity
  · have hy0 : 0 < y := by linarith
    have e : 1 / y ^ 5 - 5 / y ^ 7 + 35 / y ^ 9 = (y ^ 4 - 5 * y ^ 2 + 35) / y ^ 9 := by field_simp
    have h2 : 4 ≤ y ^ 2 := by nlinarith
    have h4 : 16 ≤ y ^ 4 := by nlinarith
    have h6 : 64 ≤ y ^ 6 := by nlinarith
    have h10 : 64 * y ^ 4 ≤ y ^ 10 := by nlinarith
    simp only [e]
    refine ⟨div_nonneg (by nlinarith [sq_nonneg (y ^ 2 - 3)]) (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]; nlinarith

/-- The density lies under the exponential that touches it at `a`, so exponentials have explicit means over a tail. -/
theorem exp_tail_le {a c : ℝ} (x : ℝ) (h : c < a) :
    ∫⁻ y in Ioi x, ENNReal.ofReal (exp (c * y)) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (phi a * exp (a ^ 2 - (a - c) * x) / (a - c)) := by
  have hn : c - a < 0 := sub_neg.2 h
  have hi : IntegrableOn (fun y => phi a * exp (a ^ 2) * exp ((c - a) * y)) (Ioi x) :=
    (integrableOn_exp_mul_Ioi hn x).const_mul _
  have hpos : ∀ y, 0 ≤ phi a * exp (a ^ 2) * exp ((c - a) * y) := fun y => by have := phi_pos a; positivity
  have e : phi a * exp (a ^ 2 - (a - c) * x) / (a - c) = ∫ y in Ioi x, phi a * exp (a ^ 2) * exp ((c - a) * y) := by
    rw [integral_const_mul, integral_exp_mul_Ioi hn, show a ^ 2 - (a - c) * x = a ^ 2 + (c - a) * x by ring, exp_add]
    have : a - c ≠ 0 := by linarith
    have : c - a ≠ 0 := by linarith
    field_simp; ring
  rw [e, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hpos), gaussianReal_of_var_ne_zero 0 one_ne_zero,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop) measurableSet_Ioi]
  refine lintegral_mono fun y => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  change phi y * _ ≤ _
  rw [phi_eq, phi_eq, mul_assoc, mul_assoc, mul_assoc, ← exp_add, ← exp_add, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [sq_nonneg (y - a)])) (by positivity)

end LowerBounds.Reject.Masked.Counts.Numbers
