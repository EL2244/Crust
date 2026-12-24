import LowerBounds.Reject.Gauss.Statement
/-! # The weight on the tail of a standard normal

The proof weighs key parts by `W(y) = y / φ(K)` for `y > K` and 0 below, where `y` is standard normal and `φ` its density.
The weight has mean 1, mean square at most `rarity K`, and under it `exp(-χ y / 2)` has a mean that falls as a power of
`χ`. Each integral over the tail comes from an explicit antiderivative `-r(y) φ(y)`. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

/-- The standard normal density. -/
def phi (y : ℝ) : ℝ := gaussianPDFReal 0 1 y

theorem phi_eq (y : ℝ) : phi y = (√(2 * π))⁻¹ * exp (-y ^ 2 / 2) := by
  simp [phi, gaussianPDFReal]

theorem phi_pos (y : ℝ) : 0 < phi y := gaussianPDFReal_pos _ _ _ one_ne_zero

theorem hasDerivAt_phi (y : ℝ) : HasDerivAt phi (-y * phi y) y := by
  have h : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-y) y := by
    have := ((hasDerivAt_pow 2 y).neg).div_const 2
    exact HasDerivAt.congr_deriv this (by push_cast; ring)
  have := (h.exp).const_mul (√(2 * π))⁻¹
  rw [show phi = fun y => (√(2 * π))⁻¹ * exp (-y ^ 2 / 2) from funext phi_eq]
  exact HasDerivAt.congr_deriv this (by ring)

theorem tendsto_mul_phi : Tendsto (fun y => y * phi y) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (√(2 * π))⁻¹
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 0] with y hy using mul_nonneg hy (phi_pos y).le
  · filter_upwards [eventually_ge_atTop 2] with y hy
    rw [phi_eq, pow_one, mul_left_comm]
    have : exp (-y ^ 2 / 2) ≤ exp (-y) := exp_le_exp.2 (by nlinarith)
    gcongr

/-- An integral over the tail from an antiderivative `-r φ`. -/
theorem tail_eq {K : ℝ} (r r' : ℝ → ℝ) (hr : ∀ y ∈ Ici K, HasDerivAt r (r' y) y)
    (hm : Measurable fun y => y * r y - r' y) (h0 : ∀ y ∈ Ioi K, 0 ≤ y * r y - r' y)
    (hb : ∀ y, 1 ≤ y → 0 ≤ r y ∧ r y ≤ 2 * y) :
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
      · filter_upwards [eventually_ge_atTop 1] with y hy using mul_nonneg (hb y hy).1 (phi_pos y).le
      · filter_upwards [eventually_ge_atTop 1] with y hy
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

theorem tail_one (K : ℝ) (hK : 0 < K) :
    ∫⁻ y in Ioi K, ENNReal.ofReal y ∂gaussianReal 0 1 = ENNReal.ofReal (phi K) := by
  have := tail_eq (K := K) (fun _ => 1) (fun _ => 0) (fun y _ => hasDerivAt_const y 1) (by fun_prop)
    (fun y hy => by have : K < y := hy; linarith) (fun y hy => ⟨zero_le_one, by linarith⟩)
  simpa using this

theorem tail_two (K : ℝ) (hK : 0 < K) :
    ∫⁻ y in Ioi K, ENNReal.ofReal (y ^ 2) ∂gaussianReal 0 1 ≤ ENNReal.ofReal ((K + 1 / K) * phi K) := by
  have := tail_eq (K := K) (fun y => y + 1 / y) (fun y => 1 - 1 / y ^ 2) (fun y hy => ?_) (by fun_prop)
    (fun y hy => ?_) (fun y hy => ?_)
  · rw [← this]
    refine setLIntegral_mono' measurableSet_Ioi fun y hy => ENNReal.ofReal_le_ofReal ?_
    have hy0 : 0 < y := hK.trans hy
    have : y * (y + 1 / y) - (1 - 1 / y ^ 2) = y ^ 2 + 1 / y ^ 2 := by field_simp; ring
    rw [this]; exact le_add_of_nonneg_right (by positivity)
  · have hy0 : y ≠ 0 := (hK.trans_le hy).ne'
    have := (hasDerivAt_id y).add (hasDerivAt_inv hy0)
    simp only [one_div]
    exact HasDerivAt.congr_deriv this (by ring)
  · have hy0 : 0 < y := hK.trans hy
    have : y * (y + 1 / y) - (1 - 1 / y ^ 2) = y ^ 2 + 1 / y ^ 2 := by field_simp; ring
    rw [this]; positivity
  · have hy0 : 0 < y := by linarith
    refine ⟨by positivity, ?_⟩
    have : 1 / y ≤ y := by rw [div_le_iff₀ hy0]; nlinarith
    linarith

theorem level_pos {K : ℝ} (hK : 0 < K) : 0 < level K := by unfold level; positivity

/-- Mills's ratio from above, by the third step of its continued fraction. -/
theorem tail_zero (K : ℝ) (hK : 0 < K) : gaussianReal 0 1 (Ioi K) ≤ ENNReal.ofReal (phi K / level K) := by
  have key : ∀ y : ℝ, 0 < y → y * ((y ^ 2 + 2) / (y ^ 3 + 3 * y)) - -(y ^ 4 + 3 * y ^ 2 + 6) / (y ^ 3 + 3 * y) ^ 2 =
      1 + 6 / (y ^ 3 + 3 * y) ^ 2 := fun y hy => by field_simp; ring
  have := tail_eq (K := K) (fun y => (y ^ 2 + 2) / (y ^ 3 + 3 * y))
    (fun y => -(y ^ 4 + 3 * y ^ 2 + 6) / (y ^ 3 + 3 * y) ^ 2) (fun y hy => ?_) (by fun_prop)
    (fun y hy => ?_) (fun y hy => ?_)
  · rw [show phi K / level K = (K ^ 2 + 2) / (K ^ 3 + 3 * K) * phi K by unfold level; field_simp; ring, ← this,
      ← setLIntegral_one]
    refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
    rw [key y (hK.trans hy), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
  · have hy0 : 0 < y := hK.trans_le hy
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).add_const 2
    have h2 : HasDerivAt (fun y : ℝ => y ^ 3 + 3 * y) (3 * y ^ 2 + 3) y := by
      exact HasDerivAt.congr_deriv ((hasDerivAt_pow 3 y).add ((hasDerivAt_id y).const_mul 3)) (by push_cast; ring)
    exact HasDerivAt.congr_deriv (h1.div h2 (by positivity)) (by congr 1; ring)
  · rw [key y (hK.trans hy)]; positivity
  · have hy0 : 0 < y := by linarith
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg y, sq_nonneg (y ^ 2), mul_le_mul hy hy zero_le_one hy0.le]

/-- The weight. -/
def weight (K y : ℝ) : ℝ≥0∞ := (Ioi K).indicator (fun y => ENNReal.ofReal (y / phi K)) y

theorem measurable_weight (K : ℝ) : Measurable (weight K) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioi

theorem ofReal_div_phi (K a : ℝ) : ENNReal.ofReal (a / phi K) = ENNReal.ofReal a * ENNReal.ofReal (phi K)⁻¹ := by
  rw [mul_comm, ← ENNReal.ofReal_mul (inv_pos.2 (phi_pos K)).le, mul_comm, div_eq_mul_inv]

theorem weight_mean {K : ℝ} (hK : 0 < K) : ∫⁻ y, weight K y ∂gaussianReal 0 1 = 1 := by
  unfold weight
  rw [lintegral_indicator measurableSet_Ioi]
  simp_rw [ofReal_div_phi]
  rw [lintegral_mul_const _ (by fun_prop), tail_one K hK, ← ENNReal.ofReal_mul (phi_pos K).le,
    mul_inv_cancel₀ (phi_pos K).ne', ENNReal.ofReal_one]

theorem weight_sq {K : ℝ} (hK : 0 < K) : ∫⁻ y, weight K y ^ 2 ∂gaussianReal 0 1 ≤ ENNReal.ofReal (rarity K) := by
  have : ∀ y, weight K y ^ 2 =
      (Ioi K).indicator (fun y => ENNReal.ofReal (y ^ 2) * ENNReal.ofReal ((phi K)⁻¹ ^ 2)) y := fun y => by
    unfold weight
    by_cases hy : y ∈ Ioi K
    · have hy0 : 0 < y := hK.trans hy
      simp only [indicator_of_mem hy]
      rw [← ENNReal.ofReal_pow (div_pos hy0 (phi_pos K)).le, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
        div_eq_mul_inv]
    · simp [indicator_of_notMem hy]
  simp_rw [this]
  rw [lintegral_indicator measurableSet_Ioi, lintegral_mul_const _ (by fun_prop)]
  refine (mul_le_mul_left (tail_two K hK) _).trans (le_of_eq ?_)
  have hp := phi_pos K
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have : (phi K)⁻¹ = √(2 * π) * exp (K ^ 2 / 2) := by
    rw [phi_eq, mul_inv, inv_inv, ← exp_neg]; congr 2; ring
  rw [rarity, mul_assoc (K + 1 / K) (√(2 * π)), ← this]; field_simp

/-- `exp(-t)` lies under the power `t^(-s)` that touches it at `t = s`. -/
theorem exp_neg_le_rpow {t s : ℝ} (ht : 0 < t) (hs : 0 < s) : exp (-t) ≤ exp (-s) * (s / t) ^ s := by
  rw [rpow_def_of_pos (div_pos hs ht), ← exp_add, exp_le_exp]
  have h := Real.log_le_sub_one_of_pos (div_pos ht hs)
  have h2 : log (s / t) = -log (t / s) := by rw [← log_inv, inv_div]
  have h3 : s * (t / s - 1) = t - s := by field_simp
  rw [h2]; nlinarith [mul_le_mul_of_nonneg_left h hs.le]

/-- A power between 0 and 1 lies under its tangent at 1. -/
theorem rpow_le_tangent {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hp1 : p ≤ 1) : x ^ p ≤ 1 - p + p * x := by
  have := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hp hp1
  rw [add_sub_cancel] at this; linarith

theorem weight_exp {K χ κ : ℝ} (hK : 0 < K) (hχ : 0 < χ) (hκ : 0 < κ) (hκ2 : κ ≤ 2) :
    ∫⁻ y, weight K y * ENNReal.ofReal (exp (-(χ * y) / 2)) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (exp (-κ / 2) * (κ / (χ * level K)) ^ (κ / 2)) := by
  set L := level K
  have hL : 0 < L := level_pos hK
  have hp := phi_pos K
  set A := exp (-κ / 2) * (κ / (χ * L)) ^ (κ / 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have pt : ∀ y, weight K y * ENNReal.ofReal (exp (-(χ * y) / 2)) ≤ (Ioi K).indicator
      (fun y => ENNReal.ofReal (A * (1 - κ / 2) / phi K) * ENNReal.ofReal y +
        ENNReal.ofReal (A * (κ / 2) * L / phi K)) y := fun y => by
    unfold weight
    by_cases hy : y ∈ Ioi K
    · have hy0 : 0 < y := hK.trans hy
      have h1 : 0 ≤ 1 - κ / 2 := by linarith
      simp only [indicator_of_mem hy]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 := exp_neg_le_rpow (t := χ * y / 2) (s := κ / 2) (by positivity) (by positivity)
      have e2 : κ / 2 / (χ * y / 2) = κ / (χ * L) * (L / y) := by field_simp
      rw [e2, mul_rpow (by positivity) (by positivity), ← mul_assoc, ← neg_div, ← neg_div, ← hA] at e1
      have e3 := rpow_le_tangent (x := L / y) (p := κ / 2) (by positivity) (by positivity) (by linarith)
      have e4 : exp (-(χ * y) / 2) ≤ A * (1 - κ / 2 + κ / 2 * (L / y)) :=
        e1.trans (mul_le_mul_of_nonneg_left e3 hA0)
      calc y / phi K * exp (-(χ * y) / 2) ≤ y / phi K * (A * (1 - κ / 2 + κ / 2 * (L / y))) := by gcongr
        _ = _ := by field_simp
    · simp [indicator_of_notMem hy]
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_indicator measurableSet_Ioi, lintegral_add_right _ measurable_const,
    lintegral_const_mul _ (by fun_prop), tail_one K hK, setLIntegral_const]
  have h1 : 0 ≤ 1 - κ / 2 := by linarith
  refine (add_le_add_right (mul_le_mul_right (tail_zero K hK) _) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  change A * (1 - κ / 2) / phi K * phi K + A * (κ / 2) * L / phi K * (phi K / L) = A
  field_simp; ring

end LowerBounds.Reject.Gauss
