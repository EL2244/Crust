import Rime.Proof.Lemmas.Lift.OpenGauss
/-! # Rényi terms of one response under rejection -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace Rime.Lemmas.Renyi.Resp

noncomputable def Psi (a L : ℝ) : ℝ := L ^ a - 1 - a * (L - 1)

noncomputable def dF (b y : ℝ) : ℝ := if 0 < y then 1 - exp (-(b * y)) else 0

noncomputable def psiF (a b y : ℝ) : ℝ :=
  if 0 < y then exp (-(a * b * y)) - 1 + a * dF b y else 0

/-- The ratio (1 + ε) / (1 - ε). -/
noncomputable def e1 (ε : ℝ) : ℝ := (1 + ε) / (1 - ε)

theorem Psi_nonneg {a L : ℝ} (ha : 1 ≤ a) (hL : 0 ≤ L) : 0 ≤ Psi a L := by
  have h := one_add_mul_self_le_rpow_one_add (s := L - 1) (by linarith) ha
  have : 1 + (L - 1) = L := by ring
  rw [this] at h
  unfold Psi; linarith

theorem dF_nonneg {b : ℝ} (hb : 0 ≤ b) (y : ℝ) : 0 ≤ dF b y := by
  unfold dF; split_ifs with h
  · have : exp (-(b * y)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_nonneg hb h.le])
    linarith
  · exact le_rfl

theorem dF_lt_one (b y : ℝ) : dF b y < 1 := by
  unfold dF; split_ifs with h
  · linarith [exp_pos (-(b * y))]
  · exact one_pos

theorem Psi_one_sub_dF (a b y : ℝ) : Psi a (1 - dF b y) = psiF a b y := by
  unfold Psi psiF dF
  split_ifs with h
  · have : (1 - (1 - exp (-(b * y)))) = exp (-(b * y)) := by ring
    rw [this, ← exp_mul]
    have : -(b * y) * a = -(a * b * y) := by ring
    rw [this]; ring
  · simp

theorem psiF_nonneg {a : ℝ} (ha : 1 ≤ a) (b y : ℝ) : 0 ≤ psiF a b y := by
  rw [← Psi_one_sub_dF]
  exact Psi_nonneg ha (by linarith [dF_lt_one b y])

theorem exp_sub_le_of_nonpos {t : ℝ} (ht : t ≤ 0) : exp t - 1 - t ≤ t ^ 2 / 2 := by
  have h1 := quadratic_le_exp_of_nonneg (x := -t) (by linarith)
  have h2 : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
  have h3 : 0 < 1 + t + t ^ 2 / 2 := by nlinarith [sq_nonneg (t + 1)]
  have h4 : 1 ≤ exp (-t) * (1 + t + t ^ 2 / 2) := by
    have : 1 ≤ (1 + -t + (-t) ^ 2 / 2) * (1 + t + t ^ 2 / 2) := by nlinarith [sq_nonneg (t ^ 2)]
    exact this.trans (mul_le_mul_of_nonneg_right h1 h3.le)
  have h5 := mul_le_mul_of_nonneg_left h4 (exp_pos t).le
  rw [← mul_assoc, h2] at h5
  linarith

theorem exp_sub_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) : exp t - 1 - t ≤ t ^ 2 / 2 * exp t := by
  let h : ℝ → ℝ := fun s => (1 + s) * exp (-s) - 1 + s ^ 2 / 2
  have hd : ∀ s, HasDerivAt h (s * (1 - exp (-s))) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => exp (-s)) (exp (-s) * (-1)) s :=
      (hasDerivAt_neg s).exp
    have h2 : HasDerivAt (fun s : ℝ => 1 + s) 1 s := (hasDerivAt_id s).const_add 1
    have h3 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) ((2 * s) / 2) s := by
      simpa using (hasDerivAt_pow 2 s).div_const 2
    have := ((h2.mul h1).sub_const 1).add h3
    refine HasDerivAt.congr_deriv
      (f' := 1 * exp (-s) + (1 + s) * (exp (-s) * (-1)) + 2 * s / 2) this (by ring)
  have hm : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun s _ => (hd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hd s).deriv]
      have : exp (-s) ≤ 1 := exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hs])
      exact mul_nonneg (le_of_lt hs) (by linarith)
  have h0 := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [h, neg_zero, exp_zero] at h0
  have h2 : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
  have h5 := mul_le_mul_of_nonneg_left h0 (exp_pos t).le
  have : exp t * ((1 + t) * exp (-t) - 1 + t ^ 2 / 2)
      = (1 + t) * (exp t * exp (-t)) - exp t + t ^ 2 / 2 * exp t := by ring
  rw [this, h2] at h5
  linarith

theorem Psi_le_of_abs_le {a L x : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hx : |L - 1| ≤ x) :
    Psi a L ≤ a ^ 2 * exp (a * x) * x ^ 2 / 2 := by
  have hx0 : 0 ≤ x := (abs_nonneg _).trans hx
  have h1 : L ^ a ≤ exp (a * (L - 1)) := by
    have : L ≤ exp (L - 1) := by linarith [add_one_le_exp (L - 1)]
    calc L ^ a ≤ (exp (L - 1)) ^ a := rpow_le_rpow hL this ha
      _ = exp (a * (L - 1)) := by rw [← exp_mul, mul_comm]
  have habs := abs_le.mp hx
  have ht : |a * (L - 1)| ≤ a * x := by
    rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left hx ha
  have hsq : (a * (L - 1)) ^ 2 ≤ (a * x) ^ 2 := by
    rw [← sq_abs (a * (L - 1))]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hE : 1 ≤ exp (a * x) := one_le_exp (mul_nonneg ha hx0)
  unfold Psi
  rcases le_total (a * (L - 1)) 0 with h | h
  · have := exp_sub_le_of_nonpos h
    nlinarith [sq_nonneg (a * x)]
  · have h2 := exp_sub_le_of_nonneg h
    have h3 : exp (a * (L - 1)) ≤ exp (a * x) := exp_le_exp.mpr ((le_abs_self _).trans ht)
    have h4 : (a * (L - 1)) ^ 2 / 2 * exp (a * (L - 1)) ≤ (a * x) ^ 2 / 2 * exp (a * x) :=
      mul_le_mul (by linarith) h3 (exp_pos _).le (by positivity)
    nlinarith

theorem one_le_e1 {ε : ℝ} (hε : 0 ≤ ε) (h : ε < 1) : 1 ≤ e1 ε := by
  unfold e1; rw [le_div_iff₀ (by linarith)]; linarith

theorem one_sub_inv_e1_le {ε : ℝ} (hε : 0 ≤ ε) (h : ε < 1) : 1 - 1 / e1 ε ≤ 2 * ε := by
  unfold e1
  rw [one_div_div, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
  nlinarith

open Rime.Lemmas.LiftOpen (Qf gaussianReal_real_Ioi gaussianReal_eq_map_std)

/-- The standard normal density. -/
noncomputable def phi (t : ℝ) : ℝ := gaussianPDFReal 0 1 t

/-- The mean of max(X - t, 0) for a standard normal value X. -/
noncomputable def ps (t : ℝ) : ℝ := phi t - t * Qf t

/-- A bound on the accepted mass that is lost above the threshold κ, for a shift of length b and the fraction g of the
variance. -/
noncomputable def etaPlus (g b κ M : ℝ) : ℝ := b / √g * ps (κ * √g) / M

/-- M times this bounds the mean of psiF, the part of the Rényi moment of order a that comes from above the threshold. -/
noncomputable def gPlus (g a b κ M : ℝ) : ℝ :=
  (exp (a * b * κ + a ^ 2 * (b / √g) ^ 2 / 2) * Qf (κ * √g + a * (b / √g)) - Qf (κ * √g)
    + a * (b / √g) * ps (κ * √g)) / M

noncomputable def Ft1 (b y : ℝ) : ℝ := b * max y 0

noncomputable def Ft2 (a b y : ℝ) : ℝ := if 0 < y then exp (-(a * b * y)) - 1 + a * b * y else 0

theorem Ft2_eq (a b y : ℝ) :
    Ft2 a b y = exp (-(a * b * max y 0)) - 1 + a * b * max y 0 := by
  unfold Ft2
  split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.mp h)]; simp

theorem dF_le_Ft1 (b y : ℝ) : dF b y ≤ Ft1 b y := by
  unfold dF Ft1
  split_ifs with h
  · rw [max_eq_left h.le]; linarith [add_one_le_exp (-(b * y))]
  · rw [max_eq_right (not_lt.mp h)]; simp

theorem psiF_le_Ft2 {a : ℝ} (ha : 0 ≤ a) (b y : ℝ) : psiF a b y ≤ Ft2 a b y := by
  unfold psiF Ft2
  split_ifs with h
  · have h1 := dF_le_Ft1 b y
    unfold Ft1 at h1
    rw [max_eq_left h.le] at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 ha]
  · exact le_rfl

theorem Ft1_nonneg {b : ℝ} (hb : 0 ≤ b) (y : ℝ) : 0 ≤ Ft1 b y :=
  mul_nonneg hb (le_max_right _ _)

theorem Ft2_nonneg (a b y : ℝ) : 0 ≤ Ft2 a b y := by
  rw [Ft2_eq]; linarith [add_one_le_exp (-(a * b * max y 0))]

theorem convexOn_posPart : ConvexOn ℝ univ fun y : ℝ => max y 0 :=
  (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)

theorem convexOn_Ft1 {b : ℝ} (hb : 0 ≤ b) : ConvexOn ℝ univ (Ft1 b) :=
  convexOn_posPart.smul hb

theorem convexOn_Ft2 {a b : ℝ} (hab : 0 ≤ a * b) : ConvexOn ℝ univ (Ft2 a b) := by
  set s := a * b with hs
  let h : ℝ → ℝ := fun t => exp (-(s * t)) - 1 + s * t
  have himg : (fun y : ℝ => max y 0) '' univ = Ici 0 := by
    ext t
    simp only [image_univ, mem_range, mem_Ici]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ le_max_right _ _, fun ht => ⟨t, max_eq_left ht⟩⟩
  have hc : ConvexOn ℝ (Ici 0) h := by
    refine ⟨convex_Ici 0, fun x _ y _ p q hp hq hpq => ?_⟩
    have := convexOn_exp.2 (mem_univ (-(s * x))) (mem_univ (-(s * y))) hp hq hpq
    simp only [smul_eq_mul, h] at this ⊢
    have e : -(s * (p * x + q * y)) = p * -(s * x) + q * -(s * y) := by ring
    rw [e]
    have hq' : q = 1 - p := by linarith
    subst hq'
    nlinarith
  have hm : MonotoneOn h (Ici 0) := by
    intro x hx y _ hxy
    simp only [h]
    have h1 : exp (-(s * x)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_nonneg hab (mem_Ici.mp hx)])
    have h2 : exp (-(s * y)) = exp (-(s * x)) * exp (-(s * (y - x))) := by
      rw [← exp_add]; congr 1; ring
    have h3 := add_one_le_exp (-(s * (y - x)))
    have h4 : 0 ≤ s * (y - x) := mul_nonneg hab (by linarith)
    have h5 := mul_le_mul_of_nonneg_left h3 (exp_pos (-(s * x))).le
    nlinarith
  have := ConvexOn.comp (himg ▸ hc) convexOn_posPart (himg ▸ hm)
  refine this.congr fun y _ => ?_
  simp only [Function.comp, h]
  rw [Ft2_eq]

theorem jensen_lintegral (ν : Measure ℝ) [IsProbabilityMeasure ν] {F f : ℝ → ℝ}
    (hF : ConvexOn ℝ univ F) (hF0 : ∀ y, 0 ≤ F y) (hf : Measurable f) (hfi : Integrable f ν) :
    ENNReal.ofReal (F (∫ y, f y ∂ν)) ≤ ∫⁻ y, ENNReal.ofReal (F (f y)) ∂ν := by
  have hc : Continuous F := continuousOn_univ.mp (hF.continuousOn isOpen_univ)
  by_cases htop : ∫⁻ y, ENNReal.ofReal (F (f y)) ∂ν = ∞
  · rw [htop]; exact le_top
  · have hi : Integrable (fun y => F (f y)) ν :=
      (lintegral_ofReal_ne_top_iff_integrable (hc.measurable.comp hf).aestronglyMeasurable
        (ae_of_all _ fun y => hF0 _)).mp htop
    have := hF.map_integral_le hc.continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _) hfi hi
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => hF0 _)]
    exact ENNReal.ofReal_le_ofReal this

theorem pdf_factor {g w : ℝ≥0} (hg : g ≠ 0) (hw : w ≠ 0) (h : (g : ℝ) + w = 1) (x y : ℝ) :
    gaussianPDFReal 0 g y * gaussianPDFReal y w x
      = phi x * gaussianPDFReal (g * x) (g * w) y := by
  have hg' : (0 : ℝ) < g := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hg)
  have hw' : (0 : ℝ) < w := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hw)
  unfold phi
  simp only [gaussianPDFReal, NNReal.coe_mul, NNReal.coe_one]
  have hs : √(2 * π * g) * √(2 * π * w) = √(2 * π * 1) * √(2 * π * (g * w)) := by
    rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]; congr 1; ring
  have he : exp (-(y - 0) ^ 2 / (2 * g)) * exp (-(x - y) ^ 2 / (2 * w))
      = exp (-(x - 0) ^ 2 / (2 * 1)) * exp (-(y - g * x) ^ 2 / (2 * (g * w))) := by
    rw [← exp_add, ← exp_add]
    congr 1
    have hw1 : (w : ℝ) = 1 - g := by linarith
    have : (1 - (g : ℝ)) ≠ 0 := by rw [← hw1]; exact hw'.ne'
    rw [hw1]
    field_simp
    ring
  calc (√(2 * π * g))⁻¹ * exp (-(y - 0) ^ 2 / (2 * g))
        * ((√(2 * π * w))⁻¹ * exp (-(x - y) ^ 2 / (2 * w)))
      = (√(2 * π * g) * √(2 * π * w))⁻¹
        * (exp (-(y - 0) ^ 2 / (2 * g)) * exp (-(x - y) ^ 2 / (2 * w))) := by
        rw [mul_inv]; ring
    _ = _ := by rw [hs, he, mul_inv]; ring

theorem jensen_step {F : ℝ → ℝ} (hF : ConvexOn ℝ univ F) (hF0 : ∀ y, 0 ≤ F y)
    {g w : ℝ≥0} (hg : g ≠ 0) (hw : w ≠ 0) (h : (g : ℝ) + w = 1) (κ x : ℝ) :
    ENNReal.ofReal (F (x - κ) * phi x)
      ≤ ∫⁻ y, ENNReal.ofReal (F (y / g - κ) * (gaussianPDFReal 0 g y * gaussianPDFReal y w x)) := by
  have hg' : (0 : ℝ) < g := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hg)
  have hc : Continuous F := continuousOn_univ.mp (hF.continuousOn isOpen_univ)
  have hgw : g * w ≠ 0 := mul_ne_zero hg hw
  have hid : Integrable (fun y : ℝ => y) (gaussianReal (g * x) (g * w)) :=
    (memLp_id_gaussianReal 1).integrable (by simp)
  have hJ := jensen_lintegral (gaussianReal (g * x) (g * w)) hF hF0
    (f := fun y => y / g - κ) (by fun_prop) ((hid.div_const _).sub (integrable_const κ))
  have hmean : ∫ y, (y / (g : ℝ) - κ) ∂(gaussianReal (g * x) (g * w)) = x - κ := by
    rw [integral_sub (hid.div_const _) (integrable_const κ), integral_div, integral_id_gaussianReal]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    field_simp
  rw [hmean, gaussianReal_of_var_ne_zero _ hgw,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (by have := hc.measurable; fun_prop)] at hJ
  have hφ : 0 ≤ phi x := gaussianPDFReal_nonneg _ _ _
  simp_rw [pdf_factor hg hw h]
  rw [ENNReal.ofReal_mul (hF0 _)]
  calc ENNReal.ofReal (F (x - κ)) * ENNReal.ofReal (phi x)
      ≤ (∫⁻ y, (gaussianPDF (g * x) (g * w) * fun y => ENNReal.ofReal (F (y / g - κ))) y)
        * ENNReal.ofReal (phi x) := by gcongr
    _ = _ := by
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y => ?_
      simp only [Pi.mul_apply, gaussianPDF]
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul' hφ]
      congr 1
      ring

theorem phi_eq (x : ℝ) : phi x = (√(2 * π))⁻¹ * exp (-(1 / 2) * x ^ 2) := by
  unfold phi
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

theorem setIntegral_std (f : ℝ → ℝ) (k : ℝ) :
    ∫ x in Ioi k, f x ∂(gaussianReal 0 1) = ∫ x in Ioi k, phi x * f x := by
  rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases h : x ∈ Ioi k
  · simp [indicator_of_mem h, phi]
  · simp [indicator_of_notMem h]

theorem setIntegral_id_std (k : ℝ) : ∫ x in Ioi k, x ∂(gaussianReal 0 1) = phi k := by
  rw [setIntegral_std]
  have hd : ∀ x ∈ Ici k, HasDerivAt (fun x => -phi x) (phi x * x) x := by
    intro x _
    simp_rw [phi_eq]
    have h1 : HasDerivAt (fun x : ℝ => -(1 / 2) * x ^ 2) (-(1 / 2) * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-(1 / 2) : ℝ)
    have h2 := (h1.exp.const_mul (√(2 * π))⁻¹).neg
    exact HasDerivAt.congr_deriv h2 (by ring)
  have hi : IntegrableOn (fun x => phi x * x) (Ioi k) := by
    have := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (√(2 * π))⁻¹
    refine (this.congr (ae_of_all _ fun x => ?_)).integrableOn
    simp only [phi_eq]; ring
  have ht : Filter.Tendsto (fun x => -phi x) Filter.atTop (nhds 0) := by
    simp_rw [phi_eq]
    have h1 : Filter.Tendsto (fun x : ℝ => -(1 / 2) * x ^ 2) Filter.atTop Filter.atBot :=
      (Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num)
    have := ((tendsto_exp_atBot.comp h1).const_mul (√(2 * π))⁻¹).neg
    simpa using this
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht]
  simp

theorem setIntegral_exp_std (s k : ℝ) :
    ∫ x in Ioi k, exp (-(s * x)) ∂(gaussianReal 0 1) = exp (s ^ 2 / 2) * Qf (k + s) := by
  rw [setIntegral_std]
  have h : ∀ x, phi x * exp (-(s * x)) = exp (s ^ 2 / 2) * gaussianPDFReal (-s) 1 x := by
    intro x
    unfold phi
    simp only [gaussianPDFReal, NNReal.coe_one]
    rw [mul_assoc, ← exp_add, mul_left_comm, ← exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [integral_const_mul]
  congr 1
  have h1 := gaussianReal_real_Ioi (d := 1) one_ne_zero (-s) k
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)] at h1
  rw [h1]
  simp

theorem integrable_id_std : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable (by simp)

theorem posPart_eq_indicator (k x : ℝ) : max (x - k) 0 = (Ioi k).indicator (fun x => x - k) x := by
  by_cases h : x ∈ Ioi k
  · rw [indicator_of_mem h, max_eq_left (by linarith [mem_Ioi.mp h])]
  · rw [indicator_of_notMem h, max_eq_right (by linarith [not_lt.mp (show ¬ k < x from h)])]

theorem integral_posPart_std (k : ℝ) : ∫ x, max (x - k) 0 ∂(gaussianReal 0 1) = ps k := by
  simp_rw [posPart_eq_indicator]
  rw [integral_indicator measurableSet_Ioi,
    integral_sub integrable_id_std.integrableOn (integrable_const k), setIntegral_id_std,
    setIntegral_const, smul_eq_mul]
  unfold ps Qf
  ring

theorem ps_nonneg (k : ℝ) : 0 ≤ ps k :=
  integral_posPart_std k ▸ integral_nonneg fun _ => le_max_right _ _

theorem Ft2_eq_indicator (a c k x : ℝ) : Ft2 a c (x - k)
    = (Ioi k).indicator (fun x => exp (a * c * k) * exp (-(a * c * x)) - 1 + a * c * (x - k)) x := by
  unfold Ft2
  by_cases h : x ∈ Ioi k
  · rw [indicator_of_mem h, if_pos (by linarith [mem_Ioi.mp h]), ← exp_add]
    congr 3
    ring
  · rw [indicator_of_notMem h, if_neg (by linarith [not_lt.mp (show ¬ k < x from h)])]

theorem integrable_exp_neg_std (s : ℝ) :
    Integrable (fun x : ℝ => exp (-(s * x))) (gaussianReal 0 1) := by
  simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-s)

theorem integrable_Ft2_std (a c k : ℝ) :
    Integrable (fun x => Ft2 a c (x - k)) (gaussianReal 0 1) := by
  simp_rw [Ft2_eq_indicator]
  exact ((((integrable_exp_neg_std (a * c)).const_mul _).sub (integrable_const 1)).add
    ((integrable_id_std.sub (integrable_const k)).const_mul _)).indicator measurableSet_Ioi

theorem integral_Ft2_std (a c k : ℝ) : ∫ x, Ft2 a c (x - k) ∂(gaussianReal 0 1)
    = exp (a * c * k + (a * c) ^ 2 / 2) * Qf (k + a * c) - Qf k + a * c * ps k := by
  simp_rw [Ft2_eq_indicator]
  have h1 : IntegrableOn (fun x => exp (a * c * k) * exp (-(a * c * x))) (Ioi k) (gaussianReal 0 1) :=
    ((integrable_exp_neg_std (a * c)).const_mul _).integrableOn
  have h2 : IntegrableOn (fun x => exp (a * c * k) * exp (-(a * c * x)) - 1) (Ioi k)
      (gaussianReal 0 1) := h1.sub (integrable_const 1)
  have h3 : IntegrableOn (fun x => x - k) (Ioi k) (gaussianReal 0 1) :=
    (integrable_id_std.sub (integrable_const k)).integrableOn
  have h4 : ∫ x in Ioi k, (x - k) ∂(gaussianReal 0 1) = ps k := by
    rw [← integral_posPart_std, ← integral_indicator measurableSet_Ioi]
    simp_rw [posPart_eq_indicator]
  rw [integral_indicator measurableSet_Ioi, integral_add h2 (h3.const_mul _),
    integral_sub h1 (integrable_const 1), integral_const_mul, integral_const_mul, h4,
    setIntegral_exp_std, setIntegral_const, exp_add]
  unfold Qf
  simp only [smul_eq_mul, mul_one]
  ring

theorem scale_arg {g : ℝ} (hg : 0 < g) (κ x : ℝ) :
    (√g * x + 0) / g - κ = (x - κ * √g) / √g := by
  have h := sqrt_pos.mpr hg
  have h2 : g = √g * √g := (mul_self_sqrt hg.le).symm
  nth_rewrite 2 [h2]
  field_simp
  ring

theorem mass_Ft1 {g : ℝ≥0} (hg : g ≠ 0) {b M : ℝ} (hb : 0 ≤ b) (hM : M ≠ 0) (κ : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Ft1 b (y / g - κ)) ∂(gaussianReal 0 g)
      = ENNReal.ofReal (M * etaPlus g b κ M) := by
  have hg' : (0 : ℝ) < g := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hg)
  have hs := sqrt_pos.mpr hg'
  rw [gaussianReal_eq_map_std, lintegral_map (by unfold Ft1; fun_prop) (by fun_prop)]
  have h : ∀ x : ℝ, Ft1 b ((√(g : ℝ) * x + 0) / g - κ) = b / √g * max (x - κ * √g) 0 := by
    intro x
    unfold Ft1
    rw [scale_arg hg', ← zero_div √(g : ℝ), max_div_div_right hs.le, zero_div]
    ring
  simp_rw [h]
  have hi : Integrable (fun x : ℝ => b / √g * max (x - κ * √g) 0) (gaussianReal 0 1) :=
    (integrable_id_std.sub (integrable_const _)).pos_part.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => mul_nonneg (by positivity) (le_max_right _ _)), integral_const_mul,
    integral_posPart_std]
  congr 1
  unfold etaPlus
  field_simp

theorem mass_Ft2 {g : ℝ≥0} (hg : g ≠ 0) {M : ℝ} (hM : M ≠ 0) (a b κ : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Ft2 a b (y / g - κ)) ∂(gaussianReal 0 g)
      = ENNReal.ofReal (M * gPlus g a b κ M) := by
  have hg' : (0 : ℝ) < g := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hg)
  have hs := sqrt_pos.mpr hg'
  have hmF : Measurable (Ft2 a b) := by
    have : Ft2 a b = fun y => exp (-(a * b * max y 0)) - 1 + a * b * max y 0 := funext (Ft2_eq a b)
    rw [this]; fun_prop
  rw [gaussianReal_eq_map_std, lintegral_map (by fun_prop) (by fun_prop)]
  have h : ∀ x : ℝ, Ft2 a b ((√(g : ℝ) * x + 0) / g - κ) = Ft2 a (b / √g) (x - κ * √g) := by
    intro x
    rw [Ft2_eq, Ft2_eq, scale_arg hg', ← zero_div √(g : ℝ), max_div_div_right hs.le, zero_div]
    have : a * b * (max (x - κ * √g) 0 / √g) = a * (b / √g) * max (x - κ * √g) 0 := by ring
    rw [this]
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_Ft2_std _ _ _)
    (ae_of_all _ fun x => Ft2_nonneg _ _ _), integral_Ft2_std]
  congr 1
  unfold gPlus
  have e : a * (b / √g) * (κ * √g) + (a * (b / √g)) ^ 2 / 2
      = a * b * κ + a ^ 2 * (b / √g) ^ 2 / 2 := by field_simp
  rw [e, mul_div_cancel₀ _ hM]

theorem etaPlus_nonneg {g b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M) (κ : ℝ) : 0 ≤ etaPlus g b κ M :=
  div_nonneg (mul_nonneg (div_nonneg hb (sqrt_nonneg _)) (ps_nonneg _)) hM

theorem gPlus_nonneg {g M : ℝ} (hg : 0 < g) (hM : 0 ≤ M) (a b κ : ℝ) : 0 ≤ gPlus g a b κ M := by
  have hs := sqrt_pos.mpr hg
  have h := integral_Ft2_std a (b / √g) (κ * √g)
  have e : a * (b / √g) * (κ * √g) + (a * (b / √g)) ^ 2 / 2
      = a * b * κ + a ^ 2 * (b / √g) ^ 2 / 2 := by field_simp
  rw [e] at h
  unfold gPlus
  rw [← h]
  exact div_nonneg (integral_nonneg fun x => Ft2_nonneg _ _ _) hM

theorem mixture_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {ξ ψ : α → ℝ} (hξ : Measurable ξ) (hψ : Measurable ψ) (hψ0 : ∀ r, 0 ≤ ψ r)
    {F : ℝ → ℝ} (hF : ConvexOn ℝ univ F) (hF0 : ∀ y, 0 ≤ F y)
    {g w : ℝ≥0} (hg : g ≠ 0) (hw : w ≠ 0) (h : (g : ℝ) + w = 1) (κ : ℝ) {C : ℝ≥0∞}
    (hC : ∀ y, ∫⁻ r, ENNReal.ofReal (gaussianPDFReal y w (ξ r) * ψ r) ∂μ ≤ C) :
    ∫⁻ r, ENNReal.ofReal (F (ξ r - κ) * (phi (ξ r) * ψ r)) ∂μ
      ≤ C * ∫⁻ y, ENNReal.ofReal (F (y / g - κ)) ∂(gaussianReal 0 g) := by
  have hc : Measurable F := (continuousOn_univ.mp (hF.continuousOn isOpen_univ)).measurable
  let A : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (F (y / g - κ) * gaussianPDFReal 0 g y)
  let B : α → ℝ → ℝ≥0∞ := fun r y => ENNReal.ofReal (gaussianPDFReal y w (ξ r) * ψ r)
  have hA : Measurable A := by
    have := measurable_gaussianPDFReal 0 g
    fun_prop
  have hB : Measurable (Function.uncurry B) := by
    simp only [B, gaussianPDFReal, Function.uncurry_def]
    fun_prop
  have hpt : ∀ r, ENNReal.ofReal (F (ξ r - κ) * (phi (ξ r) * ψ r)) ≤ ∫⁻ y, A y * B r y := by
    intro r
    rw [← mul_assoc, ENNReal.ofReal_mul' (hψ0 r)]
    calc ENNReal.ofReal (F (ξ r - κ) * phi (ξ r)) * ENNReal.ofReal (ψ r)
        ≤ (∫⁻ y, ENNReal.ofReal (F (y / g - κ)
            * (gaussianPDFReal 0 g y * gaussianPDFReal y w (ξ r)))) * ENNReal.ofReal (ψ r) := by
          gcongr; exact jensen_step hF hF0 hg hw h κ (ξ r)
      _ = _ := by
          rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun y => ?_
          simp only [A, B]
          rw [← ENNReal.ofReal_mul' (hψ0 r),
            ← ENNReal.ofReal_mul (mul_nonneg (hF0 _) (gaussianPDFReal_nonneg _ _ _))]
          congr 1
          ring
  calc ∫⁻ r, ENNReal.ofReal (F (ξ r - κ) * (phi (ξ r) * ψ r)) ∂μ
      ≤ ∫⁻ r, (∫⁻ y, A y * B r y) ∂μ := lintegral_mono hpt
    _ = ∫⁻ y, ∫⁻ r, A y * B r y ∂μ := by
        refine lintegral_lintegral_swap (f := fun r y => A y * B r y) ?_
        exact ((hA.comp measurable_snd).mul hB).aemeasurable
    _ ≤ ∫⁻ y, A y * C := by
        refine lintegral_mono fun y => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact hC y
    _ = _ := by
        rw [lintegral_mul_const _ hA, mul_comm, gaussianReal_of_var_ne_zero _ hg,
          lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
        congr 1
        refine lintegral_congr fun y => ?_
        simp only [A, Pi.mul_apply, gaussianPDF]
        rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), mul_comm]

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def rho (z : E) : ℝ := exp (-‖z‖ ^ 2 / 2)

noncomputable def NSig (C : ℝ) (z : E) : ℝ := C * rho z

noncomputable def NSigV (C ω : ℝ) (vh z : E) : ℝ :=
  C / ω * exp (-(‖z‖ ^ 2 + (1 / ω ^ 2 - 1) * inner ℝ z vh ^ 2) / 2)

noncomputable def xi (v z : E) : ℝ := -(inner ℝ z v) / ‖v‖

/-- The threshold, in deviations along the shift, above which the ratio of densities passes M. -/
noncomputable def kappa (M b : ℝ) : ℝ := (log M - b ^ 2 / 2) / b

noncomputable def orth (C : ℝ) (v z : E) : ℝ :=
  C * √(2 * π) * exp (-(‖z‖ ^ 2 - xi v z ^ 2) / 2)

theorem rho_pos (z : E) : 0 < rho z := exp_pos _

theorem continuous_xi (v : E) : Continuous (xi v) := by unfold xi; fun_prop

theorem continuous_orth (C : ℝ) (v : E) : Continuous (orth C v) := by
  have := continuous_xi v
  unfold orth; fun_prop

theorem ratio_eq {v : E} (hv : v ≠ 0) {M : ℝ} (hM : 0 < M) (r : E) :
    M * rho r / rho (r + v) = exp (-(‖v‖ * (xi v (r + v) - kappa M ‖v‖))) := by
  have hb : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  unfold rho xi kappa
  nth_rewrite 1 [← exp_log hM]
  rw [← exp_add, ← exp_sub, norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq]
  congr 1
  field_simp
  ring

theorem NSig_eq (C : ℝ) (v z : E) : NSig C z = phi (xi v z) * orth C v z := by
  have h : √(2 * π) ≠ 0 := by positivity
  unfold NSig rho orth
  rw [phi_eq]
  have : exp (-‖z‖ ^ 2 / 2)
      = exp (-(1 / 2) * xi v z ^ 2) * exp (-(‖z‖ ^ 2 - xi v z ^ 2) / 2) := by
    rw [← exp_add]; congr 1; ring
  rw [this]
  field_simp

theorem NSigV_eq (C : ℝ) {ω : ℝ} (hω : 0 < ω) {w : ℝ≥0} (hw : (w : ℝ) = ω ^ 2) {v : E}
    (hv : v ≠ 0) (y : ℝ) (z : E) :
    NSigV C ω (‖v‖⁻¹ • v) (z - (-y) • (‖v‖⁻¹ • v))
      = gaussianPDFReal y w (xi v z) * orth C v z := by
  have hb : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h : √(2 * π) ≠ 0 := by positivity
  set vh := ‖v‖⁻¹ • v with hvh
  have h1 : ‖vh‖ = 1 := by rw [hvh, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb]
  have h2 : inner ℝ z vh = -xi v z := by
    rw [hvh, real_inner_smul_right]; unfold xi; field_simp
  have h3 : inner ℝ (z - (-y) • vh) vh = y - xi v z := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h1, h2]; ring
  have h4 : ‖z - (-y) • vh‖ ^ 2 = ‖z‖ ^ 2 - 2 * y * xi v z + y ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, h1, h2, mul_one, norm_neg,
      Real.norm_eq_abs, sq_abs]
    ring
  have h5 : √(2 * π * ω ^ 2) = √(2 * π) * ω := by
    rw [sqrt_mul (by positivity), sqrt_sq hω.le]
  unfold NSigV orth
  simp only [gaussianPDFReal, hw]
  rw [h3, h4, h5]
  have : exp (-(‖z‖ ^ 2 - 2 * y * xi v z + y ^ 2 + (1 / ω ^ 2 - 1) * (y - xi v z) ^ 2) / 2)
      = exp (-(xi v z - y) ^ 2 / (2 * ω ^ 2)) * exp (-(‖z‖ ^ 2 - xi v z ^ 2) / 2) := by
    rw [← exp_add]; congr 1; field_simp; ring
  rw [this]
  field_simp

variable [MeasurableSpace E] [BorelSpace E] {α : Type*} [MeasurableSpace α]

theorem lemma2 (μ : Measure α) [SFinite μ] {e : α → E} (he : Measurable e) {v : E} (hv : v ≠ 0)
    {C U ε ω M a : ℝ} (hC : 0 < C) (hU : 0 ≤ (1 + ε) * U) (hω0 : 0 < ω) (hω1 : ω < 1) (hM : 0 < M)
    (ha : 0 ≤ a) (κ : ℝ)
    (hS : ∀ u : E, ∫⁻ r, ENNReal.ofReal (NSigV C ω (‖v‖⁻¹ • v) (e r - u)) ∂μ
      ≤ ENNReal.ofReal ((1 + ε) * U)) :
    ∫⁻ r, ENNReal.ofReal (dF ‖v‖ (xi v (e r) - κ) * NSig C (e r)) ∂μ
        ≤ ENNReal.ofReal ((1 + ε) * U * (M * etaPlus (1 - ω ^ 2) ‖v‖ κ M)) ∧
      ∫⁻ r, ENNReal.ofReal (psiF a ‖v‖ (xi v (e r) - κ) * NSig C (e r)) ∂μ
        ≤ ENNReal.ofReal ((1 + ε) * U * (M * gPlus (1 - ω ^ 2) a ‖v‖ κ M)) := by
  have hg0 : 0 < 1 - ω ^ 2 := by nlinarith
  let g : ℝ≥0 := ⟨1 - ω ^ 2, hg0.le⟩
  let w : ℝ≥0 := ⟨ω ^ 2, sq_nonneg ω⟩
  have hg : g ≠ 0 := fun h => hg0.ne' (congrArg NNReal.toReal h)
  have hw : w ≠ 0 := fun h => (pow_pos hω0 2).ne' (congrArg NNReal.toReal h)
  have hgw : (g : ℝ) + w = 1 := by show 1 - ω ^ 2 + ω ^ 2 = 1; ring
  have hξ : Measurable fun r => xi v (e r) := (continuous_xi v).measurable.comp he
  have hψ : Measurable fun r => orth C v (e r) := (continuous_orth C v).measurable.comp he
  have hψ0 : ∀ r, 0 ≤ orth C v (e r) := fun r => by unfold orth; positivity
  have hN : ∀ r, 0 ≤ NSig C (e r) := fun r => (mul_pos hC (rho_pos _)).le
  have hmix : ∀ y, ∫⁻ r, ENNReal.ofReal (gaussianPDFReal y w (xi v (e r)) * orth C v (e r)) ∂μ
      ≤ ENNReal.ofReal ((1 + ε) * U) := fun y => by
    have := hS ((-y) • (‖v‖⁻¹ • v))
    simp_rw [NSigV_eq C hω0 (w := w) rfl hv y] at this
    exact this
  constructor
  · have h := mixture_bound μ hξ hψ hψ0 (convexOn_Ft1 (norm_nonneg v))
      (Ft1_nonneg (norm_nonneg v)) hg hw hgw κ hmix
    rw [mass_Ft1 hg (norm_nonneg v) hM.ne', ← ENNReal.ofReal_mul hU] at h
    refine le_trans (lintegral_mono fun r => ENNReal.ofReal_le_ofReal ?_) h
    rw [← NSig_eq]
    exact mul_le_mul_of_nonneg_right (dF_le_Ft1 _ _) (hN r)
  · have h := mixture_bound μ hξ hψ hψ0 (convexOn_Ft2 (mul_nonneg ha (norm_nonneg v)))
      (Ft2_nonneg a ‖v‖) hg hw hgw κ hmix
    rw [mass_Ft2 hg hM.ne', ← ENNReal.ofReal_mul hU] at h
    refine le_trans (lintegral_mono fun r => ENNReal.ofReal_le_ofReal ?_) h
    rw [← NSig_eq]
    exact mul_le_mul_of_nonneg_right (psiF_le_Ft2 ha _ _) (hN r)

end Geometry

theorem even_convex_mono {H : ℝ → ℝ} (hH : ConvexOn ℝ univ H) {b₁ b₂ : ℝ} (h0 : 0 ≤ b₁)
    (h12 : b₁ ≤ b₂) (hb : 0 < b₂) (c y : ℝ) :
    H (c + b₁ * y) + H (c + b₁ * -y) ≤ H (c + b₂ * y) + H (c + b₂ * -y) := by
  have ht0 : 0 ≤ b₁ / b₂ := div_nonneg h0 hb.le
  have ht1 : b₁ / b₂ ≤ 1 := (div_le_one hb).mpr h12
  have h1 := hH.2 (mem_univ (c + b₂ * y)) (mem_univ (c + b₂ * -y))
    (show 0 ≤ (1 + b₁ / b₂) / 2 by linarith) (show 0 ≤ (1 - b₁ / b₂) / 2 by linarith) (by ring)
  have h2 := hH.2 (mem_univ (c + b₂ * y)) (mem_univ (c + b₂ * -y))
    (show 0 ≤ (1 - b₁ / b₂) / 2 by linarith) (show 0 ≤ (1 + b₁ / b₂) / 2 by linarith) (by ring)
  simp only [smul_eq_mul] at h1 h2
  rw [show (1 + b₁ / b₂) / 2 * (c + b₂ * y) + (1 - b₁ / b₂) / 2 * (c + b₂ * -y) = c + b₁ * y by
    field_simp; ring] at h1
  rw [show (1 - b₁ / b₂) / 2 * (c + b₂ * y) + (1 + b₁ / b₂) / 2 * (c + b₂ * -y) = c + b₁ * -y by
    field_simp; ring] at h2
  linarith

theorem gauss_convex_mono {H : ℝ → ℝ} (hH : ConvexOn ℝ univ H) (hH0 : ∀ y, 0 ≤ H y)
    (hm : Monotone H) (g : ℝ≥0) {b₁ b₂ c₁ c₂ : ℝ} (h0 : 0 ≤ b₁) (h12 : b₁ ≤ b₂) (hb : 0 < b₂)
    (hc : c₁ ≤ c₂) :
    ∫⁻ y, ENNReal.ofReal (H (c₁ + b₁ * (y / g))) ∂(gaussianReal 0 g)
      ≤ ∫⁻ y, ENNReal.ofReal (H (c₂ + b₂ * (y / g))) ∂(gaussianReal 0 g) := by
  have hmeas : Measurable H := hm.measurable
  have hsym : ∀ b c : ℝ, 2 * ∫⁻ y, ENNReal.ofReal (H (c + b * (y / g))) ∂(gaussianReal 0 g)
      = ∫⁻ y, ENNReal.ofReal (H (c + b * (y / g)) + H (c + b * -(y / g))) ∂(gaussianReal 0 g) := by
    intro b c
    have h1 : ∫⁻ y, ENNReal.ofReal (H (c + b * (y / g))) ∂(gaussianReal 0 g)
        = ∫⁻ y, ENNReal.ofReal (H (c + b * -(y / g))) ∂(gaussianReal 0 g) := by
      have hneg : (gaussianReal 0 g).map (fun x => -x) = gaussianReal 0 g := by
        rw [gaussianReal_map_neg, neg_zero]
      conv_lhs => rw [← hneg]
      rw [lintegral_map (by fun_prop) (by fun_prop)]
      simp_rw [neg_div]
    simp_rw [ENNReal.ofReal_add (hH0 _) (hH0 _)]
    rw [lintegral_add_left (by fun_prop), ← h1, two_mul]
  refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
    (hm (show c₁ + b₁ * (y / g) ≤ c₂ + b₁ * (y / g) by linarith))) ?_
  rw [← ENNReal.mul_le_mul_iff_right (a := 2) two_ne_zero ENNReal.ofNat_ne_top, hsym, hsym]
  exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (even_convex_mono hH h0 h12 hb _ _)

theorem monotone_Ft2 {a : ℝ} (ha : 0 ≤ a) : Monotone (Ft2 a 1) := by
  intro x y hxy
  rw [Ft2_eq, Ft2_eq, mul_one]
  have hx : 0 ≤ max x 0 := le_max_right _ _
  have hm : max x 0 ≤ max y 0 := max_le_max_right _ hxy
  set s := max x 0
  set t := max y 0
  have h1 : exp (-(a * s)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha hx])
  have h2 : exp (-(a * t)) = exp (-(a * s)) * exp (-(a * (t - s))) := by
    rw [← exp_add]; congr 1; ring
  have h3 := add_one_le_exp (-(a * (t - s)))
  have h4 : 0 ≤ a * (t - s) := mul_nonneg ha (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h3 (exp_pos (-(a * s))).le
  nlinarith

theorem scale_max {b : ℝ} (hb : 0 < b) (M y : ℝ) :
    b * max (y - kappa M b) 0 = max ((b ^ 2 / 2 - log M) + b * y) 0 := by
  rw [mul_max_of_nonneg _ _ hb.le, mul_zero]
  congr 1
  unfold kappa
  field_simp
  ring

theorem etaPlus_mono {g M b₁ b₂ : ℝ} (hg : 0 < g) (hM : 0 < M) (h0 : 0 < b₁) (h12 : b₁ ≤ b₂) :
    etaPlus g b₁ (kappa M b₁) M ≤ etaPlus g b₂ (kappa M b₂) M := by
  have hb : 0 < b₂ := by linarith
  lift g to ℝ≥0 using hg.le
  have hg0 : g ≠ 0 := (NNReal.coe_pos.mp hg).ne'
  have key : ∀ b : ℝ, 0 < b → ∀ y : ℝ,
      Ft1 b (y - kappa M b) = Ft1 1 ((b ^ 2 / 2 - log M) + b * y) := fun b hb y => by
    unfold Ft1; rw [scale_max hb, one_mul]
  have h := gauss_convex_mono (convexOn_Ft1 zero_le_one) (Ft1_nonneg zero_le_one)
    (fun x y hxy => by unfold Ft1; simpa using max_le_max_right (0 : ℝ) hxy) g h0.le h12 hb
    (c₁ := b₁ ^ 2 / 2 - log M) (c₂ := b₂ ^ 2 / 2 - log M) (by nlinarith)
  simp_rw [← key b₁ h0, ← key b₂ hb] at h
  rw [mass_Ft1 hg0 h0.le hM.ne', mass_Ft1 hg0 hb.le hM.ne', ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hM.le (etaPlus_nonneg hb.le hM.le _))] at h
  exact le_of_mul_le_mul_left h hM

theorem gPlus_mono {g M a b₁ b₂ : ℝ} (hg : 0 < g) (hM : 0 < M) (ha : 0 ≤ a) (h0 : 0 < b₁)
    (h12 : b₁ ≤ b₂) : gPlus g a b₁ (kappa M b₁) M ≤ gPlus g a b₂ (kappa M b₂) M := by
  have hb : 0 < b₂ := by linarith
  have hnn := gPlus_nonneg hg hM.le a b₂ (kappa M b₂)
  lift g to ℝ≥0 using hg.le
  have hg0 : g ≠ 0 := (NNReal.coe_pos.mp hg).ne'
  have key : ∀ b : ℝ, 0 < b → ∀ y : ℝ,
      Ft2 a b (y - kappa M b) = Ft2 a 1 ((b ^ 2 / 2 - log M) + b * y) := fun b hb y => by
    rw [Ft2_eq, Ft2_eq, mul_one, mul_assoc, scale_max hb]
  have h := gauss_convex_mono (convexOn_Ft2 (a := a) (b := 1) (by linarith)) (Ft2_nonneg a 1)
    (monotone_Ft2 ha) g h0.le h12 hb
    (c₁ := b₁ ^ 2 / 2 - log M) (c₂ := b₂ ^ 2 / 2 - log M) (by nlinarith)
  simp_rw [← key b₁ h0, ← key b₂ hb] at h
  rw [mass_Ft2 hg0 hM.ne', mass_Ft2 hg0 hM.ne', ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hM.le hnn)] at h
  exact le_of_mul_le_mul_left h hM

end Rime.Lemmas.Renyi.Resp
