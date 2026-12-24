import Graupel.Masked.Judge.Proof.Looks
/-! # Judges that see the dither under further normal noise -/
noncomputable section
namespace Graupel.Masked.Judge
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

/-- The code shows the dither plus normal noise of deviation `s`. -/
def blur (s : ℝ) : Kernel ℝ ℝ := ⟨fun x => gaussianReal x (var s), measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)⟩

/-- This code with a judge that strikes if `g` of view and response exceeds `c`. -/
def over (s c : ℝ) (g : ℝ × ℝ → ℝ) (hg : Measurable g) : Test ℝ where
  shows := blur s
  markov := ⟨fun x => instIsProbabilityMeasureGaussianReal x _⟩
  strikes p := (Ioi c).indicator (fun _ => (1 : ℝ)) (g p)
  measurable := (measurable_const.indicator measurableSet_Ioi).comp hg
  nonneg p := by by_cases h : g p ∈ Ioi c <;> simp [h]
  le_one p := by by_cases h : g p ∈ Ioi c <;> simp [h]

theorem lintegral_blur {J : Test ℝ} {s : ℝ} (hJ : J.shows = blur s) (σi a : ℝ) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂J.shown σi a = ∫⁻ x, ∫⁻ w, f (x, w) ∂gaussianReal x (var s) ∂gaussianReal a (var σi) := by
  have := J.markov
  rw [shown_eq, Measure.lintegral_compProd hf, hJ]; rfl

theorem view_blur {J : Test ℝ} {s : ℝ} (hJ : J.shows = blur s) (σi a : ℝ) :
    (J.shown σi a).map Prod.snd = normal a √(σi ^ 2 + s ^ 2) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have e : normal a √(σi ^ 2 + s ^ 2) = gaussianReal (a + 0) (var σi + var s) := by
    rw [normal, add_zero]; congr 1; ext
    simp only [NNReal.coe_mk, NNReal.coe_add]; exact sq_sqrt (by positivity)
  rw [lintegral_map hf measurable_snd, lintegral_blur hJ _ _ (f := fun p => f p.2) (hf.comp measurable_snd), e, ← lintegral_sum _ _ _ _ hf]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_map hf (measurable_const_add x), gaussianReal_map_const_add, zero_add]

/-- A judge that reads the view alone. -/
theorem struck_view (s c σi σx a : ℝ) (h : 0 < σi ^ 2 + s ^ 2) :
    (over s c Prod.fst measurable_fst).struck σi σx a = tail ((c - a) / √(σi ^ 2 + s ^ 2)) := by
  have m : Measurable ((Ioi c).indicator (1 : ℝ → ℝ)) := measurable_const.indicator measurableSet_Ioi
  have e : ∀ μ : Measure (ℝ × ℝ), ∀ [IsProbabilityMeasure μ], (μ.prod (normal 0 σx)).map (fun p => p.1.2) = μ.map Prod.snd := fun μ _ => by
    have : (fun p : (ℝ × ℝ) × ℝ => p.1.2) = Prod.snd ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  rw [← normal_Ioi a (sqrt_pos.2 h), ← view_blur (J := over s c Prod.fst measurable_fst) rfl, ← e, ← integral_indicator_one measurableSet_Ioi,
    integral_map (Measurable.aemeasurable (by fun_prop)) m.aestronglyMeasurable]
  rfl

theorem pdf_pair {v r : ℝ≥0} (hv : v ≠ 0) (hr : r ≠ 0) (x w : ℝ) : gaussianPDFReal 0 v x * gaussianPDFReal x r w =
    gaussianPDFReal 0 (v + r) w * gaussianPDFReal 0 (v * r / (v + r)) (x - v / (v + r) * w) := by
  have v0 : (0 : ℝ) < v := by positivity
  have r0 : (0 : ℝ) < r := by positivity
  simp only [gaussianPDFReal, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (√_)⁻¹ (exp _) (√_)⁻¹, ← exp_add, ← exp_add, ← mul_inv, ← mul_inv,
    ← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
  congr 2
  · congr 1; field_simp
  · field_simp; ring

theorem lintegral_dens (μ : ℝ) {t : ℝ≥0} (ht : t ≠ 0) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂gaussianReal μ t = ∫⁻ x, gaussianPDF μ t x * g x := by
  rw [gaussianReal_of_var_ne_zero _ ht, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hg]; rfl

theorem lintegral_pair {v r : ℝ≥0} (hv : v ≠ 0) (hr : r ≠ 0) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) {k : ℝ} (hk : k = v / (v + r)) :
    ∫⁻ x, ∫⁻ w, f (w, x - k * w) ∂gaussianReal x r ∂gaussianReal 0 v =
      ∫⁻ w, ∫⁻ h, f (w, h) ∂gaussianReal 0 (v * r / (v + r)) ∂gaussianReal 0 (v + r) := by
  have vr : v + r ≠ 0 := by simp [hv]
  have u : v * r / (v + r) ≠ 0 := div_ne_zero (mul_ne_zero hv hr) vr
  have mf : Measurable fun p : ℝ × ℝ => f (p.2, p.1 - k * p.2) := hf.comp (by fun_prop)
  have mp : Measurable fun p : ℝ × ℝ => gaussianPDF p.1 r p.2 :=
    measurable_uncurry_gaussianPDF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have m1 : Measurable fun p : ℝ × ℝ => gaussianPDF p.1 r p.2 * f (p.2, p.1 - k * p.2) := mp.fun_mul mf
  have m2 : Measurable fun p : ℝ × ℝ => gaussianPDF 0 v p.1 * (gaussianPDF p.1 r p.2 * f (p.2, p.1 - k * p.2)) :=
    ((measurable_gaussianPDF 0 v).comp measurable_fst).fun_mul m1
  have m3 : ∀ w, Measurable fun h => gaussianPDF 0 (v * r / (v + r)) h * f (w, h) := fun w =>
    (measurable_gaussianPDF _ _).fun_mul (hf.comp measurable_prodMk_left)
  calc ∫⁻ x, ∫⁻ w, f (w, x - k * w) ∂gaussianReal x r ∂gaussianReal 0 v
      = ∫⁻ x, ∫⁻ w, gaussianPDF x r w * f (w, x - k * w) ∂volume ∂gaussianReal 0 v :=
        lintegral_congr fun x => lintegral_dens x hr (mf.comp measurable_prodMk_left)
    _ = ∫⁻ x, gaussianPDF 0 v x * ∫⁻ w, gaussianPDF x r w * f (w, x - k * w) := lintegral_dens 0 hv m1.lintegral_prod_right'
    _ = ∫⁻ x, ∫⁻ w, gaussianPDF 0 v x * (gaussianPDF x r w * f (w, x - k * w)) :=
        lintegral_congr fun x => (lintegral_const_mul _ (m1.comp measurable_prodMk_left)).symm
    _ = ∫⁻ w, ∫⁻ x, gaussianPDF 0 v x * (gaussianPDF x r w * f (w, x - k * w)) := lintegral_lintegral_swap m2.aemeasurable
    _ = ∫⁻ w, gaussianPDF 0 (v + r) w * ∫⁻ h, gaussianPDF 0 (v * r / (v + r)) h * f (w, h) := by
        refine lintegral_congr fun w => ?_
        rw [← lintegral_const_mul _ (m3 w), ← lintegral_sub_right_eq_self
          (fun h => gaussianPDF 0 (v + r) w * (gaussianPDF 0 (v * r / (v + r)) h * f (w, h))) (k * w)]
        refine lintegral_congr fun x => ?_
        rw [← mul_assoc, ← mul_assoc, gaussianPDF, gaussianPDF, gaussianPDF, gaussianPDF,
          ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), pdf_pair hv hr, hk]
    _ = ∫⁻ w, gaussianPDF 0 (v + r) w * ∫⁻ h, f (w, h) ∂gaussianReal 0 (v * r / (v + r)) :=
        lintegral_congr fun w => by rw [lintegral_dens 0 u (g := fun h => f (w, h)) (hf.comp measurable_prodMk_left)]
    _ = _ := (lintegral_dens 0 vr hf.lintegral_prod_right').symm

theorem joint_blur {J : Test ℝ} {s σi σ0 : ℝ} (hJ : J.shows = blur s) (hs : s ≠ 0) (hi : σi ≠ 0)
    (h0 : σ0 ^ 2 = σi ^ 2 * s ^ 2 / (σi ^ 2 + s ^ 2)) :
    (J.shown σi 0).map (fun p => (p.2, p.1 - σi ^ 2 / (σi ^ 2 + s ^ 2) * p.2)) = (views J σi).prod (normal 0 σ0) := by
  have nz : ∀ {x : ℝ}, x ≠ 0 → var x ≠ 0 := fun {x} hx h => pow_ne_zero 2 hx (congrArg NNReal.toReal h)
  have e1 : views J σi = gaussianReal 0 (var σi + var s) := by
    rw [views, view_blur hJ, normal]; congr 1; ext
    simp only [NNReal.coe_mk, NNReal.coe_add]; exact sq_sqrt (by positivity)
  have e2 : normal 0 σ0 = gaussianReal 0 (var σi * var s / (var σi + var s)) := by
    rw [normal]; congr 1; ext; simpa using h0
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have mf : Measurable fun p : ℝ × ℝ => f (p.2, p.1 - σi ^ 2 / (σi ^ 2 + s ^ 2) * p.2) := hf.comp (by fun_prop)
  rw [lintegral_map hf (by fun_prop), lintegral_blur hJ _ _ mf, e1, e2, lintegral_prod _ hf.aemeasurable]
  exact lintegral_pair (nz hi) (nz hs) hf rfl

theorem hides_of_joint {V : Type} [MeasurableSpace V] {J : Test V} {σi σ0 : ℝ} {m : V → ℝ} (hm : Measurable m)
    (j : (J.shown σi 0).map (fun p => (p.2, p.1 - m p.2)) = (views J σi).prod (normal 0 σ0)) : J.Hides σi σ0 := by
  have law : (J.shown σi 0).map (fun p => p.1 - m p.2) = normal 0 σ0 := by
    have := congrArg (Measure.map Prod.snd) j
    rwa [Measure.map_map measurable_snd (by fun_prop), Measure.map_snd_prod, measure_univ, one_smul] at this
  refine ⟨m, hm, ?_, law⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable (Measurable.aemeasurable (by fun_prop)), law]
  exact j

theorem hides_blur {J : Test ℝ} {s σi σ0 : ℝ} (hJ : J.shows = blur s) (hs : s ≠ 0) (hi : σi ≠ 0)
    (h0 : σ0 ^ 2 = σi ^ 2 * s ^ 2 / (σi ^ 2 + s ^ 2)) : J.Hides σi σ0 :=
  hides_of_joint (m := fun w => σi ^ 2 / (σi ^ 2 + s ^ 2) * w) (by fun_prop) (joint_blur hJ hs hi h0)

/-- A dither of twice the hidden variance, seen under equal noise. -/
theorem half {σ0 : ℝ} (h : 0 < σ0) (σx t : ℝ) : ∃ J : Test ℝ, J.Hides (√2 * σ0) σ0 ∧
    ∀ a, J.struck (√2 * σ0) σx a = tail (t - a / (2 * σ0)) := by
  have e : (√2 * σ0) ^ 2 = 2 * σ0 ^ 2 := by rw [mul_pow, sq_sqrt (by norm_num)]
  have n : √2 * σ0 ≠ 0 := by positivity
  refine ⟨over (√2 * σ0) (2 * σ0 * t) Prod.fst measurable_fst, hides_blur rfl n n (by rw [e]; field_simp; ring), fun a => ?_⟩
  rw [struck_view _ _ _ _ _ (by positivity), e, show 2 * σ0 ^ 2 + 2 * σ0 ^ 2 = (2 * σ0) ^ 2 by ring, sqrt_sq (by positivity)]
  congr 1; field_simp

/-- A judge that sees the dither. -/
theorem whole {σi : ℝ} (h : 0 < σi) (σx t : ℝ) : ∃ J : Test ℝ, ∀ a, J.struck σi σx a = tail (t - a / σi) := by
  refine ⟨over 0 (σi * t) Prod.fst measurable_fst, fun a => ?_⟩
  rw [struck_view _ _ _ _ _ (by positivity), show σi ^ 2 + (0 : ℝ) ^ 2 = σi ^ 2 by ring, sqrt_sq h.le]
  congr 1; field_simp

/-- For each blurred view the best test on view and response meets the distance `gap`. -/
theorem best {s σi σ0 : ℝ} (σx a t : ℝ) (hs : s ≠ 0) (hi : σi ≠ 0) (h0 : σ0 ^ 2 = σi ^ 2 * s ^ 2 / (σi ^ 2 + s ^ 2))
    (hg : 0 < gap σi σ0 σx a) : ∃ J : Test ℝ, J.Hides σi σ0 ∧ J.struck σi σx 0 = tail t ∧
      J.struck σi σx a = tail (t - gap σi σ0 σx a) := by
  set k := σi ^ 2 / (σi ^ 2 + s ^ 2)
  set b := a / σi ^ 2 with hb
  set c := b * σ0 ^ 2 / (σ0 ^ 2 + σx ^ 2) with hc
  have p0 : 0 < σ0 ^ 2 := by rw [h0]; positivity
  let J := over s (gap σi σ0 σx a * t) (fun p => b * (k * p.1) + c * (p.2 - k * p.1)) (by fun_prop)
  have hm : Measurable fun w : ℝ => k * w := by fun_prop
  have j := joint_blur (J := J) rfl hs hi h0
  have le := (mean_law hm j).1
  have law := hidden_law hm j σx b c
  have z := struck_hidden hm j σx 0 0 (by ring)
  have y := struck_hidden hm j σx b c (by rw [hc]; field_simp)
  have p : 0 ≤ σi ^ 2 - σ0 ^ 2 := sub_nonneg.2 le
  refine ⟨J, hides_blur rfl hs hi h0, ?_, ?_⟩
  · simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_div, sub_zero, exp_zero, one_mul] at z
    rw [z, ← over_null (by fun_prop) law hg t]
    simp only [J, over, add_sub_cancel_left]; rfl
  · rw [show b * σi ^ 2 = a from div_mul_cancel₀ _ (pow_ne_zero 2 hi)] at y
    have o := over_shift (by fun_prop) law hg t
    rw [sq_sqrt (by positivity)] at o
    refine y.trans (Eq.trans ?_ o)
    simp only [J, over, add_sub_cancel_left]; rfl

end Graupel.Masked.Judge
