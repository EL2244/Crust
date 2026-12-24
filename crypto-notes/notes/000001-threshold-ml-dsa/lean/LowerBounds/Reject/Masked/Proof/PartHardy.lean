import LowerBounds.Reject.Masked.Proof.PartBoth
import LowerBounds.Reject.Masked.Proof.PartSmooth
/-! # A function against its Gaussian divergence -/
noncomputable section
namespace LowerBounds.Reject.Masked.PartNorm
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal InnerProductSpace

theorem integrable_vol {θ : ℝ} (hθ : 0 < θ) {f : ℝ → ℝ} (hf : Integrable f (gauss θ)) :
    Integrable fun x => f x * pdf θ x := by
  rw [gauss, gaussianReal_of_var_ne_zero _ (by simpa using hθ),
    integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hf
  simpa [pdf] using hf

theorem integral_vol {θ : ℝ} (hθ : 0 < θ) (f : ℝ → ℝ) : ∫ x, f x ∂gauss θ = ∫ x, f x * pdf θ x := by
  rw [gauss, integral_gaussianReal_eq_integral_smul (by simpa using hθ)]
  simp only [smul_eq_mul, pdf, mul_comm]

/-- Integration by parts against a normal distribution. -/
theorem parts {θ : ℝ} (hθ : 0 < θ) {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (h0 : Integrable f (gauss θ))
    (h1 : Integrable f' (gauss θ)) (h2 : Integrable (fun t => t * f t) (gauss θ)) :
    ∫ t, t * f t ∂gauss θ = θ * ∫ t, f' t ∂gauss θ := by
  have e : ∀ t, f t * (-(t / θ) * pdf θ t) = -θ⁻¹ * (t * f t * pdf θ t) := fun t => by ring
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (u' := f') (v := pdf θ)
    (v' := fun t => -(t / θ) * pdf θ t) (fun t _ => hd t) (fun t _ => hasDerivAt_pdf hθ t)
    (((integrable_vol hθ h2).const_mul (-θ⁻¹)).congr (ae_of_all _ fun t => (e t).symm))
    (integrable_vol hθ h1) (integrable_vol hθ h0)
  simp_rw [e] at this
  rw [integral_const_mul] at this
  rw [integral_vol hθ, integral_vol hθ, ← neg_inj, ← mul_neg, ← this]
  field_simp

theorem hardy {θ C : ℝ} (hθ : 0 < θ) {h h' : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (h' t) t) (m : Measurable h) (m' : Measurable h')
    (b : ∀ t, |h t| ≤ C) (b' : ∀ t, |h' t| ≤ C) :
    θ * ∫ t, h t ^ 2 ∂gauss θ ≤ ∫ t, (t * h t - θ * h' t) ^ 2 ∂gauss θ := by
  have i1 : Integrable (fun t : ℝ => t) (gauss θ) := IsGaussian.integrable_id
  have i2 : Integrable (fun t : ℝ => t ^ 2) (gauss θ) := (memLp_id_gaussianReal 2).integrable_sq
  have bd : ∀ {f g : ℝ → ℝ}, (∀ t, |f t| ≤ C) → (∀ t, |g t| ≤ C) → ∀ t, |f t * g t| ≤ C * C := fun hf hg t => by
    rw [abs_mul]; exact mul_le_mul (hf t) (hg t) (abs_nonneg _) ((abs_nonneg _).trans (hf t))
  have j0 : Integrable (fun t => h t * h t) (gauss θ) := integrable_of_le _ (m.mul m) (bd b b)
  have j0' : Integrable (fun t => h' t * h' t) (gauss θ) := integrable_of_le _ (m'.mul m') (bd b' b')
  have j1 : Integrable (fun t => t * (h t * h t)) (gauss θ) :=
    i1.mul_bdd (m.mul m).aestronglyMeasurable (ae_of_all _ (bd b b))
  have j1' : Integrable (fun t => t * (h t * h' t)) (gauss θ) :=
    i1.mul_bdd (m.mul m').aestronglyMeasurable (ae_of_all _ (bd b b'))
  have j2 : Integrable (fun t => t ^ 2 * (h t * h t)) (gauss θ) :=
    i2.mul_bdd (m.mul m).aestronglyMeasurable (ae_of_all _ (bd b b))
  have key := parts hθ (f := fun t => t * (h t * h t)) (f' := fun t => h t * h t + 2 * (t * (h t * h' t)))
    (fun t => ((hasDerivAt_id' t).mul ((hd t).mul (hd t))).congr_deriv (by simp only [Pi.mul_apply]; ring)) j1
    (j0.add (j1'.const_mul 2)) (j2.congr (ae_of_all _ fun t => by ring))
  have e : ∀ t, (t * h t - θ * h' t) ^ 2 =
      t * (t * (h t * h t)) - 2 * θ * (t * (h t * h' t)) + θ ^ 2 * (h' t * h' t) := fun t => by ring
  have j3 : Integrable (fun t => t * (t * (h t * h t))) (gauss θ) := j2.congr (ae_of_all _ fun t => by ring)
  simp_rw [e, sq (h _)]
  rw [integral_add (j3.sub' (j1'.const_mul _)) (j0'.const_mul _), integral_sub j3 (j1'.const_mul _), key,
    integral_add j0 (j1'.const_mul 2), integral_const_mul, integral_const_mul, integral_const_mul]
  have : 0 ≤ ∫ t, h' t * h' t ∂gauss θ := integral_nonneg fun t => mul_self_nonneg _
  nlinarith [sq_nonneg θ]

/-- The density that a part integrates. -/
def ker (K θ θ' t' t u : ℝ) : ℝ := pdf (1 - θ' - u ^ 2 * θ) (u * t + t' - K) / tail K

/-- Its derivative in `t`. -/
def ker' (K θ θ' t' t u : ℝ) : ℝ :=
  -(u * (u * t + t' - K) / (1 - θ' - u ^ 2 * θ)) * pdf (1 - θ' - u ^ 2 * θ) (u * t + t' - K) / tail K

/-- The function whose divergence is the difference of two averaged weights. -/
def root (K θ θ' t' t : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, ker K θ θ' t' t u

/-- Its derivative in `t`. -/
def root' (K θ θ' t' t : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, ker' K θ θ' t' t u

/-- A bound on both integrands. -/
def top (K θ θ' : ℝ) : ℝ := 1 / (1 - θ - θ') * (√(2 * π * (1 - θ - θ')))⁻¹ / tail K

variable {θ θ' : ℝ} (K : ℝ)

theorem measurable_ker : Measurable fun p : (ℝ × ℝ) × ℝ => ker K θ θ' p.1.1 p.1.2 p.2 := by
  unfold ker
  refine (measurable_pdf.comp (Measurable.prodMk ?_ ?_)).div_const _ <;> fun_prop

theorem measurable_ker' : Measurable fun p : (ℝ × ℝ) × ℝ => ker' K θ θ' p.1.1 p.1.2 p.2 := by
  unfold ker'
  refine (Measurable.mul (by fun_prop) (measurable_pdf.comp (Measurable.prodMk ?_ ?_))).div_const _ <;> fun_prop

theorem abs_ker_le (h0 : 0 ≤ θ) (h0' : 0 ≤ θ') (h1 : θ + θ' < 1) (t' t : ℝ) {u : ℝ} (hu : u ∈ Set.uIoc (0 : ℝ) 1) :
    |ker K θ θ' t' t u| ≤ top K θ θ' ∧ |ker' K θ θ' t' t u| ≤ top K θ θ' := by
  obtain ⟨a1, a2⟩ := var_mem h0 h0' hu
  have hv : 0 < 1 - θ - θ' := by linarith
  have ht : 0 ≤ tail K := measureReal_nonneg
  rw [Set.uIoc_of_le zero_le_one] at hu
  unfold ker ker' top
  set m := u * t + t' - K
  set v := 1 - θ' - u ^ 2 * θ
  have hv' : 0 < v := hv.trans_le a1
  rw [abs_div, abs_div, abs_of_nonneg ht]
  refine ⟨div_le_div_of_nonneg_right ?_ ht, div_le_div_of_nonneg_right ?_ ht⟩
  · rw [abs_of_nonneg (pdf_nonneg _ _)]
    exact (pdf_le hv a1 m).trans (le_mul_of_one_le_left (by positivity) ((one_le_div hv).2 (by linarith)))
  · have : |-(u * m / v) * pdf v m| = u / v * (|m| * pdf v m) := by
      rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos hu.1, abs_of_pos hv', abs_of_nonneg (pdf_nonneg _ _)]; ring
    rw [this]
    exact mul_le_mul (div_le_div₀ zero_le_one hu.2 hv a1) (abs_mul_pdf_le hv a1 a2 m)
      (mul_nonneg (abs_nonneg _) (pdf_nonneg _ _)) (by positivity)

theorem unit_integrable {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ u ∈ Set.uIoc (0 : ℝ) 1, |f u| ≤ C) :
    IntervalIntegrable f volume 0 1 :=
  (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_uIoc).mono hb)

theorem measurable_unit {f : (ℝ × ℝ) × ℝ → ℝ} (hf : Measurable f) : Measurable fun p => ∫ u in (0 : ℝ)..1, f (p, u) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_root : Measurable fun p : ℝ × ℝ => root K θ θ' p.1 p.2 := measurable_unit (measurable_ker K)

theorem measurable_root' : Measurable fun p : ℝ × ℝ => root' K θ θ' p.1 p.2 := measurable_unit (measurable_ker' K)

theorem abs_root_le (h0 : 0 ≤ θ) (h0' : 0 ≤ θ') (h1 : θ + θ' < 1) (t' t : ℝ) :
    |root K θ θ' t' t| ≤ top K θ θ' ∧ |root' K θ θ' t' t| ≤ top K θ θ' :=
  ⟨by simpa [root] using intervalIntegral.norm_integral_le_of_norm_le_const (f := ker K θ θ' t' t)
        fun u hu => (abs_ker_le K h0 h0' h1 t' t hu).1,
    by simpa [root'] using intervalIntegral.norm_integral_le_of_norm_le_const (f := ker' K θ θ' t' t)
        fun u hu => (abs_ker_le K h0 h0' h1 t' t hu).2⟩

theorem measurable_section (t' t : ℝ) : Measurable (ker K θ θ' t' t) ∧ Measurable (ker' K θ θ' t' t) := by
  have h : Measurable fun u : ℝ => ((t', t), u) := measurable_prodMk_left
  have h1 := (measurable_ker K (θ := θ) (θ' := θ')).comp h
  have h2 := (measurable_ker' K (θ := θ) (θ' := θ')).comp h
  exact ⟨h1, h2⟩

theorem integrable_ker (h0 : 0 ≤ θ) (h0' : 0 ≤ θ') (h1 : θ + θ' < 1) (t' t : ℝ) :
    IntervalIntegrable (ker K θ θ' t' t) volume 0 1 ∧ IntervalIntegrable (ker' K θ θ' t' t) volume 0 1 :=
  ⟨unit_integrable (measurable_section K t' t).1 fun _ hu => (abs_ker_le K h0 h0' h1 t' t hu).1,
    unit_integrable (measurable_section K t' t).2 fun _ hu => (abs_ker_le K h0 h0' h1 t' t hu).2⟩

theorem hasDerivAt_root (h0 : 0 ≤ θ) (h0' : 0 ≤ θ') (h1 : θ + θ' < 1) (t' t : ℝ) :
    HasDerivAt (root K θ θ' t') (root' K θ θ' t' t) t := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) (bound := fun _ => top K θ θ')
    (F := ker K θ θ' t') (F' := ker' K θ θ' t') Filter.univ_mem
    (.of_forall fun x => (measurable_section K t' x).1.aestronglyMeasurable) (integrable_ker K h0 h0' h1 t' t).1
    (measurable_section K t' t).2.aestronglyMeasurable
    (ae_of_all _ fun u hu x _ => (abs_ker_le K h0 h0' h1 t' x hu).2) intervalIntegrable_const
    (ae_of_all _ fun u hu x _ => ?_)).2
  have hv : 0 < 1 - θ' - u ^ 2 * θ := by linarith [(var_mem h0 h0' hu).1]
  have hl : HasDerivAt (fun x => u * x + t' - K) u x := by
    simpa using (((hasDerivAt_id' x).const_mul u).add_const t').sub_const K
  exact (((hasDerivAt_pdf hv _).comp x hl).div_const (tail K)).congr_deriv (by unfold ker'; ring)

theorem part_eq {α : Type} [Fintype α] (h0 : 0 ≤ θ) (h0' : 0 ≤ θ') (h1 : θ + θ' < 1) (d d' e g : Euc α) :
    part K θ θ' d d' e g =
      ⟪e, g⟫_ℝ * root K θ θ' ⟪d', g⟫_ℝ ⟪d, g⟫_ℝ - ⟪e, d⟫_ℝ * root' K θ θ' ⟪d', g⟫_ℝ ⟪d, g⟫_ℝ := by
  obtain ⟨i1, i2⟩ := integrable_ker K h0 h0' h1 ⟪d', g⟫_ℝ ⟪d, g⟫_ℝ
  rw [root, root', ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _), part]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [ker, ker', pdf]
  ring

end LowerBounds.Reject.Masked.PartNorm
