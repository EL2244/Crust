import LowerBounds.Reject.Masked.Proof.PartSum
/-! # A part has mean zero along its own direction

Integration by parts against the normal density, first on the line and then along a vector. -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real Set
open LowerBounds.Reject.Gauss (phi phi_pos phi_eq hasDerivAt_phi)
open scoped ENNReal NNReal InnerProductSpace

namespace PartMean
open PartSum
variable {α : Type} [Fintype α]

theorem integrable_id (v : ℝ≥0) : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
  memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)

theorem integrable_inner (e : Euc α) : Integrable (fun y => ⟪e, y⟫_ℝ) (normal α) := by
  have h := integrable_id (‖e‖ ^ 2).toNNReal
  rw [← map_inner e] at h
  exact (integrable_map_measure h.1 (by fun_prop)).1 h

/-- Integration by parts on the line, for a bounded function with a bounded slope. -/
theorem parts_line {f f' : ℝ → ℝ} {C : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (hm : Measurable f') (hb : ∀ x, |f x| ≤ C)
    (hb' : ∀ x, |f' x| ≤ C) : ∫ x, x * f x - f' x ∂gaussianReal 0 1 = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have i0 : Integrable phi := integrable_gaussianPDFReal 0 1
  have i1 : Integrable fun x => x * phi x := by
    refine ((integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (√(2 * π))⁻¹).congr
      (ae_of_all _ fun x => ?_)
    simp only [phi_eq]
    rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]; ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => -(f x * phi x)) (fun x => ?_) ?_ ?_
  · exact HasDerivAt.congr_deriv ((hd x).mul (hasDerivAt_phi x)).neg (by simp only [smul_eq_mul, phi]; ring)
  · refine ((i1.bdd_mul hc.aestronglyMeasurable (ae_of_all _ hb)).sub
      (i0.bdd_mul hm.aestronglyMeasurable (ae_of_all _ hb'))).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, smul_eq_mul, phi]; ring
  · exact (i0.bdd_mul hc.aestronglyMeasurable (ae_of_all _ hb)).neg

/-- The same along a unit vector `v`. -/
theorem parts_unit {f f' : ℝ → ℝ} {C : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (hm : Measurable f') (hb : ∀ x, |f x| ≤ C)
    (hb' : ∀ x, |f' x| ≤ C) (e : Euc α) {v : Euc α} (hv : ‖v‖ = 1) :
    ∫ y, ⟪e, y⟫_ℝ * f ⟪v, y⟫_ℝ - ⟪e, v⟫_ℝ * f' ⟪v, y⟫_ℝ ∂normal α = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have ho : ⟪e - ⟪e, v⟫_ℝ • v, v⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; ring
  have hp := map_inner_pair ho
  rw [hv, one_pow, Real.toNNReal_one] at hp
  have i0 : Integrable f (gaussianReal 0 1) := Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ hb)
  have i1 : Integrable (fun x => x * f x - f' x) (gaussianReal 0 1) :=
    ((integrable_id 1).mul_bdd hc.aestronglyMeasurable (ae_of_all _ hb)).sub
      (Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hb'))
  have hG : Measurable fun p : ℝ × ℝ => p.1 * f p.2 + ⟪e, v⟫_ℝ * (p.2 * f p.2 - f' p.2) := by
    have := hc.measurable
    fun_prop
  have e1 := integral_map (μ := normal α) (φ := fun y => (⟪e - ⟪e, v⟫_ℝ • v, y⟫_ℝ, ⟪v, y⟫_ℝ)) (by fun_prop)
    hG.aestronglyMeasurable
  rw [hp, integral_add ((integrable_id _).mul_prod i0) ((i1.comp_snd _).const_mul _),
    integral_prod_mul (fun x : ℝ => x) f, integral_id_gaussianReal, integral_const_mul,
    integral_fun_snd (fun x => x * f x - f' x), parts_line hd hm hb hb'] at e1
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) (e1.symm.trans (by simp))
  simp only [inner_sub_left, real_inner_smul_left]; ring

/-- The same along any vector `w`. -/
theorem parts {f f' : ℝ → ℝ} {C : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (hm : Measurable f') (hb : ∀ x, |f x| ≤ C)
    (hb' : ∀ x, |f' x| ≤ C) (e w : Euc α) :
    ∫ y, ⟪e, y⟫_ℝ * f ⟪w, y⟫_ℝ - ⟪e, w⟫_ℝ * f' ⟪w, y⟫_ℝ ∂normal α = 0 := by
  rcases eq_or_ne w 0 with rfl | hw
  · have h := integral_map (μ := normal α) (φ := fun y => ⟪e, y⟫_ℝ) (f := fun x : ℝ => x) (by fun_prop) (by fun_prop)
    rw [map_inner, integral_id_gaussianReal] at h
    simp [integral_mul_const, ← h]
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  have h := parts_unit (f := fun x => f (‖w‖ * x)) (f' := fun x => f' (‖w‖ * x) * ‖w‖) (C := C * (1 + ‖w‖))
    (fun x => HasDerivAt.congr_deriv ((hd (‖w‖ * x)).comp x ((hasDerivAt_id x).const_mul ‖w‖)) (by rw [mul_one]))
    (by fun_prop)
    (fun x => (hb _).trans (by nlinarith)) (fun x => by rw [abs_mul, abs_of_pos hn]; nlinarith [hb' (‖w‖ * x)])
    e (v := ‖w‖⁻¹ • w) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h
  simp only [real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hn.ne']
  field_simp

theorem hasDerivAt_pdf {v : ℝ} (hv : 0 < v) (m x : ℝ) : HasDerivAt (fun x => gaussianPDFReal 0 v.toNNReal (m + x))
    (-((m + x) / v * gaussianPDFReal 0 v.toNNReal (m + x))) x := by
  simp only [pdf_eq hv]
  have h := ((hasDerivAt_phi _).comp x (((hasDerivAt_id x).const_add m).div_const √v)).div_const √v
  refine HasDerivAt.congr_deriv h ?_
  have hs : 0 < √v := sqrt_pos.2 hv
  have q := sq_sqrt hv.le
  simp only [id]
  generalize √v = s at hs q ⊢
  rw [← q]; field_simp

theorem form_mix (U : Submodule ℝ (Euc α)) (d g y : Euc α) :
    ⟪d, mix U g y⟫_ℝ = ⟪d, g - U.starProjection g⟫_ℝ + ⟪U.starProjection d, y⟫_ℝ := by
  rw [mix, inner_add_right, U.inner_starProjection_left_eq_right]

end PartMean
open PartSum PartMean

theorem partMean_holds : PartMean := by
  intro α _ K θ θ' U d d' e g h h' h1 he hd'
  have hP : U.starProjection e = e := U.starProjection_eq_self_iff.2 he
  have e0 : ∀ y, ⟪e, mix U g y⟫_ℝ = ⟪e, y⟫_ℝ := fun y => by
    rw [form_mix, hP, real_inner_comm, U.starProjection_inner_eq_zero g e he, zero_add]
  have hmix : Measurable fun y => mix U g y := (measurable_mix U).comp measurable_prodMk_left
  have hi : Integrable (Function.uncurry fun (y : Euc α) (u : ℝ) =>
      ker K θ θ' ⟪e, mix U g y⟫_ℝ ⟪e, d⟫_ℝ ⟪d, mix U g y⟫_ℝ ⟪d', mix U g y⟫_ℝ u)
      ((normal α).prod (volume.restrict (Ioc 0 1))) := by
    refine Integrable.mono' (g := fun p => (|⟪e, p.1⟫_ℝ| + |⟪e, d⟫_ℝ|) * (1 / (1 - (θ + θ')) / tail K))
      (((((integrable_inner e).abs.add (integrable_const _))).mul_const _).comp_fst _)
      (measurable_ker K θ θ' (by fun_prop) measurable_const (by fun_prop) (by fun_prop) measurable_snd).aestronglyMeasurable ?_
    have : ∀ᵐ p ∂(normal α).prod (volume.restrict (Ioc (0 : ℝ) 1)), p.2 ∈ Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    refine this.mono fun p hp => ?_
    rw [← e0 p.1]
    exact abs_ker_le h h' h1 (Ioc_subset_Icc_self hp) K _ _ _ _
  simp only [part_eq]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0) fun u hu => ?_).trans (by simp)
  obtain ⟨r1, r2⟩ := room h h' (Ioc_subset_Icc_self hu)
  have hv := (sub_pos.2 h1).trans_le r1
  set m := u * ⟪d, g - U.starProjection g⟫_ℝ + ⟪d', g - U.starProjection g⟫_ℝ - K with hm
  have key := parts (hasDerivAt_pdf hv m) (C := 1 / (1 - (θ + θ'))) (by simp only [gaussianPDFReal]; fun_prop)
    (fun x => by rw [abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]; exact (pdf_le (sub_pos.2 h1) r1 r2 _).1)
    (fun x => by rw [abs_neg]; exact (pdf_le (sub_pos.2 h1) r1 r2 _).2) e
    (u • U.starProjection d + U.starProjection d')
  have ew : ⟪e, u • U.starProjection d + U.starProjection d'⟫_ℝ = u * ⟪e, d⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, ← U.inner_starProjection_left_eq_right,
      ← U.inner_starProjection_left_eq_right, hP, hd', add_zero]
  have em : ∀ y, u * ⟪d, mix U g y⟫_ℝ + ⟪d', mix U g y⟫_ℝ - K =
      m + ⟪u • U.starProjection d + U.starProjection d', y⟫_ℝ := fun y => by
    rw [form_mix, form_mix, inner_add_left, real_inner_smul_left, hm]; ring
  simp only [ker, em, e0]
  rw [integral_div, div_eq_zero_iff]
  refine Or.inl (Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) key)
  simp only [ew]; ring

end LowerBounds.Reject.Masked
