import LowerBounds.Leak.Proof.ReuseGauss.Forms
/-! The densities of Gaussian vectors against Lebesgue measure, and the marginals of the two nonces. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace LowerBounds.Leak.Gauss
open Matrix MeasureTheory ProbabilityTheory Real WithLp
open scoped ENNReal MatrixOrder RealInnerProductSpace

theorem map_withDensity {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) {e : α → β}
    (he : Measurable e) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity fun x => g (e x)).map e = (μ.map e).withDensity g := by
  ext s hs
  rw [Measure.map_apply he hs, withDensity_apply _ (he hs), withDensity_apply _ hs, setLIntegral_map hs hg he]

/-- A shift moves a density against an invariant measure. -/
theorem map_shift {α : Type} [AddCommGroup α] [MeasurableSpace α] [MeasurableAdd α] (μ : Measure α)
    [μ.IsAddRightInvariant] {f : α → ℝ≥0∞} (hf : Measurable f) (m : α) :
    (μ.withDensity f).map (fun x => x + m) = μ.withDensity fun y => f (y - m) := by
  have hg : Measurable fun y => f (y - m) := by
    simp only [sub_eq_add_neg]
    exact hf.comp (measurable_add_const (-m))
  have h := map_withDensity μ (measurable_add_const m) hg
  simp only [add_sub_cancel_right, map_add_right_eq_self] at h
  exact h

section One
variable {μ : Type} [Fintype μ]

/-- Independent standard Gaussian coordinates. -/
def normal (μ : Type) [Fintype μ] : Measure (μ → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (normal μ) := by unfold normal; infer_instance

theorem rho_pos (x : μ → ℝ) : 0 < rho x := exp_pos _

theorem measurable_rho : Measurable (rho (ι := μ)) :=
  measurable_exp.comp ((measurable_dot measurable_id measurable_id).neg.div_const 2)

theorem normal_eq : ∃ c : ℝ, 0 < c ∧ normal μ = volume.withDensity fun x => ENNReal.ofReal (c * rho x) := by
  refine ⟨(√(2 * π))⁻¹ ^ Fintype.card μ, by positivity, ?_⟩
  have hp (x : μ → ℝ) : (√(2 * π))⁻¹ ^ Fintype.card μ * rho x = ∏ i, gaussianPDFReal 0 1 (x i) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, ← exp_sum, rho, dotProduct]
    congr 2
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
    exact congrArg (· / 2) (Finset.sum_congr rfl fun i _ => by ring)
  simp only [hp]
  refine Measure.pi_eq fun s hs => ?_
  have hi (i : μ) : Integrable ((s i).indicator (gaussianPDFReal 0 1)) volume :=
    (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hn (i : μ) (t : ℝ) : 0 ≤ (s i).indicator (gaussianPDFReal 0 1) t :=
    Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _
  have he : (fun x : μ → ℝ => (Set.univ.pi s).indicator (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) x) =
      fun x => ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact congrArg _ (Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i trivial) _).symm)
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [Set.mem_pi] using hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _), ENNReal.ofReal_zero]
  have hI : Integrable (fun x : μ → ℝ => ∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) volume :=
    Integrable.fintype_prod hi
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs), he,
    ← ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hn i _),
    integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hn i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply_eq_integral _ one_ne_zero, integral_indicator (hs i)]

variable [DecidableEq μ]

theorem map_mulVec {A : Matrix μ μ ℝ} (hA : A.det ≠ 0) {f : (μ → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (volume.withDensity f).map (fun x => A *ᵥ x) =
      volume.withDensity fun y => ENNReal.ofReal |A.det⁻¹| * f (A⁻¹ *ᵥ y) := by
  have hg : Measurable fun y => f (A⁻¹ *ᵥ y) := hf.comp (measurable_mulVec _)
  have h := map_withDensity volume (measurable_mulVec A) hg
  simp only [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), one_mulVec] at h
  have h2 : Measure.map (fun x : μ → ℝ => A *ᵥ x) volume = ENNReal.ofReal |A.det⁻¹| • volume :=
    map_matrix_volume_pi_eq_smul_volume_pi hA
  rw [h, h2, withDensity_smul_measure, ← withDensity_smul _ hg]
  rfl

/-- The Gaussian weight for the covariance `S`. -/
def dens (S : Matrix μ μ ℝ) (y : μ → ℝ) : ℝ := exp (-(y ⬝ᵥ S⁻¹ *ᵥ y) / 2)

theorem measurable_dens (S : Matrix μ μ ℝ) : Measurable (dens S) :=
  measurable_exp.comp ((measurable_dot measurable_id (measurable_mulVec _)).neg.div_const 2)

/-- A Gaussian vector of positive definite covariance has the usual density. -/
theorem multivariate_eq {S : Matrix μ μ ℝ} (hS : S.PosDef) : ∃ c : ℝ, 0 < c ∧ ∀ m : μ → ℝ,
    (multivariateGaussian (toLp 2 m) S).map ofLp = volume.withDensity fun y => ENNReal.ofReal (c * dens S (y - m)) := by
  obtain ⟨c, hc, hn⟩ := normal_eq (μ := μ)
  obtain ⟨A, hA, hAA, hT⟩ : ∃ A, A = CFC.sqrt S ∧ A * A = S ∧ Aᵀ = A := by
    refine ⟨_, rfl, CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg, ?_⟩
    have h := (CFC.sqrt_nonneg S).posSemidef.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hd : A.det ≠ 0 := fun h => by
    have := hS.det_pos
    rw [← hAA, det_mul, h, mul_zero] at this
    exact lt_irrefl _ this
  refine ⟨|A.det⁻¹| * c, mul_pos (abs_pos.2 (inv_ne_zero hd)) hc, fun m => ?_⟩
  have h1 : (multivariateGaussian (toLp 2 m) S).map ofLp = ((normal μ).map fun x => A *ᵥ x).map fun x => x + m := by
    rw [multivariateGaussian, ← map_pi_eq_stdGaussian, ← hA, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (measurable_add_const m) (measurable_mulVec A)]
    refine congrArg (Measure.map · _) (funext fun x => ?_)
    simp [add_comm]
  have hf : Measurable fun x : μ → ℝ => ENNReal.ofReal (c * rho x) := (measurable_rho.const_mul c).ennreal_ofReal
  have hg : Measurable fun y : μ → ℝ => ENNReal.ofReal |A.det⁻¹| * ENNReal.ofReal (c * rho (A⁻¹ *ᵥ y)) :=
    (hf.comp (measurable_mulVec _)).const_mul _
  rw [h1, hn, map_mulVec hd hf, map_shift _ hg]
  refine congrArg _ (funext fun y => ?_)
  have hq : (A⁻¹ *ᵥ (y - m)) ⬝ᵥ (A⁻¹ *ᵥ (y - m)) = (y - m) ⬝ᵥ S⁻¹ *ᵥ (y - m) := by
    rw [dot_symm (M := A⁻¹) (by rw [transpose_nonsing_inv, hT]), mulVec_mulVec, ← Matrix.mul_inv_rev, hAA]
  simp only [rho, dens, hq]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]

end One

variable {ι : Type} [Fintype ι] [DecidableEq ι]

instance (K : Matrix ι ι ℝ) (m₁ m₂ : ι → ℝ) : IsProbabilityMeasure (gaussPair K m₁ m₂) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2 inferInstance

instance (K : Matrix ι ι ℝ) : IsProbabilityMeasure (nonces K) := by unfold nonces; infer_instance

/-- The density of a Gaussian pair. -/
theorem gaussPair_eq {K : Matrix ι ι ℝ} (hK : Contracts K) : ∃ c : ℝ, 0 < c ∧ ∀ m : (ι → ℝ) × (ι → ℝ),
    gaussPair K m.1 m.2 = volume.withDensity fun z => ENNReal.ofReal (c * dens (cov K) (join z - join m)) := by
  obtain ⟨c, hc, h⟩ := multivariate_eq hK.posDef
  refine ⟨c, hc, fun m => ?_⟩
  let e := MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ ι => ℝ
  have h1 : gaussPair K m.1 m.2 = ((multivariateGaussian (toLp 2 (join m)) (cov K)).map ofLp).map e := by
    rw [Measure.map_map e.measurable (by fun_prop)]
    rfl
  have hg : Measurable fun z : (ι → ℝ) × (ι → ℝ) => ENNReal.ofReal (c * dens (cov K) (join z - join m)) :=
    (((measurable_dens _).comp (measurable_join.sub_const _)).const_mul c).ennreal_ofReal
  have h2 := map_withDensity volume e.measurable hg
  have h3 (y : ι ⊕ ι → ℝ) : join (e y) = y := Sum.elim_comp_inl_inr y
  simp only [h3] at h2
  rw [h1, h, h2, (volume_measurePreserving_sumPiEquivProdPi fun _ : ι ⊕ ι => ℝ).map_eq]

/-- A block of coordinates on which the covariance is the identity is a standard Gaussian vector. -/
theorem map_block {S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hS : S.PosSemidef) (e : ι → ι ⊕ ι) (emb : (ι → ℝ) → ι ⊕ ι → ℝ)
    (h1 : ∀ t (y : ι ⊕ ι → ℝ), emb t ⬝ᵥ y = t ⬝ᵥ fun i => y (e i)) (h2 : ∀ t, emb t ⬝ᵥ S *ᵥ emb t = t ⬝ᵥ t) :
    (multivariateGaussian 0 S).map (fun y i => y (e i)) = normal ι := by
  have hm : Measurable fun y : EuclideanSpace ℝ (ι ⊕ ι) => (toLp 2 fun i => y (e i) : EuclideanSpace ℝ ι) := by
    fun_prop
  have h : (multivariateGaussian 0 S).map (fun y => (toLp 2 fun i => y (e i) : EuclideanSpace ℝ ι)) =
      stdGaussian (EuclideanSpace ℝ ι) := by
    have := (Measure.isProbabilityMeasure_map_iff (μ := multivariateGaussian 0 S) hm.aemeasurable).2 inferInstance
    apply Measure.ext_of_charFun
    ext t
    have h3 : charFun ((multivariateGaussian 0 S).map fun y => (toLp 2 fun i => y (e i) : EuclideanSpace ℝ ι)) t =
        charFun (multivariateGaussian 0 S) (toLp 2 (emb t.ofLp)) := by
      rw [charFun_apply, charFun_apply, integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      have h4 : ⟪(toLp 2 fun i => y (e i) : EuclideanSpace ℝ ι), t⟫ = ⟪y, toLp 2 (emb t.ofLp)⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simpa using (h1 t.ofLp y.ofLp).symm
      simp only [h4]
    rw [h3, charFun_multivariateGaussian hS, charFun_stdGaussian]
    have h5 : (‖t‖ : ℝ) ^ 2 = t.ofLp ⬝ᵥ t.ofLp := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => sq _
    rw [← Complex.ofReal_pow, h5, h2]
    simp [neg_div]
  have h6 : (fun y : EuclideanSpace ℝ (ι ⊕ ι) => fun i => y (e i)) =
      ofLp ∘ fun y => (toLp 2 fun i => y (e i) : EuclideanSpace ℝ ι) := rfl
  rw [h6, ← Measure.map_map (by fun_prop) hm, h, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

theorem nonces_eq (K : Matrix ι ι ℝ) :
    nonces K = (multivariateGaussian 0 (cov K)).map fun y => (fun i => y (.inl i), fun i => y (.inr i)) := by
  have h : (toLp 2 (Sum.elim 0 0) : EuclideanSpace ℝ (ι ⊕ ι)) = 0 := by
    ext i; cases i <;> rfl
  rw [nonces, gaussPair, h, cov]

theorem nonces_fst {K : Matrix ι ι ℝ} (hK : Contracts K) : (nonces K).fst = normal ι := by
  rw [nonces_eq, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
  refine map_block hK.posDef.posSemidef Sum.inl (fun t => join (t, 0)) (fun t y => ?_) fun t => by simp [cov_quad]
  simp [join, dotProduct]

theorem nonces_snd {K : Matrix ι ι ℝ} (hK : Contracts K) : (nonces K).snd = normal ι := by
  rw [nonces_eq, Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
  refine map_block hK.posDef.posSemidef Sum.inr (fun t => join (0, t)) (fun t y => ?_) fun t => by simp [cov_quad]
  simp [join, dotProduct]

end LowerBounds.Leak.Gauss
