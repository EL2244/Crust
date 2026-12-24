import LowerBounds.Reject.AnyLaw.Covariance.Proof.Defs
import LowerBounds.Reject.AnyLaw.Covariance.Proof.EventMeans
/-! # The chance that a standard normal vector lies in its own half-space -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

/-- The bound in any Euclidean space, for a vector `a` of length at least `k₂ h`. -/
theorem event_core {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {H : E →ₗ[ℝ] E} (hS : H.IsSymmetric) (h0 : ∀ x, 0 ≤ ⟪x, H x⟫) {h : ℝ} (hpos : 0 < h)
    (hh : ∀ x, ⟪x, H x⟫ ≤ h * ‖x‖ ^ 2) {a : E} {K k₁ k₂ ν : ℝ} (hK : 0 < K) (hk₁ : 0 < k₁) (hk₂ : K < k₂)
    (hν : depth K / (k₂ - K) ≤ ν) (ha : k₂ * h ≤ ‖a‖) {Λ : ℝ → ℝ}
    (hΛ : ∀ t, 0 ≤ t → ∫ x, exp (-(t * ⟪x, H x⟫)) ∂stdGaussian E ≤ Λ t) :
    (stdGaussian E).real {x | K * ‖a + H x‖ < -⟪a + H x, x⟫} ≤
      tail K * (min 1 (exp (depth K / (‖a‖ + k₁ * h) * h + (K * (depth K / (‖a‖ + k₁ * h)) * h) ^ 2 / 8) *
          Λ (depth K / (‖a‖ + k₁ * h))) +
        (tail k₁ + tail (k₂ - K) / tail K + exp ((K * ν) ^ 2 / 8) * √(1 + 2 * ν) * Λ (ν / h))) := by
  have hc : Continuous H := H.continuous_of_finiteDimensional
  have hδ := tail_pos K
  have hA : 0 < ‖a‖ := (mul_pos (hK.trans hk₂) hpos).trans_le ha
  have hν0 : 0 ≤ ν := (div_pos (depth_pos K) (sub_pos.2 hk₂)).le.trans hν
  set l := depth K / (‖a‖ + k₁ * h) with hl
  have hl0 : 0 ≤ l := (div_pos (depth_pos K) (by positivity)).le
  obtain ⟨e, he, hae⟩ : ∃ e : E, ‖e‖ = 1 ∧ a = -‖a‖ • e :=
    ⟨-‖a‖⁻¹ • a, by rw [norm_smul, norm_neg, norm_inv, norm_norm, inv_mul_cancel₀ hA.ne'],
      by rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ hA.ne', one_smul]⟩
  have ho : Continuous (off e) := (off e).continuous_of_finiteDimensional
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  set Q : E → ℝ := fun x => ⟪off e x, H (off e x)⟫ with hQ
  set η : E → ℝ := fun x => ⟪off e (H e), x⟫ with hη
  have cQ : Continuous Q := by fun_prop
  have cη : Continuous η := by fun_prop
  set T : Set (E × ℝ) := {p | Q p.1 + K * η p.1 < (p.2 - K) * (‖a‖ - ⟪e, H e⟫ * p.2 - 2 * η p.1)} with hT
  have mT : MeasurableSet T := (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have step1 : (stdGaussian E).real {x | K * ‖a + H x‖ < -⟪a + H x, x⟫} ≤
      ((stdGaussian E).prod (gaussianReal 0 1)).real T := by
    conv_lhs => rw [← map_split he]
    rw [map_measureReal_apply (by fun_prop) (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet]
    refine measureReal_mono fun p hp => ?_
    obtain ⟨x, t⟩ := p
    simp only [mem_preimage, mem_ofPred_eq, ← off_apply] at hp
    have e0 : ⟪e, off e x⟫ = 0 := by rw [off_apply, inner_sub_right, real_inner_smul_right, hee]; ring
    have e1 : ⟪a, off e x + t • e⟫ = -‖a‖ * t := by
      rw [show ⟪a, off e x + t • e⟫ = ⟪-‖a‖ • e, off e x + t • e⟫ by rw [← hae], real_inner_smul_left, inner_add_right, e0,
        real_inner_smul_right, hee]
      ring
    have e2 : ⟪-e, a + H (off e x + t • e)⟫ = ‖a‖ - ⟪e, H e⟫ * t - η x := by
      rw [inner_neg_left, inner_add_right, show ⟪e, a⟫ = ⟪e, -‖a‖ • e⟫ by rw [← hae], real_inner_smul_right, hee, map_add,
        map_smul, inner_add_right, real_inner_smul_right, ← hS e (off e x), ← off_symm e (H e) x]
      ring
    have e3 := real_inner_le_norm (-e) (a + H (off e x + t • e))
    rw [e2, norm_neg, he, one_mul] at e3
    rw [inner_add_left, e1, real_inner_comm, form_split hS] at hp
    have e4 := mul_le_mul_of_nonneg_left e3 hK.le
    show Q x + K * η x < (t - K) * (‖a‖ - ⟪e, H e⟫ * t - 2 * η x)
    simp only [hQ, hη] at e4 ⊢
    nlinarith
  have hn := norm_cross_le hS h0 hpos hh he
  have he' : ⟪e, H e⟫ ≤ h := by simpa [he] using hh e
  obtain ⟨i3, m3⟩ := mean_le hS h0 hpos hh he hl0 K
  obtain ⟨i4, m4⟩ := mean_le hS h0 hpos hh he (div_nonneg hν0 hpos.le) K
  have s1 : MeasurableSet {x | (k₂ - K) * (h / 2) ≤ η x} := (isClosed_le (by fun_prop) cη).measurableSet
  have s2 : MeasurableSet {x | k₁ * (h / 2) ≤ -η x} := (isClosed_le (by fun_prop) cη.neg).measurableSet
  have i1 : Integrable ({x | (k₂ - K) * (h / 2) ≤ η x}.indicator (1 : E → ℝ)) (stdGaussian E) :=
    (integrable_const 1).indicator s1
  have i2 : Integrable ({x | k₁ * (h / 2) ≤ -η x}.indicator (1 : E → ℝ)) (stdGaussian E) :=
    (integrable_const 1).indicator s2
  have i5 : Integrable (fun x => min 1 (exp (-(l * (Q x + K * η x))))) (stdGaussian E) := (integrable_const 1).inf i3
  have iT : Integrable (T.indicator (1 : E × ℝ → ℝ)) ((stdGaussian E).prod (gaussianReal 0 1)) :=
    (integrable_const 1).indicator mT
  have step2 : ((stdGaussian E).prod (gaussianReal 0 1)).real T ≤
      ∫ x, {x | (k₂ - K) * (h / 2) ≤ η x}.indicator 1 x + tail K * ({x | k₁ * (h / 2) ≤ -η x}.indicator 1 x +
        min 1 (exp (-(l * (Q x + K * η x)))) + exp (-(ν / h * (Q x + K * η x)))) ∂stdGaussian E := by
    rw [← integral_indicator_one mT, integral_prod _ iT]
    refine integral_mono iT.integral_prod_left (i1.add (((i2.add i5).add i4).const_mul _)) fun x => ?_
    have e1 : ∫ t, T.indicator (1 : E × ℝ → ℝ) (x, t) ∂gaussianReal 0 1 = (gaussianReal 0 1).real (Prod.mk x ⁻¹' T) := by
      rw [← integral_indicator_one (measurable_prodMk_left mT)]; rfl
    refine e1.trans_le ?_
    simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]
    convert section_le (η := η x) (Q := Q x) (k₁ := k₁) hpos hK hk₂ hν ha (h0 e) he' (h0 (off e x))
    rfl
  have i6 : Integrable (fun x => {x | k₁ * (h / 2) ≤ -η x}.indicator 1 x + min 1 (exp (-(l * (Q x + K * η x)))))
      (stdGaussian E) := i2.add i5
  have i7 : Integrable (fun x => exp (-(ν / h * (Q x + K * η x)))) (stdGaussian E) := i4
  have i8 : Integrable (fun x => {x | k₁ * (h / 2) ≤ -η x}.indicator 1 x + min 1 (exp (-(l * (Q x + K * η x)))) +
      exp (-(ν / h * (Q x + K * η x)))) (stdGaussian E) := i6.add i7
  rw [integral_add i1 (i8.const_mul _), integral_const_mul, integral_add i6 i7, integral_add i2 i5,
    integral_indicator_one s1, integral_indicator_one s2] at step2
  have b1 : (stdGaussian E).real {x | (k₂ - K) * (h / 2) ≤ η x} ≤ tail (k₂ - K) :=
    inner_tail hn (half_pos hpos) (sub_pos.2 hk₂)
  have b2 : (stdGaussian E).real {x | k₁ * (h / 2) ≤ -η x} ≤ tail k₁ := by
    have := inner_tail (m := -off e (H e)) (by rwa [norm_neg]) (half_pos hpos) hk₁
    simpa only [inner_neg_left] using this
  have p0 : ∀ s, 0 ≤ ∫ x, exp (-(s * ⟪x, H x⟫)) ∂stdGaussian E := fun s => integral_nonneg fun _ => (exp_pos _).le
  have b3 : ∫ x, min 1 (exp (-(l * (Q x + K * η x)))) ∂stdGaussian E ≤
      min 1 (exp (l * h + (K * l * h) ^ 2 / 8) * Λ l) := by
    refine le_min ((integral_mono i5 (integrable_const 1) fun x => min_le_left _ _).trans (by simp))
      ((integral_mono i5 i3 fun x => min_le_right _ _).trans (m3.trans ?_))
    refine mul_le_mul ?_ (hΛ l hl0) (p0 l) (exp_pos _).le
    rw [add_comm (l * h), exp_add]
    refine mul_le_mul_of_nonneg_left (sqrt_le_iff.2 ⟨(exp_pos _).le, ?_⟩) (exp_pos _).le
    rw [← exp_nat_mul]
    push_cast
    linarith [add_one_le_exp (2 * (l * h))]
  have b4 : ∫ x, exp (-(ν / h * (Q x + K * η x))) ∂stdGaussian E ≤ exp ((K * ν) ^ 2 / 8) * √(1 + 2 * ν) * Λ (ν / h) := by
    refine m4.trans ?_
    rw [mul_assoc K, div_mul_cancel₀ ν hpos.ne']
    exact mul_le_mul_of_nonneg_left (hΛ _ (div_nonneg hν0 hpos.le)) (by positivity)
  refine step1.trans (step2.trans ?_)
  have e5 : tail K * (tail (k₂ - K) / tail K) = tail (k₂ - K) := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add b2 b3) b4) hδ.le]

/-- A vector and one more coordinate, as a point of Euclidean space. -/
def join {κ : Type} (p : (κ → ℝ) × ℝ) : EuclideanSpace ℝ (Option κ) := WithLp.toLp 2 fun o => o.elim p.2 p.1

theorem inner_join {κ : Type} [Fintype κ] (p q : (κ → ℝ) × ℝ) : ⟪join p, join q⟫ = p.1 ⬝ᵥ q.1 + p.2 * q.2 := by
  simp [join, PiLp.inner_apply, Fintype.sum_option, dotProduct, mul_comm, add_comm]

theorem measurable_join {κ : Type} [Fintype κ] : Measurable (join (κ := κ)) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun o => by
    cases o
    · exact measurable_snd
    · exact (measurable_pi_apply _).comp measurable_fst)

theorem map_join (κ : Type) [Fintype κ] :
    ((normal κ).prod (gaussianReal 0 1)).map join = stdGaussian (EuclideanSpace ℝ (Option κ)) := by
  rw [← map_pi_eq_stdGaussian, ← Measure.pi_map_piOptionEquivProd (fun _ : Option κ => gaussianReal 0 1),
    Measure.map_map (WithLp.measurable_toLp 2 _) (MeasurableEquiv.measurable _)]
  congr 1
  funext p
  ext o
  cases o <;> rfl

theorem event_holds : Event := by
  intro κ _ _ H a K k₁ k₂ ν h Λ hH hh hpos hK hk₁ hk₂ hν hΛ
  let G : EuclideanSpace ℝ (Option κ) →ₗ[ℝ] EuclideanSpace ℝ (Option κ) :=
    { toFun x := join (H *ᵥ fun i => x (some i), 0)
      map_add' x y := by
        ext o
        cases o <;> simp [join, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' c x := by
        ext o
        cases o <;> simp [join, mulVec, dotProduct, Finset.mul_sum, mul_left_comm] }
  have hG : ∀ p, G (join p) = join (H *ᵥ p.1, 0) := fun p => rfl
  have onto : ∀ x : EuclideanSpace ℝ (Option κ), ∃ p, x = join p := fun x =>
    ⟨(fun i => x (some i), x none), by ext o; cases o <;> rfl⟩
  have form : ∀ p, ⟪join p, G (join p)⟫ = p.1 ⬝ᵥ H *ᵥ p.1 := fun p => by rw [hG, inner_join]; simp
  have add : ∀ p q : (κ → ℝ) × ℝ, join p + join q = join (p.1 + q.1, p.2 + q.2) := fun p q => by
    ext o; cases o <;> rfl
  have nrm : ∀ p : (κ → ℝ) × ℝ, ‖join p‖ = √(p.1 ⬝ᵥ p.1 + p.2 ^ 2) := fun p => by
    rw [norm_eq_sqrt_real_inner, inner_join, sq]
  have hS : G.IsSymmetric := fun x y => by
    obtain ⟨p, rfl⟩ := onto x
    obtain ⟨q, rfl⟩ := onto y
    have hT : Hᵀ = H := by simpa [conjTranspose_eq_transpose_of_trivial] using hH.1.eq
    rw [hG, hG, inner_join, inner_join, dotProduct_mulVec, ← mulVec_transpose, hT]
    simp
  have h0 : ∀ x, 0 ≤ ⟪x, G x⟫ := fun x => by
    obtain ⟨p, rfl⟩ := onto x
    rw [form]
    simpa using hH.dotProduct_mulVec_nonneg p.1
  have hh' : ∀ x, ⟪x, G x⟫ ≤ h * ‖x‖ ^ 2 := fun x => by
    obtain ⟨p, rfl⟩ := onto x
    rw [form, ← real_inner_self_eq_norm_sq, inner_join]
    nlinarith [hh p.1, mul_nonneg hpos.le (mul_self_nonneg p.2)]
  have hc : Continuous G := G.continuous_of_finiteDimensional
  have core := event_core hS h0 hpos hh' (a := join (a, k₂ * h)) hK hk₁ hk₂ hν (Λ := Λ)
    (by rw [nrm]; exact le_sqrt_of_sq_le (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)))) fun t ht => by
      rw [← map_join, integral_map measurable_join.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
      simp only [form]
      have : IsProbabilityMeasure (normal κ) := by unfold normal; infer_instance
      rw [integral_fun_fst (fun g : κ → ℝ => exp (-(t * (g ⬝ᵥ H *ᵥ g))))]
      simpa using hΛ t ht
  rw [← map_join, map_measureReal_apply measurable_join (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet] at core
  simp only [preimage_ofPred_eq, hG, add, nrm, inner_join, add_zero] at core
  exact core

end LowerBounds.Reject.AnyLaw.Covariance
