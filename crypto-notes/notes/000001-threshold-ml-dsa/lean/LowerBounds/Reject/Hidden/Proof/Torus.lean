import LowerBounds.Reject.Hidden.Statement
/-! # Noise flattens a pattern

The inner products of a normal vector with the dual basis, taken modulo 1, have a distribution on the torus whose Fourier
coefficients are those of the spread. So it has a density within the spread of 1. -/
noncomputable section
namespace LowerBounds.Reject.Hidden
open MeasureTheory ProbabilityTheory Real UnitAddTorus
open scoped ENNReal RealInnerProductSpace

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type} [Fintype ι]

theorem integrable_cont (μ : Measure (UnitAddTorus ι)) [IsFiniteMeasure μ] (f : C(UnitAddTorus ι, ℂ)) : Integrable f μ :=
  (BoundedContinuousFunction.mkOfCompact f).integrable μ

/-- The integral as a continuous functional. -/
def integ (μ : Measure (UnitAddTorus ι)) [IsFiniteMeasure μ] : C(UnitAddTorus ι, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (integrable_cont μ f) (integrable_cont μ g)
      map_smul' := fun c f => integral_smul c f }
    (μ.real Set.univ) fun f => by
      rw [mul_comm]; exact norm_integral_le_of_norm_le_const (ae_of_all _ f.norm_coe_le_norm)

theorem integ_apply (μ : Measure (UnitAddTorus ι)) [IsFiniteMeasure μ] (f : C(UnitAddTorus ι, ℂ)) :
    integ μ f = ∫ x, f x ∂μ := rfl

theorem mFourier_mul (a b : ι → ℤ) : mFourier a * mFourier b = mFourier (a + b) := by
  ext x; simp [mFourier_add]

theorem integ_mFourier [DecidableEq (ι → ℤ)] (n : ι → ℤ) : integ volume (mFourier n) = if n = 0 then 1 else 0 := by
  have h := orthonormal_iff_ite.1 (orthonormal_mFourier (d := ι)) 0 n
  simp only [ContinuousMap.inner_toLp, ← mFourier_neg, ← mFourier_add, neg_zero, add_zero] at h
  rw [integ_apply]
  convert h using 2
  exact eq_comm

/-- A probability measure on the torus with small Fourier coefficients has a density near 1. -/
theorem density_near (ν : Measure (UnitAddTorus ι)) [IsProbabilityMeasure ν] {δ : ℝ} (h1 : δ ≤ 1)
    (hs : Summable fun n : {n : ι → ℤ // n ≠ 0} => ‖integ ν (mFourier n.1)‖)
    (hδ : ∑' n : {n : ι → ℤ // n ≠ 0}, ‖integ ν (mFourier n.1)‖ ≤ δ) :
    ∃ r : UnitAddTorus ι → ℝ, Measurable r ∧ (∀ x, 1 - δ ≤ r x ∧ r x ≤ 1 + δ) ∧
      ν = volume.withDensity fun x => ENNReal.ofReal (r x) := by
  classical
  let g : {n : ι → ℤ // n ≠ 0} → C(UnitAddTorus ι, ℂ) := fun n => integ ν (mFourier n.1) • mFourier (-n.1)
  have gn : ∀ n, ‖g n‖ = ‖integ ν (mFourier n.1)‖ := fun n => by simp only [g, norm_smul, mFourier_norm, mul_one]
  have gs : Summable g := .of_norm (by simpa only [gn] using hs)
  let ρ : C(UnitAddTorus ι, ℂ) := 1 + ∑' n, g n
  have near : ∀ x, ‖ρ x - 1‖ ≤ δ := fun x => by
    have : ρ x - 1 = (∑' n, g n) x := by simp [ρ]
    rw [this]
    refine ((∑' n, g n).norm_coe_le_norm x).trans ((norm_tsum_le_tsum_norm (by simpa only [gn] using hs)).trans ?_)
    simpa only [gn] using hδ
  have bounds : ∀ x, 1 - δ ≤ (ρ x).re ∧ (ρ x).re ≤ 1 + δ := fun x => by
    have := abs_le.1 ((Complex.abs_re_le_norm (ρ x - 1)).trans (near x))
    simp only [Complex.sub_re, Complex.one_re] at this
    constructor <;> linarith [this.1, this.2]
  have same : integ ν = (integ volume).comp (ContinuousLinearMap.mul ℂ _ ρ) := by
    refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 span_mFourier_closure_eq_top) ?_
    rintro _ ⟨k, rfl⟩
    have e := ((integ volume).comp ((ContinuousLinearMap.mul ℂ _).flip (mFourier k))).map_tsum gs
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at e ⊢
    rw [add_mul, one_mul, map_add, e]
    simp only [g, smul_mul_assoc, map_smul, mFourier_mul, integ_mFourier, neg_add_eq_zero, smul_eq_mul]
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl, tsum_congr fun n => by rw [if_neg n.2, mul_zero], tsum_zero, add_zero, mFourier_zero, integ_apply]
      simp
    · rw [if_neg hk, zero_add, tsum_eq_single ⟨k, hk⟩ fun n hn => by
        rw [if_neg fun h => hn (Subtype.ext h), mul_zero]]
      simp
  have mr : Measurable fun x => (ρ x).re := (Complex.continuous_re.comp ρ.continuous).measurable
  refine ⟨fun x => (ρ x).re, mr, bounds, ?_⟩
  have : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (ρ x).re) :=
    isFiniteMeasure_withDensity_ofReal (integrable_cont volume ρ).re.hasFiniteIntegral
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  let F : C(UnitAddTorus ι, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have e := congrArg Complex.re (congrArg (· F) same)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', integ_apply] at e
  rw [integral_withDensity_eq_integral_toReal_smul mr.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have e1 : (∫ x, F x ∂ν).re = ∫ x, f x ∂ν := by
    rw [show (fun x => F x) = fun x => ((f x : ℝ) : ℂ) from rfl, integral_complex_ofReal]; rfl
  rw [← e1, e, ← RCLike.re_to_complex, ← integral_re (integrable_cont volume (ρ * F))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h0 : 0 ≤ (ρ x).re := by linarith [(bounds x).1]
  simp [F, ENNReal.toReal_ofReal h0]

variable {d : ℕ} (P : Pattern d) (s : ℝ) (c : Space d)

/-- The inner products modulo 1. -/
def wrap (n : Space d) : UnitAddTorus (Fin P.m) := fun j => ((⟪P.dual j, c + s • n⟫ : ℝ) : UnitAddCircle)

theorem measurable_wrap : Measurable (wrap P s c) :=
  (continuous_pi fun j => (AddCircle.continuous_mk' 1).comp (by fun_prop)).measurable

theorem norm_coeff (n : Fin P.m → ℤ) :
    ‖∫ z, mFourier n (wrap P s c z) ∂normal d‖ = exp (-2 * π ^ 2 * s ^ 2 * ‖∑ j, (n j : ℝ) • P.dual j‖ ^ 2) := by
  set k := ∑ j, (n j : ℝ) • P.dual j
  have e : ∀ z, mFourier n (wrap P s c z) =
      Complex.exp (((2 * π * ⟪k, c⟫ : ℝ) : ℂ) * Complex.I) * Complex.exp ((⟪z, (2 * π * s) • k⟫ : ℝ) * Complex.I) := fun z => by
    simp only [mFourier, wrap, ContinuousMap.coe_mk, fourier_coe_apply, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [real_inner_smul_right, real_inner_comm k z]
    simp only [k, sum_inner, real_inner_smul_left, inner_add_right, real_inner_smul_right]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [integral_const_mul, ← charFun_apply, charFun_stdGaussian, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp, norm_smul, Real.norm_eq_abs]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_div,
    Complex.ofReal_re, mul_pow, sq_abs]
  ring

/-- The shape as a function on the torus. -/
def lift (x : UnitAddTorus (Fin P.m)) : ℝ≥0∞ := P.shape (measurableEquivPiIoc (fun _ => 0) x).1

theorem measurable_lift : Measurable (lift P) :=
  P.measurable.comp (measurable_subtype_coe.comp (measurableEquivPiIoc _).measurable)

theorem lift_coe (x : Fin P.m → ℝ) : lift P (fun j => (x j : UnitAddCircle)) = P.shape x := by
  have : ∀ j, ∃ n : ℤ, (AddCircle.equivIoc 1 0 (x j : UnitAddCircle)).1 = x j + n := fun j => by
    have h : (((AddCircle.equivIoc 1 0 (x j : UnitAddCircle)).1 : ℝ) : UnitAddCircle) = x j :=
      (AddCircle.equivIoc 1 0).symm_apply_apply _
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h.symm)
    exact ⟨n, by rw [zsmul_one] at hn; linarith⟩
  choose n hn using this
  rw [← P.periodic x n]
  exact congrArg P.shape (funext hn)

theorem lintegral_lift : ∫⁻ x, lift P x = 1 := by
  rw [lintegral_preimage _ fun _ => 0, ← P.mean_one]
  simp only [lift_coe, zero_add]

theorem patternMean_holds : PatternMean := by
  intro d P s δ c h0 h1 h
  let ν := (normal d).map (wrap P s c)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (measurable_wrap P s c).aemeasurable).2 inferInstance
  have co : ∀ n : Fin P.m → ℤ, ‖integ ν (mFourier n)‖ = exp (-2 * π ^ 2 * s ^ 2 * ‖∑ j, (n j : ℝ) • P.dual j‖ ^ 2) :=
    fun n => by
      rw [integ_apply, integral_map (measurable_wrap P s c).aemeasurable (mFourier n).continuous.aestronglyMeasurable,
        norm_coeff]
  have fin : P.spread s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs : Summable fun n : {n : Fin P.m → ℤ // n ≠ 0} => ‖integ ν (mFourier n.1)‖ := by
    simpa only [co, ENNReal.toReal_ofReal (exp_pos _).le] using ENNReal.summable_toReal fin
  obtain ⟨r, mr, hr, e⟩ := density_near ν h1 hs (by
    have := ENNReal.toReal_le_of_le_ofReal h0 h
    rw [Pattern.spread, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top] at this
    simpa only [co, ENNReal.toReal_ofReal (exp_pos _).le] using this)
  have b : blur P.val s c = ∫⁻ x, ENNReal.ofReal (r x) * lift P x := by
    rw [← Pi.mul_def, ← lintegral_withDensity_eq_lintegral_mul _ mr.ennreal_ofReal (measurable_lift P), ← e,
      lintegral_map (measurable_lift P) (measurable_wrap P s c)]
    exact lintegral_congr fun n => (lift_coe P _).symm
  have k : ∀ a : ℝ, ENNReal.ofReal a = ∫⁻ x, ENNReal.ofReal a * lift P x := fun a => by
    rw [lintegral_const_mul _ (measurable_lift P), lintegral_lift, mul_one]
  rw [b, k (1 - δ), k (1 + δ)]
  exact ⟨lintegral_mono fun x => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hr x).1) _,
    lintegral_mono fun x => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hr x).2) _⟩

end LowerBounds.Reject.Hidden
