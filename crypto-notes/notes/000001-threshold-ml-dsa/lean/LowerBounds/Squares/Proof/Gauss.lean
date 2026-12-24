import LowerBounds.Squares.Statement.Leak

/-!
# Normal distributions with independent coordinates

Densities of one normal distribution against another, shifts, scalings, sums and second moments.
-/

noncomputable section

namespace LowerBounds.Squares

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {n : Type*} [Fintype n]

/-- The normal distribution with means `m i` and variances `t i`. -/
def normalAt (m : n → ℝ) (t : n → ℝ≥0) : Measure (n → ℝ) := Measure.pi fun i => gaussianReal (m i) (t i)

instance (m : n → ℝ) (t : n → ℝ≥0) : IsProbabilityMeasure (normalAt m t) := by unfold normalAt; infer_instance
instance (t : n → ℝ≥0) : IsProbabilityMeasure (normal t) := by unfold normal; infer_instance

/-- The logarithm of the density of `N(m, β)` against `N(0, T)` on the line. -/
def ell (m β T x : ℝ) : ℝ := Real.log (T / β) / 2 - (x - m) ^ 2 / (2 * β) + x ^ 2 / (2 * T)

/-- The same in `n` coordinates. -/
def ellN (m : n → ℝ) (β T : n → ℝ≥0) (x : n → ℝ) : ℝ := ∑ i, ell (m i) (β i) (T i) (x i)

@[fun_prop] lemma measurable_ell (m β T : ℝ) : Measurable (ell m β T) := by unfold ell; fun_prop
@[fun_prop] lemma measurable_ellN (m : n → ℝ) (β T : n → ℝ≥0) : Measurable (ellN m β T) := by
  unfold ellN; fun_prop

lemma pi_withDensity {E : n → Type*} [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, SigmaFinite (μ i)]
    {g : ∀ i, E i → ℝ} (h0 : ∀ i x, 0 ≤ g i x) (hi : ∀ i, Integrable (g i) (μ i)) :
    Measure.pi (fun i => (μ i).withDensity fun x => ENNReal.ofReal (g i x)) =
      (Measure.pi μ).withDensity fun x => ENNReal.ofReal (∏ i, g i (x i)) := by
  classical
  have : ∀ i, IsFiniteMeasure ((μ i).withDensity fun x => ENNReal.ofReal (g i x)) := fun i =>
    isFiniteMeasure_withDensity_ofReal (hi i).2
  refine Measure.pi_eq fun s hs => ?_
  have e : ∀ x : ∀ i, E i, (Set.univ.pi s).indicator (fun x => ENNReal.ofReal (∏ i, g i (x i))) x =
      ENNReal.ofReal (∏ i, (s i).indicator (g i) (x i)) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i trivial) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _), ENNReal.ofReal_zero]
  have p0 : ∀ i x, 0 ≤ (s i).indicator (g i) x := fun i => Set.indicator_nonneg fun x _ => h0 i x
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep fun i => (hi i).indicator (hs i))
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => p0 i _), integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (p0 i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), integral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hi i).integrableOn (ae_of_all _ (h0 i))]

lemma gaussianReal_eq_withDensity (m : ℝ) {β T : ℝ≥0} (hβ : 0 < β) (hT : 0 < T) :
    gaussianReal m β = (gaussianReal 0 T).withDensity fun x => ENNReal.ofReal (Real.exp (ell m β T x)) := by
  rw [gaussianReal_of_var_ne_zero _ hβ.ne', gaussianReal_of_var_ne_zero _ hT.ne',
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  have hβ' : (0 : ℝ) < β := hβ
  have hT' : (0 : ℝ) < T := hT
  have e1 : Real.exp (Real.log (T / β) / 2) = √(2 * Real.pi * T) / √(2 * Real.pi * β) := by
    rw [← Real.sqrt_div (by positivity), mul_div_mul_left _ _ (by positivity), Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (by positivity)]
    congr 1; ring
  have e2 : √(2 * Real.pi * T) ≠ 0 := by positivity
  simp only [gaussianPDFReal, ell, sub_eq_add_neg (Real.log _ / 2), Real.exp_add, e1, sub_zero, neg_div,
    Real.exp_neg (x ^ 2 / _)]
  field_simp

lemma integrable_exp_ell (m : ℝ) {β T : ℝ≥0} (hβ : 0 < β) (hT : 0 < T) :
    Integrable (fun x => Real.exp (ell m β T x)) (gaussianReal 0 T) := by
  refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun x => (Real.exp_pos _).le)).mp ?_
  have := congrArg (fun μ : Measure ℝ => μ Set.univ) (gaussianReal_eq_withDensity m hβ hT)
  simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  rw [← this]; exact ENNReal.one_ne_top

lemma normalAt_eq_withDensity (m : n → ℝ) {β T : n → ℝ≥0} (hβ : ∀ i, 0 < β i) (hT : ∀ i, 0 < T i) :
    normalAt m β = (normal T).withDensity fun x => ENNReal.ofReal (Real.exp (ellN m β T x)) := by
  simp only [normalAt, normal, ellN, Real.exp_sum]
  rw [← pi_withDensity _ (fun i x => (Real.exp_pos _).le) fun i => integrable_exp_ell (m i) (hβ i) (hT i)]
  congr 1
  funext i
  exact gaussianReal_eq_withDensity _ (hβ i) (hT i)

lemma normal_map_add (m : n → ℝ) (t : n → ℝ≥0) : (normal t).map (m + ·) = normalAt m t := by
  have := Measure.pi_map_pi (μ := fun i => gaussianReal 0 (t i)) (f := fun i x => m i + x) fun i => by fun_prop
  simp only [gaussianReal_map_const_add, zero_add] at this
  exact this

lemma normal_map_mul (k : n → ℝ) (t u : n → ℝ≥0) (h : ∀ i, k i ^ 2 * t i = u i) :
    (normal t).map (fun x i => k i * x i) = normal u := by
  have := Measure.pi_map_pi (μ := fun i => gaussianReal 0 (t i)) (f := fun i x => k i * x) fun i => by fun_prop
  simp only [gaussianReal_map_const_mul, mul_zero] at this
  rw [normal, this, normal]
  congr 1
  funext i
  congr 1
  exact NNReal.eq (h i)

lemma normal_add (s t : n → ℝ≥0) :
    ((normal s).prod (normal t)).map (fun p => p.1 + p.2) = normal (s + t) := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ n (fun i => gaussianReal 0 (s i))
    (fun i => gaussianReal 0 (t i))).map_eq
  have h2 := Measure.pi_map_pi (μ := fun i => (gaussianReal 0 (s i)).prod (gaussianReal 0 (t i)))
    (f := fun _ p => p.1 + p.2) fun i => by fun_prop
  have h3 : ∀ i, ((gaussianReal 0 (s i)).prod (gaussianReal 0 (t i))).map (fun p => p.1 + p.2) =
      gaussianReal 0 (s i + t i) := fun i => by
    simpa [Measure.conv] using gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := s i) (v₂ := t i)
  simp only [h3] at h2
  rw [normal, normal, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]
  exact h2

lemma normal_zero : normal (0 : n → ℝ≥0) = Measure.dirac 0 := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  simp only [Pi.zero_apply, gaussianReal_zero_var, Measure.dirac_apply' _ (hs _),
    Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases h : (0 : n → ℝ) ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem h]
    exact (Finset.prod_eq_one fun i _ => Set.indicator_of_mem (h i trivial) _).symm
  · rw [Set.indicator_of_notMem h]
    simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall] at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm

lemma integrable_sq_gaussianReal (m : ℝ) (β : ℝ≥0) (k : ℝ) :
    Integrable (fun x => (x - k) ^ 2) (gaussianReal m β) :=
  ((memLp_id_gaussianReal' (μ := m) (v := β) 2 (by simp)).sub (memLp_const k)).integrable_sq

lemma integral_sq_gaussianReal (m : ℝ) (β : ℝ≥0) (k : ℝ) :
    ∫ x, (x - k) ^ 2 ∂gaussianReal m β = β + (m - k) ^ 2 := by
  have h1 : ∫ x, (x - m) ^ 2 ∂gaussianReal m β = β := by
    have := variance_fun_id_gaussianReal (μ := m) (v := β)
    rwa [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at this
  have hi : Integrable (fun x : ℝ => x) (gaussianReal m β) :=
    (memLp_id_gaussianReal' (μ := m) (v := β) 1 (by simp)).integrable le_rfl
  have e : (fun x : ℝ => (x - k) ^ 2) = fun x => (x - m) ^ 2 + (2 * (m - k) * x + (k ^ 2 - m ^ 2)) := by
    funext x; ring
  have h2 : Integrable (fun x : ℝ => 2 * (m - k) * x + (k ^ 2 - m ^ 2)) (gaussianReal m β) :=
    (hi.const_mul _).add (integrable_const _)
  rw [e, integral_add (integrable_sq_gaussianReal m β m) h2,
    integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, h1, integral_id_gaussianReal]
  simp only [integral_const, probReal_univ, smul_eq_mul]
  ring

lemma integrable_ell (m m' : ℝ) (β : ℝ≥0) (β' T : ℝ) : Integrable (ell m' β' T) (gaussianReal m β) := by
  have h0 := integrable_sq_gaussianReal m β 0
  simp only [sub_zero] at h0
  exact ((integrable_const _).sub ((integrable_sq_gaussianReal m β m').div_const _)).add (h0.div_const _)

lemma integral_ell (m m' : ℝ) (β : ℝ≥0) (β' T : ℝ) :
    ∫ x, ell m' β' T x ∂gaussianReal m β =
      Real.log (T / β') / 2 - (β + (m - m') ^ 2) / (2 * β') + (β + m ^ 2) / (2 * T) := by
  have h0 := integrable_sq_gaussianReal m β 0
  have h1 := integral_sq_gaussianReal m β 0
  simp only [sub_zero] at h0 h1
  have h2 : Integrable (fun x : ℝ => Real.log (T / β') / 2 - (x - m') ^ 2 / (2 * β')) (gaussianReal m β) :=
    (integrable_const _).sub ((integrable_sq_gaussianReal m β m').div_const _)
  unfold ell
  rw [integral_add h2 (h0.div_const _),
    integral_sub (integrable_const _) ((integrable_sq_gaussianReal m β m').div_const _), integral_div, integral_div,
    integral_div, integral_sq_gaussianReal, h1]
  simp

lemma integrable_ellN (m m' : n → ℝ) (β β' T : n → ℝ≥0) : Integrable (ellN m' β' T) (normalAt m β) :=
  integrable_finsetSum _ fun i _ => integrable_comp_eval (integrable_ell (m i) (m' i) (β i) (β' i) (T i))

lemma integral_ellN (m m' : n → ℝ) (β β' T : n → ℝ≥0) :
    ∫ x, ellN m' β' T x ∂normalAt m β = ∑ i, (Real.log (T i / β' i) / 2 -
      (β i + (m i - m' i) ^ 2) / (2 * β' i) + (β i + m i ^ 2) / (2 * T i)) := by
  unfold ellN normalAt
  rw [integral_finsetSum _ fun i _ => integrable_comp_eval (integrable_ell (m i) (m' i) (β i) (β' i) (T i))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_comp_eval (integrable_ell _ _ _ _ _).aestronglyMeasurable, integral_ell]

end LowerBounds.Squares

end
