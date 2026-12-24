import Glaze.Statement.Attempt
import Glaze.Proof.Polar
import Glaze.Proof.LatentLaw

/-! # Glaze: a normal distribution tilted by the log-ratio of its shift -/
noncomputable section
namespace Glaze.Proof
open MeasureTheory ProbabilityTheory Real Matrix
open scoped RealInnerProductSpace ENNReal MatrixOrder

/-- A density passes through a map. -/
lemma withDensity_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) {f : X → Y} {g : Y → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) : (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hg hF, lintegral_map (hg.mul hF) hf, lintegral_map hF hf,
    lintegral_withDensity_eq_lintegral_mul _ (hg.comp hf) (g := fun a => F (f a)) (hF.comp hf)]
  rfl

/-- The standard normal distribution, tilted, is its shift. -/
lemma std_tilt {d : ℕ} (a : Vec d) :
    (stdGaussian (Vec d)).withDensity (fun x => ENNReal.ofReal (exp (-⟪x, a⟫ - ‖a‖ ^ 2 / 2))) =
      (stdGaussian (Vec d)).map fun x => x - a := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hc := gaussC_pos d
  have m1 : Measurable fun x : Vec d => ENNReal.ofReal (exp (-⟪x, a⟫ - ‖a‖ ^ 2 / 2)) := by fun_prop
  have m2 : Measurable fun x : Vec d => ENNReal.ofReal (gaussC d * exp (-‖x‖ ^ 2 / 2)) := by fun_prop
  have m3 : Measurable fun x : Vec d => F (x - a) := hF.comp (by fun_prop)
  rw [lintegral_withDensity_eq_lintegral_mul _ m1 hF, lintegral_map hF (by fun_prop), stdGaussian_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ m2 (m1.mul hF), lintegral_withDensity_eq_lintegral_mul _ m2 m3,
    ← lintegral_add_right_eq_self (μ := volume)
      ((fun x : Vec d => ENNReal.ofReal (gaussC d * exp (-‖x‖ ^ 2 / 2))) * fun x => F (x - a)) a]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, add_sub_cancel_right]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add, norm_add_sq_real]
  congr 4; ring

/-- `N(0, Σ)` times `e^θ` is `N(-c x, Σ)`. -/
lemma gauss_tilt {d m : ℕ} (P : Party d m) (h : P.Ok) :
    (multivariateGaussian 0 P.cov).withDensity (fun y => ENNReal.ofReal (exp (P.trueScore y))) =
      multivariateGaussian (-P.shift) P.cov := by
  set A := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P.cov) with hA
  have hsym : ∀ x z : Vec d, ⟪A x, z⟫ = ⟪x, A z⟫ := fun x z => by
    have : IsSelfAdjoint A := (CFC.sqrt_nonneg P.cov).isSelfAdjoint.map _
    rw [← ContinuousLinearMap.adjoint_inner_right, this.adjoint_eq]
  have hsq : A (A P.sv) = P.shift := by
    rw [← P.cov_sv h, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hA, ← map_mul,
      CFC.sqrt_mul_sqrt_self _ h.1.posSemidef.nonneg]
    rfl
  have mA : Measurable fun x : Vec d => (0 : Vec d) + A x := by fun_prop
  have mθ : Measurable fun y : Vec d => ENNReal.ofReal (exp (P.trueScore y)) := by
    unfold Party.trueScore; fun_prop
  have e : (fun y => ENNReal.ofReal (exp (P.trueScore y))) ∘ (fun x : Vec d => (0 : Vec d) + A x) =
      fun x => ENNReal.ofReal (exp (-⟪x, A P.sv⟫ - ‖A P.sv‖ ^ 2 / 2)) := by
    funext x
    simp only [Function.comp, zero_add, Party.trueScore]
    rw [← real_inner_self_eq_norm_sq, hsym P.sv, hsq, P.shiftSq_eq, real_inner_comm P.sv P.shift, ← hsym x]
    rfl
  rw [multivariateGaussian, multivariateGaussian, ← hA, withDensity_map _ mA mθ, e, std_tilt,
    Measure.map_map mA (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp, zero_add, map_sub, hsq]
  abel

/-- A product of densities is the density of the product. -/
lemma pi_withDensity {ι Y : Type} [Fintype ι] [MeasurableSpace Y] (μ : ι → Measure Y) [∀ i, SigmaFinite (μ i)]
    (f : ι → Y → ℝ) (hf : ∀ i, Measurable (f i)) (h0 : ∀ i y, 0 ≤ f i y) (hi : ∀ i, Integrable (f i) (μ i)) :
    Measure.pi (fun i => (μ i).withDensity fun y => ENNReal.ofReal (f i y)) =
      (Measure.pi μ).withDensity fun y => ENNReal.ofReal (∏ i, f i (y i)) := by
  haveI : ∀ i, IsFiniteMeasure ((μ i).withDensity fun y => ENNReal.ofReal (f i y)) := fun i =>
    isFiniteMeasure_withDensity_ofReal (hi i).2
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e : ∀ y : ι → Y, (Set.univ.pi s).indicator (fun y => ENNReal.ofReal (∏ i, f i (y i))) y =
      ENNReal.ofReal (∏ i, (s i).indicator (f i) (y i)) := fun y => by
    by_cases hy : y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hy]
      exact congrArg _ (Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hy i trivial) _).symm)
    · rw [Set.indicator_of_notMem hy]
      obtain ⟨i, hi'⟩ : ∃ i, y i ∉ s i := by simpa [Set.mem_pi] using hy
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi' _), ENNReal.ofReal_zero]
  have n : ∀ i y, 0 ≤ (s i).indicator (f i) y := fun i y => Set.indicator_nonneg (fun z _ => h0 i z) y
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep fun i => (hi i).indicator (hs i))
      (.of_forall fun y => Finset.prod_nonneg fun i _ => n i _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (n i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), integral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hi i).integrableOn (.of_forall (h0 i))]

lemma measurable_trueScore {d m : ℕ} (P : Party d m) : Measurable P.trueScore := by
  unfold Party.trueScore; fun_prop

/-- The honest nonces, tilted by the sum of the log-ratios, have the distribution `𝒬`. -/
lemma pi_tilt {h d m : ℕ} (P : Fin h → Party d m) (hP : ∀ i, (P i).Ok) :
    (Measure.pi fun i => multivariateGaussian 0 (P i).cov).withDensity
      (fun y => ENNReal.ofReal (exp (∑ i, (P i).trueScore (y i)))) = ideal P := by
  have mθ : ∀ i, Measurable fun y => exp ((P i).trueScore y) := fun i => (measurable_trueScore _).exp
  simp_rw [Real.exp_sum]
  rw [← pi_withDensity _ (fun i y => exp ((P i).trueScore y)) mθ (fun _ _ => (exp_pos _).le) fun i => ?_]
  · simp_rw [gauss_tilt _ (hP _)]; rfl
  · refine ⟨(mθ i).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (exp_pos _).le), ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, gauss_tilt _ (hP i), measure_univ]
    exact ENNReal.one_lt_top

/-- A sum of independent normal values. -/
lemma pi_sum_gauss {ι : Type} [Fintype ι] (a : ι → ℝ) (v : ι → NNReal) :
    (Measure.pi fun i => gaussianReal (a i) (v i)).map (fun x => ∑ i, x i) = gaussianReal (∑ i, a i) (∑ i, v i) := by
  haveI : IsProbabilityMeasure ((Measure.pi fun i => gaussianReal (a i) (v i)).map fun x => ∑ i, x i) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine Measure.ext_of_charFun ?_
  rw [charFun_map_sum_pi_eq_prod]
  ext t
  simp only [Finset.prod_apply, charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]

/-- A sum of independent dithers is a dither. -/
lemma pi_sum_dither {ι : Type} [Fintype ι] (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (Measure.pi fun i => gaussianReal (-v i / 2) (v i).toNNReal).map (fun x => ∑ i, x i) = dither √(∑ i, v i) := by
  rw [pi_sum_gauss, dither, Real.sq_sqrt (Finset.sum_nonneg fun i _ => hv i)]
  congr 1
  · rw [← Finset.sum_div, Finset.sum_neg_distrib]
  · apply NNReal.eq
    rw [NNReal.coe_sum, Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => hv i)]
    exact Finset.sum_congr rfl fun i _ => Real.coe_toNNReal _ (hv i)

end Glaze.Proof
