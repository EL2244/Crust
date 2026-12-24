import Glaze.Statement.Latent

/-! # Glaze, lemma 2: a uniform direction with a chi radius is standard normal -/
noncomputable section
namespace Glaze
open MeasureTheory ProbabilityTheory Real Complex
open scoped RealInnerProductSpace ENNReal

/-- The inverse of the Gaussian integral `∫ e^{-‖x‖²/2} dx` over `ℝ^n`. -/
def gaussC (n : ℕ) : ℝ := (∫ x : Vec n, Real.exp (-‖x‖ ^ 2 / 2))⁻¹

lemma integrable_gauss (n : ℕ) : Integrable (fun x : Vec n => Real.exp (-‖x‖ ^ 2 / 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Vec n) (b := (1 / 2 : ℂ))
    (by norm_num) 0 0).norm
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1
  have e : (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2) = ((-‖x‖ ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, ofReal_re]

lemma integral_gauss (n : ℕ) :
    ∫ x : Vec n, Real.exp (-‖x‖ ^ 2 / 2) = (π / (1 / 2)) ^ (Module.finrank ℝ (Vec n) / 2 : ℝ) := by
  rw [← GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 2)]
  congr 1; funext x; congr 1; ring

lemma gaussC_pos (n : ℕ) : 0 < gaussC n := by
  rw [gaussC, integral_gauss]; positivity

/-- The standard normal law on `ℝ^n` has density `c e^{-‖x‖²/2}`. -/
lemma stdGaussian_eq_withDensity (n : ℕ) :
    stdGaussian (Vec n) = volume.withDensity fun x => ENNReal.ofReal (gaussC n * Real.exp (-‖x‖ ^ 2 / 2)) := by
  set ν := volume.withDensity fun x : Vec n => ENNReal.ofReal (gaussC n * Real.exp (-‖x‖ ^ 2 / 2))
  have hI : (∫ x : Vec n, Real.exp (-‖x‖ ^ 2 / 2)) ≠ 0 := by rw [integral_gauss]; positivity
  have hν : ν Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((integrable_gauss n).const_mul _)
        (Filter.Eventually.of_forall fun x => by have := gaussC_pos n; positivity),
      integral_const_mul, gaussC, inv_mul_cancel₀ hI, ENNReal.ofReal_one]
  have : IsProbabilityMeasure ν := ⟨hν⟩
  refine (Measure.ext_of_charFun (funext fun t => ?_)).symm
  rw [charFun_stdGaussian, charFun_apply]
  have hdens : (fun x : Vec n => ENNReal.ofReal (gaussC n * Real.exp (-‖x‖ ^ 2 / 2))) =
      fun x => ((Real.toNNReal (gaussC n * Real.exp (-‖x‖ ^ 2 / 2)) : NNReal) : ℝ≥0∞) := rfl
  simp only [ν, hdens]
  rw [integral_withDensity_eq_integral_smul (by fun_prop)]
  have hterm : ∀ x : Vec n, (Real.toNNReal (gaussC n * Real.exp (-‖x‖ ^ 2 / 2))) • cexp (⟪x, t⟫ * I) =
      (gaussC n : ℂ) * cexp (-(1 / 2 : ℂ) * ‖x‖ ^ 2 + I * ⟪t, x⟫) := by
    intro x
    rw [NNReal.smul_def, Real.coe_toNNReal _ (by have := gaussC_pos n; positivity), real_inner_comm, Complex.real_smul,
      ofReal_mul, ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hterm]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num), gaussC, integral_gauss]
  set X : ℝ := (π / (1 / 2)) ^ (Module.finrank ℝ (Vec n) / 2 : ℝ) with hX
  have hK : ((π : ℂ) / (1 / 2)) ^ ((Module.finrank ℝ (Vec n) : ℂ) / 2) = ((X : ℝ) : ℂ) := by
    rw [show ((π : ℂ) / (1 / 2)) = ((π / (1 / 2) : ℝ) : ℂ) by push_cast; ring,
      show ((Module.finrank ℝ (Vec n) : ℂ) / 2) = ((Module.finrank ℝ (Vec n) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (by positivity)]
  have hpos : (0 : ℝ) < X := by positivity
  have hne : ((X : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [hK, ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  congr 1
  rw [I_sq]; ring

/-- **Polar coordinates** for Lebesgue integrals on `ℝ^n`. -/
lemma lintegral_polar {n : ℕ} (hn : 0 < n) {F : Vec n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ p, F ((p.2 : ℝ) • (p.1 : Vec n)) ∂((volume : Measure (Vec n)).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ (Vec n) - 1))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (Vec n) := inferInstance
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (Vec n))
  have hG : Measurable fun p : Metric.sphere (0 : Vec n) 1 × Set.Ioi (0 : ℝ) => F ((p.2 : ℝ) • (p.1 : Vec n)) := by
    fun_prop
  rw [← hmp.lintegral_comp hG]
  have h1 : ∀ x : ({0}ᶜ : Set (Vec n)),
      ((homeomorphUnitSphereProd (Vec n) x).2 : ℝ) • ((homeomorphUnitSphereProd (Vec n) x).1 : Vec n) = x := by
    intro x
    have hx : (x : Vec n) ≠ 0 := x.2
    simp [smul_smul, hx]
  simp_rw [h1]
  rw [← lintegral_map hF measurable_subtype_coe, map_comap_subtype_coe (measurableSet_singleton 0).compl,
    restrict_compl_singleton]

lemma finrank_vec (n : ℕ) : Module.finrank ℝ (Vec n) = n := finrank_euclideanSpace_fin

/-- Integration against the radial measure of polar coordinates. -/
lemma lintegral_volumeIoiPow (k : ℕ) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ r : Set.Ioi (0 : ℝ), G r ∂(Measure.volumeIoiPow k) = ∫⁻ r in Set.Ioi 0, ENNReal.ofReal (r ^ k) * G r := by
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  exact lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal (r ^ k) * G r)

/-- The kernel `1_A(r u) r^{n-1} e^{-r²/2}` of both sides of the polar identity. -/
def polarKer (n : ℕ) (A : Set (Vec n)) (u : Vec n) (r : ℝ) : ℝ≥0∞ :=
  A.indicator (fun _ => 1) (r • u) * ENNReal.ofReal (chiDensity n r)

lemma measurable_polarKer (n : ℕ) {A : Set (Vec n)} (hA : MeasurableSet A) :
    Measurable fun p : Vec n × ℝ => polarKer n A p.1 p.2 := by
  unfold polarKer chiDensity
  refine Measurable.mul ?_ (by fun_prop)
  exact (measurable_const.indicator hA).comp (by fun_prop)

/-- The standard normal law, in polar coordinates. -/
lemma stdGaussian_polar {n : ℕ} (hn : 0 < n) {A : Set (Vec n)} (hA : MeasurableSet A) :
    stdGaussian (Vec n) A = ENNReal.ofReal (gaussC n) *
      ∫⁻ u : Metric.sphere (0 : Vec n) 1, ∫⁻ r in Set.Ioi 0, polarKer n A u r ∂volume ∂(volume : Measure (Vec n)).toSphere := by
  have hmeas : Measurable fun x : Vec n => ENNReal.ofReal (gaussC n * Real.exp (-‖x‖ ^ 2 / 2)) := by fun_prop
  rw [stdGaussian_eq_withDensity, withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_polar hn (hmeas.indicator hA),
    lintegral_prod (f := fun p : Metric.sphere (0 : Vec n) 1 × Set.Ioi (0 : ℝ) =>
      A.indicator (fun x => ENNReal.ofReal (gaussC n * Real.exp (-‖x‖ ^ 2 / 2))) ((p.2 : ℝ) • (p.1 : Vec n)))
      ((hmeas.indicator hA).comp (by fun_prop)).aemeasurable,
    ← lintegral_const_mul _ (Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ioi (0 : ℝ)))
      (f := fun p : Metric.sphere (0 : Vec n) 1 × ℝ => polarKer n A p.1 p.2)
      ((measurable_polarKer n hA).comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)))]
  refine lintegral_congr fun u => ?_
  have key := lintegral_volumeIoiPow (n - 1)
    (G := fun r : ℝ => A.indicator (fun x => ENNReal.ofReal (gaussC n * Real.exp (-‖x‖ ^ 2 / 2))) (r • (u : Vec n)))
    ((hmeas.indicator hA).comp (by fun_prop))
  dsimp only at key ⊢
  rw [finrank_vec, key,
    ← lintegral_const_mul _ (by exact (measurable_polarKer n hA).comp (measurable_const.prodMk measurable_id) :
      Measurable fun r : ℝ => polarKer n A (u : Vec n) r)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  have hnorm : ‖r • (u : Vec n)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, norm_eq_of_mem_sphere u, mul_one]
  simp only [polarKer, Set.indicator, chiDensity]
  split_ifs
  · rw [hnorm, one_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (gaussC_pos n).le]
    congr 1; ring
  · simp

theorem polar : Polar := by
  intro n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (Vec n) := inferInstance
  set S := (volume : Measure (Vec n)).toSphere
  set T := S Set.univ
  set I := ∫⁻ r in Set.Ioi 0, ENNReal.ofReal (chiDensity n r)
  have hT0 : T ≠ 0 := by
    simp only [T, S, Ne, Measure.measure_univ_eq_zero]; exact Measure.toSphere_ne_zero _
  have hTtop : T ≠ ⊤ := measure_ne_top _ _
  -- the kernel integrated over the whole space
  have hK_univ : ∫⁻ u : Metric.sphere (0 : Vec n) 1, ∫⁻ r in Set.Ioi 0, polarKer n Set.univ u r ∂volume ∂S = I * T := by
    simp only [polarKer, Set.indicator_univ, one_mul]
    rw [lintegral_const]
  have hcIT : ENNReal.ofReal (gaussC n) * (I * T) = 1 := by
    rw [← hK_univ, ← stdGaussian_polar hn MeasurableSet.univ, measure_univ]
  have hconst : T⁻¹ * I⁻¹ = ENNReal.ofReal (gaussC n) := by
    rw [ENNReal.eq_inv_of_mul_eq_one_left hcIT, ENNReal.mul_inv (Or.inr hTtop) (Or.inr hT0), mul_comm]
  have : SFinite (chiLaw n) := by unfold chiLaw; infer_instance
  have : SFinite (sphereLaw n) := by unfold sphereLaw; infer_instance
  ext A hA
  have hm : Measurable fun p : ℝ × Vec n => p.1 • p.2 := by fun_prop
  rw [Measure.map_apply hm hA, stdGaussian_polar hn hA, ← hconst,
    Measure.prod_apply_symm (hm hA)]
  have hsec : Measurable fun u : Vec n => chiLaw n ((fun r => (r, u)) ⁻¹' ((fun p : ℝ × Vec n => p.1 • p.2) ⁻¹' A)) :=
    measurable_measure_prodMk_right (hm hA)
  rw [sphereLaw, lintegral_smul_measure, lintegral_map hsec measurable_subtype_coe, mul_assoc,
    ← lintegral_const_mul _ ?_]
  · congr 1
    refine lintegral_congr fun u => ?_
    have hs : MeasurableSet {r : ℝ | r • (u : Vec n) ∈ A} := (by fun_prop : Measurable fun r : ℝ => r • (u : Vec n)) hA
    rw [show ((fun r : ℝ => (r, (u : Vec n))) ⁻¹' ((fun p : ℝ × Vec n => p.1 • p.2) ⁻¹' A)) =
      {r : ℝ | r • (u : Vec n) ∈ A} from rfl, chiLaw, Measure.smul_apply, smul_eq_mul]
    congr 1
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs, ← lintegral_indicator (hs.inter measurableSet_Ioi)]
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    simp only [polarKer, Set.indicator, Set.mem_inter_iff, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  · exact Measurable.lintegral_prod_right' (f := fun p : Metric.sphere (0 : Vec n) 1 × ℝ => polarKer n A p.1 p.2)
      ((measurable_polarKer n hA).comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))

end Glaze
