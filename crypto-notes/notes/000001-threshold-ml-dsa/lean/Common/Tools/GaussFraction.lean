import Common.Hardness
import Common.Tools.GaussVec
import Common.Tools.GaussHintLaw
/-! # A continuous Gaussian, split into its fraction and its nearest integer

Given the fraction `f = e - round e` of a continuous Gaussian value `e` of width `a`, the integer `round e` is a discrete
Gaussian of width `a` around `-f`, exactly. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace Common.Gauss
open OneHint
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma rnd_add (j : ι → ℤ) (f : ι → ℝ) : rnd ((fun i => (j i : ℝ)) + f) = j + rnd f :=
  funext fun i => by simp [rnd]
omit [Fintype ι] [DecidableEq ι] in
lemma frac_add (j : ι → ℤ) (f : ι → ℝ) : frac ((fun i => (j i : ℝ)) + f) = frac f :=
  funext fun i => by simp [frac]

/-- An integral over `ℝ^ι` as a sum over the cells around the integer points. -/
lemma lintegral_cells {a : ι → ℝ} (ha : ∀ i, 0 < a i) (F : (ι → ℝ) → (ι → ℤ) → ℝ≥0∞)
    (hF : ∀ s, Measurable fun f => F f s) :
    ∫⁻ e, F (frac e) (rnd e) ∂Gd 0 a =
      ∑' j : ι → ℤ, ∫⁻ f, ind (rnd f = 0) * (.ofReal (phi a ((fun i => (j i : ℝ)) + f)) * F f j) := by
  have hφ : Measurable fun x : ι → ℝ => ENNReal.ofReal (phi a (x - 0)) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi _).measurable.comp (by fun_prop))
  have hFe : Measurable fun e : ι → ℝ => F (frac e) (rnd e) :=
    (measurable_from_prod_countable_left (f := fun p : (ι → ℝ) × (ι → ℤ) => F p.1 p.2) hF).comp
      (measurable_frac.prodMk measurable_rnd)
  have hi : ∀ j : ι → ℤ, Measurable fun e : ι → ℝ => ind (rnd e = j) := fun j =>
    (measurable_of_countable fun s : ι → ℤ => ind (s = j)).comp measurable_rnd
  rw [Gd_eq_withDensity _ ha, lintegral_withDensity_eq_lintegral_mul _ hφ hFe]
  have e1 : ∀ e : ι → ℝ, ENNReal.ofReal (phi a (e - 0)) * F (frac e) (rnd e) =
      ∑' j : ι → ℤ, ind (rnd e = j) * (ENNReal.ofReal (phi a (e - 0)) * F (frac e) (rnd e)) := fun e => by
    rw [tsum_eq_single (rnd e) fun j hj => by rw [ind_neg (Ne.symm hj), zero_mul], ind_pos rfl, one_mul]
  simp only [Pi.mul_apply]
  rw [lintegral_congr e1, lintegral_tsum fun j => ((hi j).fun_mul (hφ.fun_mul hFe)).aemeasurable]
  refine tsum_congr fun j => ?_
  rw [← lintegral_add_left_eq_self _ fun i => (j i : ℝ)]
  refine lintegral_congr fun f => ?_
  rw [rnd_add, frac_add, sub_zero]
  by_cases h : rnd f = 0
  · have hf : frac f = f := funext fun i => by simp [frac, show round (f i) = 0 from congrFun h i]
    simp [h, hf]
  · rw [ind_neg h, ind_neg (by simpa using h), zero_mul, zero_mul]

/-- The density at `j + f` is the discrete mass at `j` times a factor that reads `f` alone. -/
lemma phi_eq_mass {a : ι → ℝ} (ha : ∀ i, 0 < a i) (j : ι → ℤ) (f : ι → ℝ) :
    ENNReal.ofReal (phi a ((fun i => (j i : ℝ)) + f)) =
      .ofReal (∏ i, theta (a i) (-f i) / (a i * √(2 * π))) * D a (-f) {j} := by
  rw [D_singleton, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ =>
    div_nonneg (theta_nonneg _ _) (mul_nonneg (ha i).le (sqrt_nonneg _))), ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  have := (theta_pos (ha i) (-f i)).ne'
  simp only [phi1, dpm, Pi.add_apply, Pi.neg_apply, sub_neg_eq_add]
  field_simp

/-- The joint distribution of the fraction and the nearest integer point. -/
theorem fraction {a : ι → ℝ} (ha : ∀ i, 0 < a i) (G : (ι → ℝ) → (ι → ℤ) → ℝ≥0∞) (hG : ∀ s, Measurable fun f => G f s) :
    ∫⁻ e, G (frac e) (rnd e) ∂Gd 0 a = ∫⁻ e, ∫⁻ j, G (frac e) j ∂D a (-frac e) ∂Gd 0 a := by
  have hD : ∀ j : ι → ℤ, Measurable fun f : ι → ℝ => D a (-f) {j} := fun j =>
    ((Measure.measurable_coe (measurableSet_singleton j)).comp (measurable_D a)).comp measurable_neg
  have hH : Measurable fun f : ι → ℝ => ∫⁻ j, G f j ∂D a (-f) := by
    simp only [lintegral_countable']
    exact Measurable.tsum fun j => (hG j).mul (hD j)
  have hi : Measurable fun e : ι → ℝ => ind (rnd e = 0) :=
    (measurable_of_countable fun s : ι → ℤ => ind (s = 0)).comp measurable_rnd
  have hφ : ∀ j : ι → ℤ, Measurable fun f : ι → ℝ => ENNReal.ofReal (phi a ((fun i => (j i : ℝ)) + f)) := fun j =>
    ENNReal.measurable_ofReal.comp ((continuous_phi _).measurable.comp (by fun_prop))
  rw [lintegral_cells ha G hG, lintegral_cells ha (fun f _ => ∫⁻ j, G f j ∂D a (-f)) fun _ => hH,
    ← lintegral_tsum fun j => (hi.fun_mul ((hφ j).fun_mul (hG j))).aemeasurable,
    ← lintegral_tsum fun j => (hi.fun_mul ((hφ j).fun_mul hH)).aemeasurable]
  refine lintegral_congr fun f => ?_
  have := isProbabilityMeasure_D ha (-f)
  have h1 : ∑' j, D a (-f) {j} = 1 := by
    rw [← measure_univ (μ := D a (-f)), ← lintegral_one, lintegral_countable']; simp
  simp only [ENNReal.tsum_mul_left, phi_eq_mass ha, mul_assoc]
  rw [ENNReal.tsum_mul_right, h1, one_mul, lintegral_countable']
  simp only [mul_comm]

lemma normal_eq_Gd (n : ℕ) (a : ℝ) : normal n a = Gd 0 (fun _ : Fin (n * 256) => a) := by
  unfold normal Gd
  congr 1
  funext i
  congr 1
  apply NNReal.eq
  rw [Real.toNNReal_of_nonneg (sq_nonneg a)]
  rfl

/-- The same for `normal n a`, with the integer part drawn by `gauss`. -/
theorem normal_fraction {n : ℕ} {a : ℝ} (ha : 0 < a) (G : Vec n ℝ → Vec n ℤ → ℝ≥0∞)
    (hG : ∀ s, Measurable fun f => G f s) :
    ∫⁻ e, G (fun i => e i - round (e i)) (fun i => round (e i)) ∂normal n a =
      ∫⁻ e, mean (each _ fun i => gauss a (-(e i - round (e i)))) (G fun i => e i - round (e i)) ∂normal n a := by
  rw [normal_eq_Gd]
  refine (fraction (fun _ => ha) G hG).trans (lintegral_congr fun e => ?_)
  exact (mean_each_gauss (s := fun _ => a) (fun _ => ha.ne') (-frac e) _).symm

/-- The same for a pair, as in `mlweR`. -/
theorem normal_fraction₂ {a1 a2 : ℝ} (h1 : 0 < a1) (h2 : 0 < a2) (G : Vec 5 ℝ × Vec 6 ℝ → Pair → ℝ≥0∞)
    (hG : ∀ s, Measurable fun f => G f s) :
    ∫⁻ e, G (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i))
        (fun i => round (e.1 i), fun i => round (e.2 i)) ∂(normal 5 a1).prod (normal 6 a2) =
      ∫⁻ e, mean (indep₂ (fun i => gauss a1 (-(e.1 i - round (e.1 i)))) fun i => gauss a2 (-(e.2 i - round (e.2 i))))
        (G (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i))) ∂(normal 5 a1).prod (normal 6 a2) := by
  let a : Fin (5 * 256) ⊕ Fin (6 * 256) → ℝ := Sum.elim (fun _ => a1) fun _ => a2
  have ha : ∀ i, 0 < a i := by rintro (i | i); exacts [h1, h2]
  have hp := measurePreserving_sumPiEquivProdPi fun i => gaussianReal 0 (sq0 (a i))
  have hm : (Measure.pi fun i => gaussianReal 0 (sq0 (a (.inl i)))).prod
      (Measure.pi fun i => gaussianReal 0 (sq0 (a (.inr i)))) = (normal 5 a1).prod (normal 6 a2) := by
    rw [normal_eq_Gd, normal_eq_Gd]; rfl
  rw [← hm, ← hp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
    ← hp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine (fraction ha (fun f s => G (fun i => f (.inl i), fun i => f (.inr i)) (fun i => s (.inl i), fun i => s (.inr i)))
    fun s => (hG _).comp (by fun_prop)).trans (lintegral_congr fun e => ?_)
  rw [lintegral_countable', mean, ← (Equiv.sumArrowEquivProdArrow _ _ ℤ).tsum_eq]
  refine tsum_congr fun s => ?_
  rw [mul_comm, indep₂_apply, D_singleton, ENNReal.ofReal_prod_of_nonneg fun i _ => dpm_nonneg _ _ _,
    Fintype.prod_sum_type]
  simp only [← ofReal_dpm h1.ne', ← ofReal_dpm h2.ne']
  rfl

end Common.Gauss
