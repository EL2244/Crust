import Common.Tools.GaussHintOne
/-! # One Gaussian hint is simulated from a continuous secret

The joint distribution of a discrete Gaussian secret and a noisy copy of it is within a ratio `exp (logBand α m)` of a
simulation that starts from a continuous value `e`, and reads only the fraction `e - round e`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Common.Gauss.OneHint

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The real experiment: the secret `s` and the hint `s + N(0, sg²)`. -/
noncomputable def realLaw (p sg : ι → ℝ) : Measure ((ι → ℤ) × (ι → ℝ)) :=
  ((D p 0).prod (Gd 0 sg)).map fun x => (x.1, fun i => x.1 i + x.2 i)

/-- `round e` at each coordinate. -/
noncomputable def rnd (e : ι → ℝ) : ι → ℤ := fun i => round (e i)

/-- The fraction `e - round e`. -/
noncomputable def frac (e : ι → ℝ) : ι → ℝ := fun i => e i - round (e i)

lemma measurable_rnd : Measurable (rnd (ι := ι)) := by
  unfold rnd
  refine Measurable.of_eval fun i => ?_
  simp only [round_eq]
  exact Int.measurable_floor.comp (by fun_prop)

lemma measurable_frac : Measurable (frac (ι := ι)) := by
  refine Measurable.of_eval fun i => ?_
  exact (measurable_pi_apply i).sub
    ((measurable_of_countable fun n : ℤ => (n : ℝ)).comp ((measurable_pi_apply i).comp measurable_rnd))

/-- The only draw of the simulation: an integer vector around the fraction. -/
noncomputable def drawJ (sm : ι → ℝ) : Kernel (ι → ℝ) (ι → ℤ) where
  toFun f := D sm f
  measurable' := measurable_D sm

/-- The simulated hint `(j - f) sg²/a²`. -/
noncomputable def hOf (sg a : ι → ℝ) (f : ι → ℝ) (j : ι → ℤ) : ι → ℝ :=
  fun i => ((j i : ℝ) - f i) * sg i ^ 2 / a i ^ 2

lemma measurable_cast_apply (i : ι) : Measurable fun j : ι → ℤ => (j i : ℝ) :=
  measurable_of_countable _

lemma measurable_hOf (sg a : ι → ℝ) : Measurable fun x : (ι → ℝ) × (ι → ℤ) => hOf sg a x.1 x.2 := by
  refine Measurable.of_eval fun i => ?_
  unfold hOf
  have : Measurable fun x : (ι → ℝ) × (ι → ℤ) => (x.2 i : ℝ) :=
    (measurable_cast_apply i).comp measurable_snd
  exact ((this.sub (by fun_prop)).mul_const _).div_const _

/-- The joint distribution of `e` and `j`. -/
noncomputable def ejLaw (a sm : ι → ℝ) : Measure ((ι → ℝ) × (ι → ℤ)) :=
  Gd 0 a ⊗ₘ (drawJ sm).comap frac measurable_frac

/-- The simulated experiment, with the secret `round e + j`. -/
noncomputable def simLaw (sg a sm : ι → ℝ) : Measure ((ι → ℤ) × (ι → ℝ)) :=
  (ejLaw a sm).map fun x => (rnd x.1 + x.2, hOf sg a (frac x.1) x.2)

lemma s_eq (e : ι → ℝ) (j : ι → ℤ) (i : ι) : ((rnd e + j) i : ℝ) = e i - frac e i + j i := by
  simp [rnd, frac]

lemma isMarkov_draw {sm : ι → ℝ} (hs : ∀ i, 0 < sm i) : IsMarkovKernel (drawJ sm) :=
  ⟨fun f => isProbabilityMeasure_D hs f⟩

lemma measurable_pR (p sg : ι → ℝ) :
    Measurable fun x : (ι → ℤ) × (ι → ℝ) => ENNReal.ofReal (∏ i, pR1 (p i) (sg i) (x.1 i) (x.2 i)) := by
  refine ENNReal.measurable_ofReal.comp (measurable_from_prod_countable_right fun s => ?_)
  refine Finset.measurable_prod _ fun i _ => ?_
  unfold pR1
  have : Measurable fun y : ι → ℝ => phi1 (sg i) (y i - s i) :=
    (continuous_phi1 _).measurable.comp (by fun_prop)
  exact this.const_mul (dpm (p i) 0 (s i))

lemma measurable_pS (sg a sm : ι → ℝ) :
    Measurable fun x : (ι → ℤ) × (ι → ℝ) =>
      ENNReal.ofReal (∏ i, pS1 (sg i) (a i) (sm i) (x.1 i) (x.2 i)) := by
  refine ENNReal.measurable_ofReal.comp (measurable_from_prod_countable_right fun s => ?_)
  refine Finset.measurable_prod _ fun i _ => ?_
  unfold pS1
  exact (((continuous_phi1 _).measurable.comp (by fun_prop)).mul
    ((measurable_dpm _ _).comp (by fun_prop))).const_mul _

lemma lintegral_ref {φ g : (ι → ℤ) × (ι → ℝ) → ℝ≥0∞} (hφ : Measurable φ) (hg : Measurable g) :
    ∫⁻ x, g x ∂((Measure.count.prod volume).withDensity φ) = ∑' s, ∫⁻ h, φ (s, h) * g (s, h) := by
  rw [lintegral_withDensity_eq_lintegral_mul _ hφ hg, lintegral_prod _ (hφ.mul hg).aemeasurable,
    lintegral_count]
  rfl

/-- The density of the real distribution. -/
theorem realLaw_eq {p sg : ι → ℝ} (hp : ∀ i, 0 < p i) (hsg : ∀ i, 0 < sg i) :
    realLaw p sg = (Measure.count.prod volume).withDensity
      fun x : (ι → ℤ) × (ι → ℝ) => ENNReal.ofReal (∏ i, pR1 (p i) (sg i) (x.1 i) (x.2 i)) := by
  have := isProbabilityMeasure_D hp 0
  have hT : Measurable fun x : (ι → ℤ) × (ι → ℝ) => (x.1, fun i => (x.1 i : ℝ) + x.2 i) :=
    measurable_from_prod_countable_right fun s => by fun_prop
  have hφ : Measurable fun x : ι → ℝ => ENNReal.ofReal (phi sg (x - 0)) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi _).measurable.comp (by fun_prop))
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_ref (measurable_pR p sg) hg, realLaw, lintegral_map hg hT,
    lintegral_prod (fun x : (ι → ℤ) × (ι → ℝ) => g (x.1, fun i => (x.1 i : ℝ) + x.2 i))
      (hg.comp hT).aemeasurable, lintegral_countable']
  refine tsum_congr fun s => ?_
  have hgs : Measurable fun y : ι → ℝ => g (s, fun i => (s i : ℝ) + y i) :=
    hg.comp (by fun_prop)
  rw [Gd_eq_withDensity _ hsg, lintegral_withDensity_eq_lintegral_mul _ hφ hgs, D_singleton,
    ← lintegral_mul_const _ (hφ.mul hgs),
    ← lintegral_add_left_eq_self
      (fun h : ι → ℝ => ENNReal.ofReal (∏ i, pR1 (p i) (sg i) (s i) (h i)) * g (s, h))
      (fun i => (s i : ℝ))]
  refine lintegral_congr fun y => ?_
  unfold pR1 phi
  simp only [Pi.mul_apply, sub_zero, Pi.add_apply, add_sub_cancel_left, Pi.zero_apply,
    Finset.prod_mul_distrib]
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => dpm_nonneg _ _ _)]
  have : (fun i => (s i : ℝ)) + y = fun i => (s i : ℝ) + y i := rfl
  rw [this]; ring

/-- A change of variable `h = c (s - e)`. -/
lemma lintegral_affine {c : ι → ℝ} (hc : ∀ i, 0 < c i) (s : ι → ℝ) {F : (ι → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ e : ι → ℝ, F (fun i => c i * (s i - e i)) = ENNReal.ofReal (∏ i, (c i)⁻¹) * ∫⁻ h, F h := by
  have hdet : (diagonal c).det ≠ 0 := by
    rw [det_diagonal]; exact (Finset.prod_pos fun i _ => hc i).ne'
  have h1 := lintegral_sub_left_eq_self (μ := (volume : Measure (ι → ℝ)))
    (fun y => F (toLin' (diagonal c) y)) s
  have h2 : ∀ y : ι → ℝ, toLin' (diagonal c) y = fun i => c i * y i := fun y => by
    funext i; rw [toLin'_apply, mulVec_diagonal]
  have h3 : ∫⁻ y, F (toLin' (diagonal c) y) = ∫⁻ h, F h ∂(Measure.map (toLin' (diagonal c)) volume) :=
    (lintegral_map hF (LinearMap.continuous_of_finiteDimensional _).measurable).symm
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, lintegral_smul_measure, det_diagonal,
    abs_of_pos (inv_pos.mpr (Finset.prod_pos fun i _ => hc i)), ← Finset.prod_inv_distrib,
    smul_eq_mul] at h3
  rw [← h3, ← h1]
  simp only [h2, Pi.sub_apply]

/-- The density of the simulated distribution. -/
theorem simLaw_eq {sg a sm : ι → ℝ} (hsg : ∀ i, 0 < sg i) (ha : ∀ i, 0 < a i)
    (hsm : ∀ i, 0 < sm i) :
    simLaw sg a sm = (Measure.count.prod volume).withDensity
      fun x : (ι → ℤ) × (ι → ℝ) =>
        ENNReal.ofReal (∏ i, pS1 (sg i) (a i) (sm i) (x.1 i) (x.2 i)) := by
  have := isMarkov_draw hsm
  have hT : Measurable fun x : (ι → ℝ) × (ι → ℤ) => (rnd x.1 + x.2, hOf sg a (frac x.1) x.2) :=
    ((measurable_rnd.comp measurable_fst).add measurable_snd).prodMk
      ((measurable_hOf sg a).comp ((measurable_frac.comp measurable_fst).prodMk measurable_snd))
  have hφ : Measurable fun x : ι → ℝ => ENNReal.ofReal (phi a (x - 0)) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi _).measurable.comp (by fun_prop))
  set c : ι → ℝ := fun i => sg i ^ 2 / a i ^ 2 with hc
  have hc0 : ∀ i, 0 < c i := fun i => div_pos (pow_pos (hsg i) 2) (pow_pos (ha i) 2)
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_ref (measurable_pS sg a sm) hg, simLaw, lintegral_map hg hT, ejLaw,
    Measure.lintegral_compProd
      (f := fun x : (ι → ℝ) × (ι → ℤ) => g (rnd x.1 + x.2, hOf sg a (frac x.1) x.2)) (hg.comp hT)]
  have inner : ∀ e : ι → ℝ,
      ∫⁻ j, g (rnd e + j, hOf sg a (frac e) j) ∂((drawJ sm).comap frac measurable_frac e) =
        ∑' s : ι → ℤ, g (s, fun i => c i * (s i - e i)) *
          ENNReal.ofReal (∏ i, dpm (sm i) (e i) (s i)) := by
    intro e
    have h1 : D sm e = (D sm (frac e)).map fun z => z + rnd e := by
      rw [← D_add_int]; congr 1; funext i; simp [frac, rnd]
    have h2 : ∫⁻ s, g (s, fun i => c i * (s i - e i)) ∂D sm e =
        ∑' s : ι → ℤ, g (s, fun i => c i * (s i - e i)) *
          ENNReal.ofReal (∏ i, dpm (sm i) (e i) (s i)) := by
      rw [lintegral_countable']; simp only [D_singleton]
    rw [← h2, h1, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
    refine lintegral_congr fun j => ?_
    congr 2
    · exact add_comm _ _
    · funext i; simp only [hOf, frac, rnd, hc, Pi.add_apply]; push_cast; ring
  simp_rw [inner]
  have hterm : ∀ s : ι → ℤ, Measurable fun e : ι → ℝ => g (s, fun i => c i * (s i - e i)) *
      ENNReal.ofReal (∏ i, dpm (sm i) (e i) (s i)) := fun s =>
    (hg.comp (by fun_prop)).mul (ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod _ fun i _ => (measurable_dpm _ _).comp (measurable_pi_apply i)))
  rw [lintegral_tsum fun s => (hterm s).aemeasurable]
  refine tsum_congr fun s => ?_
  rw [Gd_eq_withDensity _ ha, lintegral_withDensity_eq_lintegral_mul _ hφ (hterm s)]
  set F : (ι → ℝ) → ℝ≥0∞ := fun h => ENNReal.ofReal (∏ i, (phi1 (a i) (s i - a i ^ 2 / sg i ^ 2 * h i) *
    dpm (sm i) (s i - a i ^ 2 / sg i ^ 2 * h i) (s i))) * g (s, h) with hF
  have hFm : Measurable F := by
    refine (ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => ?_)).mul
      (hg.comp (by fun_prop))
    exact ((continuous_phi1 _).measurable.comp (by fun_prop)).mul
      ((measurable_dpm _ _).comp (by fun_prop))
  have hback : ∀ (e : ι → ℝ) i, (s i : ℝ) - a i ^ 2 / sg i ^ 2 * (c i * (s i - e i)) = e i := by
    intro e i
    have := (hsg i).ne'; have := (ha i).ne'
    simp only [hc]; field_simp; ring
  have h4 := lintegral_affine hc0 (fun i => (s i : ℝ)) hFm
  rw [← lintegral_const_mul _ hFm] at h4
  calc _ = ∫⁻ e : ι → ℝ, F (fun i => c i * (s i - e i)) := by
        refine lintegral_congr fun e => ?_
        simp only [hF, hback, Pi.mul_apply, sub_zero, phi, Finset.prod_mul_distrib]
        rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (phi1_pos (ha i) _).le)]
        ring
    _ = _ := by
        rw [h4]
        refine lintegral_congr fun h => ?_
        simp only [hF, pS1, hc, inv_div]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => by positivity),
          ← Finset.prod_mul_distrib]

/-- The real and the simulated distribution are within a ratio of each other, both ways. -/
theorem real_near_sim {p sg a sm : ι → ℝ} {α : ℝ} (W : ∀ i, Widths (p i) (sg i) (a i) (sm i))
    (hα : 1 ≤ α) (hsm : ∀ i, α ≤ sm i) :
    realLaw p sg ≤ ENNReal.ofReal (rexp (logBand α (Fintype.card ι))) • simLaw sg a sm ∧
      simLaw sg a sm ≤ ENNReal.ofReal (rexp (logBand α (Fintype.card ι))) • realLaw p sg := by
  rw [realLaw_eq (fun i => (W i).p_pos) (fun i => (W i).sg_pos),
    simLaw_eq (fun i => (W i).sg_pos) (fun i => (W i).a_pos) (fun i => (W i).sm_pos),
    ← withDensity_smul _ (measurable_pS sg a sm), ← withDensity_smul _ (measurable_pR p sg)]
  have he : rexp (logBand α (Fintype.card ι)) = ∏ _i : ι, (1 + delta α) / (1 - delta α) := by
    rw [exp_logBand hα, Finset.prod_const, Finset.card_univ, div_pow]
  constructor
  · refine withDensity_mono (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, he, ← Finset.prod_mul_distrib]
    exact ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀
      (fun i _ => pR1_nonneg (W i).sg_pos _ _) fun i _ => (coord_le (W i) hα (hsm i) _ _).1)
  · refine withDensity_mono (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, he, ← Finset.prod_mul_distrib]
    exact ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀
      (fun i _ => pS1_nonneg (W i).a_pos _ _) fun i _ => (coord_le (W i) hα (hsm i) _ _).2)

end Common.Gauss.OneHint
