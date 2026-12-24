import Rime.Proof.Lemmas.Hints.Round

open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Hints.H3d

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Widths (p sg a sm : ℝ) : Prop where
  p_pos : 0 < p
  sg_pos : 0 < sg
  a_pos : 0 < a
  sm_pos : 0 < sm
  inv : 1 / a ^ 2 = 1 / p ^ 2 + 1 / sg ^ 2
  sm_sq : sm ^ 2 = p ^ 2 - a ^ 2

namespace Widths
variable {p sg a sm : ℝ} (W : Widths p sg a sm)
include W

lemma a_sq : a ^ 2 = p ^ 2 * sg ^ 2 / (p ^ 2 + sg ^ 2) := by
  have := W.p_pos; have := W.sg_pos; have := W.a_pos
  have h := W.inv
  field_simp at h ⊢
  linarith

theorem sm_sq' : sm ^ 2 = p ^ 4 / (p ^ 2 + sg ^ 2) := by
  have := W.p_pos; have := W.sg_pos
  rw [W.sm_sq, W.a_sq]; field_simp; ring

theorem sg_mul_sm : sg * sm = a * p := by
  have := W.p_pos; have := W.sg_pos; have := W.a_pos; have := W.sm_pos
  have h : (sg * sm) ^ 2 = (a * p) ^ 2 := by
    rw [mul_pow, mul_pow, W.sm_sq', W.a_sq]; field_simp
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h

theorem sm_le_p : sm ≤ p := by
  have h := W.sm_sq
  have := W.p_pos; have := W.sm_pos
  nlinarith [sq_nonneg a]

theorem square (s h : ℝ) :
    s ^ 2 / p ^ 2 + (h - s) ^ 2 / sg ^ 2 =
      (s - a ^ 2 / sg ^ 2 * h) ^ 2 / a ^ 2 + (a ^ 2 / sg ^ 2 * h) ^ 2 / sm ^ 2 := by
  have := W.p_pos; have := W.sg_pos
  rw [W.sm_sq', W.a_sq]; field_simp; ring

lemma rho_mul (s h : ℝ) :
    rho p s * rho sg (h - s) = rho a (s - a ^ 2 / sg ^ 2 * h) * rho sm (a ^ 2 / sg ^ 2 * h) := by
  unfold rho
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have h1 := W.square s h
  have e : ∀ x y : ℝ, -x ^ 2 / (2 * y ^ 2) = -(1 / 2) * (x ^ 2 / y ^ 2) := fun x y => by ring
  rw [e, e, e, e]; linarith

end Widths

noncomputable def pR1 (p sg : ℝ) (s : ℤ) (h : ℝ) : ℝ := dpm p 0 s * phi1 sg (h - s)

noncomputable def pS1 (sg a sm : ℝ) (s : ℤ) (h : ℝ) : ℝ :=
  a ^ 2 / sg ^ 2 * (phi1 a (s - a ^ 2 / sg ^ 2 * h) * dpm sm (s - a ^ 2 / sg ^ 2 * h) s)

lemma pR1_nonneg {p sg : ℝ} (hsg : 0 < sg) (s : ℤ) (h : ℝ) : 0 ≤ pR1 p sg s h :=
  mul_nonneg (dpm_nonneg _ _ _) (phi1_pos hsg _).le

lemma pS1_nonneg {sg a sm : ℝ} (ha : 0 < a) (s : ℤ) (h : ℝ) : 0 ≤ pS1 sg a sm s h :=
  mul_nonneg (by positivity) (mul_nonneg (phi1_pos ha _).le (dpm_nonneg _ _ _))

theorem ratio_exact {p sg a sm : ℝ} (W : Widths p sg a sm) (s : ℤ) (h : ℝ) :
    pR1 p sg s h =
      sg * theta sm (s - a ^ 2 / sg ^ 2 * h) / (a * theta p 0) * pS1 sg a sm s h := by
  have := W.p_pos; have := W.sg_pos; have := W.a_pos; have := W.sm_pos
  have h1 := theta_pos W.p_pos 0
  have h2 := theta_pos W.sm_pos (s - a ^ 2 / sg ^ 2 * h)
  have h3 := W.rho_mul s h
  have h4 : 0 < √(2 * π) := by positivity
  unfold pR1 pS1 dpm phi1
  rw [sub_zero, sub_sub_cancel]
  generalize theta sm (s - a ^ 2 / sg ^ 2 * h) = t at *
  generalize rho a (s - a ^ 2 / sg ^ 2 * h) = x at *
  generalize rho sm (a ^ 2 / sg ^ 2 * h) = y at *
  rw [div_mul_div_comm, h3]
  field_simp

theorem ratio_mem {p sg a sm α : ℝ} (W : Widths p sg a sm) (hα : 1 ≤ α) (hsm : α ≤ sm) (u : ℝ) :
    sg * theta sm u / (a * theta p 0) ∈
      Set.Icc ((1 - delta α) / (1 + delta α)) ((1 + delta α) / (1 - delta α)) := by
  have := W.p_pos; have := W.sg_pos; have := W.a_pos; have := W.sm_pos
  have hα0 : 0 < α := by linarith
  have h1 := theta_mem hα0 hsm u
  have h2 := theta_mem hα0 (hsm.trans W.sm_le_p) 0
  have h3 := theta_pos W.p_pos 0
  have h4 : 0 < √(2 * π) := by positivity
  have hp := one_add_delta_pos α
  have hq := one_sub_delta_pos hα
  have key := W.sg_mul_sm
  constructor
  · calc (1 - delta α) / (1 + delta α)
        = sg * (sm * √(2 * π) * (1 - delta α)) / (a * (p * √(2 * π) * (1 + delta α))) := by
          rw [← mul_assoc, ← mul_assoc, key]; field_simp
      _ ≤ sg * theta sm u / (a * theta p 0) := by
          have h5 := theta_pos W.sm_pos u
          gcongr; exacts [h1.1, h2.2]
  · calc sg * theta sm u / (a * theta p 0)
        ≤ sg * (sm * √(2 * π) * (1 + delta α)) / (a * (p * √(2 * π) * (1 - delta α))) := by
          gcongr; exacts [h1.2, h2.1]
      _ = (1 + delta α) / (1 - delta α) := by
          rw [← mul_assoc, ← mul_assoc, key]; field_simp

lemma coord_le {p sg a sm α : ℝ} (W : Widths p sg a sm) (hα : 1 ≤ α) (hsm : α ≤ sm) (s : ℤ) (h : ℝ) :
    pR1 p sg s h ≤ (1 + delta α) / (1 - delta α) * pS1 sg a sm s h ∧
      pS1 sg a sm s h ≤ (1 + delta α) / (1 - delta α) * pR1 p sg s h := by
  have hr := ratio_mem W hα hsm (s - a ^ 2 / sg ^ 2 * h)
  have h0 := pS1_nonneg (sg := sg) (sm := sm) W.a_pos s h
  have hp := one_add_delta_pos α
  have hq := one_sub_delta_pos hα
  rw [ratio_exact W]
  refine ⟨mul_le_mul_of_nonneg_right hr.2 h0, ?_⟩
  calc pS1 sg a sm s h
      = (1 + delta α) / (1 - delta α) * ((1 - delta α) / (1 + delta α) * pS1 sg a sm s h) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr.1 h0) (div_pos hp hq).le

noncomputable def realLaw (p sg : ι → ℝ) : Measure ((ι → ℤ) × (ι → ℝ)) :=
  ((D p 0).prod (Gd 0 sg)).map fun x => (x.1, fun i => x.1 i + x.2 i)

noncomputable def rnd (e : ι → ℝ) : ι → ℤ := fun i => round (e i)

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

noncomputable def drawJ (sm : ι → ℝ) : Kernel (ι → ℝ) (ι → ℤ) where
  toFun f := D sm f
  measurable' := measurable_D sm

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

noncomputable def ejLaw (a sm : ι → ℝ) : Measure ((ι → ℝ) × (ι → ℤ)) :=
  Gd 0 a ⊗ₘ (drawJ sm).comap frac measurable_frac

noncomputable def simLaw (sg a sm : ι → ℝ) : Measure ((ι → ℤ) × (ι → ℝ)) :=
  (ejLaw a sm).map fun x => (rnd x.1 + x.2, hOf sg a (frac x.1) x.2)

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

theorem H3_within {p sg a sm : ι → ℝ} {α : ℝ} (W : ∀ i, Widths (p i) (sg i) (a i) (sm i))
    (hα : 1 ≤ α) (hsm : ∀ i, α ≤ sm i) :
    realLaw p sg ≤ ENNReal.ofReal (rexp (r0 α (Fintype.card ι))) • simLaw sg a sm ∧
      simLaw sg a sm ≤ ENNReal.ofReal (rexp (r0 α (Fintype.card ι))) • realLaw p sg := by
  rw [realLaw_eq (fun i => (W i).p_pos) (fun i => (W i).sg_pos),
    simLaw_eq (fun i => (W i).sg_pos) (fun i => (W i).a_pos) (fun i => (W i).sm_pos),
    ← withDensity_smul _ (measurable_pS sg a sm), ← withDensity_smul _ (measurable_pR p sg)]
  have he : rexp (r0 α (Fintype.card ι)) = ∏ _i : ι, (1 + delta α) / (1 - delta α) := by
    rw [exp_r0 hα, Finset.prod_const, Finset.card_univ, div_pow]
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

section Map
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [Countable G] [MeasurableSingletonClass G]

noncomputable def mapK (Abar : (ι → ℤ) →+ G) (sg a sm : ι → ℝ) (x : (ι → ℝ) × G) :
    Measure (G × (ι → ℝ)) :=
  (D sm x.1).map fun j => (x.2 + Abar j, hOf sg a x.1 j)

lemma measurable_out (Abar : (ι → ℤ) →+ G) (sg a : ι → ℝ) :
    Measurable fun y : ((ι → ℝ) × G) × (ι → ℤ) => (y.1.2 + Abar y.2, hOf sg a y.1.1 y.2) := by
  refine Measurable.prodMk ?_
    ((measurable_hOf sg a).comp (measurable_fst.fst.prodMk measurable_snd))
  exact (measurable_of_countable fun z : G × (ι → ℤ) => z.1 + Abar z.2).comp
    (measurable_fst.snd.prodMk measurable_snd)

lemma lintegral_mapK (Abar : (ι → ℤ) →+ G) (sg a sm : ι → ℝ) (x : (ι → ℝ) × G)
    {g : G × (ι → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂mapK Abar sg a sm x = ∫⁻ j, g (x.2 + Abar j, hOf sg a x.1 j) ∂D sm x.1 :=
  lintegral_map hg (measurable_of_countable _)

lemma measurable_mapK (Abar : (ι → ℤ) →+ G) (sg a : ι → ℝ) {sm : ι → ℝ} (hsm : ∀ i, 0 < sm i) :
    Measurable (mapK Abar sg a sm) := by
  have := isMarkov_draw hsm
  refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
  have hfst : Measurable (Prod.fst : (ι → ℝ) × G → ι → ℝ) := measurable_fst
  have h1 : ∀ x, mapK Abar sg a sm x t = ∫⁻ j, t.indicator 1 (x.2 + Abar j, hOf sg a x.1 j)
      ∂((drawJ sm).comap Prod.fst hfst x) := fun x => by
    rw [← lintegral_indicator_one ht, lintegral_mapK _ _ _ _ _ (measurable_one.indicator ht)]
    rfl
  simp_rw [h1]
  exact Measurable.lintegral_kernel_prod_right'
    (f := fun y : ((ι → ℝ) × G) × (ι → ℤ) =>
      t.indicator (1 : G × (ι → ℝ) → ℝ≥0∞) (y.1.2 + Abar y.2, hOf sg a y.1.1 y.2))
    ((measurable_one.indicator ht).comp (measurable_out Abar sg a))

noncomputable def inReal (Abar : (ι → ℤ) →+ G) (a : ι → ℝ) : Measure ((ι → ℝ) × G) :=
  (Gd 0 a).map fun e => (frac e, Abar (rnd e))

noncomputable def inIdeal (U : Measure G) (a : ι → ℝ) : Measure ((ι → ℝ) × G) :=
  ((Gd 0 a).map frac).prod U

lemma measurable_sim (sg a : ι → ℝ) :
    Measurable fun x : (ι → ℝ) × (ι → ℤ) => (rnd x.1 + x.2, hOf sg a (frac x.1) x.2) :=
  ((measurable_rnd.comp measurable_fst).add measurable_snd).prodMk
    ((measurable_hOf sg a).comp ((measurable_frac.comp measurable_fst).prodMk measurable_snd))

lemma lintegral_simLaw (sg a : ι → ℝ) {sm : ι → ℝ} (hsm : ∀ i, 0 < sm i)
    {g : (ι → ℤ) × (ι → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂simLaw sg a sm =
      ∫⁻ e, ∫⁻ j, g (rnd e + j, hOf sg a (frac e) j) ∂D sm (frac e) ∂Gd 0 a := by
  have := isMarkov_draw hsm
  rw [simLaw, lintegral_map hg (measurable_sim sg a), ejLaw,
    Measure.lintegral_compProd
      (f := fun x : (ι → ℝ) × (ι → ℤ) => g (rnd x.1 + x.2, hOf sg a (frac x.1) x.2))
      (hg.comp (measurable_sim sg a))]
  rfl

theorem map_real (Abar : (ι → ℤ) →+ G) (sg a : ι → ℝ) {sm : ι → ℝ} (hsm : ∀ i, 0 < sm i) :
    (inReal Abar a).bind (mapK Abar sg a sm) = (simLaw sg a sm).map (Prod.map Abar id) := by
  have hA : Measurable (Prod.map Abar (id : (ι → ℝ) → ι → ℝ)) :=
    (measurable_of_countable _).prodMap measurable_id
  have hin : Measurable fun e : ι → ℝ => (frac e, Abar (rnd e)) :=
    measurable_frac.prodMk ((measurable_of_countable Abar).comp measurable_rnd)
  have hK := measurable_mapK Abar sg a hsm
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [Measure.lintegral_bind hK.aemeasurable hg.aemeasurable, lintegral_map hg hA,
    lintegral_simLaw sg a hsm (g := fun x => g (Prod.map Abar id x)) (hg.comp hA), inReal,
    lintegral_map (f := fun x => ∫⁻ y, g y ∂mapK Abar sg a sm x)
      ((Measure.measurable_lintegral hg).comp hK) hin]
  refine lintegral_congr fun e => ?_
  rw [lintegral_mapK _ _ _ _ _ hg]
  simp only [Prod.map, map_add, id]

theorem H3_real {p sg a sm : ι → ℝ} {α : ℝ} (Abar : (ι → ℤ) →+ G)
    (W : ∀ i, Widths (p i) (sg i) (a i) (sm i)) (hα : 1 ≤ α) (hsm : ∀ i, α ≤ sm i) :
    (realLaw p sg).map (Prod.map Abar id) ≤
        ENNReal.ofReal (rexp (r0 α (Fintype.card ι))) • (inReal Abar a).bind (mapK Abar sg a sm) ∧
      (inReal Abar a).bind (mapK Abar sg a sm) ≤
        ENNReal.ofReal (rexp (r0 α (Fintype.card ι))) • (realLaw p sg).map (Prod.map Abar id) := by
  have hA : Measurable (Prod.map Abar (id : (ι → ℝ) → ι → ℝ)) :=
    (measurable_of_countable _).prodMap measurable_id
  rw [map_real Abar sg a fun i => (W i).sm_pos, ← Measure.map_smul _ hA.aemeasurable, ← Measure.map_smul _ hA.aemeasurable]
  exact ⟨Measure.map_mono (H3_within W hα hsm).1 hA, Measure.map_mono (H3_within W hα hsm).2 hA⟩

theorem map_ideal (Abar : (ι → ℤ) →+ G) (U : Measure G) [IsProbabilityMeasure U]
    [U.IsAddRightInvariant] (sg a : ι → ℝ) {sm : ι → ℝ} (hsm : ∀ i, 0 < sm i) :
    (inIdeal U a).bind (mapK Abar sg a sm) = U.prod ((simLaw sg a sm).map Prod.snd) := by
  have := isMarkov_draw hsm
  have : IsProbabilityMeasure (ejLaw a sm) := by unfold ejLaw; infer_instance
  have : IsProbabilityMeasure (simLaw sg a sm) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sim sg a).aemeasurable).2 inferInstance
  have hK := measurable_mapK Abar sg a hsm
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hg2 : Measurable fun h : ι → ℝ => ∫⁻ b, g (b, h) ∂U := hg.lintegral_prod_left'
  have hI : Measurable fun x => ∫⁻ y, g y ∂mapK Abar sg a sm x :=
    (Measure.measurable_lintegral hg).comp hK
  rw [Measure.lintegral_bind hK.aemeasurable hg.aemeasurable,
    lintegral_prod_symm' _ hg, lintegral_map hg2 measurable_snd,
    lintegral_simLaw sg a hsm (g := fun x => ∫⁻ b, g (b, x.2) ∂U) (hg2.comp measurable_snd),
    inIdeal, lintegral_prod _ hI.aemeasurable,
    lintegral_map (f := fun f => ∫⁻ b, ∫⁻ y, g y ∂mapK Abar sg a sm (f, b) ∂U)
      hI.lintegral_prod_right' measurable_frac]
  refine lintegral_congr fun e => ?_
  simp_rw [lintegral_mapK _ _ _ _ _ hg]
  have := isProbabilityMeasure_D hsm (frac e)
  rw [lintegral_lintegral_swap (measurable_of_countable _).aemeasurable]
  refine lintegral_congr fun j => ?_
  exact lintegral_add_right_eq_self (fun b => g (b, hOf sg a (frac e) j)) (Abar j)

end Map

end Rime.Lemmas.Hints.H3d
