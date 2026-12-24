import Graupel.Proof.Rejection.BlockSpec
import Graupel.Proof.Rejection.LpSpec
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Nat

namespace Mldsa.LawG

namespace LawGLpMarg

lemma nrm_eq {α : Type} [MeasurableSpace α] {μ : Measure α} {p : ℝ} (hp : 0 < p) {g : α → ℝ}
    (hg : AEStronglyMeasurable g μ) : nrm μ p g = (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
  rw [toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by simpa using hp) ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp.le, nrm, one_div]
  simp [Real.norm_eq_abs]

lemma core {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure Y) (ν : Measure Z)
    [SFinite ν] {p : ℝ} (hp : 0 < p) {F : Y → ℝ} {H : Y × Z → ℝ} (hFm : AEStronglyMeasurable F μ)
    (hH : Measurable H) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hF : ∀ y, ‖F y‖ₑ ≤ c * eLpNorm (fun z => H (y, z)) (ENNReal.ofReal p) ν) :
    eLpNorm F (ENNReal.ofReal p) μ ≤ c * eLpNorm H (ENNReal.ofReal p) (μ.prod ν) := by
  have h0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hs : ∀ y, AEStronglyMeasurable (fun z => H (y, z)) ν := fun y =>
    (hH.comp measurable_prodMk_left).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top hFm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top hH.aestronglyMeasurable]
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top (hs _),
    ENNReal.toReal_ofReal hp.le] at hF ⊢
  have hm : Measurable fun q : Y × Z => ‖H q‖ₑ ^ p := hH.enorm.pow_const p
  rw [lintegral_prod _ hm.aemeasurable]
  have h1 : ∀ y, ‖F y‖ₑ ^ p ≤ c ^ p * ∫⁻ z, ‖H (y, z)‖ₑ ^ p ∂ν := by
    intro y
    have := ENNReal.rpow_le_rpow (hF y) hp.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
      ENNReal.rpow_one] at this
  calc (∫⁻ y, ‖F y‖ₑ ^ p ∂μ) ^ (1 / p)
      ≤ (c ^ p * ∫⁻ y, ∫⁻ z, ‖H (y, z)‖ₑ ^ p ∂ν ∂μ) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le hc)]
        exact lintegral_mono h1
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma measurable_pw (I : Finset ι) :
    Measurable fun q : (ι → ℝ) × (ι → ℝ) => I.piecewise q.2 q.1 := by
  refine Measurable.of_eval fun a => ?_
  by_cases ha : a ∈ I
  · simp only [Finset.piecewise_eq_of_mem _ _ _ ha]; fun_prop
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ ha]; fun_prop

lemma mp_pw (I : Finset ι) :
    MeasurePreserving (fun q : (ι → ℝ) × (ι → ℝ) => I.piecewise q.2 q.1) ((gaussian ι).prod (gaussian ι)) (gaussian ι) := by
  refine ⟨measurable_pw I, ?_⟩
  unfold gaussian
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_pw I) (MeasurableSet.univ_pi hs)]
  have : (fun q : (ι → ℝ) × (ι → ℝ) => I.piecewise q.2 q.1) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun a => if a ∈ I then Set.univ else s a) ×ˢ
        (Set.univ.pi fun a => if a ∈ I then s a else Set.univ) := by
    ext ⟨y, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_prod]
    constructor
    · intro H
      constructor <;> intro a <;> have := H a <;> by_cases ha : a ∈ I <;> simp_all [Finset.piecewise]
    · rintro ⟨H1, H2⟩ a
      have h1 := H1 a
      have h2 := H2 a
      by_cases ha : a ∈ I <;> simp_all [Finset.piecewise]
  rw [this, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases ha : a ∈ I <;> simp [ha]

lemma measurable_wmarg (I : Finset ι) {W g : (ι → ℝ) → ℝ} (hW : Measurable W) (hg : Measurable g) :
    Measurable (wmarg I W g) := by
  have hm : Measurable fun q : (ι → ℝ) × (ι → ℝ) => W q.2 * g (I.piecewise q.2 q.1) :=
    (hW.comp measurable_snd).mul (hg.comp (measurable_pw I))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := gaussian ι)).measurable

lemma finish (I : Finset ι) {p : ℝ} (hp : 0 < p) {F g : (ι → ℝ) → ℝ} (hFm : Measurable F)
    (hg : Measurable g) (hgp : MemLp g (ENNReal.ofReal p) (gaussian ι)) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hF : ∀ y, ‖F y‖ₑ ≤ c * eLpNorm (fun z => g (I.piecewise z y)) (ENNReal.ofReal p) (gaussian ι)) :
    MemLp F (ENNReal.ofReal p) (gaussian ι) ∧ nrm (gaussian ι) p F ≤ c.toReal * nrm (gaussian ι) p g := by
  have h := core (gaussian ι) (gaussian ι) hp (F := F) (H := g ∘ fun q => I.piecewise q.2 q.1)
    hFm.aestronglyMeasurable (hg.comp (measurable_pw I)) hc hF
  rw [eLpNorm_comp_measurePreserving hgp.aestronglyMeasurable (mp_pw I)] at h
  have hfin : c * eLpNorm g (ENNReal.ofReal p) (gaussian ι) ≠ ⊤ := ENNReal.mul_ne_top hc hgp.eLpNorm_lt_top.ne
  refine ⟨h.trans_lt hfin.lt_top, ?_⟩
  rw [nrm_eq hp hFm.aestronglyMeasurable, nrm_eq hp hgp.aestronglyMeasurable, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hfin h

lemma measurable_sec (I : Finset ι) {g : (ι → ℝ) → ℝ} (hg : Measurable g) (y : ι → ℝ) :
    Measurable fun z => g (I.piecewise z y) :=
  hg.comp ((measurable_pw I).comp (measurable_prodMk_left (x := y)))

end LawGLpMarg

open Mldsa.LawG.LawGLpMarg

theorem margSpec : MargSpec := by
  intro ι _ _ I p hp g hg hgp
  have hm : Measurable (marg I g) := measurable_wmarg I measurable_const hg
  have h := finish I (by linarith : (0 : ℝ) < p) hm hg hgp (c := 1) ENNReal.one_ne_top fun y => by
    rw [one_mul]
    simp only [marg, wmarg, one_mul]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm (measurable_sec I hg y).aestronglyMeasurable]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by simpa using hp)
  exact ⟨hm, h.1, by simpa using h.2⟩

theorem wmargSpec : WMargSpec := by
  intro ι _ _ I p hp W g hW hW2 hg hgp
  have hm : Measurable (wmarg I W g) := measurable_wmarg I hW hg
  have h := finish I (by linarith : (0 : ℝ) < p) hm hg hgp (c := eLpNorm W 2 (gaussian ι)) hW2.eLpNorm_lt_top.ne fun y => by
    simp only [wmarg]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hs := (measurable_sec I hg y).aestronglyMeasurable (μ := gaussian ι)
    rw [← eLpNorm_one_eq_lintegral_enorm (f := fun z => W z * g (I.piecewise z y))
      (hW.aestronglyMeasurable.mul hs)]
    have h1 := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hW.aestronglyMeasurable hs
    refine le_trans h1 ?_
    gcongr
    refine eLpNorm_le_eLpNorm_of_exponent_le ?_
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp
  refine ⟨hm, h.1, ?_⟩
  rw [nrm_eq two_pos hW2.aestronglyMeasurable, ENNReal.ofReal_ofNat]
  exact h.2

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma marg_apply (T : Finset ι) (g : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    marg T g y = ∫ z, g (T.piecewise z y) ∂gaussian ι := by simp [marg, wmarg]

theorem mg_eq_marg (T : Finset ι) (g : (ι → ℝ) → ℝ) : mg T g = marg T g := by
  funext y
  rw [marg_apply]
  rfl

theorem measurePreserving_merge (T : Finset ι) :
    MeasurePreserving (fun q : (ι → ℝ) × (ι → ℝ) => merge T q.1 q.2) ((gaussian ι).prod (gaussian ι)) (gaussian ι) :=
  mp_pw T

theorem marg_mul_eq (T : Finset ι) {W : (ι → ℝ) → ℝ} (hT : ∀ z y, W (T.piecewise z y) = W z)
    (G : (ι → ℝ) → ℝ) : marg T (fun y => W y * G y) = wmarg T W G := by
  funext y
  simp [marg, wmarg, hT]

theorem marg_mul_le (T : Finset ι) {p : ℝ} (hp : 2 ≤ p) {W G : (ι → ℝ) → ℝ}
    (hT : ∀ z y, W (T.piecewise z y) = W z) (hW : Measurable W) (hW2 : MemLp W 2 (gaussian ι))
    (hG : Measurable G) (hGp : MemLp G (ENNReal.ofReal p) (gaussian ι)) :
    Measurable (marg T fun y => W y * G y) ∧
      MemLp (marg T fun y => W y * G y) (ENNReal.ofReal p) (gaussian ι) ∧
      nrm (gaussian ι) p (marg T fun y => W y * G y) ≤ nrm (gaussian ι) 2 W * nrm (gaussian ι) p G := by
  rw [marg_mul_eq T hT]
  exact wmargSpec ι T p hp W G hW hW2 hG hGp

theorem mg_mul_le (T : Finset ι) {p : ℝ} (hp : 2 ≤ p) {W G : (ι → ℝ) → ℝ}
    (hT : ∀ y y', (∀ a ∈ T, y a = y' a) → W y = W y') (hW : Measurable W) (hW2 : MemLp W 2 (gaussian ι))
    (hG : Measurable G) (hGp : MemLp G (ENNReal.ofReal p) (gaussian ι)) :
    Measurable (mg T fun y => W y * G y) ∧
      MemLp (mg T fun y => W y * G y) (ENNReal.ofReal p) (gaussian ι) ∧
      nrm (gaussian ι) p (mg T fun y => W y * G y) ≤ nrm (gaussian ι) 2 W * nrm (gaussian ι) p G := by
  rw [mg_eq_marg]
  exact marg_mul_le T hp (fun z y => hT _ _ fun a ha => Finset.piecewise_eq_of_mem _ _ _ ha)
    hW hW2 hG hGp

theorem mg_le (T : Finset ι) {p : ℝ} (hp : 1 ≤ p) {G : (ι → ℝ) → ℝ} (hG : Measurable G)
    (hGp : MemLp G (ENNReal.ofReal p) (gaussian ι)) :
    Measurable (mg T G) ∧ MemLp (mg T G) (ENNReal.ofReal p) (gaussian ι) ∧
      nrm (gaussian ι) p (mg T G) ≤ nrm (gaussian ι) p G := by
  rw [mg_eq_marg]
  exact margSpec ι T p hp G hG hGp

theorem marg_const_mul (T : Finset ι) (c : ℝ) (g : (ι → ℝ) → ℝ) :
    marg T (fun y => c * g y) = fun y => c * marg T g y := by
  funext y
  simp [marg_apply, integral_const_mul]

theorem ae_integrable_sec (T : Finset ι) {g : (ι → ℝ) → ℝ} (hg : Integrable g (gaussian ι)) :
    ∀ᵐ y ∂gaussian ι, Integrable (fun z => g (T.piecewise z y)) (gaussian ι) :=
  ((mp_pw T).integrable_comp_of_integrable hg).prod_right_ae

theorem marg_add (T : Finset ι) {f g : (ι → ℝ) → ℝ} (hf : Integrable f (gaussian ι))
    (hg : Integrable g (gaussian ι)) :
    marg T (fun y => f y + g y) =ᵐ[gaussian ι] fun y => marg T f y + marg T g y := by
  filter_upwards [ae_integrable_sec T hf, ae_integrable_sec T hg] with y h1 h2
  simp only [marg_apply]
  exact integral_add h1 h2

theorem marg_sub (T : Finset ι) {f g : (ι → ℝ) → ℝ} (hf : Integrable f (gaussian ι))
    (hg : Integrable g (gaussian ι)) :
    marg T (fun y => f y - g y) =ᵐ[gaussian ι] fun y => marg T f y - marg T g y := by
  filter_upwards [ae_integrable_sec T hf, ae_integrable_sec T hg] with y h1 h2
  simp only [marg_apply]
  exact integral_sub h1 h2

end

end Mldsa.LawG
