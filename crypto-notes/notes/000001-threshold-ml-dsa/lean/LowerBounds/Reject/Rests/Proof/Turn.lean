import LowerBounds.Reject.Rests.Proof.TurnGap
import LowerBounds.Reject.Masked.Proof.EarlyFixed
/-! # Functions that ignore turning subspaces -/
noncomputable section
namespace LowerBounds.Reject.Rests
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.Gap TurnGap
open scoped ENNReal NNReal InnerProductSpace

theorem memLp_of_sq {X : Type} [MeasurableSpace X] {μ : Measure X} {a : X → ℝ} (ha : Measurable a)
    (h : ∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂μ ≠ ∞) : MemLp a 2 μ := by
  rw [memLp_two_iff_integrable_sq ha.aestronglyMeasurable]
  exact ⟨(ha.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).2 h.lt_top⟩

theorem lintegral_sq {X : Type} [MeasurableSpace X] {μ : Measure X} {a : X → ℝ} (h : MemLp a 2 μ) :
    ∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂μ = ENNReal.ofReal (∫ x, a x ^ 2 ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal h.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).symm

theorem apart {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {a : X → ℝ} (ha : Measurable a) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((a x - a y) ^ 2) ∂μ ∂μ ≤ 2 * ∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂μ := by
  by_cases h : ∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂μ = ∞
  · simp [h]
  have h2 := memLp_of_sq ha h
  rw [Early.pairs μ h2, lintegral_sq h2, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (∫ y, a y ∂μ)])

variable {β : Type} [Fintype β]

theorem moved_le (U : Submodule ℝ (Euc β)) {g : Euc β → ℝ} (hg : Measurable g) :
    moved U g ≤ 2 * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂normal β := by
  have h1 : Measurable fun x => ∫⁻ y, ENNReal.ofReal ((g x - g (mix U x y)) ^ 2) ∂normal β :=
    Measurable.lintegral_prod_right' (f := fun p : Euc β × Euc β => ENNReal.ofReal ((g p.1 - g (mix U p.1 p.2)) ^ 2))
      (((hg.comp measurable_fst).sub (hg.comp (measurable_mix U))).pow_const 2).ennreal_ofReal
  rw [moved, ← Early.lintegral_mix U h1, ← Early.lintegral_mix U (H := fun x => ENNReal.ofReal (g x ^ 2))
    (hg.pow_const 2).ennreal_ofReal, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono fun x => ?_
  simp only [Early.mix_mix]
  exact apart (normal β) (hg.comp ((measurable_mix U).comp measurable_prodMk_left))

theorem moved_swap {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] (W : Submodule ℝ (Euc β)) {g : Ω → Euc β → ℝ}
    (hg : Measurable fun p : Ω × Euc β => g p.1 p.2) : ∫⁻ ω, moved W (g ω) ∂μ =
      ∫⁻ p : Euc β × Euc β, ∫⁻ ω, ENNReal.ofReal ((g ω p.1 - g ω (mix W p.1 p.2)) ^ 2) ∂μ ∂(normal β).prod (normal β) := by
  have hm : Measurable fun q : Ω × Euc β × Euc β => ENNReal.ofReal ((g q.1 q.2.1 - g q.1 (mix W q.2.1 q.2.2)) ^ 2) :=
    (((hg.comp (measurable_fst.prodMk measurable_snd.fst)).sub
      (hg.comp (measurable_fst.prodMk ((measurable_mix W).comp measurable_snd)))).pow_const 2).ennreal_ofReal
  rw [← lintegral_lintegral_swap hm.aemeasurable]
  exact lintegral_congr fun ω => (lintegral_prod _ (hm.comp measurable_prodMk_left).aemeasurable).symm

theorem turn_holds : Turn := by
  intro β Ω _ _ μ _ W U f lam hl hl1 hle hU hf h1 hi hg
  have mf : ∀ ω, Measurable (f ω) := fun ω => by have := hf.comp (measurable_prodMk_left (x := ω)); exact this
  have mz : ∀ z, Measurable fun ω => f ω z := fun z => by have := hf.comp (measurable_prodMk_right (y := z)); exact this
  have f2 : ∀ ω, MemLp (f ω) 2 (normal β) := fun ω => memLp_of_sq (mf ω) (ne_top_of_le_ne_top ENNReal.one_ne_top (h1 ω))
  have msq : Measurable fun p : Ω × Euc β => ENNReal.ofReal (f p.1 p.2 ^ 2) := (hf.pow_const 2).ennreal_ofReal
  have tot : ∫⁻ z, ∫⁻ ω, ENNReal.ofReal (f ω z ^ 2) ∂μ ∂normal β ≤ 1 := by
    rw [← lintegral_lintegral_swap msq.aemeasurable]
    exact (lintegral_mono h1).trans (by simp)
  have ae2 : ∀ᵐ z ∂normal β, MemLp (fun ω => f ω z) 2 μ :=
    (ae_lt_top msq.lintegral_prod_left' (ne_top_of_le_ne_top ENNReal.one_ne_top tot)).mono fun z hz =>
      memLp_of_sq (mz z) hz.ne
  set φ : Euc β → ℝ := fun z => ∫ ω, f ω z ∂μ with hφ
  have mφ : Measurable φ := (hf.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have φ2 : MemLp φ 2 (normal β) := memLp_of_sq mφ (ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans
    (lintegral_mono_ae (ae2.mono fun z hz => ?_)) tot))
  swap
  · rw [lintegral_sq hz]
    exact ENNReal.ofReal_le_ofReal (by simpa using Early.sq_mean_le μ hz)
  set P := (normal β).prod (normal β) with hP
  set D : Ω → Euc β × Euc β → ℝ := fun ω p => f ω p.1 - f ω (mix W p.1 p.2) with hD
  have mD : Measurable fun q : Ω × Euc β × Euc β => D q.1 q.2 := (hf.comp (measurable_fst.prodMk measurable_snd.fst)).sub
    (hf.comp (measurable_fst.prodMk ((measurable_mix W).comp measurable_snd)))
  have aeD : ∀ᵐ p ∂P, MemLp (fun ω => D ω p) 2 μ ∧ ∫ ω, D ω p ∂μ = φ p.1 - φ (mix W p.1 p.2) := by
    filter_upwards [preserving_first.quasiMeasurePreserving.ae ae2, (preserving_mixed W).quasiMeasurePreserving.ae ae2]
      with p a b
    exact ⟨a.sub b, integral_sub (a.integrable one_le_two) (b.integrable one_le_two)⟩
  set n : Euc β × Euc β → ℝ := fun p => ∫ ω, D ω p ^ 2 ∂μ with hn
  set v : Euc β × Euc β → ℝ := fun p => (φ p.1 - φ (mix W p.1 p.2)) ^ 2 with hv
  have n0 : ∀ p, 0 ≤ n p := fun p => integral_nonneg fun _ => sq_nonneg _
  have eN : ∫⁻ ω, moved W (f ω) ∂μ = ∫⁻ p, ENNReal.ofReal (n p) ∂P :=
    (moved_swap μ W hf).trans (lintegral_congr_ae (aeD.mono fun p hp => lintegral_sq hp.1))
  have iN : Integrable n P := by
    refine ⟨((mD.pow_const 2).stronglyMeasurable.integral_prod_left' (μ := μ)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ n0)).2 ?_⟩
    rw [← eN]
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => 2) fun ω => (moved_le W (mf ω)).trans ?_) (by simp)
    simpa using mul_le_mul_right (h1 ω) 2
  have vn : ∀ᵐ p ∂P, v p ≤ n p := aeD.mono fun p hp => by simpa [hp.2] using Early.sq_mean_le μ hp.1
  have mv : Measurable v := ((mφ.comp measurable_fst).sub (mφ.comp (measurable_mix W))).pow_const 2
  have iv : Integrable v P := iN.mono' mv.aestronglyMeasurable (vn.mono fun p hp => by
    rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have eV : moved W φ = ENNReal.ofReal (∫ p, v p ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal iv (ae_of_all _ fun _ => sq_nonneg _)]
    exact (lintegral_prod _ mv.ennreal_ofReal.aemeasurable).symm
  have one : ∀ t : ℝ, lam * ∫ p, v p ∂P ≤ (1 - 2 * t) * ∫ p, v p ∂P + t ^ 2 * ∫ p, n p ∂P := fun t => by
    obtain ⟨i1, g1⟩ := gap_mean μ hle hU hg φ2.toLp
    have mg : Measurable fun p : Ω × Euc β => φ p.2 - t * f p.1 p.2 := (mφ.comp measurable_snd).sub (hf.const_mul t)
    have step : ∀ ω, ENNReal.ofReal (‖diff (U ω) φ2.toLp‖ ^ 2) ≤ moved W fun z => φ z - t * f ω z := fun ω => by
      have m1 : Measurable fun z => φ z - t * f ω z := mφ.sub ((mf ω).const_mul t)
      have l1 : MemLp (fun z => φ z - t * f ω z) 2 (normal β) := φ2.sub ((f2 ω).const_mul t)
      rw [moved, lintegral_diff W m1 l1, ← lintegral_diff _ mφ φ2]
      refine le_trans (le_of_eq ?_) ((lintegral_diff (U ω) m1 l1).trans_le (ENNReal.ofReal_le_ofReal (mono_Lp (hle ω) _)))
      simp only [hi, sub_sub_sub_cancel_right]
    have pt : ∀ᵐ p ∂P, (1 - 2 * t) * v p + t ^ 2 * n p = ∫ ω, (φ p.1 - φ (mix W p.1 p.2) - t * D ω p) ^ 2 ∂μ ∧
        MemLp (fun ω => φ p.1 - φ (mix W p.1 p.2) - t * D ω p) 2 μ := aeD.mono fun p hp => by
      refine ⟨?_, (memLp_const _).sub (hp.1.const_mul t)⟩
      have := (Early.quad μ (hp.1.const_mul t) (2 * (φ p.1 - φ (mix W p.1 p.2))) (v p)).2
      rw [integral_const_mul, hp.2, probReal_univ] at this
      simp only [mul_pow, integral_const_mul] at this
      refine Eq.trans (by simp only [hv, hn]; ring) (this.symm.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)))
      simp only [hv]; ring
    have i2 : Integrable (fun p => (1 - 2 * t) * v p + t ^ 2 * n p) P := (iv.const_mul _).add (iN.const_mul _)
    have p0 : 0 ≤ᵐ[P] fun p => (1 - 2 * t) * v p + t ^ 2 * n p := pt.mono fun p hp =>
      le_of_le_of_eq (integral_nonneg fun _ => sq_nonneg _) hp.1.symm
    rw [← integral_const_mul (1 - 2 * t), ← integral_const_mul (t ^ 2), ← integral_add (iv.const_mul _) (iN.const_mul _),
      ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae p0), ENNReal.ofReal_mul hl, ← eV, moved, lintegral_diff W mφ φ2,
      ← ENNReal.ofReal_mul hl, ofReal_integral_eq_lintegral_ofReal i2 p0]
    refine (ENNReal.ofReal_le_ofReal g1).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun _ => sq_nonneg _)]
    refine (lintegral_mono step).trans (le_of_eq ((moved_swap μ W mg).trans (lintegral_congr_ae (pt.mono fun p hp => ?_))))
    simp only [hp.1, ← lintegral_sq hp.2]
    exact lintegral_congr fun ω => by simp only [hD]; congr 2; ring
  have V0 : 0 ≤ ∫ p, v p ∂P := integral_nonneg fun _ => sq_nonneg _
  have N0 : 0 ≤ ∫ p, n p ∂P := integral_nonneg n0
  have key : lam * ∫ p, n p ∂P ≤ ∫ p, n p ∂P - ∫ p, v p ∂P := by
    generalize ∫ p, v p ∂P = V at one V0
    generalize ∫ p, n p ∂P = N at one N0
    have := discrim_le_zero (a := N) (b := -(2 * V)) (c := (1 - lam) * V) fun t => by nlinarith [one t]
    rw [discrim] at this
    rcases V0.eq_or_lt with rfl | hV
    · nlinarith
    · exact le_of_mul_le_mul_left (by nlinarith) hV
  have m2 : Measurable fun p : (Ω × Ω) × Euc β => f p.1.1 p.2 - f p.1.2 p.2 :=
    (hf.comp (measurable_fst.fst.prodMk measurable_snd)).sub (hf.comp (measurable_fst.snd.prodMk measurable_snd))
  have two : ENNReal.ofReal (2 * (∫ p, n p ∂P - ∫ p, v p ∂P)) =
      ∫⁻ q : Ω × Ω, moved W (fun z => f q.1 z - f q.2 z) ∂μ.prod μ := by
    have i3 : Integrable (fun p => 2 * (n p - v p)) P := (iN.sub iv).const_mul _
    rw [moved_swap (μ.prod μ) W m2, ← integral_sub iN iv, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal i3 (vn.mono fun p hp => by simp only [Pi.zero_apply]; linarith)]
    refine lintegral_congr_ae (aeD.mono fun p hp => ?_)
    have mp : Measurable fun ω => D ω p := by have := mD.comp (measurable_prodMk_right (y := p)); exact this
    have := Early.pairs μ hp.1
    rw [hp.2, ← lintegral_prod (fun q : Ω × Ω => ENNReal.ofReal ((D q.1 p - D q.2 p) ^ 2))
      (((mp.comp measurable_fst).sub (mp.comp measurable_snd)).pow_const 2).ennreal_ofReal.aemeasurable] at this
    refine this.symm.trans (lintegral_congr fun q => ?_)
    simp only [hD]; congr 2; ring
  rw [eN, ← ofReal_integral_eq_lintegral_ofReal iN (ae_of_all _ n0), ← ENNReal.ofReal_mul hl,
    ← ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal 2) (by simp) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul zero_le_two, ← lintegral_prod _ (m2.pow_const 2).ennreal_ofReal.lintegral_prod_right'.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (ENNReal.ofReal_le_ofReal (by linarith)).trans (two.trans_le (lintegral_mono fun q => ?_))
  rw [ENNReal.ofReal_ofNat]
  exact moved_le W ((mf _).sub (mf _))

end LowerBounds.Reject.Rests
