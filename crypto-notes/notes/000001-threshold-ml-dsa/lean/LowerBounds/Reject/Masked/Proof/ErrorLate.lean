import LowerBounds.Reject.Masked.Proof.ErrorLateMean
import LowerBounds.Reject.Masked.Proof.ErrorLateView
import LowerBounds.Reject.Masked.Proof.Sound
/-! # The errors against all coalitions -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory Real Finset Function
open LowerBounds.Reject.Gauss (Vec hell)
open scoped ENNReal InnerProductSpace

namespace ErrorLate

/-- Resampling a part of the hidden values keeps the measure on views and hidden values. -/
theorem preserving_resample {W α : Type} [MeasurableSpace W] [Fintype α] (ν : Measure W) [SFinite ν]
    (U : Submodule ℝ (Euc α)) : MeasurePreserving (fun p : (W × Euc α) × Euc α => (p.1.1, mix U p.1.2 p.2))
      ((ν.prod (normal α)).prod (normal α)) (ν.prod (normal α)) :=
  ((MeasurePreserving.id ν).prod (measurePreserving_fst.comp (preserving_mix U))).comp
    (measurePreserving_prodAssoc ν (normal α) (normal α))

theorem enorm_sqrt_sq {a : ℝ≥0∞} (ha : a ≠ ∞) : ‖√a.toReal‖ₑ ^ 2 = a := by
  rw [Real.enorm_of_nonneg (sqrt_nonneg _), ← ENNReal.ofReal_pow (sqrt_nonneg _), sq_sqrt ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ha]

theorem enorm_hell (a b : ℝ) : ‖√a - √b‖ₑ ^ 2 = ENNReal.ofReal (hell a b) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs, hell]

theorem half_le {a : ℝ≥0∞} {b : ℝ} (hb : 0 ≤ b) (h : a ≤ ENNReal.ofReal (b ^ 2)) : a ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal b := by
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_pow hb, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num

end ErrorLate

open ErrorLate

theorem frameLate_of (hP : PassSame) : FrameLate := by
  intro T R n M L D ι _ _ _ S X Ξ τ ε hS hX hΞ hε hk J f a b hf hV h0 ha hb hA hB
  obtain ⟨G, hG, herr⟩ := hk J
  obtain ⟨i, hi⟩ := (hX.1 J).1
  have := hS.1
  change ∀ d z z' g, z - z' ∈ ((frame S X Ξ).V (X.level J))ᗮ → f d z g = f d z' g at hV
  change _ ≤ √(ε * (frame S X Ξ).pass.toReal) * (a + b)
  rw [hP _ _ _ _ _ _ _ S X Ξ τ hS]
  have hdata : (frame S X Ξ).data = S.data := rfl
  rw [hdata] at hA hB ⊢
  generalize hU : (frame S X Ξ).U J = U at h0 hB
  have hmem : ∀ g y, g - mix U g y ∈ (frame S X Ξ).U J := fun g y => hU ▸ sub_mix_mem U g y
  have mf : ∀ {Z : Type} [MeasurableSpace Z] {d : Z → D} {z : Z → Euc (Fin T × (Fin R × Fin n))}
      {g : Z → Euc ((Fin M ⊕ ι) × (Fin R × Fin n))}, Measurable d → Measurable z → Measurable g →
      Measurable fun ω => f (d ω) (z ω) (g ω) := fun hd hz hg => by
    have := hf.comp (hd.prodMk (hz.prodMk hg))
    exact this
  let Ω := (D × (Fin T → Vec R n) × Vec R n) × Euc ((Fin M ⊕ ι) × (Fin R × Fin n))
  let F : Ω → ℝ≥0∞ := fun ω => View.dens S (X.miss J) i ω.1.1 (S.hiddenOf ω.2) ω.1.2.1 ω.1.2.2
  let φ : Ω → ℝ := fun ω => f ω.1.1 (seen S X Ξ (X.miss J) i ω.1.1 ω.1.2.1 ω.1.2.2 ω.2) ω.2
  let σ : Ω → ℝ := fun ω => G (ω.1.1, off (X.lack J) (S.hiddenOf ω.2), ω.1.2.1, ω.1.2.2)
  have mF : Measurable F :=
    meas_view hS _ i measurable_fst.fst measurable_fst.snd.fst measurable_fst.snd.snd measurable_snd
  have mφ : Measurable φ := mf measurable_fst.fst
    (meas_seen hS _ i measurable_fst.fst measurable_fst.snd.fst measurable_fst.snd.snd measurable_snd) measurable_snd
  have mσ : Measurable σ := hG.comp (measurable_fst.fst.prodMk (((View.measurable_off _).comp
    (S.preserving_hiddenOf.measurable.comp measurable_snd)).prodMk measurable_fst.snd))
  have hF : ∀ ω, F ω ≠ ∞ := fun ω => View.dens_ne_top hS _ _ _ _ _ _
  have inner : ∀ (k : ℝ → ℝ≥0∞), Measurable k → ∀ d g g', g - g' ∈ (frame S X Ξ).U J →
      ∫⁻ p, F ((d, p), g') * k (φ ((d, p), g)) ∂S.pieces.prod volume =
        ∫⁻ z, ENNReal.ofReal ((frame S X Ξ).dens d z g') * k (f d z g) ∂normal _ := fun k hk d g g' hg =>
    view_eq hS hX hΞ hi d hg (k := fun z => k (f d z g)) (hk.comp (mf measurable_const measurable_id measurable_const))
      fun z z' h => by rw [hV d z z' g h]
  have whole : ∀ (k : ℝ → ℝ≥0∞), Measurable k →
      ∫⁻ ω, F ω * k (φ ω) ∂(S.data.prod (S.pieces.prod volume)).prod (normal _) =
        ∫⁻ d, ∫⁻ z, ∫⁻ g, ENNReal.ofReal ((frame S X Ξ).dens d z g) * k (f d z g) ∂normal _ ∂normal _ ∂S.data := fun k hk => by
    rw [lintegral_three _ _ _ (k := fun ω => F ω * k (φ ω)) (mF.mul (hk.comp mφ))]
    refine lintegral_congr fun d => ?_
    simp only [fun g => inner k hk d g g (by simp)]
    exact lintegral_lintegral_swap (f := fun g z => ENNReal.ofReal ((frame S X Ξ).dens d z g) * k (f d z g))
      ((meas_dens hS measurable_const measurable_snd measurable_fst).ennreal_ofReal.mul
        (hk.comp (mf measurable_const measurable_snd measurable_fst))).aemeasurable
  have m2 : Measurable fun t : ℝ => ‖t‖ₑ ^ 2 := measurable_enorm.pow_const 2
  have hE : ∫⁻ ω, ‖√(F ω).toReal - √(σ ω)‖ₑ ^ 2 ∂(S.data.prod (S.pieces.prod volume)).prod (normal _) ≤
      ENNReal.ofReal (√(ε * S.pass.toReal) ^ 2) := by
    have hp : S.pass ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono (g := fun _ => 1) fun d =>
      (lintegral_mono (g := fun _ => 1) fun E => (lintegral_mono (g := fun _ => 1) fun y =>
        ENNReal.coe_le_one_iff.2 (hS.2.2.2.1 _ _ _)).trans (by simp)).trans (by simp)).trans (by simp))
    rw [sq_sqrt (by positivity), ENNReal.ofReal_mul hε.le, ENNReal.ofReal_toReal hp]
    refine le_trans (le_of_eq ?_) herr
    have mE : Measurable fun q : D × (Fin M → Vec R n) × (Fin T → Vec R n) × Vec R n =>
        ‖√(View.dens S (X.miss J) i q.1 q.2.1 q.2.2.1 q.2.2.2).toReal - √(G (q.1, off (X.lack J) q.2.1, q.2.2))‖ₑ ^ 2 :=
      m2.comp ((View.measurable_dens hS _ i).ennreal_toReal.sqrt.sub (hG.comp (measurable_fst.prodMk
        (((View.measurable_off _).comp measurable_snd.fst).prodMk measurable_snd.snd))).sqrt)
    rw [View.simError_eq hS hi, lintegral_three _ _ _ (k := fun ω => ‖√(F ω).toReal - √(σ ω)‖ₑ ^ 2)
      (m2.comp (mF.ennreal_toReal.sqrt.sub mσ.sqrt))]
    refine lintegral_congr fun d => ?_
    simp only [← enorm_hell]
    have m3 := mE.comp (measurable_prodMk_left (x := d))
    have m4 := (m3.comp (MeasurableEquiv.prodAssoc.measurable)).lintegral_prod_right' (ν := volume)
    refine (S.preserving_hiddenOf.lintegral_comp m3.lintegral_prod_right').trans ?_
    refine (lintegral_congr fun E => lintegral_prod _ (m3.comp measurable_prodMk_left).aemeasurable).trans ?_
    exact lintegral_lintegral_swap m4.aemeasurable
  have hA' : ∫⁻ ω, ‖√(F ω).toReal‖ₑ ^ 2 * ‖φ ω‖ₑ ^ 2 ∂(S.data.prod (S.pieces.prod volume)).prod (normal _) ≤
      ENNReal.ofReal (a ^ 2) := by
    simp only [enorm_sqrt_sq (hF _)]
    refine ((whole _ m2).trans_le (lintegral_mono fun d => lintegral_mono fun z => lintegral_mono fun g => ?_)).trans hA
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (dens_le hS d z g)) _
  have hB' : ∫⁻ ω, ∫⁻ y, ‖√(F (ω.1, mix U ω.2 y)).toReal‖ₑ ^ 2 * ‖φ ω‖ₑ ^ 2 ∂normal _
      ∂(S.data.prod (S.pieces.prod volume)).prod (normal _) ≤ ENNReal.ofReal (b ^ 2) := by
    simp only [enorm_sqrt_sq (hF _)]
    have m5 : Measurable fun q : Ω × Euc ((Fin M ⊕ ι) × (Fin R × Fin n)) => F (q.1.1, mix U q.1.2 q.2) * ‖φ q.1‖ₑ ^ 2 :=
      (mF.comp (preserving_resample (S.data.prod (S.pieces.prod volume)) U).measurable).mul
        (m2.comp (mφ.comp measurable_fst))
    rw [lintegral_three _ _ _ m5.lintegral_prod_right']
    refine le_trans (lintegral_mono fun d => ?_) hB
    have m6 : Measurable fun q : (Euc ((Fin M ⊕ ι) × (Fin R × Fin n)) × Euc (Fin T × (Fin R × Fin n))) ×
        Euc ((Fin M ⊕ ι) × (Fin R × Fin n)) =>
        ENNReal.ofReal (ratio ((frame S X Ξ).B d) q.1.2 (mix U q.1.1 q.2)) * ‖f d q.1.2 q.1.1‖ₑ ^ 2 :=
      (meas_ratio hS measurable_const measurable_fst.snd ((measurable_mix U).comp
        (measurable_fst.fst.prodMk measurable_snd))).ennreal_ofReal.mul
        (m2.comp (mf measurable_const measurable_fst.snd measurable_fst.fst))
    refine le_trans (lintegral_mono fun g => ?_) (lintegral_lintegral_swap m6.lintegral_prod_right'.aemeasurable).le
    refine (lintegral_lintegral_swap (f := fun p y => F ((d, p), mix U g y) * ‖φ ((d, p), g)‖ₑ ^ 2) (m5.comp
      (((measurable_const.prodMk measurable_fst).prodMk measurable_const).prodMk measurable_snd)).aemeasurable).trans_le ?_
    refine le_trans (lintegral_mono fun y => ?_) (lintegral_lintegral_swap
      (f := fun y z => ENNReal.ofReal (ratio ((frame S X Ξ).B d) z (mix U g y)) * ‖f d z g‖ₑ ^ 2)
      (m6.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable).le
    exact (inner _ m2 d g _ (hmem g y)).trans_le (lintegral_mono fun z =>
      mul_le_mul_left (ENNReal.ofReal_le_ofReal (dens_le hS d z _)) _)
  have s1 : SFinite (S.data.prod (S.pieces.prod (volume : Measure (Vec R n)))) := inferInstance
  have s2 : SFinite ((S.data.prod (S.pieces.prod (volume : Measure (Vec R n)))).prod
      (normal ((Fin M ⊕ ι) × (Fin R × Fin n)))) := Measure.prod.instSFinite
  have key := global ((S.data.prod (S.pieces.prod volume)).prod (normal ((Fin M ⊕ ι) × (Fin R × Fin n)))) (normal _)
    (τ := fun p => (p.1.1, mix U p.1.2 p.2)) (preserving_resample (S.data.prod (S.pieces.prod volume)) U)
    (fun ω y y' => by simp only [mix_mix]) (Ψ := fun ω => √(F ω).toReal) (S := fun ω => √(σ ω)) mF.ennreal_toReal.sqrt mσ.sqrt
    mφ (fun ω y => by simp only [σ, ← off_still hX (hmem ω.2 y)])
    (fun ω => by
      have : ∀ y, φ (ω.1, mix U ω.2 y) =
          f ω.1.1 (seen S X Ξ (X.miss J) i ω.1.1 ω.1.2.1 ω.1.2.2 ω.2) (mix U ω.2 y) := fun y =>
        (hV _ _ _ _ (seen_still hS.2.2.2.2.1 hX hΞ hi _ _ _ (hmem ω.2 y))).symm
      simp only [this]
      exact h0 _ _ _)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE)
  have key2 := key.trans (mul_le_mul' (half_le (sqrt_nonneg _) hE) (add_le_add (half_le ha hA') (half_le hb hB')))
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_mul (sqrt_nonneg _), ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity), Real.norm_eq_abs] at key2
  refine le_trans (le_of_eq (congrArg _ ?_)) key2
  have md := meas_dens (X := X) (Ξ := Ξ) hS (Z := D × Euc (Fin T × (Fin R × Fin n)) × Euc ((Fin M ⊕ ι) × (Fin R × Fin n)))
    measurable_fst measurable_snd.fst measurable_snd.snd
  refine transfer _ _ md (mF.ennreal_toReal.sqrt.pow_const 2) hf mφ
    (fun p => mul_nonneg (NNReal.coe_nonneg _) (exp_pos _).le) (fun _ => sq_nonneg _) fun k hk => ?_
  simp only [sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hF _)]
  have m7 := md.ennreal_ofReal.mul (hk.comp hf)
  rw [whole k hk]
  refine (lintegral_prod _ m7.aemeasurable).trans (lintegral_congr fun d => ?_)
  exact lintegral_prod _ (m7.comp measurable_prodMk_left).aemeasurable

/-- A function that a coalition can compute up to what it lacks, with mean zero there, has a small mean on passes. -/
theorem frameLate_holds : FrameLate := frameLate_of passSame_holds

end LowerBounds.Reject.Masked
