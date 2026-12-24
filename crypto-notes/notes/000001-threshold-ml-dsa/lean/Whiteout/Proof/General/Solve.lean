import Whiteout.Proof.General.Simulated
import Whiteout.Proof.General.SolveStep
/-! # A forgery in the ideal game is a solution -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Classical
set_option linter.unusedSectionVars false
namespace Whiteout.General.Solve
open AdaptiveHints.Proof
variable {τ : Ty} [Nonempty τ.Salt] {P : Par τ} (𝒜 : Adv τ) {L : Led P} {w : Wid τ} (H : Hyp P L w)
  (sol : τ.G → τ.Sig → τ.Z)
def glueT (p : (Y4 τ × Hid τ) × Tab τ) : X4 τ × Hid τ := ((p.1.1, p.2), p.1.2)
def splitT (q : X4 τ × Hid τ) : (Y4 τ × Hid τ) × Tab τ := ((q.1.1, q.2), q.1.2)
lemma measurable_glueT : Measurable (glueT (τ := τ)) := by unfold glueT; fun_prop
lemma measurable_splitT : Measurable (splitT (τ := τ)) := by unfold splitT; fun_prop

lemma fill_empty (t : Tab τ) : fill t ∅ = PMF.pure t := by
  unfold fill
  simp only [Set.mem_empty_iff_false, if_false]
  exact PMF.map_const _ _

lemma toMeasure_bind {A B : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    [MeasurableSpace B] (p : PMF A) (f : A → PMF B) :
    (p.bind f).toMeasure = p.toMeasure.bind fun a => (f a).toMeasure := by
  ext s hs
  rw [PMF.toMeasure_bind_apply _ _ _ hs, Measure.bind_apply hs (measurable_of_countable _).aemeasurable,
    lintegral_countable']
  refine tsum_congr fun a => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), mul_comm]

lemma step_eq (p : (Y4 τ × Hid τ) × Tab τ) :
    ((fill p.2 ((B2 𝒜 H sol).ask p.1)).toMeasure.bind fun tab =>
      ((B2 𝒜 H sol).upd (restrict ((B2 𝒜 H sol).ask p.1) tab) p.1).map fun y => (y, tab)) =
      (K 𝒜 H (glueT p)).map splitT := by
  obtain ⟨⟨y, hid⟩, tab⟩ := p
  by_cases h : y.op P 𝒜 = 0
  · have hask : (B2 𝒜 H sol).ask (y, hid) = y.ask P 𝒜 := if_pos h
    have hupd : ∀ g, (B2 𝒜 H sol).upd g (y, hid) =
        (y.plain P 𝒜 g).toMeasure.map fun y' => (y', hid) := by
      intro g
      simp only [B2, Kernel.piecewise_apply, Set.mem_ofPred_eq, h, if_true]
      rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_dirac]
      rfl
    rw [glueT, K_plain 𝒜 H _ _ h, Measure.map_map measurable_splitT (by fun_prop), plainX,
      toMeasure_bind, hask]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hg : Measurable fun x : X4 τ => f (splitT (x, hid)) := measurable_of_countable _
    rw [Measure.lintegral_bind (measurable_of_countable _).aemeasurable hf.aemeasurable,
      lintegral_map hf (measurable_of_countable _),
      Measure.lintegral_bind (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aemeasurable]
    refine lintegral_congr fun t => ?_
    rw [hupd, Measure.map_map (by fun_prop) (by fun_prop), lintegral_map hf (measurable_of_countable _),
      ← PMF.toMeasure_map _ _ (measurable_of_countable _),
      lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
    rfl
  · obtain ⟨m, F, hm, hF, hK, -⟩ := K_nonplain 𝒜 H y hid h
    have hask : (B2 𝒜 H sol).ask (y, hid) = ∅ := if_neg h
    have hupd : ∀ g, (B2 𝒜 H sol).upd g (y, hid) = m.map F := by
      intro g
      simp only [B2, Kernel.piecewise_apply, Set.mem_ofPred_eq, h, if_false]
      rw [Kernel.map_apply _ (by fun_prop), Kernel.comap_apply]
      change (K 𝒜 H ((y, fun _ => none), hid)).map _ = _
      rw [hK, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [hask, fill_empty, PMF.toMeasure_pure, Measure.dirac_bind (measurable_of_countable _), hupd,
      glueT, hK, Measure.map_map (by fun_prop) hF, Measure.map_map measurable_splitT (by fun_prop)]
    rfl
def InvT (t : τ.G) (x : X4 τ) : Prop := FreshPoint.Inv x ∧ x.1.b.view.1.1 = t

lemma measurableSet_InvT (t : τ.G) : MeasurableSet {q : X4 τ × Hid τ | InvT t q.1} :=
  measurable_fst (Set.to_countable {x : X4 τ | InvT t x}).measurableSet

lemma ae_support {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] (p : PMF A) :
    ∀ᵐ a ∂p.toMeasure, a ∈ p.support := by
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ (Set.to_countable _).measurableSet]
  exact Set.disjoint_left.2 fun a ha hb => hb ha

lemma K_inv (t : τ.G) (q : X4 τ × Hid τ) (I : InvT t q.1) : ∀ᵐ q' ∂(K 𝒜 H q), InvT t q'.1 := by
  obtain ⟨⟨y, tab⟩, hid⟩ := q
  by_cases h : y.op P 𝒜 = 0
  · rw [K_plain 𝒜 H _ _ h, ae_map_iff (by fun_prop) (measurableSet_InvT t)]
    filter_upwards [ae_support (plainX P 𝒜 (y, tab))] with x hx
    exact ⟨FreshPoint.inv_plainX P 𝒜 I.1 hx, by rw [FreshPoint.pub_plainX P 𝒜 hx]; exact I.2⟩
  · obtain ⟨m, F, hm, hF, hK, hG⟩ := K_nonplain 𝒜 H y hid h
    rw [hK, ae_map_iff (by fun_prop) (measurableSet_InvT t)]
    exact Filter.Eventually.of_forall fun a =>
      ⟨(hG a).2 tab I.1, by change (F a).1.b.view.1.1 = t; rw [(hG a).1]; exact I.2⟩

noncomputable def hLaw (L : Led P) (w : Wid τ) : Measure (τ.κ → ℝ) :=
  (Rounded.simLaw L.sg w.a w.sm).map Prod.snd

include H in
lemma hLaw_prob : IsProbabilityMeasure (hLaw L w) := by
  have hsm : ∀ i, 0 < w.sm i := fun i => (H.widths i).sm_pos
  have := Rounded.isMarkov_draw hsm
  have : IsProbabilityMeasure (Rounded.ejLaw w.a w.sm) := by unfold Rounded.ejLaw; infer_instance
  have : IsProbabilityMeasure (Rounded.simLaw L.sg w.a w.sm) :=
    (Measure.isProbabilityMeasure_map_iff (Rounded.measurable_sim L.sg w.a).aemeasurable).2 inferInstance
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance

lemma init_eq (t : τ.G) : ((B2 𝒜 H sol).run t 0).map glueT =
    initSim (layout H) (startX P t).toMeasure ((hLaw L w).map L.V0) := by
  have := hLaw_prob H
  have hs : (startX P t).toMeasure =
      ((startX P t).map Prod.fst).toMeasure.map fun y => ((y, fun _ => none) : X4 τ) := by
    rw [PMF.toMeasure_map _ _ (measurable_of_countable _), PMF.map_comp, startX, PMF.map_comp]
    rfl
  have hV : Measurable L.V0 := measurable_V0
  have ha : Measurable fun y : Y4 τ × Hid τ => ((y, fun _ => none) : (Y4 τ × Hid τ) × Tab τ) :=
    measurable_id.prodMk measurable_const
  rw [initSim, hs, Measure.map_prod_map _ _ (measurable_of_countable _) hV,
    Measure.map_map (by fun_prop) ((measurable_of_countable _).prodMap hV), Solver.run,
    Measure.map_map measurable_glueT ha]
  change (Measure.map _ (Measure.map _ _)) = _
  rw [Measure.map_map (measurable_glueT.comp ha) (by fun_prop)]
  rfl

end Whiteout.General.Solve
