import LowerBounds.Reject.AnyLaw.Proof.FreeFamily
import LowerBounds.Reject.Gauss.Proof.Step
/-! # One step of the chain, for pieces of any distribution

Fix a play in which party `j` is honest. Averaging over the other parties' states gives a test of `j`'s state alone,
whose largest value `best` a corrupt `j` can nearly reach by redrawing its state. The weight that reaches the envelope then
compares the chance of a pass with `j` honest to that value. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Free
open MeasureTheory ProbabilityTheory Real Set Function
open LowerBounds.Reject.Gauss (hell hell_comm measurable_hell sqrt_mix swap_three lintegral_update)
open scoped ENNReal NNReal

variable {T : ℕ} {D U G : Type} [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G] [AddCommGroup G]
  [MeasurableAdd₂ G] [MeasurableNeg G]

section Parties
variable {P : Parties T D U G}

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem measurable_piece (h : P.Ok) (j : Fin T) (d : D) : Measurable fun y => (P.piece j d y : ℝ≥0∞) :=
  ((h.2.2.2.1 j).1.comp measurable_prodMk_left).coe_nnreal_ennreal

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem prob_state (h : P.Ok) (j : Fin T) (d : D) : IsProbabilityMeasure (P.stateDist j d) := by
  have := h.2.2.1 j
  have : IsProbabilityMeasure (P.pieceDist j d) :=
    ⟨by rw [Parties.pieceDist, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, (h.2.2.2.1 j).2 d]⟩
  unfold Parties.stateDist; infer_instance

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem lintegral_state' (h : P.Ok) (j : Fin T) (d : D) {f : U × G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂P.stateDist j d = ∫⁻ u, ∫⁻ y, P.piece j d y * f (u, y) ∂P.vol ∂P.key j := by
  have := h.1.1
  rw [Parties.stateDist, Parties.pieceDist, lintegral_prod _ hf.aemeasurable]
  exact lintegral_congr fun u =>
    lintegral_withDensity_eq_lintegral_mul _ (measurable_piece h j d) (hf.comp measurable_prodMk_left)

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem measurable_state (h : P.Ok) (j : Fin T) : Measurable (P.stateDist j) := by
  have := h.1.1
  have := h.2.2.1 j
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [← lintegral_indicator_one hs, lintegral_state' h j _ (measurable_one.indicator hs)]
  have h0 : Measurable fun p : (D × U) × G => (P.piece j p.1.1 p.2 : ℝ≥0∞) * s.indicator 1 (p.1.2, p.2) :=
    ((h.2.2.2.1 j).1.comp (measurable_fst.fst.prodMk measurable_snd)).coe_nnreal_ennreal.mul
      ((measurable_one.indicator hs).comp (measurable_fst.snd.prodMk measurable_snd))
  exact h0.lintegral_prod_right'.lintegral_prod_right'

theorem measurable_back (h : P.Ok) (d : D) : Measurable fun p : G × U => (p.2, p.1 - P.shift d p.2) :=
  measurable_snd.prodMk (measurable_fst.sub ((h.2.2.2.2.1.comp measurable_prodMk_left).comp measurable_snd))

/-- A mean over party `j`'s state, written as an integral over its response and key part. -/
theorem lintegral_state (h : P.Ok) (j : Fin T) (d : D) {f : U × G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂P.stateDist j d =
      ∫⁻ z, ∫⁻ u, P.piece j d (z - P.shift d u) * f (u, z - P.shift d u) ∂P.key j ∂P.vol := by
  have := h.1.1
  have := h.1.2
  have := h.2.2.1 j
  have hb := measurable_back h d
  have hm : Measurable fun p : G × U => P.piece j d (p.1 - P.shift d p.2) * f (p.2, p.1 - P.shift d p.2) :=
    ((measurable_piece h j d).comp hb.snd).mul (hf.comp hb)
  rw [lintegral_lintegral_swap hm.aemeasurable, lintegral_state' h j d hf]
  exact lintegral_congr fun u =>
    (lintegral_sub_right_eq_self (fun y => P.piece j d y * f (u, y)) (P.shift d u)).symm

/-- An envelope has mass at most 1. -/
theorem low_le_one (h : P.Ok) (j : Fin T) (d : D) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫⁻ z, P.low δ j d z ∂P.vol ≤ 1 := by
  have := h.2.2.1 j
  have := prob_state h j d
  have hw : Weight (P.key j) δ fun _ => 1 := ⟨measurable_const, fun _ => (one_le_div hδ).2 hδ1, by simp⟩
  have e := lintegral_state h j d (f := fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at e
  refine (lintegral_mono fun z => ?_).trans e.ge
  exact (iInf₂_le _ hw).trans (by simp)

end Parties

variable {M : Test T D U G} {B : Fin T → D → Set (U × G)}

/-- The chance of a pass given party `j`'s state, averaged over the other parties' states. -/
def given (M : Test T D U G) (B : Fin T → D → Set (U × G)) (j : Fin T) (d : D) (s : U × G) : ℝ≥0∞ :=
  ∫⁻ x, M.both d (update x j s) ∂M.playDist B d

/-- Its largest value, up to sets of states of chance 0. -/
def best (M : Test T D U G) (B : Fin T → D → Set (U × G)) (j : Fin T) (d : D) : ℝ≥0∞ :=
  essSup (given M B j d) (M.stateDist j d)

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem allowed_honest (h : M.Ok) (j : Fin T) : M.Allowed j fun _ => univ :=
  ⟨MeasurableSet.univ, fun d => by have := prob_state h.1 j d; simp⟩

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem prob_cond (h : M.Ok) {j : Fin T} {y : D → Set (U × G)} (hy : M.Allowed j y) (d : D) :
    IsProbabilityMeasure (M.stateDist j d)[|y d] := by
  have := prob_state h.1 j d
  exact cond_isProbabilityMeasure (hy.2 d)

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem prob_play (h : M.Ok) (hB : ∀ i, M.Allowed i (B i)) (d : D) : IsProbabilityMeasure (M.playDist B d) := by
  have := fun i => prob_cond h (hB i) d
  unfold Test.playDist; infer_instance

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem measurable_play (h : M.Ok) (hB : ∀ i, M.Allowed i (B i)) : Measurable (M.playDist B) :=
  measurable_pi (fun i => measurable_cond (measurable_state h.1 i) (prob_state h.1 i) (hB i).1)
    fun i => prob_cond h (hB i)

omit [MeasurableNeg G] in
theorem measurable_both (h : M.Ok) : Measurable (uncurry M.both) := by
  have h1 : Measurable fun p : D × (Fin T → U × G) => fun i => M.response p.1 (p.2 i) :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_snd).snd.add
      (h.1.2.2.2.2.1.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd).fst))
  exact h.2.1.mul (h.1.2.2.2.2.2.1.comp (measurable_fst.prodMk h1))

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem both_le_one (h : M.Ok) (d : D) (x : Fin T → U × G) : (M.both d x : ℝ≥0∞) ≤ 1 :=
  ENNReal.coe_le_one_iff.2 (mul_le_one' (h.2.2 d x) ((h.1.2.2.2.2.2.2.2.1 d _).trans (h.1.2.2.2.2.2.2.2.2 d _)))

omit [MeasurableNeg G] in
theorem measurable_given (h : M.Ok) (hB : ∀ i, M.Allowed i (B i)) (j : Fin T) :
    Measurable (uncurry (given M B j)) := by
  have h1 : Measurable fun p : (D × (U × G)) × (Fin T → U × G) => (p.1.1, update p.2 j p.1.2) :=
    measurable_fst.fst.prodMk (measurable_update'.comp (measurable_snd.prodMk measurable_fst.snd))
  exact measurable_mean (measurable_play h hB) (prob_play h hB) measurable_fst
    ((measurable_both h).comp h1).coe_nnreal_ennreal

omit [MeasurableNeg G] in
theorem measurable_best (h : M.Ok) (hB : ∀ i, M.Allowed i (B i)) (j : Fin T) : Measurable (best M B j) :=
  measurable_essSup (measurable_state h.1 j) (prob_state h.1 j) (measurable_given h hB j)

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem given_le_one (h : M.Ok) (hB : ∀ i, M.Allowed i (B i)) (j : Fin T) (d : D) (s : U × G) :
    given M B j d s ≤ 1 := by
  have := prob_play h hB d
  exact (lintegral_mono fun x => both_le_one h d _).trans (by simp)

omit [MeasurableNeg G] in
theorem pass_update (h : M.Ok) (hB : ∀ i, M.Allowed i (B i)) {j : Fin T} {y : D → Set (U × G)} (hy : M.Allowed j y)
    (d : D) : ∫⁻ x, M.both d x ∂M.playDist (update B j y) d = ∫⁻ s, given M B j d s ∂(M.stateDist j d)[|y d] := by
  have := fun i => prob_cond h (hB i) d
  have := prob_cond h hy d
  have e : (fun i => (M.stateDist i d)[|update B j y i d]) =
      update (fun i => (M.stateDist i d)[|B i d]) j (M.stateDist j d)[|y d] := by
    funext i
    by_cases h : i = j
    · subst h; simp only [update_self]
    · simp only [update_of_ne h]
  rw [Test.playDist, e, lintegral_update _ j _ (f := fun x => (M.both d x : ℝ≥0∞))
    ((measurable_both h).comp measurable_prodMk_left).coe_nnreal_ennreal]; rfl

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem pass_le_one (h : M.Ok) (hB : ∀ i, M.Allowed i (B i)) : M.pass B ≤ 1 := by
  have := h.1.2.1
  refine (lintegral_mono (g := fun _ => 1) fun d => ?_).trans (by simp)
  have := prob_play h hB d
  exact (lintegral_mono fun x => both_le_one h d _).trans (by simp)

omit [MeasurableNeg G] in
/-- A corrupt party nearly reaches `best` by redrawing its state. -/
theorem reach_best (h : M.Ok) (hB : ∀ i, M.Allowed i (B i)) (j : Fin T) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ y, M.Allowed j y ∧ ∫⁻ d, best M B j d ∂M.data ≤ M.pass (update B j y) + η := by
  have := h.1.2.1
  have hg := measurable_given h hB j
  have hy : M.Allowed j fun d => {s | best M B j d ≤ given M B j d s + η} := by
    refine ⟨measurableSet_le ((measurable_best h hB j).comp measurable_fst) (hg.add_const η), fun d h0 => ?_⟩
    have := prob_state h.1 j d
    have hae : ∀ᵐ s ∂M.stateDist j d, given M B j d s + η < best M B j d := by
      rw [ae_iff]; simpa only [not_lt] using h0
    have h1 : best M B j d ≤ best M B j d - η := essSup_le_of_ae_le _
      (hae.mono fun s hs => ENNReal.le_sub_of_add_le_right (ne_top_of_lt (le_add_self.trans_lt hs)) hs.le)
    have h2 : best M B j d ≤ 1 := essSup_le_of_ae_le _ (ae_of_all _ (given_le_one h hB j d))
    obtain ⟨s, hs⟩ := hae.exists
    exact (ENNReal.sub_lt_self (ne_top_of_le_ne_top ENNReal.one_ne_top h2) (ne_zero_of_lt hs) hη).not_ge h1
  refine ⟨_, hy, ?_⟩
  have e : η = ∫⁻ _, η ∂M.data := by simp
  rw [Test.pass]
  conv_rhs => rw [e, ← lintegral_add_right _ measurable_const]
  refine lintegral_mono fun d => ?_
  rw [← e, pass_update h hB hy]
  have := prob_cond h hy d
  calc best M B j d = ∫⁻ _, best M B j d ∂(M.stateDist j d)[|{s | best M B j d ≤ given M B j d s + η}] := by simp
    _ ≤ ∫⁻ s, given M B j d s + η ∂(M.stateDist j d)[|{s | best M B j d ≤ given M B j d s + η}] :=
        lintegral_mono_ae (ae_cond_mem (measurable_prodMk_left hy.1))
    _ = _ := by rw [lintegral_add_right _ measurable_const]; simp

end LowerBounds.Reject.AnyLaw.Free
