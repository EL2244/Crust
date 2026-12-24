import LowerBounds.Reject.Talk.Calls.Held.Proof.Reduce
/-! # The reduced protocol is measurable -/
noncomputable section
namespace LowerBounds.Reject.Talk.Held
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ] [Fintype C]
  {P : Held T R n J D Ω Msg C Γ}

variable {I : Finset (Fin T)}

theorem measurable_drawn (i : Fin T) : Measurable (P.drawn I i) := by
  refine Measurable.prodMk ?_ measurable_snd.snd
  split_ifs
  exacts [(measurable_fit i).comp (measurable_fst.prodMk measurable_snd.fst), measurable_snd.fst]

theorem measurable_held (i : Fin T) : Measurable (P.held I i) :=
  ((measurable_pi_apply none).comp (measurable_drawn i).fst).prodMk measurable_snd.snd

theorem measurable_term (S : Finset (Fin T)) (c : C) :
    Measurable fun p : (C → State R n) × (S → Hold R n ((Option C → State R n) × Ω)) => P.term I S p.1 p.2 c := by
  have h0 : Measurable fun p : (C → State R n) × (S → Hold R n ((Option C → State R n) × Ω)) => p.1 c :=
    (measurable_pi_apply c).comp measurable_fst
  unfold term
  cases P.owner I c with
  | none => exact h0
  | some j =>
    simp only [Option.elim]
    split_ifs with hj
    exacts [(measurable_pi_apply (some c)).comp
      ((measurable_drawn j).comp ((measurable_pi_apply _).comp measurable_snd)).fst, h0]

theorem measurableSet_reply (h : P.Ok) (c : C) (S' : Finset (Fin T)) (l : Log T Msg) (m : Msg) (a : Option (Turn T C)) :
    MeasurableSet {p : (D × (C → State R n)) × (S' → Hold R n ((Option C → State R n) × Ω)) × State R n × Γ |
      P.reply I c S' p.1 l p.2.1 p.2.2 a = m} := by
  have h0 : MeasurableSet {p : (D × (C → State R n)) × (S' → Hold R n ((Option C → State R n) × Ω)) × State R n × Γ |
      P.answer c S' p.1.1 l (fun i => P.held I i (p.2.1 i)) p.2.2 = m} :=
    (measurable_fst.fst.prodMk ((Measurable.of_eval fun i : S' => (measurable_held (I := I) i.1).comp
      ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd)) (h.1.2.2.2.2.2 c S' l m)
  rcases a with _ | _ | ⟨c', S, o⟩
  · exact h0
  · exact h0
  by_cases hS : S ⊆ S'
  · simp only [reply, dif_pos hS]
    exact (measurable_fst.fst.prodMk ((Measurable.of_eval fun i : S => (measurable_held (I := I) i.1).comp
      ((measurable_pi_apply (⟨i.1, hS i.2⟩ : S')).comp measurable_snd.fst)).prodMk
      (((measurable_term (I := I) S' c).comp (measurable_fst.snd.prodMk measurable_snd.fst)).prodMk
        measurable_snd.snd.snd))) (h.1.2.2.2.2.2 c S (see S l) m)
  · simp only [reply, dif_neg hS]
    exact h0

omit [Fintype C] in
theorem prob_gaussState (a b : Fin R → ℝ) : IsProbabilityMeasure (gaussState (n := n) a b) := by
  unfold gaussState; infer_instance

theorem prob_terms : IsProbabilityMeasure P.terms := by
  have := fun a b => prob_gaussState (R := R) (n := n) a b
  unfold terms; infer_instance

theorem prob_fresh (j : Fin T) : IsProbabilityMeasure (P.fresh j) := by
  have := fun a b => prob_gaussState (R := R) (n := n) a b
  unfold fresh; infer_instance

theorem reduce_ok [Countable Msg] (h : P.Ok) : (P.reduce I).Ok := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, -⟩ := h.1
  have := prob_terms (P := P)
  have := prob_fresh (P := P)
  refine ⟨⟨inferInstanceAs (IsProbabilityMeasure (P.data.prod P.terms)),
    fun j => inferInstanceAs (IsProbabilityMeasure ((P.fresh j).prod (P.coins j))),
    fun k a b => (h3 k a b).comp measurable_fst⟩, h4, fun l a => ?_, fun l a => measurable_fst (h6 l a),
    fun j l m => (measurable_fst.fst.prodMk ((measurable_held (I := I) j).comp measurable_snd)) (h7 j l m),
    fun c S l m => ?_⟩
  · have e : {d | (P.reduce I).next d l = a} =
        ⋃ b ∈ {b : Option (Turn T C) | b.map (P.widen I) = a}, Prod.fst ⁻¹' {d | P.next d l = b} := by
      ext d; simp [reduce]
    rw [e]
    exact MeasurableSet.biUnion (Set.to_countable _) fun b _ => measurable_fst (h5 l b)
  · have e : {p : (D × (C → State R n)) × (S → Hold R n ((Option C → State R n) × Ω)) × State R n × Γ |
        (P.reduce I).answer c S p.1 l p.2.1 p.2.2 = m} = ⋃ a : Option (Turn T C),
        (fun p => p.1.1) ⁻¹' {d | P.next d (see ∅ l) = a} ∩ {p | P.reply I c S p.1 l p.2.1 p.2.2 a = m} := by
      ext p; simp [reduce]
    rw [e]
    exact MeasurableSet.iUnion fun a => (measurable_fst.fst (h5 _ a)).inter (measurableSet_reply h c S l m a)

end LowerBounds.Reject.Talk.Held
