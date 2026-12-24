import LowerBounds.Reject.Talk.Calls.Held.Proof.Ok
/-! # The reduced protocol runs as the protocol with terms -/
noncomputable section
namespace LowerBounds.Reject.Talk.Held
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ] [Fintype C]
  {P : Held T R n J D Ω Msg C Γ}

variable {I : Finset (Fin T)}

/-- The terms of all calls, read from their owners or from `t`. -/
def allTerms (P : Held T R n J D Ω Msg C Γ) (I : Finset (Fin T)) (t : C → State R n)
    (x : Fin T → Hold R n ((Option C → State R n) × Ω)) (c : C) : State R n :=
  (P.owner I c).elim (t c) fun j => (P.drawn I j (x j)).1 (some c)

omit [Fintype C] in
theorem owner_spec {c : C} {j : Fin T} (h : P.owner I c = some j) : j ∈ I ∧ j ∈ P.parties c := by
  unfold owner at h
  split_ifs at h with h1
  exact Option.some.inj h ▸ h1.choose_spec

omit [Fintype C] in
theorem owner_eq (hI : P.NoEdge I) {c : C} {j : Fin T} (hj : j ∈ I) (hc : j ∈ P.parties c) : P.owner I c = some j := by
  have h1 : ∃ j ∈ I, j ∈ P.parties c := ⟨j, hj, hc⟩
  rw [owner, dif_pos h1, hI c _ h1.choose_spec.1 j hj h1.choose_spec.2 hc]

theorem run_reduce (d : D × (C → State R n)) (x : Fin T → Hold R n ((Option C → State R n) × Ω))
    (γ : C → State R n × Γ) (m : ℕ) : (P.reduce I).run d x γ m =
      P.run d.1 (fun i => P.held I i (x i)) (fun c => (P.allTerms I d.2 x c, (γ c).2)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Calls.run, Calls.run, ih]
    generalize P.run d.1 (fun i => P.held I i (x i)) (fun c => (P.allTerms I d.2 x c, (γ c).2)) m = l
    simp only [reduce]
    rcases h : P.next d.1 (see ∅ l) with _ | j | ⟨c, S, o⟩
    · rfl
    · rfl
    · simp only [Option.map_some, widen, see_see (empty_subset _), h, reply, subset_union_left, dif_pos,
        see_see subset_union_left]
      congr 5
      unfold term allTerms
      cases P.owner I c <;> simp

theorem passes_reduce (d : D × (C → State R n)) (x : Fin T → Hold R n ((Option C → State R n) × Ω))
    (γ : C → State R n × Γ) (l : Log T Msg) (k : Fin J) : (P.reduce I).Passes d x γ l k ↔
      P.Passes d.1 (fun i => P.held I i (x i)) (fun c => (P.allTerms I d.2 x c, (γ c).2)) l k := by
  simp only [Calls.Passes, run_reduce]
  simp [reduce]

theorem reduce_noEdge (h : P.Ok) (hI : P.NoEdge I) : (P.reduce I).NoEdge I := by
  have key : ∀ c i, (P.reduce I).Party c i → i ∈ P.parties c := by
    rintro c i ⟨d, x, γ, t, l, S, o, h1, h2, h3⟩
    rw [run_reduce] at h1
    obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 h2
    rcases a with j | ⟨c', S', o'⟩
    · cases e
    · cases e
      rcases h3 with h3 | h3
      · rcases mem_union.1 h3 with h4 | h4
        · exact h.2.2 c i ⟨_, _, _, t, l, S', o, h1, ha, .inl h4⟩
        · exact (owner_spec (Option.mem_toFinset.1 h4)).2
      · exact h.2.2 c i ⟨_, _, _, t, l, S', o, h1, ha, .inr h3⟩
  exact fun c i hi j hj h1 h2 => hI c i hi j hj (key c i h1) (key c j h2)

theorem reduce_stateDist (j : Fin T) : (P.reduce I).gauss.stateDist j = P.sums.gauss.stateDist j := by
  simp only [Gauss.Model.stateDist, Gauss.Model.pieceDist, reduce_pieceVar]; rfl

instance (a b : Fin R → ℝ) : IsProbabilityMeasure (gaussState (n := n) a b) := by unfold gaussState; infer_instance
instance (j : Fin T) : IsProbabilityMeasure (P.fresh j) := by unfold fresh; infer_instance
instance : IsProbabilityMeasure P.terms := by unfold terms; infer_instance

theorem preserving_drawn (h : P.Ok) (hp : P.PiecesOk) (i : Fin T) : MeasurePreserving (P.drawn I i)
    (((P.reduce I).gauss.stateDist i).prod ((P.reduce I).coins i)) ((P.fresh i).prod (P.coins i)) := by
  have := h.1.1.2.1 i
  rw [reduce_stateDist]
  change MeasurePreserving _ (Measure.prod _ ((P.fresh i).prod (P.coins i))) _
  by_cases hi : i ∈ I
  · have h1 := ((preserving_fit hp i).prod (MeasurePreserving.id (P.coins i))).comp
      (measurePreserving_prodAssoc (P.sums.gauss.stateDist i) (P.fresh i) (P.coins i)).symm
    refine h1.congr (measurable_drawn i) (ae_of_all _ fun y => ?_)
    simp [drawn, hi, MeasurableEquiv.prodAssoc]
  · refine measurePreserving_snd.congr (measurable_drawn i) (ae_of_all _ fun y => ?_)
    simp [drawn, hi]

theorem preserving_read (h : P.Ok) (hp : P.PiecesOk) :
    MeasurePreserving (fun p : (C → State R n) × (Fin T → Hold R n ((Option C → State R n) × Ω)) =>
      (P.allTerms I p.1 p.2, fun i => P.held I i (p.2 i))) (P.terms.prod (P.reduce I).play) (P.terms.prod P.play) := by
  have := h.1.1.2.1
  have : ∀ i, IsProbabilityMeasure ((P.reduce I).coins i) := fun i => by unfold reduce; infer_instance
  exact (preserving_regroup P.gauss.stateDist _ P.coins (fun i e => gaussState (P.keyVar i e) (P.pieceVar i e))
    (fun _ => rfl) (fun _ _ => rfl) (P.owner I)).comp
    ((MeasurePreserving.id P.terms).prod (measurePreserving_pi _ _ (preserving_drawn h hp)))

theorem measurableSet_pass [Countable Msg] {D Ω Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ]
    {Q : Calls T R n J D Ω Msg C Γ} (h : Q.Ok) :
    MeasurableSet {p : D × (Fin T → Hold R n Ω) × (C → Γ) | ∃ l k, Q.Passes p.1 p.2.1 p.2.2 l k} := by
  have e : {p : D × (Fin T → Hold R n Ω) × (C → Γ) | ∃ l k, Q.Passes p.1 p.2.1 p.2.2 l k} =
      ⋃ v, ⋃ k, {p | Q.Shows p.1 ∅ v k p.2.1 p.2.2} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Calls.Shows]
    exact ⟨fun ⟨l, k, h⟩ => ⟨_, k, l, h, rfl⟩, fun ⟨_, k, l, h, _⟩ => ⟨l, k, h⟩⟩
  rw [e]
  exact MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun k => Calls.measurableSet_shows h ∅ v k

theorem reduce_pass [Countable Msg] (h : P.Ok) (hp : P.PiecesOk) : (P.reduce I).pass = P.pass := by
  have h' := reduce_ok (I := I) h
  have := h.1.1.1
  have := Setting.prob_play h.1.1
  have := Setting.prob_play h'.1
  have := Calls.prob_tapes h.1
  have := Calls.prob_tapes h'
  obtain ⟨ν, hν⟩ := h.2.1
  have := fun c => (hν c).1
  have hz : MeasurePreserving (fun p : (C → State R n) × (C → State R n × Γ) => fun c => (p.1 c, (p.2 c).2))
      (P.terms.prod P.tapes) P.tapes := by
    rw [Calls.tapes, funext fun c => (hν c).2]; exact preserving_zip _ ν
  have hΦ := ((MeasurePreserving.id P.play).prod hz).comp ((measurePreserving_prodAssoc P.play P.terms P.tapes).comp
    (((Measure.measurePreserving_swap.comp (preserving_read (I := I) h hp)).prod (MeasurePreserving.id P.tapes)).comp
      (measurePreserving_prodAssoc P.terms (P.reduce I).play P.tapes).symm))
  have hm := measurableSet_pass h'
  refine (lintegral_prod _ (measurable_measure_prodMk_left (ν := (P.reduce I).play.prod P.tapes) hm).aemeasurable).trans
    (lintegral_congr fun d => ?_)
  have hd : MeasurableSet {p : (Fin T → Hold R n Ω) × (C → State R n × Γ) | ∃ l k, P.Passes d p.1 p.2 l k} :=
    measurable_prodMk_left (measurableSet_pass h.1)
  rw [← hΦ.measure_preimage hd.nullMeasurableSet, Measure.prod_apply (hΦ.measurable hd)]
  refine lintegral_congr fun t => congrArg _ (Set.ext fun p => ?_)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, passes_reduce]
  rfl

theorem chance_reduce (hI : P.NoEdge I) {j : Fin T} (hj : j ∈ I) (d : D × (C → State R n))
    (x : Fin T → Hold R n ((Option C → State R n) × Ω)) (v : Log T Msg) (k : Fin J) :
    (P.reduce I).chance j d x v k = P.chance j d.1 (fun i => P.held I i (x i)) (P.allTerms I d.2 x) v k := by
  funext s
  refine congrArg (((P.fresh j).prod (P.coins j)).prod P.tapes) (Set.ext fun p => ?_)
  have e1 : (fun i => P.held I i (update x j (s, p.1) i)) =
      update (fun i => P.held I i (x i)) j (P.fit j s p.1.1 none, p.1.2) := by
    funext i; rw [apply_update (fun i => P.held I i)]; simp [held, drawn, hj]
  have e2 : ∀ c, P.allTerms I d.2 (update x j (s, p.1)) c =
      if j ∈ P.parties c then P.fit j s p.1.1 (some c) else P.allTerms I d.2 x c := fun c => by
    split_ifs with hc
    · simp [allTerms, owner_eq hI hj hc, drawn, hj]
    · unfold allTerms
      rcases ho : P.owner I c with _ | i
      · rfl
      · have : i ≠ j := fun e => hc (e ▸ (owner_spec ho).2)
        simp [update_of_ne this]
  simp only [Set.mem_ofPred_eq, passes_reduce, e1, e2]

theorem measurable_chance [Countable Msg] (h : P.Ok) (j : Fin T) (v : Log T Msg) (k : Fin J) :
    Measurable fun p : ((D × (C → State R n)) × (Fin T → Hold R n Ω)) × State R n =>
      P.chance j p.1.1.1 p.1.2 p.1.1.2 v k p.2 := by
  have := h.1.1.2.1 j
  have := Calls.prob_tapes h.1
  have hf : Measurable fun q : (((D × (C → State R n)) × (Fin T → Hold R n Ω)) × State R n) ×
      (((Option C → State R n) × Ω) × (C → State R n × Γ)) => P.fit j q.1.2 q.2.1.1 :=
    (measurable_fit j).comp (measurable_fst.snd.prodMk measurable_snd.fst.fst)
  have h1 : Measurable fun q : (((D × (C → State R n)) × (Fin T → Hold R n Ω)) × State R n) ×
      (((Option C → State R n) × Ω) × (C → State R n × Γ)) => (q.1.1.1.1,
        update q.1.1.2 j (P.fit j q.1.2 q.2.1.1 none, q.2.1.2),
        fun c => (if j ∈ P.parties c then P.fit j q.1.2 q.2.1.1 (some c) else q.1.1.1.2 c, (q.2.2 c).2)) := by
    refine measurable_fst.fst.fst.fst.prodMk ((measurable_update'.comp (measurable_fst.fst.snd.prodMk
      (((measurable_pi_apply none).comp hf).prodMk measurable_snd.fst.snd))).prodMk
        (Measurable.of_eval fun c => Measurable.prodMk ?_ ((measurable_pi_apply c).comp measurable_snd.snd).snd))
    split_ifs
    exacts [(measurable_pi_apply (some c)).comp hf, (measurable_pi_apply c).comp measurable_fst.fst.fst.snd]
  exact measurable_measure_prodMk_left (ν := ((P.fresh j).prod (P.coins j)).prod P.tapes)
    (h1 (Calls.measurableSet_shows h.1 {j}ᶜ v k))

theorem measurable_error [Countable Msg] (h : P.Ok) (j : Fin T)
    {G : Log T Msg → Fin J → (D × (C → State R n)) × (Fin T → Hold R n Ω) × Vec R n → ℝ} (hG : ∀ v k, Measurable (G v k)) :
    Measurable fun p : (D × (C → State R n)) × (Fin T → Hold R n Ω) => ∫⁻ u, ∑' v, ∑ k, ∫⁻ z, ENNReal.ofReal
      (hell (P.sums.density j (P.chal p.1.1 k) (P.chance j p.1.1 p.2 p.1.2 v k) u z) (G v k (p.1, p.2, z)))
        ∂volume ∂P.sums.gauss.keyDist j := by
  have hm : ∀ k, Measurable fun q : (((D × (C → State R n)) × (Fin T → Hold R n Ω)) × Vec R n) × Vec R n =>
      q.2 - P.sums.gauss.mul (P.chal q.1.1.1.1 k) q.1.2 := fun k => measurable_snd.sub <|
    Measurable.of_eval fun rk => Finset.measurable_sum _ fun b _ =>
      ((h.1.1.2.2 k rk.2 b).comp measurable_fst.fst.fst.fst).mul ((measurable_pi_apply (rk.1, b)).comp measurable_fst.snd)
  have h0 : ∀ v k, Measurable fun q : (((D × (C → State R n)) × (Fin T → Hold R n Ω)) × Vec R n) × Vec R n =>
      ENNReal.ofReal (hell (P.sums.density j (P.chal q.1.1.1.1 k) (P.chance j q.1.1.1.1 q.1.1.2 q.1.1.1.2 v k) q.1.2 q.2)
        (G v k (q.1.1.1, q.1.1.2, q.2))) := fun v k => by
    have a1 : Measurable fun q : (((D × (C → State R n)) × (Fin T → Hold R n Ω)) × Vec R n) × Vec R n =>
        (q.1.1, (q.1.2, q.2 - P.sums.gauss.mul (P.chal q.1.1.1.1 k) q.1.2)) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk (hm k))
    have a2 : Measurable fun q : (((D × (C → State R n)) × (Fin T → Hold R n Ω)) × Vec R n) × Vec R n =>
        (q.1.1.1, q.1.1.2, q.2) := measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk measurable_snd)
    exact Gauss.measurable_hell (((P.sums.gauss.measurable_pieceDensity j).comp (hm k)).mul
      ((measurable_chance h j v k).comp a1).ennreal_toReal) ((hG v k).comp a2)
  have h1 : Measurable fun q : ((D × (C → State R n)) × (Fin T → Hold R n Ω)) × Vec R n => ∑' v, ∑ k, ∫⁻ z,
      ENNReal.ofReal (hell (P.sums.density j (P.chal q.1.1.1 k) (P.chance j q.1.1.1 q.1.2 q.1.1.2 v k) q.2 z)
        (G v k (q.1.1, q.1.2, z))) :=
    Measurable.tsum fun v => Finset.measurable_sum _ fun k _ => (h0 v k).lintegral_prod_right'
  exact h1.lintegral_prod_right'

theorem reduce_keyFree [Countable Msg] (h : P.Ok) (hp : P.PiecesOk) (hI : P.NoEdge I) {ε : ℝ} (hk : P.KeyFree ε)
    (j : Fin T) (hj : j ∈ I) : ∃ G, (∀ v k, Measurable (G v k)) ∧
      (P.reduce I).simError j ((P.reduce I).chance j) G ≤ ENNReal.ofReal ε * (P.reduce I).pass := by
  obtain ⟨G, hG, he⟩ := hk j
  have := Setting.prob_play h.1.1
  have := Setting.prob_play (reduce_ok (I := I) h).1
  have hr := preserving_read (I := I) h hp
  have hE := measurable_error h j hG
  have hφ : Measurable fun p : (D × (C → State R n)) × (Fin T → Hold R n ((Option C → State R n) × Ω)) =>
      ((p.1.1, P.allTerms I p.1.2 p.2), fun i => P.held I i (p.2 i)) := by
    have h0 : Measurable fun p : (D × (C → State R n)) × (Fin T → Hold R n ((Option C → State R n) × Ω)) =>
      (p.1.2, p.2) := measurable_fst.snd.prodMk measurable_snd
    have h1 := hr.measurable.comp h0
    exact (measurable_fst.fst.prodMk h1.fst).prodMk h1.snd
  refine ⟨fun v k p => G v k ((p.1.1, P.allTerms I p.1.2 p.2.1), fun i => P.held I i (p.2.1 i), p.2.2), fun v k => ?_, ?_⟩
  · have h0 : Measurable fun p : (D × (C → State R n)) × (Fin T → Hold R n ((Option C → State R n) × Ω)) × Vec R n =>
      (p.1, p.2.1) := measurable_fst.prodMk measurable_snd.fst
    have h2 := hφ.comp h0
    exact (hG v k).comp (h2.fst.prodMk (h2.snd.prodMk measurable_snd.snd))
  rw [reduce_pass h hp]
  refine le_trans (le_of_eq ?_) he
  have hden : ∀ c q u z, (P.reduce I).density j c q u z = P.sums.density j c q u z := fun c q u z => by
    simp only [Setting.density, Gauss.Model.pieceDensity, reduce_pieceVar]; rfl
  simp only [Setting.simError, chance_reduce hI hj, hden]
  refine (lintegral_prod _ (hE.comp hφ).lintegral_prod_right'.aemeasurable).trans (lintegral_congr fun d => ?_)
  have h0 : Measurable fun p : (C → State R n) × (Fin T → Hold R n Ω) => ((d, p.1), p.2) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hEd := hE.comp h0
  exact (lintegral_prod _ (hEd.comp hr.measurable).aemeasurable).symm.trans
    ((hr.lintegral_comp hEd).trans (lintegral_prod _ hEd.aemeasurable))

end LowerBounds.Reject.Talk.Held
