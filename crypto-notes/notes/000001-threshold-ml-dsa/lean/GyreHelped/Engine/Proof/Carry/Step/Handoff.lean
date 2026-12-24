import GyreHelped.Engine.Proof.Carry.Step.RoundKeep
/-! # The step of the hand-off

An honest sender sends, for each group, what it hands off less its streams with the signers. In the planted run what it hands off
differs between the two tables, and the shift of its stream to the least honest signer is that difference, so it sends the same. In
another run the tables agree and no stream is shifted. -/
noncomputable section
namespace GyreHelped.Engine.Rounds
open Classical Finset Function Common
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-! ## The hand-off as one program -/

section Prog
variable {Q : Type} {R : Q → Type}
/-- The hand-off of sender `a` by process `n`, under the label `lab`, of the values `v` by group. -/
def handProg (s : State p L) (n : ℕ) (rq : Request p) (named : ℕ → Fin p.N → Layer.Share L p.N) (a : Fin p.M) (lab : Label p)
    (v : ℕ → Layer.Share L p.N) : Act p L Q R (List (Layer.Share L p.N) × State p L) := do
  let msgs ← rq.groups.mapM fun g => do
    let rs ← each p.N fun j => if j ∈ rq.signers then
      (if j ∈ p.Cs then pure (named g j) else ask (.stream lab g a j)) else pure 0
    pure (Deal.handoffSent rq.signers (v g) rs)
  pure (msgs, { s with spent := s.spent ++ rq.groups.map (n, ·), said := (a, .label lab) :: s.said })
/-- The public parts of the groups of a request. -/
def handPub (rq : Request p) {B : ℕ} (outs : Fin B → Circuit.Out p.κ Fq) : List (Pub p) :=
  rq.groups.map fun g => ((if h : g < B then some (outs ⟨g, h⟩) else none).map pubOf).getD fun _ => (true, 0)
/-- What a sender hands off for each group, from its outputs and its key. -/
def handVal (sl : Key.Slots L) (rq : Request p) {B : ℕ} (outs : Fin B → Circuit.Out p.κ Fq) (key : KeyOut p L sl) (g : ℕ) :
    Layer.Share L p.N :=
  match (if h : g < B then some (outs ⟨g, h⟩) else none) with
  | some o => (o.xi, o.x, Layer.packE o.e, Layer.packMask (fun i => (o.m i).value), fun i =>
      if i ∈ rq.signers then Layer.dot L (fun e => sl.elt (key.levels rq.level i e)) (L.pack (Layer.packE o.e, o.xi, o.x)) else 0)
  | none => 0
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (plant : Plant p L) (ω : Table p L) {s : State p L} {n : ℕ}
  (rq : Request p) (named : ℕ → Fin p.N → Layer.Share L p.N) {y : Proc p p.κ} {a : Fin p.M} {ns : Fin p.M → Nonce p}
theorem answer_handoff_pass (hy : s.batches[n]? = some y) (ha : y.party = .inl a) (hn : y.nonces = some ns)
    {outs : Fin y.task.val → Circuit.Out p.κ Fq} {key : KeyOut p L sl} (ho : y.signAt expandA ω y.view = .pass outs)
    (hk : helperKey expandA sl ω s a y.run = some key) :
    answerWith (Q := Q) (R := R) H expandA sl plant ω (.handoff n rq named) s =
      if rq.Rules ∧ a ∈ rq.senders ∧ ∀ g ∈ rq.groups, g < y.task.val ∧ (n, g) ∉ s.spent then
        handProg s n rq named a ⟨⟨y.run, y.task, ns⟩, rq, handPub rq outs⟩ (handVal sl rq outs key)
      else pure ([], s) := by
  simp only [answerWith, hy, ha, hn, ho, hk]
  rfl
theorem answer_handoff_stop (hy : s.batches[n]? = some y) (ha : y.party = .inl a) (hn : y.nonces = some ns)
    (h : ¬ ((∃ outs, y.signAt expandA ω y.view = .pass outs) ∧ (helperKey expandA sl ω s a y.run).isSome)) :
    answerWith (Q := Q) (R := R) H expandA sl plant ω (.handoff n rq named) s = pure ([], s) := by
  simp only [answerWith, hy, ha, hn]
  split
  · rename_i outs key ho hk
    exact absurd ⟨⟨outs, ho⟩, by rw [hk]; rfl⟩ h
  · rfl
theorem answer_handoff_none (h : ∀ y a ns, s.batches[n]? = some y → y.party = .inl a → y.nonces ≠ some ns) :
    answerWith (Q := Q) (R := R) H expandA sl plant ω (.handoff n rq named) s = pure ([], s) := by
  simp only [answerWith]
  split
  · rename_i y hy
    split
    · rename_i a ns ha hn
      exact absurd hn (h y a ns hy ha)
    · rfl
  · rfl
end Prog

/-- Two hand-offs under one label send the same when the shifts of the streams to the honest signers add up to the change of the
values handed off. -/
theorem twin_handProg (sh : Label p → ℕ → Fin p.M → Fin p.N → Layer.Share L p.N) (s : State p L) (n : ℕ) (rq : Request p)
    (named : ℕ → Fin p.N → Layer.Share L p.N) (a : Fin p.M) (lab : Label p) (v v' : ℕ → Layer.Share L p.N)
    (hv : ∀ g ∈ rq.groups, v g - v' g = ∑ j ∈ rq.signers, if j ∈ p.Cs then 0 else sh lab g a j) :
    TwinD (fun y y' => y = y' ∧ y.2 = { s with spent := s.spent ++ rq.groups.map (n, ·), said := (a, .label lab) :: s.said })
      ((handProg (Q := Empty) (R := fun _ => Unit) s n rq named a lab v).via (shiftVia sh)) (handProg s n rq named a lab v') := by
  unfold handProg
  rw [via_bind, via_mapM]
  refine twin_bind (twin_mapM _ fun g hg => ?_) fun u u' e => twin_pure ⟨by rw [e], rfl⟩
  rw [via_bind, via_each]
  refine twin_bind (twin_each (P := fun j (u u' : Layer.Share L p.N) => j ∈ rq.signers →
    u = u' + if j ∈ p.Cs then 0 else sh lab g a j) fun j => ?_) fun u u' h => twin_pure ?_
  · by_cases hj : j ∈ rq.signers
    · by_cases hc : j ∈ p.Cs
      · simp only [if_pos hj, if_pos hc, via_pure]
        exact twin_pure fun _ => (add_zero _).symm
      · simp only [if_pos hj, if_neg hc]
        exact (twin_stream sh lab g a j).mono fun u v e _ => e
    · simp only [if_neg hj, via_pure]
      exact twin_pure fun h => absurd h hj
  · unfold Deal.handoffSent
    rw [sum_congr rfl h, sum_add_distrib, ← hv g hg]
    abel

/-- A set of `T` signers has an honest member, so a least one. -/
theorem exists_least (hp : p.Ok) {S : Finset (Fin p.N)} (hS : #S = p.T) :
    ∃ j₀ ∈ S \ p.Cs, (S \ p.Cs).min = (j₀ : WithTop (Fin p.N)) := by
  have hcard : #(S ∩ p.Cs) < #S := hS ▸ lt_of_le_of_lt (card_le_card inter_subset_right) hp.2.2.2.2.2.1
  obtain ⟨j, hj⟩ := exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨j₀, h⟩ := min_of_mem (mem_sdiff.2 ⟨hj.1, fun h => hj.2 (mem_inter.2 ⟨hj.1, h⟩)⟩)
  exact ⟨j₀, mem_of_min h, h⟩

section Step
variable {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {gp n : ℕ} {π : State p L} {ω₁ : Table p L} {x : Draws p L n}
/-- The hand-off of the game on the linked table, with shifted streams, and on the simulator's table. -/
theorem twin_handoff (hp : p.Ok) (hL : Linked H expandA sl gp n π ω₁ x) (plant : Plant p L) (n' : ℕ) (rq : Request p)
    (named : ℕ → Fin p.N → Layer.Share L p.N) {s : State p L} (hr : Reached H expandA sl ω₁ s) (hl : Later H expandA sl ω₁ s π) :
    TwinD (fun y y' => y = y' ∧ y.2.born = s.born ∧ y.2.takes = s.takes ∧ y.2.keys = s.keys ∧ y.2.msg1 = s.msg1 ∧
        y.2.e2 = s.e2 ∧ y.2.v3 = s.v3)
      ((answerWith (Q := Empty) (R := fun _ => Unit) H expandA sl (fun _ _ _ _ v => v) ω₁ (.handoff n' rq named) s).via
        (shiftVia (shiftOf expandA sl gp π ω₁ x)))
      (answerWith (Q := Empty) (R := fun _ => Unit) H expandA sl plant x.1 (.handoff n' rq named) s) := by
  have still : TwinD (fun y y' : List (Layer.Share L p.N) × State p L => y = y' ∧ y.2.born = s.born ∧ y.2.takes = s.takes ∧
      y.2.keys = s.keys ∧ y.2.msg1 = s.msg1 ∧ y.2.e2 = s.e2 ∧ y.2.v3 = s.v3)
      ((pure ([], s) : Act p L Empty (fun _ => Unit) _).via (shiftVia (shiftOf expandA sl gp π ω₁ x))) (pure ([], s)) :=
    twin_pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_cases hy : ∃ y a ns, s.batches[n']? = some y ∧ y.party = .inl a ∧ y.nonces = some ns
  swap
  · have h : ∀ y a ns, s.batches[n']? = some y → y.party = .inl a → y.nonces ≠ some ns :=
      fun y a ns h1 h2 h3 => hy ⟨y, a, ns, h1, h2, h3⟩
    rw [answer_handoff_none H expandA sl _ ω₁ rq named h, answer_handoff_none H expandA sl _ x.1 rq named h]
    exact still
  obtain ⟨y, a, ns, hy, ha, hn⟩ := hy
  have hiff : ((∃ outs, y.signAt expandA ω₁ y.view = .pass outs) ∧ (helperKey expandA sl ω₁ s a y.run).isSome) ↔
      ((∃ outs, y.signAt expandA x.1 y.view = .pass outs) ∧ (helperKey expandA sl x.1 s a y.run).isSome) := by
    by_cases hpl : π.born[gp]? = some y.run
    · have e := congrArg Option.isSome (hL.helperPub _ s a hpl hr hl)
      rw [Option.isSome_map, Option.isSome_map] at e
      rw [(hL.passes _ s n' y hpl hr hl hy rfl).1, e]
    · rw [(hL.agree _ hpl).signAt_eq expandA y rfl, (hL.agree _ hpl).helperKey_eq expandA sl s a]
  by_cases h₁ : (∃ outs, y.signAt expandA ω₁ y.view = .pass outs) ∧ (helperKey expandA sl ω₁ s a y.run).isSome
  swap
  · rw [answer_handoff_stop H expandA sl _ ω₁ rq named hy ha hn h₁,
      answer_handoff_stop H expandA sl _ x.1 rq named hy ha hn (hiff.not.1 h₁)]
    exact still
  obtain ⟨⟨o₂, ho₂⟩, hk₂⟩ := hiff.1 h₁
  obtain ⟨⟨o₁, ho₁⟩, hk₁⟩ := h₁
  obtain ⟨k₁, hk₁⟩ := Option.isSome_iff_exists.1 hk₁
  obtain ⟨k₂, hk₂⟩ := Option.isSome_iff_exists.1 hk₂
  rw [answer_handoff_pass H expandA sl _ ω₁ rq named hy ha hn ho₁ hk₁,
    answer_handoff_pass H expandA sl _ x.1 rq named hy ha hn ho₂ hk₂]
  split
  swap
  · exact still
  rename_i hc
  have hpub : handPub rq o₁ = handPub rq o₂ := by
    refine List.map_congr_left fun g hg => ?_
    have hg' := (hc.2.2 g hg).1
    rw [dif_pos hg', dif_pos hg', Option.map_some, Option.map_some]
    by_cases hpl : π.born[gp]? = some y.run
    · rw [(hL.passes _ s n' y hpl hr hl hy rfl).2 o₁ o₂ ho₁ ho₂]
    · rw [(hL.agree _ hpl).signAt_eq expandA y rfl, ho₂] at ho₁
      rw [Plan.pass.inj ho₁]
  rw [hpub]
  refine (twin_handProg _ s n' rq named a _ _ _ fun g hg => ?_).mono fun u u' e =>
    ⟨e.1, by rw [e.2], by rw [e.2], by rw [e.2], by rw [e.2], by rw [e.2], by rw [e.2]⟩
  have hg' := (hc.2.2 g hg).1
  by_cases hpl : π.born[gp]? = some y.run
  · obtain ⟨j, hj, hjc, -⟩ := ((Reached.core hr).batch n' y hy).own
    obtain rfl : j = a := Sum.inl.inj (hj.symm.trans ha)
    obtain ⟨j₀, hj₀, hmin⟩ := exists_least hp hc.1.2.2.1
    have hpass : (y.signAt expandA ω₁ y.view).Passed := by rw [ho₁]; trivial
    rw [sum_eq_single_of_mem j₀ (mem_sdiff.1 hj₀).1 fun i _ hi => ?_, if_neg (mem_sdiff.1 hj₀).2, shiftOf,
      if_pos ⟨hpl, hjc, hmin⟩, sentShare_later hr hl hy ha hn hpass ω₁ ho₁ hk₁ rq _ g hg',
      sentShare_later hr hl hy ha hn hpass x.1 ho₂ hk₂ rq _ g hg']
    · simp only [handVal, dif_pos hg']
    · split
      · rfl
      · rw [shiftOf, if_neg]
        rintro ⟨-, -, h⟩
        exact hi (WithTop.coe_inj.1 (h.symm.trans hmin))
  · rw [(hL.agree _ hpl).signAt_eq expandA y rfl, ho₂] at ho₁
    rw [(hL.agree _ hpl).helperKey_eq expandA sl s a, hk₂] at hk₁
    rw [← Plan.pass.inj ho₁, ← Option.some.inj hk₁, sub_self]
    refine (sum_eq_zero fun j _ => ?_).symm
    split
    · rfl
    · exact if_neg fun h => hpl h.1
end Step
end Rounds

/-- **The step of the hand-off.** -/
theorem stepHandoff : StepHandoff := by
  intro p L sl H expandA gp n π ω₁ x hp hL mv hmv s w hr hl hb
  cases mv with
  | handoff n' rq named =>
    rw [Rounds.hostReal_eq, midHost, midAnswer_host H expandA sl gp n _ _ _ _ _ _ w (by simp) rfl hb.cache, hb.sim]
    refine Rounds.twin_map_right _ ((Rounds.twin_handoff hp hL _ n' rq named hr hl).mono ?_)
    rintro y _ ⟨rfl, h1, h2, h3, h4, h5, h6⟩ -
    exact ⟨rfl, Rounds.keep_still hb h1 h2 h3 (fun r a _ _ => by rw [h4, h5]; exact ⟨rfl, rfl⟩) fun a j h => by rwa [h6]⟩
  | _ => simp at hmv
end GyreHelped.Engine
