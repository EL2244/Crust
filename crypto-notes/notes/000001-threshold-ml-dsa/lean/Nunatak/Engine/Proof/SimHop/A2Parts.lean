import Nunatak.Engine.Proof.SimHop.A2Ops
/-! # Hop A2: naming, signing and joining

The three parts of a step where the two hooks differ or where `fill` reads what the step changes: a naming call with the
engine's note of the name (the compact simulator plants; `SimHop.plantSwap`), a step of signing (it keeps each nonce's pieces),
and the joining of a batch (the records from the waiting values have the law of the redrawn ones). -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Function Common Nunatak.Engine.Hosts Nunatak.Engine.Coin
open Nunatak.Protocol hiding leaves_bind leaves_pure leaves_map leaves_mono
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {F : Field₂} {M : EtaMac} [EarlyRule] {H : Bytes → Out} {E : Rho → Mat} {Fpr : PairKey → Sid → Seed F M}
  {c : Corruption} {a : Rho × Mat} {s : Pair} {named : Party → ModPair} {keys : Party → PairKey}

omit [EarlyRule] in
/-- A step that ends with an engine's state that has the names, the batches that joined and the index of the start. -/
theorem cpl_end {β : Type} {z₀ z : RState F M} {rs : RandState F M} (b : β) (hn : z.names = z₀.names)
    (hs : z.settled = z₀.settled) (hi : z.index = z₀.index) :
    Cpl (oracles (F := F) (M := M) H E) (fill a.2 named Fpr c keys z₀ rs) (fun ps => pure (b, (z, ps))) (pure (b, (z, rs)))
      (liftStep Fpr c a named keys) DeadStep :=
  Cpl.pure (by unfold liftStep; rw [fill_congr a.2 named Fpr c keys rs hn hs hi])

omit [EarlyRule] in
/-- Two programs that end dead. -/
theorem cpl_dead {β : Type} {μ : PMF (PState F M)} {p₁ : PState F M → EProg H E F M (β × (RState F M × PState F M))}
    {p₂ : EProg H E F M (β × (RState F M × RandState F M))} (h₁ : ∀ ps, Leaves DeadStep (p₁ ps)) (h₂ : Leaves DeadStep p₂) :
    Cpl (oracles H E) μ p₁ p₂ (liftStep Fpr c a named keys) DeadStep :=
  Cpl.dead h₁ (leaves_mono h₂ fun b hb b' h' => by
    obtain ⟨ps, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h'
    exact hb)

/-! ## Naming -/
theorem oraC_sid (rq : Request) (ps : PState F M) :
    (hookCompact H E Fpr c a s named keys).ora (.inr (.sid rq)) ps = call (Sum.inr (Call.sid rq)) >>= fun sd : Sid =>
      if c.active ∧ (signerOf c rq.plan.roles).isSome ∧ rq.plan.Ok ∧ ps.seeds (c.party, sd) = none then
        plantP c a.2 named rq sd (knownOf Fpr keys rq) (ps.hiddenAt c) ps.planted (ps.heldX (hiddenPiece c rq.plan.roles)) >>=
          fun r => pure (sd, waitAt (plantAt c ps (rq, sd) r.1) sd r.2)
      else pure (sd, ps) := by
  unfold hookCompact
  simp only [waitAt, plantAt]
  rfl

omit [EarlyRule] in
theorem not_clash_of_live {z : RState F M} {rq : Request} {sd : Sid} (h : (z.named rq sd).Live) :
    (∀ x ∈ z.names, x.2 = sd → x.1 = rq) ∧ (sd ∈ z.read → ∃ x ∈ z.names, x.2 = sd) := by
  have key : ∀ y : RState F M, (y.slip .clash (y.clash rq sd)).slips = [] →
      (∀ x ∈ y.names, x.2 = sd → x.1 = rq) ∧ (sd ∈ y.read → ∃ x ∈ y.names, x.2 = sd) := by
    intro y hy
    have hc : ¬ y.clash rq sd := by
      intro hc; unfold RState.slip at hy; rw [if_pos hc] at hy; simp at hy
    unfold RState.clash at hc
    push Not at hc
    exact ⟨hc.1, hc.2⟩
  unfold RState.Live RState.named at h
  split_ifs at h
  · obtain ⟨h1, h2⟩ := key _ h
    exact ⟨h1, fun m => h2 (List.mem_append_left _ m)⟩
  · exact key _ h

/-- On a live result, the naming call draws what `fill` draws for the new entry. -/
theorem plant_same {z : RState F M} {rs : RandState F M} (hz : ∀ sd ∈ z.settled, ∃ x ∈ z.names, x.2 = sd)
    (hS : Assemble.Side z rs) {rq : Request} {sd : Sid} (hl : (z.named rq sd).Live) {ps : PState F M}
    (h : Over c z rs z.names ps) {β : Type} (k : Sid × PState F M → EProg H E F M β) :
    ((if c.active ∧ (signerOf c rq.plan.roles).isSome ∧ rq.plan.Ok ∧ ps.seeds (c.party, sd) = none then
        plantP c a.2 named rq sd (knownOf Fpr keys rq) (ps.hiddenAt c) ps.planted (ps.heldX (hiddenPiece c rq.plan.roles)) >>=
          fun r => pure (sd, waitAt (plantAt c ps (rq, sd) r.1) sd r.2)
      else pure (sd, ps)) >>= k).Same
      (sample (fillName a.2 named Fpr c keys z rs ps (rq, sd)) >>= fun ps' => k (sd, ps')) := by
  obtain ⟨h1, h2⟩ := not_clash_of_live hl
  rw [fillName_eq]
  by_cases hc : Plants c rq ∧ ps.planted sd = none
  · have hnm : ∀ x ∈ z.names, x.2 ≠ sd := fun x hx e => by
      have := h.all x hx (by rw [h1 x hx e]; exact hc.1)
      rw [e] at this; exact this hc.2
    have hrs : rs.seeds (c.party, sd) = none := by
      by_contra hn
      rcases hS.held c.party sd (Option.isSome_iff_ne_none.2 hn) with m | m
      · obtain ⟨x, hx, e⟩ := List.mem_map.1 m; exact hnm x hx e
      · obtain ⟨x, hx, e⟩ := h2 m; exact hnm x hx e
    have hps : ps.seeds (c.party, sd) = none := by rw [h.free _ _ (.inr hc.2), hrs]
    have hset : sd ∉ z.settled := fun m => by obtain ⟨x, hx, e⟩ := hz sd m; exact hnm x hx e
    have eL : seedLaw c rs sd = unif (Seed F M) := by unfold seedLaw; rw [hrs]
    rw [if_pos ⟨hc.1.1, hc.1.2.1, hc.1.2.2, hps⟩, if_pos hc, eL]
    simp only [if_neg hset, bind_assoc, pure_bind]
    refine ((plantSwap F M c a.2 named rq sd _ _ _ _).left _).trans ?_
    simp only [bind_assoc, pure_bind]
    refine Prog.Same.trans ?_ (Prog.Same.sample_bind _ _ _).symm
    exact Prog.Same.right _ fun θ => (Prog.Same.sample_map (waitLaw a.2 named Fpr c keys ps (rq, sd) θ)
      (fun ω => waitAt (plantAt c ps (rq, sd) θ) sd ω) fun ps' => k (sd, ps')).symm
  · have hc' : ¬ (c.active ∧ (signerOf c rq.plan.roles).isSome ∧ rq.plan.Ok ∧ ps.seeds (c.party, sd) = none) := by
      rintro ⟨a1, a2, a3, a4⟩
      refine hc ⟨⟨a1, a2, a3⟩, ?_⟩
      by_contra hp
      obtain ⟨rq', e⟩ := Option.ne_none_iff_exists'.1 hp
      exact (h.seed _ _ e).1 a4
    rw [if_neg hc', if_neg hc]
    exact (Prog.Same.sample_pure ps fun ps' => k (sd, ps')).symm

/-- **A naming call** and what follows it, which notes the name: on live results the compact simulator plants what `fill`
draws for the new entry, and a clash ends dead. -/
theorem cpl_sid {β : Type} {z₀ z : RState F M} {rs : RandState F M} (hn : z.names = z₀.names) (hs : z.settled = z₀.settled)
    (hi : z.index = z₀.index) (hz : ∀ sd ∈ z.settled, ∃ x ∈ z.names, x.2 = sd) (hS : Assemble.Side z rs) {rq : Request}
    {k₁ : Sid × PState F M → EProg H E F M (β × (RState F M × PState F M))}
    {k₂ : Sid × RandState F M → EProg H E F M (β × (RState F M × RandState F M))}
    (d₁ : ∀ sd ps, Leaves (fun r => (z.named rq sd).slips <+: r.2.1.slips) (k₁ (sd, ps)))
    (d₂ : ∀ sd, Leaves (fun r => (z.named rq sd).slips <+: r.2.1.slips) (k₂ (sd, rs)))
    (hk : ∀ sd, (z.named rq sd).Live → Cpl (oracles H E) (fill a.2 named Fpr c keys (z.named rq sd) rs)
      (fun ps => k₁ (sd, ps)) (k₂ (sd, rs)) (liftStep Fpr c a named keys) DeadStep) :
    Cpl (oracles H E) (fill a.2 named Fpr c keys z₀ rs)
      (fun ps => (hookCompact H E Fpr c a s named keys).ora (.inr (.sid rq)) ps >>= k₁)
      ((hookRedraw H E Fpr c a s named keys).ora (.inr (.sid rq)) rs >>= k₂) (liftStep Fpr c a named keys) DeadStep := by
  rw [← fill_congr a.2 named Fpr c keys rs hn hs hi]
  have e₂ : ((hookRedraw H E Fpr c a s named keys).ora (.inr (.sid rq)) rs >>= k₂) =
      call (Sum.inr (Call.sid rq)) >>= fun sd : Sid => k₂ (sd, rs) := rfl
  rw [e₂]
  refine Cpl.eq_on (fun ps _ => by rw [oraC_sid, bind_assoc]) (Cpl.shared _ fun sd => ?_)
  have dead : ∀ {σ : Type} {p : EProg H E F M (β × (RState F M × σ))}, ¬ (z.named rq sd).Live →
      Leaves (fun r => (z.named rq sd).slips <+: r.2.1.slips) p → Leaves DeadStep p := fun hl h =>
    leaves_mono h fun r hr e => hl (by unfold RState.Live at e ⊢; rw [e] at hr; exact List.prefix_nil.1 hr)
  by_cases hl : (z.named rq sd).Live
  · refine Cpl.same (fun ps hps => plant_same hz hS hl (over_fill hps) k₁) (Cpl.draw_left ?_)
    rw [← fill_named]
    exact hk sd hl
  · refine cpl_dead (fun ps => ?_) (dead hl (d₂ sd))
    split_ifs
    · rw [bind_assoc]
      exact leaves_bind_all _ fun r => dead hl (d₁ sd _)
    · exact dead hl (d₁ sd _)

/-! ## Signing -/
/-- **A step of signing.** -/
theorem cpl_sign (z : RState F M) (rs : RandState F M) {x : Protocol.Ask M} (hx : IsStep x) :
    Cpl (oracles H E) (fill a.2 named Fpr c keys z rs)
      (fun ps => (fun r => (r.1, (z, r.2))) <$> (hookCompact H E Fpr c a s named keys).sign x ps)
      ((fun r => (r.1, (z, r.2))) <$> (hookRedraw H E Fpr c a s named keys).sign x rs)
      (liftStep Fpr c a named keys) DeadStep := by
  have e₁ : ∀ ps ∈ (fill a.2 named Fpr c keys z rs).support,
      (fun r => (r.1, (z, r.2))) <$> (hookCompact H E Fpr c a s named keys).sign x ps =
      ((Protocol.parties (EW H E) c a s (truePiece c s named) (.inr x) rs.proto).via fun y => call (Sum.inl y)) >>=
        fun r => pure (r.1, (z, protoP r.2 ps)) := by
    intro ps hps
    rw [← (over_fill hps).proto]
    unfold hookCompact
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    rfl
  have e₂ : (fun r => (r.1, (z, r.2))) <$> (hookRedraw H E Fpr c a s named keys).sign x rs =
      ((Protocol.parties (EW H E) c a s (truePiece c s named) (.inr x) rs.proto).via fun y => call (Sum.inl y)) >>=
        fun r => pure (r.1, (z, { rs with proto := r.2 })) := by
    unfold hookRedraw hookRandom Hook.random
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  rw [e₂]
  refine Cpl.eq_on e₁ (Cpl.shared_of (lv_via (Assemble.parties_pieces (EW H E) a s (truePiece c s named) c hx rs.proto) _)
    fun r hr => Cpl.pure ?_)
  unfold liftStep
  rw [fill_proto a.2 named Fpr c keys z rs r.2 hr, PMF.map_comp]
  rfl

/-! ## Joining -/
omit [EarlyRule] in
theorem roles_hidden (roles : Roles) : roles (lacking (hiddenPiece c roles)) = c.party := by
  simp [hiddenPiece, Corruption.role]
omit [EarlyRule] in
theorem roles_ne {roles : Roles} {L : Piece} (h : L ≠ hiddenPiece c roles) : roles (lacking L) ≠ c.party := by
  intro e
  apply h
  rw [hiddenPiece, Corruption.role, ← e]
  simp

/-- **The joining of a batch**, with the engine's note of its indices. -/
theorem cpl_settle {β : Type} (b : β) {z₀ z : RState F M} {rs₀ rs : RandState F M} (hn : z.names = z₀.names)
    (hs : z.settled = z₀.settled) (hi : z.index = z₀.index) (hN : z₀.Names) {rq : Request} {sd : Sid} (hm : (rq, sd) ∈ z₀.names)
    (hok : rq.plan.Ok) (hns : sd ∉ z.settled) (hidx : ∀ e ∈ z₀.index, e.2 < rs₀.proto.nonces.length)
    (hold : ∀ o ∈ rq.plan.old, (∃ i, ((o.1, o.2.val), i) ∈ z₀.index) ∧ ∃ rq', (rq', o.1) ∈ z₀.names ∧ rq'.plan.Ok ∧
      rq'.plan.roles = rq.plan.roles ∧ o.2.val < rq'.plan.fresh) {seed : Piece → Sid → Seed F M}
    (hseed : SeedsPost Fpr c keys rq sd rs₀ seed rs) :
    Cpl (oracles H E) (fill a.2 named Fpr c keys z₀ rs)
      (fun ps => (hookCompact H E Fpr c a s named keys).settle seed rq sd z ps >>= fun r => pure (b, (z.join rq sd r.2, r.1)))
      ((hookRedraw H E Fpr c a s named keys).settle seed rq sd z rs >>= fun r => pure (b, (z.join rq sd r.2, r.1)))
      (liftStep Fpr c a named keys) DeadStep := by
  rw [← hseed.1] at hidx
  let R : Laws.Fields M → Protocol.State M × List ℕ := fun ω =>
    ideal c a.2 (truePiece c s named) (seedsWith c rq.plan.roles sd seed ω) rq sd z rs.proto
  have eK : ((hookRedraw H E Fpr c a s named keys).settle seed rq sd z rs >>= fun r => pure (b, (z.join rq sd r.2, r.1))) =
      sample (redrawFields c a.2 (truePiece c s named) seed rq sd z rs.proto) >>= fun ω =>
        pure (b, (z.join rq sd (R ω).2, { rs with proto := (R ω).1 })) := rfl
  have eJ : ∀ ω, liftStep Fpr c a named keys (b, (z.join rq sd (R ω).2, { rs with proto := (R ω).1 })) =
      (fill a.2 named Fpr c keys (z₀.join rq sd (R ω).2) { rs with proto := (R ω).1 }).map
        fun ps => (b, (z.join rq sd (R ω).2, ps)) := fun ω => by
    unfold liftStep
    dsimp only
    rw [fill_congr a.2 named Fpr c keys (z := z₀.join rq sd (R ω).2) (z' := z.join rq sd (R ω).2) _ hn
      (by simp only [RState.join, hs])
      (by simp only [RState.join, hi])]
  rw [eK]
  by_cases hP : Plants c rq
  · have hhid : ∀ s', (s' = sd ∨ s' ∈ rq.plan.old.map (·.1)) →
        rs.seeds (c.party, s') = some (seed (hiddenPiece c rq.plan.roles) s') := fun s' h => by
      have := hseed.2 (hiddenPiece c rq.plan.roles) s' h
      rwa [roles_hidden, seedAt, if_pos (show hiddenKey c c.party from fun _ => rfl)] at this
    obtain ⟨hw, hfill⟩ := fill_join_planted (A := a.2) (piece := named) (Fpr := Fpr) (keys := keys) hN hm hP (hs ▸ hns) hidx
      (fun o ho => (hold o ho).2) (hhid sd (.inl rfl)) R _ (fun _ => rfl) (fun _ => rfl)
      (fun ω k => by simp only [seedsWith, and_self, if_true]; rfl)
      (redrawFields c a.2 (truePiece c s named) seed rq sd z rs.proto) (fun l ps h hrec =>
        (Assemble.settleRecords_at c a.2 s named Fpr keys rq sd seed z rs.proto ps hP (fun L hL s' h' => by
            have := hseed.2 L s' h'
            rw [seedAt, if_neg fun hk => roles_ne hL (hk hP.1)] at this
            exact (Option.some.inj this).symm)
          (fun s' h' => by unfold PState.hiddenAt; rw [h.held _ _ (hhid s' h')]; rfl) h.proto (h.index.trans hi.symm)
          (fun o ho => hi ▸ (hold o ho).1) hrec).symm) (Classical.arbitrary _)
    refine Cpl.eq_on (p₁' := fun ps => pure (b, (z.join rq sd (R ((ps.waiting sd).getD (Classical.arbitrary _))).2,
      joinP rq sd (R ((ps.waiting sd).getD (Classical.arbitrary _))) ps))) (fun ps hps => ?_) (Cpl.pure_draw ?_)
    · obtain ⟨ω, hω⟩ := Option.isSome_iff_exists.1 (hw ps hps)
      have hp := (over_fill hps).proto
      unfold hookCompact
      simp only [hω, Option.getD_some, joinP, R, hp, pure_bind]
    · have := congrArg (PMF.map fun r : List ℕ × PState F M => (b, (z.join rq sd r.1, r.2))) hfill
      rw [PMF.map_comp, PMF.map_bind] at this
      refine this.trans ?_
      congr 1
      funext ω
      rw [eJ, PMF.map_comp]
      rfl
  · have hnp : ¬ Planted c z₀ sd := fun ⟨x, hx, e, h⟩ => hP ((show x.1 = rq from hN.one x hx _ hm e) ▸ h)
    have eκ : redrawFields c a.2 (truePiece c s named) seed rq sd z rs.proto = unif (Laws.Fields M) := by
      have : (if c.active then signerOf c rq.plan.roles else none) = none := by
        split_ifs with ha
        · by_contra h
          exact hP ⟨ha, Option.isSome_iff_ne_none.2 h, hok⟩
        · rfl
      unfold redrawFields
      rw [this]
    rw [eκ]
    refine Cpl.eq_on (p₁' := fun ps => sample (unif (Laws.Fields M)) >>= fun ω =>
      pure (b, (z.join rq sd (R ω).2, joinP rq sd (R ω) ps))) (fun ps hps => ?_) (Cpl.shared _ fun ω => Cpl.pure ?_)
    · have h := over_fill hps
      have hω : ps.waiting sd = none := h.waiting sd (by
        by_contra hp
        obtain ⟨rq', e⟩ := Option.ne_none_iff_exists'.1 hp
        exact hnp ⟨_, (h.seed _ _ e).2.2, rfl, (h.seed _ _ e).2.1⟩)
      unfold hookCompact
      simp only [hω, joinP, R, h.proto, bind_assoc, pure_bind]
    · rw [eJ, fill_join_free rq hnp hidx (ρ := R ω) rfl, PMF.map_comp]
      rfl
end Nunatak.Engine.SimHop
