import Nunatak.Engine.Proof.Delivers.Honest
import Nunatak.Proof.Completes
/-! # Batches in turn, and a batch that signs -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000

variable {F : Field₂} {M : EtaMac} (o : (x : Call F M) → Call.Reply F M x)

theorem trueRecords_joined {A : Mat} {piece : Party → ModPair} {Fpr : PairKey → Sid → Seed F M} {key : Party → PairKey}
    {rq : Request} (sd : Sid) {z : RState F M} {st : Protocol.State M} (ok : rq.plan.Ok)
    (stock : ∀ x ∈ rq.plan.old, InStock Fpr key z st rq.plan.roles x) (h : TrueRecords A piece st) :
    TrueRecords A piece (joined A piece Fpr key rq sd z st) := by
  refine ⟨fun n hn => ?_, fun t ht => ?_⟩
  · rcases List.mem_append.1 hn with hn | hn
    · exact h.1 n hn
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hn
      rfl
  · rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨n, h1, h2⟩ := h.2 t ht
      exact ⟨n, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1).trans h1, h2⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
      rw [List.mem_range] at ha
      have hj : rq.plan.placeOf a < rq.plan.nonces := by
        refine ok.2.2.2.2.1 _ ?_
        rw [Plan.placeOf, List.getD_eq_getElem _ _ ha]
        exact List.getElem_mem _
      simp only [newAttempt, newBatch, macKeys_self, not_at, if_false]
      generalize rq.plan.placeOf a = j at hj ⊢
      by_cases hf : j < rq.plan.fresh
      · refine ⟨⟨rq.plan.roles, fun K => noncePiece (seedOf F M Fpr key rq.plan.roles K) sd rq.plan j,
          gOf fun K => noncePiece (seedOf F M Fpr key rq.plan.roles K) sd rq.plan j, fun _ => none, fun _ => false⟩, ?_, rfl, rfl,
          fun i => ⟨rfl, rfl⟩⟩
        simp only [joined, if_pos hf, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_map, List.getElem?_range hf, Option.map_some]
      · have hl : j - rq.plan.fresh < rq.plan.old.length := by unfold Plan.nonces at hj; omega
        have hx : rq.plan.oldAt j = some rq.plan.old[j - rq.plan.fresh] := (if_neg hf).trans (List.getElem?_eq_getElem hl)
        obtain ⟨k, n, h1, h2, h3, h4, h5⟩ := (stock _ (oldAt_mem hx)).2
        refine ⟨n, ?_, h3, ?_, fun i => ⟨by rw [h3], ?_⟩⟩
        · rw [if_neg hf, hx, Option.bind_some, h1]
          exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1).trans h2
        · simp only [h4, noncePiece, hx]
        · simp only [h4, h5, noncePiece, hx]

namespace Ctx
variable {G : Ctx F M}
/-- What holds after the batches `past` were delivered in turn from the empty states. -/
structure Past (G : Ctx F M) (next : List (Request × Sid) → Plan) (past : List (Request × Sid)) (z : RState F M)
    (st : Protocol.State M) : Prop where
  runs : z.runs.length = 2 * past.length
  plans : ∀ k (hk : k < past.length), past[k].1.plan = next (past.take k)
  settled : z.settled = past.map (·.2)
  stock : ∀ b ∈ past, ∀ k : Fin cap, k.val < b.1.plan.fresh → InStock G.Fpr G.key z st b.1.plan.roles (b.2, k)
  unused : ∀ s, s ∉ past.map (·.2) → Unused z s
  attempts : st.attempts.length = (past.map (·.1.plan.attempts.length)).sum
  records : TrueRecords G.a.2 G.piece st
theorem Past.old {next : List (Request × Sid) → Plan} (hn : Follows next) {past : List (Request × Sid)} {z : RState F M}
    {st : Protocol.State M} (h : Past G next past z st) :
    ∀ x ∈ (next past).old, InStock G.Fpr G.key z st (next past).roles x := by
  intro x hx
  obtain ⟨b, hb, e1, e2, e3⟩ := (hn past).2 x hx
  have := h.stock b hb x.2 e3
  rwa [e1, e2] at this
theorem Past.step {next : List (Request × Sid) → Plan} (hn : Follows next) {past : List (Request × Sid)} {z z' : RState F M}
    {st st' : Protocol.State M} (h : Past G next past z st) {rq : Request} {sd : Sid} (hp : rq.plan = next past)
    (d : Done G rq sd z st z' st') : Past G next (past ++ [(rq, sd)]) z' st' := by
  obtain ⟨r₀, r₁, hr, -⟩ := d.delivered.runs
  refine ⟨by rw [hr, List.length_append, List.length_append, h.runs]; rfl, fun k hk => ?_,
    by rw [d.delivered.settled, h.settled, List.map_append]; rfl, fun b hb k hk => ?_, fun s hs => ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_singleton] at hk
    rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with hk | rfl
    · rw [List.getElem_append_left hk, List.take_append_of_le_length hk.le]
      exact h.plans k hk
    · simp [hp]
  · rcases List.mem_append.1 hb with hb | hb
    · exact d.delivered.old _ _ (h.stock b hb k hk)
    · obtain rfl := List.mem_singleton.1 hb
      exact d.delivered.fresh k hk
  · rw [List.map_append, List.mem_append, not_or] at hs
    refine d.unused s (fun e => hs.2 (by simp [e])) (fun hx => hs.1 ?_) (h.unused s hs.1)
    obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, hb, e1, -⟩ := (hn past).2 x (by rw [← hp]; exact hx')
    exact List.mem_map.2 ⟨b, hb, e1⟩
  · rw [d.delivered.records]
    simp [joined, h.attempts]
  · rw [d.delivered.records]
    exact trueRecords_joined sd (hp ▸ (hn past).1) (hp ▸ h.old hn) h.records

variable [EarlyRule] (W : World)
theorem on_prefix (next : List (Request × Sid) → Plan) (n : ℕ) : ∀ (past : List (Request × Sid))
    (u : RState F M × Protocol.State M), On o (fun r => past <+: r.1.1) ((inTurn (W := W) next n past).serve (G.eng W) u) := by
  induction n with
  | zero => exact fun past u => List.prefix_refl past
  | succ n ih =>
    intro past u
    rw [inTurn, serve_seq]
    refine on_seq o (on_true o _) ?_
    rintro ⟨_ | ⟨rq, sd, ok⟩, u'⟩ -
    · exact List.prefix_refl past
    · cases ok
      · exact List.prefix_append past _
      · exact on_mono o (ih _ u') fun r hr => (List.prefix_append past _).trans hr
theorem on_turns (K : Known) (hc : ∀ roles r, ¬ G.c.At roles r) {next : List (Request × Sid) → Plan} (hn : Follows next)
    (n : ℕ) : ∀ (past : List (Request × Sid)) (z : RState F M) (st : Protocol.State M), Past G next past z st →
    On o (fun r => (r.1.1.map (·.2)).Nodup → r.1.2 = true ∧ r.1.1.length = past.length + n ∧ Past G next r.1.1 r.2.1 r.2.2)
      ((inTurn (W := W) next n past).serve (G.eng W) (z, st)) := by
  induction n with
  | zero => exact fun past z st h _ => ⟨rfl, rfl, h⟩
  | succ n ih =>
    intro past z st h
    rw [inTurn, serve_seq, ← h.runs]
    refine on_seq o (on_honest o W K hc (hn past).1 (h.old hn)) ?_
    rintro ⟨x, z', st'⟩ ⟨rq, sd, ok, rfl, hp, hd⟩
    by_cases hs : sd ∈ past.map (·.2)
    · have bad {l : List (Request × Sid)} (hl : past ++ [(rq, sd)] <+: l) : ¬ (l.map (·.2)).Nodup := fun hl' => by
        have := hl'.sublist (hl.sublist.map _)
        rw [List.map_append, List.nodup_append] at this
        exact this.2.2 _ hs _ (by simp) rfl
      cases ok
      · exact fun hl => absurd hl (bad (List.prefix_refl _))
      · exact on_mono o (on_prefix o W next n _ _) fun r hr hl => absurd hl (bad hr)
    · obtain ⟨rfl, d⟩ := hd (h.unused sd hs)
      refine on_mono o (ih _ z' st' (h.step hn hp d)) fun r hr hl => ⟨(hr hl).1, ?_, (hr hl).2.2⟩
      rw [(hr hl).2.1, List.length_append, List.length_singleton]
      omega
end Ctx

theorem deliversInTurn (K : Known) : DeliversInTurn := by
  intro _ W F M Fpr key p a s piece next N hn
  refine leaves_aside _ fun o => on_mono o (Ctx.on_turns (G := ⟨⟨p, false⟩, a, s, piece, Fpr, key⟩) o W K
    (fun _ _ => (not_at _ _ _).1) hn N [] (RState.init F M) ⟨[], [], [], []⟩
    ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k), rfl, fun b hb => absurd hb List.not_mem_nil, fun s _ => unused_init s, rfl,
      fun n hn => absurd hn List.not_mem_nil, fun t ht => absurd ht List.not_mem_nil⟩) fun r hr hl => ?_
  obtain ⟨h1, h2, h3⟩ := hr hl
  exact ⟨h1, h2.trans (zero_add N), h3.plans, h3.settled, h3.attempts, h3.records⟩

theorem serve_step [EarlyRule] (G : Ctx F M) (W : World) (z : RState F M) {α : Type} (x : Protocol.Ask M)
    (hx : ∀ st, G.eng W (.inr (.sign x)) (z, st) = (fun r => (r.1, z, r.2)) <$> (G.hk W).sign x st)
    (k : x.Reply → Prog (W.Q ⊕ Protocol.Ask M) (Two W.R Protocol.Ask.Reply) α)
    (ih : ∀ r st, (Net.signing (F := F) (k r)).serve (G.eng W) (z, st) = (fun r => (r.1, z, r.2)) <$>
      ((k r).serve (Protocol.parties W G.c G.a G.s G.piece) st).via fun y => call (R := Two W.R (Call.Reply F M)) (Sum.inl y))
    (st : Protocol.State M) :
    (Net.signing (F := F) (.ask (.inr x) k)).serve (G.eng W) (z, st) = (fun r => (r.1, z, r.2)) <$>
      ((Prog.ask (.inr x) k : Prog _ (Two W.R Protocol.Ask.Reply) α).serve (Protocol.parties W G.c G.a G.s G.piece) st).via
        fun y => call (R := Two W.R (Call.Reply F M)) (Sum.inl y) := by
  show (Net.ask (.sign x) >>= fun r => Net.signing (k r)).serve _ _ =
    _ <$> (Protocol.parties W G.c G.a G.s G.piece (.inr x) st >>= fun r => (k r.1).serve _ r.2).via _
  rw [serve_seq, Net.ask, serve_call, hx, via_bind, map_bind, bind_map_left]
  exact congrArg (_ >>= ·) (funext fun r => ih r.1 r.2)
/-- The steps of signing go to signing's parties, and leave the engine's state as it is. -/
theorem serve_deliver [EarlyRule] (G : Ctx F M) (W : World) (msg : Bytes) (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3)
    (z : RState F M) (st : Protocol.State M) :
    (Net.signing (F := F) (deliver W msg m₁ m₂ m₃)).serve (G.eng W) (z, st) = (fun r => (r.1, z, r.2)) <$>
      ((deliver W msg m₁ m₂ m₃).serve (Protocol.parties W G.c G.a G.s G.piece) st).via
        fun y => call (R := Two W.R (Call.Reply F M)) (Sum.inl y) := by
  unfold deliver
  refine serve_step G W z _ (fun _ => rfl) _ (fun _ st => ?_) st
  refine serve_step G W z _ (fun _ => rfl) _ (fun _ st => ?_) st
  refine serve_step G W z _ (fun _ => rfl) _ (fun _ st => ?_) st
  refine serve_step G W z _ (fun _ => rfl) _ (fun _ st => ?_) st
  exact serve_step G W z _ (fun _ => rfl) _ (fun _ _ => rfl) st

theorem deliversAndSigns (K : Known) : DeliversAndSigns := by
  intro E H expandA F M Fpr key p a s piece roles msg m₁ m₂ m₃ h1 h2 h3 W
  refine leaves_aside _ fun o => ?_
  have ok : (⟨roles, 1, [], [0]⟩ : Plan).Ok := by simp [Plan.Ok, Plan.nonces]
  rw [serve_seq]
  refine on_seq o (Ctx.on_honest (G := ⟨⟨p, false⟩, a, s, piece, Fpr, key⟩) (z := RState.init F M) o W K
    (fun _ _ => (not_at _ _ _).1) ok (by simp)) ?_
  rintro ⟨x, z', st'⟩ ⟨rq, sd, b, rfl, hp, hd⟩
  obtain ⟨rfl, d⟩ := hd (unused_init sd)
  have hst := d.delivered.records
  dsimp only at hst ⊢
  rw [serve_seq, serve_deliver ⟨⟨p, false⟩, a, s, piece, Fpr, key⟩ W, bind_map_left]
  by_cases hx : ∃ J σ, PassesBoth E H a s piece roles J (fun K => (seedOf F M Fpr key roles K sd).nonce 0)
      (fun K => (seedOf F M Fpr key roles K sd).attempt 0) msg σ ∧ Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg)
      (highBitsOf a.2 (fun K => (seedOf F M Fpr key roles K sd).nonce 0) fun K => (seedOf F M Fpr key roles K sd).attempt 0))
  swap
  · exact on_seq o (on_true o _) fun r _ => ⟨rq, sd, rfl, fun J σ e1 e2 => absurd ⟨J, σ, e1, e2⟩ hx⟩
  have run (J σ) e1 e2 := completes H expandA M p a s piece roles J (fun K => (seedOf F M Fpr key roles K sd).nonce 0)
    (fun K => (seedOf F M Fpr key roles K sd).attempt 0) (fun i => (seedOf F M Fpr key roles (pieceOf i) sd).eta 0)
    (fun i => (seedOf F M Fpr key roles (verifierPiece i) sd).batchKey)
    (fun i => (seedOf F M Fpr key roles (verifierPiece i) sd).batchKey)
    (fun i => (seedOf F M Fpr key roles (verifierPiece i) sd).attemptKey 0)
    (fun i => (seedOf F M Fpr key roles (verifierPiece i) sd).attemptKey 0) 0 0 msg m₁ m₂ m₃ σ h1 h2 h3 e1 e2
  obtain ⟨plan, n₁, n₂⟩ := rq
  subst hp
  simp only [newAttempt, newBatch, macKeys_self, not_at, if_false] at run
  simp only [joined, newAttempt, newBatch, macKeys_self, not_at, if_false, List.nil_append, List.range_one, List.map_singleton,
    List.length_singleton, List.length_nil, Plan.placeOf, List.getD_cons_zero, noncePiece, Plan.oldAt, zero_lt_one, if_true,
    add_zero, show toCap 0 = 0 from rfl] at hst
  obtain ⟨J, σ, e1, e2⟩ := hx
  obtain ⟨⟨st₁, e3⟩, -⟩ := run J σ e1 e2
  rw [hst, e3]
  refine ⟨_, sd, rfl, fun J' σ' e4 e5 => ?_⟩
  obtain ⟨⟨st₂, e6⟩, e7⟩ := run J' σ' e4 e5
  have := e3.symm.trans e6
  exact ⟨congrArg Prod.fst (Prog.ret.inj this), e7⟩
end Nunatak.Engine.Delivery
