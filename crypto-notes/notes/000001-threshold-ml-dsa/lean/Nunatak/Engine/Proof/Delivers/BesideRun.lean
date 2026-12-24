import Nunatak.Engine.Proof.Delivers.Changed
/-! # The schedule beside a corrupt signer

The opening as one short program, the steps up to the honest signer's part, and the bodies of the corrupt signer up to a given
one, when the honest signer takes all before it. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000
attribute [local irreducible] Ex.tr Ex.trc turn Ex.T

variable {F : Field₂} {M : EtaMac} (o : (x : Call F M) → Call.Reply F M x)

/-- The next body reads the seeds at the batch's name and the pieces of the plan's nonces alone. -/
theorem nextBody_seeds (A : Mat) (rq : Request) (sd : Sid) (me : Signer) (g : ℕ → Vec 5 (ZMod 8)) {d d' c c' : Sid → Seed F M}
    (hd : d sd = d' sd) (hc : c sd = c' sd) (pd : noncePiece d sd rq.plan = noncePiece d' sd rq.plan)
    (pc : noncePiece c sd rq.plan = noncePiece c' sd rq.plan) :
    (⟨A, rq, sd, me, d, c, g⟩ : Inputs F M).nextBody = (⟨A, rq, sd, me, d', c', g⟩ : Inputs F M).nextBody := by
  have e1 : (⟨A, rq, sd, me, d, c, g⟩ : Inputs F M).indices = (⟨A, rq, sd, me, d', c', g⟩ : Inputs F M).indices := by
    funext st s k x
    cases s
    · simp only [Inputs.indices, hd, hc]
    · simp only [Inputs.indices, hd, hc, pd, pc]; rfl
  have e2 : (⟨A, rq, sd, me, d, c, g⟩ : Inputs F M).loc = (⟨A, rq, sd, me, d', c', g⟩ : Inputs F M).loc := by
    funext P st s k x
    simp only [Inputs.loc, e1, hd]
  have e3 : (⟨A, rq, sd, me, d, c, g⟩ : Inputs F M).myHalf = (⟨A, rq, sd, me, d', c', g⟩ : Inputs F M).myHalf := by
    funext P st x k y
    simp only [Inputs.myHalf, e1, e2]; rfl
  have e4 : (⟨A, rq, sd, me, d, c, g⟩ : Inputs F M).digests = (⟨A, rq, sd, me, d', c', g⟩ : Inputs F M).digests := by
    funext P
    cases P
    · rfl
    · unfold Inputs.digests; dsimp only; rw [hd]
  have e5 : (⟨A, rq, sd, me, d, c, g⟩ : Inputs F M).firstPart = (⟨A, rq, sd, me, d', c', g⟩ : Inputs F M).firstPart := by
    funext P st
    simp only [Inputs.firstPart, Inputs.dealerTables, e2, e4, hd]; rfl
  have e6 : (⟨A, rq, sd, me, d, c, g⟩ : Inputs F M).myLevel = (⟨A, rq, sd, me, d', c', g⟩ : Inputs F M).myLevel := by
    funext P st i
    simp only [Inputs.myLevel, Inputs.firstTables, Inputs.secondTables, e1, e2, hd, hc]; rfl
  funext P st
  unfold Inputs.nextBody
  rw [e3, e4, e5, e6]
  dsimp only
  rw [hd, hc]
  rfl
theorem plain_bind {α β : Type} {p : Ask F M α} {f : α → Ask F M β} (hp : Plain p) (hf : ∀ a, Plain (f a)) : Plain (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k _ => exact hp.elim
  | ask x k ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem plain_nextBody (I : Inputs F M) (P : Part F M) (st : RunState F M) : Plain (I.nextBody P st) := by
  have h1 : Plain (I.digests P) := by
    cases P
    · trivial
    · repeat refine ⟨rfl, fun _ => ?_⟩
      trivial
  have h2 (gs) : Plain (I.dealerCoins gs) := by
    repeat refine ⟨rfl, fun _ => ?_⟩
    trivial
  have ite {α : Type} {c : Prop} [Decidable c] {p q : Ask F M α} (hp : Plain p) (hq : Plain q) : Plain (if c then p else q) := by
    split <;> assumption
  exact plain_bind h1 fun _ => plain_bind (ite (plain_bind (plain_bind h1 fun _ => plain_bind (h2 _) fun _ => trivial)
    fun _ => trivial) trivial) fun _ => plain_bind (ite ⟨rfl, fun _ => trivial⟩ trivial) fun _ => ite ⟨rfl, fun _ => trivial⟩ trivial

/-- The schedule beside a corrupt signer, from the dealer's message on. -/
def afterMessage {W : World} (I : Inputs F M) (change : Change F M) (i : ℕ) (m : Message F M) :
    Net W F M (Option (Request × Sid × Bool)) := do
  let P : Part F M := if I.me = 0 then .inl ((m.1.1 - (I.seedD I.sid).padOne).restrict I.rq)
    else .inr ((m.2.1 - (I.seedD I.sid).padTwo (toCount I.rq.plan.fresh) (toCount I.rq.plan.attempts.length)).restrict I.rq)
  let first ← Net.ask (.part i (if I.me = 0 then .inr m.2.1 else .inl m.1.1) (if I.me = 0 then m.2.2 else m.1.2))
  let ok ← bodies I P change i 22 ⟨some P, [], (first.bind (·.1)).toList, false⟩
  pure (some (I.rq, I.sid, ok))
/-- The schedule beside a corrupt signer, from the name of the request on. -/
def afterOpen {W : World} (me : Signer) (A : Mat) (seedD seedC : Sid → Seed F M) (g : ℕ → Vec 5 (ZMod 8)) (change : Change F M)
    (i : ℕ) (rq : Request) (t : B32) : Net W F M (Option (Request × Sid × Bool)) := do
  let sd ← Net.hash (ask' (.sid rq))
  match ← Net.ask (.deal rq (if me = 0 then (seedD sd).requestTag me else t) (if me = 0 then t else (seedD sd).requestTag me)) with
  | none => pure none
  | some m => afterMessage ⟨A, rq, sd, me, seedD, seedC, g⟩ change i m
theorem beside_eq {W : World} (me : Signer) (A : Mat) (seedD seedC : Sid → Seed F M) (g : ℕ → Vec 5 (ZMod 8)) (n : B32)
    (change : Change F M) (plan : Plan) (i : ℕ) : beside (W := W) me A seedD seedC g n change plan i =
      opening me n plan i >>= fun x => x.elim (pure none) fun y => afterOpen me A seedD seedC g change i y.1 y.2 := by
  refine congrArg (_ >>= ·) (funext fun x => ?_)
  obtain _ | ⟨rq, t⟩ := x
  · rfl
  refine congrArg (_ >>= ·) (funext fun sd => congrArg (_ >>= ·) (funext fun x => ?_))
  obtain _ | ⟨one, two⟩ := x <;> rfl
/-- The request of the corrupt signer `me` with the bytes `n`, where the honest signer drew `m`. -/
def requestOf (me : Signer) (plan : Plan) (n m : B32) : Request := if me = 0 then ⟨plan, n, m⟩ else ⟨plan, m, n⟩
theorem requestOf_plan (me : Signer) (plan : Plan) (n m : B32) : (requestOf me plan n m).plan = plan := by
  unfold requestOf; split <;> rfl

namespace Ctx
variable [EarlyRule] (G : Ctx F M) (W : World)
/-- The state after the opening. -/
def zOpen (me : Signer) (z : RState F M) (rq : Request) (sd : Sid) : RState F M :=
  if me = 0 then push (G.kn rq sd ((z.slip .fresh (∃ r ∈ z.runs, r.own = rq.n₂)).named rq sd)) (runTwo z rq sd)
  else (G.kn rq sd ((zOne z rq).named rq sd)).setRun z.runs.length
    { runOne z rq.plan rq.n₁ with other := some rq.n₂, sid := some sd }

theorem serve_open (me : Signer) (A : Mat) (seedD seedC : Sid → Seed F M) (g : ℕ → Vec 5 (ZMod 8)) (n : B32)
    (change : Change F M) {plan : Plan} {z : RState F M} (st : Protocol.State M) (hh : ¬ G.c.At plan.roles (roleOf (1 - me)))
    (tk : z.takes (plan.roles (roleOf (1 - me))) plan) :
    (beside me A seedD seedC g n change plan z.runs.length).serve (G.eng W) (z, st) =
      sample (unif B32) >>= fun m => nameOf W (requestOf me plan n m) >>= fun sd =>
        (afterOpen me A seedD seedC g change z.runs.length (requestOf me plan n m)
          ((G.seeds (requestOf me plan n m) sd (pieceOf (1 - me)) sd).requestTag (1 - me))).serve (G.eng W)
          (G.zOpen me z (requestOf me plan n m) sd, st) := by
  rw [beside_eq]
  unfold opening
  rcases signer_cases me with rfl | rfl
  · rw [if_pos rfl, serve_seq, serve_map, Net.ask, serve_call, G.eng_join W st n hh tk, bind_map_left, bind_assoc]
    refine congrArg (_ >>= ·) (funext fun m => ?_)
    rw [bind_map_left]
    refine congrArg (_ >>= ·) (funext fun sd => ?_)
    simp only [Option.map_some, Option.elim_some, requestOf, zOpen, if_true, sub_zero]
    rfl
  · rw [if_neg one_ne_zero, serve_seq, serve_seq, Net.ask, serve_call, G.eng_start W st hh tk, bind_map_left, bind_assoc]
    refine congrArg (_ >>= ·) (funext fun m => ?_)
    have hi : (zOne z ⟨plan, m, n⟩).runs[z.runs.length]? = some (runOne z plan m) := by simp [zOne_runs]
    dsimp only
    rw [serve_map, Net.ask, serve_call]
    refine (congrArg (fun x => (_ <$> x) >>= _) (G.eng_adopt W st n hi rfl rfl)).trans ?_
    rw [Functor.map_map, bind_map_left]
    refine congrArg (_ >>= ·) (funext fun sd => ?_)
    simp only [Option.map_some, Option.elim_some, requestOf, zOpen, one_ne_zero, if_false, sub_self]
    rfl

omit [EarlyRule] in
theorem zOpen_runs (me : Signer) (z : RState F M) (e : Ex F M) (hg : e.g (1 - me) = keptOf z e.rq.plan (1 - me)) :
    (G.zOpen me z e.rq e.sd).runs = z.runs ++ [e.run (1 - me) blank false none] := by
  unfold zOpen
  rcases signer_cases me with rfl | rfl
  · rw [sub_zero] at hg ⊢
    simp only [if_true, push, kn, RState.known, named_runs, slip_runs, Ex.run, hg]
    rfl
  · rw [sub_self] at hg ⊢
    simp only [one_ne_zero, if_false, RState.setRun, kn, RState.known, named_runs, zOne_runs, Ex.run, hg]
    simp only [List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]
    rfl
omit [EarlyRule] in
theorem zOpen_keeps (me : Signer) (z : RState F M) (rq : Request) (sd : Sid) : Keeps z (G.zOpen me z rq sd) := by
  have k := zOne_keeps z rq
  unfold zOpen
  split <;> constructor <;> simp [push, RState.setRun, kn, RState.known, k.1, k.2, k.3, k.4]
omit [EarlyRule] in
theorem zOpen_notes (me : Signer) (z : RState F M) (rq : Request) (sd : Sid) :
    Notes (∀ r ∈ z.runs, r.own ≠ ![rq.n₁, rq.n₂] (1 - me)) z rq sd (G.zOpen me z rq sd) := by
  unfold zOpen
  rcases signer_cases me with rfl | rfl
  · have n1 : Notes (∀ r ∈ z.runs, r.own ≠ rq.n₂) z rq sd (z.slip .fresh (∃ r ∈ z.runs, r.own = rq.n₂)) :=
      ⟨fun x hx => .inl (by simpa using hx), fun x hx => .inl (by simpa using hx),
        fun c _ => slip_slips z .fresh fun ⟨r, hr, e⟩ => c r hr e⟩
    rw [if_pos rfl, sub_zero]
    exact n1.named.quiet ⟨rfl, rfl, rfl⟩
  · have n1 : Notes (∀ r ∈ z.runs, r.own ≠ rq.n₁) z rq sd (zOne z rq) :=
      ⟨fun x hx => .inl (by simpa [zOne, push, RState.reads] using hx), fun x hx => by simpa [zOne, push, RState.reads] using hx,
        fun c _ => slip_slips z .fresh fun ⟨r, hr, e⟩ => c r hr e⟩
    rw [if_neg one_ne_zero, sub_self]
    exact n1.named.quiet ⟨rfl, rfl, rfl⟩

/-- The exchange on the honest dealer's parts, with the true roundings of old nonces. -/
abbrev exTrue (rq : Request) (sd : Sid) : Ex F M := G.exOf o 0 rq sd fun _ => trueRoundings G.Fpr G.key rq.plan
/-- The inputs of the corrupt signer, on the seeds by the PRF. -/
def liar (me : Signer) (rq : Request) (sd : Sid) : Inputs F M :=
  ⟨G.a.2, rq, sd, me, G.prf rq (pieceOf me), G.prf rq 2, trueRoundings G.Fpr G.key rq.plan⟩
omit [EarlyRule] in
theorem liar_next (me : Signer) (rq : Request) (sd : Sid) : (G.liar me rq sd).nextBody = ((G.exTrue o rq sd).I me).nextBody := by
  unfold Ex.I
  rw [exOf_seed]
  exact nextBody_seeds _ _ _ _ _ (G.seeds_here ..).symm (G.seeds_here ..).symm (funext fun _ => (G.seeds_piece ..).symm)
    (funext fun _ => (G.seeds_piece ..).symm)
omit [EarlyRule] in
theorem inputs_true (rq : Request) (sd : Sid) (i : Signer) (x : RunState F M) (done : Bool) (g : Option (Fin 6 → B64)) :
    Run.inputs F M G.a.2 ((G.exTrue o rq sd).run i x done g) rq sd (G.seeds rq sd) = (G.exTrue o rq sd).I i := by
  unfold Ex.I
  rw [exOf_seed]; rfl
variable {G}
omit [EarlyRule] in
theorem kept_true {z : RState F M} {plan : Plan} {i : Signer} (h : ∀ x ∈ plan.old, HeldBy G.Fpr G.key z plan.roles x i) :
    keptOf z plan i = trueRoundings G.Fpr G.key plan := by
  funext j
  simp only [keptOf, RState.gOf, trueRoundings]
  cases hx : plan.oldAt j with
  | none => rfl
  | some x =>
    obtain ⟨h1, -, h3⟩ := h x (oldAt_mem hx)
    dsimp only
    cases e : z.kept.find? fun k => k.1 = plan.roles (roleOf i) ∧ k.2.1 = x.1 ∧ k.2.2.1 = x.2.val with
    | none => exact absurd (List.find?_eq_none.1 e _ h1) (by simp)
    | some y =>
      have := List.find?_some e
      simp only [decide_eq_true_eq] at this
      exact h3 y (List.mem_of_find?_eq_some e) this.1 this.2.1 this.2.2
omit [EarlyRule] in
theorem trueOld_true (rq : Request) (sd : Sid) : TrueOld G rq sd fun _ => trueRoundings G.Fpr G.key rq.plan := by
  refine ⟨fun _ j h1 h2 => ?_, fun _ _ => rfl⟩
  have hj : j - rq.plan.fresh < rq.plan.old.length := by unfold Plan.nonces at h2; omega
  have hx : rq.plan.oldAt j = some rq.plan.old[j - rq.plan.fresh] := (if_neg (by omega)).trans (List.getElem?_eq_getElem hj)
  simp only [trueRoundings, noncePiece, hx, Option.elim_some]
omit [EarlyRule] in
theorem takes_of_runs {z : RState F M} {st : Protocol.State M} {plan : Plan} {i : Signer} (h : Runs G.Fpr G.key z st plan i) :
    z.takes (plan.roles (roleOf i)) plan := ⟨h.1, fun x hx => ⟨⟨_, (h.2 x hx).1.1⟩, (h.2 x hx).1.2.1⟩⟩

/-- The run of the honest signer before body `k` of the corrupt signer `me`. -/
def runAt (G : Ctx F M) (me : Signer) (ch : RunState F M → Body F → Body F) (rq : Request) (sd : Sid) (k : ℕ) : Run F M :=
  (G.exTrue o rq sd).run (1 - me) ((G.exTrue o rq sd).heard o me ch k) false (some ((G.deal 0 rq sd).fs o).2.1)
/-- The bodies of the corrupt signer `me` from its body `k` on, at most `n`. -/
def bodiesFrom (G : Ctx F M) (W : World) (me : Signer) (change : Change F M) (rq : Request) (sd : Sid) (i n k : ℕ) :
    Net W F M Bool :=
  bodies (G.liar me rq sd) ((G.exTrue o rq sd).P me) change i n ((G.exTrue o rq sd).said o me (change (G.liar me rq sd)) k)

theorem on_afterOpen (K : Known) {me : Signer} (change : Change F M) {rq : Request} {z : RState F M} {st : Protocol.State M}
    (hd : ¬ G.c.At rq.plan.roles 0) (hc : G.c.At rq.plan.roles (roleOf me)) (h : Runs G.Fpr G.key z st rq.plan (1 - me))
    {sd : Sid} (hsd : sd = o (.sid rq)) {Φ : Option (Request × Sid × Bool) × RState F M × Protocol.State M → Prop}
    (go : ∀ z' : RState F M, z'.runs = z.runs ++ [G.runAt o me (change (G.liar me rq sd)) rq sd me.val] → Keeps z z' →
      Notes (∀ r ∈ z.runs, r.own ≠ ![rq.n₁, rq.n₂] (1 - me)) z rq sd z' →
      On o (fun x => Φ (some (rq, sd, x.1), x.2))
        ((G.bodiesFrom o W me change rq sd z.runs.length 22 me.val).serve (G.eng W) (z', st))) :
    On o Φ ((afterOpen me G.a.2 (G.prf rq (pieceOf me)) (G.prf rq 2) (trueRoundings G.Fpr G.key rq.plan) change z.runs.length rq
      ((G.seeds rq sd (pieceOf (1 - me)) sd).requestTag (1 - me))).serve (G.eng W) (G.zOpen me z rq sd, st)) := by
  subst hsd
  unfold afterOpen
  rw [serve_seq, Net.hash, ask', via_call, serve_call, eng_call, on_bind, on_map, on_call, serve_seq, Net.ask, serve_call, on_bind]
  have t₁ : (if me = 0 then (G.prf rq (pieceOf me) (o (.sid rq))).requestTag me else
      (G.seeds rq (o (.sid rq)) (pieceOf (1 - me)) (o (.sid rq))).requestTag (1 - me)) =
      (G.seeds rq (o (.sid rq)) 0 (o (.sid rq))).requestTag 0 := by
    rcases signer_cases me with rfl | rfl
    · rw [if_pos rfl, seeds_here]; rfl
    · rw [if_neg one_ne_zero, sub_self]; rfl
  have t₂ : (if me = 0 then (G.seeds rq (o (.sid rq)) (pieceOf (1 - me)) (o (.sid rq))).requestTag (1 - me) else
      (G.prf rq (pieceOf me) (o (.sid rq))).requestTag me) = (G.seeds rq (o (.sid rq)) 1 (o (.sid rq))).requestTag 1 := by
    rcases signer_cases me with rfl | rfl
    · rw [if_pos rfl, sub_zero]; rfl
    · rw [if_neg one_ne_zero, seeds_here]; rfl
  dsimp only
  rw [t₁, t₂]
  refine (G.on_deal W o K st hd h.1 (G.deal 0 rq (o (.sid rq))) rfl).2 ?_
  generalize o (.sid rq) = sd at go ⊢
  obtain ⟨z₁, hz₁⟩ : ∃ z₁, z₁ = ({ G.kn rq sd (((G.zOpen me z rq sd).named rq sd).named rq sd) with
    dealt := ((G.zOpen me z rq sd).named rq sd).dealt ++ [(rq, sd, (G.deal 0 rq sd).msg o)] } : RState F M) := ⟨_, rfl⟩
  change On o Φ ((afterMessage (G.liar me rq sd) change z.runs.length ((G.deal 0 rq sd).msg o)).serve (G.eng W) (_, st))
  erw [← hz₁]
  have r₁ : z₁.runs = z.runs ++ [(G.exTrue o rq sd).run (1 - me) blank false none] := by
    rw [hz₁]
    exact (named_runs ..).trans ((named_runs ..).trans
      (G.zOpen_runs me z (G.exTrue o rq sd) (kept_true fun x hx => (h.2 x hx).1).symm))
  have k₁ : Keeps z z₁ := by
    rw [hz₁]
    exact ((G.zOpen_keeps me z rq sd).trans ⟨named_kept .., named_dropped .., named_index .., named_settled ..⟩).trans
      ⟨named_kept .., named_dropped .., named_index .., named_settled ..⟩
  have n₁ : Notes (∀ r ∈ z.runs, r.own ≠ ![rq.n₁, rq.n₂] (1 - me)) z rq sd z₁ := by
    rw [hz₁]; exact (G.zOpen_notes me z rq sd).named.named.quiet ⟨rfl, rfl, rfl⟩
  have d₁ : (rq, sd, (G.deal 0 rq sd).msg o) ∈ z₁.dealt := by
    rw [hz₁]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hi : z₁.runs[z.runs.length]? = some ((G.exTrue o rq sd).run (1 - me) blank false none) := by simp [r₁]
  have hr := msg_restrict o K (G := G) 0 rq sd
  unfold afterMessage
  rw [serve_seq, Net.ask, serve_call]
  rcases signer_cases me with rfl | rfl
  · have hP : (.inl ((((G.deal 0 rq sd).msg o).1.1 - (G.prf rq 0 sd).padOne).restrict rq) : Part F M) = (G.exTrue o rq sd).P 0 := by
      rw [msg_one o K, plainOne, seeds_here, show ((G.deal 0 rq sd).msg o).1.1.restrict rq = _ from congrArg (·.1.1) hr]
    rw [sub_zero] at hi r₁
    refine on_seq o (G.on_part_two W o (rq := rq) (sd := sd) st hi (Ex.run_request _ _ _ _ _) rfl rfl rfl
      ((G.deal 0 rq sd).msg o).2.1 ((G.deal 0 rq sd).msg o).2.2) ?_
    rintro ⟨x, z₂, st₂⟩ ⟨rfl, k₂, a, b, -, s, r, e⟩
    dsimp only at k₂ a b s r e ⊢
    rw [if_pos (by exact good_two o K 0 rq sd), inputs_true, ← msg_two o K 0 rq sd, r₁] at r
    rw [serve_seq, e]
    refine (on_bind o).2 ?_
    have := go z₂ (by
      rw [r, exTrue, exOf, Deal.digests_two o _ _ K (Deal.onPlan_zero _), List.set_append_right _ _ le_rfl, Nat.sub_self,
        List.set_cons_zero, runAt, Ex.heard, sub_zero, show (0 : Signer).val = 0 from rfl, Ex.trc_zero]
      rfl) (k₁.trans k₂) (n₁.quiet ⟨a, b, s fun _ => ⟨_, d₁, rfl, rfl, congrArg (·.2) hr.symm⟩⟩)
    rw [bodiesFrom, Ex.said, show (0 : Signer).val = 0 from rfl, Ex.trc_zero, Ex.at', ← hP] at this
    exact this
  · have hP : (.inr ((((G.deal 0 rq sd).msg o).2.1 - (G.prf rq 1 sd).padTwo (toCount rq.plan.fresh)
        (toCount rq.plan.attempts.length)).restrict rq) : Part F M) = (G.exTrue o rq sd).P 1 := by
      rw [msg_two o K, plainTwo, seeds_here, show ((G.deal 0 rq sd).msg o).2.1.restrict rq = _ from congrArg (·.2.1) hr]
    have hb : (G.exTrue o rq sd).trc o 1 (change (G.liar 1 rq sd)) 1 = ([], [next o ((G.exTrue o rq sd).I 0)
        ((G.exTrue o rq sd).P 0) ⟨some ((G.exTrue o rq sd).P 0), [], [], false⟩]) := by
      refine (Ex.trc_succ o _ _ _ 0).trans ?_
      rw [Ex.bodyc_other o _ (show who 0 = 1 - 1 from (sub_self _).symm), Ex.trc_zero,
        sub_self]
      rfl
    rw [sub_self] at hi r₁
    refine on_seq o (G.on_part_one W o (rq := rq) (sd := sd) st hi (Ex.run_request _ _ _ _ _) rfl rfl rfl
      ((G.deal 0 rq sd).msg o).1.1 ((G.deal 0 rq sd).msg o).1.2) ?_
    rintro ⟨x, z₂, st₂⟩ ⟨rfl, k₂, a, b, -, -, s, r, e⟩
    dsimp only at k₂ a b s r e ⊢
    have e' := e (by rw [show ((G.exTrue o rq sd).run 0 blank false none).me = 0 from rfl, sub_zero]; exact hc)
      (good_one o K 0 rq sd)
    rw [inputs_true, ← msg_one o K 0 rq sd] at e'
    rw [if_pos (by exact good_one o K 0 rq sd), inputs_true, ← msg_one o K 0 rq sd, r₁] at r
    rw [serve_seq, e']
    refine (on_bind o).2 ?_
    have := go z₂ (by
      rw [r, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero, runAt, Ex.heard, sub_self,
        show (1 : Signer).val = 1 from rfl, hb]
      rfl) (k₁.trans k₂) (n₁.quiet ⟨a, b, s fun _ => ⟨_, d₁, rfl, rfl, congrArg (·.1) hr.symm⟩⟩)
    rw [bodiesFrom, Ex.said, show (1 : Signer).val = 1 from rfl, hb, Ex.at', ← hP] at this
    exact this
end Ctx
end Nunatak.Engine.Delivery
