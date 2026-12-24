import Nunatak.Engine.Witness.WireRuns.Beside
import Nunatak.Engine.Witness.WireRuns.Signing
import Nunatak.Engine.Witness.WireRuns.Calm
/-! # The courier's errand

One batch over bytes and the five steps, under each corruption. If the seeds at the batch's name pass both tests, each path
ends with the attempt's signature (`on_errand`), and some path does so with no slip (`path_errand`). -/
noncomputable section
namespace Nunatak.Engine.Wire.Carried
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Delivery
open Nunatak.Engine.Reaches (Path All all_of_on path_bind path_map all_true allKeys mark mark_inj)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000
variable {F : Field₂} {M : EtaMac} {L : ℕ} {α β : Type} (C : Code F M L) (Hh : (y : Hash) → y.Reply) (Pd : Party → Sid → Pads L)

theorem at_eq {c : Corruption} {roles : Roles} {r : Role} (h : c.At roles r) : c = ⟨roles r, true⟩ := by
  obtain ⟨p, b⟩ := c
  obtain ⟨rfl, rfl⟩ := h
  exact congrArg (⟨·, true⟩ : Party → Corruption) (roles.apply_symm_apply p).symm
theorem lacking_ne (i : Signer) : lacking (pieceOf i) ≠ roleOf i ∧ lacking 2 ≠ roleOf i := by revert i; decide
theorem not_hidden {c : Corruption} {roles : Roles} {r r' : Role} (h : c.At roles r) (e : r' ≠ r) : ¬ hiddenKey c (roles r') :=
  fun q => e (roles.injective ((q h.1).trans (congrArg (·.party) (at_eq h))))

/-! ## The keys under which the courier calls -/
section Keys
variable {W : World}
/-- The network calls the world's oracles and asks for steps of signing alone. -/
def Signing : Prog ((W.Q ⊕ Call F M) ⊕ RAsk F M) (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Signing (k b)
  | .ask x k => ((∃ y, x = .inl (.inl y)) ∨ ∃ y, x = .inr (.sign y)) ∧ ∀ v, Signing (k v)
theorem Signing.aloof {N : Net W F M α} (h : Signing N) : Aloof N := by
  induction N with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨by obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := h.1 <;> rintro _ ⟨⟩; rfl, fun v => ih v (h.2 v)⟩
theorem Signing.mild {sd ok} {N : Net W F M α} (h : Signing N) : Mild sd ok (fun _ => True) (pass N) := by
  induction N with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := h.1 <;> exact ⟨trivial, fun v _ => ih v (h.2 v)⟩
theorem signing_deliver (msg m₁ m₂ m₃) : Signing (Net.signing (F := F) (M := M) (deliver W msg m₁ m₂ m₃)) := by
  repeat refine ⟨.inr ⟨_, rfl⟩, fun _ => ?_⟩
  trivial
theorem signing_beside (pk piece) (h : Held F M) (msg) : Signing (signBeside W pk piece h msg) := by
  have world {α : Type} (p : W.Prog α) (k : α → Net W F M (Option Sig)) (hk : ∀ a, Signing (k a)) : Signing (p.via (fun y =>
      call (R := Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) (.inl (.inl y))) >>= k) := by
    induction p with
    | ret a => exact hk a
    | draw l k ih => exact ih
    | ask x k ih => exact ⟨.inl ⟨_, rfl⟩, ih⟩
  have ask {x : Protocol.Ask M} {k : x.Reply → Net W F M (Option Sig)} (hk : ∀ a, Signing (k a)) :
      Signing (Net.ask (.sign x) >>= k) := ⟨.inr ⟨_, rfl⟩, hk⟩
  obtain ⟨I, P, st⟩ := h
  rw [signBeside]
  refine iteInduction (motive := Signing) (fun _ => ask ?_) fun _ => ask ?_
  · rintro (_ | ⟨_, _, _⟩)
    · exact trivial
    refine world _ _ fun _ => ask ?_
    rintro (_ | _ | ⟨_, _, _, _, _⟩) <;> exact trivial
  · rintro (_ | ⟨_, _⟩)
    · exact trivial
    exact world _ _ fun _ => ask fun _ => ask fun _ => trivial
variable {sd : Sid} {ok : B32 → Prop}
theorem mild_carries : ∀ n i j other x, Mild sd ok (fun _ => True) (carries (W := W) (F := F) (M := M) n i j other x)
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, _, none => trivial
  | n + 1, i, j, other, some x => ⟨trivial, by
    rintro (_ | ⟨y, done⟩) -
    · trivial
    show Mild _ _ _ (if _ then _ else _)
    split
    exacts [trivial, mild_carries n j i done y]⟩
section Corrupt
variable {I : Inputs F M} (h : ok (I.seedD I.sid).salt) (h' : ok (I.seedC I.sid).exchangeMac) (P gs) (pads : Sid → Pads L)
include h'
theorem mild_hear (st x) : Mild sd ok (fun _ => True) (hear (W := W) C I gs pads st x) := by
  rcases x with _ | x
  · trivial
  refine Mild.seq (P := fun _ => True) ?_ fun _ _ => trivial
  unfold unwrap
  split
  exacts [⟨trivial, fun _ _ => ⟨h', fun _ _ => trivial⟩⟩, trivial]
include h
theorem mild_bodies (i) : ∀ n st, Mild sd ok (fun _ => True) (bodies (W := W) C I P gs pads i n st)
  | 0, _ => trivial
  | n + 1, st => (mild_hash (keyed_nextBody I P st h h')).seq fun _ _ => ⟨trivial, fun _ _ => ⟨h', fun _ _ => ⟨trivial, by
    rintro (_ | ⟨y, done⟩) -
    · trivial
    refine (mild_hear C h' gs pads _ y).seq fun _ _ => ?_
    split
    exacts [trivial, mild_bodies i n _]⟩⟩⟩
end Corrupt
theorem mild_errand {c : Corruption} {Fw : PairKey → Sid → Record F M L} {keys : Party → PairKey}
    (hk : ∀ p, ¬ hiddenKey c p → ∀ k ∈ allKeys (seeds Fw (keys p) sd), ok k) (pk named roles n msg) :
    Mild sd ok (fun _ => True) (errand W c C Fw pk named keys roles n msg) := by
  unfold errand
  dsimp only
  split
  · next h =>
    have hc := h.choose_spec
    generalize h.choose = me at hc ⊢
    have k₁ := hk _ (not_hidden hc (lacking_ne me).1) _ (.tail _ (.head _))
    have k₂ := hk _ (not_hidden hc (Ctx.role_ne me).1) _ (.tail _ (.tail _ (.head _)))
    refine Mild.seq (P := fun _ => True) (Mild.seq (P := fun x => ∀ y ∈ x, y.2.1 = sd) ?_ ?_) ?_
    · rw [headBeside, pass, via_bind]
      refine Mild.seq (P := fun _ => True) ?_ ?_
      · unfold opening
        split
        · exact ⟨trivial, fun _ _ => trivial⟩
        refine ⟨trivial, ?_⟩
        rintro (_ | _) -
        exacts [trivial, ⟨trivial, fun _ _ => trivial⟩]
      rintro (_ | ⟨rq, t⟩) -
      · exact fun _ e => nomatch e
      refine ⟨trivial, fun _ e => ⟨trivial, fun _ _ y hy => ?_⟩⟩
      obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact e
    · rintro (_ | ⟨rq, _, one, two⟩) e
      · trivial
      obtain rfl : _ = sd := e _ rfl
      exact ⟨trivial, fun _ _ => (mild_hash (keyed_digests _ _ k₁)).seq fun _ _ => (mild_hear C (by exact k₂) ..).seq fun _ _ =>
        (mild_bodies C (by exact k₁) (by exact k₂) ..).seq fun _ _ => trivial⟩
    · rintro (_ | _) -
      exacts [trivial, (signing_beside ..).mild]
  refine Mild.seq (P := fun _ => True) (Mild.seq (P := fun _ => True) ?_ ?_) fun _ _ => (signing_deliver ..).mild
  · refine ⟨trivial, ?_⟩
    rintro (_ | n₁) -; · trivial
    refine ⟨trivial, ?_⟩
    rintro (_ | ⟨n₂, t⟩) -; · trivial
    refine ⟨trivial, ?_⟩
    rintro (_ | t') -; · trivial
    refine ⟨trivial, fun _ e => ?_⟩
    obtain rfl : _ = sd := e
    show Mild _ _ _ (Prog.via _ (_ <$> _))
    rw [via_map]
    refine Mild.seq (P := fun _ => True) ?_ fun _ _ => trivial
    unfold dealing
    split
    · next hc =>
      rw [ownDealer, via_map, ← dealerWith_zero known]
      exact (mild_hash (keyed_deal ⟨0, _, _, _, _, _, _, _⟩ (hk _ (not_hidden hc (by decide)) _ (.tail _ (.head _)))
        (hk _ (not_hidden hc (by decide)) _ (.head _)) (hk _ (not_hidden hc (by decide)) _ (.head _)))).seq fun _ _ => trivial
    · exact ⟨trivial, fun _ _ => trivial⟩
  · rintro (_ | ⟨rq, _, one, two⟩) -
    exacts [trivial, ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => (mild_carries ..).seq fun _ _ => trivial⟩⟩]
end Keys

variable [E : EarlyRule] (G : Ctx F M) (o : (x : Call F M) → Call.Reply F M x)
section Honest
variable {W : World} {plan : Plan} {z : RState F M} {st : Protocol.State M} (hh : ∀ j, ¬ G.c.At plan.roles (roleOf j))
  (ok : plan.Ok) (stock : ∀ x ∈ plan.old, InStock G.Fpr G.key z st plan.roles x)
include hh ok stock
/-- Over the ideal link the schedule delivers, with either way to the dealer's message. -/
theorem on_dealing : On o (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ rq.plan = plan ∧
      (Unused z sd → ok = true ∧ Delivered G.a.2 G.piece G.Fpr G.key rq sd z st r.2.1 r.2.2))
    ((Delivery.schedule (W := W) (dealing G.c G.a.2 G.piece G.Fpr G.key plan.roles) plan z.runs.length).serve (G.eng W) (z, st)) := by
  refine on_mono o (P := fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ rq.plan = plan ∧
    (Unused z sd → ok = true ∧ Ctx.Done G rq sd z st r.2.1 r.2.2)) ?_
    fun r ⟨rq, sd, b, h1, h2, h3⟩ => ⟨rq, sd, b, h1, h2, fun hu => ⟨(h3 hu).1, (h3 hu).2.delivered⟩⟩
  unfold dealing
  split
  · next hc =>
    have := Ctx.on_zero o W known hh hc ok stock
    unfold Delivery.schedule ownDealer dealerAdding at this
    unfold Delivery.schedule ownDealer
    simpa only [dealerWith_zero known] using this
  · next hc =>
    refine Ctx.on_honest o W known (fun roles r h => ?_) ok stock
    have : G.c.At plan.roles (G.c.role plan.roles) := ⟨h.1, rfl⟩
    revert this
    refine Fin.cases (motive := fun r => ¬ G.c.At plan.roles r) hc hh _
end Honest
omit E in
theorem aloof_dealing {W : World} (c A piece) (Fpr : PairKey → Sid → Seed F M) (key roles rq sd t t') :
    Aloof (dealing (W := W) c A piece Fpr key roles rq sd t t') := by
  unfold dealing
  split
  exacts [aloof_map _ (aloof_hash _), aloof_ask rfl]
/-- The signers can draw fresh bytes that differ. -/
theorem path_fresh {W : World} (g : (y : W.Q) → W.R y) {deal : Dealing W F M} (hd : ∀ rq sd t t', Aloof (deal rq sd t t'))
    (change plan base) (u : RState F M × Protocol.State M) (f) : Path (Reaches.both g o) (fun r => ∀ y ∈ r.1, y.1.n₁ ≠ y.1.n₂)
      ((schedule change deal plan base).serve (realHost W C Hh Pd G) (u, f)) := by
  have seq {α β : Type} {P : α → Prop} {P' : β → Prop} {p : HostProg (F := F) (M := M) W α} {k} (h : Path (Reaches.both g o) P p)
      (hk : ∀ a, P a → Path (Reaches.both g o) P' (k a)) : Path (Reaches.both g o) P' (p >>= k) := (path_bind _).2 (h.mono hk)
  have first : Path (Reaches.both g o) (fun r => ∀ y ∈ r.1, y.1.n₁ ≠ y.1.n₂) ((head deal plan base).serve (G.eng W) u) := by
    obtain ⟨z, st⟩ := u
    rw [head, serve_seq, Net.ask, serve_call]
    refine seq (P := fun r => ∀ n ∈ r.1, n = mark 0 0) ?_ ?_
    · simp only [engine]
      split
      exacts [⟨mark 0 0, by simp, fun _ e => (Option.some.inj e).symm⟩, fun _ e => nomatch e]
    rintro ⟨_ | n₁, z, st⟩ e₁
    · exact fun _ e => nomatch e
    refine (congrArg (Path _ _) (serve_seq ..)).mpr ?_
    rw [Net.ask, serve_call]
    refine seq (P := fun r => ∀ y ∈ r.1, y.1 = mark 0 1) ?_ ?_
    · simp only [engine]
      split
      swap; · exact fun _ e => nomatch e
      refine ⟨mark 0 1, PMF.mem_support_uniformOfFintype _, All.path (All.seq (P := (· = mark 0 1)) rfl ?_)⟩
      rintro _ rfl
      refine (all_true _ _).seq fun _ _ => (all_true _ _).seq fun _ _ => ?_
      exact fun _ e => congrArg Prod.fst (Option.some.inj e).symm
    rintro ⟨_ | ⟨n₂, t⟩, u⟩ e₂
    · exact fun _ e => nomatch e
    refine (congrArg (Path _ _) (serve_seq ..)).mpr (seq (all_true _ _).path ?_)
    rintro ⟨_ | t', u⟩ -
    · exact fun _ e => nomatch e
    refine (congrArg (Path _ _) (serve_seq ..)).mpr (seq (all_true _ _).path fun _ _ => ?_)
    rw [serve_map, path_map]
    refine (all_true _ _).path.mono fun r _ y hy => ?_
    obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    rw [e₁ n₁ rfl, show n₂ = _ from e₂ _ rfl]
    exact fun e => absurd (mark_inj e).2 (by decide)
  rw [schedule, bytes_eq, serve_seq, serve_pass C (aloof_head hd ..), bind_map_left]
  refine seq first ?_
  rintro ⟨_ | ⟨rq, sd, m⟩, u⟩ e
  · exact fun _ e => nomatch e
  simp only [Option.elim_some, afterBytes, serve_seq]
  exact seq (all_true _ _).path fun _ _ => seq (all_true _ _).path fun _ _ => seq (all_true _ _).path fun _ _ _ q =>
    Option.some.inj q ▸ e _ rfl

variable {H : Bytes → Out} {expandA : Rho → Mat} (roles : Roles) (msg : Bytes)
/-- If the seeds at the name `sd` pass both tests under a whole challenge, the output is their signature, the stock verifier
accepts it, and the log holds it. -/
def Signs (H : Bytes → Out) (expandA : Rho → Mat) (sd : Sid) (out : Option Sig) (log : Log) : Prop :=
  let X : Piece → NoncePiece := fun K => (seedOf F M G.Fpr G.key roles K sd).nonce 0
  let P : Piece → AttemptPiece := fun K => (seedOf F M G.Fpr G.key roles K sd).attempt 0
  ∀ J σ, PassesBoth E H G.a G.s G.piece roles J X P msg σ →
    Whole (cOf H (fixedMu H (.of G.a (image G.a.2 G.s)) msg) (highBitsOf G.a.2 X P)) → out = some σ ∧
      accepts (World.plain H expandA).hash 55 (.of G.a (image G.a.2 G.s)) msg σ = pure True ∧ (msg, some σ) ∈ log
variable {G roles msg} (h1 : size G.s.1 ≤ 4) (h2 : size G.s.2 ≤ 4) (h3 : ∑ p, G.piece p = (modq G.s.1, modq G.s.2))
/-- The records of a first batch with one nonce and one attempt are sound. -/
theorem joined_sound {n₁ n₂ sd ch v σ} (p : Passing H expandA G.a G.s G.piece roles (fun K => (seedOf F M G.Fpr G.key roles K sd).nonce 0)
    (fun K => (seedOf F M G.Fpr G.key roles K sd).attempt 0) msg ch v σ) : ∃ b n t,
    joined G.a.2 G.piece G.Fpr G.key ⟨⟨roles, 1, [], [0]⟩, n₁, n₂⟩ sd (RState.init F M) ⟨[], [], [], []⟩ = ⟨[b], [n], [t], []⟩ ∧
    Sound roles (fun K => (seedOf F M G.Fpr G.key roles K sd).nonce 0) (fun K => (seedOf F M G.Fpr G.key roles K sd).attempt 0) ch v n t ∧
    Unspent n t ∧ ∀ i, t.eta i = (seedOf F M G.Fpr G.key roles (pieceOf i) sd).eta 0 ∧
      t.batch.keyTag i = keyTags (seedOf F M G.Fpr G.key roles (verifierPiece i) sd).batchKey (keyPieceAt G.piece roles (pieceOf i)) ∧
      t.tag i = attemptTags (seedOf F M G.Fpr G.key roles (verifierPiece i) sd).batchKey.1
        ((seedOf F M G.Fpr G.key roles (verifierPiece i) sd).attemptKey 0) (xi ((seedOf F M G.Fpr G.key roles (pieceOf i) sd).nonce 0),
          xi' G.a.2 (gOf fun K => (seedOf F M G.Fpr G.key roles K sd).nonce 0) (pieceOf i)
            ((seedOf F M G.Fpr G.key roles (pieceOf i) sd).nonce 0) ((seedOf F M G.Fpr G.key roles (pieceOf i) sd).attempt 0))
        ((seedOf F M G.Fpr G.key roles (pieceOf i) sd).eta 0) := by
  simp only [joined, newAttempt, newBatch, macKeys_self, not_at, if_false, List.nil_append, List.range_one, List.map_singleton,
    List.length_singleton, List.length_nil, Plan.placeOf, List.getD_cons_zero, noncePiece, Plan.oldAt, zero_lt_one, if_true,
    add_zero, show toCap 0 = 0 from rfl]
  refine ⟨_, _, _, rfl, ⟨rfl, rfl, rfl, rfl, rfl, by rw [p.high], fun _ => rfl, fun i => ?_⟩, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    fun _ => ⟨rfl, rfl, rfl⟩⟩
  rw [← p.resp]
  exact proverTag_eq _ _ i _ _ _ rfl rfl
/-- A corrupt signer that holds values true to these records signs on them. -/
theorem signs_held {n₁ n₂ sd ch v σ} (p : Passing H expandA G.a G.s G.piece roles (fun K => (seedOf F M G.Fpr G.key roles K sd).nonce 0)
    (fun K => (seedOf F M G.Fpr G.key roles K sd).attempt 0) msg ch v σ) {me : Signer} (hc : G.c.At roles (roleOf me)) {P x z'}
    (h : HoldsTrue (G.liar me ⟨⟨roles, 1, [], [0]⟩, n₁, n₂⟩ sd, P, x) z' ⟨[], [], [], []⟩
      (joined G.a.2 G.piece G.Fpr G.key ⟨⟨roles, 1, [], [0]⟩, n₁, n₂⟩ sd (RState.init F M) ⟨[], [], [], []⟩))
    {named : Party → ModPair} (k₁ : keyPieceAt named roles (pieceOf me) = keyPieceAt G.piece roles (pieceOf me))
    (k₂ : keyPieceAt named roles 2 = keyPieceAt G.piece roles 2) (z : RState F M) : ∃ st', (msg, some σ) ∈ st'.log ∧
    (signBeside (.plain H expandA) (G.a, image G.a.2 G.s) named (G.liar me ⟨⟨roles, 1, [], [0]⟩, n₁, n₂⟩ sd, P, x) msg).serve (G.eng _)
      (z, joined G.a.2 G.piece G.Fpr G.key ⟨⟨roles, 1, [], [0]⟩, n₁, n₂⟩ sd (RState.init F M) ⟨[], [], [], []⟩) =
        pure (some σ, z, st') := by
  obtain ⟨b, n', t, e, sound, unspent, vals⟩ := joined_sound (n₁ := n₁) (n₂ := n₂) p
  rw [e] at h ⊢
  obtain ⟨_, q, g⟩ := h.rounding 0 one_pos
  obtain rfl := Option.some.inj q
  obtain ⟨_, q, w, tags, e₀, e₁, e₂⟩ := h.attempt 0 one_pos
  obtain rfl := Option.some.inj q
  exact sign_beside p sound unspent G.Fpr G.key z (at_eq hc) rfl (vals me).1.symm e₀ e₁ e₂ w (g.trans sound.g) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    k₁ k₂
/-- The steps of signing leave the batches that joined signing as they were. -/
theorem settled_signing {W : World} {N : Net W F M α} (h : Signing N) (u : RState F M × Protocol.State M) :
    On o (fun r => r.2.1.settled = u.1.settled) (N.serve (G.eng W) u) := by
  induction N generalizing u with
  | ret a => exact rfl
  | draw l k ih => exact fun b => ih b (h b) u
  | ask x k ih =>
    obtain ⟨z, s⟩ := u
    show On o _ (G.eng W x (z, s) >>= fun r => (k r.1).serve (G.eng W) r.2)
    refine on_seq o (P := fun r => r.2.1.settled = z.settled) ?_ fun r hr => on_mono o (ih r.1 (h.2 _) r.2) fun _ e => e.trans hr
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := h.1
    · simp only [engine]
      refine on_seq o (on_true o _) fun r _ => ?_
      show (RState.keyCheck z _).settled = _
      unfold RState.keyCheck RState.slip
      split <;> rfl
    · cases y <;> simp only [engine] <;> first | exact rfl | exact (on_map o).2 (on_mono o (on_true o _) fun _ _ => rfl)
theorem settled_pass {W : World} {N : Net W F M α} (h : Signing N) (z st f) :
    On o (fun r => r.2.1.1.settled = z.settled) ((pass N).serve (realHost W C Hh Pd G) ((z, st), f)) := by
  rw [serve_pass C h.aloof, on_map]
  exact settled_signing o h (z, st)
include h1 h2 h3
theorem on_tail {N : Net (.plain H expandA) F M (Option Sig)} (hN : Aloof N) {sd z st} (f : Prop)
    (h : ∀ ch v σ, Passing H expandA G.a G.s G.piece roles (fun K => (seedOf F M G.Fpr G.key roles K sd).nonce 0)
      (fun K => (seedOf F M G.Fpr G.key roles K sd).attempt 0) msg ch v σ → ∃ st', (msg, some σ) ∈ st'.log ∧
        N.serve (G.eng _) (z, st) = pure (some σ, z, st')) :
    On o (fun r => r.2.2 = f ∧ Signs G roles msg H expandA sd r.1 r.2.1.2.log ∧ (r.1.isSome → r.2.1.1 = z ∨
        ¬ ∃ J σ, PassesBoth E H G.a G.s G.piece roles J (fun K => (seedOf F M G.Fpr G.key roles K sd).nonce 0)
          (fun K => (seedOf F M G.Fpr G.key roles K sd).attempt 0) msg σ ∧ Whole (cOf H (fixedMu H (.of G.a (image G.a.2 G.s)) msg)
            (highBitsOf G.a.2 (fun K => (seedOf F M G.Fpr G.key roles K sd).nonce 0)
              fun K => (seedOf F M G.Fpr G.key roles K sd).attempt 0))))
      ((pass N).serve (realHost (.plain H expandA) C Hh Pd G) ((z, st), f)) := by
  rw [serve_pass C hN, on_map]
  by_cases hx : ∃ J σ, PassesBoth E H G.a G.s G.piece roles J (fun K => (seedOf F M G.Fpr G.key roles K sd).nonce 0)
      (fun K => (seedOf F M G.Fpr G.key roles K sd).attempt 0) msg σ ∧ Whole (cOf H (fixedMu H (.of G.a (image G.a.2 G.s)) msg)
        (highBitsOf G.a.2 (fun K => (seedOf F M G.Fpr G.key roles K sd).nonce 0) fun K => (seedOf F M G.Fpr G.key roles K sd).attempt 0))
  swap; · exact on_mono o (on_true o _) fun _ _ => ⟨rfl, fun J σ a b => absurd ⟨J, σ, a, b⟩ hx, fun _ => .inr hx⟩
  obtain ⟨J, σ, a, b⟩ := hx
  obtain ⟨ch, v, p⟩ := passing expandA h1 h2 h3 a b
  obtain ⟨st', l, e⟩ := h ch v σ p
  rw [e]
  refine ⟨rfl, fun J' σ' a' b' => ?_, fun _ => .inl rfl⟩
  obtain ⟨_, _, p'⟩ := passing expandA h1 h2 h3 a' b'
  obtain rfl : σ = σ' := Option.some.inj ((p.out J).symm.trans (p'.out J))
  exact ⟨rfl, p.accepted, l⟩
variable {Fw : PairKey → Sid → Record F M L} {named : Party → ModPair} {keys : Party → PairKey}
  (hs : ∀ p, ¬ hiddenKey G.c p → Fw (keys p) = fun s => (G.Fpr (G.key p) s, Pd p s)) (hn : ∀ p, ¬ hiddenKey G.c p → named p = G.piece p)
  (n : B32) (f : Prop)
include hs hn
/-- **On every path the errand settles one batch, and signs if the seeds at its name pass.** -/
theorem on_errand : On o (fun r => (r.2.2 → f) ∧ ∃ sd, r.2.1.1.settled = [sd] ∧ Signs G roles msg H expandA sd r.1 r.2.1.2.log)
      ((errand (.plain H expandA) G.c C Fw (G.a, image G.a.2 G.s) named keys roles n msg).serve
        (realHost (.plain H expandA) C Hh Pd G) ((RState.init F M, ⟨[], [], [], []⟩), f)) := by
  have ok : (⟨roles, 1, [], [0]⟩ : Plan).Ok := by simp [Plan.Ok, Plan.nonces]
  have seed {r : Role} (h : G.c.At roles r) (K : Piece) (e : lacking K ≠ r) :
      seedOf F M (seeds Fw) keys roles K = seedOf F M G.Fpr G.key roles K ∧ keyPieceAt named roles K = keyPieceAt G.piece roles K :=
    ⟨funext fun s => congrArg Prod.fst (congrFun (hs _ (not_hidden h e)) s), hn _ (not_hidden h e)⟩
  unfold errand
  dsimp only
  split
  · next h =>
    have hc := h.choose_spec
    generalize h.choose = me at hc ⊢
    have off := lacking_ne me
    rw [(seed hc _ off.1).1, hs _ (not_hidden hc (Ctx.role_ne me).1), show (0 : ℕ → Vec 5 (ZMod 8)) =
      trueRoundings G.Fpr G.key ⟨roles, 1, [], [0]⟩ by funext j; simp [trueRoundings, Plan.oldAt], serve_seq]
    refine on_seq o (on_mirror C Hh Pd o (plan := ⟨roles, 1, [], [0]⟩) (z := RState.init F M) (at_eq hc) ⟨ok, by simp⟩ n f) ?_
    rintro ⟨_, ⟨z, _⟩, f'⟩ ⟨_, ⟨plan, n₁, n₂⟩, sd, x, rfl, rfl, -, h⟩
    obtain ⟨⟨-, d, back, x₁, x₂⟩, last⟩ := h (unused_init sd)
    obtain rfl := d.records
    exact on_mono o (on_and o (on_tail C Hh Pd o h1 h2 h3 (signing_beside ..).aloof (sd := sd) f' fun ch v σ p =>
      signs_held p hc (holds_true o ok x₁ x₂ last) (seed hc _ off.1).2 (seed hc _ off.2).2 z)
      (settled_pass C Hh Pd o (signing_beside ..) _ _ _)) fun r ⟨⟨e₁, e₂, _⟩, e₄⟩ => ⟨e₁ ▸ back, sd, e₄.trans d.settled, e₂⟩
  next h =>
  have hh := not_exists.1 h
  have deal : dealing (W := .plain H expandA) G.c G.a.2 named (seeds Fw) keys roles = dealing G.c G.a.2 G.piece G.Fpr G.key roles := by
    unfold dealing
    split
    · next hc => rw [(seed hc 0 (by decide)).1, (seed hc 1 (by decide)).1, (seed hc 0 (by decide)).2, (seed hc 1 (by decide)).2]
    · rfl
  rw [deal, serve_seq]
  refine on_seq o (on_schedule C Hh Pd o (z := RState.init F M) (leaving_dealing o _ _ _ _ _ _) hh (fun _ => ⟨ok, by simp⟩)
    (on_dealing G o (plan := ⟨roles, 1, [], [0]⟩) hh ok (by simp))
    (Φ := fun rq sd u => Delivered G.a.2 G.piece G.Fpr G.key rq sd (RState.init F M) ⟨[], [], [], []⟩ u.1 u.2) f) ?_
  rintro ⟨_, ⟨z, _⟩, f'⟩ ⟨⟨plan, n₁, n₂⟩, sd, _, rfl, rfl, -, h⟩
  obtain ⟨-, d, back⟩ := h (unused_init sd)
  obtain rfl := d.records
  refine on_mono o (on_and o (on_tail C Hh Pd o h1 h2 h3 (signing_deliver ..).aloof (sd := sd) f' fun ch v σ p => ?_)
    (settled_pass C Hh Pd o (signing_deliver ..) _ _ _)) fun r ⟨⟨e₁, e₂, _⟩, e₄⟩ => ⟨e₁ ▸ back, sd, e₄.trans d.settled, e₂⟩
  obtain ⟨b, n', t, e, sound, unspent, -⟩ := joined_sound (n₁ := n₁) (n₂ := n₂) p
  rw [e]
  exact sign_honest p sound unspent G.Fpr G.key z hh 0 0 0
/-- A path of the errand over the real hook. It signs with no slip if the seeds at the name of its request pass. -/
theorem path_real (g) : Path (Reaches.both g o) (fun r => (r.2.2 → f) ∧ ∃ rq, Signs G roles msg H expandA (o (.sid rq)) r.1 r.2.1.2.log ∧
        ((∃ J σ, PassesBoth E H G.a G.s G.piece roles J (fun K => (seedOf F M G.Fpr G.key roles K (o (.sid rq))).nonce 0)
          (fun K => (seedOf F M G.Fpr G.key roles K (o (.sid rq))).attempt 0) msg σ ∧
          Whole (cOf H (fixedMu H (.of G.a (image G.a.2 G.s)) msg) (highBitsOf G.a.2
            (fun K => (seedOf F M G.Fpr G.key roles K (o (.sid rq))).nonce 0)
            fun K => (seedOf F M G.Fpr G.key roles K (o (.sid rq))).attempt 0))) → r.2.1.1.slips = []))
      ((errand (.plain H expandA) G.c C Fw (G.a, image G.a.2 G.s) named keys roles n msg).serve
        (realHost (.plain H expandA) C Hh Pd G) ((RState.init F M, ⟨[], [], [], []⟩), f)) := by
  have seq {α β : Type} {P : α → Prop} {P' : β → Prop} {p : HostProg (F := F) (M := M) (.plain H expandA) α} {k}
      (h : Path (Reaches.both g o) P p) (hk : ∀ a, P a → On o P' (k a)) : Path (Reaches.both g o) P' (p >>= k) :=
    (path_bind _).2 (h.mono fun a ha => (all_of_on (hk a ha)).path)
  have ok : (⟨roles, 1, [], [0]⟩ : Plan).Ok := by simp [Plan.Ok, Plan.nonces]
  have seed {r : Role} (h : G.c.At roles r) (K : Piece) (e : lacking K ≠ r) :
      seedOf F M (seeds Fw) keys roles K = seedOf F M G.Fpr G.key roles K ∧ keyPieceAt named roles K = keyPieceAt G.piece roles K :=
    ⟨funext fun s => congrArg Prod.fst (congrFun (hs _ (not_hidden h e)) s), hn _ (not_hidden h e)⟩
  unfold errand
  dsimp only
  split
  · next h =>
    have hc := h.choose_spec
    generalize h.choose = me at hc ⊢
    have off := lacking_ne me
    rw [(seed hc _ off.1).1, hs _ (not_hidden hc (Ctx.role_ne me).1), show (0 : ℕ → Vec 5 (ZMod 8)) =
      trueRoundings G.Fpr G.key ⟨roles, 1, [], [0]⟩ by funext j; simp [trueRoundings, Plan.oldAt], serve_seq]
    refine seq (all_of_on (on_mirror C Hh Pd o (plan := ⟨roles, 1, [], [0]⟩) (z := RState.init F M) (at_eq hc) ⟨ok, by simp⟩ n f)).path ?_
    rintro ⟨_, ⟨z, _⟩, f'⟩ ⟨_, ⟨plan, n₁, n₂⟩, sd, x, rfl, rfl, named', h⟩
    obtain ⟨⟨-, d, back, x₁, x₂⟩, last⟩ := h (unused_init sd)
    obtain rfl := d.records
    refine on_mono o (on_tail C Hh Pd o h1 h2 h3 (signing_beside ..).aloof (sd := sd) f' fun ch v σ p => ?_) fun r ⟨e₁, e₂, e₃⟩ =>
      ⟨e₁ ▸ back, _, named' ▸ e₂, fun hx => ?_⟩
    · exact signs_held p hc (holds_true o ok x₁ x₂ last) (seed hc _ off.1).2 (seed hc _ off.2).2 z
    · obtain ⟨J, σ, a, b⟩ := named' ▸ hx
      rw [(e₃ (by rw [(e₂ J σ a b).1]; rfl)).resolve_right fun q => q ⟨J, σ, a, b⟩]
      exact d.slips (by simp [RState.init])
  next h =>
  have hh := not_exists.1 h
  have deal : dealing (W := .plain H expandA) G.c G.a.2 named (seeds Fw) keys roles = dealing G.c G.a.2 G.piece G.Fpr G.key roles := by
    unfold dealing
    split
    · next hc => rw [(seed hc 0 (by decide)).1, (seed hc 1 (by decide)).1, (seed hc 0 (by decide)).2, (seed hc 1 (by decide)).2]
    · rfl
  rw [deal, serve_seq]
  refine seq ((path_fresh C Hh Pd G o g (aloof_dealing _ _ _ _ _ _) ..).and (all_of_on (on_schedule C Hh Pd o (z := RState.init F M)
    (leaving_dealing o _ _ _ _ _ _) hh (fun _ => ⟨ok, by simp⟩)
    (on_dealing G o (plan := ⟨roles, 1, [], [0]⟩) hh ok (by simp))
    (Φ := fun rq sd u => Delivered G.a.2 G.piece G.Fpr G.key rq sd (RState.init F M) ⟨[], [], [], []⟩ u.1 u.2) f))) ?_
  rintro ⟨_, ⟨z, _⟩, f'⟩ ⟨new, ⟨plan, n₁, n₂⟩, sd, _, rfl, rfl, named', h⟩
  obtain ⟨-, d, back⟩ := h (unused_init sd)
  obtain rfl := d.records
  refine on_mono o (on_tail C Hh Pd o h1 h2 h3 (signing_deliver ..).aloof (sd := sd) f' fun ch v σ p => ?_) fun r ⟨e₁, e₂, e₃⟩ => ⟨e₁ ▸ back, _, named' ▸ e₂, fun hx => ?_⟩
  · obtain ⟨b, n', t, e, sound, unspent, -⟩ := joined_sound (n₁ := n₁) (n₂ := n₂) p
    rw [e]
    exact sign_honest p sound unspent G.Fpr G.key z hh 0 0 0
  · obtain ⟨J, σ, a, b⟩ := named' ▸ hx
    rw [(e₃ (by rw [(e₂ J σ a b).1]; rfl)).resolve_right fun q => q ⟨J, σ, a, b⟩]
    exact d.slips (by simp [RState.init]) (new _ rfl)
variable {sv : Party → Sid → Seed F M} {keys' : Party → PairKey}
  (e : ∀ p sd, G.Fpr (G.key p) sd = if hiddenKey G.c p then sv p sd else seeds Fw (keys' p) sd)
include e
/-- **A path of the errand with no slip.** -/
theorem path_errand {sd : Sid} (ho : ∀ rq, o (.sid rq) = sd) (hv : Spread G.c Fw keys' sv sd)
    (hk : ∀ p, ¬ hiddenKey G.c p → keys p = keys' p) {J σ}
    (pass : PassesBoth E H G.a G.s G.piece roles J (fun K => (seedOf F M G.Fpr G.key roles K sd).nonce 0)
      (fun K => (seedOf F M G.Fpr G.key roles K sd).attempt 0) msg σ)
    (whole : Whole (cOf H (fixedMu H (.of G.a (image G.a.2 G.s)) msg) (highBitsOf G.a.2
      (fun K => (seedOf F M G.Fpr G.key roles K sd).nonce 0) fun K => (seedOf F M G.Fpr G.key roles K sd).attempt 0))) (g) :
    Path (Reaches.both g o) (fun r => r.1 = some σ ∧
        accepts (World.plain H expandA).hash 55 (.of G.a (image G.a.2 G.s)) msg σ = pure True ∧ (msg, some σ) ∈ r.2.1.2.proto.log ∧
        r.2.1.1.slips = [] ∧ (r.2.2 → f))
      ((errand (.plain H expandA) G.c C Fw (G.a, image G.a.2 G.s) named keys roles n msg).serve
        (fixedHost (.plain H expandA) C G.c Fw G.a G.s G.piece keys' sv Hh Pd) ((RState.init F M, RandState.init), f)) := by
  have := path_real C Hh Pd o h1 h2 h3 hs hn n f (H := H) (expandA := expandA) (roles := roles) (msg := msg) g
  erw [← serve_fixed _ C G.a G.s G.piece Hh Pd e _ (RState.init F M) RandState.init f, path_map] at this
  refine (this.and (serve_still' C G.a G.s G.piece Hh Pd ho hv (mild_errand C (fun p q => hk p q ▸ hv.known p q) ..) f
    ⟨by simp [RState.init], by simp [RState.init], by simp [RState.init]⟩ ⟨List.nodup_nil, by simp [RandState.init]⟩)).mono ?_
  rintro r ⟨⟨a, rq, b, q⟩, still⟩
  rw [ho] at b q
  obtain ⟨b₁, b₂, b₃⟩ := b J σ pass whole
  refine ⟨b₁, b₂, b₃, List.eq_nil_iff_forall_not_mem.2 fun k hk => ?_, a⟩
  have : k ∈ r.2.1.1.keyless.slips := List.mem_filter.2 ⟨hk, by simpa using fun e : k = .key => still (e ▸ hk)⟩
  exact absurd (q ⟨J, σ, pass, whole⟩ ▸ this) List.not_mem_nil
end Nunatak.Engine.Wire.Carried
