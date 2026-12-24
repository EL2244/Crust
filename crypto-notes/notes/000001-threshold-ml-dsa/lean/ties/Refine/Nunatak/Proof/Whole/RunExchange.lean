import Refine.Nunatak.Proof.Whole.RunDealt
import Refine.Nunatak.Proof.Whole.Keep
import Refine.Nunatak.Proof.Total.CallProofs
/-! # exchange -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Request Sid RState Plan)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest Quiet Shrinks Sim said)
open nunatak (Abort)

variable {Y : Scene} {p : Party} {x x₂ x' : nunatak.party.Party} {B B' : Books} {n : ℕ} {s : Code.State} {u u' : U} {sd : Sid}
/-- The frame of a call of exchange. -/
def framing (p : Party) (drop : Note → Note) (body : Act (Option Bytes)) : Act (Option Bytes) := do
  enter p none
  let r ← tryCatch body fun e => do note p (Note.forget ∘ drop); throw e
  note p Note.forget
  pure r
theorem ends_ok {drop body a B₁ u₁} (E : semA Y body (B.enter p none) u = pure ((.ok a, B₁), u₁)) :
    semA Y (framing p drop body) B u = pure ((.ok a, B₁.note p Note.forget), u₁) := by
  unfold framing
  rw [semA_bind_ok _ _ _ _ (semA_enter ..), semA_bind_ok _ _ _ _ ((semA_tryCatch ..).trans (by rw [E]; rfl))]; rfl
theorem ends_error {drop body e B₁ u₁} (E : semA Y body (B.enter p none) u = pure ((.error e, B₁), u₁)) :
    semA Y (framing p drop body) B u = pure ((.error e, B₁.note p (Note.forget ∘ drop)), u₁) := by
  unfold framing
  rw [semA_bind_ok _ _ _ _ (semA_enter ..)]
  exact semA_bind_error _ _ _ _ ((semA_tryCatch ..).trans (by rw [E]; rfl))
/-- The party forgets. -/
theorem forget_tracks (P : Parts) (W : Words64) {N st} (T : Tracks Y.C.O Y.K p x₂ N st) (h : nunatak.party.Party.forget x₂ = .ok x') :
    Tracks Y.C.O Y.K p x' (N.upd p Note.forget) st ∧ x'.preparing = x₂.preparing ∧ x'.seen = x₂.seen := by
  letI := Y.C.sign
  obtain ⟨y, run, a, b, F⟩ := WP.spec_imp_exists (((P.parties W Y.C.O Y.K p Y.C.signs).2 Y.c x₂ N st T).forget)
  obtain rfl := ok_same (h.symm.trans run)
  obtain ⟨e, N', st', E, -, T', -⟩ := F
  obtain ⟨⟨-, rfl⟩, rfl⟩ : (Except.ok () = e ∧ N.upd p Note.forget = N') ∧ st = st' := by
    simpa only [Prod.mk.injEq] using Prog.ret.inj (show Prog.ret ((Except.ok (), N.upd p Note.forget), st) = .ret ((e, N'), st') from E)
  exact ⟨T', b, a.2.2.2⟩
variable (P : Parts) (W : Words64) (J : Joint Y n s B u) (hp : Honest Y.c p) (hx : s.party p = some x)
include P W J hp hx
/-- The call ends with p's note changed by f and then forgotten. -/
theorem Joint.forgot {f : Note → Note} {σ l sent D} (m : Moved p sd sent D u.1.1 u'.1.1) (proto : u'.1.2.proto = u.1.2.proto)
    (G : Ground Y u'.1.1 s.names s.link u.1.2.proto) (R : Runs Y u'.1.1) (full : ∀ r ∈ u'.1.1.runs, Full r)
    (hn : B'.notes = B.notes.upd p (Note.forget ∘ f)) (hσ : B'.stage = update B.stage p σ) (hl : B'.seen = update B.seen p l)
    (hr : B'.runs = B.runs) (T : Tracks Y.C.O Y.K p x₂ (B.notes.upd p f) u.1.2.proto) (h : nunatak.party.Party.forget x₂ = .ok x')
    (same : ∀ k, (f k).session = k.session ∧ (f k).batches = k.batches ∧ (f k).attempts = k.attempts)
    (ids : ∀ m' ∈ (f (B.notes.party p)).nonces, ∃ m ∈ (B.notes.party p).nonces, m.id = m'.id)
    (nonces : ∀ m ∈ (f (B.notes.party p)).nonces, m.spent = false → m ∈ (B.notes.party p).nonces ∧
      ∀ sid, m.id.1 = b64Bytes sid → ¬ D (p, sid, m.id.2))
    (stage : AtStage Y p x' u'.1.1 x₂.preparing σ) (seen : x₂.seen.val.map (bytes ·.val) = l.map b64Bytes)
    (more : l = B.seen p ∨ l = B.seen p ++ [sd]) (new : sent → sd ∈ l) (reached : Reached Y.calling x') :
    Joint Y (n + 1) (Code.after s p [] [] x x' (s.approvals p) s.signs) B' u' := by
  obtain ⟨T', a, b⟩ := forget_tracks P W T h
  rw [upd_upd] at T'
  have sub := Code.forget_sub (f (B.notes.party p))
  exact J.ends hp hx m proto G R full hn hσ hl hr T'
    (Code.quiet_forget (f := f) (same _).1 fun t _ => by unfold Note.id; rw [(same _).2.1, (same _).2.2])
    (fun b h => (same _).2.1 ▸ sub.1 b h) (fun k h => ids k (sub.2.1 k h)) (fun k h => nonces k (sub.2.1 k h)) (a ▸ stage)
    (b ▸ seen) more new reached
/-- A refusal before the party has sent a body. -/
theorem Joint.refused (m : Moved p sd False (fun _ => False) u.1.1 u'.1.1) (proto : u'.1.2.proto = u.1.2.proto)
    (G : Ground Y u'.1.1 s.names s.link u.1.2.proto) (R : Runs Y u'.1.1) (full : ∀ r ∈ u'.1.1.runs, Full r)
    (h : nunatak.party.Party.forget (idle x) = .ok x') (reached : Reached Y.calling x') :
    Joint Y (n + 1) (Code.after s p [] [] x x' (s.approvals p) s.signs) ((B.enter p none).note p (Note.forget ∘ id)) u' :=
  J.forgot P W hp hx (f := ({ · with working := none })) (σ := none) (l := B.seen p) m proto G R full
    (by simp only [Books.enter, Books.note, Notes.upd, update_self, update_idem]; rfl) rfl (update_eq_self ..).symm rfl
    (Tracks.work (J.tracks hp hx) none) h (fun _ => ⟨rfl, rfl, rfl⟩) (fun m h => ⟨m, h, rfl⟩) (fun _ h _ => ⟨h, fun _ _ => id⟩)
    trivial (J.place hp hx).seen (.inl rfl) False.elim reached
/-- The batch goes on. -/
theorem Joint.goes {plan e k rq l} {v : alloc.vec.Vec Name64} (m : Moved p sd True (fun _ => False) u.1.1 u'.1.1)
    (proto : u'.1.2.proto = u.1.2.proto) (G : Ground Y u'.1.1 s.names s.link u.1.2.proto) (R : Runs Y u'.1.1)
    (full : ∀ r ∈ u'.1.1.runs, Full r)
    (h : nunatak.party.Party.forget { x with preparing := some (.Running plan e), seen := v } = .ok x')
    (stage : AtStage Y p x' u'.1.1 (some (.Running plan e)) (some (.running k plan rq sd)))
    (seen : v.val.map (bytes ·.val) = l.map b64Bytes) (more : l = B.seen p ∨ l = B.seen p ++ [sd]) (new : sd ∈ l)
    (reached : Reached Y.calling x') : Joint Y (n + 1) (Code.after s p [] [] x x' (s.approvals p) s.signs)
      ((Books.enter { B.enter p none with seen := update B.seen p l } p (some (.running k plan rq sd))).note p Note.forget) u' :=
  J.forgot P W hp hx (f := ({ · with working := some (workOf (.Running plan e)) })) (σ := some (.running k plan rq sd)) m proto G R full
    (by simp only [Books.enter, Books.note, Notes.upd, update_self, update_idem]; rfl)
    (by simp only [Books.enter, Books.note, update_idem]) rfl rfl
    (Tracks.work (tracks_seen (J.tracks hp hx) v) (some (.Running plan e))) h (fun _ => ⟨rfl, rfl, rfl⟩) (fun m h => ⟨m, h, rfl⟩)
    (fun _ h _ => ⟨h, fun _ _ => id⟩) stage seen more (fun _ => new) reached
/-- A refusal in the exchange drops the plan's old nonces. -/
theorem Joint.dropped {plan} {q : ERun} (mem : q ∈ u.1.1.runs) (i : IsPlan plan q.plan)
    (m : Moved p sd (sd ∈ B.seen p) (fun y => ∃ o ∈ q.plan.old, y = (p, o.1, o.2.val)) u.1.1 u'.1.1)
    (proto : u'.1.2.proto = u.1.2.proto) (G : Ground Y u'.1.1 s.names s.link u.1.2.proto) (R : Runs Y u'.1.1)
    (full : ∀ r ∈ u'.1.1.runs, Full r) (D : Drops x plan x₂) (h : nunatak.party.Party.forget x₂ = .ok x')
    (reached : Reached Y.calling x') : Joint Y (n + 1) (Code.after s p [] [] x x' (s.approvals p) s.signs)
      ((B.enter p none).note p (Note.forget ∘ dropPlan plan)) u' := by
  have T := ((Tracks.work (J.tracks hp hx) none).dropPlan D.1 D.2).1
  rw [upd_upd] at T
  have none' : x₂.preparing = none ∧ x₂.seen = x.seen := by
    have := D.2; unfold Nunatak.idle at this
    exact ⟨congrArg (·.preparing) this, congrArg (·.seen) this⟩
  refine J.forgot P W hp hx (f := dropPlan plan ∘ ({ · with working := none })) (σ := none) (l := B.seen p) m proto G R full
    (by simp only [Books.enter, Books.note, Notes.upd, update_self, update_idem]; rfl) rfl (update_eq_self ..).symm rfl T h
    (fun _ => ⟨rfl, rfl, rfl⟩) (Code.dropPlan_ids plan _) (fun k hk sp => ?_) (none'.1 ▸ trivial) (none'.2 ▸ (J.place hp hx).seen)
    (.inl rfl) id reached
  obtain ⟨k₀, h₀, rfl⟩ := List.mem_map.1 hk
  revert sp; beta_reduce; split
  · nofun
  rename_i no
  refine fun sp => ⟨h₀, fun sid e ⟨o, ho, w⟩ => no ⟨?_, ?_⟩⟩
  · obtain ⟨rfl, w'⟩ : sid = o.1 ∧ k₀.id.2 = o.2.val := by simpa using w
    rw [show plan.old.val.map oldName = _ from i.old, show k₀.id = (b64Bytes o.1, o.2.val) from Prod.ext e w']
    exact List.mem_map_of_mem ho
  · obtain ⟨rfl, w'⟩ : sid = o.1 ∧ k₀.id.2 = o.2.val := by simpa using w
    obtain ⟨sid, ρ, g, a₁, a₂, a₃, -⟩ := (J.place hp hx).takes k₀ h₀ sp
    obtain rfl : o.1 = sid := Y.h.1 (e.symm.trans a₁)
    obtain ⟨-, r₁, e₁, b₁, -⟩ := J.ground.kept _ a₃
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ho
    obtain ⟨-, r₂, e₂, b₂, -⟩ := J.ground.old q mem j o hj
    dsimp only at e₁
    rw [w', Option.mem_def, show _ = some r₂ from e₂] at e₁
    cases e₁
    rw [show ρ = q.plan.roles from b₁.symm.trans b₂] at a₂
    have v {a b : Usize} (e : a.val = b.val) : a = b := UScalar.eq_of_val_eq e
    have := i.roles
    cases hk : k₀.roles; cases hp : plan.roles
    rw [hk] at a₂; rw [hp] at this
    congr 1
    exacts [v (a₂.1.trans this.1.symm), v (a₂.2.1.trans this.2.1.symm), v (a₂.2.2.trans this.2.2.symm)]
omit P W J hp hx
theorem AtStage.turns {z w σ} (h : AtStage Y p x z w σ) : (∃ plan n₁ n₂ run rq, w = some (.Joined plan n₁ n₂) ∧
      σ = some (.joined run plan rq) ∧ IsPlan plan rq.plan ∧ bytes n₁.val = b32Bytes rq.n₁ ∧ bytes n₂.val = b32Bytes rq.n₂ ∧
      ∃ r ∈ z.runs[run]?, r.party = p ∧ r.me = 1 ∧ r.request = some rq ∧ r.sid = some (Y.name' rq) ∧ Waits r) ∨
    (∃ plan e run rq sid, w = some (.Running plan e) ∧ σ = some (.running run plan rq sid) ∧ AtStage Y p x z w σ) ∨
    ((∀ a b c, w ≠ some (.Joined a b c)) ∧ ∀ a b, w ≠ some (.Running a b)) ∧ (∀ a b c, σ ≠ some (.joined a b c)) ∧
      ∀ a b c d, σ ≠ some (.running a b c d) := by
  have h' := h
  unfold AtStage at h
  split at h
  · exact .inr (.inr ⟨⟨fun _ _ _ h => (nomatch h), fun _ _ h => nomatch h⟩, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => nomatch h⟩)
  · exact .inr (.inr ⟨⟨fun _ _ _ h => (nomatch h), fun _ _ h => nomatch h⟩, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => nomatch h⟩)
  · exact .inr (.inr ⟨⟨fun _ _ _ h => (nomatch h), fun _ _ h => nomatch h⟩, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => nomatch h⟩)
  · obtain ⟨rfl, h⟩ := h; exact .inl ⟨_, _, _, _, _, rfl, rfl, h⟩
  · obtain ⟨rfl, -⟩ := h; exact .inr (.inl ⟨_, _, _, _, _, rfl, rfl, h'⟩)
  · exact h.elim
theorem after_on {k plan rq out} (B : Books) (u : U) : semA Y (Batch.after p k plan rq sd (out, false)) B u =
    pure ((.ok out, B.enter p (some (.running k plan rq sd))), u) := rfl
/-- What exchange must show, once its call has run. -/
def Shows (Y : Scene) (n : ℕ) (B : Books) (u : U) (p : Party) (y : Slice U8) (r : core.result.Result (Option (alloc.vec.Vec U8)) Abort)
    (g : Code.State) : Prop := ∃ e B' u', semA Y (Batch.exchange p (bytes y.val)) B u = pure ((e, B'), u') ∧ (¬ Off u' →
      (said (Option.map fun v => bytes v.val) r).toOption = e.toOption ∧ Joint Y (n + 1) g B' u')
/-- E₂'s first message. -/
theorem exchange_joined (P : Parts) (W : Words64) (F : Y.Fair) (J : Joint Y n s B u) (hp : Honest Y.c p) (hx : s.party p = some x)
    {y : Slice U8} (short : y.val.length < 2 ^ 30) {r plan n₁ n₂ k rq} {q : ERun} (a : x.preparing = some (.Joined plan n₁ n₂))
    (b : B.stage p = some (.joined k plan rq)) (i : IsPlan plan rq.plan) (h₁ : bytes n₁.val = b32Bytes rq.n₁)
    (h₂ : bytes n₂.val = b32Bytes rq.n₂) (hq : u.1.1.runs[k]? = some q) (own : q.party = p) (me : q.me = 1) (req : q.request = some rq)
    (sid : q.sid = some (Y.name' rq)) (waits : Waits q) (O : @Exchanging (Y.C.batch Y.tr Y.T rq.plan []) x y r x')
    (reached : Reached Y.calling x') : Shows Y n B u p y r (Code.after s p [] [] x x' (s.approvals p) s.signs) := by
  letI X := Y.C.batch Y.tr Y.T rq.plan []
  have mem := List.mem_of_getElem? hq
  have pok : rq.plan.Ok := request_plan req ▸ (J.runs.1.honest q mem).2.2
  unfold Exchanging at O
  simp only [a] at O
  obtain ⟨x₂, v, nm, ⟨fg, -⟩, ⟨rq', i', -, e₁, e₂, hv⟩, hname, O⟩ := O
  obtain rfl : rq' = rq := by
    cases rq'; cases rq
    have b32 {a b} (e : b32Bytes a = b32Bytes b) : a = b := by rw [← toB32_b32Bytes a, e, toB32_b32Bytes]
    congr 1
    exacts [isPlan_inj i' i, b32 (e₁.symm.trans h₁), b32 (e₂.symm.trans h₂)]
  have named : bytes nm.val = b64Bytes (Y.name' rq') := sid_eq pok q (J.tr hp hx ▸ hv) hname
  obtain ⟨u₁, o₁, s₁, c₁, E₁⟩ := semA_unseen (Y := Y) (p := p) rq' (B.enter p none) u
  have J₁ (o : ¬ Off u₁) : Joint Y n s B u₁ := J.named s₁ (c₁ o)
  suffices h : ∃ e B₁ u', semA Y (do
      let sid ← unseen p rq'
      holdsOld p plan
      let some (two, body) := Batch.framed (bytes y.val) | refuse .Malformed
      if two.length ≠ twoLen rq'.plan + 32 then throw none
      let _ ← given (← asks (.part k (.inr (twoOf rq'.plan two)) (toB32 (two.drop (twoLen rq'.plan)))))
      let out ← given (← asks (.bytes k body))
      see p sid
      Batch.after p k plan rq' sid out : Act (Option Bytes)) (B.enter p none) u = pure ((e, B₁), u') ∧ (¬ Off u' →
        (said (Option.map fun v => bytes v.val) r).toOption = e.toOption ∧ Joint Y (n + 1)
          (Code.after s p [] [] x x' (s.approvals p) s.signs)
          (B₁.note p (match e with | .ok _ => Note.forget | .error _ => Note.forget ∘ id)) u') by
    obtain ⟨e, B₁, u', E, h⟩ := h
    refine ⟨e, _, u', ?_, h⟩
    unfold Batch.exchange; rw [semA_bind_ok _ _ _ _ (semA_get ..), b]
    cases e
    exacts [ends_error E, ends_ok E]
  have quit {e u₂} (h : r = .Err e ∧ x₂ = idle x) (m : ¬ Off u₂ → ¬ Off u₁ ∧ Moved p (Y.name' rq') False (fun _ => False) u₁.1.1 u₂.1.1 ∧
      u₂.1.2.proto = u₁.1.2.proto ∧ Ground Y u₂.1.1 s.names s.link u₁.1.2.proto ∧ Runs Y u₂.1.1 ∧ ∀ r ∈ u₂.1.1.runs, Full r) (e') :
      ¬ Off u₂ → (said (Option.map fun v => bytes v.val) r).toOption = (Except.error e' : Except (Option Abort) (Option Bytes)).toOption ∧
        Joint Y (n + 1) (Code.after s p [] [] x x' (s.approvals p) s.signs) ((B.enter p none).note p (Note.forget ∘ id)) u₂ := by
    obtain ⟨rfl, rfl⟩ := h
    intro o
    obtain ⟨o', a, b, c, d, e⟩ := m o
    exact ⟨rfl, (J₁ o').refused P W hp hx a b c d e fg reached⟩
  have early {e} (h : r = .Err e ∧ x₂ = idle x) (e') := quit (u₂ := u₁) h
    (fun o => ⟨o, .alike (.refl _), rfl, (J₁ o).ground, (J₁ o).runs.1, (J₁ o).full⟩) e'
  have seen : (B.enter p none).seen = B.seen := rfl
  rw [seen] at E₁
  by_cases g : nm ∈ x.seen.val
  · rw [if_pos g] at O
    rw [if_pos ((J.saw hp hx named).1 g)] at E₁
    exact ⟨_, _, _, semA_bind_error _ _ _ _ E₁, early O _⟩
  rw [if_neg g] at O
  rw [if_neg fun h => g ((J.saw hp hx named).2 h)] at E₁
  rw [semA_bind_ok _ _ _ _ E₁]
  have H := J.holds hp hx plan u₁
  rcases old : olds x plan with e | kept <;> rw [old] at O H
  · exact ⟨_, _, _, semA_bind_error _ _ _ _ H, early O _⟩
  rw [semA_bind_ok _ _ _ _ H, framed_cases]
  obtain ⟨w, o, hw, opened, O⟩ := O
  obtain ⟨o', e', spec⟩ := WP.spec_imp_exists ((@P.begun W X _ _ (keysIn x) w (Y.serves q pok (Y.name' rq') []).1
    (hw ▸ J.starts hp hx F mem own req i old)).second me plan n₁ n₂ y i h₁ h₂ short)
  obtain rfl : o = o' := ok_same (opened.symm.trans e')
  have rd : (do let n ← Engine.cut 4; let part ← Engine.cut (number n); pure part : Reader Bytes) (bytes y.val) =
      if (bytes y.val).length < 4 + number ((bytes y.val).take 4) then .error .Malformed else
      .ok (((bytes y.val).drop 4).take (number ((bytes y.val).take 4)), (bytes y.val).drop (4 + number ((bytes y.val).take 4))) := by
    show (Engine.cut 4 (bytes y.val) >>= _) = _
    unfold Engine.cut
    by_cases l : (bytes y.val).length < 4
    · rw [if_pos l, if_pos (by omega)]; rfl
    rw [if_neg l]
    show (if ((bytes y.val).drop 4).length < number ((bytes y.val).take 4) then _ else _ : Except Abort _) = _
    rw [List.length_drop, List.drop_drop]
    split_ifs <;> first | rfl | omega
  rw [rd] at spec
  split
  swap
  · rename_i no
    split_ifs at spec no with l
    · subst spec; exact ⟨_, _, _, rfl, early O _⟩
    · exact (no _ _ rfl).elim
  rename_i two body fr
  split_ifs at spec fr with l
  cases fr
  generalize ((bytes y.val).drop 4).take (number ((bytes y.val).take 4)) = two at spec ⊢
  generalize (bytes y.val).drop (4 + number ((bytes y.val).take 4)) = body at spec ⊢
  dsimp only at spec
  have fails {e} (h : partIn (Y.setup rq' q.me) (Y.inputs q rq' (Y.name' rq')) two = .error e) : r = .Err e ∧ x₂ = idle x := by
    rw [h] at spec; subst spec; exact O
  by_cases len : two.length = twoLen rq'.plan + 32
  swap
  · obtain ⟨e, h⟩ := partIn_long (Y := Y) (r := q) (rq := rq') (sd := Y.name' rq') two (by rwa [if_neg (by rw [me]; decide)])
    rw [if_pos len]
    exact ⟨_, _, _, rfl, early (fails h) _⟩
  rw [if_neg (not_not.2 len)]
  have hq₁ : u₁.1.1.runs[k]? = some q := s₁.1.runs ▸ hq
  have mem₁ := List.mem_of_getElem? hq₁
  have Hp := host_part Y hq₁ req sid waits (.inr (twoOf rq'.plan two)) (toB32 (two.drop (twoLen rq'.plan))) me
  dsimp only at Hp
  rw [opened_second _ me len] at Hp
  rcases part : partIn (Y.setup rq' q.me) (Y.inputs q rq' (Y.name' rq')) two with e | ⟨Q, _⟩ <;> rw [part] at Hp
  · obtain ⟨u₂, E₂, o₂, s₂⟩ := semA_gives Hp (B.enter p none)
    have S := (steps_refused hq₁ waits).alike s₂.1
    refine ⟨.error none, B.enter p none, u₂, by erw [semA_bind_ok _ _ _ _ E₂]; rfl, quit (fails part) (fun o => ?_) _⟩
    have K := J₁ fun z => o (o₂ z)
    exact ⟨fun z => o (o₂ z), .steps S own sid (fun z => z rfl) (.inl s₂.1.dropped), s₂.2,
      S.ground K.ground K.runs.1 (K.full q mem₁) full_refused, S.ran K.runs.1 heard_nil, S.full K.full full_refused⟩
  have tags : (Nunatak.Engine.Part.tags gfField etaMac Q).isSome :=
    opened_tags ((opened_second _ me len).trans (by rw [part]; rfl))
  simp only [Except.toOption, Option.map_some, if_neg (show ¬ q.me = 0 by rw [me]; decide)] at Hp
  obtain ⟨u₂, E₂, o₂, s₂⟩ := semA_gives Hp (B.enter p none)
  erw [semA_bind_ok _ _ _ _ E₂]
  have S₂ := (steps_part hq₁ waits tags [] _).alike s₂.1
  have mid (o : ¬ Off u₂) := (J₁ fun z => o (o₂ z))
  have G₂ (o : ¬ Off u₂) := S₂.ground (mid o).ground (mid o).runs.1 ((mid o).full q mem₁) (full_second Q)
  have R₂ (o : ¬ Off u₂) := S₂.ran (mid o).runs.1 heard_nil
  have F₂ (o : ¬ Off u₂) := S₂.full (mid o).full (full_second Q)
  have mem₂ := List.mem_of_getElem? S₂.new
  have Hb := bytes_step (Y := Y) (u := u₂) S₂.new req sid rfl rfl ⟨rfl, waits.2.1⟩ (Turn.first me pok) (fun d => d.1 rfl)
    (full_second Q) body
  rw [part] at spec
  change (match step (Y.setup rq' q.me) (Y.inputs q rq' (Y.name' rq')) Q ⟨some Q, [], [], false⟩ body with
    | .error _ => _ | .ok (out, st') => _) at Hb
  rcases st : step (Y.setup rq' q.me) (Y.inputs q rq' (Y.name' rq')) Q ⟨some Q, [], [], false⟩ body with e | ⟨out, st'⟩ <;>
    rw [st] at Hb <;> simp only [Bind.bind, Except.bind, st, Pure.pure, Except.pure] at spec
  · obtain ⟨u₃, E₃, o₃, st', S₃, pr, fl, hd, mine, -, dr⟩ := semA_gives Hb (B.enter p none)
    subst spec
    refine ⟨.error none, B.enter p none, u₃, by erw [semA_bind_ok _ _ _ _ E₃]; rfl, quit O (fun o => ?_) _⟩
    have o' : ¬ Off u₂ := fun z => o (o₃ z)
    exact ⟨fun z => o' (o₂ z), (Moved.steps S₂ own sid (fun z => z rfl) (.inl s₂.1.dropped)).trans
      (.steps S₃ own sid (fun z => z mine) (.inl (dr rfl))), pr.trans s₂.2, S₃.ground (G₂ o') (R₂ o') (full_second Q) fl,
      S₃.ran (R₂ o') (hd o (R₂ o')), S₃.full (F₂ o') fl⟩
  obtain ⟨e, m, rfl, rfl, A, HT⟩ := spec
  obtain ⟨u₃, E₃, o₃, S₃, hd, -, one, -, s₃⟩ := semA_gives Hb (B.enter p none)
  have live : ¬ st'.delivered := fun d => by
    have := (A.linked.flags.2.2.2 d.1).2.1
    have : (Nunatak.Engine.Inputs.levelsIn st').length ≤ st'.theirs.length := List.length_filterMap_le ..
    simp only [List.length_nil] at one; omega
  rw [if_neg live] at s₃
  rw [decide_eq_false live] at E₃
  obtain ⟨x₁, ⟨sees, same⟩, O⟩ := O
  obtain ⟨l', rfl⟩ : ∃ l', x₁ = { x with seen := l' } := ⟨x₁.seen, by rw [← same]⟩
  obtain ⟨fb, fe, fin⟩ := WP.spec_imp_exists (P.signs W _ _ _ _ _ (Y.serves q pok (Y.name' rq') []).1 A).finished
  unfold Goes at O
  rw [if_neg fun z => by rw [fin, decide_eq_false live] at fe; exact nomatch ok_same (fe.symm.trans z)] at O
  obtain ⟨rfl, rfl⟩ := O
  refine ⟨.ok _, _, u₃, by erw [semA_bind_ok _ _ _ _ E₃]; exact after_on .., fun o => ⟨rfl, ?_⟩⟩
  have o' : ¬ Off u₂ := fun z => o (o₃ z)
  have S := S₃.alike s₃.1
  have fl := full_of (r := { q with st := st', gs := some (val Y.T.1 ((Y.inputs q rq' (Y.name' rq')).digests Q)) }) A (request_plan (r := q) req)
  refine (mid o').goes P W hp hx (l := B.seen p ++ [Y.name' rq']) ((Moved.steps S₂ own sid (fun _ => trivial) (.inl s₂.1.dropped)).trans
    (.steps S own sid (fun _ => trivial) (.inl s₃.1.dropped))) (s₃.2.trans s₂.2) (S.ground (G₂ o') (R₂ o') (full_second Q) fl)
    (S.ran (R₂ o') (hd o (R₂ o'))) (S.full (F₂ o') fl) fg
    ⟨rfl, i, isPlan_left A.fixed.plan.1 i, _, S.new, own, req, sid, waits.2.1, live, Q, A, HT, rfl, fun z => ?_⟩ ?_ (.inr rfl) (by simp) reached
  · have := A.turn.turn live
    rw [show st'.mine = [] from z, one, show (Y.inputs q rq' (Y.name' rq')).me = 1 from me] at this
    cases this
  rw [show l'.val = _ from sees, List.map_append, List.map_append, (J.place hp hx).seen, List.map_singleton, named]; rfl
/-- The state of the game after a call of exchange. -/
def closing (Y : Scene) (s : Code.State) (p : Party) (y : Slice U8) (r : Option (Except Abort (Option Bytes)) × Code.State) : Code.State :=
  match r.1, the fun z : nunatak.engine.Plan × Bytes => @Finishes (Y.C.batch Y.tr Y.T (inWork s p) []) s p y z.1 z.2 with
  | some _, some z => { counted Y.C.O Y.K r.2 (inWork s p).roles z.1 z.2 with kept := (z.2, p) :: r.2.kept }
  | _, _ => r.2
theorem closing_none {y r g} (h : ∀ a b, ¬ @Finishes (Y.C.batch Y.tr Y.T (inWork s p) []) s p y a b) : closing Y s p y (r, g) = g := by
  unfold closing; rw [the_none (P := fun z : nunatak.engine.Plan × Bytes => _) fun z => h z.1 z.2]; cases r <;> rfl
theorem after_done {k plan rq out} {q : ERun} (hr : u.1.1.runs[k]? = some q) (hq : q.request = some rq) (hs : q.sid = some sd) :
    ∃ u', (Off u → Off u') ∧ Sees u' u.1.1 u.1.2.proto ∧ semA Y (Batch.after p k plan rq sd (out, true)) (B.enter p none) u =
      let B₂ := Books.joined Y (Books.cleared B p) p plan rq sd
      pure (match keep (b64Bytes sd) plan (B₂.notes.party p) with
        | .ok m => (.ok out, B₂.note p fun _ => m)
        | .error e => (.error (some e), B₂), u') := by
  obtain ⟨u₁, E, o, S⟩ := semA_gives (host_onlineKey Y hr hq hs) (B.enter p none)
  unfold Batch.after Books.joined
  by_cases c : b64Bytes sd ∈ (Books.cleared B p).notes.names.batches
  · refine ⟨u, id, .refl u, ?_⟩
    erw [if_pos rfl, semA_bind_ok _ _ _ _ (semA_get ..), if_neg (not_not.2 c), if_pos c, semA_bind_ok _ _ _ _ (semA_modify ..),
      semA_bind_ok _ _ _ _ (semA_get ..)]
    dsimp only
    split <;> rename_i e <;> erw [e] <;> rfl
  · refine ⟨u₁, o, S, ?_⟩
    erw [if_pos rfl, semA_bind_ok _ _ _ _ (semA_get ..), if_pos c, if_neg c, semA_bind_ok _ _ _ _ E,
      semA_bind_ok _ _ _ _ (semA_given_some ..), semA_bind_ok _ _ _ _ (semA_modify ..), semA_bind_ok _ _ _ _ (semA_modify ..),
      semA_bind_ok _ _ _ _ (semA_get ..)]
    dsimp only
    split <;> rename_i e <;> erw [e] <;> rfl
theorem delivered_runs (z st i r rq) : (Y.delivery z st i r rq sd).1.runs = z.runs.set i r := by
  unfold Scene.delivery; dsimp only; split <;> rfl
/-- A message of the exchange. -/
theorem exchange_running (P : Parts) (W : Words64) (hF : Finish Y) (small : n < 2 ^ 20 - 1) (J : Joint Y n s B u) (hp : Honest Y.c p)
    (hx : s.party p = some x) {y : Slice U8} (short : y.val.length < 2 ^ 30) {r plan e k rq}
    (a : x.preparing = some (.Running plan e)) (b : B.stage p = some (.running k plan rq sd))
    (st : AtStage Y p x u.1.1 (some (.Running plan e)) (some (.running k plan rq sd))) (pe : inWork s p = rq.plan)
    (run : @nunatak.party.Party.exchange (Y.C.batch Y.tr Y.T rq.plan []) x y = .ok (r, x'))
    (O : @Exchanging (Y.C.batch Y.tr Y.T rq.plan []) x y r x') (reached : Reached Y.calling x') : Shows Y n B u p y r (closing Y s p y
      (some (said (Option.map fun v => bytes v.val) r), Code.after s p [] [] x x' (s.approvals p) s.signs)) := by
  letI X := Y.C.batch Y.tr Y.T rq.plan []
  obtain ⟨-, i, ep, q, hq, own, req, sid, undone, live, Q, A, HT, gs, some'⟩ := st
  have mem := List.mem_of_getElem? hq
  have pl := request_plan req
  have serves := (Y.serves q (rq := rq) A.fixed.plan.2 sd []).1
  have seen : sd ∈ B.seen p := ((J.place hp hx).runs q mem own sd sid).1 some'
  unfold Exchanging at O
  simp only [a] at O
  obtain ⟨x₂, o, e', ⟨fg, -⟩, ex, O⟩ := O
  obtain ⟨⟨o', e''⟩, ex', spec⟩ := WP.spec_imp_exists ((P.signs W _ _ _ _ _ serves A).exchange y short)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_same (ex.symm.trans ex'))
  have sole {a' b'} (f : @Finishes (Y.C.batch Y.tr Y.T (inWork s p) []) s p y a' b') : a' = plan ∧ b' = b64Bytes sd ∧
      (∃ z, o = .Ok z) ∧ nunatak.engine.Signer.finished e' = .ok true := by
    rw [pe] at f
    obtain ⟨x₀, h₀, e₀, e₁, z, w, rfl, f₁, f₂⟩ := f
    obtain rfl : x = x₀ := Option.some.inj (hx.symm.trans h₀)
    cases a.symm.trans w
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_same (ex.symm.trans f₁))
    exact ⟨rfl, A.fixed.sid, ⟨_, rfl⟩, f₂⟩
  have go : semA Y (Batch.exchange p (bytes y.val)) B u = semA Y (framing p (dropPlan plan) do
      Batch.after p k plan rq sd (← given (← asks (.bytes k (bytes y.val))))) B u := by
    unfold Batch.exchange; rw [semA_bind_ok _ _ _ _ (semA_get ..), b]; rfl
  have Hb := bytes_step (Y := Y) hq req sid A.run.1 gs ⟨A.run.2.1, undone⟩ A.turn live (J.full q mem) (bytes y.val)
  rw [WP.uncurry'_pair] at spec
  rcases w : step (Y.setup rq q.me) (Y.inputs q rq sd) Q q.st (bytes y.val) with er | ⟨out, st'⟩ <;> rw [w] at Hb spec
  · obtain ⟨rfl, -⟩ := spec
    obtain ⟨rfl, D⟩ := O
    obtain ⟨u₁, E, o₁, st', S, pr, fl, hd, mine, -, -⟩ := semA_gives Hb (B.enter p none)
    rw [closing_none fun _ _ f => by obtain ⟨_, w⟩ := (sole f).2.2.1; cases w]
    refine ⟨.error none, _, u₁, go.trans (ends_error (B₁ := B.enter p none) (by erw [semA_bind_ok _ _ _ _ E]; rfl)), fun o => ⟨rfl, ?_⟩⟩
    exact J.dropped P W hp hx mem (pl ▸ i) (.steps S own sid (fun _ => seen) (.inr fun o h => ⟨o, h, rfl⟩)) pr
      (S.ground J.ground J.runs.1 (J.full q mem) fl) (S.ran J.runs.1 (hd o J.runs.1)) (S.full J.full fl) D fg reached
  obtain ⟨z, rfl, rfl, A', tg⟩ := spec
  obtain ⟨u₁, E, o₁, S, hd, part, more, most, s₁⟩ := semA_gives Hb (B.enter p none)
  obtain ⟨fb, fe, fin⟩ := WP.spec_imp_exists (P.signs W _ _ _ _ _ serves A').finished
  have ep' := isPlan_left A'.fixed.plan.1 i
  by_cases dl : st'.delivered
  swap
  · rw [if_neg dl] at s₁
    rw [decide_eq_false dl] at E
    rw [fin, decide_eq_false dl] at fe
    have nf : ¬ nunatak.engine.Signer.finished e' = .ok true := fun z => Bool.false_ne_true (ok_same (fe.symm.trans z))
    unfold Goes at O
    dsimp only at O
    rw [if_neg nf] at O
    obtain ⟨rfl, rfl⟩ := O
    rw [closing_none fun _ _ f => nf (sole f).2.2.2]
    refine ⟨.ok _, _, u₁, go.trans (ends_ok (by erw [semA_bind_ok _ _ _ _ E]; exact after_on ..)), fun o => ⟨rfl, ?_⟩⟩
    have S' := S.alike s₁.1
    have fl := full_of (r := { q with st := st' }) A' pl
    have := J.goes P W hp hx (l := B.seen p) (v := x.seen) (k := k) (rq := rq) (.steps S' own sid (fun _ => trivial) (.inl s₁.1.dropped)) s₁.2
      (S'.ground J.ground J.runs.1 (J.full q mem) fl) (S'.ran J.runs.1 (hd o J.runs.1)) (S'.full J.full fl) fg
      ⟨rfl, i, ep', _, S'.new, own, req, sid, undone, dl, Q, A', tg ▸ HT, gs, fun z => some' (List.prefix_nil.1 ((show st'.mine = [] from z) ▸ S.grows.1))⟩
      (J.place hp hx).seen (.inl rfl) seen reached
    rwa [update_eq_self] at this
  rw [if_pos dl] at s₁
  rw [decide_eq_true dl] at E
  rw [fin, decide_eq_true dl] at fe
  obtain ⟨u₂, o₂, s₂, E₂⟩ := after_done (Y := Y) (u := u₁) (B := B) (p := p) (k := k) (plan := plan) (rq := rq) (sd := sd)
    (out := z.map fun v => bytes v.val) (q := { q with st := st', done := true })
    (by rw [s₁.1.runs, delivered_runs]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hq).1) req sid
  have fin : the (fun z : nunatak.engine.Plan × Bytes => @Finishes (Y.C.batch Y.tr Y.T (inWork s p) []) s p y z.1 z.2) =
      some (plan, b64Bytes sd) :=
    the_eq (by rw [pe]; exact ⟨x, hx, e, e', z, a, A.fixed.sid, ex, fe⟩) fun b f => Prod.ext (sole f).1 (sole f).2.1
  have body := (semA_bind_ok Y _ _ (fun o => given o >>= Batch.after p k plan rq sd) E).trans E₂
  have done (o : ¬ Off u₂) := hF n s B u p x plan e k rq sd q e' Q st' u₂ small J hp hx a b hq A' (tg ▸ HT) ep' A.run.1 dl
    S.grows.1 S.grows.2 most (S.ran J.runs.1 (hd (fun z => o (o₂ z)) J.runs.1)) ⟨s₁.1.trans s₂.1, s₂.2.trans s₁.2⟩
  have same (o : ¬ Off u₂) : (said (Option.map fun v => bytes v.val) r).toOption =
      ((finished Y B p plan rq sd).1.toOption.map fun _ => z.map fun v => bytes v.val) ∧ Joint Y (n + 1) (closing Y s p y
      (some (said (Option.map fun v => bytes v.val) r), Code.after s p [] [] x x' (s.approvals p) s.signs)) (finished Y B p plan rq sd).2 u₂ := by
    obtain ⟨v, a', x₁, x₂, x₃, h₁, h₂, h₃, h₄, h₅, h₆⟩ := done o
    have : nunatak.party.Party.exchange x y = .ok ((match (generalizing := false) a' with | .Ok _ => .Ok z | .Err e => .Err e), x₃) := by
      unfold nunatak.party.Party.exchange
      simp only [a, core.option.Option.take, Std.uncurry_apply_pair, running_eq, ex, goes, fe, h₁, h₂, bind_tc_ok, if_true,
        nunatak.party.plan_of, nunatak.party.drops_plan, plan_clone]
      cases a' <;> simp only [core.result.Result.is_err, bind_tc_ok, Std.uncurry_apply_pair, if_true, Bool.false_eq_true, if_false] at h₃ ⊢
      · rw [← h₃, h₄, bind_tc_ok]
      · rw [h₃, bind_tc_ok, h₄, bind_tc_ok]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_same (run.symm.trans this))
    refine ⟨by rw [← h₅]; cases a' <;> rfl, ?_⟩
    unfold closing
    rw [fin, pe]
    exact h₆ reached
  unfold finished at same
  dsimp only at body same
  split at body <;> rename_i kp <;> rw [kp] at same
  · refine ⟨_, _, u₂, go.trans (ends_ok body), fun o => ⟨(same o).1, ?_⟩⟩
    have := (same o).2
    simpa only [Books.note, Books.noted, update_self, update_idem] using this
  · exact ⟨_, _, u₂, go.trans (ends_error body), same⟩
theorem matched_exchange (P : Parts) (W : Words64) (F : Y.Fair) (p y) : Matched Y (.exchange p y) := by
  intro n s B u hn J
  replace hn : n < 2 ^ 20 - 1 := by rcases hn with h | h; exacts [h, nomatch h]
  refine sim_hide J p y.val.length (Option.map fun v : alloc.vec.Vec U8 => bytes v.val)
    (fun x => @nunatak.party.Party.exchange (Y.C.batch Y.tr Y.T (inWork s p) []) x y) (Batch.exchange p (bytes y.val)) (closing Y s p y) rfl
    fun short hp x hx => ?_
  letI X := Y.C.batch Y.tr Y.T (inWork s p) []
  obtain ⟨⟨r, x'⟩, run, O⟩ := WP.spec_imp_exists ((J.total hp hx P W (by omega) (inWork s p) []).exchange (work_allowed hx) y short)
  have reached : Reached Y.calling x' := .exchange (work_allowed hx) (J.reached p x hx) (J.room hp hx (by omega)) short run
  replace O : Exchanging x y r x' := O
  suffices h : Shows Y n B u p y r (closing Y s p y
      (some (said (Option.map fun v => bytes v.val) r), Code.after s p [] [] x x' (s.approvals p) s.signs)) by
    obtain ⟨e, B', u', E, h⟩ := h
    exact ⟨r, x', e, B', u', run, E, h⟩
  have pe {w m} (a : x.preparing = some w) (i : IsPlan (planIn w) m) : inWork s p = m := by
    rw [inWork_eq hx a]; exact congrArg (·.getD noPlan) (the_plan i)
  have no (a : ∀ a b, x.preparing ≠ some (.Running a b)) (a' b') : ¬ @Finishes X s p y a' b' := fun ⟨x₀, h₀, _, _, _, w, _⟩ =>
    a _ _ (Option.some.inj (hx.symm.trans h₀) ▸ w)
  rcases (J.place hp hx).stage.turns with ⟨plan, n₁, n₂, k, rq, a, b, i, h₁, h₂, q, hq, own, me, req, sid, waits⟩ |
    ⟨plan, e, k, rq, sid, a, b, st⟩ | ⟨a, b⟩
  · rw [closing_none (no fun _ _ w => nomatch a.symm.trans w)]
    exact exchange_joined P W F J hp hx short a b i h₁ h₂ hq own me req sid waits (by rw [← pe a i]; exact O) reached
  · rw [a, b] at st
    have e := pe a st.2.1
    exact exchange_running P W (finish P W F) hn J hp hx short a b st e (by rw [← e]; exact run) (by rw [← e]; exact O) reached
  rw [closing_none (no a.2)]
  unfold Exchanging at O
  split at O
  · exact absurd ‹_› (a.1 _ _ _)
  · exact absurd ‹_› (a.2 _ _)
  obtain ⟨rfl, Q⟩ := O
  refine ⟨.error (some .Order), _, u, ?_, fun _ => ⟨rfl, J.quits hp hx Q reached⟩⟩
  unfold Batch.exchange; rw [semA_bind_ok _ _ _ _ (semA_get ..)]
  split
  · exact absurd ‹_› (b.1 _ _ _)
  · exact absurd ‹_› (b.2 _ _ _ _)
  · exact semA_outOfTurn ..

end Refine.Nunatak.Whole
