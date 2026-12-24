import Refine.GlazeLasting.Statement.LateLaws
/-! # The calls of a signer (section 9 of specs/glaze-lasting.md)

Each call takes the signer and the loaded store. S holds the rounds of a pool, C the calls of Check and O the provers and verifiers of a merged block. -/
noncomputable section
namespace Refine.GlazeLasting.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open glaze_lasting.error (Abort)
open Common (Bytes)
open Glaze (Hash Runs Words64 Vec cshake text)
open GlazeJoined (Setting Key setting keyOf)

/-- What a caller may ask of a signer. An approval names a key, a set and a message. -/
inductive Call
  | start (a : Pool.Ask) (task : Bytes) (count : ℕ) (fresh : Bytes) | round (reply : Bytes) | resume | «end» | retire (b : ℕ)
  | commit (msg fresh : Bytes) | reveal (msg group : Bytes) (set : List ℕ) (M : Bytes) | score (msg fresh : Bytes) | prove (msg fresh : Bytes)
  | weigh (msg : Bytes) | fix (msg fresh : Bytes) | call (msg : Bytes) | «open» (msg : Bytes) | answer (msg : Bytes)
/-- What it gives: bytes to send, a list of marks to write, the news that the pool is ready, or nothing. -/
inductive Out | send (x : Bytes) | write (w : Write) | ready | done

namespace Signer
variable (H : Hash) (S : Pool.Fns) (C : Check.Fns) {O : Relation.Fns} (Γ : Setting) (κ : Key) (s : Signer O.Part) (l : Loaded)
abbrev Turn (O : Relation.Fns) := Option (Except Abort Out × Signer O.Part × Loaded)
def ended : Signer O.Part := { s with pool := none }
def holding (p : Pool O.Part) : Signer O.Part := { s with pool := some p }
/-- The test of the store: this load, no write owed and no member marked. A mark ends the pool, with the refusal e. -/
def stored (e : Pool O.Part → Abort) (f : Pool O.Part → Turn O) : Turn O := match s.pool with
  | none => some (.error .State, s, l)
  | some p => match l.admits p.run.load p.run.ask.set with
    | .ok _ => f p
    | .error .Marked => some (.error (e p), s.ended, l)
    | .error x => some (.error x, s, l)
/-- The same, and no verdict waits. -/
def admitted (f : Pool O.Part → Turn O) : Turn O :=
  s.stored l (fun _ => .Marked) fun p => if p.waiting.isSome then some (.error .State, s, l) else f p
/-- A step of a block, after the test x. -/
def onBlock (x : Except Abort Unit) (f : Pool O.Part → Step (Pool O.Part)) : Turn O := s.admitted l fun p => match x with
  | .error e => some (.error e, s, l)
  | .ok _ => (f p).map fun (r, q) => (r.map .send, s.holding q, l)
/-- A reply of the session. A refusal ends the pool. -/
def round (reply : Bytes) : Turn O := s.admitted l fun p => if p.run.record.isSome then some (.error .State, s, l) else
  (S.take p.run κ l s.last reply).run.map fun
    | .error e => (.error e, s.ended, l)
    | .ok (next, ρ, l') => let (out, waits) := match next with
        | .send m => (Out.send m, none) | .write w => (.write w, some .multiply) | .ready => (.ready, none)
      (.ok out, ⟨some { p with run := ρ, waiting := waits }, some ρ.sid⟩, l')
/-- The step that waits, after the write. While a verdict waits, each mark in the set is told as a failed column test. -/
def resume : Turn O := s.stored l (fun p => if p.waiting.isSome then .Column else .Marked) fun p =>
  let q := { p with waiting := none }
  match p.waiting with
  | none => some (.error .State, s, l)
  | some .multiply => (S.multiply p.run l).run.map fun
    | .ok (m, ρ) => (.ok (.send m), s.holding { q with run := ρ }, l)
    | .error e => (.error e, s.ended, l)
  | some (.answer b w t proofs) => match orElse p.run.session .State >>= (C.accept · l t) with
    | .ok _ => (q.respond H Γ κ b w proofs).run.map fun r => (r.map .send, s.holding q, l)
    | .error e => some (.error e, s.ended, l)
/-- Answer. A refusal in the messages of Check ends the pool. -/
def answer (msg : Bytes) : Turn O := s.admitted l fun p =>
  match p.block msg >>= fun b => match p.state[b]! with | .weighed .. => .ok b | _ => .error .State with
  | .error e => some (.error e, s, l)
  | .ok b => (p.test C l b msg).map fun
    | (.ok w, q, l') => (.ok (.write w), s.holding q, l')
    | (.error e, _, l') => (.error e, s.ended, l')
def step [Ext] : Call → Turn O
  | .start a task count u => some <| match Pool.start Γ κ l a task count u with
    | .ok (ρ, m) => (.ok (.send m), s.holding ⟨ρ, .replicate a.L.blocks .fresh, .replicate a.L.groups false, none⟩, l)
    | .error e => (.error e, s, l)
  | .round y => s.round S κ l y
  | .resume => s.resume H S C Γ κ l
  | .end => some (.ok .done, s.ended, l)
  | .retire b => some <| match s.pool with
    | some p => if b < p.state.length ∧ p.run.toss.isSome ∧ p.waiting.isNone then (.ok .done, s.holding (p.spend b), l) else (.error .State, s, l)
    | none => (.error .State, s, l)
  | .commit m u => s.onBlock l (.ok ()) (·.commit H Γ κ m u)
  | .reveal m g set M => s.onBlock l (need (g = κ.group ∧ set = κ.set) .Task) (·.reveal H Γ m M)
  | .score m u => s.onBlock l (.ok ()) (·.score H Γ κ m u)
  | .prove m u => s.onBlock l (need (κ.form.1 ≠ 4) .Task) (·.prove H Γ κ m u)
  | .weigh m => s.onBlock l (.ok ()) (·.weigh H C Γ l m)
  | .fix m u => s.onBlock l (need (κ.form.1 = 4) .Task) (·.fix H Γ κ m u)
  | .call m => s.onBlock l (.ok ()) (·.call H m)
  | .open m => s.onBlock l (.ok ()) (·.open H C Γ l m)
  | .answer m => s.answer C l m
end Signer

/-! ## The calls of the code -/

abbrev Seed := Std.Array U8 32#usize
inductive Ask
  | start (q : pool.Request) (a : Pool.Ask) (task : Slice U8) (count : U64) (u : Std.Array U8 64#usize) | round (y : Slice U8) | resume | «end»
  | retire (b : Usize) | commit (m : Slice U8) (u : Seed) | reveal (m : Slice U8) (a : glaze_joined.sign.Approval) | score (m : Slice U8) (u : Seed)
  | prove (m : Slice U8) (u : Seed) | weigh (m : Slice U8) | fix (m : Slice U8) (u : Seed) | call (m : Slice U8) | «open» (m : Slice U8)
  | answer (m : Slice U8)
def Ask.call' : Ask → Call
  | .start _ a t n u => .start a (bytes t.val) n.val (bytes u.val) | .round y => .round (bytes y.val) | .resume => .resume | .end => .end
  | .retire b => .retire b.val | .commit m u => .commit (bytes m.val) (bytes u.val)
  | .reveal m a => .reveal (bytes m.val) (bytes a.key.val) (nats a.set.val) (bytes a.message.val) | .score m u => .score (bytes m.val) (bytes u.val)
  | .prove m u => .prove (bytes m.val) (bytes u.val) | .weigh m => .weigh (bytes m.val) | .fix m u => .fix (bytes m.val) (bytes u.val)
  | .call m => .call (bytes m.val) | .open m => .open (bytes m.val) | .answer m => .answer (bytes m.val)
/-- A request is read as one of the text, and has the attempts of the row if it bears the steering name of the group. Strings have under 2^32 bytes. -/
def Ask.Ok (Γ : Setting) : Ask → Prop
  | .start q a t .. => Pool.RequestIs q a ∧ (a.sn = Γ.sn → a.L.per = Γ.per) ∧ t.length < 2 ^ 32
  | .resume | .end | .retire _ => True
  | .reveal m a => m.length < 2 ^ 32 ∧ a.message.length < 2 ^ 32
  | .round m | .commit m _ | .score m _ | .prove m _ | .weigh m | .fix m _ | .call m | .open m | .answer m => m.length < 2 ^ 32
def asStep {α : Type} (f : α → Option sign.Step) : core.result.Result α Abort → core.result.Result (Option sign.Step) Abort
  | .Ok x => .Ok (f x) | .Err e => .Err e
/-- The call, with each result as a step: bytes as Send, a write as Write, and none for no value. -/
def Ask.run [Ext] (s : sign.Signer) (L : store.Loaded) : Ask → Result (core.result.Result (Option sign.Step) Abort × sign.Signer × store.Loaded) :=
  let sent (x : Result (core.result.Result (Vec U8) Abort × sign.Signer)) := do let (r, s') ← x; pure (asStep (some <| .Send ·) r, s', L)
  fun
  | .start q _ t n u => sent (s.start L q t n u) | .round y => do let (r, s', L') ← s.round L y; pure (asStep some r, s', L')
  | .resume => sent (s.resume L) | .end => do let s' ← s.end; pure (.Ok none, s', L) | .retire b => do let (r, s') ← s.retire b; pure (asStep (fun _ => none) r, s', L)
  | .commit m u => sent (s.commit L m u) | .reveal m a => sent (s.reveal L m a) | .score m u => sent (s.score L m u) | .prove m u => sent (s.prove L m u)
  | .weigh m => sent (s.weigh L m) | .fix m u => sent (sign.tossed.Signer.fix s L m u) | .call m => sent (sign.tossed.Signer.call s L m)
  | .open m => sent (sign.tossed.Signer.open s L m) | .answer m => do let (r, s', L') ← s.answer L m; pure (asStep (some <| .Write ·) r, s', L')
def OutIs : Option sign.Step → Out → Prop
  | some (.Send v), .send x => text v = x | some (.Write W), .write w => IsWrite W w | some .Ready, .ready | none, .done => True | _, _ => False
structure SignerIs (O : Relation.Fns) (g A Φ K) (s : sign.Signer) (σ : Signer O.Part) : Prop where
  (group : s.group = ⟨g⟩) (key : s.key = K) (pool : Option.Rel (PoolIs O (setting g A Φ) (keyOf g A K)) s.pool σ.pool)
  (last : s.last.map (bytes ·.val) = σ.last)
/-- Once a session stands, a load that bears the name of the load of the pool is that of this party. Upload tests it. -/
def Signer.On {Part : Type} (σ : Signer Part) (κ : Key) (l : Loaded) : Prop :=
  ∀ p ∈ σ.pool, l.load = p.run.load → p.run.session ≠ none → l.store.party = κ.id

/-- **Each call of a signer computes its step.** A new signer holds nothing. At each state, each call that meets Ask.Ok, on any strings under 2^32 bytes, never panics (debug assertions are off),
ends just if the step has a value, and then gives its result, the next state of the signer and that of the store, on which the next call may run. The key stays. -/
def Signs [Ext] (S : Pool.Fns) (C : Check.Fns) (O : Relation.Fns) : Prop := ∀ g A Φ K, Premises g A Φ K → let Γ := setting g A Φ; let κ := keyOf g A K
  sign.Signer.new ⟨g⟩ K ⦃ s => SignerIs O g A Φ K s ⟨none, none⟩ ⦄ ∧ ∀ s σ, SignerIs O g A Φ K s σ →
    sign.Signer.impl.key s = .ok K ∧ s.into_key = .ok K ∧ ∀ L l, IsLoaded L l → σ.On κ l → ∀ a : Ask, a.Ok Γ →
      Runs (a.run s L) (σ.step cshake S C Γ κ l a.call') fun r y => Alike OutIs r.1 y.1 ∧ SignerIs O g A Φ K r.2.1 y.2.1 ∧ IsLoaded r.2.2 y.2.2 ∧ y.2.1.On κ y.2.2
def Claim : Prop := ∀ [Ext] S C O [Store.Laws] [Pool.Starts] [Pool.Laws S] [Check.Laws C] [Early.Laws] [Late.Laws O C], Words64 → Signs S C O

end Refine.GlazeLasting.Sign
