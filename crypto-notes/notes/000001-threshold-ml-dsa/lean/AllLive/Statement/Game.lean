import AllLive.Statement.Protocol
/-! # The all-live signer: the forgery game

Definition 1 of the proof. The adversary is the network, the coordinator and the parties of a set `C` that is fixed
ahead. It sees the encapsulation keys of the honest parties, names those of `C`, and gets the record and all parcels. It
delivers any parcel to an honest party, starts states by Commit, sends any request to any state, and names the message
that a party approves at Reveal. It wins with a signature that the verifier of ML-DSA-65 accepts on a context and a
message for which no session was bound by all honest parties.

State `n` is the one that the `n`-th Commit made. A step uses up its state, whatever its result, and a request for another
step than the next is refused, as is a Reveal beyond the cap. The game deals once, a party keeps the first parcel that passes, the game runs `qc`
Commits at most, and a party binds `qs` sessions at most. -/
noncomputable section
namespace AllLive
open Classical Common Finset Function

/-- A row, a KEM, the corrupt set, and the caps on Commits in all and on the sessions that one party binds. -/
structure Setting where (r : Row) (κ : Kem) (C : Finset r.Party) (qc qs : ℕ)
variable (G : Setting)
abbrev Setting.Party := G.r.Party
abbrev Setting.Code := AllLive.Code G.r G.κ
/-- The adversary's requests. At Deal the keys at honest places are not read. -/
inductive Req
  | deal (ek : G.Party → G.κ.EK) | load (i : G.Party) (p : Parcel G.r G.κ) | commit (i : G.Party)
  | reveal (n : ℕ) (ctx msg : Bytes) (cms : G.Party → Dig) (sum : G.r.Wraps) | flag (n : ℕ) (sds : G.Party → Seed)
  | respond (n : ℕ) (want : Finset (Fin G.r.K))
variable {G}
abbrev Req.Rep : Req G → Type
  | deal _ => Option (Record G.r × (G.Party → Parcel G.r G.κ)) | load .. => Bool | commit _ => Option (Dig × G.r.Wraps)
  | reveal .. => Option Seed | flag .. => Option (Fin G.r.K → Bool) | respond .. => Option (Fin G.r.K → Option (Vec 5 Fq))
/-- The step that a state has passed, with what it keeps. -/
inductive Stage (r : Row)
  | committed (c : Committed r) | revealed (c : Committed r) (e : Session r) | flagged (f : Flagged r) | spent
/-- A binding: the party, the session, and the context and message that the party approved. -/
abbrev Binding (G : Setting) := G.Party × Dig × Bytes × Bytes
/-- Whether Deal was asked, what it made, the parties that have loaded, their states in the order of the Commits, and the
bindings. -/
structure State (G : Setting) where
  (asked : Bool) (dealt : Option (Dealt G.r G.κ)) (signers : G.Party → Option (Signer G.r))
  (states : List (Signer G.r × Stage G.r)) (bound : List (Binding G))
def State.start : State G := ⟨false, none, fun _ => none, [], []⟩
/-- Party `i` may bind one more session. -/
def Room (bound : List (Binding G)) (i : G.Party) : Prop := bound.countP (·.1 = i) < G.qs
/-- The keys to which the dealer encrypts: the adversary's at corrupt places. -/
def merged (ek ek' : G.Party → G.κ.EK) (i : G.Party) : G.κ.EK := if i ∈ G.C then ek' i else ek i

/-- The answer to a request, for the honest keys `ek`, a way to deal and a way to load. -/
def answer (ek : G.Party → G.κ.EK) (dealer : (G.Party → G.κ.EK) → G.Code (Option (Dealt G.r G.κ)))
    (loader : Dealt G.r G.κ → G.Party → Parcel G.r G.κ → G.Code (Option (Signer G.r))) :
    (x : Req G) → State G → G.Code (x.Rep × State G)
  | .deal ek', s => if s.asked then pure (none, s) else
      (fun d => (d.map fun d => (d.record, d.parcels), { s with asked := true, dealt := d })) <$> dealer (merged ek ek')
  | .load i p, s => match s.dealt with
    | some d => if i ∉ G.C ∧ s.signers i = none then
        (fun a => (a.isSome, { s with signers := update s.signers i a })) <$> loader d i p else pure (false, s)
    | none => pure (false, s)
  | .commit i, s => match s.signers i with
    | some a => if s.states.length < G.qc then do
        let c ← commit a (← sample (unif Seed))
        pure (c.map fun c => (c.1.cm, c.2), { s with states := s.states ++ [(a, c.elim .spent (.committed ·.1))] })
      else pure (none, s)
    | none => pure (none, s)
  | .reveal n ctx msg cms sum, s => match s.states[n]? with
    | some (a, .committed c) => if Room s.bound a.i then
        (fun | some e => (some c.sd, { s with states := s.states.set n (a, .revealed c e), bound := (a.i, e.ssid, ctx, msg) :: s.bound })
             | none => (none, { s with states := s.states.set n (a, .spent) })) <$> reveal a c ctx msg cms sum
      else pure (none, s)
    | _ => pure (none, s)
  | .flag n sds, s => match s.states[n]? with
    | some (a, .revealed c e) =>
      (fun f => (f.map (·.bits), { s with states := s.states.set n (a, f.elim .spent .flagged) })) <$> flag a c e sds
    | _ => pure (none, s)
  | .respond n want, s => match s.states[n]? with
    | some (a, .flagged f) => (·, { s with states := s.states.set n (a, .spent) }) <$> respond a f want
    | _ => pure (none, s)

/-- What the adversary sees first: the keys of the honest parties. -/
abbrev Input (G : Setting) := G.Party → Option G.κ.EK
def shown (ek : G.Party → G.κ.EK) : Input G := fun i => if i ∈ G.C then none else some (ek i)
/-- A context, a message and a decoded signature. -/
abbrev Output := Bytes × Bytes × Sig
abbrev Reply (G : Setting) : Ora G.r G.κ ⊕ Req G → Type := Two Ora.Ans Req.Rep
abbrev Adversary (G : Setting) := Input G → Prog (Ora G.r G.κ ⊕ Req G) (Reply G) Output
/-- No session on this context and message was bound by all honest parties. -/
def Unbound (bound : List (Binding G)) (ctx msg : Bytes) : Prop := ∀ ssid, ∃ i ∉ G.C, (i, ssid, ctx, msg) ∉ bound
/-- The win. The verifier expands the matrix from the seed in the record. -/
def verdict (o : Output) (s : State G) : G.Code Bool := match s.dealt with
  | some d => do
    let pk : PK := ⟨d.record.rho, ← H (.expandA d.record.rho), d.record.t1⟩
    let ok ← accepts fips 55 pk (format o.1 o.2.1) o.2.2
    pure (decide (ok ∧ o.1.length < 256 ∧ Unbound s.bound o.1 o.2.1))
  | none => pure false
variable (G) in
/-- The game. It draws the seeds of the parties' keys and the dealer's 64 bytes. -/
def game : Game (Input G) (Reply G) Output :=
  .on Ora.law
    (do let seeds ← sample (unif (G.Party → Dig)); let bytes ← sample (unif Dig)
        pure (shown fun i => (G.κ.gen (seeds i)).1, seeds, bytes, (State.start : State G)))
    (fun | .inl z, s => (·, s) <$> call z
         | .inr x, (seeds, bytes, s) => let D (u : Use G.r) : G.Code u.Ans := H (.deal bytes u)
           (fun y => (y.1, seeds, bytes, y.2)) <$> answer (fun i => (G.κ.gen (seeds i)).1)
             (fun ek => deal D (encapsulate D ek) ek) (fun d i => load d.record i (G.κ.gen (seeds i)).2) x s)
    fun o s => verdict o s.2.2
end AllLive
