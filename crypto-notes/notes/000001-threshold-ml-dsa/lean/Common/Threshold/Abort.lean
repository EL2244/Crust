import Common.Threshold.Network
/-! # Correctness, robustness and identifiable abort of one signing session

A *session* is the run of an honest coordinator on one request: the command `coordinate r`. The goals below read it on
the relay of `Threshold/Network`, with a bound `B` on the rounds that it waits (ticks), at the moment at which it is
first over, so that approvals that come later change nothing. Correctness is robustness with no
corrupt machine (`Model.static (fun _ => 0)`). The goals for several rounds, key generation, resharing and
preprocessing are in `Threshold/Rounds`; this file has the form for one round. A claim
states, in its model's `allows`, that a coordinator starts only on requests that name it, as its scheme reads them. 
**Scope.** These goals are known to be sound for what the witness covers: keys given by a dealer; no tokens, erasures or
ideal resources; one tick with no exchange after a timeout; checks that hold against unbounded adversaries; a wire whose
inputs carry a true sender and any body, whose route only copies from the output, and whose chains of messages end; and a
model whose only rule names the coordinator's run, with `Wire.Faithful` and `Model.Reaches` stated for each request
beside the claim. Outside this scope the forms `Model.Robust` and `Model.Blames` are not safe: a scheme can meet
them by an early abort, an erasure or a message that it sends itself, and schemes with tokens, with an exchange after a
timeout, or with blame that rests on a computational check can fail them though they behave well. A claim outside the
scope uses `Threshold/Rounds` or a game of its own. A session counts only under a protected key, which one command to move it can end also if the scheme ignores it. `Threshold/Refused/Aborts` states the goals without this loss. -/
noncomputable section
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (W : Wire S) (w : Log S)

/-- The run of machine `i` that coordinates, with the holding in which the key was born. -/
structure Session (τ : Types) where (origin : Holding τ) (i : τ.Id) (run : ℕ)
/-- The notes of a run. -/
def Log.notes (i : τ.Id) (run : ℕ) : List (Note τ) :=
  w.events.flatMap fun | .step j r _ _ n => if j = i ∧ r = run then n else [] | _ => []
/-- Party `x` holds the key of `h`: the key is given to the committee, or the party ended key generation or resharing
into `h` with it. -/
def Log.Holds (h : Holding τ) (x : τ.Card) : Prop := S.given w.pub h ∨
  w.Party x fun j => ∃ r aux, (w.Started j r (.keygen h.com aux) ∨ ∃ h', w.Started j r (.reshare h' h.com aux)) ∧
    w.Noted j r (.key h.key)
/-- The committee bears its unclean parties. -/
def Model.Fitting (c : Committee τ) : Prop := M.tolerates c {x ∈ c.parties | ¬ w.Clean x}
/-- Party `c` can serve the request: it holds the key and has not erased it, it approved the request, and the request
echoes its own token or none for it. -/
def Log.Serves (r : Request τ) (c : τ.Card) : Prop :=
  w.Holds r.share c ∧ ¬ w.Party c (fun j => ∃ run, w.Noted j run (.erased r.share)) ∧ w.Approved c r ∧ w.Echoed c r
/-- The request can be served: its signers lie in the committee and reach the threshold, and each clean signer holds the
key, has not erased it, approved this very request and has its own token or none echoed. For robustness (`blame` false) the clean signers alone must also reach the
threshold; for blame the unclean signers count too, as they could have served. -/
def Log.Ready (blame : Bool) (r : Request τ) : Prop :=
  r.signers ⊆ r.share.com.parties ∧ r.share.com.T ≤ #r.signers ∧ (∀ c ∈ r.signers, w.Clean c → w.Serves r c) ∧
  (blame ∨ r.share.com.T ≤ #{c ∈ r.signers | w.Clean c})
/-- The session is an honest coordinator's run on a ready request, under a protected key, in a committee that bears its
corrupt parties. -/
def Model.Live (blame : Bool) (p : Session τ) (r : Request τ) : Prop :=
  ¬ w.Corrupt p.i ∧ w.Started p.i p.run (.coordinate r) ∧ w.Ready blame r ∧ M.Fitting w r.share.com ∧
  M.Protects w false p.origin ∧ M.Line w true p.origin r.share
/-- The valid signatures that the run noted, as a program that verifies them. -/
def Log.signed (p : Session τ) (r : Request τ) : Prog O RO Prop := do
  let ok ← (w.notes p.i p.run).mapM fun | .signature s => S.verify w.pub r.share.key r.msg s | _ => pure False
  pure (∃ v ∈ ok, v)
/-- The run has given up, or waited `B` rounds. -/
def Wire.Over (B : ℕ) (i : τ.Id) (run : ℕ) : Prop := .abort ∈ w.notes i run ∨ B ≤ W.ticks w i run
/-- The log as it stood after each event, oldest first. -/
def Log.moments : List (Log S) := w.events.tails.reverse.map (Log.mk w.pub)
/-- The log at the first moment at which `P` held. Goals read approvals there, so that what comes later changes nothing. -/
def Log.first (P : Log S → Prop) : Option (Log S) := w.moments.find? fun v => decide (P v)

/-- Liveness, the positive goal: a live session notes a valid signature. -/
def Model.delivered : Goal S (Session τ × Request τ) := fun (p, r) g => do
  pure (M.Live g.log true p r ∧ (← g.log.signed p r))
/-- The network `A` reaches a signature with the corrupt machines `C`, except with chance `ε`. A claim prints its `A`: a
relay that runs the code of `C` honestly, where `C` holds as many parties of the session's committee as it bears. A
scheme that never notes a signature meets no such claim with `ε < 1`. -/
def Model.Reaches (E : Env O RO) (C : Finset τ.Id) (A : Adversary S (Session τ × Request τ)) (ε : ℝ) : Prop :=
  1 - ε ≤ M.adv E C M.delivered A
/-- Robustness fails: at the moment the session first was over, it was live and had no valid signature. -/
def Model.stalled (B : ℕ) : Goal S (Session τ × Request τ) := fun (p, r) g =>
  match g.log.first (fun v => W.Over v B p.i p.run) with
  | some v => do pure (M.Live v false p r ∧ ¬ (← v.signed p r))
  | none => pure False
/-- Local blame is unsound: an honest coordinator blames a party that was never corrupt and could serve the request when
it was blamed, in a committee that bears its corrupt parties. Serving includes having approved the request, so a party
whose approval had not reached the log when it was blamed is not protected, and the network decides when a tick comes
(`Witness.EarlyTickBlames`). -/
def Model.framed : Goal S ((Session τ × Request τ) × τ.Card × τ.Proof) := fun ((p, r), c, e) g =>
  pure (¬ g.log.Corrupt p.i ∧ g.log.Started p.i p.run (.coordinate r) ∧ M.Fitting g.log r.share.com ∧ g.log.Clean c ∧
    ∃ v ∈ g.log.first (fun v => .blame c e ∈ v.notes p.i p.run), v.Serves r c)
/-- Local blame is incomplete: at the moment the session first was over, it was live, had no valid signature, and had
blamed no signer. -/
def Model.unexplained (B : ℕ) : Goal S (Session τ × Request τ) := fun (p, r) g =>
  match g.log.first (fun v => W.Over v B p.i p.run) with
  | some v => do pure (M.Live v true p r ∧ ¬ (← v.signed p r) ∧ ∀ c e, .blame c e ∈ v.notes p.i p.run → c ∉ r.signers)
  | none => pure False

/-- A public judge reads a proof against a signer of a request. -/
structure Judge (S : Scheme τ O RO) where
  accepts : τ.Pub → Request τ → τ.Card → τ.Proof → Prog O RO Prop
/-- Public blame is unsound: anyone shows a proof against a clean signer, in a committee that bears its corrupt parties,
and the judge accepts it. Completeness of public blame is not stated here, since a signer that goes silent leaves no
proof without a public log with deadlines; so a claim of public blame is a claim of soundness alone, which a judge that
accepts nothing meets. -/
def Model.slandered (J : Judge S) : Goal S (Request τ × τ.Card × τ.Proof) := fun (r, c, e) g => do
  pure ((← J.accepts g.log.pub r c e) ∧ M.Fitting g.log r.share.com ∧ g.log.Clean c)
/-- A claim of robustness: on the relay of its wire, with `0 < B`, each adversary stalls a session with chance at most
`ε`. The model's own rules read commands alone, so that they cannot hold a tick back. -/
def Model.Robust (E : Env O RO) (C : Finset τ.Id) (B : ℕ) (ε : ℝ) : Prop :=
  0 < B ∧ (∀ w i run y, M.allows w i run (.inr y)) ∧ ∀ A, (M.over W).adv E C ((M.over W).stalled W B) A ≤ ε
/-- A claim of local blame, in the same form: each adversary frames a party, or leaves a session unexplained, with
chance at most `ε`. -/
def Model.Blames (E : Env O RO) (C : Finset τ.Id) (B : ℕ) (ε : ℝ) : Prop :=
  0 < B ∧ (∀ w i run y, M.allows w i run (.inr y)) ∧ (∀ A, (M.over W).adv E C (M.over W).framed A ≤ ε) ∧
    ∀ A, (M.over W).adv E C ((M.over W).unexplained W B) A ≤ ε
end Common.Threshold
