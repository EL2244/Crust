import Refine.MoulinMajorityFull.Proof.AbsLine
/-! # A party's process on plain data, for the calls on runs

PartyQ writes the state of Participant (participant.rs) on plain data, and its calls move runs as begin, advance,
step, disclose and drop_steps do. A run is a Chain of Proof.AbsLine, whose code is a parameter that the claims take to
be the translated run, and the code's maps are functions here. The model does not read the mark of a guard and does
not wipe. -/
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games
open Aeneas.Std (Result)

/-- End of lib.rs: a failed test by its number, a disclosure (shown), too few candidates, a share that the disk did not
store, a failed source, a bad message, or no such run. -/
inductive EndQ | failed (t : ℕ) | shown | few | disk | source | badMessage | noRun
  deriving DecidableEq
/-- What a run ends with, as Done of participant/runs.rs: the report of a stored share (key), a ready batch, the last
message of a signing session or none (online), an old party's last message in a resharing (reshared), or a helper's
last message in a packed batch (helped). -/
inductive DoneQ (B : Type) | key (report : Bytes) | batch (b : B) | online (last : Option Bytes) | reshared (last : Bytes)
  | helped (last : Bytes)
/-- What a reply leads to, as Step of participant.rs. -/
inductive StepQ | send (m : Bytes) | report (r : Bytes) | ready | last (m : Bytes) | rejected | complaint (m : Bytes)
  | listen | reshared (m : Bytes)
/-- The code of a run: from its duty and a line, the result of the run and the line after it. -/
abbrev RunQ (D B : Type) := D → Line → Result (Aeneas.Std.core.result.Result (DoneQ B) EndQ × Line)

/-- The state of a party's process, for duties D, ready batches B and approvals of resharing J. It holds the host, the
bytes of its committee, the key generations left (keyGens), the approved messages by their hash, the approval of each
signing session (phases), and the approvals of resharing. waiting gives for a run its owner (the batch of a signing
session, else the run itself), the round that its reply must close and its chain, ready gives the ready batches, and
started counts the runs. -/
structure PartyQ (D B J : Type) where
  (host : Host) (committee : Bytes) (keyGens : ℕ) (messages : Dig → Bool) (phases : ℕ → Option Dig) (approvals : J)
  (waiting : ℕ → Option (ℕ × ℕ × Chain D)) (ready : ℕ → Option B) (started : ℕ)

namespace PartyQ
variable {D B J : Type} (run : RunQ D B) (q : PartyQ D B J)

/-- drop_steps: drops the chains of the run o and of each run that it owns, and its ready batch. -/
def dropSteps (o : ℕ) : PartyQ D B J :=
  { q with
    waiting := fun c => (match q.waiting c with
      | some x => if c = o ∨ x.1 = o then none else some x
      | none => none),
    ready := Function.update q.ready o none }
/-- sound: once the source has failed, it gives the end source and drops all waiting runs and ready batches. -/
def sound : Except EndQ Unit × PartyQ D B J :=
  if q.host.sound then (.ok (), q) else (.error .source, { q with waiting := fun _ => none, ready := fun _ => none })

/-- The last message (a disclosure or a complaint) that a step of the chain left, if any. -/
def leftOf (c : Chain D) : Option Bytes := match c.left with
  | some (some w) => some w
  | _ => none

/-- The state after a step of a chain that leaves the host h. A step that ends with source marks the host as failed. -/
def afterStep (stood : Stood (DoneQ B) EndQ) (h : Host) : PartyQ D B J := match stood with
  | .ended .source => { q with host := h.fail }
  | _ => { q with host := h }
/-- A run that ended with an error drops the steps of its owner o. -/
def dropIfEnded (stood : Stood (DoneQ B) EndQ) (o : ℕ) : PartyQ D B J := match stood with
  | .ended _ => q.dropSteps o
  | _ => q
/-- What a sound process makes of where the chain of run r stood after a step. A disclosure, or a failed test of tags,
gives the message that the step left, if there is one, and each other end is an error. A chain that waits is kept for
the round next, a batch becomes ready, and a stored share, a resharing at an old party or a helper's end drops the
owner's steps. -/
def settle (r owner next : ℕ) (c : Chain D) (stood : Stood (DoneQ B) EndQ) : Except EndQ StepQ × PartyQ D B J :=
  let q := q.dropIfEnded stood owner
  match stood, leftOf c with
  | .ended .shown, some w => (.ok (.last w), q)
  | .ended (.failed 4), some w => (.ok (.complaint w), q)
  | .ended e, _ => (.error e, q)
  | .waiting m, _ =>
    (.ok (match m with | some m => .send m | none => .listen),
      { q with waiting := Function.update q.waiting r (some (owner, next, c)) })
  | .done (.key rep), _ => (.ok (.report rep), q.dropSteps owner)
  | .done (.batch b), _ => (.ok .ready, { q with ready := Function.update q.ready r (some b) })
  | .done (.online l), _ => (.ok (match l with | some m => .last m | none => .rejected), q)
  | .done (.reshared l), _ => (.ok (.reshared l), q.dropSteps owner)
  | .done (.helped l), _ => (.ok (.last l), q.dropSteps owner)

/-- The message at which a step waits and the last message that it left each fit a vector of the code. -/
def Fits (stood : Stood (DoneQ B) EndQ) (c : Chain D) : Prop :=
  (∀ m, stood = .waiting (some m) → m.length ≤ Aeneas.Std.Usize.max) ∧
    ∀ w, c.left = some (some w) → w.length ≤ Aeneas.Std.Usize.max

/-- advance: runs the chain of run r on an input, between two tests of the source, and settles the result. It fails if a
message does not fit a vector, as the model of the chain does. -/
def advance (r owner : ℕ) (c : Chain D) (next : ℕ) (got : Option Got) : Result (Except EndQ StepQ × PartyQ D B J) := do
  match q.sound with
  | (.error e, q) => pure (.error e, q)
  | (.ok (), q) =>
    let (stood, c, h) ← Chain.step run c q.host got
    if ¬ Fits stood c then .fail .panic else
    match (q.afterStep stood h).sound with
    | (.error e, q) => pure (.error e, q)
    | (.ok (), q) => pure (q.settle r owner next c stood)

/-- begin: starts a chain under the next number, as a run of its own or as a signing session of a batch. It fails where
the count of 64 bits would overflow. -/
def begin (batch : Option ℕ) (c : Chain D) : Result (ℕ × Except EndQ StepQ × PartyQ D B J) :=
  if q.started + 1 < 2 ^ 64 then
    let r := q.started + 1
    (fun x => (r, x)) <$> ({ q with started := r }).advance run r (batch.getD r) c 1 none
  else .fail .panic

/-- step: takes the next reply of a run or a signing session. At a sound process, a reply for no waiting run or out of
turn gives noRun and changes nothing. It fails where the number of the next round would overflow a word. -/
def step (r : ℕ) (reply : Bytes × Bytes × ℕ) : Result (Except EndQ StepQ × PartyQ D B J) :=
  match q.sound with
  | (.error e, q) => pure (.error e, q)
  | (.ok (), q) => match q.waiting r with
    | none => pure (.error .noRun, q)
    | some (owner, flight, c) =>
      if flight ≠ reply.2.2 then pure (.error .noRun, q)
      else if ¬ flight < Aeneas.Std.Usize.max then .fail .panic
      else ({ q with waiting := Function.update q.waiting r none }).advance run r owner c (flight + 1) (some (some reply))

/-- disclose: takes the coordinator's End on a waiting run, and gives the disclosure or the error that ends the run. Any
other outcome fails, as the code panics there. -/
def showEnd (r : ℕ) : Result (Except EndQ Bytes × PartyQ D B J) :=
  match q.sound with
  | (.error e, q) => pure (.error e, q)
  | (.ok (), q) => match q.waiting r with
    | none => pure (.error .noRun, q)
    | some (owner, flight, c) => do
      let y : Except EndQ StepQ × PartyQ D B J ←
        ({ q with waiting := Function.update q.waiting r none }).advance run r owner c flight (some none)
      let q := y.2
      match y.1 with
      | .error e => pure (.error e, q)
      | .ok (.last w) => pure (.ok w, q)
      | .ok _ => .fail .panic
end PartyQ
end Refine.MoulinMajorityFull
