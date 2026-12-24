import Refine.MoulinMajorityFull.Proof.ClaimGame
import Refine.MoulinMajorityFull.Proof.PartyState
/-! # A call's world, and a model of signing starts, steps, disclosures and ends

The first definitions say how the Box of a call (Proof.ClaimGame) enters the model of a host. The rest model
open_signing, step, disclose and end of Signer on plain data, as signer/party.rs and participant.rs make them. This
model is a step of the proof, and Proof.PartyRefines shows that the translated code follows it. A handle is the pair
of the Signer's number and the run's number. An opening is read by decodeParts as three parts, which stands for
hash::spans. An empty message shows as none. -/
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games
open Aeneas.Std (Result)

/-- The three fresh values of the call in turn, and zeros after them. -/
def Box.tape (b : Box) (n : ℕ) : Fin 64 → Fin 256 := if hn : n < 3 then b.fresh ⟨n, hn⟩ else fun _ => 0
/-- The faults of the disk as the host reads them: whether lacks can tell that a name is free, whether create writes, and
whether it confirms. The last is also the answer on a mark. -/
def Box.faults (b : Box) : Fin 3 → Bool := ![!b.fault.taken, b.fault.writes, b.fault.confirms]
/-- The world of a call enters the host: the count of the source, the fresh values, the disk and its faults. Three reads
of the source can succeed, and none if the source says that it fails. -/
def Host.enter (h : Host) (b : Box) : Host :=
  { h with calls := b.count, tape := b.tape, lasts := if b.fault.fails then 0 else 3, files := b.disk, fault := b.faults }
/-- A message as it shows. An empty one counts as none. -/
def msgOf (m : Bytes) : Option Bytes := if m = [] then none else some m

namespace SignerQ
variable {B W : Type} (X : Tables) (ops : ReadyOps B W) (run : RunQ (DutyQ B W) B) (s : SignerQ B W)

/-- Signer::own: the number of the run, if the handle carries the number of this Signer. -/
def own (h : ℕ × ℕ) : Option ℕ := if h.1 = s.number then some h.2 else none
/-- The hash under which an approval of the message m for the stored share of this name is kept. -/
def approval (named : Dig) (m : Bytes) : Dig := X.hashOf "approval" [List.ofFn fun i => named i, m]
/-- Forgets the signing sessions whose chains are gone, as prune_signings of participant.rs does. -/
def PartyQ.prune {D J : Type} (m : PartyQ D B J) : PartyQ D B J :=
  { m with phases := fun r => if (m.waiting r).isSome then m.phases r else none }

/-- The start of a signing session on the ready batch b, as open_signing of participant.rs makes it. With no such batch,
or another run identifier, it gives noRun and changes nothing, and it changes nothing if the batch refuses the attempts.
Else the session begins, and its approval is kept. It does not return where the taking of attempts gives no value. -/
def online (b : ℕ) (sid attempts message : Bytes) : Result (Except EndQ StepQ × ℕ × SignerQ B W) :=
  match s.party.ready b with
  | none => pure (.error .noRun, 0, s)
  | some rb =>
    if ops.sid rb ≠ sid then pure (.error .noRun, 0, s) else
    let a := approval X (ops.keyShare rb) message
    match ops.take rb (s.party.messages a) attempts message with
    | none => .fail .panic
    | some (.error e) => pure (.error e, 0, s)
    | some (.ok (w, rb)) => do
      let m := { s.party with ready := Function.update s.party.ready b (some rb) }
      let y : ℕ × Except EndQ StepQ × PartyQ (DutyQ B W) B ApprovalsQ ← m.begin run (some b) { duty := .online rb attempts message w }
      let (r, x, m) := y
      match x with
      | .error e => pure (.error e, r, { s with party := m })
      | .ok y => pure (.ok y, r, { s with party := PartyQ.prune { m with phases := Function.update m.phases r (some a) } })

/-- What the game shows of Signer::open_signing, and the state after it. A session starts only if the source is sound, the
handle names a ready batch of this Signer, the opening has three parts with the run identifier of the batch, and the
message is approved for its stored share. A first step that is no message to send is a panic. -/
def openOnline (h : ℕ × ℕ) (opening : Bytes) : Result (Shown × SignerQ B W) :=
  match s.party.sound with
  | (.error _, m) => pure (.started none none, { s with party := m })
  | (.ok (), m) =>
    let s := { s with party := m }
    match s.own h, (MoulinMajority.decodeParts opening).filter (·.length = 3) with
    | some b, some [sid, attempts, message] =>
      match s.party.ready b with
      | some rb =>
        if ops.sid rb = sid ∧ (s.messages (approval X (ops.keyShare rb) message)).isSome then do
          let y : Except EndQ StepQ × ℕ × SignerQ B W ← online X ops run s b sid attempts message
          let (x, r, s) := y
          match x with
          | .ok (.send m) => pure (.started (some (s.number, r)) (msgOf m), s)
          | .ok _ => .fail .panic
          | .error _ => pure (.started none none, s)
        else pure (.started none none, s)
      | none => pure (.started none none, s)
    | _, _ => pure (.started none none, s)

/-- What the game shows of a step: its message or its report. Each other outcome and each error shows as no message. -/
def stepShown : Except EndQ StepQ → Shown
  | .ok (.send m) | .ok (.last m) | .ok (.complaint m) | .ok (.reshared m) => .sent (msgOf m)
  | .ok (.report r) => .report r
  | _ => .sent none
/-- A report stands only if the disk of the host h confirms the write of its mark, and is else an error. -/
def marking (h : Host) : Except EndQ StepQ → Except EndQ StepQ
  | .ok (.report r) => if h.fault 2 then .ok (.report r) else .error .disk
  | y => y
/-- What the game shows of Signer::step on a reply, and the state after it. A handle of another Signer changes nothing. -/
def step (h : ℕ × ℕ) (common private' : Bytes) (roundNo : ℕ) : Result (Shown × SignerQ B W) :=
  match s.own h with
  | none => pure (.sent none, s)
  | some r => (fun y => (stepShown (marking y.2.host y.1), { s with party := y.2 })) <$> s.party.step run r (common, private', roundNo)
/-- What the game shows of Signer::disclose, and the state after it. An error shows as no message. -/
def showRun (h : ℕ × ℕ) : Result (Shown × SignerQ B W) :=
  match s.own h with
  | none => pure (.sent none, s)
  | some r => (fun y => (match y.1 with | .ok w => .sent (msgOf w) | .error _ => .sent none, { s with party := y.2 })) <$>
      s.party.showEnd run r
def endRun (h : ℕ × ℕ) : Shown × SignerQ B W :=
  match s.own h with
  | none => (.sent none, s)
  | some r => (.sent none, { s with party := s.party.dropSteps r })
end SignerQ
end Refine.MoulinMajorityFull
