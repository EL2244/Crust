import Refine.MoulinMajorityFull.Proof.ClaimGame
import Refine.MoulinMajorityFull.Proof.CodeMath
import Refine.MoulinMajorityFull.Proof.PartyState
/-! # A model of start and join on plain data

Signer::start and Signer::join run Participant::open. It reads the task, admits it (Test::TaskForm), spends an
approval if its kind needs one, and builds the run, whose first step must send. Signer::started then leaves a refused
task with no change, spends the Signer's own count for a key generation, and gives the handle. This module writes
these steps on the state of Proof.PartyState, in the code's order. The model is a step of the proof, and
Proof.PartyRefines shows that the translated code follows it.

It departs from the code's text in these points.
- Task::read and KeyShare::read are taskIn and savedIn of Proof.KeyShareForm.
- batch::carried is a parameter (AdmitReads.carried).
- A committee is its bytes, and a batch has 4 to 32 attempts in fours.
- An approval to join holds the key as ρ and the packed t, and keyOf reads it back.
- An empty message shows as none.
- A packed task has an arm of its own (admitPacked), with the needs of a batch and the test of its shape. -/
open Common MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof
open Aeneas.Std (Result)

/-- The bytes decode, and their second part names the kind 4, a packed batch. -/
def packedTask (task : Bytes) : Bool := match MoulinMajority.decodeParts task with
  | some p => decide (p.getD 1 [] = [4])
  | none => false
/-- The first 64 bytes as a digest, with zeros where the bytes end sooner. -/
def digOf (b : Bytes) : Dig := fun i => b.getD i 0
/-- batch_attempts: the number of attempts is a multiple of 4 from 4 to 32. -/
def batchAttempts (k : ℕ) : Bool := k % 4 = 0 ∧ 4 ≤ k ∧ k ≤ 32

/-- Committee::holds: each listed number is a party of the committee d, from 1 to its size. -/
def committeeHolds (d : Bytes) (listed : List ℕ) : Bool := listed.all fun s => 1 ≤ s ∧ s ≤ committeeSize d
/-- Reads ρ and t back from the bytes of a key, as a stored share writes them, if such values exist. -/
def keyOf (k : Bytes) : Option (Shared.Gauss.Key × Vec 6 Fq) :=
  if h : ∃ x : Shared.Gauss.Key × Vec 6 Fq, List.ofFn x.1 ++ packT x.2 = k then some (choose h) else none
/-- approval::in_order: the new committee has the higher order number and the same title, the task asks for no attempts,
and it names the hash of the key. -/
def inOrder (X : Tables) (t : Asked) (old new : Bytes) (key : Shared.Gauss.Key × Vec 6 Fq) : Bool :=
  orderNo (labelOf old) < orderNo (labelOf new) ∧ titleOf old = titleOf new ∧ t.attempts = 0 ∧
    t.key = some (X.keyHash key.1 key.2)

namespace ApprovalsQ
variable (a : ApprovalsQ) (t : Asked)
/-- The name of the stored share and the hash of the new committee, if the task names both. Approvals of resharing are
kept under this pair. -/
def pairOf : Option (Dig × Dig) := match t.keyShare, t.new with
  | some r, some n => some (digOf r, digOf n)
  | _, _ => none
/-- Approvals::reshared_to: the bytes of the new committee that an old party has approved for the task's pair. -/
def resharedTo : Option Bytes := (pairOf t).bind fun p => (a.old p).map (·.1)
/-- Approvals::joined: what a new party holds for the task's pair. -/
def joined : Option JoinQ := (pairOf t).bind fun p => (a.new p).map (·.1)
/-- Approvals::runs: the runs left for the task's pair, at a new party if new is set and else at an old one, and 0 with no
approval. -/
def runs (new : Bool) : ℕ := match pairOf t with
  | some p => if new then (a.new p).elim 0 (·.2) else (a.old p).elim 0 (·.2)
  | none => 0
/-- Approvals::spend: one run less for the task's pair, at a new party if new is set and else at an old one. -/
def spend (new : Bool) : ApprovalsQ := match pairOf t with
  | some p => if new then { a with new := Function.update a.new p ((a.new p).map fun e => (e.1, e.2 - 1)) }
    else { a with old := Function.update a.old p ((a.old p).map fun e => (e.1, e.2 - 1)) }
  | none => a
end ApprovalsQ

/-- What admission reads through a parameter: carried stands for batch::carried, the cap on the size of a batch's dealing,
on a task and the bytes of its committee. -/
structure AdmitReads where (carried : Asked → Bytes → Bool)
/-- What a run needs beside its task (Need of participant.rs): the process's committee in a key generation, the stored
share with its bytes in a batch, these and the new committee at an old party of a resharing, or what a new party
holds. -/
inductive NeedQ | key (committee : Bytes) | batch (r : Saved) (b : Bytes) | reshare (r : Saved) (b : Bytes) (new : Bytes)
  | join (j : JoinQ)

namespace PartyQ
variable {D B J : Type} (X : Tables) (q : PartyQ D B J)
/-- Participant::party: the first party of the committee d that has the host's key. -/
def partyIn (d : Bytes) : Option ℕ := partyOf d (q.host.ek X)
/-- Participant::key_share: the stored share and its bytes under the hash of the committee, if the file reads under this
name. It gives none if the host's key stands at another party of that committee than the share's. -/
def keyShareOf (committee named : Bytes) : Option (Saved × Bytes) :=
  match q.host.files (digOf committee) with
  | none => none
  | some b => match savedIn X named b with
    | none => none
    | some r => match q.partyIn X r.committee with
      | some s => if s = r.party then some (r, b) else none
      | none => some (r, b)
end PartyQ
variable {D B : Type}

/-- The first step of Participant::admit, for a task that is not packed: what the kind of the task needs, if the process
holds it. A new party has a need only in a resharing. -/
def PartyQ.needOf (X : Tables) (q : PartyQ D B ApprovalsQ) (t : Asked) (new : Bool) : Option NeedQ :=
  match t.kind.val, new with
  | 1, false => some (NeedQ.key q.committee)
  | 2, false => (t.keyShare.bind (q.keyShareOf X t.committee)).map fun x => NeedQ.batch x.1 x.2
  | 3, false => (t.keyShare.bind (q.keyShareOf X t.committee)).bind fun x =>
    (q.approvals.resharedTo t).map fun nr => NeedQ.reshare x.1 x.2 nr
  | 3, true => (q.approvals.joined t).map NeedQ.join
  | _, _ => none
/-- The second step: the committee of the listed parties, the number of this party, and the tests of the kind. A key
generation lists all parties, asks for no attempts and finds the disk free. A batch names the key. An old party has
its key at its own place, a new party finds the disk free, and both test inOrder. -/
def PartyQ.partyFits (X : Tables) (q : PartyQ D B ApprovalsQ) (t : Asked) : NeedQ → Option (Bytes × ℕ × Bool)
  | .key d => (q.partyIn X d).map fun s => (d, s, decide (t.parties.length = committeeSize d ∧ t.attempts = 0) &&
      q.host.lacks (digOf (X.hashed "cohort" [d])))
  | .batch r _ => some (r.committee, r.party, decide (t.key = some (X.keyHash r.rho r.t)))
  | .reshare r _ nr => some (r.committee, r.party, decide (q.partyIn X r.committee = some r.party) && inOrder X t r.committee nr (r.rho, r.t))
  | .join j => (q.partyIn X j.new).map fun s => (j.old, s, (keyOf j.key).elim false (inOrder X t j.old j.new) &&
      q.host.lacks (digOf (X.hashed "cohort" [j.new])))
/-- The place of the party in the run: after the listed parties for a new party, and else its place among them. -/
def placeIn (t : Asked) (new : Bool) (party : ℕ) : Option ℕ :=
  if new then some (t.parties.length + party - 1) else t.parties.findIdx? (· = party)
/-- The tests without which admission gives nothing: the listed parties belong to the committee, a plain batch has a valid
number of attempts, and more than 2 f parties are listed. -/
def framed (t : Asked) (committee : Bytes) : Bool :=
  committeeHolds committee t.parties && (decide (t.kind ≠ 2) || batchAttempts t.attempts.val) &&
    decide (2 * ((committeeThreshold committee - 1) / 2) < t.parties.length)
/-- The rest of Test::TaskForm: the tests of the kind, the cap on the dealing of a plain batch, at least t parties, the
hash of the committee, and an approval left for a key generation or a resharing. -/
def PartyQ.passes (rd : AdmitReads) (X : Tables) (q : PartyQ D B ApprovalsQ) (t : Asked) (new : Bool) (committee : Bytes)
    (fits : Bool) : Bool :=
  (fits && (decide (t.kind ≠ 2) || rd.carried t committee) && decide (committeeThreshold committee ≤ t.parties.length) &&
    decide (t.committee = X.hashed "cohort" [committee])) &&
  (if t.kind = 1 then decide (0 < q.keyGens) else if t.kind = 2 then true else decide (0 < q.approvals.runs t new))
/-- Participant::admit on a task that is not packed: the place and the need, if the task names them, and whether the rest
of Test::TaskForm holds. -/
def PartyQ.admit (rd : AdmitReads) (X : Tables) (q : PartyQ D B ApprovalsQ) (t : Asked) (new : Bool) :
    Option (ℕ × NeedQ × Bool) :=
  (q.needOf X t new).bind fun need => (q.partyFits X t need).bind fun x => (placeIn t new x.2.1).bind
    fun place => if framed t x.1 then some (place, need, q.passes rd X t new x.1 x.2.2) else none

/-- packed::shape::packs: for m parties, k slots and w signers, k is at least 2, 2 (f + k - 1) + 1 is at most m, and w
lies from the threshold tt to m. -/
def packsQ (m f tt k w : ℕ) : Bool := decide (2 ≤ k ∧ 2 * (f + k - 1) + 1 ≤ m ∧ tt ≤ w ∧ w ≤ m)
/-- framed for a packed task, with the test of its shape (packsQ). -/
def framedPacked (t : Asked) (committee : Bytes) : Bool :=
  committeeHolds committee t.parties &&
    (batchAttempts t.attempts.val &&
      t.pack.elim false fun x => packsQ t.parties.length ((committeeThreshold committee - 1) / 2) (committeeThreshold committee) x.1.val x.2.val) &&
    decide (2 * ((committeeThreshold committee - 1) / 2) < t.parties.length)

/-- Participant::admit on a packed task. It reads the stored share as a plain batch does, tests framedPacked, needs no
approval, and admits no new party. -/
def PartyQ.admitPacked (rd : AdmitReads) (X : Tables) (q : PartyQ D B ApprovalsQ) (t : Asked) (new : Bool) :
    Option (ℕ × NeedQ × Bool) :=
  if new then none else
  ((t.keyShare.bind (q.keyShareOf X t.committee)).map fun x => NeedQ.batch x.1 x.2).bind fun need =>
    (q.partyFits X t need).bind fun x => (placeIn t false x.2.1).bind fun place =>
      if framedPacked t x.1 then
        some (place, need, x.2.2 && rd.carried t x.1 && decide (committeeThreshold x.1 ≤ t.parties.length) &&
          decide (t.committee = X.hashed "cohort" [x.1]))
      else none

/-- Participant::spend: one approved run less for a key generation or a resharing. A batch spends none. -/
def PartyQ.spend (q : PartyQ D B ApprovalsQ) (t : Asked) (new : Bool) : PartyQ D B ApprovalsQ :=
  if t.kind = 1 then { q with keyGens := q.keyGens - 1 } else if t.kind = 3 then { q with approvals := q.approvals.spend t new }
  else q

/-- Participant::build: the duty of a run from the bytes of its task, the place and the need. -/
def dutyOf {W : Type} (task : Bytes) (place : ℕ) : NeedQ → DutyQ B W
  | .key d => .key task place d
  | .batch r b => .batch task place (digOf r.called) b
  | .reshare r b nr => .reshare task place (digOf r.called) b nr
  | .join j => .join task place j

/-- Participant::open, for a start or, with new set, a join. After a failed source it gives that error. A task that does
not read or is not admitted in full fails Test::TaskForm with no change. Else it spends the approval, starts the run,
and gives its number and first message or the error of the first step. It panics if that step gives no message. -/
def PartyQ.openRun {W : Type} (run : RunQ (DutyQ B W) B) (rd : AdmitReads) (X : Tables) (q : PartyQ (DutyQ B W) B ApprovalsQ)
    (task : Bytes) (new : Bool) : Result (Except EndQ (ℕ × Bytes) × PartyQ (DutyQ B W) B ApprovalsQ) :=
  match q.sound with
  | (.error e, q) => pure (.error e, q)
  | (.ok (), q) =>
    let admitted := (taskIn task).bind fun t =>
      (if packedTask task then q.admitPacked rd X t new else q.admit rd X t new).map fun a => (t, a)
    match admitted with
    | some (t, place, need, true) => do
      let q := q.spend t new
      let (r, x, q) ← q.begin run none { duty := dutyOf task place need }
      match x with
      | .ok (.send m) => pure (.ok (r, m), q)
      | .ok _ => .fail .panic
      | .error e => pure (.error e, q)
    | _ => pure (.error (.failed 1), q)

/-- An empty message shows as none. -/
def emptyNone (m : Bytes) : Option Bytes := if m = [] then none else some m

/-- Signer::started: a task that failed Test::TaskForm changes nothing more. Each other result of a key generation spends
one of the Signer's own approvals. A start that passed shows its handle and first message. -/
def SignerQ.started {W : Type} (s : SignerQ B W) (task : Bytes) (x : Except EndQ (ℕ × Bytes)) : Shown × SignerQ B W :=
  match x with
  | .error (.failed 1) => (.started none none, s)
  | x =>
    let keying := (taskIn task).elim false fun t => decide (t.kind = 1)
    let s := if keying then { s with keyGens := s.keyGens - 1 } else s
    match x with
    | .ok (r, msg) => (.started (some (s.number, r)) (emptyNone msg), s)
    | .error _ => (.started none none, s)

/-- Signer::start, or Signer::join with new set, with what the game shows of it. -/
def SignerQ.startOn {W : Type} (run : RunQ (DutyQ B W) B) (rd : AdmitReads) (X : Tables) (s : SignerQ B W) (task : Bytes)
    (new : Bool) : Result (Shown × SignerQ B W) :=
  match s.party.sound with
  | (.error _, m) => pure (.started none none, { s with party := m })
  | (.ok (), m) => do
    let y ← m.openRun run rd X task new
    pure (({ s with party := y.2 } : SignerQ B W).started task y.1)
end Refine.MoulinMajorityFull
