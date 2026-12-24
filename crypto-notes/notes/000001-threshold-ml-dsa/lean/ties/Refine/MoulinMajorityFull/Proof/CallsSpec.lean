import Refine.MoulinMajorityFull.Proof.ClaimKeeps
import Refine.MoulinMajorityFull.Proof.ClaimStep
import Refine.MoulinMajorityFull.Proof.PartyRefTop
import Refine.MoulinMajorityFull.Proof.ValuesKey
import Rust.MoulinMajorityFull.Funs.SignerSession
import Rust.MoulinMajorityFullHash.Funs
open Common Refine.MoulinMajorityFull.Words Rust MoulinMajority.Approvals
open MoulinMajority moulin_majority_full.signer.party moulin_majority_full.signing
/-! # What each call of the translated Signer answers

The security theorems on this crate play a game in which an attacker drives the translated `Signer` of each honest party.
That game shows the attacker the bytes that a call gives out, and it forms the values that an operator names from the
values that they are tested against. It therefore does not bind three things: the tests on an operator's values, the
kind of a party's next step, and the error that a failing call names. The proofs of those theorems pass through a model
of the `Signer` on plain data. This module writes the full answer of each call on the model's state, and `Claims` says
that the translated calls give these answers, and that the model shows in the game what these answers show.

An approval's answer lists the tests in the order of the code. The first test that fails names the error, and the
`Signer` is then unchanged. If all tests pass, the answer holds the state after the call.

Limits.
- A run between two messages is the translated run in the model too, so the number of a test that fails inside a run is
  read from the code. The field `runs` ties the ends of runs to the game only as far as the game tells them apart: a
  report, a ready batch, a last message or none, a disclosure, the disk, the random source and any other failure. The
  game's complaint needs a false tag, but another failed test that the code named a false tag would pass.
- The answers of calls on runs hold where the model returns one. It returns none where the code would panic.
- `Title::of` and the fingerprints are not in this translation.
- Of the coordinator's calls, only the refusals in `Sets` are stated.
- The two calls on a mark are one answer of the model, which does not read the report. So the fields bind that `step` and
  `vouch` fail on this answer, and not which call they make or on which bytes.
- No field binds the names that a withdrawal lists or the count of `attempts_left`.
- Three errors cannot come under the premises, so nothing binds them: `BadCommittee` in `approve_resharing`, and
  `BadKeyFile` in `Reported::is` and where a certificate is tested on a report that was read before.
- No field speaks of chance or of an attacker. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Calls
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical
open moulin_majority_full.signer

/-- The state of a party's process on plain data. -/
abbrev State := SignerQ batch.Ready Signing

/-! ## The states that the claims cover -/

/-- The translated `Signer` p holds the plain state q, its committee passes `Committee::from_bytes`, and the host key, the
files on the disk and the maps of runs fit the code's vectors. -/
structure Stands (X : Rust.Ext) (p : Signer) (q : State) : Prop where
  holds : Rel.SignerIs X.toTables (Parts.DutyIs X) (@participant.host.ChainDone.runOn X) p q
  committee : committeeTakes X.toTables q.party.committee
  key : (Host.ek X.toTables q.party.host).length ≤ Usize.max
  disk : ∀ a b, q.party.host.files a = some b → b.length ≤ Usize.max
  waiting : p.participant.waiting.items.length < Usize.max
  signings : p.participant.signings.items.length < Usize.max

/-! ## Approvals -/
section
variable (X : Tables) (q : State)

/-- The three values of the key that the report x gives on the committee d: the committee's hash, the hash tr of the
public key and the title. -/
def keptFor (d : Bytes) (x : Approvals.Report) : List Bytes := [X.hashed "cohort" [d], trOf X x, Approvals.titleOf d]
/-- The word, the hash that operators compare, for a resharing of that key to the committee `new`. -/
def wordFor (d : Bytes) (x : Approvals.Report) (new : Bytes) : Bytes :=
  X.hashed "word" [Approvals.titleOf d, X.hashed "cohort" [d], X.hashed "cohort" [new], trOf X x]

/-- `approve_key_generation` on the committee's hash and the title that the operator names. -/
def approveKeyGeneration (committee title : Bytes) : Except error.Error (Unit × State) :=
  if ¬ (committee = List.ofFn q.committeeHash ∧ title = q.title) then .error .NotMeant
  else if ¬ q.party.host.lacks (fix 64 (committeeHash X q.party.committee)) then .error .KeyShareNameTaken
  else .ok ((), { q with party := { q.party with keyGens := q.party.keyGens + 1 }, keyGens := q.keyGens + 1 })

/-- `approve` on a key that holds the committee d, the report rep and the certificate c, on the three values that the
approver kept, and on the bytes m of a message. A message that starts as a certificate's does is refused. -/
def approve (d rep c : Bytes) (kept : List Bytes) (m : Bytes) : Except error.Error (Unit × State) :=
  if m.head? = some 255 then .error .KeyNotHeld else
  match certify X d rep c with
  | .error e => .error e
  | .ok x =>
    if ¬ Words.holds X q rep then .error .KeyNotHeld
    else if kept ≠ keptFor X d x then .error .NotMeant
    else .ok ((), Words.enter X q (fix 64 x.name) m none)

/-- `vouch` on the bytes of a report and the three values that the operator kept. It gives what the certificate signs,
if the disk says that the mark stands (fault 2). -/
def vouch (rep : Bytes) (kept : List Bytes) : Except error.Error (Bytes × State) :=
  match ownKeyShare X q rep with
  | none => .error .KeyNotHeld
  | some (share, own) =>
    if own ≠ rep then .error .KeyNotHeld
    else if kept ≠ keptFor X share.committee (share.report X) then .error .NotMeant
    else if ¬ q.party.host.fault 2 = true then .error .NoMark
    else .ok (X.holding rep, Words.enter X q (fix 64 share.called) (X.holding rep) (some (X.holding rep)))

/-- The tests that both approvals of a resharing make on the old committee's hash, the committees, the word and the
count of runs, with the error of the first that fails. mayReshare (Proof.PartyWords) asks for a higher order number, one
title and no host key in both committees. -/
def moveFails (d : Bytes) (x : Approvals.Report) (old new word : Bytes) (runs : ℕ) : Option error.Error :=
  if old ≠ X.hashed "cohort" [d] then some .NotMeant
  else if ¬ mayReshare d new then some .BadResharing
  else if word ≠ wordFor X d x new then some .WordDiffers
  else if runs = 0 then some .BadResharing
  else none

/-- `approve_resharing`, at a party of the old committee. -/
def approveResharing (d rep c old new word : Bytes) (runs : ℕ) : Except error.Error (Unit × State) :=
  match certify X d rep c with
  | .error e => .error e
  | .ok x =>
    if ¬ Words.holds X q rep then .error .KeyNotHeld else
    match moveFails X d x old new word runs with
    | some e => .error e
    | none => match q.party.approvals.reshare X (fix 64 x.name) new runs with
      | none => .error .BadCommittee
      | some a => .ok ((), { q with party := { q.party with approvals := a } })

/-- `approve_joining`, at a party of the new committee. -/
def approveJoining (d rep c old new word : Bytes) (runs : ℕ) : Except error.Error (Unit × State) :=
  match certify X d rep c with
  | .error e => .error e
  | .ok x =>
    match moveFails X d x old new word runs with
    | some e => .error e
    | none =>
      if ¬ q.party.host.lacks (fix 64 (committeeHash X new)) then .error .KeyShareNameTaken else
      match q.party.approvals.join X rep d new runs with
      | none => .error .OtherKeyFile
      | some a => .ok ((), { q with party := { q.party with approvals := a } })
end

/-- The result r of an approval on the `Signer` p is the answer: the same error with p unchanged, or the value read
through f with a `Signer` that holds the answer's state. -/
def Approved (X : Rust.Ext) {α β : Type} (f : α → β) (p : Signer) (r : core.result.Result α error.Error × Signer) :
    Except error.Error (β × State) → Prop
  | .error e => r = (.Err e, p)
  | .ok y => (∃ a, r.1 = .Ok a ∧ f a = y.1) ∧
      Rel.SignerIs X.toTables (Parts.DutyIs X) (@participant.host.ChainDone.runOn X) r.2 y.2
/-- What the game shows of an approval's answer. -/
def shownApproval {β : Type} (q : State) : Except error.Error (β × State) → Result (Shown × State)
  | .error _ => .ok (.word false, q)
  | .ok y => .ok (.word true, y.2)
/-- A key value of the code: its committee has the form that `Committee::from_bytes` tests, and the hash of its
certificate's first 48 bytes fills SampleInBall within the bytes that the model reads. Nothing else is assumed of it. -/
def KeyForm (X : Tables) (k : values.GroupKey) : Prop :=
  CommitteeFits (bytes k.reported.committee.val) ∧ Serves X (bytes k.certificate.val)

/-! ## Calls on runs -/

/-- The error that the end of a run names. A number that no test has names none. -/
def errorOf : EndQ → Option error.Error
  | .failed 1 => some (.TaskRefused .Other) | .failed 2 => some .OwnEntryChanged | .failed 3 => some .BadEncoding
  | .failed 4 => some .EchoFailed | .failed 7 => some .NotASquare | .failed 9 => some .BadKemInput
  | .failed 11 => some .KeyShareNameTaken | .failed 13 => some .SigningRefused | .failed 21 => some .CoinInconsistent
  | .failed 22 => some .CoinRefused | .failed 23 => some .RevealedValueFalse
  | .failed 26 => some .SharesModQInconsistent | .failed 27 => some .KeyRefused | .failed 28 => some .DealtMisfit
  | .failed 29 => some .OpenedMisfit | .failed 30 => some .RowsDiffer | .failed 31 => some .AuditFailed
  | .failed 32 => some .EndRefused | .failed 33 => some .StreamSpent | .failed _ => none
  | .shown => some .Disclosed | .few => some .TooFewCandidates | .disk => some .KeyShareNotStored
  | .source => some .SourceFailed | .badMessage => some .BadMessage | .noRun => some .NoSuchRun

/-- A party's next step on plain data. A handle is the number of the process and the number of the run. -/
inductive Kind
  | send (m : Bytes) | report (r : Bytes) | ready (batch : ℕ × ℕ) | last (m : Bytes) | missed | complaint (m : Bytes)
  | reshared (m : Bytes)
/-- A handle of the code as its two numbers. -/
def handle (h : party.Run) : ℕ × ℕ := (UScalar.val h.1, Rel.num h.2)
/-- A `Next` of the code on plain data. -/
def kind : party.Next → Kind
  | .Send m => .send (bytes m.val) | .Report r => .report (bytes r.val) | .Ready b => .ready (handle b)
  | .Last m => .last (bytes m.val) | .Missed => .missed | .Complaint m => .complaint (bytes m.val)
  | .Reshared m => .reshared (bytes m.val)
/-- The next step that follows from the outcome of the run with the handle h in the model. A party with no field in a
round sends the empty message. -/
def kindOf (h : ℕ × ℕ) : StepQ → Kind
  | .send m => .send m | .report r => .report r | .ready => .ready h | .last m => .last m | .rejected => .missed
  | .complaint m => .complaint m | .listen => .send [] | .reshared m => .reshared m

/-- The answer of a call on a run: a value or an error, and the state after the call. -/
abbrev Answer (β : Type) := Except (Option error.Error) β × State

section
variable (X : Tables) (ops : ReadyOps batch.Ready Signing) (run : RunQ (DutyQ batch.Ready Signing) batch.Ready)
  (rd : AdmitReads) (q : State)

/-- Why a task is refused, in the order of the code's tests. -/
def refusal (task : Bytes) (new : Bool) : error.Refusal :=
  match taskIn task with
  | none => .Form
  | some t =>
    if t.kind = 1 ∧ t.committee ≠ List.ofFn q.committeeHash then .OtherCommittee
    else if t.kind = 1 ∧ q.keyGens = 0 then .NotApproved
    else if new = false ∧ t.kind ≠ 1 ∧ q.party.host.lacks (digOf t.committee) then .NoKeyShare
    else if (ApprovalsQ.pairOf t).isSome ∧ q.party.approvals.runs t new = 0 then .NotApproved
    else .Other

/-- `start`, or `join` if `new` is set: the handle and the first message. -/
def start (task : Bytes) (new : Bool) : Result (Answer ((ℕ × ℕ) × Bytes)) :=
  match q.party.sound with
  | (.error e, m) => pure (.error (errorOf e), { q with party := m })
  | (.ok (), m) => do
    let y ← m.openRun run rd X task new
    let q : State := { q with party := y.2 }
    pure (match y.1 with
      | .ok (r, first) => .ok ((q.number, r), first)
      | .error e => .error (if e = .failed 1 then some (.TaskRefused (refusal q task new)) else errorOf e),
      (q.started task y.1).2)

/-- `open_signing` on the batch with the handle h: the handle and the first message of the signing session. -/
def openSigning (h : ℕ × ℕ) (opening : Bytes) : Result (Answer ((ℕ × ℕ) × Bytes)) :=
  match q.party.sound with
  | (.error e, m) => pure (.error (errorOf e), { q with party := m })
  | (.ok (), m) =>
    let q : State := { q with party := m }
    match q.own h, (decodeParts opening).filter (·.length = 3) with
    | some b, some [rid, attempts, message] =>
      match q.party.ready b with
      | some rb =>
        if ops.sid rb ≠ rid then pure (.error (some .NoSuchRun), q)
        else if ¬ (q.messages (SignerQ.approval X (ops.keyShare rb) message)).isSome then pure (.error (some .Unapproved), q)
        else do
          let y : Except EndQ StepQ × ℕ × State ← SignerQ.online X ops run q b rid attempts message
          match y.1 with
          | .ok (.send first) => pure (.ok ((y.2.2.number, y.2.1), first), y.2.2)
          | .ok _ => .fail .panic
          | .error e => pure (.error (errorOf e), y.2.2)
      | none => pure (.error (some .NoSuchRun), q)
    | _, _ => pure (.error (some .NoSuchRun), q)

/-- `step` on the run with the handle h and a reply. A report comes only if the disk confirms the write of its mark
(fault 2). -/
def step (h : ℕ × ℕ) (common own : Bytes) (round : ℕ) : Result (Answer Kind) :=
  match q.own h with
  | none => pure (.error (some .NoSuchRun), q)
  | some r => (fun y => (match y.1 with
      | .ok (.report rep) => if y.2.host.fault 2 then .ok (.report rep) else .error (some .MarkNotStored)
      | .ok s => .ok (kindOf h s)
      | .error e => .error (errorOf e),
      { q with party := y.2 })) <$> q.party.step run r (common, own, round)

/-- `disclose` on the run with the handle h. -/
def disclose (h : ℕ × ℕ) : Result (Answer Bytes) :=
  match q.own h with
  | none => pure (.error (some .NoSuchRun), q)
  | some r => (fun y => (match y.1 with | .ok w => .ok w | .error e => .error (errorOf e),
      { q with party := y.2 })) <$> q.party.showEnd run r
end

/-- The result r of a call on a run is the answer y: the value read through f or the same error, with a `Signer` that
holds the answer's state. -/
def Answered (X : Rust.Ext) {α β : Type} (f : α → β) (r : core.result.Result α error.Error × Signer) (y : Answer β) : Prop :=
  (match r.1 with | .Ok a => y.1 = .ok (f a) | .Err e => y.1 = .error (some e)) ∧
    Rel.SignerIs X.toTables (Parts.DutyIs X) (@participant.host.ChainDone.runOn X) r.2 y.2
/-- A handle and a first message on plain data. -/
def begun (x : party.Run × alloc.vec.Vec U8) : (ℕ × ℕ) × Bytes := (handle x.1, bytes x.2.val)
/-- What the game shows of the answers of calls on runs. -/
def shownBegun (y : Answer ((ℕ × ℕ) × Bytes)) : Shown × State :=
  (match y.1 with | .ok (h, m) => .started (some h) (msgOf m) | .error _ => .started none none, y.2)
def shownKind (y : Answer Kind) : Shown × State :=
  (match y.1 with
    | .ok (.send m) | .ok (.last m) | .ok (.complaint m) | .ok (.reshared m) => .sent (msgOf m)
    | .ok (.report r) => .report r
    | _ => .sent none, y.2)
def shownBytes (y : Answer Bytes) : Shown × State :=
  (match y.1 with | .ok m => .sent (msgOf m) | .error _ => .sent none, y.2)

/-! ## The claims -/

/-- The translated approvals give their answers, for all values that an operator can name. -/
structure Approvals (X : Rust.Ext) : Prop where
  /-- Both counts of approvals lie below the largest 64-bit number; past it the code panics. -/
  keyGeneration : ∀ p q, Stands X p q → q.party.keyGens < Words.top → q.keyGens < Words.top →
    ∀ (committee : Array U8 64#usize) (title : values.Title), Signer.approve_key_generation p committee title ⦃ r =>
      Approved X id p r (approveKeyGeneration X.toTables q (bytes committee.val) (bytes title.val)) ⦄
  message : ∀ p q, Stands X p q → ∀ (k : values.GroupKey) (kept : values.Kept) (m : values.Message), KeyForm X.toTables k →
    Signer.approve p k kept m ⦃ r => Approved X id p r (approve X.toTables q (bytes k.reported.committee.val)
      (bytes k.reported.report.val) (bytes k.certificate.val) (keptOf kept) (bytes m.val)) ⦄
  certificate : ∀ p q, Stands X p q → ∀ (rep : values.Report) (kept : values.Kept),
    Signer.vouch p rep kept ⦃ r => Approved X (fun h => bytes h.val) p r (vouch X.toTables q (bytes rep.val) (keptOf kept)) ⦄
  resharing : ∀ p q, Stands X p q → ∀ (k : values.GroupKey) (old word : Array U8 64#usize) (new : values.Committee)
    (runs : U64), KeyForm X.toTables k → CommitteeFits (bytes new.val) → Signer.approve_resharing p k old new word runs ⦃ r =>
      Approved X id p r (approveResharing X.toTables q (bytes k.reported.committee.val) (bytes k.reported.report.val)
        (bytes k.certificate.val) (bytes old.val) (bytes new.val) (bytes word.val) runs.val) ⦄
  joining : ∀ p q, Stands X p q → ∀ (k : values.GroupKey) (old word : Array U8 64#usize) (new : values.Committee)
    (runs : U64), KeyForm X.toTables k → CommitteeFits (bytes new.val) → Signer.approve_joining p k old new word runs ⦃ r =>
      Approved X id p r (approveJoining X.toTables q (bytes k.reported.committee.val) (bytes k.reported.report.val)
        (bytes k.certificate.val) (bytes old.val) (bytes new.val) (bytes word.val) runs.val) ⦄

/-- The translated calls on runs give their answers wherever the model returns one. -/
structure Runs (X : Rust.Ext) : Prop where
  start : ∀ p q, Stands X p q → ∀ (task : values.Task) y,
    start X.toTables (Parts.run X) ⟨Parts.carried X⟩ q (bytes task.val) false = .ok y →
      Signer.start p task ⦃ r => Answered X begun r y ⦄
  join : ∀ p q, Stands X p q → ∀ (task : values.Task) y,
    Calls.start X.toTables (Parts.run X) ⟨Parts.carried X⟩ q (bytes task.val) true = .ok y →
      Signer.join p task ⦃ r => Answered X begun r y ⦄
  openSigning : ∀ p q, Stands X p q → ∀ (b : Batch) (opening : values.Opening) y, opening.val.length < 2 ^ 61 →
    openSigning X.toTables (Parts.ops X) (Parts.run X) q (handle b) (bytes opening.val) = .ok y →
      Signer.open_signing p b opening ⦃ r => Answered X begun r y ⦄
  step : ∀ p q, Stands X p q → ∀ (h : party.Run) (reply : link.Reply) y,
    step (Parts.run X) q (handle h) (bytes reply.common.val.val) (bytes reply.private.val) reply.round.val = .ok y →
      Signer.step p h reply ⦃ r => Answered X kind r y ⦄
  disclose : ∀ p q, Stands X p q → ∀ (h : party.Run) y, disclose (Parts.run X) q (handle h) = .ok y →
    Signer.disclose p h ⦃ r => Answered X (fun m => bytes m.val) r y ⦄

/-- What an opening asks on the batch with the handle h: the stored share's name and the message. -/
def requested (ops : ReadyOps batch.Ready Signing) (q : State) (h : ℕ × ℕ) (opening : Bytes) : Option (Dig × Bytes) :=
  match q.own h, (decodeParts opening).filter (·.length = 3) with
  | some b, some [rid, _, message] =>
    (q.party.ready b).bind fun rb => if ops.sid rb = rid then some (ops.keyShare rb, message) else none
  | _, _ => none
/-- The calls that read the `Signer` and change nothing give these values. -/
structure Reads (X : Rust.Ext) : Prop where
  asked : ∀ p q, Stands X p q → ∀ (b : Batch) (opening : values.Opening), opening.val.length < 2 ^ 61 →
    Signer.asked p b opening ⦃ o =>
      o.map (fun x => (Rel.dig x.1, bytes x.2.val)) = requested (Parts.ops X) q (handle b) (bytes opening.val) ⦄
  keyGenerations : ∀ p q, Stands X p q → Signer.key_generations_left p ⦃ n => n.val = q.keyGens ⦄
  resharings : ∀ p q, Stands X p q → ∀ (k : values.GroupKey) (new : values.Committee),
    Signer.resharings_left p k new ⦃ r => r.val.map (·.val) =
      [runsAt q.party.approvals.old (Rel.dig k.reported.name, fix 64 (committeeHash X.toTables (bytes new.val))),
        runsAt q.party.approvals.new (Rel.dig k.reported.name, fix 64 (committeeHash X.toTables (bytes new.val)))] ⦄

/-- The public key that a user takes from the report of a key generation on the committee d. -/
def generatedKey (X : Tables) (d rep : Bytes) : Option Bytes :=
  (reportOn X d rep).bind fun x => if x.origin = [] then some (Words.pkOf X x).encode else none
/-- The public key that a user takes from the report of a resharing to the committee d: the report must name the trusted
report's stored share as its origin, and hold a key with the same hash. -/
def resharedKey (X : Tables) (d rep trusted : Bytes) : Option Bytes :=
  (reportIn trusted).bind fun y => (reportOn X d rep).bind fun x =>
    if x.origin ≠ [] ∧ x.origin = y.name ∧ X.keyHash x.rho x.t = X.keyHash y.rho y.t then some (Words.pkOf X x).encode else none

/-- The calls on public values give these values and name these errors. -/
structure Values (X : Rust.Ext) : Prop where
  ends : ∀ e : End, error.Error.Insts.CoreConvertFromEnd.from e ⦃ r => errorOf (Parts.endQ e) = some r ⦄
  message : ∀ c m : Slice U8, m.val.length + 257 ≤ Usize.max → values.Message.new c m ⦃ r =>
    okAs (bytes ·.val) r = if 255 < c.val.length then .error .ContextTooLong else .ok (formatted (bytes c.val) (bytes m.val)) ⦄
  committee : ∀ b : Slice U8, values.Committee.from_bytes b ⦃ r => okAs (·.val) r =
    if committeeTakes X.toTables (bytes b.val) then .ok b.val
    else .error (if CommitteeFits (bytes b.val) then .BadKemInput else .BadCommittee) ⦄
  bears : ∀ (d : values.Committee) (title : values.Title), CommitteeFits (bytes d.val) →
    values.Committee.bears d title ⦃ r => r = passes (bytes title.val = Approvals.titleOf (bytes d.val)) .NotMeant ⦄
  mayReshare : ∀ d new : values.Committee, CommitteeFits (bytes d.val) → CommitteeFits (bytes new.val) →
    values.Committee.may_reshare_to d new ⦃ r => r = passes (Words.mayReshare (bytes d.val) (bytes new.val)) .BadResharing ⦄
  kept : ∀ (v : values.Reported) d rep x, ReportedIs X.toTables v d rep x → CommitteeFits d → ∀ kept : values.Kept,
    v.is kept ⦃ r => r = passes (keptOf kept = keptFor X.toTables d x) .NotMeant ⦄
  stored : ∀ b : Slice U8, b.val.length < 2 ^ 61 → (∀ z ∈ fileParts (bytes b.val), Serves X.toTables z.2.2) →
    values.GroupKey.from_stored b ⦃ r =>
      ResultIs (fun k z => GroupKeyIs X.toTables k z.1 z.2.1 z.2.2.1 z.2.2.2) r (storedKey X.toTables (bytes b.val)) ⦄
  generated : ∀ rep d : Slice U8, CommitteeFits (bytes d.val) →
    key_share.public_key rep d ⦃ o => o.map (bytes ·.val) = generatedKey X.toTables (bytes d.val) (bytes rep.val) ⦄
  reshared : ∀ rep d trusted : Slice U8, CommitteeFits (bytes d.val) → key_share.reshared_key rep d trusted ⦃ o =>
    o.map (bytes ·.val) = resharedKey X.toTables (bytes d.val) (bytes rep.val) (bytes trusted.val) ⦄

/-- Reports with their senders, on plain data. A user takes a key from such reports. The caller answers for the index of
each sender, and no call tests it. -/
def plainReports (l : List (U8 × values.Report)) : List (ℕ × Bytes) := l.map fun y => (y.1.val, bytes y.2.val)
/-- The number of distinct parties of the committee d that sent the report rep. -/
def senders (d : Bytes) (reports : List (ℕ × Bytes)) (rep : Bytes) : ℕ :=
  ((Finset.Icc 1 (committeeSize d)).filter fun i => (i, rep) ∈ reports).card
/-- The first report of the list that T distinct parties of the committee d sent and that reads on d. -/
def agreed (X : Tables) (d : Bytes) (reports : List (ℕ × Bytes)) : Option (Bytes × Approvals.Report) :=
  reports.findSome? fun y => if committeeThreshold d ≤ senders d reports y.2 then (reportOn X d y.2).map (y.2, ·) else none
/-- `GroupKey::trust`: the title, the count of reports, a report of a key generation, and the certificate c. -/
def trust (X : Tables) (d : Bytes) (reports : List (ℕ × Bytes)) (c title : Bytes) : Except error.Error (Bytes × Approvals.Report) :=
  if title ≠ Approvals.titleOf d then .error .NotMeant else
  match agreed X d reports with
  | none => .error .ReportsDisagree
  | some (rep, _) => if generatedKey X d rep = none then .error .ReportsDisagree else (rep, ·) <$> certify X d rep c
/-- `GroupKey::reshared`: both titles, the count of reports, a report that names the trusted report's stored share and
key, and the certificate c. The trusted key holds the committee `old` and the report `trusted`. -/
def trustReshared (X : Tables) (d : Bytes) (reports : List (ℕ × Bytes)) (c old trusted title : Bytes) :
    Except error.Error (Bytes × Approvals.Report) :=
  if title ≠ Approvals.titleOf d ∨ title ≠ Approvals.titleOf old then .error .NotMeant else
  match agreed X d reports with
  | none => .error .ReportsDisagree
  | some (rep, _) => if resharedKey X d rep trusted = none then .error .ReportsDisagree else (rep, ·) <$> certify X d rep c

/-- The calls on which a user's trust in a key rests give these answers on each committee that has the form that `Committee::from_bytes` tests. -/
structure Trust (X : Rust.Ext) : Prop where
  agreed : ∀ (d : values.Committee) (reports : Slice (U8 × values.Report)), CommitteeFits (bytes d.val) →
    values.Reported.agreed d reports ⦃ r => ResultIs (fun v z => ReportedIs X.toTables v (bytes d.val) z.1 z.2) r
      (match agreed X.toTables (bytes d.val) (plainReports reports.val) with
        | some z => .ok z | none => .error .ReportsDisagree) ⦄
  trust : ∀ (d : values.Committee) (reports : Slice (U8 × values.Report)) (c : values.Signature) (title : values.Title),
    CommitteeFits (bytes d.val) → Serves X.toTables (bytes c.val) → values.GroupKey.trust d reports c title ⦃ r =>
      ResultIs (fun k z => GroupKeyIs X.toTables k (bytes d.val) z.1 z.2 (bytes c.val)) r
        (trust X.toTables (bytes d.val) (plainReports reports.val) (bytes c.val) (bytes title.val)) ⦄
  reshared : ∀ (d : values.Committee) (reports : Slice (U8 × values.Report)) (c : values.Signature)
    (trusted : values.GroupKey) (title : values.Title), CommitteeFits (bytes d.val) → CommitteeFits (bytes trusted.reported.committee.val) →
    Serves X.toTables (bytes c.val) → values.GroupKey.reshared d reports c trusted title ⦃ r =>
      ResultIs (fun k z => GroupKeyIs X.toTables k (bytes d.val) z.1 z.2 (bytes c.val)) r
        (trustReshared X.toTables (bytes d.val) (plainReports reports.val) (bytes c.val) (bytes trusted.reported.committee.val)
          (bytes trusted.reported.report.val) (bytes title.val)) ⦄

/-- T or more parties of the committee d, in rising order. -/
def Enough (d : Bytes) (parties : List U8) : Prop :=
  committeeThreshold d ≤ parties.length ∧ (∀ i ∈ parties, 1 ≤ i.val ∧ i.val ≤ committeeSize d) ∧ (parties.map (·.val)).Pairwise (· < ·)
/-- The coordinator's calls that open a batch or a resharing refuse a set that is short, out of order or not of the
committee, and a resharing between committees that do not fit. Their other refusals are not stated here. That a batch
opens on a good set is a claim on the coordinator, and no claim says that a resharing opens. -/
structure Sets (X : Rust.Ext) : Prop where
  enough : ∀ (d : values.Committee) (parties : Slice U8), CommitteeFits (bytes d.val) →
    session.enough d parties ⦃ b => b = true ↔ Enough (bytes d.val) parties.val ⦄
  batch : ∀ (k : values.Reported) (parties : Slice U8) attempts fresh, CommitteeFits (bytes k.committee.val) →
    ¬ Enough (bytes k.committee.val) parties.val →
      session.SessionReadyBatch.batch_on k parties attempts fresh = ok (.Err .BadBatch)
  packed : ∀ (k : values.Reported) (parties : Slice U8) attempts part fresh, CommitteeFits (bytes k.committee.val) →
    ¬ Enough (bytes k.committee.val) parties.val →
      session.SessionReadyBatch.packed_on k parties attempts part fresh = ok (.Err .BadBatch)
  resharing : ∀ (k : values.Reported) (parties : Slice U8) (new : values.Committee), CommitteeFits (bytes k.committee.val) →
    CommitteeFits (bytes new.val) → ¬ (Enough (bytes k.committee.val) parties.val ∧ mayReshare (bytes k.committee.val) (bytes new.val)) →
      session.SessionArrayU864.resharing k parties new = ok (.Err .BadResharing)

/-- The end that each kind of run gives when it succeeds. -/
def EndsAs : participant.runs.Duty → participant.runs.Done → Prop
  | .Key .., .Key _ | .Join .., .Key _ | .Reshare .., .Reshared _ | .Batch .., .Batch _ | .Batch .., .Helped _
  | .Signing .., .Signing _ => True
  | _, _ => False
/-- What a process starts with, two facts on parts that the model reads from the code, and the count of draws. -/
structure Beneath (X : Rust.Ext) : Prop where
  /-- A new `Signer` keeps the hash and the title of its committee, against which it tests an operator's values. -/
  fresh : ∀ (m : participant.Participant) (n : U64) (d : values.Committee), CommitteeFits (bytes d.val) → Signer.on m n d ⦃ s =>
    s.participant = m ∧ s.number = n ∧ bytes s.committee.val = X.hashed "cohort" [bytes d.val] ∧
      bytes s.title.val = Approvals.titleOf (bytes d.val) ∧ s.key_generations.val = 0 ∧ s.messages.items = [] ⦄
  ends : ∀ l duty done l', participant.runs.run l duty = ok (.Ok done, l') → EndsAs duty done
  /-- A batch that refuses the attempts of an opening names the test on fresh attempts, whose error is `SigningRefused`,
  and keeps its attempts. -/
  attempts : ∀ (a : Attempts) approved listed message e a',
    Attempts.take a approved listed message = ok (.Err e, a') → e = .Failed .FreshAttempts ∧ a' = a
  /-- For a draw from the random source, the code moves the count up to the draw's purpose and then past it as the model of
  the host does. -/
  counts : ∀ (h : Host) (unused purpose : U64), h.calls = unused.val → moulin_majority_full_hash.hash.counts unused purpose ⦃ r =>
    r.1.val = (h.aim purpose.val).calls ∧ r.2.val = (h.aim purpose.val).fresh.2.calls ⦄

/-- The model shows in the game what the answers show, where the operator names the values of the key file. -/
structure Model (X : Tables) (ops : ReadyOps batch.Ready Signing) (run : RunQ (DutyQ batch.Ready Signing) batch.Ready)
    (rd : AdmitReads) (q : State) : Prop where
  keyGeneration : q.party.keyGens < Words.top → q.keyGens < Words.top →
    Words.approveKey X q = shownApproval q (approveKeyGeneration X q (List.ofFn q.committeeHash) q.title)
  message : ∀ file d rep x c context m, storedKey X file = .ok (d, rep, x, c) → context.length ≤ 255 →
    Words.approve X q file context m = shownApproval q (approve X q d rep c (keptFor X d x) (formatted context m))
  certificate : ∀ rep kept, (∀ z ∈ ownKeyShare X q rep, kept = keptFor X z.1.committee (z.1.report X)) →
    Words.vouch X q rep = shownApproval q (vouch X q rep kept)
  resharing : ∀ file d rep x c new runs, storedKey X file = .ok (d, rep, x, c) → committeeTakes X new → runs ≤ Words.top →
    Words.resharing X q file new runs =
      shownApproval q (approveResharing X q d rep c (X.hashed "cohort" [d]) new (wordFor X d x new) runs)
  joining : ∀ file d rep x c new runs, storedKey X file = .ok (d, rep, x, c) → committeeTakes X new → runs ≤ Words.top →
    Words.joining X q file new runs =
      shownApproval q (approveJoining X q d rep c (X.hashed "cohort" [d]) new (wordFor X d x new) runs)
  start : ∀ task new, q.startOn run rd X task new = shownBegun <$> start X run rd q task new
  openSigning : ∀ h opening, q.openOnline X ops run h opening = shownBegun <$> openSigning X ops run q h opening
  step : ∀ h common own round, q.step run h common own round = shownKind <$> step run q h common own round
  disclose : ∀ h, q.showRun run h = shownBytes <$> disclose run q h

/-- The claims on the calls of the translated `Signer`, on a machine of 64-bit words. -/
structure Claims : Prop where
  approvals : ∀ X, Approvals X
  calls : System.Platform.numBits = 64 → ∀ X, Runs X
  reads : ∀ X, Reads X
  values : ∀ X, Values X
  trust : ∀ X, Trust X
  sets : ∀ X, Sets X
  beneath : ∀ X, Beneath X
  model : ∀ X ops run rd q, Model X ops run rd q
  /-- The states of the game are covered. Take a translated `Signer` and a state of the model that the proof of the security
  theorems ties, after fewer than 2^39 calls, at tables whose host keys fit a vector, and a call whose numbers, strings and
  files have the sizes that the game allows. The states at which this call runs then meet `Stands`. The two bounds on counts
  in `Approvals.keyGeneration` do not follow from this. -/
  covered : System.Platform.numBits = 64 → ∀ E : Tables → Rust.Ext, (∀ g, (E g).toTables = g) →
    ∀ g p q (x : Public) (box : Box), RefTop.partyGood g → partyR E g p q → q.calls < 2 ^ 39 → x.Sized box →
      Stands (E g) { p with participant := { p.participant with host := (Host.enter p.participant.host box : Host) } }
        { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 }
  /-- The runs that the model reads from the code end as the game's runs end, if the reductions of lazy integers meet their
  laws and the hash tables hold no point at which a run stops. -/
  runs : System.Platform.numBits = 64 → ∀ E : Tables → Rust.Ext, (∀ g, (E g).toTables = g) →
    (∀ g, ring.HeldLaws (E g)) → (qParts E).Sound
end Refine.MoulinMajorityFull.Calls
