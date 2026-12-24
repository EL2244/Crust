import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.LinkKeys
import Refine.MoulinMajorityFull.Proof.PartyQ
import Refine.MoulinMajorityFull.Proof.PartyRel
import Refine.MoulinMajorityFull.Proof.PartySoundReady
import Rust.MoulinMajorityFull.Models.ChainNew
/-! # What the model of a party's calls reads from the translated code

The model of Signer on plain data does not model the runs themselves. It reads from the translation the run of a duty,
what a signing session takes from a ready batch, and batch::carried, at the class of outside functions of each table.
A duty on plain data may name several translated duties, of which the run takes one, and the proof below
Proof.PartyRefines shows that the choice does not matter. -/
open Common Rust
open MoulinMajority moulin_majority_full.key_share moulin_majority_full.participant moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical
namespace Parts

/-- The number under which the model knows each Test of the crate. Different tests have different numbers. -/
def testNo : Test → ℕ
  | .TaskForm => 1 | .OwnEntry => 2 | .Encoding => 3 | .EchoTag => 4 | .SquareOrBit => 7 | .KemInput => 9 | .FreeName => 11 | .FreshAttempts => 13 | .CoinDegree => 21
  | .CoinRange => 22 | .Products => 23 | .SharesModQ => 26 | .KeySize => 27 | .DealtDegree => 28 | .OpenedDegree => 29 | .ResharedRows => 30 | .AuditedRounding => 31
  | .EndAllowed => 32 | .StreamLeft => 33
/-- An End of the code on plain data, with a failed test as its number. -/
def endQ : End → EndQ
  | .Failed t => .failed (testNo t) | .FewCandidates => .few | .Disk => .disk | .Source => .source
  | .BadMessage => .badMessage | .NoRun => .noRun | .Disclosed => .shown
/-- What a run of the code ends with, on plain data: a report, a ready batch, the last message of a signing session if
there is one, or the last message of an old party or of a helper. -/
def doneQ : runs.Done → DoneQ batch.Ready
  | .Key v => .key (bytes v.val) | .Batch r => .batch r | .Signing o => .online (o.map fun v => bytes v.val)
  | .Reshared v => .reshared (bytes v.val) | .Helped v => .helped (bytes v.val)
/-- A translated run on a line, with its result or its End read on plain data. -/
def mapRun (c : Rel.Code) (l : Line) : Result (core.result.Result (DoneQ batch.Ready) EndQ × Line) :=
  (fun y => (match y.1 with | .Ok d => .Ok (doneQ d) | .Err e => .Err (endQ e), y.2)) <$> c l

/-- The value that a call gives, if it returns. -/
def value {α : Type} (r : Result α) : Option α := returned r
/-- The slice s holds the bytes b. -/
def SliceOf (s : Slice U8) (b : Bytes) : Prop := bytes s.val = b

/-- Task::read gives t on the bytes b. -/
def TaskIs (b : Bytes) (t : task.Task) : Prop := ∃ s, SliceOf s b ∧ task.Task.read s = ok (some t)
/-- KeyShare::read gives r on the bytes b under the name nm. -/
def KeyShareOf (X : Rust.Ext) (nm : Dig) (b : Bytes) (r : KeyShare) : Prop :=
  ∃ s, SliceOf s b ∧ (haveI := X; KeyShare.read (arr 64#usize nm) s) = ok (some r)
/-- A duty on plain data names a translated duty of the same kind. The task and the stored share are what the code reads
from their bytes, the place and the committees are equal, and a join holds the same approval. A signing session has
the same attempts, and the base that link::Base::signing forms from its batch, list of attempts and message. -/
def DutyIs (X : Rust.Ext) : DutyQ batch.Ready Signing → runs.Duty → Prop
  | .key b p r, .Key t p' r' => TaskIs b t ∧ p'.val = p ∧ bytes r'.val = r
  | .batch b p nm x, .Batch t p' r => TaskIs b t ∧ p'.val = p ∧ KeyShareOf X nm x r
  | .reshare b p nm x n, .Reshare t p' r n' => TaskIs b t ∧ p'.val = p ∧ KeyShareOf X nm x r ∧ bytes n'.val = n
  | .join b p j, .Join t p' j' => TaskIs b t ∧ p'.val = p ∧ JoinIs X.toTables j' j
  | .online rb tr m w, .Signing base w' => ∃ ts ms : Slice U8, bytes ts.val = tr ∧ bytes ms.val = m ∧
      (haveI := X; link.Base.signing rb.base ts ms) = ok base ∧ w' = w
  | _, _ => False

/-- The translated run of some duty that d names, read on plain data. It fails if d names none. -/
def run (X : Rust.Ext) (d : DutyQ batch.Ready Signing) (l : Line) : Result (core.result.Result (DoneQ batch.Ready) EndQ × Line) :=
  if h : ∃ d', DutyIs X d d' then mapRun (@host.ChainDone.runOn X h.choose) l else .fail .panic

/-- What a signing session reads from a ready batch: its run identifier, the name of its stored share, the number of
attempts left, and Attempts::take. The number is 0 if Attempts::left does not return, and take gives none if
Attempts::take does not return. -/
def ops (X : Rust.Ext) : ReadyOps batch.Ready Signing where
  sid rb := bytes rb.base.rid.val
  keyShare rb := Rust.fixed 64 rb.key_share.val
  left rb := ((value (Attempts.left rb.attempts)).map fun v => v.val.length).getD 0
  take rb approved tries message :=
    match value (do
        let s ← vec tries; let m ← vec message
        haveI := X; Attempts.take rb.attempts approved (alloc.vec.Vec.deref s) (alloc.vec.Vec.deref m)) with
    | some (.Ok w, t) => some (.ok (w, { rb with attempts := t }))
    | some (.Err e, _) => some (.error (endQ e))
    | none => none

/-- The form that Task::read gives a task that is not packed: one slot, and as many signers as parties, modulo 256. -/
def Norm (t : task.Task) : Prop := t.kind ≠ .Packed → t.k = 1#u8 ∧ t.w.val = t.parties.val.length % 256
/-- batch::carried returns true on some task of that form that reads as t, and on the committee with these bytes. So the
deal fits its cap of 2^24 bytes. -/
def carried (X : Rust.Ext) (t : Asked) (roster : Bytes) : Bool :=
  decide (∃ (tt : task.Task) (v : Committee), Norm tt ∧ asked tt = t ∧ bytes v.val = roster ∧
    value (haveI := X; batch.carried tt v) = some true)
end Parts

/-- The parts that the model reads at each table g, taken at the class E g, with the relations between a ready batch of
the code and that of the game. -/
def qParts (E : Tables → Rust.Ext) : QParts batch.Ready Signing where
  ops g := Parts.ops (E g)
  run g := Parts.run (E g)
  rd g := ⟨Parts.carried (E g)⟩
  readyIs _ rb H keep _ pool := SoundReady.ReadyIs rb H keep pool
  batchView _ rb H pool := SoundReady.BatchView rb H pool
end Refine.MoulinMajorityFull
