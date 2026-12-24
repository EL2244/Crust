import Refine.MoulinMajorityFull.Proof.CoordinatorIs
import Refine.MoulinMajorityFull.Proof.PlanSpec
import Rust.MoulinMajorityFull.Funs.SignerSession
/-! # The translated calls of Session, ReadyBatch and Plan as a Code

code forms each argument from bytes or numbers, calls the translated function and reads its result back. A number that
is no u8 or usize, or bytes too long for a Vec, give a call that does not return. A batch opens by
Committee::from_bytes, Reported::on and Session::batch_on or packed_on, and a signing session by
ReadyBatch::signing_on, with the outcome that gives all signatures. The attempts that are left are read from the
coordinator inside the ready batch, of which the public call gives the count alone, or in Rust 0 once a session has failed. At
each pick all parties have a link. The host keeps the last pick beside the plan, and widen reads it, with the code's k = 1 read as a plain batch. -/
open Common Refine.MoulinMajorityFull.Plan MoulinMajority moulin_majority_full.signer.session
open _root_.Rust MoulinMajority moulin_majority_full.alloc.vec.VecSignature.Insts moulin_majority_full.signer.session
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} [X : Rust.Ext]

/-- n as a u8, or a call that does not return. -/
def u8Of (n : ℕ) : Result U8 := if n < 256 then ok ⟨BitVec.ofNat _ n⟩ else fail .panic
/-- n as a usize, or a call that does not return. -/
def usizeOf (n : ℕ) : Result Usize := if n ≤ Usize.max then ok ⟨BitVec.ofNat _ n⟩ else fail .panic
/-- A list of indices as a vector of u8, or a call that does not return. -/
def partiesOf (l : List ℕ) : Result (alloc.vec.Vec U8) := if ∀ x ∈ l, x < 256 then vec (l.map (.ofNat 256)) else fail .panic
/-- A finding of the code that reads as y, or a call that does not return if there is none. -/
def findingOf (y : Told) : Result plan.Finding := if h : ∃ f, toldOf f = y then ok h.choose else fail .panic
/-- The result of Session::take as a Took, without the name of the error. -/
def tookOf : core.result.Result (Option (alloc.vec.Vec (U8 × link.Reply))) error.Error → Took
  | .Ok none => .waits | .Ok (some v) => .replies (v.val.map fun y => (y.1.val, replyOf y.2)) | .Err _ => .error
/-- The result of take_complaint or take_disclosure as a Took, without the name of the error. -/
def doneOf : core.result.Result Unit error.Error → Took | .Ok _ => .waits | .Err _ => .error
/-- The index of a party, old or new. -/
def pointOf : signer.session.Party → ℕ | .Old x | .New x => x.val
/-- A call on a party and bytes, whose result read reads back. -/
def onWord {S T U : Type} (call : S → U8 → Slice U8 → Result (T × S)) (read : T → U) (s : S) (x : ℕ) (d : Bytes) : Result (U × S) := do
  let party ← u8Of x
  let word ← vec d
  let y ← call s party word.deref
  ok (read y.1, y.2)
/-- The calls of a translated Session with the outcome Out, which read gives as a value of O. -/
def sessionCalls {Out O : Type} (I : Outcome Out) (read : Out → O) : Calls Result (signer.session.Session Out) O where
  take := onWord (signer.session.Session.take I) tookOf
  complaint := onWord (Session.take_complaint I) doneOf
  disclosure := onWord (Session.take_disclosure I) doneOf
  asks := Session.asks_disclosure I
  owing s := do let v ← signer.session.Session.owing I s; ok (v.val.map pointOf)
  finding s late := do let y ← signer.session.Session.finding I s late; ok (toldOf y.1, y.2)
  advance s := do
    let y ← Session.advance I s
    ok (match y.1 with | .Ok o => some (o.map read) | .Err _ => none, y.2)
/-- Reads the committee and the report, and opens a plain batch if k = 0 and else a packed one, on salts read as 64 bytes
each. It gives none where the code refuses. -/
def openBatch (committee report : Bytes) (points : List ℕ) (size : Size) (fresh : Bytes × Bytes) :
    Result (Option (signer.session.Session signer.session.ReadyBatch × Bytes)) := do
  let committee ← vec committee
  let report ← vec report
  let listed ← partiesOf points
  let attempts ← u8Of size.attempts
  let k ← u8Of size.slots
  let w ← u8Of size.signerCount
  let r ← signer.values.Committee.from_bytes committee.deref
  match r with
  | .Err _ => ok none
  | .Ok committee => do
    let key ← signer.values.Reported.on committee report
    match key with
    | none => ok none
    | some key => do
      let fresh := Array.make 2#usize [arr 64#usize (fix 64 fresh.1), arr 64#usize (fix 64 fresh.2)]
      let y ← if size.slots = 0 then SessionReadyBatch.batch_on key listed.deref attempts fresh
        else SessionReadyBatch.packed_on key listed.deref attempts (Array.make 2#usize [k, w]) fresh
      ok (match y with | .Ok y => some (y.1, bytes (show alloc.vec.Vec U8 from y.2).val) | .Err _ => none)
/-- The least party of committee ρ with the index s, or j₀ if there is none. -/
def partyAtPoint (j₀ : _root_.MoulinMajority.Party G) (ρ s : ℕ) : _root_.MoulinMajority.Party G := (((G.members ρ).filter (G.point · = s)).min : Option (_root_.MoulinMajority.Party G)).getD j₀
/-- The translated code as a Code. A plan that Plan::new refuses counts as a call that does not return. A plan is read on
the parties of its committee, and j₀ stands where a number is the index of no party. -/
def code (j₀ : _root_.MoulinMajority.Party G) : Code G Result where
  B := signer.session.Session signer.session.ReadyBatch
  W := signer.session.Session (alloc.vec.Vec signer.values.Signature)
  R := signer.session.ReadyBatch
  P := plan.Plan × Option plan.Pick
  run := sessionCalls ReadyBatch.Insts.Moulin_majority_fullSignerSessionOutcome id
  signs := sessionCalls Moulin_majority_fullSignerSessionOutcome fun v => v.val.map fun s => bytes (show alloc.vec.Vec U8 from s).val
  batch := openBatch
  attempts r := do let v ← coordinator.Coordinator.attempts r.coordinator; ok (nats v.val)
  opens r n m := do
    let count ← usizeOf n
    let message ← vec m
    let y ← ReadyBatch.signing_on Moulin_majority_fullSignerSessionOutcome r count message.deref
    ok (match y.1 with | .Ok z => some (z.1, bytes (show alloc.vec.Vec U8 from z.2).val) | .Err _ => none, y.2)
  complaint := onWord ReadyBatch.complaint fun | .Ok y => some (toldOf y) | .Err _ => none
  plan n t attempts := do
    let n ← usizeOf n
    let t ← usizeOf t
    let attempts ← usizeOf attempts
    let o ← plan.Plan.new n t attempts
    match o with
    | some p => ok (p, none)
    | none => fail .panic
  read ρ p := selector (partyAtPoint j₀ ρ) p.1 (p.2.elim [] fun k => Plan.partiesOf (partyAtPoint j₀ ρ) k.allowed.val)
  pick p _ := do
    let linked ← partiesOf (List.range' 1 p.1.n.val)
    let y ← plan.Plan.pick p.1 linked.deref
    ok (y.1.map fun k => (nats k.parties.val, k.attempts.val), y.2, y.1.or p.2)
  widen p := match p.2 with
    | none => fail .panic
    | some k => do let y ← plan.Plan.widen p.1 k; ok (nats y.1.val, if y.2.1.val = 1 then (0, 0) else (y.2.1.val, y.2.2.val))
  bounded p := p.1.bounded
  note p y := do let f ← findingOf y; let q ← plan.Plan.note p.1 f; ok (q, p.2)
  signed p := do let q ← plan.Plan.signed p.1; ok (q, p.2)
omit X in
/-- The translated code tracks the model (Coded) until the model asks a Bad point. The premises are a well-formed kit,
words of 64 bits, a test of host keys that is the kit's, and reductions mod P that meet HeldLaws. -/
def CodedOnCode : Prop := ∀ (G : Setup) (k : Kit G) (X : Rust.Ext) (j₀ : _root_.MoulinMajority.Party G), k.Ok → System.Platform.numBits = 64 →
  (∀ pk, X.valid pk = true ↔ k.K.key pk) → ring.HeldLaws X →
    Coded k X.toTables (fun log => ∃ z ∈ log, Bad X.toTables z) (code j₀)
omit X in
/-- Under the same premises the translated code meets Carried, where a stop is a Bad point of the model or a clash of two
of its points. -/
def CarriedOnCode : Prop := ∀ (G : Setup) (k : Kit G) (X : Rust.Ext) (j₀ : _root_.MoulinMajority.Party G), k.Ok → System.Platform.numBits = 64 →
  (∀ pk, X.valid pk = true ↔ k.K.key pk) → ring.HeldLaws X →
    Carried k X.toTables (fun log => ∃ z ∈ log, Bad X.toTables z) (code j₀)
end Refine.MoulinMajorityFull.Coordinator
