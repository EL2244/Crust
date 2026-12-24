import Refine.MoulinMajorityFull.Proof.Grant
import Rust.MoulinMajorityFull.Types.SignerParty
/-! # The translated Signer against its model on plain data

The relations tie the state of the translated Signer to SignerQ, field by field. A ready batch and a signing session
are the code's own values in the model too. The last message that a chain has left is not tied, since each step sets
it anew. -/
open Common Rust
open moulin_majority_full.participant moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical
namespace Rel

/-- The order of runs, by their numbers. -/
@[reducible] def runOrder : LinearOrder participant.Run := inferInstanceAs (LinearOrder U64)
/-- The dictionary order of values of 64 bytes. -/
@[reducible] def digOrder : LinearOrder (Array U8 64#usize) := Order.bytes 64#usize
/-- A value of 64 bytes of the code, as a digest of the game. -/
def dig (a : Array U8 64#usize) : Dig := _root_.Rust.fixed 64 a.val
/-- The number of a run. -/
def num (r : participant.Run) : ℕ := UScalar.val (r : U64)

/-- The BTreeMap m stands for the function f. Its keys rise in the order o. At each key, m and f at the plain form of that
key are both empty or hold values that R relates. f is empty at each argument that is the plain form of no key. -/
structure MapIs {K V K' V' A : Type} (o : LinearOrder K) (key : K → K') (R : V → V' → Prop)
    (m : alloc.collections.btree.map.BTreeMap K V A) (f : K' → Option V') : Prop where
  rises : @Map.Rises _ _ o m.items
  holds : ∀ k, Option.Rel R (@Map.look _ _ o m.items k) (f (key k))
  onto : ∀ k', (∀ k, key k ≠ k') → f k' = none

/-- The translated code of a run, as a function on its line. -/
abbrev Code := Line → Result (core.result.Result runs.Done End × Line)
/-- A waiting chain of the code has taken a step, runs the code of a duty that DI relates to the duty of the model's
chain, and has had the same answers. -/
def ChainIs (DI : DutyQ batch.Ready Signing → runs.Duty → Prop) (runOn : runs.Duty → Code)
    (pc : host.Chain runs.Done) (qc : Chain (DutyQ batch.Ready Signing)) : Prop :=
  ∃ d, DI qc.duty d ∧ pc.c.duty = runOn d ∧ pc.c.tape = qc.tape ∧ pc.started = true
/-- An entry of the map of waiting chains: the same owner, the same round that the reply must close, and chains that
ChainIs relates. -/
def WaitIs (DI : DutyQ batch.Ready Signing → runs.Duty → Prop) (runOn : runs.Duty → Code)
    (x : participant.Run × Usize × host.Chain runs.Done) (y : ℕ × ℕ × Chain (DutyQ batch.Ready Signing)) :
    Prop :=
  num x.1 = y.1 ∧ x.2.1.val = y.2.1 ∧ ChainIs DI runOn x.2.2 y.2.2

/-- The translated Participant p holds the state q of the model: the same host, committee bytes, count of approvals of key
generation and approved messages, the same approval for each live signing session (phases), the approvals of
resharing, the waiting chains, the ready batches and the count of started runs. -/
structure PartyIs (X : Tables) (DI : DutyQ batch.Ready Signing → runs.Duty → Prop)
    (runOn : runs.Duty → Code) (p : Participant)
    (q : PartyQ (DutyQ batch.Ready Signing) batch.Ready ApprovalsQ) : Prop where
  host : p.host = q.host
  committee : bytes p.committee.val = q.committee
  keyGens : p.key_generations.val = q.keyGens
  messages : MapIs digOrder dig (fun _ _ => True) p.messages fun d => if q.messages d then some () else none
  phases : MapIs runOrder num (fun a d => dig a = d) p.signings q.phases
  approvals : ApprovalsIs X p.resharings q.approvals
  waiting : MapIs runOrder num (WaitIs DI runOn) p.waiting q.waiting
  ready : MapIs runOrder num Eq p.ready q.ready
  started : p.started.val = q.started

/-- The translated Signer p holds the state q of the model: its Participant (PartyIs), its number, the hash and the title
of its committee, its count of approvals of key generation, and for each approval hash the name of the stored share
and, after vouch, the message that the certificate signs. -/
structure SignerIs (X : Tables) (DI : DutyQ batch.Ready Signing → runs.Duty → Prop)
    (runOn : runs.Duty → Code) (p : signer.party.Signer) (q : SignerQ batch.Ready Signing) : Prop where
  party : PartyIs X DI runOn p.participant q.party
  number : p.number.val = q.number
  committee : dig p.committee = q.committeeHash
  title : bytes p.title.val = q.title
  keyGens : p.key_generations.val = q.keyGens
  messages : MapIs digOrder dig (fun x y => dig x.1 = y.1 ∧ (x.2.map fun h => bytes h.val) = y.2) p.messages q.messages
end Rel
end Refine.MoulinMajorityFull
