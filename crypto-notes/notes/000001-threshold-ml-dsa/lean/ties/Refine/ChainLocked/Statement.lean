import Refine.ChainLocked.Statement.Gives
import Refine.Freshet.Statement.Live
import Refine.Freshet.Statement.RunData
import Rust.ChainLockedHash.Funs
/-!
# The rules of the crate chain-locked refine section 7 of specs/freshet-bytes.md

Spec gives the rules as functions on byte strings, Holds reads Rust values and states the laws of the calls that leave, Claims
ties each translated call to its rule, and Gives says what the rules give.

Outside the translation lie the tasks and their messages, the locks, the disk, the clock, the codec's readers and writers, the
engine's traits in scheme.rs, service.rs, channels.rs, locks.rs, prepare/mod.rs and prepare/run.rs, which call the rules and
pass their results on, and the Commonware library. That code also picks the epoch above which files are erased, so no claim
says which files a node keeps when it enters an epoch or takes a turn. The claims on the holder of votes take a call as one
step. In the crate the lock of the held votes is kept for a whole call, the notarizations are noted under it alone, and a voter
that acts meanwhile changes only the count for a retirement and the mark of faults. The crate's scope has a session with no
holding, which untied code forms beside the one that votes. No game is played and no chance is bounded here.
-/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Common Rust chain_locked Spec
open _root_.Consensus (Suite Committee Digest)
open Refine.Chain (Formed dig screened)
open Refine.Freshet (Lock Outer made)
open Refine.Freshet.Spec (Oracles)
open Refine.RangeKeys (Wide candidate)

/-- **The refinement**, for all answers of the hashes, the vote keys and the relay's cut. Verify on a finalization and ExpandA on the keys of a card or table
take the standard's hashes, at the bounds on the loops of the crate mldsa. -/
def Refines : Prop := Forms ∧ Reads ∧ Pieces ∧ Sends ∧ ∀ S O R, Cuts S O R ∧ Boards S O R ∧ Keeps S O R ∧ Walks S O R ∧
  Routes S O R ∧ Files S O R ∧ ∀ [Lock], Casts S O R ∧ Judges S O R ∧ Holds S O R
/-- **What the rules give.** -/
def Gives : Prop := Joins ∧ Paced ∧ Tries ∧ ∀ S O, RoundTrips O ∧ LockedBlocks S O ∧ Noted S O ∧ Cards S O ∧ Built S O ∧ Durable ∧
  ∀ [Lock], OneVote O ∧ ShareRead O ∧ Sized O ∧ OwnPasses S ∧ Sound S O ∧ Counts S O ∧ Duties S O

/-- The bodies of the hashes and of ML-DSA as the outside calls, with any ML-KEM and any cut of the relay. -/
@[reducible] def real (K : Outer) (Q : quorum_lock.Ext) (frame : Usize → Slice U8 → Result (Option (alloc.vec.Vec U8)))
    (shape : Usize → Slice U8 → Result (Option chain_relay.layout.Shape)) : Ext where
  toChain := Refine.Chain.realExt
  toFreshet := made K Q
  ext_frame := frame
  ext_shape := shape
  prepare_wire_digest := chain_locked_hash.prepare.wire.digest
/-- **The bodies meet the laws** on 64-bit words, with cSHAKE256 and ML-DSA-65 by their standards and the test on listed keys, if
cSHAKE256 never runs out of values below q. Both crates then test signatures alike, and H is the standard's. -/
def Real : Prop := Wide → (∀ l x head, {j | candidate (Fips204.Keccak.cshake256 l x) head j < q}.Infinite) →
  ∀ rnd (K : Outer) Q frame shape, K.Returns → (∀ (n : Usize) x, 1 ≤ n.val → n.val < 2 ^ 32 → frame n x ⦃ _ => True ⦄ ∧
      shape n x ⦃ r => ∀ y ∈ r, y.signers.val.length ≤ n.val ⦄) → let S := screened rnd
    ∃ O R, Runs (real K Q frame shape) S O R ∧ Refine.Nilas.IsReal O.toRange.toOracles ∧
      ∀ pk m σ, S.verify pk (0 :: 0 :: m) σ = O.verify 65 pk (_root_.Nilas.formatted [] m) σ
/-- **Vote keys that meet their laws exist**, for each committee and each signer of strings of 3,309 bytes. -/
def KeysExist : Prop := ∀ S (K : Committee) d sign, K.length ≤ 1024 → (∀ x, ∀ σ ∈ sign x, List.length σ = 3309) →
  (∃ i : ext.Keys Unit, KeysAre i () S K d sign) ∧ ∃ i : ext.Checks Unit, ChecksAre i () S K d
/-- **Witness.** On 64-bit words there are calls that meet the laws, and rising blocks that the translated calls walk to a locked
block. A chain that differs in the last 3,309 bytes of payloads alone, past their first byte, is refused. -/
def LocksOne : Prop := Wide → ∃ (X : Ext) (S O R : _), Runs X S O R ∧ ∃ (L : U64) (l l' : List _) (b : record.Board), 2 ≤ L.val ∧
  (∀ x ∈ l ++ l', Formed x.1.members.val ∧ Small x.2.2.val) ∧ walk L l = ok (some (b, true)) ∧ walk L l' = ok none ∧
  (l.IsChain fun x y => x.2.1.height.val = y.2.1.height.val + 1) ∧
  let kept (x : _ × _ × Slice U8) := (x.1, x.2.1, x.2.2.val.length, x.2.2.val.take (max 1 (x.2.2.val.length - 3309)))
  l.map kept = l'.map kept
/-- **Witness.** On 64-bit words the premises on the scope can be met together, with the standard's H. Scope::new gives the
scope, it covers a view, and the translated calls give a row and then a share there. -/
def ScopeMet : Prop := Wide → ∃ (X : Ext) (S O R : _) (K : Committee) (x : held.Scope), Runs X S O R ∧
  Refine.Nilas.IsReal O.toRange.toOracles ∧ ScopeGood K x ∧ Scope.Ok (scopeOf K x) ∧
  held.Scope.new x.session x.domain x.epoch x.coins x.forms = ok (some x) ∧ ∃ T ∈ x.session.val.table, ∃ h ∈ x.session.val.holding,
    ∃ p M known a y b z, x.covers p.epoch p.view = ok true ∧ x.message p = ok M ∧
      session.row h.val T.val 0#usize true p.view M.deref = ok (.Ok (some a), y) ∧
      x.session.val.share y T.val 0#usize p.view M.deref known = ok (.Ok (some b), z)
/-- **Witness.** On 64-bit words, with cSHAKE256 and ML-DSA-65 by their standards and the test on listed keys, the translated client takes a card under the vote
keys of the test vector of freshet. By Duties the test of freshet takes it too. -/
def CardPasses : Prop := Wide → ∀ rnd, ∃ (X : Ext) (O R : _), Runs X (screened rnd) O R ∧
  Refine.Nilas.IsReal O.toRange.toOracles ∧ ∃ K d e x k, Formed K.members.val ∧
    (Refine.Chain.toCommittee K).flatMap (·.key) = Refine.Freshet.Case.keys ∧ Small x.val ∧ client.Keys.new K d e x = ok (some k)
/-- **Witness.** For all hashes of freshet there are a suite, a good scope and fair calls in a covered view after which the node has
handed over a list as a notarization, a list as a finalization, or a notarization of form 1, as its first two bytes tell. A finalization of form 2 is reached by a run on the
crate's vectors, which is a test and no proof. -/
def FormsAll : Prop := ∀ [Lock] O, ∃ (S : _) (C : Scope), Scope.Ok C ∧ C.session.card.terms.note = note C.d C.epoch ∧ ∀ start ∈ [[0, 0], [2, 0], [0, 1]], ∃ calls : List Call,
  (∀ c ∈ calls, c.Fair S O C ∧ ∃ p k votes, c = .hold p k votes ∧ C.Covers p.epoch p.view) ∧
  ∃ m ∈ (calls.foldl (Call.run S O C fun _ => []) (.new C.s.n, ⟨⟨fun _ => none, []⟩, [], false, 0⟩)).2.out, m.take 2 = start

end Refine.ChainLocked
