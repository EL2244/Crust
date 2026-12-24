import Refine.MoulinSealedBound.Keys.Statement
import MoulinMajority.Sealed.OnBytes.Keys.Witness.SignsStatement
/-! # A run on the code that makes a key and signs

The network of `OnBytes/Keys/Witness/SignsStatement` makes its calls on the code of three honest parties: the task and twenty-seven replies of sealed key generation, the task and nineteen replies of
a plain sealed batch, an approval, a request and five replies of an online phase. Each call returns, each party writes a share of one key and reads it back, and the bytes that the parties send in rounds 2 and 6
of the phase give a valid signature on the approved message, within the budget and the caps. On a message that nobody approved the same signature wins the game, since H is constant.

Limits. The witness chooses the tables and the seeds, no party is corrupt, and the key, the nonce modulo q, the tags and most hashes are 0. No call of confirm, packed batch, handed tag or End occurs. The setup of
the run allows one batch and meets `Fits` at no count that the bounds ask, so the run lies outside the premises of the bounds. -/
noncomputable section
namespace Refine.MoulinSealedBound.Keys
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes (Bid)
open MoulinMajority.Sealed.OnBytes.Keys MoulinMajority.Sealed.OnBytes.Keys.Making
open MoulinMajority.Sessions (types)
open Refine.Moulin (Tables)
open Moulin.Proof.Box (Ora)
variable {G : Setup}

/-- The network makes the calls of the list in order. -/
def calling : List (Party G × (Command (types G Unit) ⊕ Bid)) → Prog (Call G) Call.Reply Unit
  | [] => .ret ()
  | x :: l => .ask (.step x.1 0 x.2) fun _ => calling l
/-- At a committee that suits the code, no call of the run fails to return, each machine holds a share of one stored key, and the bytes of the phase give a valid signature. -/
def SignsOnCode : Prop := System.Platform.numBits = 64 →
  ∃ (G : Setup) (T : Site) (X : Tables) (l : _) (key : KeyInfo) (msg : Bytes) (rid : Dig) (σ : Sig) (seed hedge : Party G → Dig),
  Suits T G X.K ∧ G.members T.home = univ ∧ 0 < G.n ∧ G.corrupt = ∅ ∧
  ∃ e ∈ (lawWith (fun x w => .pure (World.move X x w)) (calling l) (⟨⟨([], ()), []⟩, seed, hedge, fun _ => {}, false⟩ : World T G)).support,
    let t : MoulinMajority.Task G := .batch univ key 4
    e.2.broke = false ∧ Budget e.2.log ∧ Capped e.2.log ∧ Stored e.2.log key ∧ (∀ i, ∃ x ∈ (e.2.bench i).shares, x.1 = key) ∧ Excused e.2.log key msg ∧
    (∃ w₂ w₆, (∀ i, Spoke e.2.log i t rid 20 (w₂ i) ∧ Spoke e.2.log i t rid 24 (w₆ i)) ∧ fixed X.ora (finish t key msg w₂ w₆) = .pure (some σ)) ∧
    fixed X.ora (do KeyOnly.accepts hash 55 (key.pk (← call (Ora.a key.rho))) msg σ) = .pure True ∧
    ∃ msg', fixed (table X) (forgedHere (key, msg', σ) e.2.read) = .pure True
end Refine.MoulinSealedBound.Keys
