import Refine.MoulinHelpedSealed.ChosenMoves.Statement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Signing.Statement
/-! # Helped Moulin with chosen keys: a run on the code that makes a key and signs in four rounds

The network of `OnBytes/ChosenMoves/Witness/Signing/Statement` makes its calls on the code of three honest parties: the task, the bytes of the committee and 31 replies of sealed key generation at 2 of 3, the task and 19 replies of
a plain sealed batch for two signers and a helper, an approval, a request for four rounds and three replies. Each call returns, and each party writes a share of one key and reads it back. The helper seals its term, and the bytes
that the signers send in rounds 1 and 4 give, with this term, a valid signature on the approved message, within the budget and the caps. Their last messages differ from the zeros of a failed verdict. On a message that nobody approved the same
signature wins the game, since H is constant. In the last world of the run a named share wins the goal on secrets.

Limits. The witness chooses the tables and the seeds, and no party is corrupt, so no key is chosen. No resharing occurs. The matrix, the public key, the nonce, the tags, the MAC keys and products of the batch and most hashes are 0, the helper's term is its pad alone, so the signature needs no
signer and a false value would pass the verdict. The committee has N = 2 f + 1 members, so each party deals. No claim tests the sign of the late pad. Pair keys are 0, pads do not depend on the key, and all contexts of the batch are one value. No call of confirm, packed batch, six-round phase, handed tag or End occurs.
No call is on a copy or a repeated seed. The set-up meets `Fits` at 2^128 calls and 2^59 - 3 steps, the claims do not count the steps of the run (171 in the proof), and the KEM shows its secret, so the bounds are void at it. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Classical Finset Common Common.Threshold MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing (Yields)
open MoulinHelped.Sessions (types)
open Refine.Helped (Tables)
open Moulin.Proof.Box (Ora)
variable {G : Setup}

/-- The network makes the calls of the list in order. -/
def calling : List (Party G × (Command (types G Unit) ⊕ Bid)) → Prog (Call G) Call.Reply Unit
  | [] => .ret ()
  | x :: l => .ask (.step x.1 0 x.2) fun _ => calling l
/-- At a committee that suits the code, no call of the run fails to return, each machine holds a share of one stored key, and the bytes of the phase give a valid signature. -/
def SignsOnCode : Prop := System.Platform.numBits = 64 →
  ∃ (G : Setup) (X : Tables) (l : _) (key : KeyInfo) (msg : Bytes) (rid : Dig) (σ : Sig) (seed hedge : Party G → Dig),
  Suits G X.K ∧ Fits G (2 ^ 128 + 5 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + G.n) ∧ G.members key.committee = univ ∧ G.n = 3 ∧ G.threshold key.committee = 2 ∧ G.corrupt = ∅ ∧
  ∃ e ∈ (lawWith (fun x w => .pure (World.move X x w)) (calling l) (⟨⟨([], ()), []⟩, seed, hedge, fun _ => {}, false⟩ : World X.K G)).support,
    e.2.broke = false ∧ Budget e.2.log ∧ Capped e.2.log ∧ Stored e.2.log key ∧ (∀ i, ∃ x ∈ (e.2.bench i).shares, x.1 = key) ∧ Excused e.2.log key msg ∧
    Yields X.ora e.2.log (.batch univ key ⟨4, 0, 0, {1, 2}⟩) key msg rid σ ∧
    fixed X.ora (do KeyOnly.accepts hash 55 (key.pk (← call (Ora.a key.rho))) msg σ) = .pure True ∧
    ∃ msg', fixed (table X) (forged (key, msg', σ) e.2.read) = .pure True
/-- A run on the code, in a set-up that meets the premises, with no corrupt party ends in a world where a named share modulo q wins the goal on secrets. -/
def SecretWon : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (X : Tables) (l : _) (seed hedge : Party G → Dig), Suits G X.K ∧ Fits G (2 ^ 128 + 5 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + G.n) ∧ G.corrupt = ∅ ∧
  ∃ e ∈ (lawWith (fun x w => .pure (World.move X x w)) (calling l) (⟨⟨([], ()), []⟩, seed, hedge, fun _ => {}, false⟩ : World X.K G)).support,
    e.2.broke = false ∧ ∃ i k y, fixed (table X) (RealKem.exposed (wire X.K G) (.modQ i k y) e.2.read) = .pure True
end Refine.MoulinHelpedSealed.ChosenMoves
