import Refine.MoulinHelpedSealed.ChosenMoves.WitnessRun
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.Statement
/-! # Helped Moulin with resharing: a run on the code that makes a key, moves it and signs in four rounds

The network of `OnBytes/ChosenMoves/Witness/After/Statement` makes its calls on the code of six honest parties: sealed key generation among three of them, a sealed resharing to the other three, a plain sealed batch of the new
committee, an approval, a request for four rounds and three replies. Each call returns, each new party writes a share of the moved key and reads it back, and the bytes that the new parties send in rounds 1 and 4 give a valid signature on the
approved message, within the budget, the caps and the trust of new parties. On a message that nobody approved the same signature wins the game, since H is constant.

Limits. The witness chooses the tables and the seeds, and no party is corrupt, so no key is chosen. In the proof each committee has T = N = 3 and f = 1 and the key is made by the old one, and the batch has no helper. The matrix, the nonce, the tags, the MAC keys of the batch and most
hashes are 0, so the signature needs no share and a false value would pass the verdict. All dealt values of the move are 0, so its coin is 0 and its tag test reads no block and no tag. No call of confirm, packed batch, six-round phase, handed tag or End occurs, and the set-up meets `Fits` at no count that the bounds ask. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Classical Finset Common Common.Threshold MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Refine.Helped (Tables)
open Moulin.Proof.Box (Ora)

/-- At two committees of three that suit the code, no call of the run fails to return, each of the six parties takes steps 0 to 4 of the move (a step that drops would count), no key generation runs at the new committee,
each new party holds a share, and the bytes of the phase give a valid signature. -/
def SignsAfterMove : Prop := System.Platform.numBits = 64 →
  ∃ (G : Setup) (X : Tables) (l : _) (key : KeyInfo) (ρ : ℕ) (rid rid' : Dig) (msg : Bytes) (σ : Sig) (seed hedge : Party G → Dig), Suits G X.K ∧ ρ ≠ key.committee ∧ G.corrupt = ∅ ∧
  G.n = 6 ∧ #(G.members key.committee) = 3 ∧ #(G.members ρ) = 3 ∧
  let key' : KeyInfo := { key with runNo := code rid, committee := ρ }
  ∃ e ∈ (lawWith (fun x w => .pure (World.move X x w)) (calling l) (⟨⟨([], ()), []⟩, seed, hedge, fun _ => {}, false⟩ : World X.K G)).support,
    (∀ i, ∀ k < 5, ∃ run x z n, .step i run x z n ∈ e.2.log.events ∧ z.mark = some (.reshare (G.members key.committee) key ρ, rid, k)) ∧ (∀ r, ¬ Ran e.2.log (.keygen ρ) r) ∧
    e.2.broke = false ∧ Budget e.2.log ∧ Capped e.2.log ∧ Stored e.2.log key ∧ Ran e.2.log (.reshare (G.members key.committee) key ρ) rid ∧ Stored e.2.log key' ∧
    (∀ i ∈ G.members ρ, ∃ x ∈ (e.2.bench i).shares, x.1 = key') ∧ Excused e.2.log key' msg ∧ Yielded X.ora e.2.log (.batch (G.members ρ) key' ⟨4, 0, 0, {1, 2, 3}⟩) key' msg rid' σ ∧
    fixed X.ora (do KeyOnly.accepts hash 55 (key'.pk (← call (Ora.a key'.rho))) msg σ) = .pure True ∧
    ∃ msg', fixed (table X) (forged (key', msg', σ) e.2.read) = .pure True
end Refine.MoulinHelpedSealed.ChosenMoves
