import Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Statement
import Refine.MoulinHelpedSealed.ChosenMoves.WitnessRun
/-! # The run that makes a key and signs copies nothing and repeats no draw

The run of `ChosenMoves/WitnessRun`, with its limits. It has 171 steps and three starts of key generation, within both caps, and no new party of a move. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Unhit
open Classical Finset Common Common.Threshold MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing (Yields)
open Refine.Helped (Tables)
open Moulin.Proof.Box (Ora)
def SignsClean : Prop := System.Platform.numBits = 64 →
  ∃ (G : Setup) (X : Tables) (l : _) (key : KeyInfo) (msg : Bytes) (rid : Dig) (σ : Sig) (seed hedge : Party G → Dig), Clean (calling l) [] ∧
  (Paced (fun _ => calling l) 171 3 ∧ 3 ≤ G.maxKeys ∧ 3 ≤ G.maxReshares ∧ ∀ x ∈ l, ∀ p task period u key old new, x.2 ≠ .inr (.open p task period u (some key) old new)) ∧
  Suits G X.K ∧ Fits G (2 ^ 128 + 5 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + G.n) ∧ G.members key.committee = univ ∧ G.n = 3 ∧ G.threshold key.committee = 2 ∧ G.corrupt = ∅ ∧
  ∃ e ∈ (lawWith (fun x w => .pure (World.move X x w)) (calling l) (⟨⟨([], ()), []⟩, seed, hedge, fun _ => {}, false⟩ : World X.K G)).support,
    e.2.broke = false ∧ Budget e.2.log ∧ Capped e.2.log ∧ Stored e.2.log key ∧ (∀ i, ∃ x ∈ (e.2.bench i).shares, x.1 = key) ∧ Excused e.2.log key msg ∧
    Yields X.ora e.2.log (.batch univ key ⟨4, 0, 0, {1, 2}⟩) key msg rid σ ∧
    fixed X.ora (do KeyOnly.accepts hash 55 (key.pk (← call (Ora.a key.rho))) msg σ) = .pure True ∧
    ∃ msg', fixed (table X) (forged (key, msg', σ) e.2.read) = .pure True
end Refine.MoulinHelpedSealed.ChosenMoves.Unhit
