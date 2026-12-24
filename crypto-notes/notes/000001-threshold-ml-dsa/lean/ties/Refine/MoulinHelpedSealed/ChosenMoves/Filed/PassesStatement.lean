import Refine.MoulinHelpedSealed.ChosenMoves.Filed.RunsStatement
import Refine.MoulinHelpedSealed.ChosenMoves.Filed.Statement
/-! # Helped Moulin: the run on the code that signs a key file lies behind the caller

In the proof the caller of `Filed/Statement` passes each call of the run of `Filed/RunsStatement`. The claim bars plain requests, so the phase opens by the call for a file. The caller takes each approval as one on the bytes of the committee and the report. The limits are those of that file. No new party starts, so the
path does not use the test of a file. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Filed
open Classical Finset Common Common.Threshold MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing (Yields)
open Refine.Helped (Tables)
open Moulin.Proof.Box (Ora)

/-- A plain request for a phase. -/
def plainAsk {G : Setup} : Ask G → Bool | .call (.step _ _ (.inr (.feed _ (.sign ..)))) => true | _ => false
/-- The client sends no plain request, so a phase opens by the call for a key file alone. Behind the caller, each call of one path returns, and the path ends with an approved string under 255 and a phase that gives a valid signature on it, within the budget and the caps. -/
def Passes : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (X : Tables) (B : Client G Unit) (key : KeyInfo) (report : Bytes) (rid : Dig) (σ : Sig) (seed hedge : Party G → Dig),
  (∀ u, Law.Calls plainAsk (B u) 0) ∧ Suits G X.K ∧ (∀ ρ, 0 < G.threshold ρ) ∧ G.corrupt = ∅ ∧ let msg : Bytes := 255 :: List.ofFn (X.hashOf "holds" [report])
  ∃ e ∈ (lawWith (fun x w => .pure (World.move X x w)) (behind X.K B fun _ => none) (⟨⟨([], ()), []⟩, seed, hedge, fun _ => {}, false⟩ : World X.K G)).support,
    e.2.broke = false ∧ Budget e.2.log ∧ Capped e.2.log ∧ Stored e.2.log key ∧ Excused e.2.log key msg ∧
    Yields X.ora e.2.log (.batch univ key ⟨4, 0, 0, {1, 2}⟩) key msg rid σ ∧ fixed X.ora (do KeyOnly.accepts hash 55 (key.pk (← call (Ora.a key.rho))) msg σ) = .pure True
end Refine.MoulinHelpedSealed.ChosenMoves.Filed
