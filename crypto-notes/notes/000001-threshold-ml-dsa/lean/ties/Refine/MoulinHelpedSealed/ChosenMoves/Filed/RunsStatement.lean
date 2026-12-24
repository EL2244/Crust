import Refine.MoulinHelpedSealed.ChosenMoves.WitnessRun
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.FileStatement
/-! # Helped Moulin: a run on the code that signs a key file in four rounds

The network of `OnBytes/ChosenMoves/Witness/FileStatement` makes its calls on the code of three honest parties: sealed key generation at 2 of 3, a plain sealed batch for two signers and a helper, the approval of 255 and the hash
of the report, the call that signs a key file, and three replies. No plain request occurs, so the phase opens by that call alone. Each call returns, the report is that of the share that each party wrote and read back, and the bytes of the
signers with the helper's term give a valid signature on the approved string.

Limits. They are those of `ChosenMoves/WitnessRun`. H is constant, so the signature is valid on each string, and Hash gives 0 on each report and committee. The old name is empty, no call of confirm comes before the approval, no move
occurs, no caller stands in front (`Filed/PassesStatement` has one), and no party reads the file. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Filed
open Rust hiding le
open Classical Finset Common Common.Threshold MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing (Yields reportOn)
open Refine.Helped (Tables)
open Moulin.Proof.Box (Ora)

/-- The claim ties the approval to the report, and the report in the bid in the proof alone. At a committee that suits the code, the bids for the file are the only ones that open a phase, each call returns, and the phase gives a valid signature on 255 and the hash of the report on the stored share. -/
def FileSigns : Prop := System.Platform.numBits = 64 →
  ∃ (G : Setup) (X : Tables) (l : _) (key : KeyInfo) (report : Bytes) (rid : Dig) (σ : Sig) (seed hedge : Party G → Dig),
  Suits G X.K ∧ Fits G (2 ^ 128 + 5 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + G.n) ∧ G.members key.committee = univ ∧ G.n = 3 ∧ G.threshold key.committee = 2 ∧ G.corrupt = ∅ ∧
  (∀ x ∈ l, Short x.2 ∧ ∀ p k y, x.2 ≠ .inr (.feed p (.sign k y))) ∧ let msg : Bytes := 255 :: List.ofFn (X.hashOf "holds" [report])
  ∃ e ∈ (lawWith (fun x w => .pure (World.move X x w)) (calling l) (⟨⟨([], ()), []⟩, seed, hedge, fun _ => {}, false⟩ : World X.K G)).support,
    e.2.broke = false ∧ Budget e.2.log ∧ Capped e.2.log ∧ Stored e.2.log key ∧ Excused e.2.log key msg ∧
    (∀ i, ∃ x ∈ (e.2.bench i).shares, x.1 = key ∧ report = reportOn (List.ofFn (X.hashOf "cohort" [bytes x.2.public.committee.bytes.val])) (bytes x.2.public.name.val) key (text "moulin-h-1") []) ∧
    Yields X.ora e.2.log (.batch univ key ⟨4, 0, 0, {1, 2}⟩) key msg rid σ ∧ fixed X.ora (do KeyOnly.accepts hash 55 (key.pk (← call (Ora.a key.rho))) msg σ) = .pure True
end Refine.MoulinHelpedSealed.ChosenMoves.Filed
