import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.FileStatement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Filed.CallerStatement
/-! # Helped Moulin: the run that signs a key file lies behind the caller

In the proof the caller of `Filed/CallerStatement` passes each move of the run of `Witness/FileStatement`. The claim binds the bid for the file at each signer. The caller takes each approval as one on the bytes of the committee and the report. The limits are those of that file. No new party starts, so
the path does not use the test of a file. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora X)

/-- Behind the caller, with no corrupt machine, each signer answers the bid for the file on the report of the stored sharing, and the phase gives a valid signature on the approved string, within the budget and the caps. -/
def FilePasses : Prop := ∃ (G : Setup) (K : MoulinHelped.Kem) (g : _) (f : _) (e : _) (B : Filed.Client K G Unit) (key : KeyInfo) (report : Bytes) (rid : Dig) (σ : Sig), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
  (∀ ρ, 0 < G.threshold ρ) ∧ G.corrupt = ∅ ∧ ∃ y ∈ (fixed (tableAt g f e 0) ((Model.static fun c => c.T - 1 : Model (onBytes K G)).play G.corrupt (Filed.behind B))).support,
    let c := RealKem.plain (asRead y.2); let t : Task G := .batch univ key ⟨4, 0, 0, {1, 2}⟩; let msg : Bytes := 255 :: List.ofFn (f (hashIn "holds" [report]))
    Budget c.log ∧ Capped c.log ∧ Stored c.log key ∧ ¬ RealKem.Twice K (wire K G) (asRead y.2) ∧ ¬ Split y.2 ∧ ¬ Filed.Astray y.2.log ∧ Excused c.log key msg ∧
    Yields g c.log t key msg rid σ ∧ fixed g (do KeyOnly.accepts hash 55 (key.pk (← call (Ora.a key.rho))) msg σ) = .pure True ∧
    (∀ i, ∃ name about, (name, key, about) ∈ (y.2.state i).2.2 ∧ report = reportOn (List.ofFn (f (hashIn "cohort" [about]))) name key (text "moulin-h-1") []) ∧
    ∀ i ∈ t.signers, ∃ said, .step i 0 (.inr (.file 1 0 report [0])) said [] ∈ y.2.log.events ∧ said.mark = some (t, rid, 19)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
