import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresStatement
/-! # Helped Moulin: the byte after the last reply of a move, on one path

The tables and the machines of the proof are those of `Witness/StoresStatement`. No machine is corrupt there. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Common Common.Threshold Shared.Games Moulin.Proof
/-- At chosen tables, each machine takes steps 0 to 4 of a move (a step that drops would count), and a member of the new committee answers reply 9 of the move with the byte 1, within the budget, the caps and the trust. -/
def Confirms : Prop := ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (o : _) (l : _) (key : KeyInfo) (ρ : ℕ) (rid : Dig), G.Ok ∧ RealKem.Sized K ∧ Even K ∧ T.Codes G ∧ K.fail = 0 ∧ ρ ≠ key.committee ∧
  ∃ y ∈ (fixed o ((Model.static fun c => c.T - 1 : Model (onBytes K G)).play G.corrupt fun _ => sending K l)).support, let c := RealKem.plain (asRead y.2)
    Stored c.log key ∧ Budget c.log ∧ Capped c.log ∧ ¬ RealKem.Twice K (wire K G) (asRead y.2) ∧ ¬ Split y.2 ∧ ∃ i ∈ G.members ρ, ∃ (p : ℕ) (reply : Bytes) (said : Said G),
      .step i 0 (.inr (.feed p (.reply reply))) said [] ∈ y.2.log.events ∧ said.word = .octets [1] ∧ said.mark = some (.reshare (G.members key.committee) key ρ, rid, 8) ∧
      ∀ j, ∀ k < 5, ∃ run x z n, .step j run x z n ∈ c.log.events ∧ z.mark = some (.reshare (G.members key.committee) key ρ, rid, k)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
