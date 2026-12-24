import MoulinMajority.Sealed.OnBytes.Moves.Witness.SignsStatement
import MoulinMajority.Sealed.OnBytes.Moves.Filed.Statement
/-! # The byte after the last reply and a false key file, on one path each

The tables and the machines of the proofs are those of `Witness/SignsStatement`. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Common Common.Threshold Shared.Games Moulin.Proof
/-- At chosen tables, a member of the new committee answers a reply in the move with the byte 1, within the budget, the caps and the trust. -/
def Confirms : Prop := ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (o : _) (l : _) (key : KeyInfo) (ρ : ℕ) (rid : Dig), G.Ok ∧ RealKem.Sized K ∧ Even K ∧ T.Codes G ∧ K.fail = 0 ∧ ρ ≠ key.committee ∧
  ∃ y ∈ (fixed o ((vetting T K G).play G.corrupt fun _ => telling T K l)).support, let c := RealKem.plain (asRead y.2)
    Handover c.log key ρ rid ∧ Budget c.log ∧ Capped c.log ∧ ¬ RealKem.Twice K (wire G) (asRead y.2) ∧ ¬ Split y.2 ∧ ∃ i ∈ G.members ρ, ∃ (p : ℕ) (reply : Bytes) (said : Said G) (n : ℕ),
      .step i 0 (.inr (.feed p (.reply reply))) said [] ∈ y.2.log.events ∧ said.word = .octets [1] ∧ said.mark = some (.reshare (G.members key.committee) key ρ, rid, n)
/-- At chosen tables, a file whose report names no stored share meets the goal of Filed/Statement in both games. In the proof H is constant. -/
def FalseFiled : Prop := ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (o : _) (l : _) (a : Filing), G.Ok ∧ (∀ ρ, 0 < G.threshold ρ) ∧ RealKem.Sized K ∧ Even K ∧ T.Codes G ∧ K.fail = 0 ∧
  ∃ y ∈ (fixed o ((vetting T K G).play G.corrupt fun _ => telling T K l)).support,
    y ∈ (fixed o ((Model.static fun c => c.T - 1 : Model (onBytes T K G)).play G.corrupt fun _ => telling T K l)).support ∧ (∀ cx, ¬ Reports cx y.2 a.report) ∧
    ∀ cap ∈ [Capped, Caps], fixed o (falseFile Reports cap a y.2) = .pure True
end MoulinMajority.Sealed.OnBytes.Moves.Making
