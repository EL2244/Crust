import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.SignsStatement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Filed.CallerStatement
/-! # A run on bytes that opens a phase for a key file -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Sessions (types)
/-- At chosen tables, after a move and a plain batch, an honest machine approves a string that starts with 255 and answers the bid for a key file with bytes under the identifier of the batch, within the budget, the caps
and the trust. The path also lies behind the caller of Filed/CallerStatement, and no party goes astray on it. The claim ties neither the approval to the request nor the report to the batch. In the proof the tables are those of Witness/SignsStatement, so no machine is corrupt, the file for the move is valid with no approval, and one machine sends round 1 alone, after the move and with an empty old name. -/
def FileOpens : Prop := ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (o : _) (l : _) (key : KeyInfo) (ρ : ℕ) (rid' : Dig), G.Ok ∧ RealKem.Sized K ∧ Even K ∧ T.Codes G ∧ K.fail = 0 ∧ ρ ≠ key.committee ∧
  ∃ y ∈ (fixed o ((vetting K G).play G.corrupt fun _ => telling K l)).support, let c := RealKem.plain (asRead y.2)
    (∃ B, y ∈ (fixed o ((Model.static fun c => c.T - 1 : Model (onBytes K G)).play G.corrupt (Filed.behind B))).support) ∧ ¬ Filed.Astray y.2.log ∧ Handover c.log key ρ rid' ∧ Budget c.log ∧ Capped c.log ∧ ¬ RealKem.Twice K (wire K G) (asRead y.2) ∧ ¬ Split y.2 ∧
    ∃ (i : Party G) (r : Request (types G Unit)) (p k : ℕ) (report request : Bytes) (said : Said G) (rid : Dig) (n : ℕ) (w : Bytes), r.msg.take 1 = [255] ∧ c.log.Started i 0 (.sign r) ∧
      .step i 0 (.inr (.file p k report request)) said [] ∈ y.2.log.events ∧ said.word = .octets w ∧
      said.mark = some (.batch (G.members ρ) { key with runNo := code rid', committee := ρ } 4, rid, n)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
