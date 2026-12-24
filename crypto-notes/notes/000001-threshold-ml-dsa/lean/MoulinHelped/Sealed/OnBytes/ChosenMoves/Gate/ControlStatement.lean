import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresStatement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Gate.Statement
/-! # A control for the gate on stores in helped Moulin -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority Common Common.Threshold Shared.Games Moulin.Proof
/-- At chosen tables, a network meets the goals on early stores of both games on one path, with neither of the two events that count as wins. In the proof the KEM hides nothing, the tags are 0, one machine stores in a
key generation, and the set-up does not meet the premises on counts. -/
def Early : Prop := ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (o : _) (l : _), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧ Even K ∧ T.Codes G ∧
  ∃ y ∈ (fixed o ((vetting K G).play G.corrupt fun _ => sending K l)).support,
    y ∈ (fixed o ((Model.static fun c => c.T - 1 : Model (onBytes K G)).play G.corrupt fun _ => sending K l)).support ∧ ¬ RealKem.Twice K (wire K G) (asRead y.2) ∧ ¬ Split y.2 ∧
    ungated () (RealKem.plain (asRead y.2)) = pure True ∧ ungatedFree () (RealKem.plain (asRead y.2)) = pure True
/-- At chosen tables and with no corrupt machine, a key and its moved form are stored on a path that is not gated, where no old party takes a step in the move and no key generation runs at the new committee. Each start is
trusted, the caps hold and each machine stays on one line. -/
def EarlyInMove : Prop := ∃ (G : Setup) (K : MoulinHelped.Kem) (o : _) (l : _), G.Ok ∧ G.corrupt = ∅ ∧
  ∃ y ∈ (fixed o ((Model.static fun c => c.T - 1 : Model (onBytes K G)).play G.corrupt fun _ => sending K l)).support, let w := (RealKem.plain (asRead y.2)).log
    ¬ Gated w ∧ Trusted w ∧ Caps w ∧ (∀ j r, (ages w j r).Nodup) ∧ ∃ key S ρ rid, Stored w key ∧ Stored w { key with runNo := code rid, committee := ρ } ∧ Ran w (.reshare S key ρ) rid ∧
      S.Nonempty ∧ (∀ j ∈ S, ages w j rid = []) ∧ ∀ r, ¬ Ran w (.keygen ρ) r
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
