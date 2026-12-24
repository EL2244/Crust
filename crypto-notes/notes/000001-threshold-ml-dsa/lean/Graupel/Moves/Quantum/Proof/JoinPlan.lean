import Graupel.Moves.Quantum.Proof.LowerPlan
import Graupel.Moves.Quantum.Proof.UpperPlan
/-! # Across resharing, with calls in superposition: the two parts give the claims -/
namespace Graupel.Reshare.Moves.Steady
open Graupel.Adaptive.After (Drift Right)

/-- The hops below front, the upper part and the counts of front give the bounds for each source, if the chain below the
ideal signer holds and the two terms on the table are not negative. -/
def Adds : Prop := Below → Upper → Fronted → ∀ S (D : Drift S) table, (∀ rel B, 0 ≤ table rel B) →
  Adaptive.After.Steady.Chain D table → Bounds D table (Right S)
/-- They give both claims. -/
def Ends : Prop := Below → Upper → Fronted → Altered ∧ AfterIdeal
end Graupel.Reshare.Moves.Steady
