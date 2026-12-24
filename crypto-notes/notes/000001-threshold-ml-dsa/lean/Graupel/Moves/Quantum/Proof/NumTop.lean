import Graupel.Moves.Quantum.Proof.Below
import Graupel.Moves.Quantum.Proof.NumJoin
/-! # Across resharing, with calls in superposition: the upper part and the counts of front give the claims -/
namespace Graupel.Reshare.Moves.Steady
theorem claims_of (upper : Upper) (fronted : Fronted) : Altered ∧ AfterIdeal := Num.ends below upper fronted
end Graupel.Reshare.Moves.Steady
