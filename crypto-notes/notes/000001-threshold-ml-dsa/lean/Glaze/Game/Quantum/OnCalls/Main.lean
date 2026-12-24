import Glaze.Game.Quantum.OnCalls.Proof
import Glaze.Game.Quantum.Closed.Main
import Glaze.Game.Quantum.Proof.Wire.Lifted
/-! # Calls in superposition, at single calls of the hash: the theorems -/
namespace Glaze.Game.Quantum.OnCalls.Main
theorem term : Term := OnCalls.term
theorem solver : Solver := OnCalls.solver
theorem met : Met := met_of Tossing.allCovered
theorem closedSummed : ClosedSummed := closedSummed_of Quantum.closedSummed
theorem closedSummed_at228 : At228.Quantum.Tossing.OnCalls.ClosedSummed := at228_of Quantum.closedSummed_at228
end Glaze.Game.Quantum.OnCalls.Main
