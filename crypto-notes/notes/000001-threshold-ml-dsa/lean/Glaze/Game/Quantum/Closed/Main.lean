import Glaze.Game.Quantum.Proof.Closed
import Glaze.Game.Quantum.At228.Quantum.Proof.Closed
import Glaze.Game.Quantum.ShortCounts.Main
import Glaze.Game.Quantum.At228.ShortCounts.Main
/-! # `G` in superposition, with a named dealer, a written sampler and the programs of the code: the theorems -/
namespace Glaze.Game.Quantum
theorem closedSummed : Tossing.ClosedSummed := Tossing.closedSummed_of shortSummed
theorem closedSummed_at228 : At228.Quantum.Tossing.ClosedSummed := At228.Quantum.Tossing.closedSummed_of At228.shortSummed
end Glaze.Game.Quantum
