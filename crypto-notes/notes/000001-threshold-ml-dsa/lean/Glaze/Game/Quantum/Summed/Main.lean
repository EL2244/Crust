import Glaze.Game.Quantum.Proof.Joined.Summed
import Glaze.Game.Quantum.Joined.Main
import Glaze.Game.Quantum.OnNetwork.Main
/-! # The figures of the joined bound with the heavy draws inside, and their edges: the theorems -/
namespace Glaze.Game.Quantum
theorem secureSummed : SecureSummed := Summing.secure_of secureInFigures
theorem netSummed : NetSummed := Summing.net_of netInFigures
theorem spillVoid : SpillVoid := Summing.spillVoid
theorem figuresEmpty : FiguresEmpty := Summing.figuresEmpty
theorem earlyVoid : EarlyVoid := Summing.earlyVoid
theorem splitCross : SplitCross := Summing.splitCross
theorem noDealVoid : NoDealVoid := Summing.noDealVoid
end Glaze.Game.Quantum
