import Glaze.Game.Quantum.Proof.Wire.ShortCounts
import Glaze.Game.Quantum.ShortAnswers.Main
import Glaze.Game.Quantum.Argument.Main
import Glaze.Game.Quantum.Pool.Main
/-! # `G` in superposition, one sum and the databases of the circuits on points: the theorems -/
namespace Glaze.Game.Quantum
theorem shortSummed : Tossing.ShortSummed := Tossing.shortSummed_of shortInFigures
theorem shortMeasures : Tossing.ShortMeasures := Tossing.shortMeasures_of measures
theorem shortStores : Tossing.ShortStores := Tossing.shortStores_of stores
theorem shortClerk : Tossing.ShortClerk := Tossing.shortClerk_of clerkCosts
end Glaze.Game.Quantum
