import Glaze.Game.Quantum.At228.Quantum.Proof.Wire.ShortCounts
import Glaze.Game.Quantum.At228.ShortAnswers.Main
/-! # `G` in superposition at 228 bits, one sum and the databases of the circuits on points: the theorems -/
namespace Glaze.Game.At228
theorem shortSummed : Quantum.Tossing.ShortSummed := Quantum.Tossing.shortSummed_of shortInFigures
theorem shortMeasures : Quantum.Tossing.ShortMeasures := Quantum.Tossing.shortMeasures_of measures
theorem shortStores : Quantum.Tossing.ShortStores := Quantum.Tossing.shortStores_of stores
theorem shortClerk : Quantum.Tossing.ShortClerk := Quantum.Tossing.shortClerk_of Game.Quantum.clerkCosts
end Glaze.Game.At228
