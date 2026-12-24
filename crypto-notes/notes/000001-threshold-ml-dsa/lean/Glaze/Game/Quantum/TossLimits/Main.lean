import Glaze.Game.Quantum.Proof.Tosses.LimitsSizes
import Glaze.Game.Quantum.Proof.Tosses.LimitsSteps
import Glaze.Game.Quantum.Proof.Tosses.LimitsFresh
import Glaze.Game.Quantum.Proof.Tosses.LimitsBorn
import Glaze.Game.Quantum.Tosses.Main
/-! # The engine's tosses against calls in superposition, counts, meaning and range: the theorems -/
namespace Glaze.Game.Quantum
theorem tossesSteps : Tossing.TossSteps := Tossing.tossSteps
theorem tossesOnSources : Tossing.OnSources := Tossing.onSources
theorem tossesFresh : Tossing.Fresh := Tossing.fresh
theorem tossesForQuantum : Tossing.ForQuantum := Tossing.forQuantum_of tossesNearby
theorem tossesVoid : Tossing.TossVoid := Tossing.tossVoid
theorem tossesLines : Tossing.TossLines := Tossing.tossLines
end Glaze.Game.Quantum
