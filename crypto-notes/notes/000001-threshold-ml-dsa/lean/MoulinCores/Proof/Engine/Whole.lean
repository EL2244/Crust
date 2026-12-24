import MoulinCores.Proof.Engine.Rules
import MoulinCores.Proof.Engine.OverRuns
import MoulinCores.Proof.Engine.Runs.ToRuns
import MoulinCores.Proof.Engine.Runs.Numbers
import MoulinCores.Proof.Engine.Chains
import SeedEngine.Main

/-! # Serac on the engine: the steps, put together -/
namespace MoulinCores.Run

theorem messagesToRuns : ToRuns := toRuns programsGood SeedEngine.realizes
theorem runsToBatches : OverRuns := overRuns programsGood
theorem unforgeableOnEngine (wire : Wire.UnforgeableOnMessages) : UnforgeableOnEngine :=
  onEngine messagesToRuns runsToBatches joinedCalls wire
theorem inNumbersOnEngine (wire : Wire.NumbersOnMessages) : NumbersOnEngine :=
  numbersOnEngine programsGood SeedEngine.realizes SeedEngine.perLink runsToBatches joinedCalls wire
theorem joinedOnEngine (wire : Wire.Joined) (counts : JoinedCounts) : JoinedOnEngine :=
  joinedOnEngine_of programsGood SeedEngine.realizes SeedEngine.perLink joinedCalls wire counts

end MoulinCores.Run
