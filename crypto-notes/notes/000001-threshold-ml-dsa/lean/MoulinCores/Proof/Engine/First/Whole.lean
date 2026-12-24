import MoulinCores.Proof.Engine.Rules
import MoulinCores.Proof.Engine.First.OverRuns
import MoulinCores.Proof.Engine.First.RunsTo
import MoulinCores.Proof.Engine.First.RunsJoined
import MoulinCores.Proof.Engine.First.Deployed
import SeedEngine.Main

/-! # Serac on the engine, first kind: the steps, put together -/
namespace MoulinCores.Run.First

theorem messagesToRuns : ToRuns := toRuns programsGood SeedEngine.realizes
theorem runsToBatches : OverRuns := overRuns programsGood
theorem unforgeableOnEngine (wire : Wire.First.UnforgeableOnMessages) : UnforgeableOnEngine :=
  onEngine messagesToRuns runsToBatches joinedCalls wire
theorem joinedBound (wire : Wire.First.Joined) (counts : JoinedCounts) : JoinedOnEngine :=
  joinedOnEngine messagesToRuns runsToBatches joinedCalls SeedEngine.perLink wire counts

end MoulinCores.Run.First
