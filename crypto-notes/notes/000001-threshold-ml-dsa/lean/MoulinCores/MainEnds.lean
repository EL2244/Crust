import MoulinCores.Main
import MoulinCores.Proof.Ends
import MoulinCores.Proof.Engine.First.MoveCounts

/-! # Serac: the bounds at the standard's own game and at its lattice problems, and with questions on the end of each run -/
namespace MoulinCores.Main

theorem ends : Ends := MoulinCores.ends
theorem endCalls : EndCalls := MoulinCores.endCalls
theorem quantumEnds : QuantumEnds := quantumEnds_of quantumBound
theorem endsOnEngine : Run.EndsOnEngine := Run.endsOnEngine_of deployedBound
theorem endsOnEngineFirst : Run.First.EndsOnEngine := Run.First.endsOnEngine_of deployedFirst
theorem neverSpoils : Run.NeverSpoils := Run.neverSpoils_of programsGood
theorem heardOnEngine : Run.HeardOnEngine := Run.heardOnEngine_of programsGood SeedEngine.realizes joinedSecond joinedCounts
theorem heardCounts : Run.HeardCounts := Run.heardCounts
theorem moveCountsFirst : Run.First.MoveCounts := Run.First.moveCounts

end MoulinCores.Main
