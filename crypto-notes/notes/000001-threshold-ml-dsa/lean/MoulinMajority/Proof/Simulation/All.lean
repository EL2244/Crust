import MoulinMajority.Proof.Invariants.All
import MoulinMajority.Proof.Packed.SumTop
import MoulinMajority.Proof.Programs.All
import MoulinMajority.Proof.Simulation.Cut
import MoulinMajority.Proof.Simulation.FirstBatchAll
import MoulinMajority.Proof.Simulation.FirstHand
import MoulinMajority.Proof.Simulation.FirstMake
import MoulinMajority.Proof.Simulation.HandAll
import MoulinMajority.Proof.Simulation.LinkTop
import MoulinMajority.Proof.Simulation.LinkWave
import MoulinMajority.Proof.Simulation.LinkWins
import MoulinMajority.Proof.Simulation.Roll
import MoulinMajority.Proof.Simulation.WellAll
noncomputable section
namespace MoulinMajority

theorem fronts_holds : Fronts := fronts_of keeps planned
theorem firsts_holds : Firsts := firsts_of passed planned
theorem enters_holds : Enters := enters_of passed planned
theorem kept_holds : Kept' := kept_of keeps planned firsts_holds enters_holds
theorem handsSplit_holds : HandsSplit := handsSplit_of parts fronts_holds firsts_holds enters_holds truth kept_holds
theorem upper_of_firsts (make : FirstMake) (batch : FirstBatch) (hand : FirstHand) : Simulation :=
  upper_of unrolls cuts handsSplit_holds (wides_of keeps planned) (Round.sums_of keeps planned passed) (links_of parts fronts_holds firsts_holds enters_holds truth
    kept_holds (says_of enters_holds) (stores_of enters_holds) befores make batch hand wins)
theorem upper_holds : Simulation := upper_of_firsts firstMake firstBatch firstHand
end MoulinMajority
