-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.All`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.All
import MoulinMajority.Adaptive.Static.Proof.Packed.SumTop
import MoulinMajority.Adaptive.Static.Proof.Programs.All
import MoulinMajority.Adaptive.Static.Proof.Simulation.Cut
import MoulinMajority.Adaptive.Static.Proof.Simulation.FirstBatchAll
import MoulinMajority.Adaptive.Static.Proof.Simulation.FirstHand
import MoulinMajority.Adaptive.Static.Proof.Simulation.FirstMake
import MoulinMajority.Adaptive.Static.Proof.Simulation.HandAll
import MoulinMajority.Adaptive.Static.Proof.Simulation.LinkTop
import MoulinMajority.Adaptive.Static.Proof.Simulation.LinkWave
import MoulinMajority.Adaptive.Static.Proof.Simulation.LinkWins
import MoulinMajority.Adaptive.Static.Proof.Simulation.Roll
import MoulinMajority.Adaptive.Static.Proof.Simulation.WellAll
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive

theorem fronts_holds : Fronts := fronts_of keeps planned
theorem firsts_holds : Firsts := firsts_of passed planned
theorem enters_holds : Enters := enters_of passed planned
theorem kept_holds : Kept' := kept_of keeps planned firsts_holds enters_holds
theorem handsSplit_holds : HandsSplit := handsSplit_of parts fronts_holds firsts_holds enters_holds truth kept_holds
theorem upper_of_firsts (make : FirstMake) (batch : FirstBatch) (hand : FirstHand) : Simulation :=
  upper_of unrolls cuts handsSplit_holds (wides_of keeps planned) (Round.sums_of keeps planned passed) (links_of parts fronts_holds firsts_holds enters_holds truth
    kept_holds (says_of enters_holds) (stores_of enters_holds) befores make batch hand wins)
theorem upper_holds : Simulation := upper_of_firsts firstMake firstBatch firstHand
end MoulinMajority.Adaptive
