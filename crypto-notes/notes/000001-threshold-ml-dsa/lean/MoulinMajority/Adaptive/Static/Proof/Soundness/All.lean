-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.All`.
import MoulinMajority.Adaptive.Static.Proof.Packed.AlgAll
import MoulinMajority.Adaptive.Static.Proof.Packed.CheckAll
import MoulinMajority.Adaptive.Static.Proof.Packed.StopAlgCount
import MoulinMajority.Adaptive.Static.Proof.Packed.StopAlgFly
import MoulinMajority.Adaptive.Static.Proof.Packed.StopAlgMoved
import MoulinMajority.Adaptive.Static.Proof.Packed.StopChainAll
import MoulinMajority.Adaptive.Static.Proof.Soundness.Draws
import MoulinMajority.Adaptive.Static.Proof.Soundness.FamReply
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open MoulinMajority.Adaptive.Packed.Halt
theorem stops_of_facts (keeps : Keeps) (shifts : Shifts) (F : StopFacts) : CheckSound :=
  Stop.stops_of keeps (Stop.same F.stages) (Stop.chain (chain F)) (Stop.rare_of keeps (Stop.draws_of keeps shifts
    (Stop.familyP keeps (Stop.stays keeps badReads) (Stop.stepsP keeps))
    (Stop.familyQ keeps (Stop.stays keeps badReads) (Stop.stepsQ keeps)) F.stages (keptShifts F) (blindFly F) badReads
    (movedBad F) (counted F)))
theorem Packed.Halt.stopFacts : StopFacts :=
  ⟨sizes, shapes, stages, Packed.shifts sizes, (Check.held sizes).1⟩
theorem stops (keeps : Keeps) (shifts : Shifts) : CheckSound := stops_of_facts keeps shifts stopFacts
end MoulinMajority.Adaptive
