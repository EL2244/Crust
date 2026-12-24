-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.All`.
import MoulinHelped.Adaptive.Static.Proof.Packed.AlgAll
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckAll
import MoulinHelped.Adaptive.Static.Proof.Packed.StopAlgCount
import MoulinHelped.Adaptive.Static.Proof.Packed.StopAlgFly
import MoulinHelped.Adaptive.Static.Proof.Packed.StopAlgMoved
import MoulinHelped.Adaptive.Static.Proof.Packed.StopChainAll
import MoulinHelped.Adaptive.Static.Proof.Soundness.Draws
import MoulinHelped.Adaptive.Static.Proof.Soundness.FamReply
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open MoulinHelped.Adaptive.Packed.Halt
theorem stops_of_facts (keeps : Keeps) (shifts : Shifts) (F : StopFacts) : CheckSound :=
  Stop.stops_of keeps (Stop.same F.stages) (Stop.chain (chain F)) (Stop.rare_of keeps (Stop.draws_of keeps shifts
    (Stop.familyP keeps (Stop.stays keeps badReads) (Stop.stepsP keeps))
    (Stop.familyQ keeps (Stop.stays keeps badReads) (Stop.stepsQ keeps)) F.stages (keptShifts F) (blindFly F) badReads
    (movedBad F) (counted F)))
theorem Packed.Halt.stopFacts : StopFacts :=
  ⟨sizes, shapes, stages, Packed.shifts sizes, (Check.held sizes).1⟩
theorem stops (keeps : Keeps) (shifts : Shifts) : CheckSound := stops_of_facts keeps shifts stopFacts
end MoulinHelped.Adaptive
