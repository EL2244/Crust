import MoulinMajority.Proof.Packed.StopAlgCount
import MoulinMajority.Proof.Packed.StopAlgFly
import MoulinMajority.Proof.Packed.StopAlgMoved
namespace MoulinMajority.Packed.Halt

theorem stopValues (F : StopFacts) : KeptShifts ∧ BlindFly ∧ BadReads ∧ MovedBad ∧ Counted :=
  ⟨keptShifts F, blindFly F, badReads, movedBad F, counted F⟩
end MoulinMajority.Packed.Halt
