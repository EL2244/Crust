import MoulinHelped.Proof.Packed.StopAlgCount
import MoulinHelped.Proof.Packed.StopAlgFly
import MoulinHelped.Proof.Packed.StopAlgMoved
namespace MoulinHelped.Packed.Halt

theorem stopValues (F : StopFacts) : KeptShifts ∧ BlindFly ∧ BadReads ∧ MovedBad ∧ Counted :=
  ⟨keptShifts F, blindFly F, badReads, movedBad F, counted F⟩
end MoulinHelped.Packed.Halt
