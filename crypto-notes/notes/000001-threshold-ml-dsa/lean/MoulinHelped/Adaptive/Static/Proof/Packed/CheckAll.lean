-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.CheckAll`.
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckChange
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckSum
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Check
open MoulinHelped.Packed MoulinHelped.Packed.Check

theorem held (hs : Sizes) : Weighed ∧ Complete ∧ Changes ∧ Summed :=
  ⟨weighed hs roots0 rounds, complete hs metGap rounds, changes hs moves, summed hs added⟩
end MoulinHelped.Adaptive.Packed.Check
