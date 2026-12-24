-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.CheckAll`.
import MoulinMajority.Adaptive.Static.Proof.Packed.CheckChange
import MoulinMajority.Adaptive.Static.Proof.Packed.CheckSum
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed.Check

theorem held (hs : Sizes) : Weighed ∧ Complete ∧ Changes ∧ Summed :=
  ⟨weighed hs roots0 rounds, complete hs metGap rounds, changes hs moves, summed hs added⟩
end MoulinMajority.Adaptive.Packed.Check
