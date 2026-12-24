import MoulinMajority.Proof.Packed.CheckChange
import MoulinMajority.Proof.Packed.CheckSum
noncomputable section
namespace MoulinMajority.Packed.Check

theorem held (hs : Sizes) : Weighed ∧ Complete ∧ Changes ∧ Summed :=
  ⟨weighed hs roots0 rounds, complete hs metGap rounds, changes hs moves, summed hs added⟩
end MoulinMajority.Packed.Check
