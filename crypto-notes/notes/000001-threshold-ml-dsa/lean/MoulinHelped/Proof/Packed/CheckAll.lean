import MoulinHelped.Proof.Packed.CheckChange
import MoulinHelped.Proof.Packed.CheckSum
noncomputable section
namespace MoulinHelped.Packed.Check

theorem held (hs : Sizes) : Weighed ∧ Complete ∧ Changes ∧ Summed :=
  ⟨weighed hs roots0 rounds, complete hs metGap rounds, changes hs moves, summed hs added⟩
end MoulinHelped.Packed.Check
