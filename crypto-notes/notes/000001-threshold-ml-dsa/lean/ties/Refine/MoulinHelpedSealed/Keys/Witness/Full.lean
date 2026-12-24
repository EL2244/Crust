import Refine.MoulinHelpedSealed.Keys.Witness.Met
import MoulinHelped.Sealed.OnBytes.Keys.Witness.FullProof
/-! # The premises at the size of the figures -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Keys
open Classical Finset Common Common.Threshold MoulinHelped
open MoulinHelped.Sealed.OnBytes.Keys MoulinHelped.Sealed.OnBytes.Keys.Making
open Refine.Helped (Laid)
set_option exponentiation.threshold 2100
def full59 : MoulinHelped.Setup := { Sizes.full with maxRuns := 2 ^ 66 }
theorem full59_on : full59.members 0 = univ := Sizes.full_all
theorem full59_laid : Laid full59 := ⟨Sizes.full_ok, fun ρ => by
  by_cases h : ρ = 0
  · rw [h, full59_on]; decide +kernel
  · have : full59.members ρ = ∅ := eq_empty_of_forall_notMem fun _ m => h (mem_filter.1 m).2.symm
    rw [this]; simp⟩
theorem fullMet : FullMet := fun wide => ⟨full59, site, Refine.Helped.Witness.scheme, ⟨full59_laid, rfl, Refine.Helped.Witness.sized, fun _ => List.length_replicate, wide⟩,
  rfl, full59_on, rfl, rfl, by decide +kernel, rfl,
  ⟨⟨Sizes.full_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, full59, Sizes.full]⟩, by norm_num [own, full59, Sizes.full]⟩⟩
end Refine.MoulinHelpedSealed.Keys
