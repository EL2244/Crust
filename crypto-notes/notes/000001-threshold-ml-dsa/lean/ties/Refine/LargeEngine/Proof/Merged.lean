import Refine.LargeEngine.Proof.Supply.Merge
namespace Refine.LargeEngine.Proof
open Supply
theorem merged_holds : Merged := fun H ρ L t _ count first groups hp sound use =>
  have : HeldLaws H (Pool.mk t ρ count.val first.val).ρ := L
  ⟨merge_new H hp _ use count first rfl rfl groups, fun _ _ hm => ⟨merge_end H hp sound hm, merge_take H hp sound use hm⟩⟩
end Refine.LargeEngine.Proof
