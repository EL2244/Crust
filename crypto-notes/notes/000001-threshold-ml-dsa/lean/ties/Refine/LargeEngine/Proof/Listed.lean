import Refine.LargeEngine.Proof.Supply.Listing
namespace Refine.LargeEngine.Proof
open Supply
theorem listed_holds : Listed := fun B ρ L t count first me hp hme =>
  have : Laws B (Pool.mk t ρ count.val first.val).ρ := L
  ⟨fun _ _ _ => read_spec B hp count first me rfl rfl hme, fun _ _ _ _ _ _ _ _ _ a => list_spec B hp me hme a⟩
end Refine.LargeEngine.Proof
