import Refine.LargeEngine.Proof.Fitted.New
/-! # A fit holds the maps of its frame, and completes a word -/
namespace Refine.LargeEngine.Proof
theorem fitted_holds : Fitted := fun _ _ _ _ ok h => ⟨Frames.fit_new ok h, fun _ _ _ _ _ count hf => Frames.complete_spec ok h hf count⟩
end Refine.LargeEngine.Proof
