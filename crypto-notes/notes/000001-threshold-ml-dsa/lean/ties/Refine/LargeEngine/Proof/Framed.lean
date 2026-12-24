import Refine.LargeEngine.Proof.Framed.New
/-! # A frame is that of specs/large-engine.md -/
namespace Refine.LargeEngine.Proof
theorem framed_holds : Framed := fun W _ _ _ start ok h => have : Fact _ := ⟨W⟩; Frames.frame_new ok h start rfl
end Refine.LargeEngine.Proof
