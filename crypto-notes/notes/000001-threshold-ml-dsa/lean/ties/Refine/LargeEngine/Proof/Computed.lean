import Refine.LargeEngine.Proof.Computed.Form
import Refine.LargeEngine.Proof.Computed.Derive
namespace Refine.LargeEngine.Proof
open Places Refine.SeedEngine
theorem computed_holds : Computed := ⟨fun H _ _ => form_spec H, fun W => have : Fact Words64 := ⟨W⟩; derive_spec⟩
end Refine.LargeEngine.Proof
