import Refine.LargeEngine.Proof.OnCheck.Calls
/-! # The calls of the check -/
namespace Refine.LargeEngine
open Checks

theorem onCheck_holds : OnCheck := fun W P d pts me hP hd hs hm =>
  have : Fact SeedEngine.Words64 := ⟨W⟩
  have G : Ground P d pts me := ⟨hP, hd, hs, hm⟩
  ⟨fun g without _ e => new_spec G g without e, fun _ _ _ _ h => ⟨level_spec G h, fun s _ _ _ _ a b e => take_spec G h s a b e,
    fun _ _ e => form_spec G h e, open_spec G h, fun _ _ a b => blind_spec G h a b, fun _ _ _ _ a b c e => passes_spec G h a b c e⟩⟩

end Refine.LargeEngine
