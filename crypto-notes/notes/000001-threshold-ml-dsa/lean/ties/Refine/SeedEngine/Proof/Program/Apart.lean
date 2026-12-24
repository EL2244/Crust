import Refine.SeedEngine.Proof.Program.Outside
import Refine.SeedEngine.Proof.Program.Placing
/-! # Programs of sources alone -/
namespace Refine.SeedEngine.Batch.Build

theorem apart_holds : Apart := fun W _ _ h => ⟨Code.outside_eq W h, fun _ e => ⟨(outside_ok h e).1, (outside_ok h e).2, by
  unfold outside at e
  split at e
  · exact Option.some.inj e ▸ ⟨(Code.even_of h).covered, rfl⟩
  · cases e⟩⟩

end Refine.SeedEngine.Batch.Build
