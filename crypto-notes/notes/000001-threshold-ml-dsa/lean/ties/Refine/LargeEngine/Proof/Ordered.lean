import Refine.LargeEngine.Proof.Ordered.Classes
import Refine.LargeEngine.Proof.Ordered.Shown
namespace Refine.LargeEngine.Proof
open Places Refine.SeedEngine
theorem ordered_holds : Ordered := fun W P hP =>
  have : Fact Words64 := ⟨W⟩
  ⟨fun r => ⟨classes_spec P hP r, stage_spec P hP r, drawn_spec P hP.mass r⟩, dealt_by_spec P hP, fun s => ⟨sent_spec P hP.terms s, held_spec s⟩,
    stage_eq, fun s => ⟨shown_spec P hP s, listed_spec P hP s⟩⟩
end Refine.LargeEngine.Proof
