import Refine.LargeEngine.Proof.Groups.Steps
import Refine.LargeEngine.Proof.Groups.Relay
/-! The claim on keys of three. -/
namespace Refine.LargeEngine
open Refine.SeedEngine Proof.Threes

theorem joined3 : Joined3 := fun w =>
  have : Fact Words64 := ⟨w⟩
  ⟨fun k s => ⟨new_part k s, new_spec k s⟩, fun s x b H => ⟨step_spec s x b H, finish_spec s x b H⟩, relay_spec⟩

end Refine.LargeEngine
