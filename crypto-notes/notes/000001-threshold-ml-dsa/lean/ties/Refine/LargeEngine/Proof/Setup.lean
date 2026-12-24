import Refine.LargeEngine.Proof.Setup.Finish
import Refine.LargeEngine.Proof.Setup.Relay
import Refine.LargeEngine.Proof.Groups
/-! The claims on the two set-ups. -/
namespace Refine.LargeEngine
open Refine.SeedEngine Proof.Setup

theorem paired_holds : Paired := fun w _ _ K =>
  have : Fact Words64 := ⟨w⟩
  ⟨K.key, holders_spec, new_spec K, fun _ _ b H => ⟨step_spec K H b, finish_spec H b⟩, relay_spec⟩
theorem joined3_holds : Joined3 := joined3

end Refine.LargeEngine
