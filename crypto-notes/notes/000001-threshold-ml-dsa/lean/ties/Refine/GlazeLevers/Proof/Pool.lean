import Refine.GlazeLevers.Proof.Pool.Requests
import Refine.GlazeLevers.Proof.Pool.Start
import Refine.GlazeLevers.Proof.Pool.Take
/-! # The claims on a pool -/
namespace Refine.GlazeLevers.Pool
theorem claim : Claim := fun w _ _ => ⟨fun K ν last y ly h d hl on hk => take_runs w h hl K ν last y ly d on hk, fun h o hl => multiply_runs w h hl o⟩
end Refine.GlazeLevers.Pool
