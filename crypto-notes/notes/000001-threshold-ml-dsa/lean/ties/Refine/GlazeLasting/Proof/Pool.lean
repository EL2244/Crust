import Refine.GlazeLasting.Proof.Pool.Requests
import Refine.GlazeLasting.Proof.Pool.Start
import Refine.GlazeLasting.Proof.Pool.Take
/-! # The claims on a pool -/
namespace Refine.GlazeLasting.Pool
theorem claim : Claim := fun w _ _ => ⟨fun K ν last y h d hl on hk => take_runs w h hl K ν last y d on hk, fun h o hl => multiply_runs w h hl o⟩
theorem requests_claim : RequestsClaim := fun w _ _ => requests w
theorem starts_claim : StartsClaim := fun w _ _ _ _ => starts w
end Refine.GlazeLasting.Pool
