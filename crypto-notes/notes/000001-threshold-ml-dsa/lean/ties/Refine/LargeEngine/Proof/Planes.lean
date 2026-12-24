import Refine.LargeEngine.Proof.Planes.Loops
/-! # Planes -/
namespace Refine.LargeEngine.Proof
open Refine.LargeEngine.Proof.Planes
theorem onPlanes_holds : OnPlanes := fun B _ _ => ⟨new_spec B, decode_spec B, fun x g hx => ⟨hx.count ▸ words_spec B x,
  fun c h => ⟨plane_spec B x g hx c h, plane_mut_spec B x g hx c h⟩, rows_spec B x g hx, part_spec B x g hx, encode_spec B x g hx,
  fun y h hy => ⟨add_scaled_spec B x g hx y h hy, add_at_spec B x g hx y h hy⟩⟩⟩
end Refine.LargeEngine.Proof
