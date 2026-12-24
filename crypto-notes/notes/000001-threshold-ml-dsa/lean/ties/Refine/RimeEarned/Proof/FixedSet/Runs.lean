import Refine.RimeEarned.Proof.FixedSet.Keygen.Certify
import Refine.RimeEarned.Proof.FixedSet.Bounds.Tiled
/-! # The claims on key generation -/
namespace Refine.RimeEarned.FixedSet
open Keygen
theorem generates_all : Generates := fun φ C =>
  ⟨runs φ, start_spec C, fun _ _ b h => reply_spec C h b, fun _ _ => Keygen.samples_spec, fun _ _ a e h => part_spec' C h a e,
    fun _ _ v _ h hv hρ => finish_spec C h v hv hρ, Certify.tiled φ, new_relay C, fun _ _ j b h => takes_spec C h j b,
    fun _ _ v h => round_spec C h v,
    fun _ _ v h => finish_relay C h v, guard_refuses, search_refuses, waiting_any C⟩
end Refine.RimeEarned.FixedSet
