import Refine.Serac.Proof.Order.Read
import Refine.Serac.Proof.Profile
/-! # The claims on orders -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile Kind)
open Common (Bytes)

theorem orderOf_ok {p : Profile} {b : Bytes} {o : order.Order} (h : orderOf p b = .ok o) : Ordered p o ∧ body o = b := by
  unfold orderOf at h
  split at h
  · next e => cases h; exact e.choose_spec
  · cases h

theorem orders_holds : Orders := fun W => ⟨order_encode_spec W, fun p hs => ⟨fun _ _ => body_inj hs, fun b => order_decode_spec W p b hs⟩⟩

end Refine.Serac.Proof
