import Refine.Frazil.Proof.Garble.Base.Hashes
/-! # The walk and the sizes of messages on an attempt -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)
variable [X : Ext]

theorem walks_holds : Walks := fun W _ h => ⟨walk_new_spec W h, fun _ hw v => ⟨end_spec h hw v, fun t ht hv => share_spec h hw t v ht hv⟩,
  terms_bytes_spec h, fun τ a j hτ ha hj => spec_mono (garble_bytes_spec W h τ a j hτ ha hj) fun _ e => ⟨e, e ▸ h.sent_lt _ _ _⟩⟩

end Refine.Frazil.Proof
