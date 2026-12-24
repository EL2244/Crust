import Refine.Frazil.Proof.View.Digests
import Refine.Frazil.Proof.View.Pick
import Refine.Frazil.Proof.View.Joined
/-! # The claims on view.rs -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.key (Group)
open Common (Bytes Mat Vec)
open Refine.Mldsa (read Gives)
open _root_.Moulin (Digits phase)
variable [X : Ext]

theorem digests_holds : Digests := fun w =>
  ⟨fun x n out hn ho => spec_mono (name_put_spec x n out w hn ho) fun _ h => h.1,
   fun p hp => ⟨key_bytes_spec p, body_bytes_on p w hp, head_bytes_on p w hp⟩, attempt_spec, fun g S μ coin l hl => list_spec g S μ coin l w hl,
   fun r x out h ho => spec_mono (challenge_spec r x out w h ho) fun _ h => h.1,
   fun d ch i j a b => ⟨step_spec d i a b, chain_start_spec d j a, kept_spec ch a, rejected_spec ch a,
     spec_mono (lock_spec d i j a b) fun _ h => h.1, spec_mono (wrap_spec d i ch b) fun _ h => h.1, fun p index => formed_spec p d index,
     fun on kit ha => spec_mono (sealed_lock_spec w on kit d i j a b ha) fun _ h => h.1, fun key => tag_spec key ch d i j⟩⟩
theorem picks_holds : Picks := fun _ hX g hg =>
  ⟨offsets_spec hX g hg, times_spec g hg, phases_spec, fun t μ d₁ κ i w W y => picked_spec hX g hg t μ d₁ κ i w W y,
   fun s j => lane_weight_on g.profile s j hg.row⟩

end Refine.Frazil.Proof
