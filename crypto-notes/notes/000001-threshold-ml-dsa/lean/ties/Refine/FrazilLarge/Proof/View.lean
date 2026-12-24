import Refine.FrazilLarge.Proof.View.Digests
import Refine.FrazilLarge.Proof.View.Pick
import Refine.FrazilLarge.Proof.View.Weights
import Refine.FrazilLarge.Proof.View.Points
/-! # The claims on view.rs -/
namespace Refine.FrazilLarge
open Aeneas.Std.WP View

theorem digests_holds : Digests := fun W =>
  ⟨fun x n hn => spec_mono (name_bytes_spec x n hn) fun _ h => h.1, fun p hp => ⟨body_bytes_spec p W hp, given_spec p hp⟩, attempt_spec,
   fun g S μ coin l hl => list_spec g S μ coin l W hl, fun d κ l x hl hx => number_spec d κ l x hx W hl,
   fun d ch i j a b => ⟨release_spec d i a, View.chain_spec d j a, next_spec ch a, spec_mono (wrap_spec d j a b) fun _ h => h.1,
     spec_mono (lock_spec d i j a b) fun _ h => h.1, spec_mono (hide_spec d i j ch b) fun _ h => h.1⟩⟩
theorem picks_holds [X : frazil.Ext] : Picks := fun hX =>
  ⟨phases_spec, fun g hg => ⟨offsets_spec hX g hg, times_spec g hg, fun t μ d₁ κ i w y => picked_spec hX g hg t μ d₁ κ i w y⟩⟩
theorem weights_holds : Weights := fun B _ _ e p hp P hP => ⟨nodes_spec B p hp P hP, weights_spec B e p hp P hP⟩
theorem points_holds : Points := fun W =>
  have : Fact Refine.SeedEngine.Words64 := ⟨W⟩
  ⟨readers_spec, fun b _ => theta_reads b, fun a => ⟨pointIn_elem a, trace_spec a, put_point_spec a⟩, take_point_spec,
   fun y b => ⟨pointOf_bytes y b, pointBytes_length y⟩, combine_spec⟩

end Refine.FrazilLarge
