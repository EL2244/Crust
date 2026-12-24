import Refine.FrazilLarge.Proof.Coordinator.Drops
import Refine.FrazilLarge.Proof.Coordinator.Requests
import Refine.FrazilLarge.Proof.Coordinator.Fields
import Refine.FrazilLarge.Proof.Coordinator.Round
/-! # The claims on the coordinator -/
namespace Refine.FrazilLarge.Desk
open Aeneas.Std.WP frazil_large

theorem fields_holds [X : frazil.Ext] : Fields := ⟨board_inj, fun hX =>
  have : Fact Refine.SeedEngine.Words64 := ⟨hX.words⟩
  ⟨new_spec hX, fun c h => ⟨reschedule_spec h, by simp [coordinator.Coordinator.free, board, Rust.nats, Aeneas.Std.Array.make], seat_spec h, load_spec h,
    ask_spec h, discard_spec h⟩⟩⟩
theorem batches_holds [X : frazil.Ext] : Batches := batches
theorem drops_holds [X : frazil.Ext] : Drops := fun hX _ h small =>
  have : Fact Refine.SeedEngine.Words64 := ⟨hX.words⟩
  ⟨spec_mono (abandon_spec h small.room) fun _ k => k.1, fun γ => spec_mono (unload_spec h small.room γ) fun _ k => k.1,
    fun l => spec_mono (prune_spec h small.room l) fun _ k => k.1⟩
theorem signing_holds [X : frazil.Ext] : Signing := fun hX _ h small =>
  have : Fact Refine.SeedEngine.Words64 := ⟨hX.words⟩
  ⟨resume_spec h small.room, begin_spec h small.room, round_spec hX h small⟩

end Refine.FrazilLarge.Desk
