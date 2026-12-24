import Refine.LargeEngine.Proof.Weighs.Unknowns
import Refine.LargeEngine.Proof.Weighs.Weights
/-! # Unknowns, weights and readers -/
namespace Refine.LargeEngine.Proof
open Frames
theorem weighs_holds : Weighs := fun _ _ _ t v => ⟨fun κ => slots_spec κ t, fun _ last y h => unknowns_spec v
  (h.elim tame_of fun h => ⟨fun _ => ⟨_, .inr rfl, h⟩, by rcases h with rfl | rfl <;> simp⟩) last y,
  fun ne => ⟨weights_spec v ne, all_weights_spec v ne, reader_spec v ne⟩⟩
end Refine.LargeEngine.Proof
