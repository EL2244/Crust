import Refine.Graupel.Proof.CoordFinish
/-! # Steps of the coordinator -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting)
theorem prepares : C.Prepares := Coord.prepares C
theorem signs (V : Bytes → Bytes → Seed → Vec 5 ℤ → Vec 6 (ZMod 16) → Option Bytes) : C.Signs V :=
  ⟨Coord.unused_spec C, Coord.request_formatted_spec C, Coord.request_spec C, Coord.request_key_file_spec C,
    Coord.refusal_spec C, ⟨fun st => by simp [coordinator.Requested.abandon], fun st => by simp [coordinator.Picked.abandon],
      fun st => by simp [coordinator.Returned.abandon]⟩, Coord.list_openers_spec C, Coord.return_v_spec C, Coord.responses_spec C,
    Coord.finish_spec C V⟩
end Refine.Graupel
