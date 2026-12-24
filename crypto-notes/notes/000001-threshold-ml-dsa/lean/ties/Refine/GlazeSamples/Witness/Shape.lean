import Refine.GlazeSamples.Statement.Shape
/-! # The reading of a shape is met -/
namespace Refine.GlazeSamples.Shape
open Aeneas Aeneas.Std Rust glaze_lasting_samples
open GlazeLasting.Setup (Ask)

/-- **Each request in range has a shape**, and some bytes hold a message with counters. -/
theorem met : (∀ a : Ask, a.Fits → ∃ s, ShapeIs s a) ∧ ∃ y, span 15 0 1 y 0 = some (2, 2 + linked 15 0 1 + 3) := by
  refine ⟨fun a h => ?_, [3, 0] ++ List.replicate (linked 15 0 1 + 3) 0, ?_⟩
  · obtain ⟨_, _, _, _⟩ := id h
    exact ⟨⟨params.Form.SAMPLES, Usize.ofNatCore a.T (by scalar_tac), Usize.ofNatCore a.N (by scalar_tac)⟩, rfl, by simp, by simp, h⟩
  · have g : ¬ GlazeLasting.Setup.Grows 0 1 := by simp [GlazeLasting.Setup.Grows]
    unfold span GlazeLasting.Setup.proves
    generalize linked 15 0 1 = n
    simp [g, number, Nat.ofDigits]; omega

end Refine.GlazeSamples.Shape
