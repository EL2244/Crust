import Glaze.Main
import Glaze.Witness.KeyCheck
import Glaze.Witness.OneView

/-! # The premises of the joined claims can be met -/
noncomputable section
namespace Glaze.Witness
open Glaze

/-- The premises of `CheckedRelease` hold for one signer at the row 8 of 8, with a challenge of 49 signs. -/
theorem checked_met : ∀ i : Fin 1, ((fun _ => rowRest) i).InRange ∧ ((fun _ => rowRest) i).Passes 49 44.76 0.016 ∧
    Admissible 49 44.76 ((fun _ => real challenge) i) :=
  fun _ => ⟨row_passes.1, row_passes.2.1, challenge_admissible.2.2⟩

/-- The premises of `ProvedTotal` hold on the scene with three cheaters, whose total lies in `[0, 3]` in a field of 7. -/
theorem proved_met : ∃ a : ℤ, alone.total 3 = (alone.entriesAt 3).coin + ∑ j ∈ alone.cheatersᶜ, alone.score j + a ∧
    (0 : ℝ) ≤ a ∧ (a : ℝ) ≤ 3 := by
  obtain ⟨a, h1, h2, h3⟩ := provedTotal' 4 _ _ _ _ _ alone 3 1 0 0 (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1)
    alone_meets.2.2.2.2.2 (fun j _ => ⟨zero_le_one, le_rfl, fun θ hθ => by
      rcases hθ with rfl | rfl
      · exact ⟨0, 0, by simp, le_rfl, zero_le_one, by simp⟩
      · exact ⟨1, 1, by simp, zero_le_one, le_rfl, by simp⟩⟩)
  refine ⟨a, h1, ?_, ?_⟩
  · simpa [excess] using h2
  · have c : alone.cheaters.card = 3 := alone_meets.1
    simpa [excess, c] using h3

end Glaze.Witness
