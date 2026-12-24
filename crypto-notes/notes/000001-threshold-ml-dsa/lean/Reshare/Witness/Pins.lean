import Reshare.Witness.Mask
import Reshare.Witness.Erase

/-! Statements that fix what the reader sees and that a place can be given up, so that a weaker model is noticed. -/

namespace Reshare.Pins
open Shift Shift.Witness

/-- A read shows the point of each dealer of the run that made the sharing, and the polynomial that the place dealt. -/
theorem read_shows (s : ZMod 5) (ω : Coins plan) :
    (view plan s ω (⟨1, by decide⟩, 2)).2.1 ⟨0, by decide⟩ 1 = point plan s ω ⟨0, by decide⟩ 1 2 ∧
    (view plan s ω (⟨0, by decide⟩, 1)).2.2 ⟨0, by decide⟩ = ω.2 ⟨0, by decide⟩ 1 := by
  constructor <;> simp only [view] <;> exact if_pos (by decide)

/-- Under an opened mask it shows the point of the mask, the polynomial and the mask. -/
theorem read_shows_mask (s : ZMod 5) (ω : Coins plan) (m : Mask.Table plan) :
    (Mask.view plan s ω m (⟨1, by decide⟩, 2)).1.2.1 ⟨0, by decide⟩ 1 =
      m ⟨0, by decide⟩ 1 + poly (ω.2 ⟨0, by decide⟩ 1) (plan.x 2) ∧
    (Mask.view plan s ω m (⟨0, by decide⟩, 1)).1.2.2 ⟨0, by decide⟩ = ω.2 ⟨0, by decide⟩ 1 ∧
    (Mask.view plan s ω m (⟨0, by decide⟩, 1)).2 ⟨0, by decide⟩ = m ⟨0, by decide⟩ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Mask.view] <;> exact if_pos (by decide)

open Erase Erase.Witness in
/-- A place that has stored can be given up before its echo, and not after it. -/
theorem give_up : (run setup true (start 0) [.compute 1 1, .store 1 1, .drop 1 1]).map counts = some [3, 0, 0, 0, 0, 0] ∧
    (run setup true (start 0) [.compute 1 1, .store 1 1, .echo 1 1, .drop 1 1]).isNone = true := by decide

end Reshare.Pins
