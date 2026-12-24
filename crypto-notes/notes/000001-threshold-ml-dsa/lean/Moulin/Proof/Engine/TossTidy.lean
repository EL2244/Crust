import Moulin.Proof.Engine.TossTidyStep
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {w w' : World G}

theorem World.Tidy.moves {x : Move F} (h : w.Tidy ρ) (hm : Moves ρ s (real ρ s) x w w') : w'.Tidy ρ := h.moves' hm
theorem Reach.tidy (h : Reach ρ s (real (F := F) ρ s) w) : w.Tidy ρ := by
  induction h with
  | empty h => exact tidy_empty h
  | step _ hm ih => exact ih.moves hm
end Moulin.Engine
