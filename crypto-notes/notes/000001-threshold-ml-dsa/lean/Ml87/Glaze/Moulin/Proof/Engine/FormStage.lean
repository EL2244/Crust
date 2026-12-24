import Ml87.Glaze.Moulin.Proof.Engine.FormStageZero
-- A copy of `Moulin.Proof.Engine.FormStage`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)

theorem form_c : Alike (game D j false false false) (formC D j) := game_real D j
theorem staged_zero : Alike (whole D j (staged 0)) (game D j true true true) := stage_zero D j
end Moulin.Engine.Hiding
