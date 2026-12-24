import Moulin.Proof.Engine.FormStageZero
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)

theorem form_c : Alike (game D j false false false) (formC D j) := game_real D j
theorem staged_zero : Alike (whole D j (staged 0)) (game D j true true true) := stage_zero D j
end Moulin.Engine.Hiding
