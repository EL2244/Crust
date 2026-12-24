import Moulin.Proof.Engine.FormStage
import MoulinUnaided.Carries.Proof.Engine.FormStageLate
import MoulinUnaided.Carries.Proof.Engine.FormStageZero
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)

theorem form_cC : Alike (gameC D j false false false) (formCC D j) := game_realC D j
theorem staged_zeroC : Alike (whole D j (stagedC 0)) (gameC D j true true true) := stage_zeroC D j
end Moulin.Engine.Hiding
