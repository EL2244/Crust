import Ml87.Glaze.Centred.Game.Proof.Honest.Caught
import Ml87.Glaze.Centred.Game.Proof.Honest.Passing
import Ml87.Glaze.Centred.Game.Proof.Honest.Whole
import Ml87.Glaze.Centred.Game.Proof.Honest.Printed
-- A copy of `Glaze.Centred.Game.Honest.Main` at the constants of ML-DSA-87.
/-! # Glaze: the honest run -/
namespace Glaze.Game.Honest

theorem correct : Correct := Run.correct
theorem runs : Runs := Run.runs
theorem signsUnder : SignsUnder := signsUnder_of runs correct
theorem signsPrinted : SignsPrinted := signsPrinted_from runs correct
theorem signs : Signs := signs_of runs correct
theorem correct₂ : Correct₂ := Run.correct₂
theorem runs₂ : Runs₂ := Run.runs₂
theorem falseTotal : FalseTotal := Run.falseTotal
theorem falseCaught : FalseCaught := Run.falseCaught
theorem passRate : PassRate := Run.passRate
theorem shiftPasses : ShiftPasses := Run.shiftPasses
theorem runs₃ : Runs₃ := Run.runs₃
theorem signs₃ : Signs₃ := Run.signs₃
theorem correct₃ : Correct₃ := Run.correct₃
theorem anyReplies : AnyReplies := Run.anyReplies

end Glaze.Game.Honest
