import Ml87.Glaze.Game.Honest.Main
import Ml87.Glaze.Game.Witness.Shown
import Ml87.Glaze.Game.Witness.ForgedWhole
import Ml87.Glaze.Game.Witness.OtherKey
/-! # Glaze at ML-DSA-87: the honest run, and controls -/
namespace Ml87.Glaze
open _root_.Glaze

theorem Honest.correct : Game.Correct := Game.Honest.correct
theorem Honest.runs : Game.Runs := Game.Honest.runs
theorem Honest.signsUnder : Game.SignsUnder := Game.Honest.signsUnder
theorem Honest.signsPrinted : Game.SignsPrinted := Game.Honest.signsPrinted
theorem Honest.signs : Game.Signs := Game.Honest.signs
theorem Honest.correct₂ : Game.Correct₂ := Game.Honest.correct₂
theorem Honest.runs₂ : Game.Runs₂ := Game.Honest.runs₂
theorem Honest.falseTotal : Game.FalseTotal := Game.Honest.falseTotal
theorem Honest.falseCaught : Game.FalseCaught := Game.Honest.falseCaught
theorem Honest.passRate : Game.PassRate := Game.Honest.passRate
theorem Honest.shiftPasses : Game.ShiftPasses := Game.Honest.shiftPasses
theorem Honest.runs₃ : Game.Runs₃ := Game.Honest.runs₃
theorem Honest.signs₃ : Game.Signs₃ := Game.Honest.signs₃
theorem Honest.correct₃ : Game.Correct₃ := Game.Honest.correct₃
theorem Honest.anyReplies : Game.AnyReplies := Game.Honest.anyReplies
theorem Witness.thresholdForges : Game.ThresholdForges := Game.Witness.thresholdForges
theorem Witness.thresholdAlone : Game.ThresholdAlone := Game.Witness.thresholdAlone
theorem Witness.laxForged : Game.LaxForged := Game.Witness.laxForged
theorem Witness.twiceShows : Game.TwiceShows := Game.Witness.twiceShows
theorem Witness.thresholdRecovers : Game.ThresholdRecovers := Game.Witness.thresholdRecovers
theorem Witness.laxForged₃ : Game.LaxForged₃ := Game.Witness.laxForged₃
theorem Witness.otherKeySigns : Game.OtherKeySigns := Game.Witness.otherKeySigns

end Ml87.Glaze
