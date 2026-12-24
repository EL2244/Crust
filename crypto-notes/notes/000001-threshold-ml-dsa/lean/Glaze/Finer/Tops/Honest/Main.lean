import Glaze.Finer.Game.Honest.Main
import Glaze.Finer.Game.Witness.Shown
import Glaze.Finer.Game.Witness.ForgedWhole
import Glaze.Finer.Game.Witness.OtherKey
/-! # Glaze at ML-DSA-65 with cells of 11 bits: the honest run, and controls -/
namespace Glaze.Finer
open _root_.Glaze

theorem Honest.correct : _root_.Glaze.Game.Correct := _root_.Glaze.Game.Honest.correct
theorem Honest.runs : _root_.Glaze.Game.Runs := _root_.Glaze.Game.Honest.runs
theorem Honest.signsUnder : _root_.Glaze.Game.SignsUnder := _root_.Glaze.Game.Honest.signsUnder
theorem Honest.signsPrinted : _root_.Glaze.Game.SignsPrinted := _root_.Glaze.Game.Honest.signsPrinted
theorem Honest.signs : _root_.Glaze.Game.Signs := _root_.Glaze.Game.Honest.signs
theorem Honest.correct₂ : _root_.Glaze.Game.Correct₂ := _root_.Glaze.Game.Honest.correct₂
theorem Honest.runs₂ : _root_.Glaze.Game.Runs₂ := _root_.Glaze.Game.Honest.runs₂
theorem Honest.falseTotal : _root_.Glaze.Game.FalseTotal := _root_.Glaze.Game.Honest.falseTotal
theorem Honest.falseCaught : _root_.Glaze.Game.FalseCaught := _root_.Glaze.Game.Honest.falseCaught
theorem Honest.passRate : _root_.Glaze.Game.PassRate := _root_.Glaze.Game.Honest.passRate
theorem Honest.shiftPasses : _root_.Glaze.Game.ShiftPasses := _root_.Glaze.Game.Honest.shiftPasses
theorem Honest.runs₃ : _root_.Glaze.Game.Runs₃ := _root_.Glaze.Game.Honest.runs₃
theorem Honest.signs₃ : _root_.Glaze.Game.Signs₃ := _root_.Glaze.Game.Honest.signs₃
theorem Honest.correct₃ : _root_.Glaze.Game.Correct₃ := _root_.Glaze.Game.Honest.correct₃
theorem Honest.anyReplies : _root_.Glaze.Game.AnyReplies := _root_.Glaze.Game.Honest.anyReplies
theorem Witness.thresholdForges : _root_.Glaze.Game.ThresholdForges := _root_.Glaze.Game.Witness.thresholdForges
theorem Witness.thresholdAlone : _root_.Glaze.Game.ThresholdAlone := _root_.Glaze.Game.Witness.thresholdAlone
theorem Witness.laxForged : _root_.Glaze.Game.LaxForged := _root_.Glaze.Game.Witness.laxForged
theorem Witness.twiceShows : _root_.Glaze.Game.TwiceShows := _root_.Glaze.Game.Witness.twiceShows
theorem Witness.thresholdRecovers : _root_.Glaze.Game.ThresholdRecovers := _root_.Glaze.Game.Witness.thresholdRecovers
theorem Witness.laxForged₃ : _root_.Glaze.Game.LaxForged₃ := _root_.Glaze.Game.Witness.laxForged₃
theorem Witness.otherKeySigns : _root_.Glaze.Game.OtherKeySigns := _root_.Glaze.Game.Witness.otherKeySigns

end Glaze.Finer
