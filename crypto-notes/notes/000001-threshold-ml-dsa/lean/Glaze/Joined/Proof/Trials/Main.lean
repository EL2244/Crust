import Glaze.Joined.Proof.Trials.Ideally
import Glaze.Joined.Proof.Trials.Sound
/-! # The test of shortness: the theorems -/
namespace Glaze.Game.Joined
theorem testSound : TestSound := Trials.testSound
theorem oneFraction : OneFraction := Trials.oneFraction
theorem seventhPasses : SeventhPasses := Trials.seventhPasses
theorem oneTrial : OneTrial := Trials.oneTrial
theorem maskSpread : MaskSpread := Trials.maskSpread
theorem trialFigures : TrialFigures := Trials.trialFigures
theorem ideally : Ideally := Trials.ideally
theorem recastCounts : RecastCounts := Trials.recastCounts
end Glaze.Game.Joined
