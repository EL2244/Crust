import Ml87.Glaze.Groups.Proof.Trials.Ideally
import Ml87.Glaze.Groups.Proof.Trials.Sound
-- A copy of `Ml87.Glaze.Joined.Proof.Trials.Main` for keys on small groups.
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
