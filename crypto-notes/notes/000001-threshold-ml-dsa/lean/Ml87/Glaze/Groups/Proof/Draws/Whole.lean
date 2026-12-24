import Ml87.Glaze.Groups.Proof.Draws.Join
import Ml87.Glaze.Groups.Proof.Whole.Main
-- A copy of `Ml87.Glaze.Joined.Proof.Draws.Whole` for keys on small groups.
/-! # Corollary A1 over the ideal session: the theorems -/
namespace Glaze.Game.Joined

theorem sampledBoard : Sampled := sampled_of argues recastCounts
theorem withSamplers : WithSamplers := withSamplers_of sampledBoard earlyOrder early_late overBoard trialFigures
theorem withCode : WithCode := withCode_of sampledBoard earlyOrder early_late overBoard trialFigures listSound Pingo.Scores.Twist.specNearHaar figured Heavy.specifies

end Glaze.Game.Joined
