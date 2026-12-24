import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Top
import Ml87.Glaze.Groups.Proof.Board
import Ml87.Glaze.Groups.Proof.Check.Main
import Ml87.Glaze.Groups.Proof.Early.Main
import Ml87.Glaze.Groups.Proof.Heavy.Main
import Ml87.Glaze.Groups.Proof.Whole.Refused
import Ml87.Glaze.Groups.Proof.Whole.Secure
-- A copy of `Ml87.Glaze.Joined.Proof.Whole.Main` for keys on small groups.
/-! # Theorem A over the ideal session: the theorems -/
namespace Glaze.Game.Joined

theorem overSession : OverSession := overSession_of toBoard earlyOrder early_late overBoard trialFigures
theorem closed : Closed := closed_of overSession listSound Pingo.Scores.Twist.specNearHaar figured Heavy.specifies
theorem inNumbers : InNumbers := inNumbers_of closed
theorem Refused.closed : Refused.Closed := Refused.closed_of Joined.closed
theorem Refused.inNumbers : Refused.InNumbers := Refused.inNumbers_of Joined.inNumbers

end Glaze.Game.Joined
