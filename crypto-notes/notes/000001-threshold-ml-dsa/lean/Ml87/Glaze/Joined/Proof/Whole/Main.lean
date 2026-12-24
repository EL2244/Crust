import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Top
import Ml87.Glaze.Joined.Proof.Board
import Ml87.Glaze.Joined.Proof.Check.Main
import Ml87.Glaze.Joined.Proof.Early.Main
import Ml87.Glaze.Joined.Proof.Heavy.Main
import Ml87.Glaze.Joined.Proof.Whole.Refused
import Ml87.Glaze.Joined.Proof.Whole.Secure
-- A copy of `Glaze.Joined.Proof.Whole.Main` at the constants of ML-DSA-87.
/-! # Theorem A over the ideal session: the theorems -/
namespace Glaze.Game.Joined

theorem overSession : OverSession := overSession_of toBoard earlyOrder early_late overBoard trialFigures
theorem closed : Closed := closed_of overSession listSound Pingo.Scores.Twist.specNearHaar figured Heavy.specifies
theorem inNumbers : InNumbers := inNumbers_of closed
theorem Refused.closed : Refused.Closed := Refused.closed_of Joined.closed
theorem Refused.inNumbers : Refused.InNumbers := Refused.inNumbers_of Joined.inNumbers

end Glaze.Game.Joined
