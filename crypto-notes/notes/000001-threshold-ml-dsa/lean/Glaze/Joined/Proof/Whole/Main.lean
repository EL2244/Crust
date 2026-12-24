import Glaze.Centred.Pingo.Scores.Proof.Twist.Top
import Glaze.Joined.Proof.Board
import Glaze.Joined.Proof.Check.Main
import Glaze.Joined.Proof.Early.Main
import Glaze.Joined.Proof.Heavy.Main
import Glaze.Joined.Proof.Whole.Refused
import Glaze.Joined.Proof.Whole.Secure
/-! # Theorem A over the ideal session: the theorems -/
namespace Glaze.Game.Joined

theorem overSession : OverSession := overSession_of toBoard earlyOrder early_late overBoard trialFigures
theorem closed : Closed := closed_of overSession listSound Pingo.Scores.Twist.specNearHaar figured Heavy.specifies
theorem inNumbers : InNumbers := inNumbers_of closed
theorem Refused.closed : Refused.Closed := Refused.closed_of Joined.closed
theorem Refused.inNumbers : Refused.InNumbers := Refused.inNumbers_of Joined.inNumbers

end Glaze.Game.Joined
