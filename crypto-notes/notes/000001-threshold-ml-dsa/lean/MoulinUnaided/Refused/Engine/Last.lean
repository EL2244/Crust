import MoulinUnaided.Statement.Joined
import MoulinUnaided.Statement.ReleasedJoined
import MoulinUnaided.Refused.Engine.Ending
import Common.Threshold.Refused.Statement.Bearing
/-! # The last steps of the joined games, for the win that commands to reshare do not void -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Moulin
/-- The last step of Joined.rest, with the goal of Model.bearing. -/
def Refused.last (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (f : Forgery τ) (w : (rest Q Z C R).σ) :
    Prog (rest Q Z C R).Z (rest Q Z C R).V Bool := open Classical in (decide ·) <$> (model Q).bearing.unanswered 4 f w.1
/-- The last step of Joined.Late.rest, with the goal of Model.bearing. -/
def Late.Refused.last (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (f : Forgery τ) (w : (Late.rest Q Z C R).σ) :
    Prog (Late.rest Q Z C R).Z (Late.rest Q Z C R).V Bool := open Classical in (decide ·) <$> (model Q).bearing.unreleased 4 f w.1
end MoulinUnaided.Joined
