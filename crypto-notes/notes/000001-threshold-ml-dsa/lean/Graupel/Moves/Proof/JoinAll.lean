import Graupel.Moves.Proof.JoinGoals
import Graupel.Moves.Proof.JoinTop
/-! # Across resharing, the join: padded messages are formed from sums -/
namespace Graupel.Reshare.Moves.Wide
theorem joins : Joins := joins_of (fun _ _ G => G.goal_all) (fun _ _ G => G.goal_mark) fun _ _ G => G.goal_deal
end Graupel.Reshare.Moves.Wide
