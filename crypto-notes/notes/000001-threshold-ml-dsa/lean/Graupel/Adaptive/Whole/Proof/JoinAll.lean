import Graupel.Adaptive.Whole.Proof.JoinPlain
import Graupel.Adaptive.Whole.Proof.JoinSettle
/-! # The join: padded messages are formed from sums -/
namespace Graupel.Falls.Wide
theorem joins : Joins := joins_from (fun _ _ => Scene.goal_coinOracle) (fun _ _ => Scene.goal_toss) (fun _ _ => Scene.goal_steer)
  (fun _ _ => Scene.goal_settle) (fun _ _ => Scene.goal_tell) (fun _ _ => Scene.goal_close) fun _ _ => Scene.goal_sync
end Graupel.Falls.Wide
