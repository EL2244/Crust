import Graupel.Resets.Proof.JoinClose
import Graupel.Resets.Proof.JoinPlain
import Graupel.Resets.Proof.JoinSettle
import Graupel.Resets.Proof.JoinTop
/-! # The join under copies: padded messages are formed from sums -/
namespace Graupel.Resets.Wide
theorem Scene.goal_all {E : Evaluator} (G : Scene E) (x : Call E) : G.Goal x := by
  cases x with
  | ora q =>
    by_cases c : ∃ tid L p, q = .coin tid L p
    · obtain ⟨_, _, _, rfl⟩ := c; exact Scene.goal_coinOracle _ _ _
    · exact G.goal_oracle q fun tid L p e => c ⟨tid, L, p, e⟩
  | coin => exact G.goal_coin _
  | reveal => exact G.goal_reveal _ _
  | toss => exact Scene.goal_toss _ _ _
  | fix => exact G.goal_fix _ _ _
  | ask => exact G.goal_ask _ _ _ _ _
  | settle => exact Scene.goal_settle _ _
  | «unseal» => exact G.goal_unseal _ _ _
  | emit => exact G.goal_emit _ _
  | steer => exact Scene.goal_steer _
  | tell => exact Scene.goal_tell _
  | close => exact Scene.goal_close _ _
theorem joins : Joins := joins_of fun _ => Scene.goal_all
end Graupel.Resets.Wide
