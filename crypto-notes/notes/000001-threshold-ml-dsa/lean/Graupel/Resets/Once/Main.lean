import Graupel.Resets.Once.Proof
import Graupel.Resets.Main
/-! # The top theorems on Graupel with a chosen source and no repeat -/
namespace Graupel.Resets.Once
theorem unrepeated : Unrepeated := bound_under Resets.unforgeable fun _ _ h => h
theorem under_count : UnderCount := fun _ => bound_under Resets.unforgeable fun _ _ => apart_of_counted
theorem rules_reach : RulesReach := reach
theorem goal_reached : GoalReached := won
end Graupel.Resets.Once
