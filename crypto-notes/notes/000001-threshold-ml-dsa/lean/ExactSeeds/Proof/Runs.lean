import ExactSeeds.Proof.RunsCarry
import ExactSeeds.Proof.RulesMarks
/-! # Honest parties sign -/
namespace ExactSeeds.Proof
open Completes

theorem signs : Signs := signs_of marks
theorem runCarried : Completes.Carried := carried_of marks
theorem oneAttempt : OneAttempt := oneAttempt_of signs
theorem stockLoop : StockLoop := stockLoop_of signs
theorem accepted : Accepted := accepted_of signs runCarried
theorem canSign : CanSign := canSign_of signs
end ExactSeeds.Proof
