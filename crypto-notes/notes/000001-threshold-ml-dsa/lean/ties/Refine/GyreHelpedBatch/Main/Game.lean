import Refine.GyreHelpedBatch.Proof.Play.All
import Refine.GyreHelpedBatch.Proof.Play.Digests
/-! # Top theorems on the engine's game on the code -/
namespace Refine.GyreHelpedBatch.Play

theorem carries : Carries := carries_of steps
theorem unforgeable : Unforgeable := unforgeable_of carries
theorem costs : Costs := costs_hold
theorem named : Named := named_holds
end Refine.GyreHelpedBatch.Play
