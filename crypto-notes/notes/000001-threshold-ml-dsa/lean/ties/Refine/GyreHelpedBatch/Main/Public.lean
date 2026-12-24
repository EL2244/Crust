import Refine.GyreHelpedBatch.Proof.Play.Public
/-! # Top theorems on the game through the public call of round 1 -/
namespace Refine.GyreHelpedBatch.Play.Public

theorem carries : Carries := carries_holds
theorem unforgeable : Unforgeable := unforgeable_of carries
end Refine.GyreHelpedBatch.Play.Public
