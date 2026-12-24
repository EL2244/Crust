import Refine.GyreHelpedBatch.Proof.Joined
import Refine.GyreHelpedBatch.Proof.MovesSteps
import Refine.GyreHelpedBatch.Main.Engine
import Refine.GyreHelpedBatch.Main.Circuit
/-! # Top theorems on a passed batch and on the moves of a round -/
namespace Refine.GyreHelpedBatch

theorem sound : Sound := sound_holds
theorem soundKey : SoundKey := soundKey_holds
theorem moved : Moved := moved_holds
theorem joined : Joined := joined_of follows prepares
end Refine.GyreHelpedBatch
