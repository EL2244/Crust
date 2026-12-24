import Refine.GyreHelpedBatch.Proof.Circuit.Hands
import Refine.GyreHelpedBatch.Main.Circuit
import Refine.GyreHelpedBatch.Main.Engine
/-! # Top theorems on the outputs of the circuit -/
namespace Refine.GyreHelpedBatch

theorem once : Once := Attempt.once_holds
theorem voids : Voids := Attempt.voids_hold
theorem hands : Hands := Attempt.hands_of prepares follows guards
theorem asInGame : AsInGame := Attempt.asInGame_holds
end Refine.GyreHelpedBatch
