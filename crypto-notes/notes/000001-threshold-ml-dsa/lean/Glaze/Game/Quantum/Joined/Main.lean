import Glaze.Game.Quantum.Proof.Joined.Secure
import Glaze.Game.Quantum.Proof.Joined.Calls
import Glaze.Game.Quantum.Proof.Joined.Frugal
import Glaze.Game.Quantum.Proof.Joined.Sizes
import Glaze.Game.Quantum.Whole.Main
import Glaze.Game.Engine.Main
/-! # Glaze on the engine, with seeds and samplers, against calls in superposition: the theorems -/
namespace Glaze.Game.Quantum
theorem liftsToCoins : Lifted := Joining.lifted
theorem toCoins : ToCoins := Joining.toCoins_of OnEngine.Main.wireToIdealCoins
theorem wirePlayed : WirePlayed := Joining.wirePlayed
theorem wireCovers : WireCovers := Joining.wireCovers
theorem engineSolvers : EngineSolvers := Joining.engineSolvers
theorem engineCalls : EngineCalls := Joining.engineCalls_of Joining.frugal
theorem secure : Secure := Joining.secure_of toCoins unforgeable seeds sampled
theorem joinedAssembled : JoinedAssembled := Joining.assembled_of secure wholeNamed
theorem joinedSizes : JoinedSizes := Joining.joinedSizes
theorem joinedVoid : JoinedVoid := Joining.joinedVoid
theorem secureInFigures : SecureInFigures := Joining.secureInFigures_of secure
end Glaze.Game.Quantum
