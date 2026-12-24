import Glaze.Game.Quantum.Proof.OnNetwork.Secure
import Glaze.Game.Quantum.Proof.OnNetwork.Calls
import Glaze.Game.Quantum.Proof.Joined.Frugal
import Glaze.Game.Quantum.Whole.Main
import Glaze.Game.Engine.Main
/-! # Glaze on the engine's own network, with seeds and samplers, against calls in superposition: the theorems -/
namespace Glaze.Game.Quantum
theorem netLifted : NetLifted := Netting.lifted
theorem netToCoins : NetToCoins := Netting.toCoins_of OnEngine.Main.toIdealCoins
theorem netPlayed : NetPlayed := Netting.played
theorem netCovers : NetCovers := Netting.covers
theorem netSolvers : NetSolvers := Netting.solvers
theorem netCalls : NetCalls := Netting.calls_of Joining.frugal
theorem netSecure : NetSecure := Netting.secure_of netToCoins unforgeable seeds sampled
theorem netAssembled : NetAssembled := Netting.assembled_of netSecure wholeNamed
theorem netSizes : NetSizes := Netting.sizes
theorem netInFigures : NetInFigures := Netting.inFigures_of netSecure
end Glaze.Game.Quantum
