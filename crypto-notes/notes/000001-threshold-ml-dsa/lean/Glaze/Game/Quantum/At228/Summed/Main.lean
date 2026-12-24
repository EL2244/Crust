import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Summed
import Glaze.Game.Quantum.At228.Main
/-! # One sum with the heavy draws inside, at 228 bits: the theorems -/
namespace Glaze.Game.At228
theorem secureSummed : Quantum.SecureSummed := Quantum.Summing.secure_of secureInFigures
theorem netSummed : Quantum.NetSummed := Quantum.Summing.net_of netInFigures
end Glaze.Game.At228
