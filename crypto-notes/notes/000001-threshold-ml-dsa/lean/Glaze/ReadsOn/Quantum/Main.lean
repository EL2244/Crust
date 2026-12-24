import Glaze.ReadsOn.Quantum.Proof
import Glaze.Game.Quantum.Whole.Main
import Glaze.Game.Quantum.At228.Main
namespace Glaze.Game.ReadsOn.Quantum.Main
theorem step : Step := Quantum.step
theorem quantum : Unforgeable := unforgeable_of Game.Quantum.unforgeable
theorem step228 : At228.ReadsOn.Step := At228.ReadsOn.step
theorem quantum228 : At228.ReadsOn.Unforgeable := At228.ReadsOn.unforgeable_of At228.unforgeable
end Glaze.Game.ReadsOn.Quantum.Main
