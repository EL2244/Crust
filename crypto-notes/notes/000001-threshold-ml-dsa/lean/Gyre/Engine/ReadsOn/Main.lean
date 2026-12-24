import Gyre.Engine.ReadsOn.Proof
import Gyre.Engine.Main
namespace Gyre.Engine.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of Engine.Main.unforgeable
theorem pins : Pins := ReadsOn.pins
end Gyre.Engine.ReadsOn.Main
