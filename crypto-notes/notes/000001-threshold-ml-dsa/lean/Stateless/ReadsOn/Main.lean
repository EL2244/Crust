import Stateless.ReadsOn.Proof
import Stateless.Steps.Main
namespace Stateless.Steps.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of uniqueAll65'
theorem pins : Pins := ReadsOn.pins
end Stateless.Steps.ReadsOn.Main
