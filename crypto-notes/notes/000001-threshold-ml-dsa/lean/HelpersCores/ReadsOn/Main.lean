import HelpersCores.ReadsOn.Proof
import HelpersCores.Wire.Main
namespace HelpersCores.Wire.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of Wire.Main.unforgeable
theorem pins : Pins := ReadsOn.pins
end HelpersCores.Wire.ReadsOn.Main
