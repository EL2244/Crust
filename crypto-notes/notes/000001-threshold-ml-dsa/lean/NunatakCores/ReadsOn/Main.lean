import NunatakCores.ReadsOn.Proof
import NunatakCores.Wire.Main
namespace NunatakCores.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of Wire.Main.allUnforgeable
end NunatakCores.ReadsOn.Main
