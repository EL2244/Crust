import Common.KeyOnly.ReadsOn.Proof
import Common.KeyOnly.Main
namespace Common.KeyOnly.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of Common.KeyOnly.forgery_to_lattices
end Common.KeyOnly.ReadsOn.Main
