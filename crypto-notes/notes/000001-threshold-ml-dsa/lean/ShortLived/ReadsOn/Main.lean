import ShortLived.ReadsOn.Proof
import ShortLived.Main
namespace ShortLived.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of ShortLived.atRows
theorem quantum : Quantum := quantum_of ShortLived.atRowsQuantum
end ShortLived.ReadsOn.Main
