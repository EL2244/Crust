import Ml87.ShortLived.ReadsOn.Proof
import Ml87.ShortLived.Main
-- A copy of `ShortLived.ReadsOn.Main` at the constants of ML-DSA-87.
namespace Ml87.ShortLived.ReadsOn
open _root_.ShortLived.ReadsOn
theorem step : Step := _root_.ShortLived.ReadsOn.step
theorem lead : Lead := lead_of _root_.ShortLived.atRows
theorem quantum : Quantum := quantum_of _root_.ShortLived.atRowsQuantum
end Ml87.ShortLived.ReadsOn
