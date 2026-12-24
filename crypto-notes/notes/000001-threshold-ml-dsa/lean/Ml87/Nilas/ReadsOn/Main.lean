import Ml87.Nilas.ReadsOn.Proof
import Ml87.Nilas.Main
-- A copy of `Nilas.ReadsOn.Main` at the constants of ML-DSA-87.
namespace Ml87.Nilas.ReadsOn
open _root_.Nilas.ReadsOn
theorem step : Step := _root_.Nilas.ReadsOn.step
theorem lead : Lead := lead_of _root_.Nilas.atRows
theorem verified : Verified := verified_of _root_.Nilas.covers _root_.Nilas.atRows
theorem quantum : Quantum := quantum_of _root_.Nilas.atRowsQuantum
theorem marks : Marks := fun _ _ _ _ => and_iff_right rfl
end Ml87.Nilas.ReadsOn
