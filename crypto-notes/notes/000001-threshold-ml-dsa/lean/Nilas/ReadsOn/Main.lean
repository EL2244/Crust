import Nilas.ReadsOn.Proof
import Nilas.Main
namespace Nilas.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of Nilas.atRows
theorem verified : Verified := verified_of Nilas.covers Nilas.atRows
theorem quantum : Quantum := quantum_of Nilas.atRowsQuantum
theorem marks : Marks := fun _ _ _ _ => and_iff_right rfl
end Nilas.ReadsOn.Main
