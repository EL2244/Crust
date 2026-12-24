import Graupel.ReadsOn.Proof
import Graupel.Main
namespace Graupel.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of Graupel.from_lwe_and_lattices
theorem quantum : Quantum := quantum_of Graupel.quantum_from_lwe_and_lattices
theorem marks : Marks := fun _ _ => and_iff_right rfl
end Graupel.ReadsOn.Main
