import Moulin.IdealSigner.ReadsOn.Proof
import Moulin.IdealSigner.Released.Main
namespace Moulin.IdealSigner.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of Released.secure_classical
theorem quantum : Quantum := quantum_of Released.secure_quantum
theorem marks : Marks := fun _ _ => and_iff_right rfl
end Moulin.IdealSigner.ReadsOn.Main
