import Graupel.Keygen.Quantum.Proof.Late.Many
import Graupel.Keygen.Quantum.Proof.Late.HopTop
import Graupel.Keygen.Quantum.Proof.Late.SimTop
import Graupel.Keygen.Quantum.Proof.Opens
import Graupel.Keygen.Quantum.Proof.Figures
/-! # Graupel's key generation on real messages in rounds 23 to 32, against quantum adversaries: top theorems -/
namespace Graupel.Keygen.Quantum.Late.Main
theorem on_random : OnRandom := onRandom (hops opens) simulates
theorem many_sessions : Many := many on_random
theorem named : Named := Late.named
theorem figure : Figure := Late.figure
end Graupel.Keygen.Quantum.Late.Main
