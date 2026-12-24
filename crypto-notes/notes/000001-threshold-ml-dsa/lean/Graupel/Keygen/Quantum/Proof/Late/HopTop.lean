import Graupel.Keygen.Quantum.Proof.Late.Hops
import Graupel.Keygen.Quantum.Proof.Late.HopVows
import Graupel.Keygen.Quantum.Proof.Late.HopClash
/-! # From the real game to the last store -/
namespace Graupel.Keygen.Quantum.Late
theorem hops (h : Opens) : Hops := hops_of (hides h) splits clashes
end Graupel.Keygen.Quantum.Late
