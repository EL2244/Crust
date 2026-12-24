import Fips204.Proof.LatticesQuantum
import Fips204.Proof.LatticesQuantumSize
/-! # The standard's ML-DSA-65 from the lattice problems, against quantum forgers -/
namespace Fips204.Main
theorem fromLatticesQuantum : FromLatticesQuantum := Solver.fromLatticesQuantum
theorem quantumBoundSize : QuantumBoundSize := Sizes.quantumBoundSize
end Fips204.Main
