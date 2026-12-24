import Refine.MoulinSealedBound.Keys.Starts.Proof
import Refine.MoulinSealedBound.Keys.Starts.WitnessProof
/-! # The sealed game on the code with key generation, counted in starts: the theorems -/
namespace Refine.MoulinSealedBound.Keys.Starts.Main
theorem unforgeable : Unforgeable := Starts.unforgeable
theorem from_stock : FromStock := Starts.fromStock
theorem from_lattices : FromLattices := Starts.fromLattices
theorem unforgeable_quantum : UnforgeableQuantum := Starts.quantum
theorem secret : Secret := Starts.secret
theorem secret_quantum : SecretQuantum := Starts.secretQuantum
theorem at_size : AtSize := Starts.atSize
theorem sparing_signs : SparingSigns := Starts.sparingSigns
theorem one_key : OneKey := Starts.oneKey
end Refine.MoulinSealedBound.Keys.Starts.Main
