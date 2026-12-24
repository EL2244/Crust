import Refine.MoulinSealedBound.Keys.Fresh.Proof
import Refine.MoulinSealedBound.Keys.Fresh.WitnessProof
/-! # The sealed game on the code with key generation, with no copy and no repeated draw: the theorems -/
namespace Refine.MoulinSealedBound.Keys.Fresh.Main
theorem unforgeable : Unforgeable := Fresh.unforgeable
theorem from_stock : FromStock := Fresh.fromStock
theorem from_lattices : FromLattices := Fresh.fromLattices
theorem unforgeable_quantum : UnforgeableQuantum := Fresh.quantum
theorem secret : Secret := Fresh.secret
theorem secret_quantum : SecretQuantum := Fresh.secretQuantum
theorem at_size : AtSize := Fresh.atSize
theorem sound_signs : SoundSigns := Fresh.soundSigns
end Refine.MoulinSealedBound.Keys.Fresh.Main
