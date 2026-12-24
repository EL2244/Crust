import Refine.MoulinSealedBound.Starts.Proof
/-! # The sealed game on the code, counted in starts: the theorems -/
namespace Refine.MoulinSealedBound.Starts.Main
theorem unforgeable : Unforgeable := Starts.unforgeable
theorem unforgeable_quantum : UnforgeableQuantum := Starts.quantum
theorem secret : Secret := Starts.secret
theorem secret_quantum : SecretQuantum := Starts.secretQuantum
theorem at_size : AtSize := Starts.atSize
end Refine.MoulinSealedBound.Starts.Main
