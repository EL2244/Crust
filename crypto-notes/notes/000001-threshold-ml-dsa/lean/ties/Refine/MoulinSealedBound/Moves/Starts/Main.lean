import Refine.MoulinSealedBound.Moves.Starts.Proof
/-! # The sealed game on the code with resharing, counted in starts: the theorems -/
namespace Refine.MoulinSealedBound.Moves.Starts.Main
theorem unforgeable : Unforgeable := Starts.unforgeable
theorem unforgeable_quantum : UnforgeableQuantum := Starts.quantum
theorem secret : Secret := Starts.secret
theorem secret_quantum : SecretQuantum := Starts.secretQuantum
theorem roomy : Roomy := Starts.roomy
end Refine.MoulinSealedBound.Moves.Starts.Main
