import Refine.MoulinSealedBound.Moves.Fresh.Proof
/-! # The sealed game on the code with resharing, with no copy and no repeated draw: the theorems -/
namespace Refine.MoulinSealedBound.Moves.Fresh.Main
theorem unforgeable : Unforgeable := Fresh.unforgeable
theorem unforgeable_quantum : UnforgeableQuantum := Fresh.quantum
theorem secret : Secret := Fresh.secret
theorem secret_quantum : SecretQuantum := Fresh.secretQuantum
end Refine.MoulinSealedBound.Moves.Fresh.Main
