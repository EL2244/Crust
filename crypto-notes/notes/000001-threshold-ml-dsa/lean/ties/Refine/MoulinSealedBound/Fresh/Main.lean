import Refine.MoulinSealedBound.Fresh.Proof
/-! # The sealed game on the code with no copy and no repeated draw: the theorems -/
namespace Refine.MoulinSealedBound.Fresh.Main
theorem unforgeable : Unforgeable := Fresh.unforgeable
theorem unforgeable_quantum : UnforgeableQuantum := Fresh.quantum
theorem secret : Secret := Fresh.secret
theorem figure : Figure := Fresh.figure
end Refine.MoulinSealedBound.Fresh.Main
