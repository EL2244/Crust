import HelpersCores.Statement
import HelpersCores.Proof.Join
import HelpersCores.Proof.Single
/-! # Outside helpers on cores: the theorems -/
namespace HelpersCores.Main

theorem locksHold : LocksHold := HelpersCores.locksHold
theorem oneReader : OneReader := HelpersCores.oneReader
theorem unforgeable : Unforgeable := HelpersCores.unforgeable
theorem inNumbers : InNumbers := HelpersCores.inNumbers
theorem identity : Identity := HelpersCores.identity
theorem weights : Weights := HelpersCores.weights
theorem sums : Sums := HelpersCores.sums
theorem single : Single := HelpersCores.single
theorem padded : Padded := HelpersCores.padded
theorem release : Release := HelpersCores.release
theorem sizes : Sizes := HelpersCores.sizes

end HelpersCores.Main
