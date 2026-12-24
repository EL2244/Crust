import LowerBounds.Trapdoor.Sharp.Proof.Guess
/-! # The sharper count: the theorems -/
namespace LowerBounds.Trapdoor.Sharp
theorem middleGame : MiddleGame := middle_game
theorem wrapGame : WrapGame := wrap_game
theorem middle : MiddleClaim := middle_claim
theorem wrap : WrapClaim := wrap_claim
end LowerBounds.Trapdoor.Sharp
