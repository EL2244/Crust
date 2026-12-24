import LowerBounds.Trapdoor.Wrap.Proof.Games
/-! # A wrap with a short record keeps its child: the theorems -/
namespace LowerBounds.Trapdoor.Wrap

theorem games : GamesClaim := games_claim
theorem bound : BoundClaim := bound_claim
theorem bits : BitsClaim := bits_claim

end LowerBounds.Trapdoor.Wrap
