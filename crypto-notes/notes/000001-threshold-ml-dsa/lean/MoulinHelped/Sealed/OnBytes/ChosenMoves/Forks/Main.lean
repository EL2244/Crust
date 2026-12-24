import MoulinHelped.Sealed.OnBytes.ChosenMoves.Forks.Proof
/-! # The theorems on forked parties in the sealed game of helped Moulin on bytes with chosen keys and resharing -/
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
theorem forks_borne : Borne := borne_holds
theorem forks_bearable : Bearable := fun _ => bears_some
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
