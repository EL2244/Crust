import MoulinHelped.Sealed.OnBytes.Keys.Forks.Proof
/-! # The theorems on forked parties in the sealed game of helped Moulin on bytes with key generation -/
namespace MoulinHelped.Sealed.OnBytes.Keys.Making
theorem forks_borne : Borne := borne_holds
theorem forks_bearable : Bearable := fun _ => bears_some
end MoulinHelped.Sealed.OnBytes.Keys.Making
