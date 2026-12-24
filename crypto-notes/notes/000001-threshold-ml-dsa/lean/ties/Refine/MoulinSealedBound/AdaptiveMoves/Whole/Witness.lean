import Refine.MoulinSealedBound.AdaptiveMoves.Whole.Statement
import MoulinMajority.Sealed.Adaptive.Moves.Witness
/-! # The game that shows the translated state can be won

In the proof the attacker is that of `CanBeWon` in `AdaptiveMoves/Witness`, with no fall. It ignores the added state, and the limits of that claim hold. A call that does not return counts as a win in this chance, and in the proof each call returns. -/
namespace Refine.MoulinSealedBound.AdaptiveMoves.Whole
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness (twin)
/-- At two committees of 128, in a setting that suits the code, some attacker wins the goal on forgery with a chance above 0. -/
def CanBeWon : Prop := System.Platform.numBits = 64 → ∃ (T : Site) (K : MoulinMajority.Kem), Suits T twin K ∧ ∃ A : Adversary twin Claim, ∀ r, 0 < chance T K r forged A
end Refine.MoulinSealedBound.AdaptiveMoves.Whole
