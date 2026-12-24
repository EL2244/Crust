import MoulinHelped.Adaptive.Proof.HeldHands
import MoulinHelped.Adaptive.Proof.HeldSums
import MoulinHelped.Adaptive.Proof.HeldWide
/-! # The four steps on the game with a buffer -/
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive
theorem held : HeldOk ∧ WidesHeld ∧ SumsHeld ∧ HandsBack := ⟨heldOk, widesHeld, sumsHeld, handsBack heldOk⟩
end MoulinHelped.Adaptive
