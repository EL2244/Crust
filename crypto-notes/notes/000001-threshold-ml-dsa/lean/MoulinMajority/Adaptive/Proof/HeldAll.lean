import MoulinMajority.Adaptive.Proof.HeldHands
import MoulinMajority.Adaptive.Proof.HeldSums
import MoulinMajority.Adaptive.Proof.HeldWide
/-! # The four steps on the game with a buffer -/
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
theorem held : HeldOk ∧ WidesHeld ∧ SumsHeld ∧ HandsBack := ⟨heldOk, widesHeld, sumsHeld, handsBack heldOk⟩
end MoulinMajority.Adaptive
