import GyreHelped.Statement.Layer
/-! # Unforgeability of the signing layer from its reduction

The signing layer reduces to the online game with false replies, at a cost of Q/|F| for Q calls of the random oracle G,
and the online forger starts at most one attempt for each hand-off. So the bound of the online game, at the online forger
and with n attempts for n hand-offs, is a bound of the layer once Q/|F| is added. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common

set_option exponentiation.threshold 300 in
/-- **Unforgeability of the signing layer**, from the unforgeability of the online game with false replies, the reduction
of the layer to it, and the count of its attempts. -/
theorem unforgeable_of (h : Online.Unforgeable) (r : ∀ H expandA, Reduces H expandA)
    (sf : ∀ H expandA, StartsFew H expandA) : Unforgeable := by
  intro H expandA lock N T n Q L B hB hN hL
  have e1 := r H expandA lock N T n Q B hB hN
  have e2 := h H expandA n L (toOnline H expandA T B) (sf H expandA lock N T n Q B hB) hL
  simp only at e1 e2 ⊢
  linarith

end GyreHelped.Layer
