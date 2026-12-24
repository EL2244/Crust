import GyreHelped.Statement.Layer
import GyreHelped.Proof.Widens
import Common.Ladder.Main
/-! # The signing layer against ML-DSA-65's own MLWE

By `widens`, the masks' law is the key's law convolved with a widening, so each term of decision MLWE at the masks'
distribution equals a term of ML-DSA-65's own MLWE instance, for the distinguisher that adds a fresh widening to its sample
(rung 2). Rewriting each of the three terms per hand-off in the layer's bound gives the bound onto ML-DSA-65's own instance. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common

/-- **Unforgeability of the signing layer against ML-DSA-65's own MLWE**, from the bound at the masks' distribution. -/
theorem unforgeable65_of (h : Unforgeable) : Unforgeable65 := by
  intro H expandA lock N T n Q L B hB hN hL
  have e : ∀ D, (World.plain H expandA).mlwe maskKey D = (World.plain H expandA).mlwe65 (Ladder.widenM widening D) :=
    fun D => by rw [widens]; exact Common.Ladder.Main.convolution.2 _ _ _ D
  have := h H expandA lock N T n Q L B hB hN hL
  simpa only [e] using this
end GyreHelped.Layer
