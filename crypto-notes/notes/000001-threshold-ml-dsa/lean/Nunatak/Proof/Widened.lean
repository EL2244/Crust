import Nunatak.Statement.Widened
import Nunatak.Proof.Widens
import Common.Ladder.Main
/-! # The online bounds, moved to ML-DSA-65's own MLWE instance by convolution -/
noncomputable section
namespace Nunatak
open Classical Finset Common Common.Regularity
open scoped BigOperators

theorem unforgeable65_of (h : Unforgeable) : Unforgeable65 := by
  intro H expandA N L B hN hL
  have e : ∀ D, (World.plain H expandA).mlwe maskKey D = (World.plain H expandA).mlwe65 (Ladder.widenM widening D) :=
    fun D => by rw [widens]; exact Common.Ladder.Main.convolution.2 _ _ _ D
  have := h H expandA N L B hN hL
  simpa only [e] using this

theorem strongUnforgeable65_of (h : StrongUnforgeable) : StrongUnforgeable65 := by
  intro H expandA N L B hN hL
  have e : ∀ D, (World.plain H expandA).mlwe maskKey D = (World.plain H expandA).mlwe65 (Ladder.widenM widening D) :=
    fun D => by rw [widens]; exact Common.Ladder.Main.convolution.2 _ _ _ D
  have := h H expandA N L B hN hL
  simpa only [e] using this
end Nunatak
