import Nunatak.Statement.Widened
import Nunatak.Proof.ProtocolTop
import Nunatak.Proof.Widens
import Common.Ladder.Main
/-! # The protocol's bounds, moved to ML-DSA-65's own MLWE instance by convolution -/
noncomputable section
namespace Nunatak.Protocol
open Classical Finset Common Common.Regularity
open scoped BigOperators

theorem mask_eq (H : Bytes → Out) (expandA : Rho → Mat) (D : (World.plain H expandA).Distinguisher (Vec 6 Fq)) :
    (World.plain H expandA).mlwe maskKey D = (World.plain H expandA).mlwe65 (Ladder.widenM widening D) := by
  rw [widens]; exact Common.Ladder.Main.convolution.2 _ _ _ D

theorem unforgeable65_of (h : Unforgeable) : Unforgeable65 := by
  intro _ H expandA M c N L B hN hL
  have := h H expandA M c N L B hN hL
  simpa only [mask_eq] using this

theorem strongUnforgeable65_of (h : StrongUnforgeable) : StrongUnforgeable65 := by
  intro _ H expandA M c N L B hN hL
  have := h H expandA M c N L B hN hL
  simpa only [mask_eq] using this
end Nunatak.Protocol
