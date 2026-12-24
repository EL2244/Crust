import GyreHelped.Proof.Layer.Reduces
import GyreHelped.Proof.Layer.Starts
import GyreHelped.Proof.Layer.Unforgeable
import GyreHelped.Proof.Layer.Unforgeable65
import GyreHelped.Proof.Online.Closed
/-! # The signing layer: the closed claims

The reduction to the online game with false replies and the count of its attempts are proved, and so is the online game's
bound, so the signing layer's claims hold with no premise. -/
namespace GyreHelped.Layer

/-- **Unforgeability of the signing layer.** -/
theorem unforgeable : Unforgeable :=
  unforgeable_of Online.unforgeable (fun H expandA => reduces H expandA) fun H expandA => startsFew H expandA

/-- **Unforgeability of the signing layer against ML-DSA-65's own MLWE.** -/
theorem unforgeable65 : Unforgeable65 := unforgeable65_of unforgeable

end GyreHelped.Layer
