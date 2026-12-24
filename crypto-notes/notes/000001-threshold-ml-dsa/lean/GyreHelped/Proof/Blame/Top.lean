import GyreHelped.Statement.Blame
import GyreHelped.Proof.Wrapped
import GyreHelped.Proof.Asks
import GyreHelped.Proof.Blame.Starts
/-! # Public blame: the bounds from the simulation

The simulation bounds a forgery by a win of the wrapped forger, and the wrapped forger starts at most one attempt for each
prepared attempt. The bound of the wrapped game for helped Gyre (`GyreHelped.unforgeable`) then gives the
unforgeability of the protocol with public blame, and `widens` moves each MLWE term onto ML-DSA-65's own instance. The count
of signing calls is the wrapped game's (`Wrapped.Prep.asks`). -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common

set_option exponentiation.threshold 300 in
/-- **Unforgeability**, from the simulation and the count of wrapped attempts. -/
theorem unforgeable_of (sim : Simulation) (sf : StartsFew) : Unforgeable := by
  intro H expandA N r T nb n L F hF hN hL
  have e1 := sim H expandA N r T nb n F hF hN
  have e2 := GyreHelped.unforgeable H expandA n L (toWrapped T F) (sf H expandA N r T nb n F hF) hL
  simp only at e1 e2 ⊢
  linarith

/-- **Unforgeability against ML-DSA-65's own MLWE**, from the bound at the masks' distribution. -/
theorem unforgeable65_of (h : Unforgeable) : Unforgeable65 := by
  intro H expandA N r T nb n L F hF hN hL
  have e : ∀ D, (World.plain H expandA).mlwe maskKey D = (World.plain H expandA).mlwe65 (Ladder.widenM widening D) :=
    fun D => by rw [widens]; exact Common.Ladder.Main.convolution.2 _ _ _ D
  have := h H expandA N r T nb n L F hF hN hL
  simpa only [e] using this

/-- **One signing call for each prepared attempt**, from the count of wrapped attempts. -/
theorem asks_of (sf : StartsFew) : Asks := fun H expandA N r T nb n L F hF pk =>
  prep.asks H expandA n L (toWrapped T F) (sf H expandA N r T nb n F hF) pk

/-- **One signing call for each prepared attempt**, proved. -/
theorem asks : Asks := asks_of startsFew

/-- **Unforgeability** from the simulation alone. -/
theorem unforgeable_of_sim (sim : Simulation) : Unforgeable := unforgeable_of sim startsFew
end GyreHelped.Blame
