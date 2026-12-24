import Ml87.Glaze.Centred.Game.Proof.Fixed.TailRows
-- A copy of `Glaze.Centred.Game.Proof.Fixed.TailLow` at the constants of ML-DSA-87.
/-! # The rows for the lower tail of the radius pass their checks -/
namespace Glaze.Game.Fixed.Tail
open Spec

theorem low_shaped : Shaped (-1) lowTail lowFix (-40) (-5) := by decide +kernel
theorem radius_ends : let a := inPowers (long (-1) lowTail lowFix 0); let b := inPowers (long 1 highTail highFix 0)
    evInt a (-2) = -evInt b (-2) ∧ evInt (der a) (-2) = evInt (der b) (-2) ∧ -6 * 2 ^ 125 ≤ evInt (inPowers (long (-1) lowTail lowFix 7)) 2 ∧
    30 * 2 ^ 125 ≤ evInt (inPowers (long 1 highTail highFix 7)) 2 := by decide +kernel
set_option maxHeartbeats 400000 in
theorem low_fits_0 : RadiusFits (-1) lowTail lowFix 0 := by decide +kernel
set_option maxHeartbeats 400000 in
theorem low_fits_1 : RadiusFits (-1) lowTail lowFix 1 := by decide +kernel
set_option maxHeartbeats 400000 in
theorem low_fits_2 : RadiusFits (-1) lowTail lowFix 2 := by decide +kernel
set_option maxHeartbeats 400000 in
theorem low_fits_3 : RadiusFits (-1) lowTail lowFix 3 := by decide +kernel
set_option maxHeartbeats 400000 in
theorem low_fits_4 : RadiusFits (-1) lowTail lowFix 4 := by decide +kernel
set_option maxHeartbeats 400000 in
theorem low_fits_5 : RadiusFits (-1) lowTail lowFix 5 := by decide +kernel
set_option maxHeartbeats 400000 in
theorem low_fits_6 : RadiusFits (-1) lowTail lowFix 6 := by decide +kernel
set_option maxHeartbeats 400000 in
theorem low_fits_7 : RadiusFits (-1) lowTail lowFix 7 := by decide +kernel
theorem low_fits : ∀ i < 8, RadiusFits (-1) lowTail lowFix i := by
  intro i h
  interval_cases i
  exacts [low_fits_0, low_fits_1, low_fits_2, low_fits_3, low_fits_4, low_fits_5, low_fits_6, low_fits_7]

end Glaze.Game.Fixed.Tail
