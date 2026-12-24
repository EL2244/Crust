import Ml87.Glaze.Centred.Game.Proof.Fixed.TailRows
-- A copy of `Glaze.Centred.Game.Proof.Fixed.TailHigh` at the constants of ML-DSA-87.
/-! # The rows for the upper tail of the radius pass their checks -/
namespace Glaze.Game.Fixed.Tail
open Spec

theorem high_shaped : Shaped 1 highTail highFix 5 40 := by decide +kernel
set_option maxHeartbeats 400000 in
theorem high_fits_0 : RadiusFits 1 highTail highFix 0 := by decide +kernel
set_option maxHeartbeats 400000 in
theorem high_fits_1 : RadiusFits 1 highTail highFix 1 := by decide +kernel
set_option maxHeartbeats 400000 in
theorem high_fits_2 : RadiusFits 1 highTail highFix 2 := by decide +kernel
set_option maxHeartbeats 400000 in
theorem high_fits_3 : RadiusFits 1 highTail highFix 3 := by decide +kernel
set_option maxHeartbeats 400000 in
theorem high_fits_4 : RadiusFits 1 highTail highFix 4 := by decide +kernel
set_option maxHeartbeats 400000 in
theorem high_fits_5 : RadiusFits 1 highTail highFix 5 := by decide +kernel
set_option maxHeartbeats 400000 in
theorem high_fits_6 : RadiusFits 1 highTail highFix 6 := by decide +kernel
set_option maxHeartbeats 400000 in
theorem high_fits_7 : RadiusFits 1 highTail highFix 7 := by decide +kernel
theorem high_fits : ∀ i < 8, RadiusFits 1 highTail highFix i := by
  intro i h
  interval_cases i
  exacts [high_fits_0, high_fits_1, high_fits_2, high_fits_3, high_fits_4, high_fits_5, high_fits_6, high_fits_7]

end Glaze.Game.Fixed.Tail
