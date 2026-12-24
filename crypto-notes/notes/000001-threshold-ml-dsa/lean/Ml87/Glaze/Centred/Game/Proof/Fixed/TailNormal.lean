import Ml87.Glaze.Centred.Game.Proof.Fixed.TailRows
-- A copy of `Glaze.Centred.Game.Proof.Fixed.TailNormal` at the constants of ML-DSA-87.
/-! # The rows for normal values pass their checks -/
namespace Glaze.Game.Fixed.Tail
open Spec

theorem normal_shaped : Shaped 1 normalTail normalFix (-1) 40 := by decide +kernel
theorem normal_ends : evInt (inPowers (long 1 normalTail normalFix 0)) (-2) = 0 ∧
    18 * 2 ^ 125 ≤ evInt (inPowers (long 1 normalTail normalFix 7)) 2 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem normal_fits : ∀ i < 8, NormalFits i := by
  intro i h
  interval_cases i <;> decide +kernel

end Glaze.Game.Fixed.Tail
