import AllLive.Witness.SharpRow
/-! # The damped sums of squares of the first 269 coefficients, computed -/
namespace AllLive.Witness

def squaresQ : List ℚ := 0 :: squares0.map fun x : ℕ => (x : ℚ) / 2 ^ 200
set_option maxHeartbeats 4000000 in
theorem heads_le : horner 0.3237 squaresQ + 0.3237 ^ 270 * 1.037e-5 ≤ 2.95e-13 ^ 2 ∧
    horner 0.6474 squaresQ + 0.6474 ^ 270 * 1.037e-5 ≤ 1e-7 ^ 2 ∧ horner 0.9711 squaresQ + 0.9711 ^ 270 * 1.037e-5 ≤ 6.5e-5 ^ 2 := by
  decide +kernel
end AllLive.Witness
