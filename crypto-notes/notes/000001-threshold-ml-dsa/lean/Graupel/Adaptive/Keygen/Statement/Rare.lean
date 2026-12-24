import Graupel.Adaptive.Keygen.Statement.BackCosts
/-! # Key generation under adaptive corruption, part (b): a proved rate for the norm bit

The bound comes from the second moment of the squared norm of the square of sk. Its mean is 179,776,560 and its deviation is near
7.2 million (computed), against the cap 15,000 ^ 2. A second moment gives no better than 1/40, so the rate 2 ^ (-13) of proofs/adaptive-graupel.md stays a
measurement. By BackCosts.Before, part (a) gives at least 2 ^ (-107.8), 2 ^ (-104.8), 2 ^ (-102.8) and 2 ^ (-101.8)
at a key-only chance of 2 ^ (-110). So at the proved rate part (b) gains 1.8, 3.0 and 3.4 bits or more at T = 17, 67 and 128, and no
gain is shown at T = 2. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
/-- The norm bit is 0 with chance 1/39 at most. -/
def Rare : Prop := longRate ≤ 1 / 39
/-- The size at this rate and 2 ^ 64 other moves: with all advantages at 0 for 2 ^ 84 and 2 ^ 128 calls, and for key-only chances of
2 ^ (-128) and 2 ^ (-110) at 2 ^ 84 calls. These chances lie under the estimates for lattice attacks at 2 ^ 84 calls (Searched in Graupel/Witness/LossSpec). -/
def AtRare : Prop := ∀ p, 0 ≤ p → p ≤ 1 / 39 → ∀ y ∈ [(2, -128.2, -123.8, -124.7, -106.9), (17, -125.1, -120.7, -123.8, -106.6),
    (67, -123.1, -118.7, -122.4, -105.8), ((128 : ℕ), (-122.2 : ℝ), (-117.8 : ℝ), (-121.6 : ℝ), (-105.2 : ℝ))],
  let s (qH : ℕ) (x : ℝ) := size y.1 qH (2 ^ 64) (2 ^ (-130.91 : ℝ)) p x
  s (2 ^ 84) 0 ≤ 2 ^ y.2.1 ∧ s (2 ^ 128) 0 ≤ 2 ^ y.2.2.1 ∧
    s (2 ^ 84) (2 ^ (-128 : ℝ)) ≤ 2 ^ y.2.2.2.1 ∧ s (2 ^ 84) (2 ^ (-110 : ℝ)) ≤ 2 ^ y.2.2.2.2
end Graupel.Adaptive.Keygen.Back
