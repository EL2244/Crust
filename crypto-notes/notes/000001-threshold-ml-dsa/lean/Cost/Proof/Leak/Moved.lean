import Cost.Proof.Leak.Plan
import Cost.Proof.Short.Rest
/-! # What the moved weights are near to -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Common.Gauss Real
open scoped ENNReal
/-- The moved weights lie near a common multiple of the density. -/
def MovedNear : Prop := ∀ (a d u : ℕ), 0 < d → 4 * d ≤ a → a ≤ 2 ^ 14 * d → u < 2 ^ 512 →
  let T := window a d; let l := moved a d (base a d T) u
  l.length = 2 * T + 1 ∧ 28 * √(a / d) ≤ T ∧ T ≤ 3614 ∧ ∃ K : ℝ, 2 ^ 608 ≤ K ∧ K ≤ 2 ^ 640 ∧
    ∀ i < 2 * T + 1, |(l.getD i 0 : ℝ) - K * rho √(a / d) ((i : ℝ) - T - u / 2 ^ 512)| ≤ 2 ^ 40
end Cost.Leak
