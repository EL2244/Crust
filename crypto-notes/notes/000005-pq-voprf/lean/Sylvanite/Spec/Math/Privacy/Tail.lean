import Sylvanite.Spec.Lemmas.Math.Privacy.Close
import Sylvanite.Spec.Lemmas.Math.Projection.Theta
/-!
# Kernel check of the tail bound for the operator norm of R M, R a Bin_1 matrix

Rising products, and the inequality binTail ≤ 2^(-b) cleared of denominators.
-/

namespace Sylvanite.Privacy

open MeasureTheory ProbabilityTheory Finset Matrix Math.Projection
open scoped ENNReal

/-- ∏_{i<k} (a + 2 i s), for kernel evaluation. -/
def rising (a s : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => rising a s k * (a + 2 * k * s)

/-- The inequality binTail ≤ 2^(-b), cleared of denominators. -/
def tailCheck (n k F2 s2 u2 b : ℕ) : Bool :=
  Nat.ble (2 ^ b * (rising n 1 k * rising F2 s2 k)) ((2 * u2) ^ k * rising 1 1 k)

end Sylvanite.Privacy
