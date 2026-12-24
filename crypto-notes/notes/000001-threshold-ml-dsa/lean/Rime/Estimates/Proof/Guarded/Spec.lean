import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
noncomputable section
namespace Rime.Estimates.Strict
open Classical Finset Common
/-- The price of the checks: a collision, a zero value, and fresh bytes that are zero or repeat. -/
def plain (v : Gains) (w N : ℕ) : ℝ :=
  v.collide 1 (2 * w * (N + 2)) (1 / 2 ^ 512) + max 0 (v.search 1 (2 * w * (N + 2)) (1 / 2 ^ 384)) + N * (2 / 2 ^ 384)

end Rime.Estimates.Strict
