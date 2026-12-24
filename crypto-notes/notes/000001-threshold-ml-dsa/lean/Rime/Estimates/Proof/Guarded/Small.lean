import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Rest
import Rime.Model.FewerAttempts
import Rime.Proof.Figures.Bridge
import Rime.Witness.Live.KeyEval
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Estimates.Strict
open Classical Real Finset Shared.Games Shared.GamesRime Common
variable {v : Gains}
def rooted (v : Gains) (w N : ℕ) : ℝ := v.collide 1 (2 * w * (N + 2)) (1 / 2 ^ 512) +
  max 0 ((√(v.hideE 1 (2 * w * (N + 2)) (1 / 2 ^ 384)) + v.hideX 1 (2 * w * (N + 2)) (1 / 2 ^ 384)) ^ 2) + N * (2 / 2 ^ 384)
end Rime.Estimates.Strict
