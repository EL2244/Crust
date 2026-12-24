import Glaze.Statement.Latent
import Ml87.Common.Dist
-- A copy of `Pingo.Scores.Statement.Shells`, cut to what is used here, with no constant changed.
/-! # The tail of the chi distribution

This is a tool for proofs on shells and on the rotation, and no claim of Glaze reads it, while those of `Ml87/Pingo` do. -/
noncomputable section
namespace Pingo.Scores
open MeasureTheory ProbabilityTheory Common Glaze Finset

/-- The chance that the uncut chi value passes `r`, for `n > 0`. -/
def tail (n : ℕ) (r : ℝ) : ℝ := (chiLaw n).real (Set.Ioi r)

end Pingo.Scores
