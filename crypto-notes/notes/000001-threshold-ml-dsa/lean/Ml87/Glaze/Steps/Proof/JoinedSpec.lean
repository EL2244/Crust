import Glaze.Statement.KeyCheck
import Glaze.Statement.CombTable
import Ml87.Glaze.Steps.Statement.Chain
-- A copy of `Glaze.Statement.Joined`, cut to what is used here, with no constant changed.
/-! # Glaze: the mean mass of the lack is convex on the comb in use

This is a step of the proof of `Game.Figured`, and no claim reads it. The model is that of `Glaze/Statement/Attempt`, with real nonces and scores. -/
noncomputable section
namespace Glaze
open MeasureTheory Real

/-- `δ` is convex on the comb in use, for every level and every deviation `s ≥ 0.032` of the honest scores. With `h ≥ 1` honest signers the twelve rows
have `s² ≥ h B²` and `B ≥ 0.035`. -/
def CombConvex : Prop := ∀ s Λ : ℝ, 0.032 ≤ s → ConvexOn ℝ Set.univ (lackLow 128 combTable s Λ)

end Glaze
