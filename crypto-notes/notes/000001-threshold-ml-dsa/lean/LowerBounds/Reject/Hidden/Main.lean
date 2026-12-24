import LowerBounds.Reject.Hidden.Proof.Mix
import LowerBounds.Reject.Hidden.Proof.Torus
import LowerBounds.Reject.Hidden.Proof.Numbers
/-! # Periodic patterns along hidden directions: the theorems -/
namespace LowerBounds.Reject.Hidden

/-- A target that stays above f under normal noise pays f times the deficit of the cut at the shorter shift. -/
theorem smoothed : Smoothed := smoothed_holds

/-- The mean of a pattern under normal noise lies within its spread of 1. -/
theorem patternMean : PatternMean := patternMean_holds

/-- Theorem 2: mixtures of patterns in any number of directions. -/
theorem mixtures : Mixtures := mixtures_of (mixDeficit_of patternMean_holds)

/-- The spread of orthogonal directions. -/
theorem orthogonal : Orthogonal := orthogonal_holds

/-- Seventeen signers with equal pieces need 60,000 attempts against narrow orthogonal patterns. -/
theorem attempts17 : Attempts17 := attempts17_of (mixDeficit_of patternMean_holds)

end LowerBounds.Reject.Hidden
