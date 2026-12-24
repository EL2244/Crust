import Common.Ladder.Proof.Rounded
import Common.Ladder.Proof.Wide
import Common.Ladder.Proof.Loss
import Common.Tools.GaussFraction
/-! # MLWE with a rounded secret, with no hypothesis -/
namespace Common.Ladder
theorem fraction_law (a1 a2 : ℝ) (h1 : 2 ≤ a1) (h2 : 2 ≤ a2) : Fraction a1 a2 := fun G hG =>
  Gauss.normal_fraction₂ (by linarith) (by linarith) G hG
theorem roundedSecret : RoundedSecret := roundedSecret_of wideGaussian fraction_law
end Common.Ladder
