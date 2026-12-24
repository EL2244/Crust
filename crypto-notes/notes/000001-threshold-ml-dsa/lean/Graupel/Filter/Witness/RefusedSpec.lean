import Graupel.Filter.Statement
/-! # Graupel: two answers of the hash that the filters refuse -/
namespace Graupel.Filter
open Common Finset

/-- The answer of zero bytes gives 49 nonzero coefficients and (c c*)₁ = 46, so the second filter refuses it. The answer
of bytes 255 places no coefficient, so the test on the weight refuses it. -/
def Refused : Prop := (#{k | sampleInBall (fun _ => 0) k ≠ 0} = 49 ∧ autocorrelation (sampleInBall fun _ => 0) 1 = 46 ∧
  ¬ GoodChallenge (sampleInBall fun _ => 0)) ∧ sampleInBall (fun _ => 255) = 0 ∧ ¬ GoodChallenge (sampleInBall fun _ => 255)
end Graupel.Filter
