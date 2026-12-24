import Ml87.Glaze.JointTest.Statement.Nonce
-- A copy of `JointTest.Statement.Nonce`, cut to what is used here.
/-! # A signer at a challenge, and the tilted weights of the nonce -/
noncomputable section
namespace JointTest
open MeasureTheory ProbabilityTheory Real Finset Classical Glaze
open Common hiding Vec
open scoped Matrix ENNReal
variable {d m : ℕ} {W : Type}

/-- The same signer at the challenge `c`. -/
def atChallenge (P : Party d m) (c : Vec m) : Party d m := { P with chal := c }

/-- `φ_Σ(y + c x) q²⁰⁴⁸/|𝒢₀|`. -/
def tilted (I : Images d W) (P : Party d m) (y : Fin d → ℤ) : ℝ :=
  normal P.cov (fun i => y i + P.shift i) / (I.share * #I.good)

end JointTest
