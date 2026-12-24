import Ml87.Glaze.Centred.JointTest.Statement.Steer
-- A copy of `Glaze.Centred.JointTest.Statement.Share` at the constants of ML-DSA-87.
/-! # The share of admissible challenges

The file proofs/glaze.md measures the share of admissible challenges as 0.198. The bound here is 673 times below this value. It comes from the first five moments of the
sum of squared autocorrelations, and it is a count and a lower bound alone. No claim of this folder reads it: it gives no rate of signing, and the bounds on forgery do not need it. -/
noncomputable section
namespace JointTest
open Common Finset Classical

/-- **At least one in 3,400 challenges of weight 60 is admissible.** `Ball` (`Ml87/Glaze/Common/Hardness`) is the set of challenges, and `Fit` (`Statement/Steer`) is the test for admissible ones. -/
def Share : Prop := #Ball ≤ 3400 * #{c ∈ Ball | Fit c}

end JointTest
