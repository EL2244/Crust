import Glaze.Finer.JointTest.Statement.Steer
-- A copy of `JointTest.Statement.Share` for cells of 11 bits and more signers.
/-! # The share of admissible challenges

In proofs/glaze.md the share of admissible challenges is measured as 0.196. The bound here is far below this value. It comes from the first five moments of the
sum of squared autocorrelations, and it is a count and a lower bound alone. No claim of this folder reads it: it gives no rate of signing, and the bounds on forgery do not need it. -/
noncomputable section
namespace JointTest
open Common Finset Classical

/-- **At least one in 5,400 challenges of weight 49 is admissible.** -/
def Share : Prop := #Ball ≤ 5400 * #{c ∈ Ball | Fit c}

end JointTest
