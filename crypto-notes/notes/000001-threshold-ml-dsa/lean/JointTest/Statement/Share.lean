import JointTest.Statement.Steer

/-! # The share of admissible challenges

Table 3c of proofs/glaze.md gives the share of admissible challenges as 0.196, measured on a sample by code/calc/variants/glaze_z.py. The bound here is far
below this value. It comes from the first five moments of the
sum of squared autocorrelations, and it is enough to show that steering finds a challenge with a chance above one in a hundred. -/
noncomputable section
namespace JointTest
open Common Finset Classical

/-- **At least one in 5,400 challenges of weight 49 is admissible.** -/
def Share : Prop := #Ball ≤ 5400 * #{c ∈ Ball | Fit c}

end JointTest
