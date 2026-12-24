import Ml87.Glaze.JointTest.Statement.Steer
-- A copy of `JointTest.Statement.Share` at the constants of ML-DSA-87.
/-! # The share of admissible challenges

Table 3c of proofs/glaze.md gives the share of admissible challenges as 0.198, measured on `10⁶` draws (code/calc/variants/glaze_z.py). The claim is a lower
bound, 673 times below this value, and it comes from the first five moments of the
sum of squared autocorrelations. It is a count, with no hash and no adversary.

*What reads it.* `SteersOften` (`Game/Statement/Untested`) carries the count to a uniform answer of the hash, and with `Steers` (`Game/Statement/Signing`) and `SameShare` it shows that steering finds a
challenge with a chance of at least 1/54, within `2⁻³⁷⁰`, on a random oracle. Nothing follows for SHAKE256 as a fixed function. This number serves the controls on window, proofs and single use and their twins alone.

*What it does not give.* It gives no rate of signing: it leaves a void attempt a chance of up to 0.982, and the chance of about `2⁻²⁰` at the measured share
stays measured. Lemma A9 (d) of proofs/glaze-joined.md takes the other direction, a share of at most 0.208, for the cap on its pick loop, and no claim gives an upper
bound. The bounds on forgery here need neither (`loopFactor` in `Statement/Core`). -/
noncomputable section
namespace JointTest
open Common Finset Classical

/-- **At least one in 3,400 challenges of weight 60 is admissible.** `Ball` (`Ml87/Glaze/Common/Hardness`) is the set of challenges, and `Fit` (`Statement/Steer`) is the test for admissible ones. -/
def Share : Prop := #Ball ≤ 3400 * #{c ∈ Ball | Fit c}

end JointTest
