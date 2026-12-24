import LowerBounds.Reject.Hidden.Witness.Basic
/-! # Tests exist in each dimension -/
namespace LowerBounds.Reject.Hidden.Witness
open MeasureTheory

/-- In each dimension from 1 on, the test of `stripes_meet` exists for stripes along the first axis. -/
theorem test_built (d : ℕ) : ∃ t : Test (d + 1),
    t.error 0.0836 5 (mix (Measure.dirac ()) fun _ => stripes (EuclideanSpace.single 0 1)) ≤ ENNReal.ofReal (1 / 2 ^ 64) :=
  stripes_meet _ (by simp)

end LowerBounds.Reject.Hidden.Witness
