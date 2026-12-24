import Glaze.Counted.Statement
import Glaze.Counted.Proof.Ripple.Figures
import Glaze.Counted.Witness.Release
/-! # Glaze, joined and counted: the theorems

The lemmas of proofs/glaze-counted.md that are new in the join. Theorem B is not among them. `Statement.lean` lists what is outside. -/
namespace Glaze.Counted

theorem charges : Game.Joined.Counted.Charges := Game.Joined.Counted.charges
theorem bounds : Game.Joined.Counted.Bounds := Game.Joined.Counted.bounds
theorem overflows : Game.Joined.Counted.Overflows := Game.Joined.Counted.overflows
theorem marks : Game.Joined.Counted.Marks := Game.Joined.Counted.marks
theorem ledgers : Game.Joined.Counted.Ledgers := Game.Joined.Counted.ledgers
theorem lanes : Game.Joined.Counted.Lanes := Game.Joined.Counted.lanes
theorem closes : Game.Joined.Counted.Closes := Game.Joined.Counted.closes
theorem counts : Game.Joined.Counted.Counts := Game.Joined.Counted.counts
theorem budget : Game.Joined.Counted.Budget := Game.Joined.Counted.budget
theorem keys : Game.Joined.Counted.Keys := Game.Joined.Counted.keys
theorem figures : Game.Joined.Counted.Figures := Game.Joined.Counted.figures
theorem ranges : Game.Joined.Counted.Ranges := Game.Joined.Counted.ranges
theorem moment : Game.Joined.Counted.Moment := Game.Joined.Counted.moment
theorem weighs : Game.Joined.Counted.Weighs := Game.Joined.Counted.weighs
theorem rippled : Game.Joined.Counted.Rippled := Game.Joined.Rip.Few.rippled
theorem losses : Game.Joined.Counted.Losses := Game.Joined.Counted.losses
theorem rippleMet : Game.Joined.Counted.RippleMet := Game.Joined.Counted.rippleMet
theorem rippleCounts : Game.Joined.Counted.RippleCounts := Game.Joined.Counted.rippleCounts
theorem twoWait : Game.Joined.Counted.TwoWait := Game.Joined.Counted.twoWait
theorem twoPools : Game.Joined.Counted.TwoPools := Game.Joined.Counted.twoPools
theorem releases : Game.Joined.Counted.Releases := Game.Joined.Counted.releases
theorem met : Game.Joined.Counted.Met := Game.Joined.Counted.met

end Glaze.Counted
