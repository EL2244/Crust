import Glaze.SetCounts.Statement
import Glaze.SetCounts.Proof.Key.Joined
import Glaze.SetCounts.Proof.Loop
import Glaze.SetCounts.Proof.Rows
import Glaze.SetCounts.Proof.Rules
/-! # Glaze with a count for each signer set: the theorems

Lemmas of proofs/glaze-set-counts.md. Theorem 6, on forgery, is not among them. `Statement.lean` lists what is outside. -/
namespace SetCounts.Main

theorem windows : Windows := Keys.windows
theorem rests : Rests := Keys.rests
theorem shares : Shares := Keys.shares
theorem hides : Hides := Keys.hides
theorem sets : Sets := SetCounts.sets
theorem counts : Counts := SetCounts.counts
theorem marks : Rules.Marks := Rules.marks
theorem ledgers : Rules.Ledgers := Rules.ledgers
theorem lanes : Rules.Lanes := Rules.lanes
theorem closes : Rules.Closes := Rules.closes
theorem order : Rules.Order := Rules.order
theorem release : Release := SetCounts.release
theorem slots : Slots := SetCounts.slotted
theorem steps : Steps := SetCounts.steps
theorem defined : Defined := SetCounts.defined
theorem stops : Stops := SetCounts.stops
theorem loop : Loop := SetCounts.loop
theorem copies : Copies := Keys.copies
theorem embeds : Embeds := Keys.embeds
theorem ties : Ties := Keys.ties
theorem smooths : Smooths := Keys.smooths
theorem joined : Joined := Keys.joined
theorem factor : Factor := Keys.factor
theorem budgets : Budgets := SetCounts.budgets
theorem weights : Weights := SetCounts.weights
theorem ranges : Ranges := SetCounts.ranges
theorem figures : Figures := SetCounts.figures

end SetCounts.Main
