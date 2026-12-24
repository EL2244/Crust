import Ml87.Glaze.SetCounts.Statement
import Ml87.Glaze.SetCounts.Proof.Witness.Rows
/-! # Glaze with a count for each signer set, on ML-DSA-87: the theorems -/
namespace Ml87.Glaze.SetCounts

theorem slots : _root_.SetCounts.Slots := _root_.SetCounts.slotted
theorem steps : _root_.SetCounts.Steps := _root_.SetCounts.steps
theorem defined : _root_.SetCounts.Defined := _root_.SetCounts.defined
theorem stops : _root_.SetCounts.Stops := _root_.SetCounts.stops
theorem copies : _root_.SetCounts.Copies := _root_.SetCounts.Keys.copies
theorem embeds : _root_.SetCounts.Embeds := _root_.SetCounts.Keys.embeds
theorem ties : _root_.SetCounts.Ties := _root_.SetCounts.Keys.ties
theorem smooths : _root_.SetCounts.Smooths := _root_.SetCounts.Keys.smooths
theorem joined : _root_.SetCounts.Joined := _root_.SetCounts.Keys.joined
theorem factor : _root_.SetCounts.Factor := _root_.SetCounts.Keys.factor
theorem rowsMeet : _root_.SetCounts.RowsMeet := _root_.SetCounts.Keys.rowsMeet
theorem signs : _root_.SetCounts.Signs := _root_.SetCounts.Keys.signs
theorem searches : _root_.SetCounts.Searches := _root_.SetCounts.Keys.searches
theorem overBudget : _root_.SetCounts.OverBudget := _root_.SetCounts.Keys.overBudget
theorem atRows : _root_.SetCounts.Witness.AtRows := _root_.SetCounts.Witness.at_rows

end Ml87.Glaze.SetCounts
