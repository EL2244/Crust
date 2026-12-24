import Block.Active.Keyed.Proof.Top
/-! # The theorems on blocks for the win that a missing key does not void -/
namespace MoulinBlock.Active.Keyed.Main
theorem kept : Kept := Keyed.kept
theorem counts : Counts := Keyed.counts
theorem unchanged : Unchanged := Keyed.unchanged
theorem figure : Figure := Keyed.figure
end MoulinBlock.Active.Keyed.Main
