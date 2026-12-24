import ShortLived.Statement.Rows
/-! # The rows cover each threshold, and no budget is left unused

A bound at the rows survives the loss of a row and each smaller budget or cap. -/
namespace ShortLived.Witness
/-- The seven rows end at the thresholds 3, 5, 9, 17, 33, 67 and 128 with these caps, and each cap is the budget over 49, rounded down. -/
def RowsCover : Prop := (rows.map fun w => (w.tMax, w.cap)) = [(3, 4640), (5, 4640), (9, 4640), (17, 2357), (33, 1151), (67, 553), (128, 277)] ∧
  ∀ w ∈ rows, w.cap = w.B / 49
theorem rowsCover : RowsCover := by simp [RowsCover, rows]
end ShortLived.Witness
