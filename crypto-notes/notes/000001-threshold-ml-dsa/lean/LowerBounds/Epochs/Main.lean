import LowerBounds.Epochs.Proof.Attained
import LowerBounds.Epochs.Proof.Figures
/-! # Epochs add up on all signer sets: the theorems -/
namespace LowerBounds.Epochs

/-- The split of the budget among the mean over all readers and the epochs. -/
theorem splits : ClaimSplit := split_holds

/-- The budget that all epochs share. -/
theorem budget : ClaimBudget := budget_holds

/-- The factor of equal epochs. -/
theorem equal : ClaimEqual := equal_holds

/-- The numbers `o`, `F` and `G`. -/
theorem numbers : ClaimNumbers := numbers_holds

/-- Some scheme meets the bound. -/
theorem attained : ClaimAttained := attained_holds

/-- The printed values. -/
theorem table : ClaimTable := table_holds

/-- How long parts of squared length 2.74 last. -/
theorem lasts : ClaimLasts := lasts_holds

end LowerBounds.Epochs
