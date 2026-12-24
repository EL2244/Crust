import LowerBounds.Epochs.Profiles.Proof.Figures
/-! # Epochs with unequal reads: the theorems -/
namespace LowerBounds.Epochs.Profiles

/-- The bound for one profile. -/
theorem one : ClaimOne := one_holds

/-- The bound for a mean of several profiles. -/
theorem mixed : ClaimMixed := mixed_holds

/-- The range of the sums. -/
theorem range : ClaimRange := range_holds

/-- Some scheme meets the bound for one profile. -/
theorem attained : ClaimAttained := attained_holds

/-- The printed values. -/
theorem table : ClaimTable := table_holds

end LowerBounds.Epochs.Profiles
