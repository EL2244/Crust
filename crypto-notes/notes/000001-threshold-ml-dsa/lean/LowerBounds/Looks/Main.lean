import LowerBounds.Looks.Proof.Looks
import LowerBounds.Looks.Proof.FoldFigures
import LowerBounds.Looks.Proof.GroupTable
/-! # Lower bounds on sharings under noisy looks: the theorems -/
namespace LowerBounds.Looks

/-- The eigenspaces of the Johnson graph. -/
theorem spectrum : ClaimSpectrum := spectrum_holds

/-- The bound under looks. -/
theorem looks : ClaimLooks := looks_holds

/-- The certificate that reaches `𝓕`. -/
theorem best : ClaimBest := best_holds

/-- The bound for exact sums. -/
theorem exact : ClaimExact := exact_of best_holds

/-- The number `𝓕` at two sizes. -/
theorem factors : ClaimFactor := factor_holds

/-- The bound on groups. -/
theorem groups : ClaimGroups := groups_holds

/-- The numbers of a key on groups count what they name. -/
theorem counts : ClaimCounts := counts_holds

/-- The budget of a count for each set gives the shared budget. -/
theorem budget : ClaimBudget := budget_holds

/-- The table of lower values. -/
theorem table : ClaimTable := fun E _ _ ρ hρ => ⟨tableAll_of looks_holds E ρ hρ, tableGroups E ρ hρ⟩

/-- Many looks on each level. -/
theorem lone : ClaimLone := lone_of looks_holds

end LowerBounds.Looks
