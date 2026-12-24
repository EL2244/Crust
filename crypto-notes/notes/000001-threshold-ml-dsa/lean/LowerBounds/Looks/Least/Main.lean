import LowerBounds.Looks.Least.Proof
/-! # The least factor of sharings with exact sums: the theorems -/
namespace LowerBounds.Looks.Least

/-- Some sharing attains `𝓕`. -/
theorem attained : ClaimAttained := fun N T S i hi =>
  let ⟨X, h1, _, _, h2, _, h3⟩ := Witness.attained N T S i hi
  ⟨X, h1, h2, h3⟩

/-- The order of the least factors. -/
theorem order : ClaimOrder := fun _ _ _ _ _ _ hi hi' =>
  ⟨fun e => by subst e; exact le_antisymm (factor_all hi) (one_le_factor hi), one_le_factor hi, factor_mono hi hi', factor_lt hi'⟩

end LowerBounds.Looks.Least
