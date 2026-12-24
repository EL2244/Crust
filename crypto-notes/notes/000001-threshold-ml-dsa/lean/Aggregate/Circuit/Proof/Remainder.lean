import Aggregate.Circuit.Statement.Constants
import Common.Standard.Forms
/-! The centred remainder of this folder is that of FIPS 204 in note 000014. -/
open Standards.Fips204 in
theorem Aggregate.Circuit.modpm_standard (m : ℤ) (α : ℕ) [NeZero α] : Aggregate.Circuit.modpm m α = m mod± α :=
  (Common.Standard.modpm_eq m α).symm
