import Refine.MoulinMajority.Solvers.Proof.Read
import Refine.MoulinMajority.Solvers.Witness
/-! # The solvers behind the relay: the theorems -/
namespace Refine.MoulinMajority
theorem solvers_named : Moulin.SolversNamed := solversNamed
theorem kem_counts : Moulin.KemCounts := kemCounts
theorem terms_at_circuits : Moulin.TermsAtCircuits := termsAtCircuits
theorem count_binds : Solvers.CountBinds := Solvers.countBinds
end Refine.MoulinMajority
