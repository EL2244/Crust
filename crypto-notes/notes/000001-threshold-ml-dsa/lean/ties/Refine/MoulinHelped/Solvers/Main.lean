import Refine.MoulinHelped.Solvers.Proof.Read
import Refine.MoulinHelped.Solvers.Witness
/-! # The solvers behind the relay: the theorems -/
namespace Refine.MoulinHelped
theorem solvers_named : Helped.SolversNamed := solversNamed
theorem kem_counts : Helped.KemCounts := kemCounts
theorem terms_at_circuits : Helped.TermsAtCircuits := termsAtCircuits
theorem count_binds : Solvers.CountBinds := Solvers.countBinds
end Refine.MoulinHelped
