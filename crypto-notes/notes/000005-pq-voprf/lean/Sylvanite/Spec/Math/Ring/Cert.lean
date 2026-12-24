import Sylvanite.Spec.Lemmas.Math.Ring.Cert
/-! The element of `ℤ[Y]/(Y^d + 1)` with listed coefficients, lowest degree first. -/
open PrimeCert
namespace Sylvanite.Neg
variable {d : ℕ}

/-- The ring element with the listed coefficients, lowest degree first. -/
noncomputable def ofList (d : ℕ) (a : List ℤ) : Neg ℤ d := ofCoeff fun i => a.getD i 0

end Sylvanite.Neg
