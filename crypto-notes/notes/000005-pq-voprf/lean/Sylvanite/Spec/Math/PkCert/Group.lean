import Sylvanite.Spec.Lemmas.Math.PkCert.Group
/-!
# Coefficients and table sums

The coefficients of a ring element, and the table sum that a rounded cosine table gives from the first `h`
coefficients.
-/

namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset
open scoped Real
variable {N h : ℕ} [NeZero N]
/-- Coefficient `j` of a ring element, zero for `j ≥ N`. -/
noncomputable def cf {A : Type} [CommRing A] (a : Neg A N) (j : ℕ) : A := (rep a).coeff j

/-- The table sum `2^κ g 0 + ∑_{1 ≤ j < h} T (j (2k+1) mod 2N) g j`. -/
def tabSum {A : Type} [CommRing A] (N h κ : ℕ) (T : ℕ → ℤ) (g : ℕ → A) (k : ℕ) : A :=
  2 ^ κ * g 0 + ∑ j ∈ Ico 1 h, (T (j * (2 * k + 1) % (2 * N)) : A) * g j

end Sylvanite.Math.PkCert
