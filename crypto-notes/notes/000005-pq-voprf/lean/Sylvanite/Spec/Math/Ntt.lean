import Sylvanite.Spec.Lemmas.Math.Ntt
/-! The transform to the value form as a ring isomorphism. -/
open Polynomial
namespace Sylvanite

namespace Neg
variable {N : ℕ}
/-- The transform as a ring isomorphism. -/
noncomputable def nttEquiv {F : Type} [Field F] (h2 : (-1 : F) ≠ 1) {logn : ℕ} (hN : N = 2 ^ logn)
    (ψ : F) (h : ψ ^ N = -1) : Neg F N ≃+* (Fin N → F) :=
  RingEquiv.ofBijective _ (ntt_bijective h2 hN ψ h)

end Neg

end Sylvanite
