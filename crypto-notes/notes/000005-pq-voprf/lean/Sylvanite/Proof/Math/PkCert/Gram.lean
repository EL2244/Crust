import Sylvanite.Spec.Math.PkCert.Gram
import Sylvanite.Spec.Ntt
/-!
# Integer lifts of `(ZMod q)[X]/(X^N+1)` and their Gram elements

Casting a lift back modulo `q` gives the element, and the Gram element of the lifts reduces modulo `q` to the Gram
element.
-/

namespace Sylvanite.Math.PkCert
open Sylvanite.Neg
variable {A B : Type} [CommRing A] [CommRing B] {N : ℕ}

variable [NeZero N]

theorem cast_lift {q : ℕ} [NeZero q] (a : Neg (ZMod q) N) : cast (ZMod q) (lift a) = a := by
  apply coeff.injective
  funext i
  simp [coeff_map, lift]

/-- The Gram element of the lifts reduces to the Gram element modulo `q`. -/
theorem coeff_gram_lift {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] (P : ι → Neg (ZMod q) N)
    (j : Fin N) : ((coeff (gram fun a => lift (P a)) j : ℤ) : ZMod q) = coeff (gram P) j := by
  have := coeff_map (Int.castRingHom (ZMod q)) (gram fun a => lift (P a)) j
  rw [map_gram] at this
  simp only [cast_lift] at this
  simpa using this.symm

end Sylvanite.Math.PkCert
