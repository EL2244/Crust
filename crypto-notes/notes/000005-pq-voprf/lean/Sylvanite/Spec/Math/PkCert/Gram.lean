import Sylvanite.Spec.Lemmas.Math.PkCert.Gram
/-! # Gram elements `∑ P a * conj (P a)` of `A[X]/(X^N+1)` and their image under a ring map -/

namespace Sylvanite.Math.PkCert
open Sylvanite.Neg
variable {A B : Type} [CommRing A] [CommRing B] {N : ℕ}

/-- `∑ P a * conj (P a)`. -/
noncomputable def gram [NeZero N] {ι : Type} [Fintype ι] (P : ι → Neg A N) : Neg A N :=
  ∑ a, P a * conj (P a)

variable [NeZero N]

theorem map_gram {ι : Type} [Fintype ι] (f : A →+* B) (P : ι → Neg A N) :
    Neg.map f (gram P) = gram fun a => Neg.map f (P a) := by
  simp [gram, map_conj]

end Sylvanite.Math.PkCert
