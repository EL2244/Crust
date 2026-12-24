import Sylvanite.Spec.Math.Ntt
import Sylvanite.Spec.Protocol
import Sylvanite.Spec.Lemmas.Eqns.Spec.Ring
import Sylvanite.Spec.Lemmas.Eqns.Spec.Protocol
/-! Negacyclic ring elements from and as sequences of coefficients, and the l1 norm of the coefficients. -/
open Finset
namespace Sylvanite

namespace Neg
variable {A : Type} [CommRing A] {d : ℕ}

/-- The element whose coefficients are the first d terms of a sequence. -/
noncomputable def ofSeq (d : ℕ) (f : ℕ → A) : Neg A d := ofCoeff fun i : Fin d => f i

/-- The coefficients of an element as a sequence. -/
noncomputable def seq [NeZero d] (a : Neg A d) (i : ℕ) : A := if h : i < d then coeff a ⟨i, h⟩ else 0

/-- The l1 norm of the coefficients. -/
noncomputable def l1 [NeZero d] (t : Neg ℤ d) : ℤ := ∑ i, |coeff t i|

end Neg

end Sylvanite
