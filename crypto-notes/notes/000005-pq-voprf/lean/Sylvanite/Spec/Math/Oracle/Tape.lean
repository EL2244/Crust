import Sylvanite.Spec.Lemmas.Math.Oracle.EagerMore
/-! The random oracle that reads a tape of answers where it is defined and samples lazily elsewhere. -/
open ENNReal
namespace Sylvanite
variable {Q : Type} {R : Q → Type} [DecidableEq Q]
/-- Reads the tape `T` where it is defined and samples lazily elsewhere. -/
noncomputable def roTape (D : ∀ q, PMF (R q)) (T : ∀ q, Option (R q)) (q : Q) (L : Log Q R) :
    PMF (R q × Log Q R) :=
  match T q with
  | some r => PMF.pure (r, L)
  | none => ro D q L

end Sylvanite
