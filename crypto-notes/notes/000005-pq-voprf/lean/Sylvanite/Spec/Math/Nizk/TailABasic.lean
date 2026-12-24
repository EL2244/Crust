import Sylvanite.Spec.Lemmas.Math.Nizk.TailABasic
/-! Tail A: the polynomial over `K` with given planes. -/
set_option linter.unusedSectionVars false
open Polynomial Finset
namespace Sylvanite.Nizk

namespace TailA

variable {F K St X : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] [DecidableEq K]
  [Inhabited X] {m k l η e nz : ℕ} (T : TailA F K St X m k l η e nz)

/-- The polynomial over `K` with the given planes. -/
noncomputable def unplane (P : Fin e → F[X]) : K[X] :=
  ∑ t, C (T.basis t) * (P t).map (algebraMap F K)

end TailA
end Sylvanite.Nizk
