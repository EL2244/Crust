import Sylvanite.Spec.Lemmas.Math.Final.Basic
/-! `Model.re`: the model with the effect of `M` and another state and meaning. -/
namespace Sylvanite.Final
open Model Scheme
variable {Q : Type} {R : Q → Type} {σ τ : Type}
/-- The model with the effect of `M` and another meaning. -/
abbrev Model.re (M : Model Q R) (i : PMF τ) (st : ∀ q : M.E ⊕ Q, τ → PMF (SumR M.RE R q × τ)) :
    Model Q R := { M with σ := τ, init := i, step := st }

end Sylvanite.Final
