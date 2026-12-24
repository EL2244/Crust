import Sylvanite.Spec.Lemmas.Math.Final.Basic
/-! `Model.Fixed`: the hash function of a model is `H`; it holds for `fixed H` and is kept by `extend`. -/
open ENNReal
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {M : Model Q R} {H : ∀ q, R q}
/-- The hash function of the model is `H`. -/
def Model.Fixed (M : Model Q R) (H : ∀ q, R q) : Prop :=
  ∀ q s, M.step (.inr q) s = PMF.pure (H q, s)

theorem Model.Fixed.fixed : (fixed H).Fixed H := fun _ _ => rfl
theorem Model.Fixed.extend (h : M.Fixed H) {E τ : Type} {RE : E → Type}
    (k : ∀ e, τ → Comp Q R (RE e × τ)) (t₀ cost) : (M.extend k t₀ cost).Fixed H := fun q s =>
  (congrArg (PMF.map _) (h q s.2)).trans (PMF.pure_map ..)

end Sylvanite.Final
