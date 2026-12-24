import Sylvanite.Spec.Lemmas.Math.Final.Basic
import Sylvanite.Spec.Final.RedLeak
/-! `seeing` on `pure` and `coin`. -/
open ENNReal
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G α : Type} {RG RG₁ : G → Type}
namespace Model
variable (φ : ∀ q, RG q → RG₁ q)

@[simp] theorem seeing_pure (a : α) : seeing (M := M) φ (.pure a) = .pure a := rfl
@[simp] theorem seeing_coin (p : PMF α) : seeing (M := M) φ (coin p) = coin p := rfl
end Model

end Sylvanite.Final
