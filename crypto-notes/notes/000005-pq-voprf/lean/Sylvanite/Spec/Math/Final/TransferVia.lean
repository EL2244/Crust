import Sylvanite.Spec.Lemmas.Math.Final.Basic
import Sylvanite.Spec.Final.RedVia
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
/-! Simp lemmas for `down` and `downA` on `pure` and `coin`, and `askStr`, string queries among strings and typed queries. -/
open ENNReal
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {M : Model Q R} {G α : Type} {RG : G → Type}
  (ι : ∀ q, Comp Q R (R' q))
namespace Model

@[simp] theorem down_pure (a : α) : down (M := M) ι (.pure a) = .pure a := rfl
@[simp] theorem down_coin (p : PMF α) : down (M := M) ι (coin p) = coin p := rfl
@[simp] theorem downA_pure (a : α) : downA (M := M) (RG := RG) ι (.pure a) = .pure a := rfl
@[simp] theorem downA_coin (p : PMF α) : downA (M := M) (RG := RG) ι (coin p) = coin p := rfl
end Model

/-- String queries among strings and typed queries. -/
def askStr {Bq A Z : Type} {RZ : Z → Type} (b : Bq) :
    Comp (Bq ⊕ Z) (SumR (Bridge.RB Bq A) RZ) (Bridge.RB Bq A b) :=
  ask (Q := Bq ⊕ Z) (R := SumR (Bridge.RB Bq A) RZ) (.inl b)

end Sylvanite.Final
