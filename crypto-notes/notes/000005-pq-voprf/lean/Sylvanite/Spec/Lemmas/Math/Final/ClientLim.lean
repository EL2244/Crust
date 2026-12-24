import Sylvanite.Spec.Lemmas.Math.Final.ClientDefs
/-! `map` on `pure`. -/
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {α β : Type}
namespace Cl
@[simp] theorem map_pure' (f : α → β) (a : α) :
    f <$> (Comp.pure a : Comp Q R α) = Comp.pure (f a) := rfl

end Cl

end Sylvanite.Final
