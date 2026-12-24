import Sylvanite.Spec.Cost.Machine
import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
/-! `Code.Total`: code that returns under every hash function. -/
namespace Sylvanite
namespace Cost
open Final _root_.Sylvanite.Comp
variable {α : Type} {f : Code α}

/-- The code returns under every hash function. -/
def Code.Total (f : Code α) : Prop := ∀ H, (f H).val.isSome

end Cost
end Sylvanite
