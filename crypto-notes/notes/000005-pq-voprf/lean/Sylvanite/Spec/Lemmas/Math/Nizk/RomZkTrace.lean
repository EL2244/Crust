import Sylvanite.Spec.Math.Nizk.RomZkDefs
import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
/-! `trace` on `pure`. -/
set_option linter.unusedSectionVars false
namespace Sylvanite
namespace Comp
variable {Q : Type} {R : Q → Type} {α : Type}
@[simp] theorem trace_pure' (H : ∀ q, R q) (a : α) : (pure a : Comp Q R α).trace H = (a, []) := rfl

end Comp

end Sylvanite
