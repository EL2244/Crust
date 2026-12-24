import Sylvanite.Spec.Math.Quantum.Alg
/-! A read of the compressed oracle that reports a failure. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure

namespace Quantum
variable {Q Q₂ Y β : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type} [DecidableEq Q]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}

/-- A read of input `q` compiled to operations; it returns `none` and the table unchanged on failure, else the value and
the new table. -/
noncomputable def peekC [∀ q, Nonempty (R₂ q)] {D₂ : Finset Q₂} (q : Q) (L : Log Q R) :
    CProg β R R₂ M D₂ Y RY (Option (R q) × Log Q R) :=
  (fun o => o.elim (none, L) fun a => (some a.1, a.2)) <$> (AP.ask q).compile L

end Quantum
end Sylvanite
