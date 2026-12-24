import Sylvanite.Spec.Math.Quantum.Alg
/-! A price for each kind of operation of the compiled algorithm. -/
open ENNReal
namespace Sylvanite
open Comp hiding pure
set_option linter.unusedSectionVars false

namespace Quantum
variable {Q Q₂ β : Type} {R : Q → Type} {R₂ : Q₂ → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
  [∀ q, Nonempty (R q)] [∀ q, Nonempty (R₂ q)] {M : Reg Q} {D₂ : Finset Q₂}
/-- A price for each kind of operation. -/
structure Price where
  (act swap ctrl oracle read meas : ℕ)

def Price.op (p : Price) : COp β R R₂ M D₂ → ℕ
  | .act _ => p.act
  | .swap .. => p.swap
  | .ctrl .. => p.ctrl
  | .oracle .. => p.oracle
  | .read _ => p.read
  | .meas .. => p.meas

end Quantum
end Sylvanite
