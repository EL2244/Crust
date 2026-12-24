import Sylvanite.Spec.Math.Uc.QREngHop
import Sylvanite.Spec.Math.Uc.QMixFront
import Sylvanite.Spec.Math.Quantum.PrfSuites
import Sylvanite.Spec.Math.Leak.Laws
import Sylvanite.Spec.Uc.QClaimsMixLite
/-! The classes of outer calls: `clsY` gives the typed query behind a call that is passed on, and `clsZ` extends it. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite

namespace Final.Uc
open Quantum Model Mix Bridge Nizk Privacy Wrap
open Sylvanite.Comp hiding pure
attribute [local instance] xrNe
section
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- The typed query behind an outer call that is passed on. -/
noncomputable def clsY : QPrf.Q₂ C N → Option (C.seeding N).Q
  | .inl q => if QPrf.keyed q then none else some (.inl (.inl q))
  | .inr (.inl q) => some (.inl (.inr (.inr q)))
  | .inr (.inr q) => some (.inr q)

end

variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P}
namespace QF
noncomputable abbrev clsZ : ZZ C c k → Option (C.seeding (Nz C c k)).Q := Sum.elim clsY fun _ => none

end QF

end Final.Uc
end Sylvanite
