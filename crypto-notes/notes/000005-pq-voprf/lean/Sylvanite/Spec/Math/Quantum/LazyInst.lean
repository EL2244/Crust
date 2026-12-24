import Sylvanite.Spec.Math.Quantum.PrfMake
import Sylvanite.Spec.Math.Final.LazyNear
import Sylvanite.Spec.Math.Quantum.ThinInst
import Sylvanite.Spec.Math.Cost.Suites
import Sylvanite.Spec.Lemmas.Math.Final.LazyCosts
import Sylvanite.Spec.QuantumRed
/-! Typed queries read as the lazy parties read them, through `lazyRead`. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum Suite Seeding Bridge Nizk Consts Final
open Sylvanite.Comp hiding pure

namespace Final
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

/-- Typed queries read as the lazy parties read them. -/
noncomputable abbrev lazyTyped (β : Bridge Bytes Block (C.seeded c k).Q (C.seeded c k).R) (q) :=
  lazyRead β (.inr q)

end Final

end Sylvanite
