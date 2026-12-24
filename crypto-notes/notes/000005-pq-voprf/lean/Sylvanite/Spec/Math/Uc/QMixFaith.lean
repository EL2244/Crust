import Sylvanite.Spec.Math.Uc.QMixWorld
import Sylvanite.Spec.Math.Uc.QFWhole
import Sylvanite.Spec.Math.Uc.QMixPassCopy
import Sylvanite.Spec.Uc.QMixDummy
/-! The dummy sessions `Dum` of a setting, for given hash calls `ι` and simulator code. -/
open ENNReal
namespace Sylvanite.Final.Uc.Mix
open Quantum Model Bridge Nizk QF
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} (T : Final.Setting C (Nz C c k))
variable (ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C (Nz C c k) q)) {X : (C.suite (Nz C c k)).cl.Sim}
  (code : X.Code)

noncomputable abbrev Dum := dummy T.W T.Good T.β ι code

end Sylvanite.Final.Uc.Mix
