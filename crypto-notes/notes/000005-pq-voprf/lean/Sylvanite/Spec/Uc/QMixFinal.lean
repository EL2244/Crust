import Sylvanite.Spec.Uc.QMixOwn
import Sylvanite.Spec.Uc.QMixDummy
import Sylvanite.Spec.Math.Uc.QFSuites
/-!
Helpers for the simulator for Sylvanite against quantum environments: `siteOf` gives the reference, label, tag and
input that a name stands for, and `pointOf` gives its point.
-/
namespace Sylvanite.Final.Uc.QF
open Quantum Bridge Foreign Nizk
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} (W : (C.suite (Nz C c k)).Codec)

/-- The reference, label, tag and input that a name stands for. -/
noncomputable def siteOf (n : Name C) : Bytes × Option Bytes × Bytes × Bytes :=
  (kref C n.1, labelOf n.2.1, W.tag n.2.2.1, W.input n.2.2.2)

noncomputable def pointOf (n : Name C) : Point :=
  (.other (siteOf W n).1 (siteOf W n).2.1, (siteOf W n).2.2)

end Sylvanite.Final.Uc.QF
