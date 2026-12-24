import Sylvanite.Spec.Uc.QWrap
import Sylvanite.Spec.Final.RedEarly
import Sylvanite.Spec.Uc.QAuth
import Sylvanite.Spec.Lemmas.Math.Final.ClientClosed
import Sylvanite.Spec.Math.Final.TransferRefine
import Sylvanite.Spec.Math.Uc.InstSuites
import Sylvanite.Spec.Math.Quantum.ViaZero
import Sylvanite.Spec.Math.Uc.QMixTwoDefs
/-! The scheme `zS` that reads lazily, and the clients `zOne` inside it. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Quantum Nizk Bridge Consts
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (T : Final.Setting C (proofs C.hashes c k)) (ok : c.Ok)

/-- The scheme that reads lazily. -/
noncomputable abbrev zS := lowered T.W T.Good (lazyRead T.β)

/-- The clients inside. -/
noncomputable abbrev zOne : Inside (zS T) :=
  one T.W T.Good T.β (lazyRead T.β) (twoCode ok C.hashes) (fgn T.β)

end Sylvanite.Final.Uc
