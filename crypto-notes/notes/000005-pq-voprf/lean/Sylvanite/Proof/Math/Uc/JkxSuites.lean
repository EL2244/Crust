import Sylvanite.Spec.Math.Uc.JkxSuites
import Sylvanite.Proof.Math.Uc.InstSuites
import Sylvanite.Proof.Math.Uc.TieLazy
import Sylvanite.Proof.Math.Final.Fresh
import Sylvanite.Proof.Math.Final.Closed
import Sylvanite.Proof.Math.Final.CoresLower
import Sylvanite.Proof.Math.Live.EndSuites
/-! The lazy scheme `lazyScheme` of a setting, built from its bridge, codec, attempts and `Good`. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Bridge Consts Nizk Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)}

variable (T) in
noncomputable abbrev lazyScheme := lazy T.β T.W (attempts T.W) T.Good
end Sylvanite.Final.Uc
