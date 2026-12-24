import Sylvanite.Spec.Uc.Claims
import Sylvanite.Spec.Final.Correct
import Sylvanite.Spec.Lemmas.Math.Final.TransferLeak
import Sylvanite.Spec.Math.Uc.InstSuites
import Sylvanite.Spec.Math.Final.TransferFamily
import Sylvanite.Spec.Final.RedEarly
import Sylvanite.Spec.Final.RedCache
import Sylvanite.Spec.Lemmas.Math.Final.ClientMain
import Sylvanite.Spec.Lemmas.Math.Final.Kdf
/-!
The simulator `lazySim` for the lazy scheme, which reads typed hashes from strings by `lazyRead`. It serves Fig. 3 of
JKX18 with the suites of one input per request.
-/
open ENNReal
namespace Sylvanite.Final.Uc
open Bridge Consts Nizk Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)}

variable (T) in
noncomputable abbrev lazySim :=
  (shape (X := T.X₀) T.W id T.L₀ (finder T.W T.β) (lazyRead T.β)).simulator encD

end Sylvanite.Final.Uc
