import Sylvanite.Spec.Math.Passwords.InstCore
import Sylvanite.Spec.Math.Uc.JkxSuites
/-! In a `Std` setting, every `free` string is `outside C`. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Sylvanite.Comp Nizk

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)} (s : Std T)
include s
theorem wider (b : Bytes) (h : free b) : outside C b := outside_of_free C T.fits.id b h

end Sylvanite.Pw
