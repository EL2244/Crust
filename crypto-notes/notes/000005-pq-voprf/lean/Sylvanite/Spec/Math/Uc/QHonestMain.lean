import Sylvanite.Spec.Math.Quantum.PrfClaims
import Sylvanite.Spec.Math.Uc.QRel
import Sylvanite.Spec.Uc.QFree
import Sylvanite.Spec.Lemmas.Math.Uc.QLocal
import Sylvanite.Spec.Uc.QCosts
import Sylvanite.Spec.Math.Uc.Ghost
import Sylvanite.Spec.Math.Uc.QSetting
import Sylvanite.Spec.Math.Uc.InstSuites
import Sylvanite.Spec.Uc.QOutside
import Sylvanite.Spec.Uc.QClaims
import Sylvanite.Spec.Math.Final.TransferFamily
/-! `lazyKit`: the wrapper's kit (Spec/Uc/QWrap.lean) from the proof's functions for the lazy scheme. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Bridge Consts Nizk Quantum Wrap Suite
variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : ClientCfg P F} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)}
variable (T) in
noncomputable abbrev lazyKit := (lazyAux T).kit encD

end Sylvanite.Final.Uc
