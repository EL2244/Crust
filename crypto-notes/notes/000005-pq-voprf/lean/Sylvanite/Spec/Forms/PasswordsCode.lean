import Sylvanite.Spec.Passwords.OprfTermsQ
import Sylvanite.Spec.Lemmas.Math.Passwords.ArgonDefs
import Sylvanite.Spec.Passwords.Keyless
import Sylvanite.Spec.Lemmas.Math.Uc.Secure
import Sylvanite.Spec.Math.Quantum.RedSuites
import Sylvanite.Spec.Lemmas.Math.Uc.QTypedIdeal
import Sylvanite.Spec.Math.Uc.QREngBack
import Sylvanite.Spec.Final.Defined
import Sylvanite.Spec.Math.Quantum.ExpCost
import Sylvanite.Spec.Math.Quantum.SeekClaims
import Sylvanite.Spec.Math.Leak.QPrfClaims
import Sylvanite.Spec.Leak.QRedSim
import Sylvanite.Spec.Leak.QExtraClaims
import Sylvanite.Spec.Math.Quantum.ThinExt
import Sylvanite.Spec.Passwords.Uses
import Sylvanite.Spec.Code.Pw.JoinedMore
import Sylvanite.Spec.Code.Pw.Shim
/-!
The slices `slicesQ` of the model `Qrom M`, for the terms of the password claims on code/pw over code/core. In these
claims, taken on average over the hash function, `g` is any hash layer, function for Argon2id and table of shapes. All
keys of a game are of the one suite. A crash is not a win; `Same` says that there is none.
-/
namespace Sylvanite.Headline
open Final Final.Uc Suites Pw Impl Impl.Pw Quantum Nizk sylvanite_core ENNReal
set_option maxRecDepth 8000
variable (M : Reg Final.Bytes)
noncomputable abbrev slicesQ : (Qrom M).Slices := Model.Slices.rom.extend _ _ _

end Sylvanite.Headline
