import Sylvanite.Spec.Passwords.OprfTermsQ
import Sylvanite.Spec.Passwords.Hardening
import Sylvanite.Spec.Lemmas.Math.Passwords.HardenOblDefs
import Sylvanite.Spec.Math.Passwords.Tape
import Sylvanite.Spec.Lemmas.Math.Uc.Secure
import Sylvanite.Spec.Math.Leak.CoreSuites
import Sylvanite.Spec.Lemmas.Math.Passwords.ArgonDefs
import Sylvanite.Spec.Passwords.Keyless
import Sylvanite.Spec.Passwords.Uses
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
/-! Terms for an OPRF that also shows the tag of each Blind and the verdict of each Finalize. -/
namespace Sylvanite.Headline
set_option maxRecDepth 8000
section
open Final Suites Pw Pw.Raid.Argon ENNReal
/-- The terms against a malicious service, with `e` more hash calls for each request and `8 e` for a load. -/
noncomputable def freePlain {L} (κ : Numbers) (e : ℕ) : Oprf Rom L :=
  plainly (fun n g t => Uc.ucWork (n.told e) g.1 n.finish ≤ t) (Uc.ucStat κ)
noncomputable def freeVer {L} (κ : Numbers) (e : ℕ) : Oprf Rom L :=
  plainly (fun n g t => Uc.ucWork (n.told e) g.1 0 + n.finish ≤ t) fun n t => Uc.ucStat κ n t + n.finish / 2 ^ κ.e
end

end Sylvanite.Headline
