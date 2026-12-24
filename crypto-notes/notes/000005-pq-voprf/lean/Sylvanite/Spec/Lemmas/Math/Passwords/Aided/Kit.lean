import Sylvanite.Spec.Math.Passwords.Crowd.Cast
import Sylvanite.Spec.Passwords.CrowdOffline
import Sylvanite.Spec.Passwords.Hardening
import Sylvanite.Spec.Passwords.OprfTermsQ
import Sylvanite.Spec.Uc.QWrap
import Sylvanite.Spec.Lemmas.Math.Passwords.HardenOblDefs
import Sylvanite.Spec.Math.Passwords.Tape
/-! In the random-oracle world the adversary has no effect of its own. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc
open Sylvanite.Comp hiding pure

instance : IsEmpty (World.rom Bytes H encD).M.E := inferInstanceAs (IsEmpty Empty)

end Sylvanite.Pw
