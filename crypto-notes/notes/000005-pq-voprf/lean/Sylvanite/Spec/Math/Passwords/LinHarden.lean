import Sylvanite.Spec.Math.Passwords.BridgeDefs
import Sylvanite.Spec.Lemmas.Math.Passwords.Thief
/-! A map on the session states of a waiting hardening call. -/
namespace Sylvanite.Pw.Harden
open Final
variable {St St' : Type}
def Waiting.map (g : St → St') (p : Waiting St) : Waiting St' :=
  ⟨p.account, p.x, p.tag, p.record, p.states.map (Prod.map g id)⟩
end Sylvanite.Pw.Harden
