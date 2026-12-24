import Sylvanite.Spec.Code.Pw.YardPlay
import Sylvanite.Spec.Math.Passwords.BridgeCost
/-! The view of a state of the code game of YardPlay as a state of the game of Spec/Passwords/Yard. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Harden
open Web (Desk Why)
open HardenPlay (long okCfg okNet)
open WebPlay (flaky ledger Lim Shelf answerC errC okDesk)
open AccountPlay (shelf nextV errandV renewalV)
variable {K St SK : Type}
def State.view (s : State K St SK) : Yard.State K St SK :=
  ⟨s.site.view, fun a => (s.records a).map bV, s.jobs.map (·.map (Prod.map errandV id)),
    s.renewals.map (·.map (Prod.map renewalV id)), s.held, s.past.map fun x => (x.1, x.2.1.map bV, x.2.2), s.first⟩

end Sylvanite.Impl.Pw.YardPlay
