import Rime.Proof.Identity.Game.More
import Rime.Proof.Identity.SessJoin
import Rime.Proof.Identity.Top
import Rime.Witness.Identity
open Rime.Identity Rime.Witness.Identity
namespace Rime.Model.Identity
theorem claims : Claims := claims_of hop
theorem more : More := more_of hop
theorem keys : Hop ∧ Identity.Row ∧ Witness.Identity.Claims := ⟨hop, row, Witness.Identity.claims⟩
theorem openForm : Session.Claims ∧ Session.Sessions ∧ Session.Both :=
  ⟨Session.claims, Session.sessions, Session.both_of hop⟩
end Rime.Model.Identity
