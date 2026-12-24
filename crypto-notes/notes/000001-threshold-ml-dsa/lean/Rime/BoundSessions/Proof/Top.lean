import Rime.BoundSessions.Proof.Sessions.LoosenPass
import Rime.BoundSessions.Proof.Sessions.LoosenTop
import Rime.BoundSessions.Proof.Sessions.ShareAll
import Rime.BoundSessions.Proof.TopOf
namespace Rime.BoundSessions
theorem claims : Bound.Claims ∧ Whole.Claims ∧ Wide.Claims ∧ ForgeRows :=
  claims_of (Share.sessions tools) (fun _ _ => Loosen.loosens) (fun _ _ => Loosen.passed) fun _ _ j adds _ => Loosen.leads j adds
theorem Bound.claims : Claims := BoundSessions.claims.1
theorem Whole.claims : Whole.Claims := BoundSessions.claims.2.1
theorem Wide.claims : Wide.Claims := BoundSessions.claims.2.2.1
end Rime.BoundSessions
