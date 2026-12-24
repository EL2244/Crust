import Rime.Proof.Bound.Join
import Rime.Proof.Bound.Small
import Rime.Proof.Bound.SmallIdle
import Rime.Proof.Bound.Wit
import Rime.Proof.KeyGeneration.Top
import Rime.Proof.Sessions.All
namespace Rime.Bound
theorem claims : Claims := claims_of Keygen.claims (Share.sessions tools)
theorem all : Claims ∧ Passes ∧ Met ∧ Num.Claims ∧ Sized ∧ Idle := ⟨claims, passes, met, Num.claims, sized claims.2.2.1, idle⟩
end Rime.Bound
