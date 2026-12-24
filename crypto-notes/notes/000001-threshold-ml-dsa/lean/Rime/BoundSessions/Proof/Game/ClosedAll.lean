import Rime.BoundSessions.Proof.Game.All
import Rime.BoundSessions.Proof.Game.Closed
import Rime.Proof.Bound.NumTop
import Rime.Proof.Bound.Wit
namespace Rime.BoundSessions.Model
export Rime.Model (claim)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Bound
export Rime.Bound (passes)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Model.Closed
theorem claim : Claim := claim_of claims.2.2.1 Rime.Num.claims Bound.passes
end Rime.BoundSessions.Model.Closed
