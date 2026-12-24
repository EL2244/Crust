import Rime.BoundSessions.Proof.Game.AllSame
import Rime.BoundSessions.Proof.Game.MoveAll
import Rime.BoundSessions.Proof.Game.Rare
import Rime.BoundSessions.Proof.Top
import Rime.BoundSessions.Witness.Live.KeySteps
namespace Rime.BoundSessions.Wide
export Rime.Wide (rare)
end Rime.BoundSessions.Wide
namespace Rime.BoundSessions.Model
theorem claims_of_held (H : Bounds) : Claims := claims_of_rest H rare least
theorem claims : Claims := claims_of_held ⟨Bound.claims.1, Whole.claims.1, Wide.claims.1⟩
end Rime.BoundSessions.Model
