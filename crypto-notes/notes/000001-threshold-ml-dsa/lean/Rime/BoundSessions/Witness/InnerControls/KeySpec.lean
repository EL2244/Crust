import Rime.BoundSessions.Model.Protocol
import Rime.BoundSessions.Model.Signing
import Rime.Witness.Live.Spec
namespace Rime.BoundSessions.Live
export Rime.Live (Play)
end Rime.BoundSessions.Live
noncomputable section
namespace Rime.BoundSessions.Control
open Classical Finset Function Shared.Games Common Rime.BoundSessions.Live
variable {G : Setting} {T : Signer G}
abbrev Table (T : Signer G) := (z : Ora T) → z.Ans
end Rime.BoundSessions.Control
