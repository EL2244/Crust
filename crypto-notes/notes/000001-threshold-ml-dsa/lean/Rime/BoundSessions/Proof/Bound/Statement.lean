import Rime.BoundSessions.Proof.Bound.Statement.Rows
import Rime.BoundSessions.Proof.Recorded.Spec
import Rime.Proof.Bound.Statement
namespace Rime.BoundSessions.Recorded
export Rime.Recorded (points)
end Rime.BoundSessions.Recorded
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Pos alone calls named)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Names)
end Rime.BoundSessions.Bound
noncomputable section
namespace Rime.BoundSessions.Bound
open Classical Finset Shared.Games Common Rime.BoundSessions.Keygen
abbrev Foe {G : Setting} (T : Signer G) := Quantum.Attacker (Party G → Option G.W.identity.VK) (Call T) Call.Reply (Forgery G)
def Host : Prop := ∀ (G : Setting) (T : Signer G) c E z s,
  (game T c).host (.ora z) s = .ask (.inr z) (fun r => .ret (r, s)) ∧ (Recorded.game T E).host = (game T c).host
end Rime.BoundSessions.Bound
