import Rime.BoundSessions.Model.Protocol
import Rime.BoundSessions.Model.Signing
import Rime.Proof.Recorded.Spec
namespace Rime.BoundSessions.Recorded
export Rime.Recorded (Notion verdict)
end Rime.BoundSessions.Recorded
noncomputable section
namespace Rime.BoundSessions.Recorded
open Classical Finset Function Shared.Games Common
variable {G : Setting}
def game (T : Signer G) (Trivial : Notion G) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  { BoundSessions.game T .released with
    last := fun f s => Hop.lower <| s.description.elim (pure false) fun p => do
      (← (check p f.recoveryData).run).elim (pure false) fun g =>
        verdict Trivial (fun y => call (Ora.f y)) g.pk (under s.log g.gid) f.ctx f.msg f.first }

end Rime.BoundSessions.Recorded
