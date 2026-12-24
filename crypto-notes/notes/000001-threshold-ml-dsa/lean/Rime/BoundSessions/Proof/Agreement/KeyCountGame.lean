import Rime.BoundSessions.Proof.Agreement.KeyPlan
import Rime.BoundSessions.Proof.Agreement.OldKeyCountGame
import Rime.BoundSessions.Proof.KeyGeneration.CountGame
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Cost cost_bind cost_call cost_elim cost_pure width)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (cost_check step)
end Rime.BoundSessions.Agreement.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Agreement.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G}
def ending (T : Signer G) (c : Event) (f : Forgery G) (s : State T) : X T Bool := s.description.elim (pure false) fun p => do
  (← (check p f.recoveryData).run).elim (pure false) fun g =>
    verdict T c (fun y => call (Ora.f y)) g.pk (under s.log g.gid) f.ctx f.msg f.first f.second
theorem cost_ending (c : Event) (f : Forgery G) (s : State T) : Cost (ending T c f s) (G.width + 18) :=
  (cost_elim (cost_pure _) fun _ => cost_bind (cost_check ..) fun _ =>
    cost_elim (cost_pure _) fun _ => cost_verdict (fun _ => cost_call _) ..).le (by omega)
end Rime.BoundSessions.Agreement.Keygen
