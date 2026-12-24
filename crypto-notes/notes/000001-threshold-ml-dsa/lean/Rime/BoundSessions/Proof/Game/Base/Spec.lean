import Rime.BoundSessions.Proof.ExpandA.Spec
import Rime.BoundSessions.Proof.Game.Base.Down
import Rime.Proof.Claims
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit Pos alone calls)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Model
export Rime.Model (Drawless setting Sound Wired claim counting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Bound
export Rime.Bound (Choice Choice.Ok Fit)
end Rime.BoundSessions.Bound
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen

def Face.Steady {G : Setting} {T : Signer G} (Φ : Face T) : Prop :=
  (∀ z, Countable (Φ.V z)) ∧ (∀ o, Drawless (Φ.shown o)) ∧ ∀ z, Drawless (Φ.text z)

end Rime.BoundSessions.Model
