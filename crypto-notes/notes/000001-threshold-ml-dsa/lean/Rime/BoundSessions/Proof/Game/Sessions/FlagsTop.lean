import Quantum.Proof.BaseServe
import Rime.BoundSessions.Proof.Game.Sessions.FlagsSpec
import Rime.BoundSessions.Proof.Game.Sessions.Spec
noncomputable section
namespace Rime.BoundSessions.Model.Flags
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {W : World ρ.n}

theorem Wired.masked {w : Encoding.Wire (setting ρ W)} (h : Wired w) : Model.Wired w := ⟨h.1, h.2.1, .inr h.2.2⟩
end Rime.BoundSessions.Model.Flags
