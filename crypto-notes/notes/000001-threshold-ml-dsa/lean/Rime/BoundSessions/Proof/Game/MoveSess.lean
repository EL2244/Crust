import Rime.BoundSessions.Proof.Game.MoveBase
import Rime.BoundSessions.Proof.Game.Sessions.MoveSess
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (setting counting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Moves

end Rime.BoundSessions.Model.Moves
noncomputable section
namespace Rime.BoundSessions.Model.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Masked
variable {ρ : Row} {W : World ρ.n} (h : Fin ρ.n)

theorem ask_answer (a : Held (setting ρ W)) (x : Ask (setting ρ W) (Masked.Point ρ W)) :
    (ask h x).via ((mvHeld h a).answer (T := signer ρ (counting W h))) = (a.answer (T := signer ρ W) x).via (ren h) := by
  cases x <;> rfl
end Rime.BoundSessions.Model.Moves
