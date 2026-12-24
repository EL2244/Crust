import Rime.BoundSessions.Proof.Game.Sessions.MoveBase
noncomputable section
namespace Rime.BoundSessions.Model.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} (h : Fin ρ.n)

theorem second_eq {a b : SecondEntry (setting ρ W) × W.identity.Sig} : ((mvSecond h a.1, a.2) = (mvSecond h b.1, b.2)) = (a = b) := by
  obtain ⟨⟨_, _⟩, _⟩ := a; obtain ⟨⟨_, _⟩, _⟩ := b; simp [mvSecond]
theorem third_eq {a b : ThirdEntry (setting ρ W)} : (moveThird h a = moveThird h b) = (a = b) := by
  cases a; cases b; simp [moveThird]
end Rime.BoundSessions.Model.Moves
