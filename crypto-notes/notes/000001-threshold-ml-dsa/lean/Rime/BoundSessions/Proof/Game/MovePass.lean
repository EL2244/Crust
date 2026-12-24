import Rime.BoundSessions.Proof.Game.MoveBase
import Rime.BoundSessions.Proof.Game.Sessions.MovePass
namespace Rime.BoundSessions.Model
export Rime.Model (Keys Output counting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Moves

end Rime.BoundSessions.Model.Moves
noncomputable section
namespace Rime.BoundSessions.Model.Moves
open Classical Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type} (h : Fin ρ.n)
def mvCall : O ⊕ Move ρ W → O ⊕ Move ρ (counting W h) := Sum.map id (moveMove h)
def backCall : (y : O ⊕ Move ρ W) → Upper ρ (counting W h) Rep (mvCall h y) → Upper ρ W Rep y
  | .inl _, r => r | .inr y, r => backReply h y r
theorem move_named (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W Rep) (Output ρ W)) :
    move h A = named (mvCall h) (backCall h) (mvOut h) A := funext fun vk =>
  congrArg (fun g => mvOut h <$> (A vk).via g) (funext fun | .inl _ => rfl | .inr _ => rfl)
theorem left_mv (y : O ⊕ Move ρ W) : (mvCall h y).isLeft = y.isLeft := by cases y <;> rfl
theorem move_bounds (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W Rep) (Output ρ W)) (v : Gains)
    (hv : v.Bounds Sum.isLeft A) : v.Bounds Sum.isLeft (move h A) :=
  move_named h A ▸ named_bounds _ _ _ (left_mv h) A v hv
theorem move_sends (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W Rep) (Output ρ W)) (N : ℕ)
    (hN : Sends Sum.isLeft A N) : Sends Sum.isLeft (move h A) N :=
  move_named h A ▸ named_sends _ _ _ (left_mv h) A N hN
end Rime.BoundSessions.Model.Moves
