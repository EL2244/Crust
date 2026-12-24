import Rime.BoundSessions.Proof.Game.Base.Spec
import Rime.Witness.HonestStatement
open Common
namespace Rime.BoundSessions.Model
export Rime.Model (setting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Honest
export Rime.Witness.Honest (Kind)
end Rime.BoundSessions.Model.Honest
noncomputable section
namespace Rime.BoundSessions.Model.Honest
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n}

def role : Run (setting ρ W) → Dig | .one _ rs _ | .two _ rs .. | .three _ rs .. | .four _ rs .. => rs
structure Made (ρ : Row) (W : World ρ.n) where (E : PieceSet (setting ρ W) → Pair) (got : Fin ρ.n → Group (setting ρ W) × Held (setting ρ W))
def Agreed (g : Group (setting ρ W)) (E : PieceSet (setting ρ W) → Pair) (a : Fin ρ.n → Held (setting ρ W)) : Prop :=
  (∀ C, g.img C = Common.image g.A (E C)) ∧ ∀ i, (a i).i = i ∧ (∀ C, i ∉ C.1 → (a i).E C = E C) ∧ ∀ j ≠ i, (a i).pairKeys j = (a j).pairKeys i
end Rime.BoundSessions.Model.Honest
