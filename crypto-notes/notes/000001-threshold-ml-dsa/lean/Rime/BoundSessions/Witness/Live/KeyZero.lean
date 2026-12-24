import Rime.BoundSessions.Model.Signing
import Rime.BoundSessions.Witness.Live.KeyEval
import Rime.Witness.Live.KeyZero
namespace Rime.BoundSessions.Live
export Rime.Live (Toy)
end Rime.BoundSessions.Live
noncomputable section
namespace Rime.BoundSessions.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common

variable {y : Toy} {T : Signer y.G} (g : (z : Ora T) → z.Ans)
theorem val_piece (hy : y.Fit) (seed sid C) : val g (piece seed sid C) = some (0, 0) := by
  rw [piece, List.finRange_succ]
  simp only [pieceTries, val_bind, val_H, Option.bind_some, hy.piece, val_need]
  simp [hy.redraw]
theorem val_keyId (hy : y.Fit) (K sid i j) : val g (keyId K sid i j) = some 0 := by simp [keyId, hy.id]
end Rime.BoundSessions.Live
