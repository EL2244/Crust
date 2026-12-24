import Rime.Proof.End.Faces.Spec
import Rime.Proof.Shake.RowsSpec
noncomputable section
namespace Rime.Shake.Rows
open Classical Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
def EndHeld : Prop := Always fun ρ W₀ _ σ lab _ S c => ∀ (C' : PieceSet (Model.setting ρ (marked W₀ lab σ))) ld y r, Bound.Fit C' ld →
  FourMasked C' ld y r fun j n _ _ _ _ _ X o F data fits => Over S c X o F data fits j n
end Rime.Shake.Rows
