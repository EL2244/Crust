import Rime.Proof.End.Faces.ShakeSpec
import Rime.Proof.End.Faces.Top
import Rime.Proof.Shake.Rows
noncomputable section
namespace Rime.Shake.Rows
open Classical Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
theorem endHeld : EndHeld := fun ρ hρ W₀ VK σ lab w S c hw ok _ _ y r f =>
  fourMasked_of hρ f y r fun _ n _ _ _ _ _ X o _ d g k _ ⟨ans, Inv, a, s, u, _⟩ e h => by
    obtain rfl := funext h; subst e
    exact behind ρ hρ W₀ VK σ lab w S c hw ok _ _ _ _ _ X o d ans k g Inv n a s u
end Rime.Shake.Rows
