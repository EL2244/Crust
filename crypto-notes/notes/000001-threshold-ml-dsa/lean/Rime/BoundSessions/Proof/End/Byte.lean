import Rime.BoundSessions.Proof.Bound.Bound
import Rime.BoundSessions.Proof.Bound.Row
import Rime.BoundSessions.Proof.End.ByteSpec
import Rime.BoundSessions.Proof.HashBytes.Row
import Rime.Proof.End.Faces.Top
namespace Rime.BoundSessions.Bound
export Rime.Bound (FromPlain)
end Rime.BoundSessions.Bound
noncomputable section
namespace Rime.BoundSessions.Whole
open Classical Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Bound
theorem past {G : Setting} {T : Signer G} (C : Coding T) (whole : Bool) : FromPlain Call.isOra (Past C whole) :=
  fun _ n _ _ _ _ _ X o' _ d f c _ ⟨ans, Inv, r, s, g, _⟩ e h => by
    obtain rfl := funext h; subst e
    exact behind tools Hop.lasts G T C whole _ _ _ _ _ X o' d ans c f Inv n r s g
end Rime.BoundSessions.Whole
