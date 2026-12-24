import Rime.Proof.End.Faces.ByteSpec
import Rime.Proof.End.Faces.Top
import Rime.Proof.HashBytes.Row
noncomputable section
namespace Rime.Whole
open Classical Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Bound
theorem past {G : Setting} {T : Signer G} (C : Coding T) (whole : Bool) : FromPlain Call.isOra (Past C whole) :=
  fun _ n _ _ _ _ _ X o' _ d f c _ ⟨ans, Inv, r, s, g, _⟩ e h => by
    obtain rfl := funext h; subst e
    exact behind tools Hop.lasts G T C whole _ _ _ _ _ X o' d ans c f Inv n r s g
theorem endRows : EndRows := ⟨fun _ h _ _ _ x f _ r C whole => fourOpen_of h f x r (past C whole),
  fun _ h _ _ _ x f _ r C whole => fourMasked_of h f x r (past C whole)⟩
end Rime.Whole
