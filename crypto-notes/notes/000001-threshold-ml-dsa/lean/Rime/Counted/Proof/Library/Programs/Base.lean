import Common.Hops.Proof.Eval
import Quantum.Proof.BaseServe
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Cost
noncomputable section
namespace Rime.Counted.Library.Programs
open Classical Finset Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val
open Cost.Data (code)
variable {α β : Type}

def fits (b : ℕ) (r : _root_.Cost.Rep α) : _root_.Cost.Rep α := fun a w => r a w ∧ w.size ≤ b
instance (priority := 430) {E v c b m} {_ : Data α} {f : α → β} {r : _root_.Cost.Rep β} [h : Ev E v f (fits b (table r)) c m] :
    Ev E v f (table r) c m := h.as fun _ g => g.1

end Rime.Counted.Library.Programs
