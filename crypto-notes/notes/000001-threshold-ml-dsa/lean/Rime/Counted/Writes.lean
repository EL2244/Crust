import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Statement.Machine
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
/-! # The bits that a program writes in its queries -/
noncomputable section
set_option exponentiation.threshold 1100
namespace Rime.Counted.Library.Core
open Classical Finset Shared.Games Shared.GamesRime Common Cost.Val
open Cost.Data (code)

instance {Q Q' : Type} {V : Q → Type} {V' : Q' → Type} [∀ x, Nonempty (V x)] [∀ x, Nonempty (V' x)] :
    ∀ x, Nonempty (Two V V' x) | .inl x => inferInstanceAs (Nonempty (V x)) | .inr x => inferInstanceAs (Nonempty (V' x))

/-- The calls that o marks have at most n bits together, on each path. -/
def _root_.Rime.Counted.Writes {Q α : Type} {R : Q → Type} [_root_.Cost.Data Q] (o : Q → Bool) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw l k, n => ∀ b ∈ l.support, Writes o (k b) n
  | .ask y k, n => let m := if o y then (code y).size else 0; m ≤ n ∧ ∀ r, Writes o (k r) (n - m)

end Rime.Counted.Library.Core
