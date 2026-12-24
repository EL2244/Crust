import Rime.Counted.Proof.Library.Field.Prime
import Rime.Counted.Proof.Library.Run.Lawful
import Rime.Counted.Proof.Library.Witness.Win
import Rime.Witness.Live.KeyEval
noncomputable section
set_option exponentiation.threshold 1100
namespace Rime.Counted.Library.Leaves.Met
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Counted.Library.Named
open Common.Hop (raise)
variable {α β σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

theorem leaves_via {T : α → Prop} (h : (x : Q) → Prog Q' R' (R x)) : ∀ {p : Prog Q R α}, Leaves T p → Leaves T (p.via h)
  | .ret _, u => u
  | .draw .., u => fun b => leaves_via h (u b)
  | .ask x k, u => leaves_after (f := fun r => (k r).via h) (fun r => leaves_via h (u r)) (h x)

end Rime.Counted.Library.Leaves.Met
