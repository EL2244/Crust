import Rime.Estimates.Repair.Proof.HashBytes.Plan
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
variable [Caps]
def Back : Prop := ∀ G (T : Signer G) (C : Coding T) whole l Inv A, C.Sound → Orderly C l Inv →
  let B := (toTyped C whole).run A
  (typed l).chance B ≤ (mid C whole l).chance A + (rarely l).chance B + (halved T).chance B
end Rime.Estimates.Repair.Whole
