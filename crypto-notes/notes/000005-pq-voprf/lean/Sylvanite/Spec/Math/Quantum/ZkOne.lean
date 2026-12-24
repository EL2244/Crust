import Sylvanite.Spec.Lemmas.Math.Quantum.Equiv
import Sylvanite.Spec.Math.Quantum.ZkDefs
import Sylvanite.Spec.Math.Nizk.Adapter
import Sylvanite.Spec.Leak.Nizk
import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
/-!
Oracle answers for a simulator that programs one point: the hash of round 0 is answered by a given value and its input
noted, and the challenge of round 1 by a given value, noted on request.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Nizk
open Quantum Privacy
variable {St Msg Leaf X D : Type} [Inhabited D] [Inhabited X] [Inhabited Msg] [Inhabited Leaf] [Fintype D]
  [Fintype X] [DecidableEq (Q St Msg Leaf D)]
local notation "𝓛" => Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)

/-- Answers the hash of round 0 by `h` and notes its input; answers the next challenge by `x`
and, if `b`, notes it too. -/
def pin (b : Bool) (h : D) (x : X) : ∀ q : (Q St Msg Leaf D), 𝓛 → Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) ((Ans St Msg Leaf D X) q × 𝓛)
  | .inl (.absorb 0 a m), E => pure (h, ⟨.inl (.absorb 0 a m), h⟩ :: E)
  | .inr (.chal 1 a), E => pure (x, if b then ⟨.inr (.chal 1 a), x⟩ :: E else E)
  | q, E => (·, E) <$> Comp.ask q

end Sylvanite.Nizk
