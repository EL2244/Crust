import Sylvanite.Spec.Lemmas.Math.Nizk.Natural
/-! The partial oracle given by a log, and its relation to `simLog` and `romOracle`. -/
namespace Sylvanite.Nizk
open Merkle
variable {St Msg Leaf X D : Type}
section Rom
/-- The partial oracle given by a log. -/
def logOracle [DecidableEq (Q St Msg Leaf D)] (L : Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)) :
    Oracle Option St Msg Leaf D X where
  hash q := L.get (.inl q)
  xof q := L.get (.inr q)

theorem rel_log [DecidableEq (Q St Msg Leaf D)] (L : Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)) :
    Oracle.Rel (simLog L) romOracle (logOracle L) :=
  ⟨fun _ => Option.bind_fun_some _, fun _ => Option.bind_fun_some _⟩

end Rom

end Sylvanite.Nizk
