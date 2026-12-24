import Sylvanite.Spec.Lemmas.Math.Quantum.ChainLink
/-! Queries to the proof system's oracle answered from the linked oracle, and the lift of hash inputs under a link. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Privacy
open Sylvanite.Comp hiding pure
variable {St Msg Leaf X D Lk : Type}
/-- A query to the proof system's oracle, answered from the linked oracle. -/
def linkQ : ∀ q : Q St Msg Leaf D,
    Comp (QL St Msg Leaf D Lk) (AL St Msg Leaf D X Lk) (Ans St Msg Leaf D X q)
  | .inl q => (Oracle.link romOracle).hash q
  | .inr q => (Oracle.link romOracle).xof q

variable [Fintype D] [Nonempty D] [Fintype Lk] [Nonempty Lk] [DecidableEq (Q St Msg Leaf D)]
  [DecidableEq (QL St Msg Leaf D Lk)]
/-- The input of the linked oracle that stands for a hash input, given the link `k`. -/
def HQ.lift (k : Lk) : HQ St Msg Leaf D → HQ St (Lk × Msg) Leaf D
  | .init st => .init st
  | .root a b => .root a b
  | .absorb i h m => .absorb i h (k, m)
  | .leaf i v => .leaf i v
  | .node i a b => .node i a b

end Sylvanite.Nizk
