import Quant.CellsDef
import Quant.Q.Coll
/-! Algorithms whose classical queries all meet a predicate. -/
namespace MlDsa.Quant
open Skel Skel.Q Classical
variable {X Y L T Ω : Type} [FinSum.FinT Y]

variable {R : Reg X Y}
/-- All classical queries meet p. -/
def QAsks {Q A α : Type} (p : Q → Prop) : QP R Q A α → Prop
  | .ret _ => True
  | .ask q k => p q ∧ ∀ a, QAsks p (k a)
  | .coin d k => ∀ b, d.Supp b → QAsks p (k b)
  | .meas _ k => ∀ o, QAsks p (k o)
  | .qry _ k => QAsks p k
end MlDsa.Quant
