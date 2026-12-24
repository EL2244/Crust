import Sylvanite.Spec.Code.ProtoDefs
import Sylvanite.Spec.Math.Protocol.Bytes.EncodeInj
import Sylvanite.Spec.Lemmas.Traced.LogicMore
import Sylvanite.Spec.Math.Cost.DriveRule
/-! Costs for `Upper`: the steps of each operation, what it uses of the budget 2^63, and `Upper.Fit`. -/
open Aeneas Aeneas.Std sylvanite_reduce

namespace Sylvanite.Cost
open Final Impl Leak Privacy Machine _root_.Sylvanite.Comp
variable {X α : Type} {RX : X → Type}

/-- The steps of an operation. -/
def opCost : TOp → ℕ
  | .tick n => n
  | .word => 1
  | .hash b => 697 * b.length + 2642
  | .priv b => 697 * b.length + 8267
  | .put b _ => 502 * b.length + 647
  | .mark => 2
  | .undo => 4210

/-- What an operation uses of the budget 2^63: long strings use all of it. -/
def opUse : TOp → ℕ
  | .hash b | .priv b | .put b _ => if b.length < 2 ^ 31 then 0 else 2 ^ 64
  | .mark | .undo => 1
  | _ => 0

/-- Short strings, and fewer than 2^63 marks and undos. -/
def Upper.Fit (U : Upper X RX α) : Prop := ∃ m < 2 ^ 63, U.Cost (Sum.elim opUse fun _ => 0) m

end Sylvanite.Cost
