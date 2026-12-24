import Gyre.Async.Proof.Arith.Base1
import Gyre.Async.Proof.Forms.Shape

noncomputable section
namespace Gyre.Async.Arith
namespace Forms

def EndsOpen : List Sig → Prop
  | [] => True
  | .fresh _ :: L | .hash :: L => L ≠ [] ∧ EndsOpen L
  | _ :: L => EndsOpen L

end Forms
end Gyre.Async.Arith
