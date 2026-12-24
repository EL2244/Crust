import Small.GlueSeg
import Small.LowFace
/-! The entry. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

variable {c : Call} {L : Ops}
/-- sp after the pushes, and the place after the call of the body. -/
def Call.low (c : Call) : Nat := c.top - pace c.T * (stored c.T).length
def Call.after (c : Call) (L : Ops) : Nat :=
  (entryMid c.T (c.args.length - c.T.args.length) c.entry L).1 + (entryMid c.T (c.args.length - c.T.args.length) c.entry L).2.1
/-- The registers that were pushed lie on the stack. -/
def Saved (c : Call) (m : State) : Prop :=
  (∀ j r, (stored c.T)[j]? = some r → load m.mem (c.top - pace c.T * (j + 1)) 8 = rd c.P.regs r) ∧
    (c.T.pushes = true → load m.mem c.top 8 = c.P.back)

end Small
