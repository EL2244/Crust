import Small.GlueSeg
import Small.LowFace
/-! The entry. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Ir

/-- The entry code stands at c.entry, for w + w' bytes of workspace and the body i. -/
structure Gated (c : Call) (m0 : Array Nat) (w w' : Nat) (i : Info) (L : Ops) : Prop where
  two : Two c.T
  is_ : isEntry c.T (c.args.length - c.T.args.length) w w' (burnt c.T c.I.stack) i.at_ c.entry L = true
  chain : Chain c m0 c.entry L
  place : i.at_ ≤ c.I.bytes.length
  args : 9 ≤ c.args.length ∧ c.args.length ≤ 10 ∧ c.args.take 2 = [c.P.io, c.P.work]
  work : c.work = w + w' ∧ (w + w') % 16 = 0 ∧ w + w' < 2 ^ 32 ∧ 128 ≤ i.room ∧ i.room ≤ w + w'
  stack : pace c.T * (stored c.T).length + over c.T + i.deep ≤ c.I.stack ∧ c.I.stack % 16 = 0 ∧ 512 ≤ c.I.stack ∧ c.I.stack < 2 ^ 19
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
