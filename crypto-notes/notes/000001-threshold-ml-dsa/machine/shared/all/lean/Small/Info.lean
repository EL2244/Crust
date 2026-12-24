import Small.Ir
import Small.Call
/-! What the parts of the proof know of callees. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

/-- Of a callee: place in the binary, bytes of workspace from its frame on, bytes of stack below its return address, steps, and
whether register 0 holds its result. -/
structure Info where
  (at_ room deep cost : Nat)
  res : Bool
def Ir.Code.calls : Code → List Nat
  | .seq a b | .ite _ _ _ a b => a.calls ++ b.calls
  | .loop _ _ _ b => b.calls
  | .call f .. => [f]
  | _ => []
/-- Callees fit into the room of the caller and are of lower rank. -/
def ranked (tbl : Nat → Option Info) (me : Info) (q : Fn) : Bool :=
  q.frame ≤ me.room && q.body.calls.all fun g => (tbl g).any fun i => q.frame + i.room ≤ me.room && i.deep < me.deep
def Call.env (c : Call) (O : Oracle) (P : Nat → Option Callee) : Env := ⟨O, c.P.code, c.P.io, c.durable, P⟩

end Small
