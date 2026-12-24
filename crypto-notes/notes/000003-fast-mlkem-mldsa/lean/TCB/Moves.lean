import TCB.Bytes
import Isa.CmovLoad
/-! # Conditional moves in machine code -/
namespace PQ
open Isa Isa.Core
open Isa.Link (Object)

def _root_.Isa.Link.trap (x : Instr) : Bool := match x.mn with | .s .ud | .a .udf => true | _ => false

/-- In the model a `cmov` from memory always loads and does not show its condition. On x86-64, the bytes at the place of an instruction other than a trap are no such move. -/
def Moves (x : Program × Object) : Prop := x.2.a64 = false → ∀ c k i, x.1.code[k]? = some i → Link.trap i = false →
  ∃ y n, X86.decode ((x.2.link c).bytes.drop (x.2.labels.getD k 0)) = some (y, n) ∧ y.cmovLoad = false

end PQ
