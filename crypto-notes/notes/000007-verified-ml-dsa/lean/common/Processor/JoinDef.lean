import Processor.Game
import Lang.EraseDef
import Orc.Point
import Orc.EnvDef
import Basic.Numbers
import Problems.Polys
import Problems.Filter.Block
/-! Programs that show their lengths first, and transducers from the events of the program to those of the machine. -/
namespace MlDsa.Processor
open Skel Lang
open Problems (upd)

/-- Shows the lengths of n arrays from number a on; opened p shows those of its four arrays first. -/
def showLens : Nat → Nat → Stmt
  | 0, _ => .skip
  | n + 1, a => .seq (.ite (.len a) .skip .skip) (showLens n (a + 1))
def opened (p : Proc) : Proc := { p with body := .seq (showLens 4 0) p.body }
/-- Reads n lengths, and goes on as k. -/
def lengths (k : List Nat → Tr) : Nat → List Nat → Tr
  | 0, l => k l
  | n + 1, l => .get fun _ => .get fun w => lengths k n (l ++ w.getD [])

/-- For each entry and place: from the events of the program to those of the machine. -/
abbrev Trs (ε : Type) := ε → Place → Tr
/-- The transducer of a call of the entry e. -/
def first {ε : Type} (tr : Trs ε) (H : Shell ε) (e : ε) : Tr := lengths (fun l => tr e (H.place e l)) 4 []
end MlDsa.Processor
