import MoulinBinary.Stmt
import Moulin.RedDef
/-! The adversary against the program: it turns the leakage of the program into that of the machine. -/
namespace Threshold.Moulin.On
open Skel Lang Processor

/-- A statement that shows the lengths of n arrays, from array a on. -/
def showLens : Nat → Nat → Stmt
  | 0, _ => .skip
  | n + 1, a => .seq (.ite (.len a) .skip .skip) (showLens n (a + 1))
/-- The program p, after a first step that shows the lengths of its six arrays. -/
def opened (p : Lang.Proc) : Lang.Proc := { p with body := .seq (showLens 6 0) p.body }
/-- Reads n lengths, and goes on as k. -/
def lengths (k : List Nat → Tr) : Nat → List Nat → Tr
  | 0, l => k l
  | n + 1, l => .get fun _ => .get fun w => lengths k n (l ++ w.getD [])

variable {ι : Type} (tr : ι → Entry → Processor.Place → List Nat → Tr)
/-- The entry that a command calls. -/
def called : Cmd XQ → Option Entry | .make _ => some .make | .start _ e .. | .call _ e .. => some e | .hear .. => some .hear | _ => none
/-- The answer of the machine from that of the program; none after a fault. -/
def answer (c : CmdOn ι) (a : Ans) : Option Ans :=
  match called c.1, a with
  | some e, .seen l => if l.any (·.isFault) then none else
      some (.seen ((lengths (fun n => tr c.2.1 e (c.2.2.place e n) n) 6 []).feed l).1)
  | _, a => some a
/-- The adversary against the program. After a fault the game is won, and it stops. -/
def wrap {F : Type} [Inhabited F] : Prog (CmdOn ι) Ans F → Prog (Cmd XQ) Ans F
  | .ret o => .ret o
  | .ask c k => .ask c.1 fun a => (answer tr c a).elim (.ret default) fun a => wrap (k a)
  | .coin d k => .coin d fun b => wrap (k b)
/-- The reductions for machine code: those for the program, on this adversary. -/
noncomputable def reduce (code : Entry → Lang.Proc) (room : E2E.Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com)
    (A : Prog (CmdOn ι) Ans Forgery) : (n k r g : Nat) → Red := Moulin.reduce (fun e => opened (code e)) room W (wrap tr A)

end Threshold.Moulin.On
