import Processor.JoinDef
import Quant.Model
/-! The adversary against the program, with its answers changed by a function that keeps a state of its own. -/
namespace MlDsa.Processor
open Skel
open Lang
open Problems (upd)

/-- The adversary A, with its answers changed by f; w is the state of f. -/
def through {C X R F W : Type} (f : W → C × X → R → R × W) (w : W) (A : Prog (C × X) R F) : Prog C R F :=
  (A.via (fun w q => .ask q.1 fun a => .ret (f w q a)) w).map (·.1)
/-- The same around a quantum adversary. -/
def throughQ {G : Q.Reg XQ Problems.Y} {C X R F W : Type} (f : W → C × X → R → R × W) (w : W) (A : Q.QP G (C × X) R F) : Q.QP G C R F :=
  (A.via (fun w q => .ask q.1 fun a => .ret (f w q a)) (fun _ => []) w).map (·.1)

end MlDsa.Processor
