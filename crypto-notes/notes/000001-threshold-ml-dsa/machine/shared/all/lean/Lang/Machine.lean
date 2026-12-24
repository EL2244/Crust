import Lang.Sem
import Calls.Base
/-! A program as a machine of the game. -/
namespace Threshold.Lang
open Skel

/-- The events of one call, as a program over the three hash functions. -/
def Proc.events (p : Proc) (ins : List Bytes) : Orc (List (Ev Store)) :=
  ((p.run (m := StateT (List (Ev Store)) Orc) (fun q => StateT.lift (Prog.ask q .ret)) (fun e => modify (· ++ [e])) ins).run []).map (·.2)

end Threshold.Lang
