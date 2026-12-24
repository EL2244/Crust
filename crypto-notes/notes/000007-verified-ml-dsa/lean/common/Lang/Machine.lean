import Lang.Sem
import Game.Oracles
/-! A program as a machine of the game. -/
namespace MlDsa.Lang
open Skel

/-- The events of one call, as a program over the two hash functions. -/
def Proc.events (p : Proc) (ins : List Bytes) : Orc (List Ev) :=
  ((p.run (m := StateT (List Ev) Orc) (fun q => StateT.lift (Prog.ask q .ret)) (fun e => modify (· ++ [e])) ins).run []).map (·.2)

end MlDsa.Lang
