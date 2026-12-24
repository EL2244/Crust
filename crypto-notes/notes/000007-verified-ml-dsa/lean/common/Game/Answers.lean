import Game.Oracles
/-! Byte strings, the answers of the game, and faults among its events. -/
namespace MlDsa
open Skel
open Problems (Y bytesOf upd)

abbrev Octets := List (Fin 256)
def Octets.nat (x : Octets) : Bytes := x.map (·.val)
inductive Ans where
  | y (y : Y)
  | seen (l : List Ev)

def Ev.isFault : Ev → Bool | .fault => true | _ => false

end MlDsa
