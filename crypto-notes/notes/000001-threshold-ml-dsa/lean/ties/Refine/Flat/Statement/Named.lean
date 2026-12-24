import Refine.Flat.Statement.Framing
import Aggregate.Outer.Statement.Named

/-! # The two calls on a list of keys

The first call gives the name of the list, and the second hashes the keys under that name. -/

noncomputable section
namespace Refine.Flat
open Aggregate.Iop Aggregate.Iop.Compile Aggregate.Outer Refine.Aggregate

variable {T : Sorts}
/-- A cell with no name. -/
def unnamed {I : Type} : Cell (Named T I) → Cell T
  | .leaf t x r => .leaf t x r
  | .node p a b => .node p a b
  | .keys l => .keys l.2
  | .round c i v m => .round c i v m
/-- The frames Φ of rounds and trees, and the frames of both calls on a list, whose words are given by words. -/
def Framing.named (Φ : Framing (Option (Fin 8 → Word) × Cell T)) (words : T.Keys → List Word) :
    Framing (Option (Fin 8 → Word) × Cell (Named T (Fin 8 → Word))) where
  frame
    | (none, .keys (none, l)), _ => begun "aggregate/flat-name" 0 ++ le 8 (words l).length ++ bytesOf (words l)
    | (none, .keys (some nm, l)), _ => begun "aggregate/flat-keys" nm ++ le 8 (words l).length ++ bytesOf (words l)
    | (k, c), j => Φ.frame (k, unnamed c) j
  width
    | (none, .keys _) => 8
    | (k, c) => Φ.width (k, unnamed c)

end Refine.Flat
