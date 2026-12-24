import Aeneas
import Rust.Std.Funs
/-! # The capacity of a vector, as a call that leaves the translated code -/
open Aeneas Aeneas.Std Result
namespace gyre_helped_room

/-- The call that leaves the translated code: a list does not fix the capacity of its buffer. -/
class Room where
  capacity : {T : Type} → alloc.vec.Vec T → Result Usize

/-- Vec::capacity. -/
def alloc.vec.Vec.capacity [X : Room] {T : Type} (_ : Type) (v : alloc.vec.Vec T) : Result Usize := X.capacity v
end gyre_helped_room
