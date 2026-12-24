import Aeneas
/-! # Vec::clear -/
open Aeneas Aeneas.Std Result
/-- Vec::clear: no item is left. -/
def alloc.vec.Vec.clear {T : Type} (_ : Type) (_ : alloc.vec.Vec T) : Result (alloc.vec.Vec T) := ok (alloc.vec.Vec.new T)
