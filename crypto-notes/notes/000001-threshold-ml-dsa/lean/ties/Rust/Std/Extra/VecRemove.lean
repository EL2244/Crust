import Rust.Std.Funs
/-! # Vec::remove -/
open Aeneas Aeneas.Std Result
/-- Vec::remove: the item at place i, and the others in order. It panics if there is no such place. -/
def alloc.vec.Vec.remove {T : Type} (_ : Type) (v : alloc.vec.Vec T) (i : Usize) : Result (T × alloc.vec.Vec T) :=
  match v.val[i.val]? with
  | some x => ok (x, .from (v.val.eraseIdx i.val) ((List.length_eraseIdx_le ..).trans v.property))
  | none => fail Error.panic
