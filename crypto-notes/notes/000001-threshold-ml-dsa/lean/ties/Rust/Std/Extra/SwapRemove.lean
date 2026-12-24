import Rust.Std.Funs
/-! # Vec::swap_remove -/
open Aeneas Aeneas.Std Result
/-- Vec::swap_remove: the last item takes the place of item i. It panics past the end. -/
def alloc.vec.Vec.swap_remove {T : Type} (_ : Type) (v : alloc.vec.Vec T) (i : Usize) : Result (T × alloc.vec.Vec T) :=
  if h : i.val < v.val.length then
    ok (v.val[i.val], .from (v.val.set i.val (v.val.getLast (List.ne_nil_of_length_pos (by omega)))).dropLast
      (by have := v.property; simp only [List.length_dropLast, List.length_set]; omega))
  else fail .panic
