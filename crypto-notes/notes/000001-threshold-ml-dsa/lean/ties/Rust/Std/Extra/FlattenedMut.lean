import Rust.Std.Funs
/-! # as_flattened_mut -/
open Aeneas Aeneas.Std Result
/-- as_flattened_mut: the arrays end to end, and how new values go back, N to an array. -/
def core.slice.SliceArray.as_flattened_mut {T : Type} {N : Usize} (s : Slice (Std.Array T N)) :
    Result (Slice T × (Slice T → Slice (Std.Array T N))) := do
  let flat ← core.slice.SliceArray.as_flattened s
  ok (flat, fun y => .from (s.val.mapIdx fun i a =>
    if h : ((y.val.drop (N.val * i)).take N.val).length = N.val then .from _ h else a) (by simpa using s.property))
