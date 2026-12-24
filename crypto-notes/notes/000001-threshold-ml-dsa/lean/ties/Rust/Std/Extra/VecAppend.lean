import Aeneas
/-! # Vec::append -/
open Aeneas Aeneas.Std Result
/-- The first vector takes the entries of the second, which is left empty. It panics past the greatest length. -/
def alloc.vec.Vec.append {T : Type} (_ : Type) (v w : alloc.vec.Vec T) : Result (alloc.vec.Vec T × alloc.vec.Vec T) :=
  if h : (v.val ++ w.val).length ≤ Usize.max then ok (.from (v.val ++ w.val) h, alloc.vec.Vec.new T) else fail .panic
