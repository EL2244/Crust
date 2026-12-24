import Rust.Std.Funs
/-! # A call of the standard library that only the bound forms of the crate pingo make -/
open Aeneas Aeneas.Std Result

/-- reserve_exact changes no item. The allocator is taken never to refuse. -/
def alloc.vec.Vec.reserve_exact {T : Type} (_ : Type) (v : alloc.vec.Vec T) (_ : Usize) : Result (alloc.vec.Vec T) := ok v
