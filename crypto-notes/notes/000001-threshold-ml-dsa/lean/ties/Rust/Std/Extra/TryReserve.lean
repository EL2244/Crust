import Rust.Std.Funs
/-! # Vec::try_reserve_exact -/
open Aeneas Aeneas.Std Result
/-- try_reserve_exact changes no item. The allocator is taken never to refuse. -/
structure alloc.collections.TryReserveError
def alloc.vec.Vec.try_reserve_exact {T : Type} (_ : Type) (v : alloc.vec.Vec T) (_ : Usize) :
    Result (core.result.Result Unit alloc.collections.TryReserveError × alloc.vec.Vec T) := ok (.Ok (), v)
