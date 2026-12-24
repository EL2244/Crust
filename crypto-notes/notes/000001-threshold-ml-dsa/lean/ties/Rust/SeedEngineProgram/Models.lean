import Rust.Std.Funs
/-! # A call of the standard library that the builder makes -/
open Aeneas Aeneas.Std Result
/-- The default of a triple, item by item. -/
def TupleVUT.Insts.CoreDefaultDefault.default {V U T : Type} (v : core.default.Default V) (u : core.default.Default U)
    (t : core.default.Default T) : Result (V × U × T) := do
  let a ← v.default
  let b ← u.default
  let c ← t.default
  ok (a, b, c)
