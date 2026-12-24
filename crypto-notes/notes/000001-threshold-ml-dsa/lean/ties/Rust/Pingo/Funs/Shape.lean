-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::shape::CELL]
    Source: 'glaze/shared/src/shape.rs' -/
@[global_simps, irreducible] def _root_.pingo.shape.CELL : Std.I64 := 5592406#i64

/-- [pingo::shape::variances]:
    Source: 'glaze/shared/src/shape.rs' -/
def _root_.pingo.shape.variances (row : params.Row) : Result (Array Std.I64 2#usize) := do
  let active ← lift (UScalar.hcast .I64 row.active)
  let i ← row.dev1 * row.dev1
  let i1 ← i / active
  let i2 ← row.dev2 * row.dev2
  let i3 ← i2 / active
  let i4 ← i3 - shape.CELL
  ok (Array.make 2#usize [ i1, i4 ])

end pingo
