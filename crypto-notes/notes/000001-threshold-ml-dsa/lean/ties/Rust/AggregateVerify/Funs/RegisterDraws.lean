-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::register::draws::address]:
    Source: 'aggregate/verify/src/register/draws.rs' -/
def _root_.aggregate_verify.register.draws.address (tr : Array Std.U8 64#usize) : Result Std.U64 := do
  let i ← Array.index_usize tr 0#usize
  let i1 ← Array.index_usize tr 1#usize
  let i2 ← Array.index_usize tr 2#usize
  let i3 ← Array.index_usize tr 3#usize
  let i4 ← Array.index_usize tr 4#usize
  let i5 ← Array.index_usize tr 5#usize
  let i6 ← Array.index_usize tr 6#usize
  let i7 ← Array.index_usize tr 7#usize
  ok (core.num.U64.from_le_bytes
    (Array.make 8#usize [ i, i1, i2, i3, i4, i5, i6, i7 ]))

end aggregate_verify
