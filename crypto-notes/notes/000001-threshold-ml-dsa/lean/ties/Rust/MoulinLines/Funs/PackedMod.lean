-- Written by code/translate.sh from the crate moulin-lines. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinLines.Types
import Rust.MoulinLines.Funs.PackedLayout
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_lines

variable [X : moulin_majority.Ext]

/-- [moulin_lines::packed::BIND_FIELD]
    Source: 'moulin/lines/src/packed/mod.rs' -/
@[global_simps, irreducible] def _root_.moulin_lines.packed.BIND_FIELD : Std.Usize := 1#usize

/-- [moulin_lines::packed::LATE_FIELD]
    Source: 'moulin/lines/src/packed/mod.rs' -/
@[global_simps, irreducible] def _root_.moulin_lines.packed.LATE_FIELD : Std.Usize := 3#usize

/-- [moulin_lines::packed::shown_at]:
    Source: 'moulin/lines/src/packed/mod.rs' -/
def _root_.moulin_lines.packed.shown_at (n : Std.Usize) : Result Std.Usize := do
  let i ← packed.layout.NONCES + 1#usize
  ok (UScalar.cast_fromBool .Usize (n = i))

end moulin_lines
