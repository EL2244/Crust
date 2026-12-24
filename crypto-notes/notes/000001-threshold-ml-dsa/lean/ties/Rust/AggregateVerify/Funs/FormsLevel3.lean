-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.TableAccumulator
import Rust.AggregateVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::forms::level3::SHOWN_WORDS]
    Source: 'aggregate/verify/src/forms/level3.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.forms.level3.SHOWN_WORDS : Result Std.Usize := do
  let i ← 16#usize * 6#usize
  let i1 ← 11#usize * 3#usize
  let i2 ← i + i1
  16#usize * i2

/-- [aggregate_verify::forms::level3::CARRIED_WORDS]
    Source: 'aggregate/verify/src/forms/level3.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.forms.level3.CARRIED_WORDS : Result Std.Usize := do
  let i ← forms.level3.SHOWN_WORDS
  let i1 ← table.accumulator.ACC_WORDS
  i + i1

end aggregate_verify
