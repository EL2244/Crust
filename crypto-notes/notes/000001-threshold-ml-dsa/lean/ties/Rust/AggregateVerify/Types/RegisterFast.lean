-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- Trait declaration: [aggregate_verify::register::fast::Runner]
    Source: 'aggregate/verify/src/register/fast.rs' -/
structure register.fast.Runner (Self : Type) where
  run : Self → Std.Usize → Dyn (fun _dyn => core.ops.function.Fn _dyn Std.Usize
    Unit) → Result Unit

end aggregate_verify
