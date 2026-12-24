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

/-- [aggregate_verify::layout::Stack]
    Source: 'aggregate/verify/src/layout.rs' -/
structure layout.Stack where
  mu_max : Std.Usize
  m_max : Std.Usize
  lty : Std.Usize

end aggregate_verify
