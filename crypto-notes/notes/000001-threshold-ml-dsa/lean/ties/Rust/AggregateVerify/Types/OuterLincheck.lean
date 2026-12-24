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

/-- [aggregate_verify::outer::lincheck::Front]
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
structure outer.lincheck.Front (F : Type) where
  rho : alloc.vec.Vec F
  slices : alloc.vec.Vec F

end aggregate_verify
