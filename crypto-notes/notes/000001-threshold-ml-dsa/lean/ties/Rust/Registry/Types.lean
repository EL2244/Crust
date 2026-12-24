-- Written by code/translate.sh from the crate aggregate-registry. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Digest.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_registry

/-- [aggregate_registry::code::Coset]
    Source: 'aggregate/registry/src/code.rs' -/
structure code.Coset where
  points : alloc.vec.Vec Std.U32
  splits : alloc.vec.Vec Std.U32

/-- [aggregate_registry::rows::Rows]
    Source: 'aggregate/registry/src/rows.rs' -/
structure rows.Rows where
  keys : alloc.vec.Vec (Array Std.U32 256#usize)
  first : alloc.vec.Vec (Array Std.U32 256#usize)
  second : alloc.vec.Vec (Array Std.U32 256#usize)

end aggregate_registry
