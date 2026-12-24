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

/-- [aggregate_verify::inner_hash::Hasher]
    Source: 'aggregate/verify/src/inner_hash.rs' -/
structure inner_hash.Hasher (D : Std.Usize) where
  s : Array Std.U64 25#usize
  blk : Array Std.U64 16#usize
  n : Std.Usize
  left : Std.Usize
  len : Std.Usize

end aggregate_verify
