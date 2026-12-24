-- Written by code/translate.sh from the crate aggregate-digest. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_digest

/-- [aggregate_digest::matrix::KeyMatrix]
    Source: 'aggregate/digest/src/matrix.rs' -/
structure matrix.KeyMatrix where
  entries : Array (Array Std.U64 256#usize) 36#usize

/-- [aggregate_digest::digest::Sum]
    Source: 'aggregate/digest/src/digest.rs' -/
structure digest.Sum where
  transforms : Array (Array Std.U64 256#usize) 107#usize

/-- [aggregate_digest::digest::Digest]
    Source: 'aggregate/digest/src/digest.rs' -/
structure digest.Digest where
  words : Array Std.U64 10272#usize

/-- [aggregate_digest::trapdoor::Trapdoor]
    Source: 'aggregate/digest/src/trapdoor.rs' -/
structure trapdoor.Trapdoor where
  transforms : Array (Array Std.U64 256#usize) 32#usize

end aggregate_digest
