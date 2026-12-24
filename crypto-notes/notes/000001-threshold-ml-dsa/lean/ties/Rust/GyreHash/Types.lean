-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_hash

/-- [gyre::field::Shares]
    Source: 'gyre/src/field.rs' -/
@[reducible]
def _root_.gyre_hash.field.Shares := alloc.vec.Vec Std.U32

end gyre_hash
