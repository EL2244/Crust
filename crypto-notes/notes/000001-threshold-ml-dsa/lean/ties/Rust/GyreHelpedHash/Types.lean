-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped_hash

/-- [gyre_helped::hash::Stream]
    Source: 'gyre-helped/src/hash.rs' -/
@[reducible]
def _root_.gyre_helped_hash.hash.Stream := mldsa.keccak.Stream

end gyre_helped_hash
