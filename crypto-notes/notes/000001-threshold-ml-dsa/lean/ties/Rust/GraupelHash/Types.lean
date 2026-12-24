-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.GraupelFhe.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_hash

/-- [graupel::wire::Parts]
    Source: 'graupel/core/src/wire.rs' -/
@[reducible]
def _root_.graupel_hash.wire.Parts := zeroize.Zeroizing (alloc.vec.Vec Std.U8)

end graupel_hash
