-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.GraupelFhe.Funs
import Rust.Graupel.Funs
import Rust.GraupelReshare.Funs
import Rust.MoulinUnaided.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen_hash

/-- [graupel::wire::Parts]
    Source: 'graupel/core/src/wire.rs' -/
@[reducible]
def _root_.graupel_keygen_hash.graupel.wire.Parts := zeroize.Zeroizing (alloc.vec.Vec Std.U8)

end graupel_keygen_hash
