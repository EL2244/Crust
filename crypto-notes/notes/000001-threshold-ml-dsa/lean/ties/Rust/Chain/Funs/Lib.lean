-- Written by code/translate.sh from the crate chain-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Chain.Types
import Rust.Chain.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_core

variable [X : Ext]

/-- [chain_core::DIGEST]
    Source: 'core/src/lib.rs' -/
@[global_simps, irreducible] def DIGEST : Std.Usize := 48#usize

/-- [chain_core::NONE]
    Source: 'core/src/lib.rs' -/
@[global_simps, irreducible]
def NONE : Array Std.U8 48#usize := Array.repeat 48#usize 0#u8

/-- [chain_core::KEY]
    Source: 'core/src/lib.rs' -/
@[global_simps, irreducible] def KEY : Std.Usize := 1952#usize

/-- [chain_core::SIGNATURE]
    Source: 'core/src/lib.rs' -/
@[global_simps, irreducible] def SIGNATURE : Std.Usize := 3309#usize

end chain_core
