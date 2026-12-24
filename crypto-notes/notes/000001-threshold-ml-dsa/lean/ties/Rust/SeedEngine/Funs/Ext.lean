-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::ext::KEY_BYTES]
    Source: 'seed-engine/src/ext.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.ext.KEY_BYTES : Std.Usize := 1568#usize

/-- [seed_engine::ext::CIPHERTEXT_BYTES]
    Source: 'seed-engine/src/ext.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.ext.CIPHERTEXT_BYTES : Std.Usize := 1568#usize

end seed_engine
