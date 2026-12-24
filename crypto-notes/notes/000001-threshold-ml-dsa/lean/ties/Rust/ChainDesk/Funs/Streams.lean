-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainDesk.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : chain_prepared.Ext]

/-- [chain_prepared::streams::KEYS]
    Source: 'prepared/src/streams.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.streams.KEYS : Std.U8 := 4#u8

/-- [chain_prepared::streams::TABLE]
    Source: 'prepared/src/streams.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.streams.TABLE : Std.U8 := 3#u8

/-- [chain_prepared::streams::BLOCK]
    Source: 'prepared/src/streams.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.streams.BLOCK : Std.U8 := 5#u8

/-- [chain_prepared::streams::HEAD]
    Source: 'prepared/src/streams.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.streams.HEAD : Std.U8 := 0#u8

/-- [chain_prepared::streams::PART]
    Source: 'prepared/src/streams.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.streams.PART : Std.U8 := 1#u8

end chain_prepared
