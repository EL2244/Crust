-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- [aggregate_hash::frame::REGISTRY]
    Source: 'aggregate/hash/src/frame.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.aggregate_hash.frame.REGISTRY : Std.U8 := 0#u8

/-- [aggregate_hash::frame::C1]
    Source: 'aggregate/hash/src/frame.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.aggregate_hash.frame.C1 : Std.U8 := 1#u8

/-- [aggregate_hash::frame::C2]
    Source: 'aggregate/hash/src/frame.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.aggregate_hash.frame.C2 : Std.U8 := 2#u8

/-- [aggregate_hash::frame::LEVEL_0]
    Source: 'aggregate/hash/src/frame.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.aggregate_hash.frame.LEVEL_0 : Std.U8 := 16#u8

/-- [aggregate_hash::frame::KEY_BYTES]
    Source: 'aggregate/hash/src/frame.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.aggregate_hash.frame.KEY_BYTES : Std.Usize := 1952#usize

end aggregate_flat_verify_203
