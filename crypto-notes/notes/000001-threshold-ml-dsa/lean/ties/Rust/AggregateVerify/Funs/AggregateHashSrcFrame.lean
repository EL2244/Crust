-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_hash::frame::OUTER_DIGEST]
    Source: 'aggregate/hash/src/frame.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.aggregate_hash.frame.OUTER_DIGEST : Std.Usize := 4#usize

/-- [aggregate_hash::frame::LEVEL_0]
    Source: 'aggregate/hash/src/frame.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.aggregate_hash.frame.LEVEL_0 : Std.U8 := 16#u8

/-- [aggregate_hash::frame::C1]
    Source: 'aggregate/hash/src/frame.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.aggregate_hash.frame.C1 : Std.U8 := 1#u8

/-- [aggregate_hash::frame::outer_tree]:
    Source: 'aggregate/hash/src/frame.rs' -/
def _root_.aggregate_verify.aggregate_hash.frame.outer_tree (level : Std.Usize) : Result Std.U8 := do
  massert (level < 64#usize)
  if level = 0#usize
  then ok aggregate_hash.frame.C1
  else
    let i ← aggregate_hash.frame.LEVEL_0 - 1#u8
    let i1 ← lift (UScalar.cast .U8 level)
    i + i1

end aggregate_verify
