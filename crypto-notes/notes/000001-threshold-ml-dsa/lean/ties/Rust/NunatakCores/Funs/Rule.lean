-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCores.Types
import Rust.NunatakCores.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : Ext]

/-- [nunatak_cores::rule::NONCE_RANGE]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.rule.NONCE_RANGE : Result Std.U64 := 1#u64 <<< 18#i32

/-- [nunatak_cores::rule::HINTS]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.rule.HINTS : Result Std.U64 := 1#u64 <<< 17#i32

/-- [nunatak_cores::rule::MASK_RANGE]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.rule.MASK_RANGE : Result Std.U64 := 1#u64 <<< 16#i32

/-- [nunatak_cores::rule::REMAINDER]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.rule.REMAINDER : Result Std.U64 := 1#u64 <<< 15#i32

/-- [nunatak_cores::rule::MARGIN]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.rule.MARGIN : Result Std.U64 := 1#u64 <<< 14#i32

/-- [nunatak_cores::rule::SETS]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.rule.SETS : Result Std.U64 := 1#u64 <<< 2#i32

/-- [nunatak_cores::rule::PART]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.rule.PART : Result Std.U64 := 1#u64 <<< 1#i32

/-- [nunatak_cores::rule::LOCK]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.rule.LOCK : Result Std.U64 := 1#u64 <<< 3#i32

/-- [nunatak_cores::rule::DROP_AT_FAIL]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.rule.DROP_AT_FAIL : Result Std.U64 := 1#u64 <<< 4#i32

/-- [nunatak_cores::rule::VOID]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.rule.VOID : Result Std.U64 := 1#u64 <<< 5#i32

/-- [nunatak_cores::rule::PAD_STEP]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.rule.PAD_STEP : Result Std.U64 := 1#u64 <<< 10#i32

/-- [nunatak_cores::rule::PADS]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.rule.PADS : Result Std.U64 := 1#u64 <<< 8#i32

/-- [nunatak_cores::rule::TAG_TARGET]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.rule.TAG_TARGET : Result Std.U64 := 1#u64 <<< 13#i32

/-- [nunatak_cores::rule::SPEND]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.rule.SPEND : Std.U64 := 1#u64

/-- [nunatak_cores::rule::PAD_VIEW]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.rule.PAD_VIEW : Result Std.U64 := 1#u64 <<< 12#i32

/-- [nunatak_cores::rule::TAGS]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.rule.TAGS : Result Std.U64 := 1#u64 <<< 7#i32

/-- [nunatak_cores::rule::PAD_MESSAGE]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.rule.PAD_MESSAGE : Result Std.U64 := 1#u64 <<< 11#i32

/-- [nunatak_cores::rule::PAD_ATTEMPT]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.rule.PAD_ATTEMPT : Result Std.U64 := 1#u64 <<< 9#i32

/-- [nunatak_cores::rule::APPROVALS]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.rule.APPROVALS : Result Std.U64 := 1#u64 <<< 19#i32

/-- [nunatak_cores::rule::ONCE]
    Source: 'nunatak-cores/src/rule.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.rule.ONCE : Result Std.U64 := 1#u64 <<< 6#i32

end nunatak_cores
