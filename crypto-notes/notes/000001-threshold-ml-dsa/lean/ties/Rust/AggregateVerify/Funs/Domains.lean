-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.InnerHash
import Rust.AggregateVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::domains::INDEX]
    Source: 'aggregate/verify/src/domains.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.domains.INDEX : Std.U64 := 30#u64

/-- [aggregate_verify::domains::SHARD]
    Source: 'aggregate/verify/src/domains.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.domains.SHARD : Std.U64 := 29#u64

/-- [aggregate_verify::domains::MAX_KEYS]
    Source: 'aggregate/verify/src/domains.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.domains.MAX_KEYS : Result Std.U64 := 1#u64 <<< 16#i32

/-- [aggregate_verify::domains::KEY]
    Source: 'aggregate/verify/src/domains.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.domains.KEY : Std.U64 := 32#u64

/-- [aggregate_verify::domains::OUTER_LEVEL]
    Source: 'aggregate/verify/src/domains.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.domains.OUTER_LEVEL : Result Std.U64 := inner_hash.OUTER_TAG

end aggregate_verify
