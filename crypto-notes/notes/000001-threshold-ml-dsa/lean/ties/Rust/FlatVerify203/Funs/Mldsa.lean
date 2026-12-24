-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Funs.AggregateHashSrcFrame
import Rust.FlatVerify203.Funs.Fq
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- [aggregate_flat_verify_203::mldsa::L]
    Source: 'aggregate/flat-verify/src/mldsa.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_203.mldsa.L : Std.Usize := 5#usize

/-- [aggregate_flat_verify_203::mldsa::W1_BYTES]
    Source: 'aggregate/flat-verify/src/mldsa.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_203.mldsa.W1_BYTES : Std.Usize := 768#usize

/-- [aggregate_flat_verify_203::mldsa::K]
    Source: 'aggregate/flat-verify/src/mldsa.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_203.mldsa.K : Std.Usize := 6#usize

/-- [aggregate_flat_verify_203::mldsa::ntt_point]:
    Source: 'aggregate/flat-verify/src/mldsa.rs' -/
def _root_.aggregate_flat_verify_203.mldsa.ntt_point (i : Std.Usize) : Result Std.U32 := do
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← core.num.U8.reverse_bits i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← 2#u64 * i3
  let i5 ← i4 + 1#u64
  fq.powq 1753#u32 i5

/-- [aggregate_flat_verify_203::mldsa::N]
    Source: 'aggregate/flat-verify/src/mldsa.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_203.mldsa.N : Std.Usize := 256#usize

/-- [aggregate_flat_verify_203::mldsa::TAU]
    Source: 'aggregate/flat-verify/src/mldsa.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_203.mldsa.TAU : Std.Usize := 49#usize

/-- [aggregate_flat_verify_203::mldsa::DRAWS]
    Source: 'aggregate/flat-verify/src/mldsa.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_203.mldsa.DRAWS : Std.Usize := 1024#usize

/-- [aggregate_flat_verify_203::mldsa::KEY_BYTES]
    Source: 'aggregate/flat-verify/src/mldsa.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.mldsa.KEY_BYTES : Std.Usize := aggregate_hash.frame.KEY_BYTES

end aggregate_flat_verify_203
