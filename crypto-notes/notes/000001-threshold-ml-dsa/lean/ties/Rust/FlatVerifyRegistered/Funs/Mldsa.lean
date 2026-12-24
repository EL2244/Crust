-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.AggregateHashSrcFrame
import Rust.FlatVerifyRegistered.Funs.Fq
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::mldsa::K]
    Source: 'aggregate/flat-verify/src/mldsa.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.mldsa.K : Std.Usize := 6#usize

/-- [aggregate_flat_verify_registered::mldsa::N]
    Source: 'aggregate/flat-verify/src/mldsa.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.mldsa.N : Std.Usize := 256#usize

/-- [aggregate_flat_verify_registered::mldsa::L]
    Source: 'aggregate/flat-verify/src/mldsa.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.mldsa.L : Std.Usize := 5#usize

/-- [aggregate_flat_verify_registered::mldsa::DRAWS]
    Source: 'aggregate/flat-verify/src/mldsa.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.mldsa.DRAWS : Std.Usize := 1024#usize

/-- [aggregate_flat_verify_registered::mldsa::KEY_BYTES]
    Source: 'aggregate/flat-verify/src/mldsa.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.mldsa.KEY_BYTES : Std.Usize := aggregate_hash.frame.KEY_BYTES

/-- [aggregate_flat_verify_registered::mldsa::W1_BYTES]
    Source: 'aggregate/flat-verify/src/mldsa.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.mldsa.W1_BYTES : Std.Usize := 768#usize

/-- [aggregate_flat_verify_registered::mldsa::ntt_point]:
    Source: 'aggregate/flat-verify/src/mldsa.rs' -/
def _root_.aggregate_flat_verify_registered.mldsa.ntt_point (i : Std.Usize) : Result Std.U32 := do
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← core.num.U8.reverse_bits i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← 2#u64 * i3
  let i5 ← i4 + 1#u64
  fq.powq 1753#u32 i5

end aggregate_flat_verify_registered
