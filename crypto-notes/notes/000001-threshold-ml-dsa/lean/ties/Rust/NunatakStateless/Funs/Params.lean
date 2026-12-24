-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStateless.Types
import Rust.NunatakStateless.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Ext]

/-- [nunatak_stateless::params::PARTIES]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.PARTIES : Std.Usize := 4#usize

/-- [nunatak_stateless::params::NONCE_LEN]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.NONCE_LEN : Std.Usize := 1280#usize

/-- [nunatak_stateless::params::NONCE_SPAN]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.NONCE_SPAN : Std.U32 := 4#u32

/-- [nunatak_stateless::params::MOST_ATTEMPTS]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.MOST_ATTEMPTS : Std.Usize := 16#usize

/-- [nunatak_stateless::params::LIMIT]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.LIMIT : Std.U32 := 1024#u32

/-- [nunatak_stateless::params::DRAWS]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.DRAWS : Std.U8 := 4#u8

/-- [nunatak_stateless::params::COMMIT_LEN]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.COMMIT_LEN : Std.Usize := 1536#usize

/-- [nunatak_stateless::params::PK_LEN]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.PK_LEN : Std.Usize := 1952#usize

/-- [nunatak_stateless::params::KEY_POLYS]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.KEY_POLYS : Std.Usize := 11#usize

/-- [nunatak_stateless::params::L]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.L : Std.Usize := 5#usize

/-- [nunatak_stateless::params::K]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.K : Std.Usize := 6#usize

/-- [nunatak_stateless::params::MOST_NONCES]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.MOST_NONCES : Std.Usize := 8#usize

/-- [nunatak_stateless::params::G]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.G : Std.U32 := 523776#u32

/-- [nunatak_stateless::params::GAMMA2]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.GAMMA2 : Std.I32 := 261888#i32

/-- [nunatak_stateless::params::GAMMA1]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.params.GAMMA1 : Result Std.I32 := 1#i32 <<< 19#i32

/-- [nunatak_stateless::params::BETA]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.BETA : Std.U32 := 196#u32

/-- [nunatak_stateless::params::OMEGA]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.OMEGA : Std.Usize := 55#usize

/-- [nunatak_stateless::params::MASK_LOW]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.MASK_LOW : Std.I32 := (-126)#i32

/-- [nunatak_stateless::params::MASK_VALUES]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.MASK_VALUES : Std.U32 := 252#u32

/-- [nunatak_stateless::params::MASK2_LOW]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.MASK2_LOW : Std.I32 := (-9)#i32

/-- [nunatak_stateless::params::MASK2_VALUES]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.MASK2_VALUES : Std.U32 := 18#u32

/-- [nunatak_stateless::params::T1_LOW]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.params.T1_LOW : Result Std.U32 := do
  let i ← 16#u32 * params.BETA
  592#u32 + i

/-- [nunatak_stateless::params::T1_END]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.params.T1_END : Result Std.U32 := do let i ← params.T1_LOW
                                                                  mldsa.ring.Q - i

/-- [nunatak_stateless::params::HINT_UP]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.HINT_UP : Std.I64 := 576#i64

/-- [nunatak_stateless::params::HINT_DOWN]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.HINT_DOWN : Std.I64 := 572#i64

/-- [nunatak_stateless::params::T3_LOW]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.params.T3_LOW : Result Std.U32 := do
  let i ← 8#u32 * params.BETA
  128#u32 + i

/-- [nunatak_stateless::params::T3_END]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.params.T3_END : Result Std.U32 := do
  let i ← mldsa.ring.Q - 64#u32
  let i1 ← 8#u32 * params.BETA
  i - i1

/-- [nunatak_stateless::params::SIG_LEN]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.params.SIG_LEN : Std.Usize := 3309#usize

end nunatak_stateless
