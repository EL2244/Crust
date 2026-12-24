-- Written by code/translate.sh from the crate nunatak. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nunatak.Types
import Rust.Nunatak.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak

variable [X : Ext]

/-- [nunatak::params::NONCE_LEN]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.NONCE_LEN : Std.Usize := 1280#usize

/-- [nunatak::params::COMMIT_LEN]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.COMMIT_LEN : Std.Usize := 1536#usize

/-- [nunatak::params::TAG_ROWS]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.TAG_ROWS : Std.Usize := 9#usize

/-- [nunatak::params::G]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.G : Std.U32 := 523776#u32

/-- [nunatak::params::L]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.L : Std.Usize := 5#usize

/-- [nunatak::params::K]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.K : Std.Usize := 6#usize

/-- [nunatak::params::LANES]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.LANES : Std.Usize := 16#usize

/-- [nunatak::params::LEVELS]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.LEVELS : Std.Usize := 5#usize

/-- [nunatak::params::PK_LEN]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.PK_LEN : Std.Usize := 1952#usize

/-- [nunatak::params::EARLY_BITS]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.EARLY_BITS : Std.U32 := 16#u32

/-- [nunatak::params::LATE_BITS]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.LATE_BITS : Std.U32 := 7#u32

/-- [nunatak::params::HINT_DOWN]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.HINT_DOWN : Std.I32 := 429#i32

/-- [nunatak::params::HINT_UP]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.HINT_UP : Std.I32 := 432#i32

/-- [nunatak::params::COMMIT_CELL]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.COMMIT_CELL : Std.U32 := 512#u32

/-- [nunatak::params::BETA]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.BETA : Std.U32 := 196#u32

/-- [nunatak::params::T1_LOW]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.params.T1_LOW : Result Std.U32 := do
  let i ← 16#u32 * params.BETA
  params.COMMIT_CELL + i

/-- [nunatak::params::T1_END]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.params.T1_END : Result Std.U32 := do let i ← params.T1_LOW
                                                        mldsa.ring.Q - i

/-- [nunatak::params::OMEGA]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.OMEGA : Std.U32 := 55#u32

/-- [nunatak::params::GAMMA2]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.GAMMA2 : Std.U32 := 261888#u32

/-- [nunatak::params::NONCE_CELL]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.NONCE_CELL : Std.U32 := 128#u32

/-- [nunatak::params::T3_LOW]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.params.T3_LOW : Result Std.U32 := do
  let i ← 8#u32 * params.BETA
  params.NONCE_CELL + i

/-- [nunatak::params::T3_END]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.params.T3_END : Result Std.U32 := do let i ← params.T3_LOW
                                                        mldsa.ring.Q - i

/-- [nunatak::params::MASK_LOW]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.MASK_LOW : Std.I32 := (-171)#i32

/-- [nunatak::params::SIG_LEN]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.SIG_LEN : Std.Usize := 3309#usize

/-- [nunatak::params::MASK_VALUES]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.MASK_VALUES : Std.U32 := 342#u32

/-- [nunatak::params::TAU]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.TAU : Std.Usize := 49#usize

/-- [nunatak::params::MASK2_LOW]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.MASK2_LOW : Std.I32 := (-9)#i32

/-- [nunatak::params::MASK2_VALUES]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak.params.MASK2_VALUES : Std.U32 := 18#u32

end nunatak
