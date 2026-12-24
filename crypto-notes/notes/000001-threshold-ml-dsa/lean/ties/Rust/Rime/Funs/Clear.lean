-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Halves
import Rust.Rime.Funs.Session
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::clear::{rime::clear::ClearSigner}::recover]:
    Source: 'rime/src/clear.rs' -/
def _root_.rime.clear.ClearSigner.recover
  (seed : Array Std.U8 32#usize) (description : Slice Std.U8)
  (data : Slice Std.U8) :
  Result (core.result.Result clear.ClearSigner Abort)
  := do
  let r ← session.Signer.recover seed description data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← 1#u64 <<< 32#i32
    let i1 ← i - 16#u64
    let i2 ← 1#u64 <<< 28#i32
    let blur ←
      gauss.Shape.new (i1, 1#u64) (i2, 1#u64) val.g.row.level.l
        val.g.row.level.k
    let r1 ← halves.ClearGroup.of val.g description
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok
        {
          c := val1,
          me := (val.g.gid, val.share.i),
          share := val.share,
          seed := val.seed,
          blur
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        clear.ClearSigner (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      clear.ClearSigner (core.convert.FromSame Abort) residual

end rime
