-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Describe
import Rust.Rime.Funs.Frame
import Rust.Rime.Funs.Group
import Rust.Rime.Funs.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::halves::nonce_shape]:
    Source: 'rime/src/halves.rs' -/
def _root_.rime.halves.nonce_shape (row : params.Row) : Result gauss.Shape := do
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Place)
      row.places 0#usize
  if row.d = 2#u64
  then
    let i ← 128#u64 * p.v
    let i1 ← i - 1#u64
    let i2 ← 4#u64 * p.v
    let i3 ← i2 - 1#u64
    gauss.Shape.new (i1, 4#u64) (i3, 4#u64) row.level.l row.level.k
  else
    let i ← 32#u64 * p.v
    gauss.Shape.new (i, 1#u64) (p.v, 1#u64) row.level.l row.level.k

/-- [rime::halves::{rime::halves::ClearGroup}::of]:
    Source: 'rime/src/halves.rs' -/
def _root_.rime.halves.ClearGroup.of
  (g : group.Group) (description : Slice Std.U8) :
  Result (core.result.Result halves.ClearGroup Abort)
  := do
  let f ← params.Row.form g.row
  let b ←
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm
      f params.Form.Clear
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let nonce ← halves.nonce_shape g.row
    let r ← describe.Description.read description
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok { g, d := val, nonce })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        halves.ClearGroup (core.convert.FromSame Abort) residual

/-- [rime::halves::{rime::halves::ClearGroup}::new]:
    Source: 'rime/src/halves.rs' -/
def _root_.rime.halves.ClearGroup.new
  (description : Slice Std.U8) (data : Slice Std.U8) :
  Result (core.result.Result halves.ClearGroup Abort)
  := do
  let r ← group.group description data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    halves.ClearGroup.of val description
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      halves.ClearGroup (core.convert.FromSame Abort) residual

/-- [rime::halves::{rime::halves::Frame}::new]:
    Source: 'rime/src/halves.rs' -/
def _root_.rime.halves.Frame.new
  (g : group.Group) (mode : Std.U8) (s : Std.U16) (hds : alloc.vec.Vec Std.U8)
  :
  Result halves.Frame
  := do
  let s1 ←
    lift (Array.to_slice
      (Array.make 13#usize [
        114#u8, 101#u8, 115#u8, 105#u8, 100#u8, 117#u8, 101#u8, 45#u8, 108#u8,
        97#u8, 98#u8, 101#u8, 108#u8
        ]))
  let f ← frame.h g.row s1
  let s2 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s2
  let f2 ← frame.Framed.word f1 s
  let s3 := alloc.vec.Vec.deref hds
  let f3 ← frame.Framed.part f2 s3
  let rl ← frame.Framed.public 64#usize f3
  ok { mode, s, hds, rl }

end rime
