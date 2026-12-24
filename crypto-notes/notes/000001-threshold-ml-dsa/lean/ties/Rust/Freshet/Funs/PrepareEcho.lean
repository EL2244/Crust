-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
import Rust.Freshet.Funs.PrepareLabel
import Rust.Freshet.Funs.PrepareShape
import Rust.Freshet.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::prepare::echo::{impl core::ops::drop::Drop for freshet::prepare::echo::Links}::drop]:
    Source: 'freshet/src/prepare/echo.rs' -/
def _root_.freshet.prepare.echo.Links.Insts.CoreOpsDropDrop.drop
  (self : prepare.echo.Links) : Result prepare.echo.Links := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      98#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.out
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      98#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.back
  ok { self with out := v, back := v1 }

/-- Trait implementation: [freshet::prepare::echo::{impl core::ops::drop::Drop for freshet::prepare::echo::Links}]
    Source: 'freshet/src/prepare/echo.rs' -/
@[reducible]
def _root_.freshet.prepare.echo.Links.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  prepare.echo.Links := {
  drop := prepare.echo.Links.Insts.CoreOpsDropDrop.drop
}

/-- [freshet::prepare::echo::{freshet::prepare::echo::Links}::echo]: loop body 0:
    Source: 'freshet/src/prepare/echo.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.echo.Links.echo_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec (Array Std.U8 98#usize))
  (decision : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (tags : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags)
  | some j =>
    let i1 ← j + 1#usize
    if i1 = i
    then
      let a := Array.repeat 32#usize 0#u8
      let s ← lift (Array.to_slice a)
      let tags1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tags s
      ok (cont (iter1, tags1))
    else
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 98#usize)) v j
      let a1 ← prepare.label.echo a decision
      let s ← lift (Array.to_slice a1)
      let tags1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tags s
      ok (cont (iter1, tags1))

/-- [freshet::prepare::echo::{freshet::prepare::echo::Links}::echo]: loop 0:
    Source: 'freshet/src/prepare/echo.rs' -/
@[rust_loop]
def _root_.freshet.prepare.echo.Links.echo_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 98#usize))
  (decision : Array Std.U8 64#usize) (tags : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, tags1) => prepare.echo.Links.echo_loop.body i v decision iter1
      tags1)
    (iter, tags)

/-- [freshet::prepare::echo::{freshet::prepare::echo::Links}::echo]:
    Source: 'freshet/src/prepare/echo.rs' -/
def _root_.freshet.prepare.echo.Links.echo
  (self : prepare.echo.Links) (decision : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.out
  let tags ←
    prepare.echo.Links.echo_loop { start := 0#usize, «end» := i } self.me
      self.out decision (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.deref tags
  ct.open_slice core.marker.CopyU8 s
  ok tags

/-- [freshet::prepare::echo::{freshet::prepare::echo::Links}::hold]: loop body 0:
    Source: 'freshet/src/prepare/echo.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.echo.Links.hold_loop.body
  (self : prepare.echo.Links) (decision : Array Std.U8 64#usize)
  (tags : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        98#usize)) self.back j
    let expected ← prepare.label.echo a decision
    let i ← j + 1#usize
    if i != self.me
    then
      let b ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
          self.heard j
      if b
      then
        let i1 ← prepare.shape.ECHO_LEN * j
        let i2 ← j + 1#usize
        let i3 ← prepare.shape.ECHO_LEN * i2
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) tags
            { start := i1, «end» := i3 }
        let s1 ← lift (Array.to_slice expected)
        let b1 ← range_keys.wire.equal s s1
        if b1
        then let count1 ← count + 1#usize
             ok (cont (iter1, count1))
        else ok (cont (iter1, count))
      else ok (cont (iter1, count))
    else ok (cont (iter1, count))

/-- [freshet::prepare::echo::{freshet::prepare::echo::Links}::hold]: loop 0:
    Source: 'freshet/src/prepare/echo.rs' -/
@[rust_loop]
def _root_.freshet.prepare.echo.Links.hold_loop
  (iter : core.ops.range.Range Std.Usize) (self : prepare.echo.Links)
  (decision : Array Std.U8 64#usize) (tags : Slice Std.U8) (count : Std.Usize)
  :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => prepare.echo.Links.hold_loop.body self decision
      tags iter1 count1)
    (iter, count)

/-- [freshet::prepare::echo::{freshet::prepare::echo::Links}::hold]:
    Source: 'freshet/src/prepare/echo.rs' -/
def _root_.freshet.prepare.echo.Links.hold
  (self : prepare.echo.Links) (group : prepare.shape.Group)
  (decision : Array Std.U8 64#usize) (tags : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len tags
  let i1 ← prepare.shape.ECHO_LEN * group.setting.n
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let count ←
      prepare.echo.Links.hold_loop
        { start := 0#usize, «end» := group.setting.n } self decision tags
        1#usize
    if count >= group.setting.t
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Abort.Quorum)

end freshet
