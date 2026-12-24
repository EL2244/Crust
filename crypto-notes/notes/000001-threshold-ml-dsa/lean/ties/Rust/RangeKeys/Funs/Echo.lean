-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RangeKeys.Types
import Rust.RangeKeys.Models
import Rust.RangeKeys.Ext
import Rust.RangeKeys.Funs.Shape
import Rust.RangeKeys.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys

variable [X : Ext]

/-- [range_keys::echo::{impl core::ops::drop::Drop for range_keys::echo::Links}::drop]:
    Source: 'range-keys/src/echo.rs' -/
def _root_.range_keys.echo.Links.Insts.CoreOpsDropDrop.drop
  (self : echo.Links) : Result echo.Links := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.out
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.back
  ok { self with out := v, back := v1 }

/-- Trait implementation: [range_keys::echo::{impl core::ops::drop::Drop for range_keys::echo::Links}]
    Source: 'range-keys/src/echo.rs' -/
@[reducible]
def _root_.range_keys.echo.Links.Insts.CoreOpsDropDrop : core.ops.drop.Drop echo.Links := {
  drop := echo.Links.Insts.CoreOpsDropDrop.drop
}

/-- [range_keys::echo::{range_keys::echo::Links}::echo]: loop body 0:
    Source: 'range-keys/src/echo.rs' -/
@[rust_loop_body]
def _root_.range_keys.echo.Links.echo_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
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
          Std.U8 32#usize)) v j
      let i2 ← lift (UScalar.cast .U8 i)
      let i3 ← lift (UScalar.cast .U8 j)
      let i4 ← i3 + 1#u8
      let v1 ← label.tag a i2 i4 decision
      let s := alloc.vec.Vec.deref v1
      let tags1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tags s
      ok (cont (iter1, tags1))

/-- [range_keys::echo::{range_keys::echo::Links}::echo]: loop 0:
    Source: 'range-keys/src/echo.rs' -/
@[rust_loop]
def _root_.range_keys.echo.Links.echo_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (decision : Array Std.U8 64#usize) (tags : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, tags1) => echo.Links.echo_loop.body i v decision iter1 tags1)
    (iter, tags)

/-- [range_keys::echo::{range_keys::echo::Links}::echo]:
    Source: 'range-keys/src/echo.rs' -/
def _root_.range_keys.echo.Links.echo
  (self : echo.Links) (decision : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.out
  echo.Links.echo_loop { start := 0#usize, «end» := i } self.me self.out
    decision (alloc.vec.Vec.new Std.U8)

/-- [range_keys::echo::{range_keys::echo::Links}::hold]: loop body 0:
    Source: 'range-keys/src/echo.rs' -/
@[rust_loop_body]
def _root_.range_keys.echo.Links.hold_loop.body
  (self : echo.Links) (decision : Array Std.U8 64#usize) (tags : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) self.back j
    let i ← lift (UScalar.cast .U8 j)
    let i1 ← i + 1#u8
    let i2 ← lift (UScalar.cast .U8 self.me)
    let expected ← label.tag a i1 i2 decision
    let i3 ← j + 1#usize
    let (count1, iter2) ←
      if i3 != self.me
      then
        do
        let b ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
            self.heard j
        if b
        then
          let i4 ← shape.TAG_LEN * j
          let i5 ← j + 1#usize
          let i6 ← shape.TAG_LEN * i5
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) tags
              { start := i4, «end» := i6 }
          let s1 := alloc.vec.Vec.deref expected
          let b1 ← wire.equal s s1
          let i7 ← if b1
                   then count + 1#usize
                   else ok count
          ok (i7, iter1)
        else ok (count, iter1)
      else ok (count, iter1)
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) expected
    ok (cont (iter2, count1))

/-- [range_keys::echo::{range_keys::echo::Links}::hold]: loop 0:
    Source: 'range-keys/src/echo.rs' -/
@[rust_loop]
def _root_.range_keys.echo.Links.hold_loop
  (iter : core.ops.range.Range Std.Usize) (self : echo.Links)
  (decision : Array Std.U8 64#usize) (tags : Slice Std.U8) (count : Std.Usize)
  :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => echo.Links.hold_loop.body self decision tags iter1
      count1)
    (iter, count)

/-- [range_keys::echo::{range_keys::echo::Links}::hold]:
    Source: 'range-keys/src/echo.rs' -/
def _root_.range_keys.echo.Links.hold
  (self : echo.Links) (group : shape.Group) (decision : Array Std.U8 64#usize)
  (tags : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len tags
  let i1 ← shape.TAG_LEN * group.n
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let count ←
      echo.Links.hold_loop { start := 0#usize, «end» := group.n } self decision
        tags 1#usize
    let i2 ← shape.Group.quorum group
    if count >= i2
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Abort.Quorum)

/-- [range_keys::echo::{range_keys::echo::Session}::on]:
    Source: 'range-keys/src/echo.rs' -/
def _root_.range_keys.echo.Session.on
  (self : echo.Session) (group : shape.Group) :
  Result (core.result.Result Unit Abort)
  := do
  let a ← shape.Group.name group
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.group a
  if b
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err Abort.List)

end range_keys
