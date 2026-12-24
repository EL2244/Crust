-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineCheck.Types
import Rust.LargeEngineCheck.Funs.CheckRows
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::check::side::wipe_first]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.wipe_first_loop.body
  {X : Type} {Y : Type} (zeroizeZeroizeInst : zeroize.Zeroize X)
  (iter : core.ops.range.Range Std.Usize) (list1 : Slice (X × Std.Usize × Y)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (X × Std.Usize
    × Y))) (Slice (X × Std.Usize × Y)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list1)
  | some i =>
    let ((t, i1, t1), index_mut_back) ← Slice.index_mut_usize list1 i
    let t2 ← zeroizeZeroizeInst.zeroize t
    let s := index_mut_back (t2, i1, t1)
    ok (cont (iter1, s))

/-- [large_engine::check::side::wipe_first]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.wipe_first_loop
  {X : Type} {Y : Type} (zeroizeZeroizeInst : zeroize.Zeroize X)
  (iter : core.ops.range.Range Std.Usize) (list1 : Slice (X × Std.Usize × Y)) :
  Result (Slice (X × Std.Usize × Y))
  := do
  loop
    (fun (iter1, list2) => check.side.wipe_first_loop.body zeroizeZeroizeInst
      iter1 list2)
    (iter, list1)

/-- [large_engine::check::side::wipe_first]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.wipe_first
  {X : Type} {Y : Type} (zeroizeZeroizeInst : zeroize.Zeroize X)
  (list1 : Slice (X × Std.Usize × Y)) :
  Result (Slice (X × Std.Usize × Y))
  := do
  let i := Slice.len list1
  check.side.wipe_first_loop zeroizeZeroizeInst
    { start := 0#usize, «end» := i } list1

/-- [large_engine::check::side::{impl core::ops::drop::Drop for large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::drop]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.Insts.CoreOpsDropDrop.drop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) :
  Result (check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      ringCheckInst.TensorInst.zeroizeZeroizeInst self.linear
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      ringCheckInst.TensorInst.zeroizeZeroizeInst self.s
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      ringCheckInst.TensorInst.zeroizeZeroizeInst self.y
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      ringCheckInst.SingleInst.zeroizeZeroizeInst self.kept
  let t ← ringCheckInst.SingleInst.zeroizeZeroizeInst.zeroize self.claim
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.extra)
  let s1 ← check.side.wipe_first ringCheckInst.TensorInst.zeroizeZeroizeInst s
  let v4 := deref_mut_back s1
  ok
    {
      self
        with
        linear := v, s := v1, y := v2, extra := v4, kept := v3, claim := t
    }

/-- Trait implementation: [large_engine::check::side::{impl core::ops::drop::Drop for large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}]
    Source: 'large-engine/src/check/side.rs' -/
@[reducible]
def _root_.large_engine.check.side.Side.Insts.CoreOpsDropDrop {B : Type} {Clause0_L : Type}
  {Clause0_T : Type} {Clause0_Sum : Type} {Clause0_Group : Type} {Clause0_Turns
  : Type} {Clause0_Room : Type} {Clause0_Clause0_Clause0_Word : Type}
  (ringCheckInst : check.ring.Check B Clause0_L Clause0_T Clause0_Sum
  Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) :
  core.ops.drop.Drop (check.side.Side B Clause0_L Clause0_T Clause0_Sum
  Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) := {
  drop := check.side.Side.Insts.CoreOpsDropDrop.drop ringCheckInst
}

/-- [large_engine::check::side::wipe_from]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.wipe_from_loop.body
  {X : Type} (zeroizeZeroizeInst : zeroize.Zeroize X)
  (iter : core.ops.range.Range Std.Usize) (list1 : Slice X) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice X)) (Slice X))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list1)
  | some i =>
    let (t, index_mut_back) ← Slice.index_mut_usize list1 i
    let t1 ← zeroizeZeroizeInst.zeroize t
    let s := index_mut_back t1
    ok (cont (iter1, s))

/-- [large_engine::check::side::wipe_from]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.wipe_from_loop
  {X : Type} (zeroizeZeroizeInst : zeroize.Zeroize X)
  (iter : core.ops.range.Range Std.Usize) (list1 : Slice X) :
  Result (Slice X)
  := do
  loop
    (fun (iter1, list2) => check.side.wipe_from_loop.body zeroizeZeroizeInst
      iter1 list2)
    (iter, list1)

/-- [large_engine::check::side::wipe_from]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.wipe_from
  {X : Type} (zeroizeZeroizeInst : zeroize.Zeroize X) (list1 : Slice X)
  («from» : Std.Usize) :
  Result (Slice X)
  := do
  let i := Slice.len list1
  check.side.wipe_from_loop zeroizeZeroizeInst { start := «from», «end» := i }
    list1

/-- [large_engine::check::side::coins]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.coins
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (label : Str) (g : Array Std.U8 64#usize) :
  Result mldsa.keccak.Stream
  := do
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let i := read_discriminant r
  let i1 ← lift (IScalar.hcast .U8 i)
  let s ← lift (Array.to_slice g)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  seed_engine.hash.oracle label s2

/-- [large_engine::check::side::set_lanes]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.set_lanes_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (each : Slice Clause0_L)
  (iter : core.ops.range.Range Std.Usize) («to» : Clause0_T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_T) Clause0_T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some d =>
    let t ← Slice.index_usize each d
    let to1 ← ringCheckInst.set_lane «to» d t
    ok (cont (iter1, to1))

/-- [large_engine::check::side::set_lanes]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.set_lanes_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  («to» : Clause0_T) (each : Slice Clause0_L) :
  Result Clause0_T
  := do
  loop
    (fun (iter1, to1) => check.side.set_lanes_loop.body ringCheckInst each
      iter1 to1)
    (iter, «to»)

/-- [large_engine::check::side::set_lanes]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.set_lanes
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) («to» : Clause0_T) (each : Slice Clause0_L) :
  Result Clause0_T
  := do
  let i := Slice.len each
  check.side.set_lanes_loop ringCheckInst { start := 0#usize, «end» := i } «to»
    each

/-- [large_engine::check::side::columns]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.columns_loop0.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (tau : Clause0_T)
  (iter : core.ops.range.Range Std.Usize) (on : alloc.vec.Vec Clause0_L)
  (power : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_L) × (Array Std.U64 8#usize)) (alloc.vec.Vec Clause0_L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done on)
  | some _ =>
    let t ← check.ring.embed ringCheckInst tau power
    let on1 ← alloc.vec.Vec.push on t
    let power1 ← points.double ringCheckInst.baseHeldInst.BaseInst power
    ok (cont (iter1, on1, power1))

/-- [large_engine::check::side::columns]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.columns_loop0
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (tau : Clause0_T) (on : alloc.vec.Vec Clause0_L)
  (power : Array Std.U64 8#usize) :
  Result (alloc.vec.Vec Clause0_L)
  := do
  loop
    (fun (iter1, on1, power1) => check.side.columns_loop0.body ringCheckInst
      tau iter1 on1 power1)
    (iter, on, power)

/-- [large_engine::check::side::columns]: loop body 1:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.columns_loop1.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (w : Std.Usize) (on : alloc.vec.Vec Clause0_L)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Clause0_T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_T)) (alloc.vec.Vec Clause0_T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (t, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Clause0_T)
        out c
    let i ← c + w
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        Clause0_L) on { start := c, «end» := i }
    let t1 ← check.side.set_lanes ringCheckInst t s
    let out1 := index_mut_back t1
    ok (cont (iter1, out1))

/-- [large_engine::check::side::columns]: loop 1:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.columns_loop1
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (w : Std.Usize) (on : alloc.vec.Vec Clause0_L)
  (out : alloc.vec.Vec Clause0_T) :
  Result (alloc.vec.Vec Clause0_T)
  := do
  loop
    (fun (iter1, out1) => check.side.columns_loop1.body ringCheckInst w on
      iter1 out1)
    (iter, out)

/-- [large_engine::check::side::columns]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.columns
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (tau : Clause0_T) :
  Result (alloc.vec.Vec Clause0_T)
  := do
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let w ← base.Ring.planes r
  let i ← 2#usize * w
  let on := alloc.vec.Vec.with_capacity Clause0_L i
  let power ← points.constant 1#u64
  let t ← ringCheckInst.NONE
  let out ←
    alloc.vec.from_elem ringCheckInst.TensorInst.coremarkerCopyInst.cloneInst t
      w
  let i1 ← 2#usize * w
  let i2 ← i1 - 1#usize
  let on1 ←
    check.side.columns_loop0 ringCheckInst { start := 0#usize, «end» := i2 }
      tau on power
  check.side.columns_loop1 ringCheckInst { start := 0#usize, «end» := w } w on1
    out

/-- [large_engine::check::side::add_dual]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.add_dual_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (columns : Slice Clause0_T) (x : Clause0_T)
  (iter : core.ops.range.Range Std.Usize) («to» : Clause0_Sum)
  (room : Clause0_Room) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Sum ×
    Clause0_Room) (Clause0_Sum × Clause0_Room))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («to», room))
  | some c =>
    let t ← ringCheckInst.lane x c
    let t1 ← Slice.index_usize columns c
    let (to1, room1) ← ringCheckInst.add_scaled_by «to» t t1 room
    ok (cont (iter1, to1, room1))

/-- [large_engine::check::side::add_dual]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.add_dual_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  («to» : Clause0_Sum) (columns : Slice Clause0_T) (x : Clause0_T)
  (room : Clause0_Room) :
  Result (Clause0_Sum × Clause0_Room)
  := do
  loop
    (fun (iter1, to1, room1) => check.side.add_dual_loop.body ringCheckInst
      columns x iter1 to1 room1)
    (iter, «to», room)

/-- [large_engine::check::side::add_dual]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.add_dual
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) («to» : Clause0_Sum)
  (columns : Slice Clause0_T) (x : Clause0_T) (room : Clause0_Room) :
  Result (Clause0_Sum × Clause0_Room)
  := do
  let i := Slice.len columns
  check.side.add_dual_loop ringCheckInst { start := 0#usize, «end» := i } «to»
    columns x room

/-- [large_engine::check::side::whole]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.whole
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (x : base.Planes B Clause0_Clause0_Clause0_Word) («from» : Std.Usize)
  (count : Std.Usize) :
  Result Clause0_T
  := do
  let group ← ringCheckInst.group x «from» count 0#usize 1#usize count
  let out ← ringCheckInst.whole group
  let _ ← ringCheckInst.GroupedInst.zeroizeZeroizeInst.zeroize group
  ok out

/-- [large_engine::check::side::point]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.point_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (lane : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let s ←
      base.Planes.plane baseBaseInst { planes := i, count := i1, data := v } c
    let i2 ← baseBaseInst.get s lane
    let a ← Array.update out c i2
    ok (cont (iter1, a))

/-- [large_engine::check::side::point]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.point_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) (lane : Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => check.side.point_loop.body baseBaseInst i i1 v lane
      iter1 out1)
    (iter, out)

/-- [large_engine::check::side::point]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.point
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (x : base.Planes B Clause0_Word) (lane : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u64
  check.side.point_loop baseBaseInst { start := 0#usize, «end» := x.planes }
    x.planes x.count x.data lane out

/-- [large_engine::check::side::weights]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.weights_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some j =>
    let a1 ←
      points.Terms.point baseBaseInst
        { n := i, f := i1, slots := i2, base := i3, numbers := a } j
    let nodes1 ← alloc.vec.Vec.push nodes a1
    ok (cont (iter1, nodes1))

/-- [large_engine::check::side::weights]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.weights_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, nodes1) => check.side.weights_loop0.body baseBaseInst i i1 i2
      i3 a iter1 nodes1)
    (iter, nodes)

/-- [large_engine::check::side::weights]: loop body 1:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.weights_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some s =>
    let a1 ←
      points.Terms.slot baseBaseInst
        { n := i, f := i1, slots := i2, base := i3, numbers := a } s
    let slots1 ← alloc.vec.Vec.push slots a1
    ok (cont (iter1, slots1))

/-- [large_engine::check::side::weights]: loop 1:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.weights_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (slots : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, slots1) => check.side.weights_loop1.body baseBaseInst i i1 i2
      i3 a iter1 slots1)
    (iter, slots)

/-- [large_engine::check::side::weights]: loop body 2:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.weights_loop2.body
  (i : Std.Usize) (me : Std.Usize)
  (all : alloc.vec.Vec (Array Std.U64 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i1 ← s * i
    let i2 ← i1 + me
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) all i2
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [large_engine::check::side::weights]: loop 2:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.weights_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (me : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize))
  (all : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, out1) => check.side.weights_loop2.body i me all iter1 out1)
    (iter, out)

/-- [large_engine::check::side::weights]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.weights
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (me : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  let nodes ←
    check.side.weights_loop0 baseBaseInst
      { start := 0#usize, «end» := terms.n } terms.n terms.f terms.slots
      terms.base terms.numbers (alloc.vec.Vec.new (Array Std.U64 8#usize))
  let slots ←
    check.side.weights_loop1 baseBaseInst
      { start := 0#usize, «end» := terms.slots } terms.n terms.f terms.slots
      terms.base terms.numbers (alloc.vec.Vec.new (Array Std.U64 8#usize))
  let s := alloc.vec.Vec.deref nodes
  let s1 := alloc.vec.Vec.deref slots
  let all ← points.lagrange baseBaseInst s s1
  check.side.weights_loop2 { start := 0#usize, «end» := terms.slots } 
    terms.n me (alloc.vec.Vec.new (Array Std.U64 8#usize)) all

/-- [large_engine::check::side::raised]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.raised_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (own : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (power : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done power)
  | some _ =>
    let power1 ← points.mul baseBaseInst power own
    ok (cont (iter1, power1))

/-- [large_engine::check::side::raised]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.raised_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (own : Array Std.U64 8#usize)
  (power : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, power1) => check.side.raised_loop.body baseBaseInst own iter1
      power1)
    (iter, power)

/-- [large_engine::check::side::raised]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.raised
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (me : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let own ← points.Terms.point baseBaseInst terms me
  let power ← points.constant 1#u64
  check.side.raised_loop baseBaseInst
    { start := 1#usize, «end» := terms.slots } own power

/-- [large_engine::check::side::add_weighed]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.add_weighed_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (tau : Clause0_T)
  (iter : core.ops.range.Range Std.Usize) («to» : Clause0_T)
  (power : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_T × (Array
    Std.U64 8#usize)) Clause0_T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let t ← check.ring.embed ringCheckInst tau power
    let i ← 1#usize <<< c
    let a ← points.digits i
    let to1 ← ringCheckInst.add_outer «to» t a
    let power1 ← points.double ringCheckInst.baseHeldInst.BaseInst power
    ok (cont (iter1, to1, power1))

/-- [large_engine::check::side::add_weighed]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.add_weighed_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  («to» : Clause0_T) (tau : Clause0_T) (power : Array Std.U64 8#usize) :
  Result Clause0_T
  := do
  loop
    (fun (iter1, to1, power1) => check.side.add_weighed_loop.body ringCheckInst
      tau iter1 to1 power1)
    (iter, «to», power)

/-- [large_engine::check::side::add_weighed]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.add_weighed
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) («to» : Clause0_T) (tau : Clause0_T)
  (weight : Array Std.U64 8#usize) :
  Result Clause0_T
  := do
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let i ← base.Ring.planes r
  check.side.add_weighed_loop ringCheckInst { start := 0#usize, «end» := i }
    «to» tau weight

/-- [large_engine::check::side::zeros]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.zeros_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Clause0_Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_Sum)) (alloc.vec.Vec Clause0_Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let t ← ringCheckInst.sum
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [large_engine::check::side::zeros]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.zeros_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Clause0_Sum) :
  Result (alloc.vec.Vec Clause0_Sum)
  := do
  loop
    (fun (iter1, out1) => check.side.zeros_loop.body ringCheckInst iter1 out1)
    (iter, out)

/-- [large_engine::check::side::zeros]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.zeros
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (count : Std.Usize) :
  Result (alloc.vec.Vec Clause0_Sum)
  := do
  let out := alloc.vec.Vec.with_capacity Clause0_Sum count
  check.side.zeros_loop ringCheckInst { start := 0#usize, «end» := count } out

/-- [large_engine::check::side::runs]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.runs_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (run1 : Clause0_Turns) (i : Std.Usize)
  (period : Std.Usize) (right : Slice (Array Std.U64 8#usize))
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Clause0_T)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_T) Clause0_T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i1 ← first + k
    let i2 := Slice.len right
    if i1 < i2
    then
      let i3 ← i + k
      let i4 ← first + k
      let a ← Slice.index_usize right i4
      let out1 ← ringCheckInst.add_run out run1 i3 period a
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [large_engine::check::side::runs]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.runs_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (run1 : Clause0_Turns) (i : Std.Usize) (period : Std.Usize)
  (right : Slice (Array Std.U64 8#usize)) (first : Std.Usize) (out : Clause0_T)
  :
  Result Clause0_T
  := do
  loop
    (fun (iter1, out1) => check.side.runs_loop.body ringCheckInst run1 i period
      right first iter1 out1)
    (iter, out)

/-- [large_engine::check::side::runs]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.runs
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (run1 : Clause0_Turns)
  (t : (Std.Usize × Std.Usize × Std.Usize))
  (right : Slice (Array Std.U64 8#usize)) (first : Std.Usize) :
  Result Clause0_T
  := do
  let (i, len, period) := t
  let out ← ringCheckInst.NONE
  check.side.runs_loop ringCheckInst { start := 0#usize, «end» := len } run1 i
    period right first out

/-- [large_engine::check::side::add_totals]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.add_totals_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Clause0_L) (sums : Slice Clause0_Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Clause0_L) ×
    (Slice Clause0_Sum)) ((Slice Clause0_L) × (Slice Clause0_Sum)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («to», sums))
  | some i =>
    let t ← Slice.index_usize «to» i
    let (t1, index_mut_back) ← Slice.index_mut_usize sums i
    let (t2, t3) ← ringCheckInst.total t1
    let t4 ← ringCheckInst.plus t t2
    let s ← Slice.update «to» i t4
    let s1 := index_mut_back t3
    ok (cont (iter1, s, s1))

/-- [large_engine::check::side::add_totals]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.add_totals_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Clause0_L) (sums : Slice Clause0_Sum) :
  Result ((Slice Clause0_L) × (Slice Clause0_Sum))
  := do
  loop
    (fun (iter1, to1, sums1) => check.side.add_totals_loop.body ringCheckInst
      iter1 to1 sums1)
    (iter, «to», sums)

/-- [large_engine::check::side::add_totals]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.add_totals
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) («to» : Slice Clause0_L)
  (sums : Slice Clause0_Sum) :
  Result ((Slice Clause0_L) × (Slice Clause0_Sum))
  := do
  let i := Slice.len sums
  check.side.add_totals_loop ringCheckInst { start := 0#usize, «end» := i }
    «to» sums

/-- [large_engine::check::side::find]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.find_loop.body
  {L : Type} (sets : Slice (program.Star × Std.Usize × L)) (set : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) (Std.Usize × Std.Usize))
  := do
  let (s, _, _) ← Slice.index_usize sets set
  let (s1, _, _) ← Slice.index_usize sets set
  let i ← s.period * s1.runs
  if «at» >= i
  then
    let (s2, _, _) ← Slice.index_usize sets set
    let (s3, _, _) ← Slice.index_usize sets set
    let i1 ← s2.period * s3.runs
    let at1 ← «at» - i1
    let set1 ← set + 1#usize
    ok (cont (set1, at1))
  else ok (done (set, «at»))

/-- [large_engine::check::side::find]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.find_loop
  {L : Type} (sets : Slice (program.Star × Std.Usize × L)) (set : Std.Usize)
  («at» : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (set1, at1) => check.side.find_loop.body sets set1 at1)
    (set, «at»)

/-- [large_engine::check::side::find]:
    Source: 'large-engine/src/check/side.rs' -/
@[reducible]
def _root_.large_engine.check.side.find
  {L : Type} (sets : Slice (program.Star × Std.Usize × L)) (e : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  check.side.find_loop sets 0#usize e

/-- [large_engine::check::side::dot]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.dot_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (a : Slice Clause0_L) (b : Slice Clause0_L)
  (iter : core.ops.range.Range Std.Usize) (out : Clause0_L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_L) Clause0_L)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize a i
    let t1 ← Slice.index_usize b i
    let t2 ← ringCheckInst.times t t1
    let out1 ← ringCheckInst.plus out t2
    ok (cont (iter1, out1))

/-- [large_engine::check::side::dot]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.dot_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Clause0_L) (b : Slice Clause0_L) (out : Clause0_L) :
  Result Clause0_L
  := do
  loop
    (fun (iter1, out1) => check.side.dot_loop.body ringCheckInst a b iter1
      out1)
    (iter, out)

/-- [large_engine::check::side::dot]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.dot
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (a : Slice Clause0_L) (b : Slice Clause0_L) :
  Result Clause0_L
  := do
  let out ← ringCheckInst.ZERO
  let i := Slice.len a
  check.side.dot_loop ringCheckInst { start := 0#usize, «end» := i } a b out

/-- [large_engine::check::side::at_node]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.at_node_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (cross : Slice Clause0_L) (b : Std.Usize)
  («at» : alloc.vec.Vec Clause0_L) (iter : core.ops.range.Range Std.Usize)
  (value : Clause0_L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_L) Clause0_L)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some m =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_L)
        «at» m
    let s := alloc.vec.Vec.deref «at»
    let i ← m * b
    let i1 ← m + 1#usize
    let i2 ← i1 * b
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Clause0_L) cross { start := i, «end» := i2 }
    let t1 ← check.side.dot ringCheckInst s s1
    let t2 ← ringCheckInst.times t t1
    let value1 ← ringCheckInst.plus value t2
    ok (cont (iter1, value1))

/-- [large_engine::check::side::at_node]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.at_node_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (cross : Slice Clause0_L) (b : Std.Usize) («at» : alloc.vec.Vec Clause0_L)
  (value : Clause0_L) :
  Result Clause0_L
  := do
  loop
    (fun (iter1, value1) => check.side.at_node_loop.body ringCheckInst cross b
      «at» iter1 value1)
    (iter, value)

/-- [large_engine::check::side::at_node]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.at_node
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (cross : Slice Clause0_L)
  (below : Slice Clause0_L) (b : Std.Usize) (i : Std.Usize) :
  Result Clause0_L
  := do
  if i < b
  then let i1 ← b + 1#usize
       let i2 ← i * i1
       Slice.index_usize cross i2
  else
    let t ← ringCheckInst.node i
    let «at» ← check.ring.basis ringCheckInst below t
    let value ← ringCheckInst.ZERO
    let i1 := alloc.vec.Vec.len «at»
    check.side.at_node_loop ringCheckInst { start := 0#usize, «end» := i1 }
      cross b «at» value

/-- [large_engine::check::side::add_blocks]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.add_blocks_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (list1 : Slice Clause0_T)
  («by» : Slice Clause0_L) (each : Std.Usize) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Clause0_Sum)
  (room : Clause0_Room) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Sum ×
    Clause0_Room) (Clause0_Sum × Clause0_Room))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, room))
  | some m =>
    let i ← m * each
    let i1 ← i + r
    let i2 := Slice.len list1
    if i1 < i2
    then
      let t ← Slice.index_usize «by» m
      let i3 ← m * each
      let i4 ← i3 + r
      let t1 ← Slice.index_usize list1 i4
      let (sum1, room1) ← ringCheckInst.add_scaled_by sum t t1 room
      ok (cont (iter1, sum1, room1))
    else ok (cont (iter1, sum, room))

/-- [large_engine::check::side::add_blocks]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.add_blocks_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (sum : Clause0_Sum) (list1 : Slice Clause0_T) («by» : Slice Clause0_L)
  (each : Std.Usize) (r : Std.Usize) (room : Clause0_Room) :
  Result (Clause0_Sum × Clause0_Room)
  := do
  loop
    (fun (iter1, sum1, room1) => check.side.add_blocks_loop.body ringCheckInst
      list1 «by» each r iter1 sum1 room1)
    (iter, sum, room)

/-- [large_engine::check::side::add_blocks]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.add_blocks
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (sum : Clause0_Sum) (list1 : Slice Clause0_T)
  («by» : Slice Clause0_L) (p : (Std.Usize × Std.Usize)) (room : Clause0_Room)
  :
  Result (Clause0_Sum × Clause0_Room)
  := do
  let (each, r) := p
  let i := Slice.len «by»
  check.side.add_blocks_loop ringCheckInst { start := 0#usize, «end» := i } sum
    list1 «by» each r room

/-- [large_engine::check::side::fold]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.fold_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) («by» : Slice Clause0_L) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (list1 : alloc.vec.Vec Clause0_T)
  (sum : Clause0_Sum) (room : Clause0_Room) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_T) × Clause0_Sum × Clause0_Room) ((alloc.vec.Vec Clause0_T) ×
    Clause0_Sum × Clause0_Room))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (list1, sum, room))
  | some r =>
    let s := alloc.vec.Vec.deref list1
    let (sum1, room1) ←
      check.side.add_blocks ringCheckInst sum s «by» (each, r) room
    let (t, sum2) ← ringCheckInst.take sum1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Clause0_T)
        list1 r
    let list2 := index_mut_back t
    ok (cont (iter1, list2, sum2, room1))

/-- [large_engine::check::side::fold]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.fold_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (list1 : alloc.vec.Vec Clause0_T) («by» : Slice Clause0_L) (each : Std.Usize)
  (sum : Clause0_Sum) (room : Clause0_Room) :
  Result ((alloc.vec.Vec Clause0_T) × Clause0_Sum × Clause0_Room)
  := do
  loop
    (fun (iter1, list2, sum1, room1) => check.side.fold_loop.body ringCheckInst
      «by» each iter1 list2 sum1 room1)
    (iter, list1, sum, room)

/-- [large_engine::check::side::fold]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.fold
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (list1 : alloc.vec.Vec Clause0_T)
  («by» : Slice Clause0_L) (each : Std.Usize) (sum : Clause0_Sum)
  (room : Clause0_Room) :
  Result ((alloc.vec.Vec Clause0_T) × Clause0_Sum × Clause0_Room)
  := do
  let (list2, sum1, room1) ←
    check.side.fold_loop ringCheckInst { start := 0#usize, «end» := each }
      list1 «by» each sum room
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut list2)
  let s1 ←
    check.side.wipe_from ringCheckInst.TensorInst.zeroizeZeroizeInst s each
  let list3 := deref_mut_back s1
  let list4 ← alloc.vec.Vec.truncate Global list3 each
  ok (list4, sum1, room1)

/-- [large_engine::check::side::pairs]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.pairs_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (a : Slice Clause0_L) (b : Slice Clause0_L)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Clause0_L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_L)) (alloc.vec.Vec Clause0_L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i := Slice.len b
    let i1 ← k / i
    let t ← Slice.index_usize a i1
    let i2 := Slice.len b
    let i3 ← k % i2
    let t1 ← Slice.index_usize b i3
    let t2 ← ringCheckInst.times t t1
    let out1 ← alloc.vec.Vec.push out t2
    ok (cont (iter1, out1))

/-- [large_engine::check::side::pairs]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.pairs_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Clause0_L) (b : Slice Clause0_L) (out : alloc.vec.Vec Clause0_L) :
  Result (alloc.vec.Vec Clause0_L)
  := do
  loop
    (fun (iter1, out1) => check.side.pairs_loop.body ringCheckInst a b iter1
      out1)
    (iter, out)

/-- [large_engine::check::side::pairs]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.pairs
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (a : Slice Clause0_L) (b : Slice Clause0_L) :
  Result (alloc.vec.Vec Clause0_L)
  := do
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← i * i1
  let out := alloc.vec.Vec.with_capacity Clause0_L i2
  let i3 := Slice.len a
  let i4 := Slice.len b
  let i5 ← i3 * i4
  check.side.pairs_loop ringCheckInst { start := 0#usize, «end» := i5 } a b out

/-- [large_engine::check::side::slot]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.slot_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (slots : base.Planes B Clause0_Clause0_Clause0_Word) (s : Std.Usize)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize) (y : Clause0_T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_T) Clause0_T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some c =>
    let i ← w * s
    let i1 ← i + c
    let s1 ← base.Planes.plane ringCheckInst.baseHeldInst.BaseInst slots i1
    let t ← ringCheckInst.read s1 0#usize
    let y1 ← ringCheckInst.set_lane y c t
    ok (cont (iter1, y1))

/-- [large_engine::check::side::slot]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.slot_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (slots : base.Planes B Clause0_Clause0_Clause0_Word) (s : Std.Usize)
  (w : Std.Usize) (y : Clause0_T) :
  Result Clause0_T
  := do
  loop
    (fun (iter1, y1) => check.side.slot_loop.body ringCheckInst slots s w iter1
      y1)
    (iter, y)

/-- [large_engine::check::side::slot]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.slot
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (slots : base.Planes B Clause0_Clause0_Clause0_Word) (s : Std.Usize) :
  Result Clause0_T
  := do
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let w ← base.Ring.planes r
  let y ← ringCheckInst.NONE
  check.side.slot_loop ringCheckInst { start := 0#usize, «end» := w } slots s w
    y

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::wires]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.wires
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (plan : program.Plan) :
  Result program.Rows
  := do
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Test)
      plan.tests self.test
  let o ← core.option.Option.as_ref t.rows
  core.option.Option.expect o (Rust.toStr "each ring has rows")

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::at_me]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.at_me_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (r : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (v : alloc.vec.Vec (Array Std.U64 8#usize)) (read : check.rows.Read)
  (slots : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Clause0_T)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_T) Clause0_T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let s1 := alloc.vec.Vec.deref r.values
    let tau ← check.rows.functional ringCheckInst read s1 slots s
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) v s
    let out1 ← check.side.add_weighed ringCheckInst out tau a
    ok (cont (iter1, out1))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::at_me]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.at_me_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (r : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (v : alloc.vec.Vec (Array Std.U64 8#usize)) (read : check.rows.Read)
  (out : Clause0_T) (slots : Std.Usize) :
  Result Clause0_T
  := do
  loop
    (fun (iter1, out1) => check.side.Side.at_me_loop.body ringCheckInst r v
      read slots iter1 out1)
    (iter, out)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::at_me]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.at_me
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (read : check.rows.Read) :
  Result Clause0_T
  := do
  let slots := alloc.vec.Vec.len self.weights
  let out ← ringCheckInst.NONE
  check.side.Side.at_me_loop ringCheckInst { start := 0#usize, «end» := slots }
    self.rows self.weights read out slots

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::add_linear]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.add_linear
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (i : Std.Usize)
  (sum : Clause0_Sum) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Sum)
  := do
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.rows.Read)
      self.rows.reads i
  let t ← check.side.Side.at_me ringCheckInst self r
  let «by» ← check.side.columns ringCheckInst t
  let s := alloc.vec.Vec.deref «by»
  let t1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_T)
      self.linear i
  let (sum1, t2) ← check.side.add_dual ringCheckInst sum s t1 self.room
  ok ({ self with room := t2 }, sum1)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::start]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.start_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (sum : Clause0_Sum)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Sum) ((check.side.Side B Clause0_L
    Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum))
  | some i =>
    let (self1, sum1) ← check.side.Side.add_linear ringCheckInst self i sum
    ok (cont (iter1, self1, sum1))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::start]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.start_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (sum : Clause0_Sum)
  :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Sum)
  := do
  loop
    (fun (iter1, self1, sum1) => check.side.Side.start_loop.body ringCheckInst
      iter1 self1 sum1)
    (iter, self, sum)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::start]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.start
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (plan : program.Plan) (points1 : Slice base.Data) :
  Result (check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  := do
  let t ← check.side.Side.at_me ringCheckInst self check.rows.Read.Out
  let v ← check.side.columns ringCheckInst t
  let wires ← check.side.Side.wires ringCheckInst { self with theta := v } plan
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let n ← base.Ring.degree r
  let sum ← ringCheckInst.sum
  let i := alloc.vec.Vec.len self.linear
  let (self1, sum1) ←
    check.side.Side.start_loop ringCheckInst { start := 0#usize, «end» := i }
      { self with theta := v } sum
  let (t1, sum2) ← ringCheckInst.take sum1
  let t2 ← ringCheckInst.node 1#usize
  let v1 ← alloc.vec.Vec.push self1.extra (t1, 0#usize, t2)
  let t3 ←
    check.side.Side.at_me ringCheckInst { self1 with extra := v1 }
      check.rows.Read.Unit
  let «by» ← check.side.columns ringCheckInst t3
  let i1 ← rule.X0
  let b ← rule.off self1.without i1
  let (t4, wires1, sum3) ←
    if b
    then ok (self1.room, wires, sum2)
    else
      do
      let s := alloc.vec.Vec.deref «by»
      let p ← check.rows.held ringCheckInst.baseHeldInst points1 wires.x0
      let t5 ← check.side.whole ringCheckInst p 0#usize n
      let (sum4, t6) ← check.side.add_dual ringCheckInst sum2 s t5 self1.room
      ok (t6, wires, sum4)
  let (t5, _) ← ringCheckInst.take sum3
  let t6 ← ringCheckInst.node 1#usize
  let v2 ← alloc.vec.Vec.push v1 (t5, 1#usize, t6)
  let t7 ← ringCheckInst.node 1#usize
  let one ← check.rows.first_lane ringCheckInst t7
  let i2 ← rule.Y0
  let b1 ← rule.off self1.without i2
  let y0 ←
    if b1
    then ringCheckInst.NONE
    else
      do
      let p ← check.rows.held ringCheckInst.baseHeldInst points1 wires1.y0
      check.side.whole ringCheckInst p 0#usize n
  let t8 ← ringCheckInst.NONE
  let a := Array.repeat 3#usize t8
  let s ← lift (Array.to_slice a)
  let v3 ←
    alloc.vec.Vec.extend_from_slice
      ringCheckInst.TensorInst.coremarkerCopyInst.cloneInst self1.s s
  let t9 ← ringCheckInst.NONE
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ one, t9, y0 ]))
  let v4 ←
    alloc.vec.Vec.extend_from_slice
      ringCheckInst.TensorInst.coremarkerCopyInst.cloneInst self1.y s1
  ok { self1 with s := v3, y := v4, extra := v2, room := t4 }

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::new]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.new_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Clause0_Sum) (linear : alloc.vec.Vec Clause0_T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_Sum) × (alloc.vec.Vec Clause0_T)) ((alloc.vec.Vec Clause0_Sum) ×
    (alloc.vec.Vec Clause0_T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, linear))
  | some i =>
    let (t, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        Clause0_Sum) v i
    let (t1, t2) ← ringCheckInst.take t
    let linear1 ← alloc.vec.Vec.push linear t1
    let v1 := index_mut_back t2
    ok (cont (iter1, v1, linear1))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::new]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.new_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Clause0_Sum) (linear : alloc.vec.Vec Clause0_T) :
  Result ((alloc.vec.Vec Clause0_Sum) × (alloc.vec.Vec Clause0_T))
  := do
  loop
    (fun (iter1, v1, linear1) => check.side.Side.new_loop.body ringCheckInst
      iter1 v1 linear1)
    (iter, v, linear)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::new]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.new
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (plan : program.Plan)
  (points1 : Slice base.Data) (test : Std.Usize) (me : Std.Usize)
  (g : Array Std.U8 64#usize) (without : Std.U64) :
  Result (check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  := do
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let layout ← check.layout.Layout.of plan r
  let room ← ringCheckInst.room
  let weights ←
    check.side.weights ringCheckInst.baseHeldInst.BaseInst plan.terms me
  let s ← check.side.coins ringCheckInst (Rust.toStr "large-engine/weights") g
  let (rows, room1) ←
    check.rows.Rows.of ringCheckInst plan points1 layout.width s without room
  let i := alloc.vec.Vec.len rows.sums
  let linear := alloc.vec.Vec.with_capacity Clause0_T i
  let i1 := alloc.vec.Vec.len rows.sums
  let (v, linear1) ←
    check.side.Side.new_loop ringCheckInst { start := 0#usize, «end» := i1 }
      rows.sums linear
  let v1 ← alloc.vec.Vec.clear Global v
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      layout.blocks 0#usize
  let i3 ← core.num.Usize.div_ceil layout.stars i2
  let stars ← 3#usize + i3
  let early ←
    if layout.stay = 2#usize
    then
      do
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          layout.blocks 1#usize
      core.num.Usize.div_ceil stars i4
    else ok stars
  let i4 ← layout.each * layout.width
  let i5 ← early + i4
  let most ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize stars i5
  let t ← ringCheckInst.powers
  let v2 := alloc.vec.Vec.with_capacity Clause0_T most
  let v3 := alloc.vec.Vec.with_capacity Clause0_T most
  let v4 :=
    alloc.vec.Vec.with_capacity (Clause0_T × Std.Usize × Clause0_L) 2#usize
  let v5 := alloc.vec.Vec.with_capacity Clause0_L 16#usize
  let t1 ← ringCheckInst.ZERO
  check.side.Side.start ringCheckInst
    {
      test,
      me,
      layout,
      rows := { rows with sums := v1 },
      linear := linear1,
      weights,
      z := t,
      theta := (alloc.vec.Vec.new Clause0_T),
      s := v2,
      y := v3,
      extra := v4,
      first := (alloc.vec.Vec.new Clause0_L),
      kept := v5,
      claim := t1,
      room := room1,
      without
    } plan points1

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::levels]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.levels
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) :
  Result Std.Usize
  := do
  ok (alloc.vec.Vec.len self.layout.blocks)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::close]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.close
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (sum : Clause0_Sum)
  («to» : Clause0_L) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Sum ×
    Clause0_L)
  := do
  let (x, sum1) ← ringCheckInst.take sum
  let last ← ringCheckInst.sum
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_T)
      self.theta 0#usize
  let (last1, t1) ← ringCheckInst.add_lanewise last t x self.room
  let (t2, _) ← ringCheckInst.total last1
  let to1 ← ringCheckInst.plus «to» t2
  let _ ← ringCheckInst.TensorInst.zeroizeZeroizeInst.zeroize x
  ok ({ self with room := t1 }, sum1, to1)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::meet]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.meet_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (v : alloc.vec.Vec Clause0_Group)
  (v1 : alloc.vec.Vec Clause0_L) (r : Std.Usize) (b : Std.Usize)
  (far : Std.Usize) (run1 : Std.Usize) (turns : Clause0_Turns)
  (iter : core.ops.range.Range Std.Usize) (t : Clause0_Room)
  (sums : Slice Clause0_Sum) (product : Clause0_Group) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Room × (Slice
    Clause0_Sum) × Clause0_Group) (Clause0_Room × (Slice Clause0_Sum) ×
    Clause0_Group))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t, sums, product))
  | some k =>
    let i ← k / b
    let i1 ← i * far
    let i2 ← k % b
    let i3 ← i2 * run1
    let i4 ← i1 + i3
    let x ← i4 + r
    let i5 := alloc.vec.Vec.len v
    if x < i5
    then
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          Clause0_Group) v x
      let product1 ← ringCheckInst.product t1 turns product
      let i6 ← k % b
      let (t2, index_mut_back) ← Slice.index_mut_usize sums i6
      let t3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_L)
          v1 x
      let (t4, t5) ← ringCheckInst.add_group t2 t3 product1 t
      let s := index_mut_back t4
      ok (cont (iter1, t5, s, product1))
    else ok (cont (iter1, t, sums, product))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::meet]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.meet_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Clause0_Group) (v1 : alloc.vec.Vec Clause0_L)
  (t : Clause0_Room) (r : Std.Usize) (b : Std.Usize) (far : Std.Usize)
  (run1 : Std.Usize) (sums : Slice Clause0_Sum) (product : Clause0_Group)
  (turns : Clause0_Turns) :
  Result (Clause0_Room × (Slice Clause0_Sum) × Clause0_Group)
  := do
  loop
    (fun (iter1, t1, sums1, product1) => check.side.Side.meet_loop.body
      ringCheckInst v v1 r b far run1 turns iter1 t1 sums1 product1)
    (iter, t, sums, product)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::meet]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.meet
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (p : (Std.Usize × Std.Usize))
  (t : (Std.Usize × Std.Usize × Std.Usize × Std.Usize))
  (sums : Slice Clause0_Sum) (product : Clause0_Group) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_Sum) × Clause0_Group)
  := do
  let (y, r) := p
  let (b, before, far, run1) := t
  let t1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Group)
      self.rows.right y
  let turns ← ringCheckInst.turns t1
  let i ← b * before
  let (t2, sums1, product1) ←
    check.side.Side.meet_loop ringCheckInst { start := 0#usize, «end» := i }
      self.rows.left self.rows.weights self.room r b far run1 sums product
      turns
  let _ ← ringCheckInst.TurnedInst.zeroizeZeroizeInst.zeroize turns
  ok ({ self with room := t2 }, sums1, product1)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::meet_run]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.meet_run_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (first : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (sums : Slice Clause0_Sum) (product : Clause0_Group) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × (Slice Clause0_Sum) × Clause0_Group)
    ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_Sum) × Clause0_Group))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sums, product))
  | some r =>
    let i4 ← first + r
    let i5 := alloc.vec.Vec.len self.rows.left
    if i4 < i5
    then
      let i6 ← first + r
      let (self1, sums1, product1) ←
        check.side.Side.meet ringCheckInst self (i6, r) (i, i1, i2, i3) sums
          product
      ok (cont (iter1, self1, sums1, product1))
    else ok (cont (iter1, self, sums, product))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::meet_run]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.meet_run_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (first : Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (sums : Slice Clause0_Sum) (product : Clause0_Group) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_Sum) × Clause0_Group)
  := do
  loop
    (fun (iter1, self1, sums1, product1) => check.side.Side.meet_run_loop.body
      ringCheckInst first i i1 i2 i3 iter1 self1 sums1 product1)
    (iter, self, sums, product)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::meet_run]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.meet_run
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (first : Std.Usize)
  (sizes : (Std.Usize × Std.Usize × Std.Usize × Std.Usize))
  (sums : Slice Clause0_Sum) (product : Clause0_Group) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_Sum) × Clause0_Group)
  := do
  let (i, i1, i2, i3) := sizes
  check.side.Side.meet_run_loop ringCheckInst { start := 0#usize, «end» := i3 }
    self first i i1 i2 i3 sums product

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::carry]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.carry_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (early : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (sums : Slice Clause0_Sum) (outer : Slice Clause0_Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × (Slice Clause0_Sum) × (Slice Clause0_Sum))
    ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_Sum) × (Slice Clause0_Sum)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sums, outer))
  | some m =>
    let (t, index_mut_back) ← Slice.index_mut_usize sums m
    let (part, t1) ← ringCheckInst.take t
    let (t2, index_mut_back1) ← Slice.index_mut_usize outer m
    let t3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_L)
        self.first early
    let (t4, t5) ← ringCheckInst.add_scaled_by t2 t3 part self.room
    let _ ← ringCheckInst.TensorInst.zeroizeZeroizeInst.zeroize part
    let s := index_mut_back1 t4
    let s1 := index_mut_back t1
    ok (cont (iter1, { self with room := t5 }, s1, s))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::carry]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.carry_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (early : Std.Usize)
  (sums : Slice Clause0_Sum) (outer : Slice Clause0_Sum) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_Sum) × (Slice Clause0_Sum))
  := do
  loop
    (fun (iter1, self1, sums1, outer1) => check.side.Side.carry_loop.body
      ringCheckInst early iter1 self1 sums1 outer1)
    (iter, self, sums, outer)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::carry]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.carry
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (early : Std.Usize)
  (sums : Slice Clause0_Sum) (outer : Slice Clause0_Sum) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_Sum) × (Slice Clause0_Sum))
  := do
  let i := Slice.len sums
  check.side.Side.carry_loop ringCheckInst { start := 0#usize, «end» := i }
    self early sums outer

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::close_all]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.close_all_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) («at» : Std.Usize) (step : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (sums : Slice Clause0_Sum) (cross : Slice Clause0_L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × (Slice Clause0_Sum) × (Slice Clause0_L))
    ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_Sum) × (Slice Clause0_L)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sums, cross))
  | some m =>
    let (t, index_mut_back) ← Slice.index_mut_usize sums m
    let i ← step * m
    let i1 ← «at» + i
    let (t1, index_mut_back1) ← Slice.index_mut_usize cross i1
    let (self1, t2, t3) ← check.side.Side.close ringCheckInst self t t1
    let s := index_mut_back1 t3
    let s1 := index_mut_back t2
    ok (cont (iter1, self1, s1, s))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::close_all]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.close_all_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (sums : Slice Clause0_Sum) (cross : Slice Clause0_L) («at» : Std.Usize)
  (step : Std.Usize) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_Sum) × (Slice Clause0_L))
  := do
  loop
    (fun (iter1, self1, sums1, cross1) => check.side.Side.close_all_loop.body
      ringCheckInst «at» step iter1 self1 sums1 cross1)
    (iter, self, sums, cross)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::close_all]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.close_all
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (sums : Slice Clause0_Sum) (cross : Slice Clause0_L) («at» : Std.Usize)
  (step : Std.Usize) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_Sum) × (Slice Clause0_L))
  := do
  let i := Slice.len sums
  check.side.Side.close_all_loop ringCheckInst { start := 0#usize, «end» := i }
    self sums cross «at» step

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_groups]: loop body 1:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.cross_groups_loop0_loop0.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (l : Std.Usize) (b : Std.Usize)
  (before : Std.Usize) (run1 : Std.Usize) (far : Std.Usize) (right : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (sums : alloc.vec.Vec Clause0_Sum) (outer : alloc.vec.Vec Clause0_Sum)
  (product : Clause0_Group) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × (alloc.vec.Vec Clause0_Sum) ×
    (alloc.vec.Vec Clause0_Sum) × Clause0_Group) ((check.side.Side B Clause0_L
    Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × (alloc.vec.Vec Clause0_Sum) ×
    (alloc.vec.Vec Clause0_Sum) × Clause0_Group))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sums, outer, product))
  | some early =>
    let i ← early * far
    let i1 ← right * run1
    let i2 ← i + i1
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let (self1, s1, product1) ←
      check.side.Side.meet_run ringCheckInst self i2 (b, before, far, run1) s
        product
    if l != 0#usize
    then
      let sums1 := deref_mut_back s1
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sums1)
      let (s3, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut outer)
      let (self2, s4, s5) ←
        check.side.Side.carry ringCheckInst self1 early s2 s3
      let outer1 := deref_mut_back2 s5
      let sums2 := deref_mut_back1 s4
      ok (cont (iter1, self2, sums2, outer1, product1))
    else
      let sums1 := deref_mut_back s1
      ok (cont (iter1, self1, sums1, outer, product1))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_groups]: loop 1:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.cross_groups_loop0_loop0
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (l : Std.Usize)
  (b : Std.Usize) (before : Std.Usize) (run1 : Std.Usize) (far : Std.Usize)
  (sums : alloc.vec.Vec Clause0_Sum) (outer : alloc.vec.Vec Clause0_Sum)
  (product : Clause0_Group) (right : Std.Usize) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (alloc.vec.Vec
    Clause0_Sum) × (alloc.vec.Vec Clause0_Sum) × Clause0_Group)
  := do
  loop
    (fun (iter1, self1, sums1, outer1, product1) =>
      check.side.Side.cross_groups_loop0_loop0.body ringCheckInst l b before
      run1 far right iter1 self1 sums1 outer1 product1)
    (iter, self, sums, outer, product)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_groups]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.cross_groups_loop0.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (l : Std.Usize) (b : Std.Usize)
  (before : Std.Usize) (run1 : Std.Usize) (far : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (cross : Slice Clause0_L) (sums : alloc.vec.Vec Clause0_Sum)
  (outer : alloc.vec.Vec Clause0_Sum) (product : Clause0_Group) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × (Slice Clause0_L) × (alloc.vec.Vec
    Clause0_Sum) × (alloc.vec.Vec Clause0_Sum) × Clause0_Group)
    ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_L) × Clause0_Group))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, cross, product))
  | some right =>
    let (self1, sums1, outer1, product1) ←
      check.side.Side.cross_groups_loop0_loop0 ringCheckInst
        { start := 0#usize, «end» := before } self l b before run1 far sums
        outer product right
    if l = 0#usize
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums1)
      let (self2, s1, cross1) ←
        check.side.Side.close_all ringCheckInst self1 s cross right b
      let sums2 := deref_mut_back s1
      ok (cont (iter1, self2, cross1, sums2, outer1, product1))
    else
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut outer1)
      let (self2, s1, cross1) ←
        check.side.Side.close_all ringCheckInst self1 s cross right b
      let outer2 := deref_mut_back s1
      ok (cont (iter1, self2, cross1, sums1, outer2, product1))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_groups]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.cross_groups_loop0
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (l : Std.Usize)
  (cross : Slice Clause0_L) (b : Std.Usize) (before : Std.Usize)
  (run1 : Std.Usize) (far : Std.Usize) (sums : alloc.vec.Vec Clause0_Sum)
  (outer : alloc.vec.Vec Clause0_Sum) (product : Clause0_Group) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_L) × Clause0_Group)
  := do
  loop
    (fun (iter1, self1, cross1, sums1, outer1, product1) =>
      check.side.Side.cross_groups_loop0.body ringCheckInst l b before run1 far
      iter1 self1 cross1 sums1 outer1 product1)
    (iter, self, cross, sums, outer, product)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_groups]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.cross_groups
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (l : Std.Usize)
  (cross : Slice Clause0_L) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_L))
  := do
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.layout.blocks l
  let count := alloc.vec.Vec.len self.rows.left
  let inner ←
    if self.layout.stay = 2#usize
    then
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.layout.blocks 1#usize
    else ok 1#usize
  let (before, run1) ←
    if l = 0#usize
    then do
         let i ← inner * self.layout.each
         ok (1#usize, i)
    else
      do
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          self.layout.blocks 0#usize
      ok (i, self.layout.each)
  let far ← inner * self.layout.each
  let sums ← check.side.zeros ringCheckInst b
  let outer ← check.side.zeros ringCheckInst b
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let i ← base.Ring.planes r
  let empty ← base.Planes.new ringCheckInst.baseHeldInst.BaseInst i 0#usize
  let product ←
    ringCheckInst.group empty 0#usize 0#usize 0#usize 1#usize self.layout.width
  let i1 ← if count = 0#usize
           then ok 0#usize
           else ok b
  let (self1, cross1, product1) ←
    check.side.Side.cross_groups_loop0 ringCheckInst
      { start := 0#usize, «end» := i1 } self l cross b before run1 far sums
      outer product
  let _ ← ringCheckInst.GroupedInst.zeroizeZeroizeInst.zeroize product1
  ok (self1, cross1)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::star]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.star
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (plan : program.Plan) (e : Std.Usize) :
  Result (Std.Usize × Std.Usize × Std.Usize × Std.Usize)
  := do
  let s := alloc.vec.Vec.deref self.rows.sets
  let (set, «at») ← check.side.find s e
  let (star, _, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Star ×
      Std.Usize × Clause0_L)) self.rows.sets set
  let (_, g, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Star ×
      Std.Usize × Clause0_L)) self.rows.sets set
  let size ← star.period * star.runs
  let i ← star.period * star.runs
  let first ← i * g
  let i1 := star.s
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      plan.nodes i1
  let lane ← if n.count = size
             then ok «at»
             else first + «at»
  let i2 ← «at» / star.period
  let i3 ← i2 * star.period
  let i4 ← first + i3
  let i5 ← «at» % star.period
  ok (set, i4, i5, lane)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::right]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.right
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (plan : program.Plan) (points1 : Slice base.Data) (e : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let (set, _, _, lane) ← check.side.Side.star ringCheckInst self plan e
  let (s, _, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Star ×
      Std.Usize × Clause0_L)) self.rows.sets set
  let p ← check.rows.held ringCheckInst.baseHeldInst points1 s.s
  check.side.point ringCheckInst.baseHeldInst.BaseInst p lane

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::rights]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.rights_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (v : alloc.vec.Vec Std.Usize)
  (r : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (v1 : alloc.vec.Vec Clause0_T) (v2 : alloc.vec.Vec (Array Std.U64 8#usize))
  (t : Clause0_T) (v3 : alloc.vec.Vec Clause0_T) (v4 : alloc.vec.Vec Clause0_T)
  (v5 : alloc.vec.Vec Clause0_T)
  (v6 : alloc.vec.Vec (Clause0_T × Std.Usize × Clause0_L))
  (v7 : alloc.vec.Vec Clause0_L) (v8 : alloc.vec.Vec Clause0_L)
  (t1 : Clause0_L) (t2 : Clause0_Room) (i6 : Std.U64) (plan : program.Plan)
  (points1 : Slice base.Data) (iter : core.ops.range.Range Std.Usize)
  (right : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done right)
  | some e =>
    let a ←
      check.side.Side.right ringCheckInst
        {
          test := i,
          me := i1,
          layout :=
            { width := i2, stars := i3, stay := i4, each := i5, blocks := v },
          rows := r,
          linear := v1,
          weights := v2,
          z := t,
          theta := v3,
          s := v4,
          y := v5,
          extra := v6,
          first := v7,
          kept := v8,
          claim := t1,
          room := t2,
          without := i6
        } plan points1 e
    let right1 ← alloc.vec.Vec.push right a
    ok (cont (iter1, right1))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::rights]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.rights_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (r : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (v1 : alloc.vec.Vec Clause0_T) (v2 : alloc.vec.Vec (Array Std.U64 8#usize))
  (t : Clause0_T) (v3 : alloc.vec.Vec Clause0_T) (v4 : alloc.vec.Vec Clause0_T)
  (v5 : alloc.vec.Vec Clause0_T)
  (v6 : alloc.vec.Vec (Clause0_T × Std.Usize × Clause0_L))
  (v7 : alloc.vec.Vec Clause0_L) (v8 : alloc.vec.Vec Clause0_L)
  (t1 : Clause0_L) (t2 : Clause0_Room) (i6 : Std.U64) (plan : program.Plan)
  (points1 : Slice base.Data) (right : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, right1) => check.side.Side.rights_loop.body ringCheckInst i i1
      i2 i3 i4 i5 v r v1 v2 t v3 v4 v5 v6 v7 v8 t1 t2 i6 plan points1 iter1
      right1)
    (iter, right)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::rights]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.rights
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (plan : program.Plan) (points1 : Slice base.Data) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  let right :=
    alloc.vec.Vec.with_capacity (Array Std.U64 8#usize) self.layout.stars
  check.side.Side.rights_loop ringCheckInst
    { start := 0#usize, «end» := self.layout.stars } self.test self.me
    self.layout.width self.layout.stars self.layout.stay self.layout.each
    self.layout.blocks self.rows self.linear self.weights self.z self.theta
    self.s self.y self.extra self.first self.kept self.claim self.room
    self.without plan points1 right

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_run]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.cross_run_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) («at» : Std.Usize) (each : Std.Usize)
  (right : Slice (Array Std.U64 8#usize)) (i : Std.Usize) (i1 : Std.Usize)
  (weight : Clause0_L) (run1 : Clause0_Turns) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (t : Clause0_Room)
  (sums : Slice Clause0_Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Room × (Slice
    Clause0_Sum)) (Clause0_Room × (Slice Clause0_Sum)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t, sums))
  | some other =>
    let i2 ← other * each
    let i3 ← i2 + «at»
    let part ← check.side.runs ringCheckInst run1 (i, len, i1) right i3
    let (t1, index_mut_back) ← Slice.index_mut_usize sums other
    let (t2, t3) ← ringCheckInst.add_scaled_by t1 weight part t
    let _ ← ringCheckInst.TensorInst.zeroizeZeroizeInst.zeroize part
    let s := index_mut_back t2
    ok (cont (iter1, t3, s))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_run]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.cross_run_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (t : Clause0_Room) («at» : Std.Usize) (each : Std.Usize)
  (right : Slice (Array Std.U64 8#usize)) (sums : Slice Clause0_Sum)
  (i : Std.Usize) (i1 : Std.Usize) (weight : Clause0_L) (run1 : Clause0_Turns)
  (len : Std.Usize) :
  Result (Clause0_Room × (Slice Clause0_Sum))
  := do
  loop
    (fun (iter1, t1, sums1) => check.side.Side.cross_run_loop.body
      ringCheckInst «at» each right i i1 weight run1 len iter1 t1 sums1)
    (iter, t, sums)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_run]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.cross_run
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (p : (program.Plan × (Slice base.Data)))
  (t : (Std.Usize × Std.Usize × Std.Usize × Std.Usize))
  (right : Slice (Array Std.U64 8#usize)) (sums : Slice Clause0_Sum) :
  Result (Std.Usize × (check.side.Side B Clause0_L Clause0_T Clause0_Sum
    Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) ×
    (Slice Clause0_Sum))
  := do
  let (plan, points1) := p
  let (e, «end», «at», each) := t
  let (set, «from», i, _) ← check.side.Side.star ringCheckInst self plan e
  let (star, _, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Star ×
      Std.Usize × Clause0_L)) self.rows.sets set
  let (_, _, weight) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Star ×
      Std.Usize × Clause0_L)) self.rows.sets set
  let p1 ← check.rows.held ringCheckInst.baseHeldInst points1 star.x
  let run1 ← ringCheckInst.run p1 «from» star.period
  let i1 ← star.period - i
  let i2 ← «end» - e
  let len ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i2
  let i3 := Slice.len sums
  let (t1, sums1) ←
    check.side.Side.cross_run_loop ringCheckInst
      { start := 0#usize, «end» := i3 } self.room «at» each right sums i
      star.period weight run1 len
  let _ ← ringCheckInst.TurnedInst.zeroizeZeroizeInst.zeroize run1
  ok (len, { self with room := t1 }, sums1)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_stars]: loop body 1:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.cross_stars_loop0_loop0.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (plan : program.Plan)
  (points1 : Slice base.Data) (each : Std.Usize)
  (right : alloc.vec.Vec (Array Std.U64 8#usize)) (m : Std.Usize)
  («end» : Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (sums : alloc.vec.Vec Clause0_Sum) (e : Std.Usize) :
  Result (ControlFlow ((check.side.Side B Clause0_L Clause0_T Clause0_Sum
    Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) ×
    (alloc.vec.Vec Clause0_Sum) × Std.Usize) ((check.side.Side B Clause0_L
    Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × (alloc.vec.Vec Clause0_Sum)))
  := do
  if e < «end»
  then
    let i ← m * each
    let i1 ← e - i
    let s := alloc.vec.Vec.deref right
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let (i2, self1, s2) ←
      check.side.Side.cross_run ringCheckInst self (plan, points1) (e, «end»,
        i1, each) s s1
    let e1 ← e + i2
    let sums1 := deref_mut_back s2
    ok (cont (self1, sums1, e1))
  else ok (done (self, sums))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_stars]: loop 1:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.cross_stars_loop0_loop0
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (plan : program.Plan) (points1 : Slice base.Data) (each : Std.Usize)
  (right : alloc.vec.Vec (Array Std.U64 8#usize))
  (sums : alloc.vec.Vec Clause0_Sum) (m : Std.Usize) (e : Std.Usize)
  («end» : Std.Usize) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (alloc.vec.Vec
    Clause0_Sum))
  := do
  loop
    (fun (self1, sums1, e1) => check.side.Side.cross_stars_loop0_loop0.body
      ringCheckInst plan points1 each right m «end» self1 sums1 e1)
    (self, sums, e)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_stars]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.cross_stars_loop0.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (plan : program.Plan)
  (points1 : Slice base.Data) (b : Std.Usize) (count : Std.Usize)
  (each : Std.Usize) (right : alloc.vec.Vec (Array Std.U64 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (cross : Slice Clause0_L) (sums : alloc.vec.Vec Clause0_Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × (Slice Clause0_L) × (alloc.vec.Vec
    Clause0_Sum)) ((check.side.Side B Clause0_L Clause0_T Clause0_Sum
    Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) ×
    (Slice Clause0_L)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, cross))
  | some m =>
    let e ← m * each
    let i ← m + 1#usize
    let i1 ← i * each
    let «end» ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize count i1
    let (self1, sums1) ←
      check.side.Side.cross_stars_loop0_loop0 ringCheckInst self plan points1
        each right sums m e «end»
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums1)
    let i2 ← m * b
    let (self2, s1, cross1) ←
      check.side.Side.close_all ringCheckInst self1 s cross i2 1#usize
    let sums2 := deref_mut_back s1
    ok (cont (iter1, self2, cross1, sums2))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_stars]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.cross_stars_loop0
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (plan : program.Plan) (points1 : Slice base.Data) (cross : Slice Clause0_L)
  (b : Std.Usize) (count : Std.Usize) (each : Std.Usize)
  (right : alloc.vec.Vec (Array Std.U64 8#usize))
  (sums : alloc.vec.Vec Clause0_Sum) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_L))
  := do
  loop
    (fun (iter1, self1, cross1, sums1) =>
      check.side.Side.cross_stars_loop0.body ringCheckInst plan points1 b count
      each right iter1 self1 cross1 sums1)
    (iter, self, cross, sums)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_stars]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.cross_stars
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (plan : program.Plan) (points1 : Slice base.Data) (cross : Slice Clause0_L) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_L))
  := do
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.layout.blocks 0#usize
  let each ← core.num.Usize.div_ceil self.layout.stars b
  let right ← check.side.Side.rights ringCheckInst self plan points1
  let sums ← check.side.zeros ringCheckInst b
  let (self1, cross1) ←
    check.side.Side.cross_stars_loop0 ringCheckInst
      { start := 0#usize, «end» := b } self plan points1 cross b
      self.layout.stars each right sums
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      8#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) right
  ok (self1, cross1)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::left]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.left_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (v : alloc.vec.Vec (Clause0_T × Std.Usize × Clause0_L)) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Clause0_T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_T) Clause0_T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let (_, i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Clause0_T ×
        Std.Usize × Clause0_L)) v i
    if i1 = «at»
    then
      let (t, _, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Clause0_T ×
          Std.Usize × Clause0_L)) v i
      let x1 ← ringCheckInst.add_to x t
      ok (cont (iter1, x1))
    else ok (cont (iter1, x))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::left]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.left_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Clause0_T × Std.Usize × Clause0_L)) («at» : Std.Usize)
  (x : Clause0_T) :
  Result Clause0_T
  := do
  loop
    (fun (iter1, x1) => check.side.Side.left_loop.body ringCheckInst v «at»
      iter1 x1)
    (iter, x)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::left]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.left
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) («at» : Std.Usize)
  (sum : Clause0_Sum) :
  Result (Clause0_T × (check.side.Side B Clause0_L Clause0_T Clause0_Sum
    Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) ×
    Clause0_Sum)
  := do
  let s := alloc.vec.Vec.deref self.theta
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_T)
      self.s «at»
  let (sum1, t1) ← check.side.add_dual ringCheckInst sum s t self.room
  let (x, sum2) ← ringCheckInst.take sum1
  let i := alloc.vec.Vec.len self.extra
  let x1 ←
    check.side.Side.left_loop ringCheckInst { start := 0#usize, «end» := i }
      self.extra «at» x
  ok (x1, { self with room := t1 }, sum2)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_entry]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.cross_entry_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (x : Clause0_T) (each : Std.Usize)
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (sums : Slice Clause0_Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × (Slice Clause0_Sum)) ((check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × (Slice Clause0_Sum)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sums))
  | some other =>
    let i ← other * each
    let i1 ← i + r
    let i2 := alloc.vec.Vec.len self.s
    if i1 < i2
    then
      let (t, index_mut_back) ← Slice.index_mut_usize sums other
      let i3 ← other * each
      let i4 ← i3 + r
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_T)
          self.y i4
      let (t2, t3) ← ringCheckInst.add_lanewise t x t1 self.room
      let s := index_mut_back t2
      ok (cont (iter1, { self with room := t3 }, s))
    else ok (cont (iter1, self, sums))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_entry]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.cross_entry_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (x : Clause0_T)
  (each : Std.Usize) (r : Std.Usize) (sums : Slice Clause0_Sum) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_Sum))
  := do
  loop
    (fun (iter1, self1, sums1) => check.side.Side.cross_entry_loop.body
      ringCheckInst x each r iter1 self1 sums1)
    (iter, self, sums)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_entry]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.cross_entry
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (x : Clause0_T)
  (each : Std.Usize) (r : Std.Usize) (sums : Slice Clause0_Sum) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_Sum))
  := do
  let i := Slice.len sums
  check.side.Side.cross_entry_loop ringCheckInst
    { start := 0#usize, «end» := i } self x each r sums

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_block]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.cross_block_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (m : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (sum : Clause0_Sum)
  (sums : Slice Clause0_Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Sum × (Slice Clause0_Sum))
    ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Sum ×
    (Slice Clause0_Sum)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum, sums))
  | some «at» =>
    let (x, self1, sum1) ← check.side.Side.left ringCheckInst self «at» sum
    let i ← m * each
    let i1 ← «at» - i
    let (self2, sums1) ←
      check.side.Side.cross_entry ringCheckInst self1 x each i1 sums
    let _ ← ringCheckInst.TensorInst.zeroizeZeroizeInst.zeroize x
    ok (cont (iter1, self2, sum1, sums1))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_block]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.cross_block_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (m : Std.Usize)
  (each : Std.Usize) (sum : Clause0_Sum) (sums : Slice Clause0_Sum) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Sum ×
    (Slice Clause0_Sum))
  := do
  loop
    (fun (iter1, self1, sum1, sums1) => check.side.Side.cross_block_loop.body
      ringCheckInst m each iter1 self1 sum1 sums1)
    (iter, self, sum, sums)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_block]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.cross_block
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (m : Std.Usize)
  (each : Std.Usize) (sum : Clause0_Sum) (sums : Slice Clause0_Sum) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Sum ×
    (Slice Clause0_Sum))
  := do
  let i ← m * each
  let i1 := alloc.vec.Vec.len self.s
  let i2 ← m + 1#usize
  let i3 ← i2 * each
  let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i3
  check.side.Side.cross_block_loop ringCheckInst { start := i, «end» := i4 }
    self m each sum sums

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_whole]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.cross_whole_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (b : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (cross : Slice Clause0_L) (sum : Clause0_Sum)
  (sums : alloc.vec.Vec Clause0_Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × (Slice Clause0_L) × Clause0_Sum ×
    (alloc.vec.Vec Clause0_Sum)) ((check.side.Side B Clause0_L Clause0_T
    Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × (Slice Clause0_L)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, cross))
  | some m =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let (self1, sum1, s1) ←
      check.side.Side.cross_block ringCheckInst self m each sum s
    let i ← m * b
    let i1 ← m + 1#usize
    let i2 ← i1 * b
    let (s2, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Clause0_L) cross
        { start := i, «end» := i2 }
    let sums1 := deref_mut_back s1
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sums1)
    let (s4, s5) ← check.side.add_totals ringCheckInst s2 s3
    let sums2 := deref_mut_back1 s5
    let cross1 := index_mut_back s4
    ok (cont (iter1, self1, cross1, sum1, sums2))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_whole]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.cross_whole_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (b : Std.Usize)
  (cross : Slice Clause0_L) (each : Std.Usize) (sum : Clause0_Sum)
  (sums : alloc.vec.Vec Clause0_Sum) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_L))
  := do
  loop
    (fun (iter1, self1, cross1, sum1, sums1) =>
      check.side.Side.cross_whole_loop.body ringCheckInst b each iter1 self1
      cross1 sum1 sums1)
    (iter, self, cross, sum, sums)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::cross_whole]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.cross_whole
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (b : Std.Usize)
  (cross : Slice Clause0_L) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Slice
    Clause0_L))
  := do
  let i := alloc.vec.Vec.len self.s
  let each ← core.num.Usize.div_ceil i b
  let sum ← ringCheckInst.sum
  let sums ← check.side.zeros ringCheckInst b
  check.side.Side.cross_whole_loop ringCheckInst
    { start := 0#usize, «end» := b } self b cross each sum sums

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::level]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.level_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (v : alloc.vec.Vec (Array Std.U64 8#usize))
  (t : Clause0_T) (b : Std.Usize) (n : Std.Usize) (slots : Std.Usize)
  (cross : alloc.vec.Vec Clause0_L) (low : Std.Usize)
  (masks : base.Planes B Clause0_Clause0_Clause0_Word)
  (below : alloc.vec.Vec Clause0_L) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec Clause0_L) (t1 : Clause0_Room)
  (out : base.Planes B Clause0_Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_L) × Clause0_Room × (base.Planes B Clause0_Clause0_Clause0_Word))
    ((alloc.vec.Vec Clause0_L) × Clause0_Room × (base.Planes B
    Clause0_Clause0_Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, t1, out))
  | some i =>
    let s := alloc.vec.Vec.deref cross
    let s1 := alloc.vec.Vec.deref below
    let i1 ← i + 1#usize
    let value ← check.side.at_node ringCheckInst s s1 b i1
    let i2 ← i / slots
    let i3 ← low * i2
    let t2 ← check.side.whole ringCheckInst masks i3 low
    let i4 ← i % slots
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) v i4
    let mask ← check.ring.scale ringCheckInst t2 a
    let (t3, t4) ← check.ring.join ringCheckInst t mask t1
    let v2 ← alloc.vec.Vec.push v1 t3
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out.data)
    let i5 ← n * i
    let t5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_L) v2
        i
    let t6 ← check.ring.minus ringCheckInst value t5
    let s3 ← ringCheckInst.write s2 i5 t6
    let v3 := deref_mut_back s3
    ok (cont (iter1, v2, t4, { out with data := v3 }))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::level]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.level_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 8#usize)) (t : Clause0_T)
  (v1 : alloc.vec.Vec Clause0_L) (t1 : Clause0_Room) (b : Std.Usize)
  (n : Std.Usize) (slots : Std.Usize) (cross : alloc.vec.Vec Clause0_L)
  (low : Std.Usize) (masks : base.Planes B Clause0_Clause0_Clause0_Word)
  (below : alloc.vec.Vec Clause0_L)
  (out : base.Planes B Clause0_Clause0_Clause0_Word) :
  Result ((alloc.vec.Vec Clause0_L) × Clause0_Room × (base.Planes B
    Clause0_Clause0_Clause0_Word))
  := do
  loop
    (fun (iter1, v2, t2, out1) => check.side.Side.level_loop.body ringCheckInst
      v t b n slots cross low masks below iter1 v2 t2 out1)
    (iter, v1, t1, out)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::level]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.level
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (plan : program.Plan) (points1 : Slice base.Data) (l : Std.Usize) :
  Result (base.Data × (check.side.Side B Clause0_L Clause0_T Clause0_Sum
    Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word))
  := do
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.layout.blocks l
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let n ← base.Ring.degree r
  let slots := alloc.vec.Vec.len self.weights
  let i ← b * b
  let t ← ringCheckInst.ZERO
  let cross ←
    alloc.vec.from_elem ringCheckInst.SingleInst.coremarkerCopyInst.cloneInst t
      i
  let r1 ← ringCheckInst.baseHeldInst.BaseInst.RING
  let i1 ← base.Ring.planes r1
  let low ← n / i1
  let (self1, cross1) ←
    if l < self.layout.stay
    then
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut cross)
      let (self2, s1) ← check.side.Side.cross_groups ringCheckInst self l s
      let cross2 := deref_mut_back s1
      ok (self2, cross2)
    else ok (self, cross)
  let (self2, cross2) ←
    if l = 0#usize
    then
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut cross1)
      let (self3, s1) ←
        check.side.Side.cross_stars ringCheckInst self1 plan points1 s
      let cross3 := deref_mut_back s1
      ok (self3, cross3)
    else ok (self1, cross1)
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut cross2)
  let (self3, s1) ← check.side.Side.cross_whole ringCheckInst self2 b s
  let r2 ← check.side.Side.wires ringCheckInst self3 plan
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
      r2.masks l
  let masks ← check.rows.held ringCheckInst.baseHeldInst points1 w
  let below ← check.ring.denominators ringCheckInst b
  let i2 ← 2#usize * b
  let i3 ← i2 - 2#usize
  let i4 ← n * i3
  let out ← base.Planes.new ringCheckInst.baseHeldInst.BaseInst 1#usize i4
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      ringCheckInst.SingleInst.zeroizeZeroizeInst self3.kept
  let i5 ← 2#usize * b
  let i6 ← i5 - 2#usize
  let cross3 := deref_mut_back s1
  let (v1, t1, out1) ←
    check.side.Side.level_loop ringCheckInst { start := 0#usize, «end» := i6 }
      self3.weights self3.z v self3.room b n slots cross3 low masks below out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      ringCheckInst.SingleInst.zeroizeZeroizeInst cross3
  let d ← ringCheckInst.baseHeldInst.hold out1
  ok (d, { self3 with kept := v1, room := t1 })

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::fold]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.fold_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) («by» : Slice Clause0_L) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Clause0_T × Std.Usize × Clause0_L)) (t : Clause0_Room)
  (sum : Clause0_Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Clause0_T × Std.Usize × Clause0_L)) × Clause0_Room × Clause0_Sum)
    ((alloc.vec.Vec (Clause0_T × Std.Usize × Clause0_L)) × Clause0_Room))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, t))
  | some i =>
    let (_, i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Clause0_T ×
        Std.Usize × Clause0_L)) v i
    let m ← i1 / each
    let t1 ← Slice.index_usize «by» m
    let (t2, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Clause0_T ×
        Std.Usize × Clause0_L)) v i
    let (sum1, t3) ← ringCheckInst.add_scaled_by sum t1 t2 t
    let (t4, sum2) ← ringCheckInst.take sum1
    let (_, i2, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Clause0_T ×
        Std.Usize × Clause0_L)) v i
    let i3 ← i2 % each
    let (_, _, t5) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Clause0_T ×
        Std.Usize × Clause0_L)) v i
    let t6 ← Slice.index_usize «by» m
    let t7 ← ringCheckInst.times t5 t6
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Clause0_T
        × Std.Usize × Clause0_L)) v i
    let v1 := index_mut_back (t4, i3, t7)
    ok (cont (iter1, v1, t3, sum2))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::fold]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.fold_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Clause0_T × Std.Usize × Clause0_L)) (t : Clause0_Room)
  («by» : Slice Clause0_L) (each : Std.Usize) (sum : Clause0_Sum) :
  Result ((alloc.vec.Vec (Clause0_T × Std.Usize × Clause0_L)) × Clause0_Room)
  := do
  loop
    (fun (iter1, v1, t1, sum1) => check.side.Side.fold_loop.body ringCheckInst
      «by» each iter1 v1 t1 sum1)
    (iter, v, t, sum)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::fold]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.fold
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  («by» : Slice Clause0_L) :
  Result (check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  := do
  let i := alloc.vec.Vec.len self.s
  let i1 := Slice.len «by»
  let each ← core.num.Usize.div_ceil i i1
  let sum ← ringCheckInst.sum
  let (v, sum1, t) ←
    check.side.fold ringCheckInst self.s «by» each sum self.room
  let (v1, sum2, t1) ← check.side.fold ringCheckInst self.y «by» each sum1 t
  let i2 := alloc.vec.Vec.len self.extra
  let (v2, t2) ←
    check.side.Side.fold_loop ringCheckInst { start := 0#usize, «end» := i2 }
      self.extra t1 «by» each sum2
  ok { self with s := v, y := v1, extra := v2, room := t2 }

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::spread_run]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.spread_run_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (e : Std.Usize) (first : Std.Usize)
  (each : Std.Usize) («by» : Slice Clause0_L) (i : Std.Usize)
  (lane : Std.Usize) (m : Std.Usize) (i1 : Std.Usize) (weight : Clause0_L)
  (run1 : Clause0_Turns) (right : base.Planes B Clause0_Clause0_Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Clause0_T)
  (v1 : alloc.vec.Vec Clause0_T) (t : Clause0_Room) (sum : Clause0_Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_T) × (alloc.vec.Vec Clause0_T) × Clause0_Room × Clause0_Sum)
    ((alloc.vec.Vec Clause0_T) × (alloc.vec.Vec Clause0_T) × Clause0_Room ×
    Clause0_Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, t, sum))
  | some k =>
    let i2 ← first + e
    let i3 ← i2 + k
    let i4 ← m * each
    let «at» ← i3 - i4
    let i5 ← i + k
    let t1 ← ringCheckInst.run_at run1 i5 i1
    let (sum1, t2) ← ringCheckInst.add_scaled_by sum weight t1 t
    let (t3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Clause0_T)
        v «at»
    let (t4, sum2) ← ringCheckInst.take sum1
    let t5 ← ringCheckInst.add_to t3 t4
    let (t6, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Clause0_T)
        v1 «at»
    let t7 ← Slice.index_usize «by» m
    let i6 ← lane + k
    let a ← check.side.point ringCheckInst.baseHeldInst.BaseInst right i6
    let t8 ← ringCheckInst.add_outer t6 t7 a
    let v2 := index_mut_back1 t8
    let v3 := index_mut_back t5
    ok (cont (iter1, v3, v2, t2, sum2))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::spread_run]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.spread_run_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Clause0_T) (v1 : alloc.vec.Vec Clause0_T)
  (t : Clause0_Room) (e : Std.Usize) (first : Std.Usize) (each : Std.Usize)
  («by» : Slice Clause0_L) (sum : Clause0_Sum) (i : Std.Usize)
  (lane : Std.Usize) (m : Std.Usize) (i1 : Std.Usize) (weight : Clause0_L)
  (run1 : Clause0_Turns) (right : base.Planes B Clause0_Clause0_Clause0_Word) :
  Result ((alloc.vec.Vec Clause0_T) × (alloc.vec.Vec Clause0_T) × Clause0_Room
    × Clause0_Sum)
  := do
  loop
    (fun (iter1, v2, v3, t1, sum1) => check.side.Side.spread_run_loop.body
      ringCheckInst e first each «by» i lane m i1 weight run1 right iter1 v2 v3
      t1 sum1)
    (iter, v, v1, t, sum)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::spread_run]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.spread_run
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (p : (program.Plan × (Slice base.Data)))
  (t : (Std.Usize × Std.Usize × Std.Usize)) («by» : Slice Clause0_L)
  (sum : Clause0_Sum) :
  Result (Std.Usize × (check.side.Side B Clause0_L Clause0_T Clause0_Sum
    Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) ×
    Clause0_Sum)
  := do
  let (plan, points1) := p
  let (e, first, each) := t
  let t1 ← check.side.Side.star ringCheckInst self plan e
  let m ← e / each
  let (set, «from», i, lane) := t1
  let (star, _, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Star ×
      Std.Usize × Clause0_L)) self.rows.sets set
  let (_, _, t2) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Star ×
      Std.Usize × Clause0_L)) self.rows.sets set
  let t3 ← Slice.index_usize «by» m
  let weight ← ringCheckInst.times t2 t3
  let i1 ← star.period - i
  let i2 ← m + 1#usize
  let i3 ← i2 * each
  let i4 ← i3 - e
  let len ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i4
  let p1 ← check.rows.held ringCheckInst.baseHeldInst points1 star.x
  let run1 ← ringCheckInst.run p1 «from» star.period
  let right ← check.rows.held ringCheckInst.baseHeldInst points1 star.s
  let (v, v1, t4, sum1) ←
    check.side.Side.spread_run_loop ringCheckInst
      { start := 0#usize, «end» := len } self.s self.y self.room e first each
      «by» sum i lane m star.period weight run1 right
  let _ ← ringCheckInst.TurnedInst.zeroizeZeroizeInst.zeroize run1
  ok (len, { self with s := v, y := v1, room := t4 }, sum1)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::spread_stars]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.spread_stars_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (plan : program.Plan)
  (points1 : Slice base.Data) («by» : Slice Clause0_L) (count : Std.Usize)
  (first : Std.Usize) (each : Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (sum : Clause0_Sum)
  (e : Std.Usize) :
  Result (ControlFlow ((check.side.Side B Clause0_L Clause0_T Clause0_Sum
    Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) ×
    Clause0_Sum × Std.Usize) (check.side.Side B Clause0_L Clause0_T Clause0_Sum
    Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word))
  := do
  if e < count
  then
    let (i, self1, sum1) ←
      check.side.Side.spread_run ringCheckInst self (plan, points1) (e, first,
        each) «by» sum
    let e1 ← e + i
    ok (cont (self1, sum1, e1))
  else ok (done self)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::spread_stars]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.spread_stars_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (plan : program.Plan) (points1 : Slice base.Data) («by» : Slice Clause0_L)
  (count : Std.Usize) (first : Std.Usize) (sum : Clause0_Sum)
  (each : Std.Usize) (e : Std.Usize) :
  Result (check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  := do
  loop
    (fun (self1, sum1, e1) => check.side.Side.spread_stars_loop.body
      ringCheckInst plan points1 «by» count first each self1 sum1 e1)
    (self, sum, e)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::spread_stars]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.spread_stars
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (plan : program.Plan) (points1 : Slice base.Data) («by» : Slice Clause0_L) :
  Result (check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  := do
  let first := alloc.vec.Vec.len self.s
  let sum ← ringCheckInst.sum
  let i := Slice.len «by»
  let each ← core.num.Usize.div_ceil self.layout.stars i
  let i1 ← first + each
  let t ← ringCheckInst.NONE
  let v ←
    alloc.vec.Vec.resize ringCheckInst.TensorInst.coremarkerCopyInst.cloneInst
      self.s i1 t
  let i2 ← first + each
  let t1 ← ringCheckInst.NONE
  let v1 ←
    alloc.vec.Vec.resize ringCheckInst.TensorInst.coremarkerCopyInst.cloneInst
      self.y i2 t1
  check.side.Side.spread_stars_loop ringCheckInst { self with s := v, y := v1 }
    plan points1 «by» self.layout.stars first sum each 0#usize

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::spread_lane]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.spread_lane_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (right : Slice Clause0_L) (r : Std.Usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : Clause0_T) (y : Clause0_T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_T ×
    Clause0_T) ((check.side.Side B Clause0_L Clause0_T Clause0_Sum
    Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) ×
    Clause0_T × Clause0_T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, s, y))
  | some m =>
    let i ← m * self.layout.each
    let g ← i + r
    let i1 := alloc.vec.Vec.len self.rows.left
    if g < i1
    then
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_L)
          self.rows.weights g
      let t2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          Clause0_Group) self.rows.left g
      let a ← ringCheckInst.point t2 t
      let s1 ← ringCheckInst.add_outer s t1 a
      let t3 ← Slice.index_usize right m
      let t4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          Clause0_Group) self.rows.right g
      let a1 ← ringCheckInst.point t4 t
      let y1 ← ringCheckInst.add_outer y t3 a1
      ok (cont (iter1, s1, y1))
    else ok (cont (iter1, s, y))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::spread_lane]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.spread_lane_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (right : Slice Clause0_L) (r : Std.Usize) (t : Std.Usize) (s : Clause0_T)
  (y : Clause0_T) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_T ×
    Clause0_T)
  := do
  loop
    (fun (iter1, s1, y1) => check.side.Side.spread_lane_loop.body ringCheckInst
      self right r t iter1 s1 y1)
    (iter, s, y)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::spread_lane]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.spread_lane
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (right : Slice Clause0_L) (r : Std.Usize) (t : Std.Usize) :
  Result (check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  := do
  let s ← ringCheckInst.NONE
  let y ← ringCheckInst.NONE
  let i := Slice.len right
  let (self1, s1, y1) ←
    check.side.Side.spread_lane_loop ringCheckInst
      { start := 0#usize, «end» := i } self right r t s y
  let t1 ← ringCheckInst.shift s1 t
  let v ← alloc.vec.Vec.push self1.s t1
  let v1 ← alloc.vec.Vec.push self1.y y1
  ok { self1 with s := v, y := v1 }

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::spread_groups]: loop body 1:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.spread_groups_loop0_loop0.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (right : Slice Clause0_L) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word)) (check.side.Side B Clause0_L Clause0_T
    Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some t =>
    let self1 ← check.side.Side.spread_lane ringCheckInst self right r t
    ok (cont (iter1, self1))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::spread_groups]: loop 1:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.spread_groups_loop0_loop0
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (right : Slice Clause0_L) (r : Std.Usize) :
  Result (check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, self1) => check.side.Side.spread_groups_loop0_loop0.body
      ringCheckInst right r iter1 self1)
    (iter, self)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::spread_groups]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.spread_groups_loop0.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (right : Slice Clause0_L)
  (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word)) (check.side.Side B Clause0_L Clause0_T
    Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some r =>
    let self1 ←
      check.side.Side.spread_groups_loop0_loop0 ringCheckInst
        { start := 0#usize, «end» := self.layout.width } self right r
    ok (cont (iter1, self1))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::spread_groups]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.spread_groups_loop0
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (right : Slice Clause0_L) :
  Result (check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, self1) => check.side.Side.spread_groups_loop0.body
      ringCheckInst right iter1 self1)
    (iter, self)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::spread_groups]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.spread_groups
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (right : Slice Clause0_L) :
  Result (check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  := do
  let self1 ←
    check.side.Side.spread_groups_loop0 ringCheckInst
      { start := 0#usize, «end» := self.layout.each } self right
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      ringCheckInst.GroupedInst.zeroizeZeroizeInst self1.rows.left
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      ringCheckInst.GroupedInst.zeroizeZeroizeInst self1.rows.right
  ok
    {
      self1
        with
        rows :=
          {
            self1.rows
              with
              left := (alloc.vec.Vec.new Clause0_Group),
              right := (alloc.vec.Vec.new Clause0_Group),
              weights := (alloc.vec.Vec.new Clause0_L)
          }
    }

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::move_claim]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.move_claim_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (v : alloc.vec.Vec Clause0_L) (b : Std.Usize)
  (sums : base.Planes B Clause0_Clause0_Clause0_Word) (wide : Slice Clause0_L)
  (weight : Clause0_L) (iter : core.ops.range.Range Std.Usize)
  (claim : Clause0_L) (zero : Clause0_L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_L ×
    Clause0_L) (Clause0_L × Clause0_L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (claim, zero))
  | some i =>
    let s := alloc.vec.Vec.deref sums.data
    let r ← ringCheckInst.baseHeldInst.BaseInst.RING
    let i1 ← base.Ring.degree r
    let i2 ← i1 * i
    let sum ← ringCheckInst.read s i2
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_L) v i
    let t1 ← ringCheckInst.times weight sum
    let kept ← ringCheckInst.plus t t1
    let i3 ← i + 1#usize
    let t2 ← Slice.index_usize wide i3
    let t3 ← ringCheckInst.times t2 kept
    let claim1 ← ringCheckInst.plus claim t3
    let i4 ← i + 1#usize
    if i4 < b
    then
      let zero1 ← check.ring.minus ringCheckInst zero kept
      ok (cont (iter1, claim1, zero1))
    else ok (cont (iter1, claim1, zero))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::move_claim]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.move_claim_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Clause0_L) (b : Std.Usize)
  (sums : base.Planes B Clause0_Clause0_Clause0_Word) (wide : Slice Clause0_L)
  (weight : Clause0_L) (claim : Clause0_L) (zero : Clause0_L) :
  Result (Clause0_L × Clause0_L)
  := do
  loop
    (fun (iter1, claim1, zero1) => check.side.Side.move_claim_loop.body
      ringCheckInst v b sums wide weight iter1 claim1 zero1)
    (iter, claim, zero)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::move_claim]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.move_claim
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (b : Std.Usize)
  (sums : base.Planes B Clause0_Clause0_Clause0_Word) (wide : Slice Clause0_L)
  :
  Result (check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
      8#usize)) self.weights 0#usize
  let weight ← check.ring.embed ringCheckInst self.z a
  let claim ← ringCheckInst.ZERO
  let i ← 2#usize * b
  let i1 ← i - 2#usize
  let (claim1, zero) ←
    check.side.Side.move_claim_loop ringCheckInst
      { start := 0#usize, «end» := i1 } self.kept b sums wide weight claim
      self.claim
  let t ← Slice.index_usize wide 0#usize
  let t1 ← ringCheckInst.times t zero
  let t2 ← ringCheckInst.plus claim1 t1
  ok { self with claim := t2 }

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::weigh]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.weigh_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) («by» : Slice Clause0_L) (run1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Clause0_L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_L)) (alloc.vec.Vec Clause0_L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_L) v i
    let i1 ← i / run1
    let i2 := Slice.len «by»
    let i3 ← i1 % i2
    let t1 ← Slice.index_usize «by» i3
    let t2 ← ringCheckInst.times t t1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Clause0_L)
        v i
    let v1 := index_mut_back t2
    ok (cont (iter1, v1))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::weigh]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.weigh_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Clause0_L) («by» : Slice Clause0_L) (run1 : Std.Usize) :
  Result (alloc.vec.Vec Clause0_L)
  := do
  loop
    (fun (iter1, v1) => check.side.Side.weigh_loop.body ringCheckInst «by» run1
      iter1 v1)
    (iter, v)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::weigh]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.weigh
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (l : Std.Usize)
  («by» : Slice Clause0_L) :
  Result (check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  := do
  let inner ←
    if self.layout.stay = 2#usize
    then
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.layout.blocks 1#usize
    else ok 1#usize
  let run1 ←
    if l = 0#usize
    then inner * self.layout.each
    else ok self.layout.each
  let i := alloc.vec.Vec.len self.rows.weights
  let v ←
    check.side.Side.weigh_loop ringCheckInst { start := 0#usize, «end» := i }
      self.rows.weights «by» run1
  ok { self with rows := { self.rows with weights := v } }

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::take_level]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.take_level
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (plan : program.Plan) (points1 : Slice base.Data) (l : Std.Usize)
  (sums : base.Data) (g : Array Std.U8 64#usize) :
  Result (Bool × (check.side.Side B Clause0_L Clause0_T Clause0_Sum
    Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word))
  := do
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.layout.blocks l
  let sums1 ← base.seen ringCheckInst.baseHeldInst sums
  let s ← check.side.coins ringCheckInst (Rust.toStr "large-engine/coin") g
  let (coin, _) ← ringCheckInst.draw_one s
  let v ← check.ring.denominators ringCheckInst b
  let s1 := alloc.vec.Vec.deref v
  let «by» ← check.ring.basis ringCheckInst s1 coin
  let i ← 2#usize * b
  let i1 ← i - 1#usize
  let v1 ← check.ring.denominators ringCheckInst i1
  let s2 := alloc.vec.Vec.deref v1
  let wide ← check.ring.basis ringCheckInst s2 coin
  let s3 := alloc.vec.Vec.deref wide
  let self1 ← check.side.Side.move_claim ringCheckInst self b sums1 s3
  let s4 := alloc.vec.Vec.deref «by»
  let self2 ← check.side.Side.fold ringCheckInst self1 s4
  let self3 ←
    if l = 0#usize
    then
      do
      let s5 := alloc.vec.Vec.deref «by»
      let self4 ←
        check.side.Side.spread_stars ringCheckInst self2 plan points1 s5
      let v2 ←
        alloc.vec.CloneVec.clone
          ringCheckInst.SingleInst.coremarkerCopyInst.cloneInst «by»
      ok { self4 with first := v2 }
    else ok self2
  let self4 ←
    if l < self3.layout.stay
    then
      let s5 := alloc.vec.Vec.deref «by»
      check.side.Side.weigh ringCheckInst self3 l s5
    else ok self3
  let i2 ← l + 1#usize
  let self5 ←
    if i2 = self4.layout.stay
    then
      do
      let right ←
        if l = 1#usize
        then
          let s5 := alloc.vec.Vec.deref self4.first
          let s6 := alloc.vec.Vec.deref «by»
          check.side.pairs ringCheckInst s5 s6
        else ok «by»
      let s5 := alloc.vec.Vec.deref right
      check.side.Side.spread_groups ringCheckInst self4 s5
    else ok self4
  let b1 ← ringCheckInst.is_node coin
  ok (¬ b1, self5)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::test]: loop body 1:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.impl.test_loop0_loop0.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (group : Clause0_Group)
  (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (s : mldsa.keccak.Stream) (sums : Array Clause0_Sum 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × mldsa.keccak.Stream × (Array Clause0_Sum
    2#usize)) ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) ×
    mldsa.keccak.Stream × (Array Clause0_Sum 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, s, sums))
  | some side =>
    let (t, index_mut_back) ← Array.index_mut_usize sums side
    let (t1, s1) ← ringCheckInst.draw_one s
    let (t2, t3) ← ringCheckInst.add_group t t1 group self.room
    let a := index_mut_back t2
    ok (cont (iter1, { self with room := t3 }, s1, a))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::test]: loop 1:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.impl.test_loop0_loop0
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (s : mldsa.keccak.Stream) (sums : Array Clause0_Sum 2#usize)
  (group : Clause0_Group) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) ×
    mldsa.keccak.Stream × (Array Clause0_Sum 2#usize))
  := do
  loop
    (fun (iter1, self1, s1, sums1) =>
      check.side.Side.impl.test_loop0_loop0.body ringCheckInst group iter1
      self1 s1 sums1)
    (iter, self, s, sums)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::test]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.impl.test_loop0.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (x : base.Planes B Clause0_Clause0_Clause0_Word) (count : Std.Usize)
  (sides : Std.Usize) (low : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (s : mldsa.keccak.Stream) (sums : Array Clause0_Sum 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × mldsa.keccak.Stream × (Array Clause0_Sum
    2#usize)) ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) ×
    mldsa.keccak.Stream × (Array Clause0_Sum 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, s, sums))
  | some k =>
    let i ← low * k
    let i1 ← count - i
    let len ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize low i1
    let i2 ← low * k
    let group ← ringCheckInst.group x i2 len 0#usize 1#usize len
    let (self1, s1, sums1) ←
      check.side.Side.impl.test_loop0_loop0 ringCheckInst
        { start := 0#usize, «end» := sides } self s sums group
    let _ ← ringCheckInst.GroupedInst.zeroizeZeroizeInst.zeroize group
    ok (cont (iter1, self1, s1, sums1))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::test]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.impl.test_loop0
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (x : base.Planes B Clause0_Clause0_Clause0_Word) (count : Std.Usize)
  (sides : Std.Usize) (s : mldsa.keccak.Stream)
  (sums : Array Clause0_Sum 2#usize) (low : Std.Usize) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) ×
    mldsa.keccak.Stream × (Array Clause0_Sum 2#usize))
  := do
  loop
    (fun (iter1, self1, s1, sums1) => check.side.Side.impl.test_loop0.body
      ringCheckInst x count sides low iter1 self1 s1 sums1)
    (iter, self, s, sums)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::test]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.impl.test
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (x : base.Planes B Clause0_Clause0_Clause0_Word) (count : Std.Usize)
  (sides : Std.Usize) (s : mldsa.keccak.Stream)
  (sums : Array Clause0_Sum 2#usize) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) ×
    mldsa.keccak.Stream × (Array Clause0_Sum 2#usize))
  := do
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let i ← base.Ring.degree r
  let r1 ← ringCheckInst.baseHeldInst.BaseInst.RING
  let i1 ← base.Ring.planes r1
  let low ← i / i1
  let i2 ← core.num.Usize.div_ceil count low
  check.side.Side.impl.test_loop0 ringCheckInst
    { start := 0#usize, «end» := i2 } self x count sides s sums low

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::form]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.form_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (t : points.Terms)
  (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec (program.Code × Std.Usize)) (i : Std.Usize)
  (v3 : alloc.vec.Vec program.Test) (b : Bool) (b1 : Bool)
  (points1 : Slice base.Data) (blind : program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (s : mldsa.keccak.Stream) (sums : Array Clause0_Sum 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × mldsa.keccak.Stream × (Array Clause0_Sum
    2#usize)) ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Array
    Clause0_Sum 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sums))
  | some i1 =>
    let r ← ringCheckInst.baseHeldInst.BaseInst.RING
    let b2 ←
      check.rows.tested
        {
          terms := t,
          nodes := v,
          steps := v1,
          pools := v2,
          last := i,
          tests := v3,
          groups := b,
          values := b1
        } r blind i1
    if b2
    then
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) v i1
      let b3 ← program.Shape.single n.shape
      let (self1, twice) ←
        if b3
        then
          do
          let i2 ← rule.RAISED
          let b4 ← rule.off self.without i2
          ok (self, ¬ b4)
        else ok (self, false)
      let p ← check.rows.held ringCheckInst.baseHeldInst points1 i1
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) v i1
      let i2 ← lift (UScalar.cast_fromBool .Usize twice)
      let i3 ← 1#usize + i2
      let (self2, s1, sums1) ←
        check.side.Side.impl.test ringCheckInst self1 p n1.count i3 s sums
      ok (cont (iter1, self2, s1, sums1))
    else ok (cont (iter1, self, s, sums))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::form]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.form_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (t : points.Terms)
  (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec (program.Code × Std.Usize)) (i : Std.Usize)
  (v3 : alloc.vec.Vec program.Test) (b : Bool) (b1 : Bool)
  (points1 : Slice base.Data) (blind : program.Wire) (s : mldsa.keccak.Stream)
  (sums : Array Clause0_Sum 2#usize) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × (Array
    Clause0_Sum 2#usize))
  := do
  loop
    (fun (iter1, self1, s1, sums1) => check.side.Side.form_loop.body
      ringCheckInst t v v1 v2 i v3 b b1 points1 blind iter1 self1 s1 sums1)
    (iter, self, s, sums)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::form]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.form
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (plan : program.Plan) (points1 : Slice base.Data) (g : Array Std.U8 64#usize)
  :
  Result (base.Data × (check.side.Side B Clause0_L Clause0_T Clause0_Sum
    Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word))
  := do
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Test)
      plan.tests self.test
  let s ← check.side.coins ringCheckInst (Rust.toStr "large-engine/form") g
  let t1 ← ringCheckInst.sum
  let t2 ← ringCheckInst.sum
  let i := alloc.vec.Vec.len plan.nodes
  let (self1, sums) ←
    check.side.Side.form_loop ringCheckInst { start := 0#usize, «end» := i }
      self plan.terms plan.nodes plan.steps plan.pools plan.last plan.tests
      plan.groups plan.values points1 t.form s (Array.make 2#usize [ t1, t2 ])
  let power ←
    check.side.raised ringCheckInst.baseHeldInst.BaseInst plan.terms self1.me
  let (t3, index_mut_back) ← Array.index_mut_usize sums 1#usize
  let (t4, t5) ← ringCheckInst.take t3
  let all ← check.ring.scale ringCheckInst t4 power
  let sums1 := index_mut_back t5
  let (t6, _) ← Array.index_mut_usize sums1 0#usize
  let (t7, _) ← ringCheckInst.take t6
  let all1 ← ringCheckInst.add_to all t7
  let (t8, t9) ← check.ring.join ringCheckInst self1.z all1 self1.room
  let out ← check.ring.split ringCheckInst t8
  let p ← check.rows.held ringCheckInst.baseHeldInst points1 t.form
  let out1 ←
    base.Planes.add_scaled ringCheckInst.baseHeldInst.BaseInst out p 1#u64
  let d ← ringCheckInst.baseHeldInst.hold out1
  ok (d, { self1 with room := t9 })

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::open]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.open_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (out : base.Planes B Clause0_Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Clause0_Word)) (base.Planes B
    Clause0_Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (s, plane_mut_back) ←
      base.Planes.plane_mut ringCheckInst.baseHeldInst.BaseInst out c
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_T)
        self.y 0#usize
    let t1 ← ringCheckInst.lane t c
    let s1 ← ringCheckInst.write s 0#usize t1
    let out1 := plane_mut_back s1
    ok (cont (iter1, out1))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::open]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.open_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (out : base.Planes B Clause0_Clause0_Clause0_Word) :
  Result (base.Planes B Clause0_Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, out1) => check.side.Side.open_loop.body ringCheckInst self
      iter1 out1)
    (iter, out)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::open]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.open
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) :
  Result base.Data
  := do
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let i ← base.Ring.planes r
  let r1 ← ringCheckInst.baseHeldInst.BaseInst.RING
  let i1 ← base.Ring.degree r1
  let out ← base.Planes.new ringCheckInst.baseHeldInst.BaseInst i i1
  let out1 ←
    check.side.Side.open_loop ringCheckInst
      { start := 0#usize, «end» := out.planes } self out
  ringCheckInst.baseHeldInst.hold out1

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::opened]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.opened_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (read : check.rows.Read)
  (shown : Slice Clause0_T) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (sum : Clause0_Sum)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Sum) ((check.side.Side B Clause0_L
    Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum))
  | some s =>
    let s1 := alloc.vec.Vec.deref self.rows.values
    let i := Slice.len shown
    let t ← check.rows.functional ringCheckInst read s1 i s
    let «by» ← check.side.columns ringCheckInst t
    let s2 := alloc.vec.Vec.deref «by»
    let t1 ← Slice.index_usize shown s
    let (sum1, t2) ← check.side.add_dual ringCheckInst sum s2 t1 self.room
    ok (cont (iter1, { self with room := t2 }, sum1))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::opened]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.opened_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (read : check.rows.Read) (shown : Slice Clause0_T) (sum : Clause0_Sum) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Sum)
  := do
  loop
    (fun (iter1, self1, sum1) => check.side.Side.opened_loop.body ringCheckInst
      read shown iter1 self1 sum1)
    (iter, self, sum)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::opened]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.opened
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (read : check.rows.Read) (shown : Slice Clause0_T) :
  Result ((alloc.vec.Vec Clause0_T) × (check.side.Side B Clause0_L Clause0_T
    Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word))
  := do
  let sum ← ringCheckInst.sum
  let i ←
    match read with
    | check.rows.Read.Out => ok (Slice.len shown)
    | check.rows.Read.Lane _ => ok 1#usize
    | check.rows.Read.Seat _ _ => ok (Slice.len shown)
    | check.rows.Read.First _ => ok (Slice.len shown)
    | check.rows.Read.Off _ => ok (Slice.len shown)
    | check.rows.Read.Unit => ok (Slice.len shown)
  let (self1, sum1) ←
    check.side.Side.opened_loop ringCheckInst { start := 0#usize, «end» := i }
      self read shown sum
  let (t, _) ← ringCheckInst.take sum1
  let v ← check.side.columns ringCheckInst t
  ok (v, self1)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::part]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.part
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (i : Std.Usize)
  (x0 : base.Planes B Clause0_Clause0_Clause0_Word) :
  Result (check.rows.Read × Clause0_L × Clause0_T)
  := do
  let i1 := alloc.vec.Vec.len self.linear
  if i < i1
  then
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.rows.Read) self.rows.reads i
    let (_, _, t) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Clause0_T ×
        Std.Usize × Clause0_L)) self.extra 0#usize
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_T)
        self.linear i
    ok (r, t, t1)
  else
    let i2 := alloc.vec.Vec.len self.linear
    if i > i2
    then
      let t ← ringCheckInst.node 1#usize
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_T)
          self.s 0#usize
      ok (check.rows.Read.Out, t, t1)
    else
      let i3 ← rule.X0
      let b ← rule.off self.without i3
      if b
      then
        let (_, _, t) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Clause0_T
            × Std.Usize × Clause0_L)) self.extra 1#usize
        let t1 ← ringCheckInst.NONE
        ok (check.rows.Read.Unit, t, t1)
      else
        let (_, _, t) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Clause0_T
            × Std.Usize × Clause0_L)) self.extra 1#usize
        let r ← ringCheckInst.baseHeldInst.BaseInst.RING
        let i4 ← base.Ring.degree r
        let t1 ← check.side.whole ringCheckInst x0 0#usize i4
        ok (check.rows.Read.Unit, t, t1)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::add_part]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.add_part
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (i : Std.Usize)
  (x0 : base.Planes B Clause0_Clause0_Clause0_Word) (shown : Slice Clause0_T)
  (sum : Clause0_Sum) (part : Clause0_Sum) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Sum ×
    Clause0_Sum)
  := do
  let (read, «by», x) ← check.side.Side.part ringCheckInst self i x0
  let (part1, t) ← ringCheckInst.add_scaled_by part «by» x self.room
  let (x1, part2) ← ringCheckInst.take part1
  let (columns, self1) ←
    check.side.Side.opened ringCheckInst { self with room := t } read shown
  let s := alloc.vec.Vec.deref columns
  let (sum1, t1) ← check.side.add_dual ringCheckInst sum s x1 self1.room
  let _ ← ringCheckInst.TensorInst.zeroizeZeroizeInst.zeroize x1
  ok ({ self1 with room := t1 }, sum1, part2)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::blind]: loop body 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.blind_loop0.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (v : alloc.vec.Vec (Array Std.U64 8#usize))
  (slots : base.Planes B Clause0_Clause0_Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (shown : alloc.vec.Vec Clause0_T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_T)) (alloc.vec.Vec Clause0_T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shown)
  | some s =>
    let t ← check.side.slot ringCheckInst slots s
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) v s
    let t1 ← check.ring.scale ringCheckInst t a
    let shown1 ← alloc.vec.Vec.push shown t1
    ok (cont (iter1, shown1))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::blind]: loop 0:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.blind_loop0
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 8#usize))
  (slots : base.Planes B Clause0_Clause0_Clause0_Word)
  (shown : alloc.vec.Vec Clause0_T) :
  Result (alloc.vec.Vec Clause0_T)
  := do
  loop
    (fun (iter1, shown1) => check.side.Side.blind_loop0.body ringCheckInst v
      slots iter1 shown1)
    (iter, shown)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::blind]: loop body 1:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.side.Side.blind_loop1.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (x0 : base.Planes B Clause0_Clause0_Clause0_Word)
  (shown : alloc.vec.Vec Clause0_T) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (sum : Clause0_Sum)
  (part : Clause0_Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.side.Side B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Sum × Clause0_Sum)
    ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Sum ×
    Clause0_Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum, part))
  | some i =>
    let s := alloc.vec.Vec.deref shown
    let (self1, sum1, part1) ←
      check.side.Side.add_part ringCheckInst self i x0 s sum part
    ok (cont (iter1, self1, sum1, part1))

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::blind]: loop 1:
    Source: 'large-engine/src/check/side.rs' -/
@[rust_loop]
def _root_.large_engine.check.side.Side.blind_loop1
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (x0 : base.Planes B Clause0_Clause0_Clause0_Word)
  (shown : alloc.vec.Vec Clause0_T) (sum : Clause0_Sum) (part : Clause0_Sum) :
  Result ((check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Sum ×
    Clause0_Sum)
  := do
  loop
    (fun (iter1, self1, sum1, part1) => check.side.Side.blind_loop1.body
      ringCheckInst x0 shown iter1 self1 sum1 part1)
    (iter, self, sum, part)

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::blind]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.blind
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (plan : program.Plan) (points1 : Slice base.Data) (slots : base.Data) :
  Result (base.Data × (check.side.Side B Clause0_L Clause0_T Clause0_Sum
    Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word))
  := do
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let w ← base.Ring.planes r
  let r1 ← ringCheckInst.baseHeldInst.BaseInst.RING
  let n ← base.Ring.degree r1
  let wires ← check.side.Side.wires ringCheckInst self plan
  let slots1 ← base.seen ringCheckInst.baseHeldInst slots
  let x0 ← check.rows.held ringCheckInst.baseHeldInst points1 wires.x0
  let i := alloc.vec.Vec.len self.weights
  let shown ←
    check.side.Side.blind_loop0 ringCheckInst { start := 0#usize, «end» := i }
      self.weights slots1 (alloc.vec.Vec.new Clause0_T)
  let sum ← ringCheckInst.sum
  let part ← ringCheckInst.sum
  let i1 := alloc.vec.Vec.len self.linear
  let i2 ← i1 + 2#usize
  let (self1, sum1, part1) ←
    check.side.Side.blind_loop1 ringCheckInst { start := 0#usize, «end» := i2 }
      self x0 shown sum part
  let p ← check.rows.held ringCheckInst.baseHeldInst points1 wires.beta
  let beta ← check.side.whole ringCheckInst p 0#usize n
  let i3 ← rule.BLIND
  let b ← rule.off self1.without i3
  let beta1 ←
    if b
    then
      do
      let t ← ringCheckInst.node 1#usize
      check.rows.first_lane ringCheckInst t
    else ok beta
  let (t, _) ← ringCheckInst.take sum1
  let (part2, t1) ← ringCheckInst.add_lanewise part1 t beta1 self1.room
  let (t2, t3) ← check.ring.join ringCheckInst self1.z beta1 t1
  let claim ← ringCheckInst.times t2 self1.claim
  let p1 ← check.rows.held ringCheckInst.baseHeldInst points1 wires.last
  let i4 ← n / w
  let t4 ← check.side.whole ringCheckInst p1 0#usize i4
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
      8#usize)) self1.weights 0#usize
  let mask ← check.ring.scale ringCheckInst t4 a
  let (t5, t6) ← check.ring.join ringCheckInst self1.z mask t3
  let rest ← ringCheckInst.plus claim t5
  let out ← base.Planes.new ringCheckInst.baseHeldInst.BaseInst 1#usize n
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out.data)
  let (t7, _) ← ringCheckInst.total part2
  let t8 ← check.ring.minus ringCheckInst t7 rest
  let s1 ← ringCheckInst.write s 0#usize t8
  let _ ← ringCheckInst.TensorInst.zeroizeZeroizeInst.zeroize beta1
  let v := deref_mut_back s1
  let d ← ringCheckInst.baseHeldInst.hold { out with data := v }
  ok (d, { self1 with room := t6 })

/-- [large_engine::check::side::{large_engine::check::side::Side<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::passes]:
    Source: 'large-engine/src/check/side.rs' -/
def _root_.large_engine.check.side.Side.passes
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.side.Side B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (value : base.Data)
  (e : base.Data) :
  Result Bool
  := do
  let o ← ringCheckInst.baseHeldInst.view value
  let o1 ← ringCheckInst.baseHeldInst.view e
  match o with
  | none => ok false
  | some value1 =>
    match o1 with
    | none => ok false
    | some e1 =>
      let t ← check.side.whole ringCheckInst value1 0#usize value1.count
      let t1 ← ringCheckInst.room
      let (mask, _) ← check.ring.join ringCheckInst self.z t t1
      let s := alloc.vec.Vec.deref e1.data
      let t2 ← ringCheckInst.read s 0#usize
      let t3 ← ringCheckInst.plus mask t2
      check.ring.vanishes ringCheckInst t3

end large_engine
