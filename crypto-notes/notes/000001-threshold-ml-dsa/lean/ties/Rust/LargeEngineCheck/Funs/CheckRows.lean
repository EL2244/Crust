-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineCheck.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::check::rows::{impl core::clone::Clone for large_engine::check::rows::Read}::clone]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Read.Insts.CoreCloneClone.clone
  (self : check.rows.Read) : Result check.rows.Read := do
  ok self

/-- Trait implementation: [large_engine::check::rows::{impl core::clone::Clone for large_engine::check::rows::Read}]
    Source: 'large-engine/src/check/rows.rs' -/
@[reducible]
def _root_.large_engine.check.rows.Read.Insts.CoreCloneClone : core.clone.Clone check.rows.Read
  := {
  clone := check.rows.Read.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::check::rows::{impl core::marker::Copy for large_engine::check::rows::Read}]
    Source: 'large-engine/src/check/rows.rs' -/
@[reducible]
def _root_.large_engine.check.rows.Read.Insts.CoreMarkerCopy : core.marker.Copy check.rows.Read
  := {
  cloneInst := check.rows.Read.Insts.CoreCloneClone
}

/-- Trait implementation: [large_engine::check::rows::{impl core::marker::StructuralPartialEq for large_engine::check::rows::Read}]
    Source: 'large-engine/src/check/rows.rs' -/
@[reducible]
def _root_.large_engine.check.rows.Read.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq check.rows.Read := {
}

/-- [large_engine::check::rows::{impl core::cmp::PartialEq<large_engine::check::rows::Read> for large_engine::check::rows::Read}::eq]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Read.Insts.CoreCmpPartialEqRead.eq
  (self : check.rows.Read) (other : check.rows.Read) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | check.rows.Read.Out => ok true
    | check.rows.Read.Lane __self_0 =>
      match other with
      | check.rows.Read.Out => ok true
      | check.rows.Read.Lane __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | check.rows.Read.Seat _ _ => ok true
      | check.rows.Read.First _ => ok true
      | check.rows.Read.Off _ => ok true
      | check.rows.Read.Unit => ok true
    | check.rows.Read.Seat __self_0 __self_1 =>
      match other with
      | check.rows.Read.Out => ok true
      | check.rows.Read.Lane _ => ok true
      | check.rows.Read.Seat __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then
          core.option.Option.Insts.CoreCmpPartialEqOption.eq
            core.cmp.PartialEqUsize __self_1 __arg1_1
        else ok false
      | check.rows.Read.First _ => ok true
      | check.rows.Read.Off _ => ok true
      | check.rows.Read.Unit => ok true
    | check.rows.Read.First __self_0 =>
      match other with
      | check.rows.Read.Out => ok true
      | check.rows.Read.Lane _ => ok true
      | check.rows.Read.Seat _ _ => ok true
      | check.rows.Read.First __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | check.rows.Read.Off _ => ok true
      | check.rows.Read.Unit => ok true
    | check.rows.Read.Off __self_0 =>
      match other with
      | check.rows.Read.Out => ok true
      | check.rows.Read.Lane _ => ok true
      | check.rows.Read.Seat _ _ => ok true
      | check.rows.Read.First _ => ok true
      | check.rows.Read.Off __arg1_0 =>
        program.Shape.Insts.CoreCmpPartialEqShape.eq __self_0 __arg1_0
      | check.rows.Read.Unit => ok true
    | check.rows.Read.Unit => ok true
  else ok false

/-- Trait implementation: [large_engine::check::rows::{impl core::cmp::PartialEq<large_engine::check::rows::Read> for large_engine::check::rows::Read}]
    Source: 'large-engine/src/check/rows.rs' -/
@[reducible]
impl_def check.rows.Read.Insts.CoreCmpPartialEqRead : core.cmp.PartialEq
  check.rows.Read check.rows.Read := {
  eq := check.rows.Read.Insts.CoreCmpPartialEqRead.eq
  ne := core.cmp.PartialEq.ne.trait_default
    check.rows.Read.Insts.CoreCmpPartialEqRead
}

/-- [large_engine::check::rows::{impl core::cmp::Eq for large_engine::check::rows::Read}::assert_fields_are_eq]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Read.Insts.CoreCmpEq.assert_fields_are_eq
  (self : check.rows.Read) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::check::rows::{impl core::cmp::Eq for large_engine::check::rows::Read}]
    Source: 'large-engine/src/check/rows.rs' -/
@[reducible]
def _root_.large_engine.check.rows.Read.Insts.CoreCmpEq : core.cmp.Eq check.rows.Read := {
  partialEqInst := check.rows.Read.Insts.CoreCmpPartialEqRead
  assert_fields_are_eq := check.rows.Read.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::check::rows::{impl core::ops::drop::Drop for large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::drop]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Rows.Insts.CoreOpsDropDrop.drop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) :
  Result (check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      ringCheckInst.GroupedInst.zeroizeZeroizeInst self.left
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      ringCheckInst.GroupedInst.zeroizeZeroizeInst self.right
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      ringCheckInst.SummedInst.zeroizeZeroizeInst self.sums
  ok { self with left := v, right := v1, sums := v2 }

/-- Trait implementation: [large_engine::check::rows::{impl core::ops::drop::Drop for large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}]
    Source: 'large-engine/src/check/rows.rs' -/
@[reducible]
def _root_.large_engine.check.rows.Rows.Insts.CoreOpsDropDrop {B : Type} {Clause0_L : Type}
  {Clause0_T : Type} {Clause0_Sum : Type} {Clause0_Group : Type} {Clause0_Turns
  : Type} {Clause0_Room : Type} {Clause0_Clause0_Clause0_Word : Type}
  (ringCheckInst : check.ring.Check B Clause0_L Clause0_T Clause0_Sum
  Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) :
  core.ops.drop.Drop (check.rows.Rows B Clause0_L Clause0_T Clause0_Sum
  Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) := {
  drop := check.rows.Rows.Insts.CoreOpsDropDrop.drop ringCheckInst
}

/-- [large_engine::check::rows::held]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.held
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (points1 : Slice base.Data) (w : program.Wire) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  let d ← Slice.index_usize points1 w
  let o ← baseHeldInst.view d
  core.option.Option.expect o (Rust.toStr "points in the ring of the plan")

/-- [large_engine::check::rows::sliced]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.sliced (op : program.Op) : Result Bool := do
  match op with
  | program.Op.Drawn _ => ok true
  | program.Op.Given => ok false
  | program.Op.Chosen _ => ok true
  | program.Op.Kept _ => ok true
  | program.Op.Root _ => ok true
  | program.Op.Iota _ => ok true
  | program.Op.Sum _ _ => ok false
  | program.Op.Parity _ => ok false
  | program.Op.Cast _ => ok false
  | program.Op.Part _ _ => ok false
  | program.Op.Join _ => ok false
  | program.Op.Pick _ _ => ok false

/-- [large_engine::check::rows::tested]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.tested
  (plan : program.Plan) (ring : base.Ring) (blind : program.Wire)
  (i : Std.Usize) :
  Result Bool
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      plan.nodes i
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq n.ring ring
  if b
  then
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes i
    let b1 ← check.rows.sliced n1.op
    if b1
    then ok (i != blind)
    else ok false
  else ok false

/-- [large_engine::check::rows::trace]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.trace
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u64
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let a ← points.traces baseBaseInst
  let i1 ← i + 8#usize
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)) a
      { start := i, «end» := i1 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
  ok (to_slice_mut_back s2)

/-- [large_engine::check::rows::outer]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.outer
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (a : Clause0_L) (point : Array Std.U64 8#usize)
  :
  Result Clause0_T
  := do
  let out ← ringCheckInst.NONE
  ringCheckInst.add_outer out a point

/-- [large_engine::check::rows::first_lane]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.first_lane
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (a : Clause0_L) :
  Result Clause0_T
  := do
  let out ← ringCheckInst.NONE
  ringCheckInst.set_lane out 0#usize a

/-- [large_engine::check::rows::coordinates]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.coordinates_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (values : Slice Clause0_L) (s : Std.Usize)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Clause0_T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_T) Clause0_T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← w * s
    let i1 ← i + c
    let t ← Slice.index_usize values i1
    let out1 ← ringCheckInst.set_lane out c t
    ok (cont (iter1, out1))

/-- [large_engine::check::rows::coordinates]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.coordinates_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (values : Slice Clause0_L) (s : Std.Usize) (w : Std.Usize) (out : Clause0_T)
  :
  Result Clause0_T
  := do
  loop
    (fun (iter1, out1) => check.rows.coordinates_loop.body ringCheckInst values
      s w iter1 out1)
    (iter, out)

/-- [large_engine::check::rows::coordinates]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.coordinates
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (values : Slice Clause0_L) (s : Std.Usize)
  (first : Std.Usize) :
  Result Clause0_T
  := do
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let w ← base.Ring.planes r
  let out ← ringCheckInst.NONE
  check.rows.coordinates_loop ringCheckInst { start := first, «end» := w }
    values s w out

/-- [large_engine::check::rows::all_values]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.all_values_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (values : Slice Clause0_L) (s : Std.Usize)
  (lanes : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Clause0_T)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_T) Clause0_T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← lanes * s
    let i1 ← i + b
    let t ← Slice.index_usize values i1
    let a ← points.lane_out ringCheckInst.baseHeldInst.BaseInst b
    let out1 ← ringCheckInst.add_outer out t a
    ok (cont (iter1, out1))

/-- [large_engine::check::rows::all_values]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.all_values_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (values : Slice Clause0_L) (s : Std.Usize) (lanes : Std.Usize)
  (out : Clause0_T) :
  Result Clause0_T
  := do
  loop
    (fun (iter1, out1) => check.rows.all_values_loop.body ringCheckInst values
      s lanes iter1 out1)
    (iter, out)

/-- [large_engine::check::rows::all_values]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.all_values
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (values : Slice Clause0_L) (s : Std.Usize) :
  Result Clause0_T
  := do
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let lanes ← base.Ring.lanes r
  let out ← ringCheckInst.NONE
  check.rows.all_values_loop ringCheckInst { start := 0#usize, «end» := lanes }
    values s lanes out

/-- [large_engine::check::rows::level]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.level_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (values : Slice Clause0_L) (w : Std.Usize)
  (sign : Std.U64) (iter : core.ops.range.Range Std.Usize) (out : Clause0_T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_T) Clause0_T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let row := Array.repeat 8#usize 0#u64
    let i1 ← i % w
    let row1 ← Array.update row i1 sign
    let t ← Slice.index_usize values i
    let out1 ← ringCheckInst.add_outer out t row1
    ok (cont (iter1, out1))

/-- [large_engine::check::rows::level]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.level_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (values : Slice Clause0_L) (w : Std.Usize) (out : Clause0_T) (sign : Std.U64)
  :
  Result Clause0_T
  := do
  loop
    (fun (iter1, out1) => check.rows.level_loop.body ringCheckInst values w
      sign iter1 out1)
    (iter, out)

/-- [large_engine::check::rows::level]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.level
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (values : Slice Clause0_L) (slots : Std.Usize)
  (s : Std.Usize) :
  Result Clause0_T
  := do
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let w ← base.Ring.planes r
  let out ← ringCheckInst.NONE
  let («from», «to», sign) ←
    if s = 0#usize
    then
      do
      let i ← w * slots
      let i1 ← ringCheckInst.baseHeldInst.BaseInst.neg 1#u64
      ok (w, i, i1)
    else
      do
      let i ← w * s
      let i1 ← s + 1#usize
      let i2 ← w * i1
      ok (i, i2, 1#u64)
  check.rows.level_loop ringCheckInst { start := «from», «end» := «to» } values
    w out sign

/-- [large_engine::check::rows::less_out]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.less_out_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (a : Std.U64) (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (row : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some c =>
    let i ← Array.index_usize row c
    let a1 ← points.lane_out baseBaseInst b
    let i1 ← Array.index_usize a1 c
    let i2 ← baseBaseInst.mul a i1
    let i3 ← baseBaseInst.neg i2
    let i4 ← baseBaseInst.add i i3
    let a2 ← Array.update row c i4
    ok (cont (iter1, a2))

/-- [large_engine::check::rows::less_out]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.less_out_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (row : Array Std.U64 8#usize)
  (a : Std.U64) (b : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, row1) => check.rows.less_out_loop.body baseBaseInst a b iter1
      row1)
    (iter, row)

/-- [large_engine::check::rows::less_out]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.less_out
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (row : Array Std.U64 8#usize) (a : Std.U64) (b : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let r ← baseBaseInst.RING
  let i ← base.Ring.planes r
  check.rows.less_out_loop baseBaseInst { start := 0#usize, «end» := i } row a
    b

/-- [large_engine::check::rows::off_lanes]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.off_lanes_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (row : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some b =>
    let a ← points.lane_in baseBaseInst b
    let i ← Array.index_usize a k
    let row1 ← check.rows.less_out baseBaseInst row i b
    ok (cont (iter1, row1))

/-- [large_engine::check::rows::off_lanes]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.off_lanes_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (row : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, row1) => check.rows.off_lanes_loop.body baseBaseInst k iter1
      row1)
    (iter, row)

/-- [large_engine::check::rows::off_lanes]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.off_lanes
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (k : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let i ← 1#usize <<< k
  let row ← points.digits i
  let r ← baseBaseInst.RING
  let i1 ← base.Ring.lanes r
  check.rows.off_lanes_loop baseBaseInst { start := 0#usize, «end» := i1 } k
    row

/-- [large_engine::check::rows::lane_rows]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.lane_rows_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (values : Slice Clause0_L) (s : Std.Usize)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Clause0_T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_T) Clause0_T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← w * s
    let i1 ← i + k
    let t ← Slice.index_usize values i1
    let a ← check.rows.off_lanes ringCheckInst.baseHeldInst.BaseInst k
    let out1 ← ringCheckInst.add_outer out t a
    ok (cont (iter1, out1))

/-- [large_engine::check::rows::lane_rows]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.lane_rows_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (values : Slice Clause0_L) (s : Std.Usize) (w : Std.Usize) (out : Clause0_T)
  :
  Result Clause0_T
  := do
  loop
    (fun (iter1, out1) => check.rows.lane_rows_loop.body ringCheckInst values s
      w iter1 out1)
    (iter, out)

/-- [large_engine::check::rows::lane_rows]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.lane_rows
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (values : Slice Clause0_L) (s : Std.Usize) :
  Result Clause0_T
  := do
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let w ← base.Ring.planes r
  let out ← ringCheckInst.NONE
  check.rows.lane_rows_loop ringCheckInst { start := 0#usize, «end» := w }
    values s w out

/-- [large_engine::check::rows::equal]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.equal_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (values : Slice Clause0_L) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Clause0_T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_T) Clause0_T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some other =>
    let i ← w * other
    let t ← Slice.index_usize values i
    let i1 ← ringCheckInst.baseHeldInst.BaseInst.neg 1#u64
    let a ← points.constant i1
    let out1 ← ringCheckInst.add_outer out t a
    ok (cont (iter1, out1))

/-- [large_engine::check::rows::equal]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.equal_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (values : Slice Clause0_L) (w : Std.Usize) (out : Clause0_T) :
  Result Clause0_T
  := do
  loop
    (fun (iter1, out1) => check.rows.equal_loop.body ringCheckInst values w
      iter1 out1)
    (iter, out)

/-- [large_engine::check::rows::equal]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.equal
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (values : Slice Clause0_L) (slots : Std.Usize)
  :
  Result Clause0_T
  := do
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let w ← base.Ring.planes r
  let out ← check.rows.coordinates ringCheckInst values 0#usize 1#usize
  check.rows.equal_loop ringCheckInst { start := 1#usize, «end» := slots }
    values w out

/-- [large_engine::check::rows::domain]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.domain
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (shape : program.Shape)
  (values : Slice Clause0_L) (slots : Std.Usize) (s : Std.Usize) :
  Result Clause0_T
  := do
  match shape with
  | program.Shape.Lanes => check.rows.lane_rows ringCheckInst values s
  | program.Shape.Whole => ringCheckInst.NONE
  | program.Shape.Equal =>
    if s = 0#usize
    then check.rows.equal ringCheckInst values slots
    else check.rows.coordinates ringCheckInst values s 0#usize
  | program.Shape.Plain =>
    check.rows.coordinates ringCheckInst values s 1#usize
  | program.Shape.Level => check.rows.level ringCheckInst values slots s
  | program.Shape.Low k =>
    if s >= k
    then
      let t ← Slice.index_usize values s
      check.rows.first_lane ringCheckInst t
    else ringCheckInst.NONE
  | program.Shape.OneLanes =>
    if s = 0#usize
    then check.rows.lane_rows ringCheckInst values s
    else ringCheckInst.NONE
  | program.Shape.OneWhole => ringCheckInst.NONE
  | program.Shape.OnePlain =>
    if s = 0#usize
    then check.rows.coordinates ringCheckInst values s 1#usize
    else ringCheckInst.NONE
  | program.Shape.OneTrace =>
    if s = 0#usize
    then
      let t ← Slice.index_usize values 0#usize
      let a ← check.rows.trace ringCheckInst.baseHeldInst.BaseInst 0#usize
      check.rows.outer ringCheckInst t a
    else ringCheckInst.NONE

/-- [large_engine::check::rows::functional]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.functional
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (read : check.rows.Read)
  (values : Slice Clause0_L) (slots : Std.Usize) (s : Std.Usize) :
  Result Clause0_T
  := do
  match read with
  | check.rows.Read.Out => check.rows.all_values ringCheckInst values s
  | check.rows.Read.Lane b =>
    if s = 0#usize
    then
      let t ← ringCheckInst.node 1#usize
      let a ← points.lane_out ringCheckInst.baseHeldInst.BaseInst b
      check.rows.outer ringCheckInst t a
    else ringCheckInst.NONE
  | check.rows.Read.Seat b o =>
    match o with
    | none =>
      let i ← 4#usize * s
      let i1 ← i + b
      let t ← Slice.index_usize values i1
      let a ← points.lane_out ringCheckInst.baseHeldInst.BaseInst 0#usize
      check.rows.outer ringCheckInst t a
    | some i =>
      let i1 ← 4#usize * s
      let i2 ← i1 + b
      let t ← Slice.index_usize values i2
      let a ← check.rows.trace ringCheckInst.baseHeldInst.BaseInst i
      check.rows.outer ringCheckInst t a
  | check.rows.Read.First i =>
    if s = 0#usize
    then
      let t ← ringCheckInst.node 1#usize
      let a ← check.rows.trace ringCheckInst.baseHeldInst.BaseInst i
      check.rows.outer ringCheckInst t a
    else ringCheckInst.NONE
  | check.rows.Read.Off shape =>
    check.rows.domain ringCheckInst shape values slots s
  | check.rows.Read.Unit =>
    let t ← ringCheckInst.node 1#usize
    let a ← check.rows.trace ringCheckInst.baseHeldInst.BaseInst 0#usize
    check.rows.outer ringCheckInst t a

/-- [large_engine::check::rows::add_low]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.add_low_loop.body
  {A : Type} {Clause0_Word : Type} (baseBaseInst : base.Base A Clause0_Word)
  (x : Slice Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← baseBaseInst.get x i
    let to1 ← base.Bit.Insts.Large_engineBaseBaseU64.put «to» i i1
    ok (cont (iter1, to1))

/-- [large_engine::check::rows::add_low]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.add_low_loop
  {A : Type} {Clause0_Word : Type} (baseBaseInst : base.Base A Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64)
  (x : Slice Clause0_Word) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => check.rows.add_low_loop.body baseBaseInst x iter1 to1)
    (iter, «to»)

/-- [large_engine::check::rows::add_low]:
    Source: 'large-engine/src/check/rows.rs' -/
@[reducible]
def _root_.large_engine.check.rows.add_low
  {A : Type} {Clause0_Word : Type} (baseBaseInst : base.Base A Clause0_Word)
  («to» : Slice Std.U64) (x : Slice Clause0_Word) (count : Std.Usize) :
  Result (Slice Std.U64)
  := do
  check.rows.add_low_loop baseBaseInst { start := 0#usize, «end» := count }
    «to» x

/-- [large_engine::check::rows::low]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.low_loop.body
  {A : Type} {Clause0_Word : Type} (baseBaseInst : base.Base A Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (out : base.Planes base.Bit Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes base.Bit
    Std.U64)) (base.Planes base.Bit Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (s, plane_mut_back) ←
      base.Planes.plane_mut base.Bit.Insts.Large_engineBaseBaseU64 out c
    let s1 ←
      base.Planes.plane baseBaseInst { planes := i, count := i1, data := v } c
    let s2 ← check.rows.add_low baseBaseInst s s1 i1
    let out1 := plane_mut_back s2
    ok (cont (iter1, out1))

/-- [large_engine::check::rows::low]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.low_loop
  {A : Type} {Clause0_Word : Type} (baseBaseInst : base.Base A Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) (out : base.Planes base.Bit Std.U64) :
  Result (base.Planes base.Bit Std.U64)
  := do
  loop
    (fun (iter1, out1) => check.rows.low_loop.body baseBaseInst i i1 v iter1
      out1)
    (iter, out)

/-- [large_engine::check::rows::low]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.low
  {A : Type} {Clause0_Word : Type} (baseBaseInst : base.Base A Clause0_Word)
  (x : base.Planes A Clause0_Word) :
  Result (base.Planes base.Bit Std.U64)
  := do
  let out ←
    base.Planes.new base.Bit.Insts.Large_engineBaseBaseU64 8#usize x.count
  check.rows.low_loop baseBaseInst { start := 0#usize, «end» := 8#usize }
    x.planes x.count x.data out

/-- [large_engine::check::rows::parity]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.parity
  (x : base.Data) : Result (base.Planes base.Bit Std.U64) := do
  match x with
  | base.Data.None =>
    base.Planes.new base.Bit.Insts.Large_engineBaseBaseU64 8#usize 0#usize
  | base.Data.Bit _ =>
    base.Planes.new base.Bit.Insts.Large_engineBaseBaseU64 8#usize 0#usize
  | base.Data.Small x1 =>
    check.rows.low base.Small.Insts.Large_engineBaseBaseU32 x1
  | base.Data.Wide x1 =>
    check.rows.low base.Wide.Insts.Large_engineBaseBaseU64 x1
  | base.Data.Q _ =>
    base.Planes.new base.Bit.Insts.Large_engineBaseBaseU64 8#usize 0#usize
  | base.Data.Huge _ =>
    base.Planes.new base.Bit.Insts.Large_engineBaseBaseU64 8#usize 0#usize

/-- [large_engine::check::rows::combine]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.combine_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (constant : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst out 0#usize
    let s1 ← baseBaseInst.put s i constant
    let out1 := plane_mut_back s1
    ok (cont (iter1, out1))

/-- [large_engine::check::rows::combine]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.combine_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (constant : Std.U64)
  (out : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, out1) => check.rows.combine_loop.body baseBaseInst constant
      iter1 out1)
    (iter, out)

/-- [large_engine::check::rows::combine]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.combine
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (p : (Std.U64 × (base.Planes B Clause0_Word)))
  (p1 : (Std.U64 × (base.Planes B Clause0_Word))) (constant : Std.U64) :
  Result (base.Planes B Clause0_Word)
  := do
  let (a, x) := p
  let (b, y) := p1
  let out ← base.Planes.new baseBaseInst x.planes x.count
  let out1 ← base.Planes.add_scaled baseBaseInst out x a
  let out2 ← base.Planes.add_scaled baseBaseInst out1 y b
  check.rows.combine_loop baseBaseInst { start := 0#usize, «end» := x.count }
    constant out2

/-- [large_engine::check::rows::kept]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.kept
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) («to» : program.To)
  (x : base.Planes B Clause0_Clause0_Clause0_Word)
  (t : (Std.Usize × Std.Usize × Std.Usize)) («from» : Std.Usize)
  (len : Std.Usize) :
  Result (Std.Usize × Clause0_Group)
  := do
  let (count, v, b) := t
  match «to» with
  | program.To.Rows =>
    let i ← v * count
    let i1 ← i + «from»
    let i2 ← i1 / 4#usize
    let i3 ← len / 4#usize
    let t1 ← ringCheckInst.group x i2 i3 b 4#usize len
    ok (b, t1)
  | program.To.Plain =>
    let i ← v * count
    let i1 ← i + «from»
    let t1 ← ringCheckInst.group x i1 len 0#usize 1#usize len
    ok (0#usize, t1)
  | program.To.Slots =>
    let i ← v % 4#usize
    let i1 ← v / 4#usize
    let i2 ← i1 * count
    let i3 ← i2 + «from»
    let t1 ← ringCheckInst.group x i3 len 0#usize 1#usize len
    ok (i, t1)
  | program.To.Equal =>
    let i ← v * count
    let i1 ← i + «from»
    let t1 ← ringCheckInst.group x i1 len 0#usize 1#usize len
    ok (0#usize, t1)
  | program.To.Same _ =>
    let t1 ← ringCheckInst.group x «from» len 0#usize 1#usize len
    ok (0#usize, t1)
  | program.To.Load =>
    let i ← v * count
    let i1 ← i + «from»
    let t1 ← ringCheckInst.group x i1 len 0#usize 1#usize len
    ok (0#usize, t1)
  | program.To.Packed =>
    let i ← v * count
    let i1 ← i + «from»
    let t1 ← ringCheckInst.group x i1 len 0#usize 1#usize len
    ok (0#usize, t1)
  | program.To.Coordinates _ =>
    let i ← v * count
    let i1 ← i + «from»
    let t1 ← ringCheckInst.group x i1 len 0#usize 1#usize len
    ok (0#usize, t1)
  | program.To.Level =>
    let i ← v * count
    let i1 ← i + «from»
    let t1 ← ringCheckInst.group x i1 len 0#usize 1#usize len
    ok (0#usize, t1)

/-- [large_engine::check::rows::seat]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.seat
  («to» : program.To) (first : Bool) (b : Std.Usize) (i : Std.Usize) :
  Result check.rows.Read
  := do
  if first
  then ok (check.rows.Read.First i)
  else
    let b1 ← program.To.wide «to»
    let o ← core.bool.Bool.then_some b1 i
    ok (check.rows.Read.Seat b o)

/-- [large_engine::check::rows::place_of]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.place_of_loop.body
  (reads : Slice check.rows.Read) (read : check.rows.Read) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len reads
  if «at» < i
  then
    let r ← Slice.index_usize reads «at»
    let b ←
      core.cmp.PartialEq.ne.trait_default
        check.rows.Read.Insts.CoreCmpPartialEqRead r read
    if b
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else ok (done «at»)
  else ok (done «at»)

/-- [large_engine::check::rows::place_of]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.place_of_loop
  (reads : Slice check.rows.Read) (read : check.rows.Read) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => check.rows.place_of_loop.body reads read at1)
    «at»

/-- [large_engine::check::rows::place_of]:
    Source: 'large-engine/src/check/rows.rs' -/
@[reducible]
def _root_.large_engine.check.rows.place_of
  (reads : Slice check.rows.Read) (read : check.rows.Read) :
  Result Std.Usize
  := do
  check.rows.place_of_loop reads read 0#usize

/-- [large_engine::check::rows::sizes]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.sizes
  (step : program.Step) (ring : base.Ring) : Result (Std.Usize × Bool) := do
  let chunk ←
    match step.form.star with
    | none => base.Ring.degree ring
    | some star => ok star.period
  match step.kind with
  | program.Kind.Gate _ => ok (chunk, false)
  | program.Kind.Lift _ _ _ _ _ _ => ok (chunk, false)
  | program.Kind.Values «to» _ =>
    let b ← program.To.wide «to»
    if b
    then ok (chunk, true)
    else ok (chunk, false)

/-- [large_engine::check::rows::loaded]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.loaded
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (step : program.Step) (points1 : Slice base.Data) :
  Result (Option (base.Planes B Clause0_Clause0_Word))
  := do
  match step.kind with
  | program.Kind.Gate _ => ok none
  | program.Kind.Lift _ _ _ _ _ _ => ok none
  | program.Kind.Values t _ =>
    match step.form.linear with
    | none => ok none
    | some w =>
      match t with
      | program.To.Rows => ok none
      | program.To.Plain => ok none
      | program.To.Slots => ok none
      | program.To.Equal => ok none
      | program.To.Same _ => ok none
      | program.To.Load =>
        let p ← check.rows.held baseHeldInst points1 w
        ok (some p)
      | program.To.Packed => ok none
      | program.To.Coordinates _ => ok none
      | program.To.Level =>
        let p ← check.rows.held baseHeldInst points1 w
        ok (some p)

/-- [large_engine::check::rows::bound]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.bound
  (node : program.Node) (ring : base.Ring) : Result Bool := do
  let (s, free) ←
    match node.shape with
    | program.Shape.Lanes =>
      do
      let free1 ← base.Ring.Insts.CoreCmpPartialEqRing.eq ring base.Ring.Q
      ok (program.Shape.Lanes, free1)
    | program.Shape.Whole => ok (program.Shape.Whole, true)
    | program.Shape.Equal => ok (program.Shape.Equal, false)
    | program.Shape.Plain => ok (program.Shape.Plain, false)
    | program.Shape.Level => ok (program.Shape.Level, false)
    | program.Shape.Low _ => ok (node.shape, false)
    | program.Shape.OneLanes =>
      do
      let free1 ← base.Ring.Insts.CoreCmpPartialEqRing.eq ring base.Ring.Q
      ok (program.Shape.OneLanes, free1)
    | program.Shape.OneWhole => ok (program.Shape.OneWhole, true)
    | program.Shape.OnePlain =>
      do
      let free1 ← base.Ring.Insts.CoreCmpPartialEqRing.eq ring base.Ring.Q
      ok (program.Shape.OnePlain, free1)
    | program.Shape.OneTrace => ok (program.Shape.OneTrace, false)
  let b ← program.Shape.Insts.CoreCmpPartialEqShape.eq s program.Shape.Level
  let kept : Bool ←
    if b
    then
      match node.op with
      | program.Op.Drawn _ => ok false
      | program.Op.Given => ok false
      | program.Op.Chosen _ => ok false
      | program.Op.Kept _ => ok false
      | program.Op.Root _ => ok false
      | program.Op.Iota _ => ok false
      | program.Op.Sum _ _ => ok false
      | program.Op.Parity _ => ok false
      | program.Op.Cast _ => ok true
      | program.Op.Part _ _ => ok false
      | program.Op.Join _ => ok false
      | program.Op.Pick _ _ => ok false
    else check.rows.sliced node.op
  let b1 ← base.Ring.Insts.CoreCmpPartialEqRing.eq node.ring ring
  if b1
  then if kept
       then ok (¬ free)
       else ok false
  else ok false

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::sum]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Rows.sum
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (read : check.rows.Read) :
  Result (Std.Usize × (check.rows.Rows B Clause0_L Clause0_T Clause0_Sum
    Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word))
  := do
  let s := alloc.vec.Vec.deref self.reads
  let «at» ← check.rows.place_of s read
  let i := alloc.vec.Vec.len self.reads
  if «at» = i
  then
    let v ← alloc.vec.Vec.push self.reads read
    let t ← ringCheckInst.sum
    let v1 ← alloc.vec.Vec.push self.sums t
    ok («at», { self with reads := v, sums := v1 })
  else ok («at», self)

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::family]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.Rows.family_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (out : alloc.vec.Vec Clause0_L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.rows.Rows B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × (alloc.vec.Vec Clause0_L)) ((alloc.vec.Vec
    Clause0_L) × (check.rows.Rows B Clause0_L Clause0_T Clause0_Sum
    Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some _ =>
    let (t, s) ← ringCheckInst.draw_one self.coins
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, { self with coins := s }, out1))

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::family]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.Rows.family_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (out : alloc.vec.Vec Clause0_L) :
  Result ((alloc.vec.Vec Clause0_L) × (check.rows.Rows B Clause0_L Clause0_T
    Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word))
  := do
  loop
    (fun (iter1, self1, out1) => check.rows.Rows.family_loop.body ringCheckInst
      iter1 self1 out1)
    (iter, self, out)

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::family]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Rows.family
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (count : Std.Usize)
  (chunk : Std.Usize) :
  Result ((alloc.vec.Vec Clause0_L) × (check.rows.Rows B Clause0_L Clause0_T
    Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word))
  := do
  let i ← core.num.Usize.div_ceil count chunk
  let out := alloc.vec.Vec.with_capacity Clause0_L i
  let i1 ← core.num.Usize.div_ceil count chunk
  check.rows.Rows.family_loop ringCheckInst { start := 0#usize, «end» := i1 }
    self out

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::linear]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.Rows.linear_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (x : base.Planes B Clause0_Clause0_Clause0_Word) (family : Slice Clause0_L)
  («at» : Std.Usize) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (room : Clause0_Room) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.rows.Rows B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Room) ((check.rows.Rows B Clause0_L
    Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Room))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, room))
  | some g =>
    let i ← n * g
    let i1 ← x.count - i
    let len ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize n i1
    let i2 ← n * g
    let group ← ringCheckInst.group x i2 len 0#usize 1#usize len
    let (t, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        Clause0_Sum) self.sums «at»
    let t1 ← Slice.index_usize family g
    let (t2, room1) ← ringCheckInst.add_group t t1 group room
    let _ ← ringCheckInst.GroupedInst.zeroizeZeroizeInst.zeroize group
    let v := index_mut_back t2
    ok (cont (iter1, { self with sums := v }, room1))

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::linear]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.Rows.linear_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (x : base.Planes B Clause0_Clause0_Clause0_Word) (family : Slice Clause0_L)
  (room : Clause0_Room) («at» : Std.Usize) (n : Std.Usize) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  loop
    (fun (iter1, self1, room1) => check.rows.Rows.linear_loop.body
      ringCheckInst x family «at» n iter1 self1 room1)
    (iter, self, room)

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::linear]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Rows.linear
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (read : check.rows.Read) (x : base.Planes B Clause0_Clause0_Clause0_Word)
  (family : Slice Clause0_L) (room : Clause0_Room) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  let («at», self1) ← check.rows.Rows.sum ringCheckInst self read
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let n ← base.Ring.degree r
  let i := Slice.len family
  check.rows.Rows.linear_loop ringCheckInst { start := 0#usize, «end» := i }
    self1 x family room «at» n

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::product]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.Rows.product_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (x : base.Planes B Clause0_Clause0_Clause0_Word)
  (y : base.Planes B Clause0_Clause0_Clause0_Word) (family : Slice Clause0_L)
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.rows.Rows B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word)) (check.rows.Rows B Clause0_L Clause0_T
    Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some g =>
    let i ← n * g
    let i1 ← x.count - i
    let len ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize n i1
    let i2 ← n * g
    let t ← ringCheckInst.group x i2 len 0#usize 1#usize self.width
    let v ← alloc.vec.Vec.push self.left t
    let i3 ← n * g
    let t1 ← ringCheckInst.group y i3 len 0#usize 1#usize self.width
    let v1 ← alloc.vec.Vec.push self.right t1
    let t2 ← Slice.index_usize family g
    let v2 ← alloc.vec.Vec.push self.weights t2
    ok (cont (iter1, { self with left := v, right := v1, weights := v2 }))

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::product]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.Rows.product_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (x : base.Planes B Clause0_Clause0_Clause0_Word)
  (y : base.Planes B Clause0_Clause0_Clause0_Word) (family : Slice Clause0_L)
  (n : Std.Usize) :
  Result (check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, self1) => check.rows.Rows.product_loop.body ringCheckInst x y
      family n iter1 self1)
    (iter, self)

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::product]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Rows.product
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (x : base.Planes B Clause0_Clause0_Clause0_Word)
  (y : base.Planes B Clause0_Clause0_Clause0_Word) (family : Slice Clause0_L) :
  Result (check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  := do
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let n ← base.Ring.degree r
  let i := Slice.len family
  check.rows.Rows.product_loop ringCheckInst { start := 0#usize, «end» := i }
    self x y family n

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::form]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.Rows.form_loop0.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (points1 : Slice base.Data)
  (family : Slice Clause0_L) (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.rows.Rows B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word)) (check.rows.Rows B Clause0_L Clause0_T
    Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v i
    let p ← check.rows.held ringCheckInst.baseHeldInst points1 w
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v i
    let p1 ← check.rows.held ringCheckInst.baseHeldInst points1 w1
    let self1 ← check.rows.Rows.product ringCheckInst self p p1 family
    ok (cont (iter1, self1))

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::form]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.Rows.form_loop0
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (points1 : Slice base.Data)
  (family : Slice Clause0_L) :
  Result (check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, self1) => check.rows.Rows.form_loop0.body ringCheckInst v
      points1 family iter1 self1)
    (iter, self)

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::form]: loop body 1:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.Rows.form_loop1.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (family : Slice Clause0_L)
  (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (o : Option program.Star) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.rows.Rows B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × (Option program.Star)) (check.rows.Rows B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done self)
  | some g =>
    match o with
    | none => ok (cont (iter1, self, none))
    | some star =>
      let t ← Slice.index_usize family g
      let v ← alloc.vec.Vec.push self.sets (star, g, t)
      ok (cont (iter1, { self with sets := v }, o))

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::form]: loop 1:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.Rows.form_loop1
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (o : Option program.Star) (family : Slice Clause0_L) :
  Result (check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, self1, o1) => check.rows.Rows.form_loop1.body family iter1
      self1 o1)
    (iter, self, o)

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::form]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Rows.form
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (form : program.Form) (points1 : Slice base.Data) (family : Slice Clause0_L)
  (room : Clause0_Room) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  let i := alloc.vec.Vec.len form.products
  let self1 ←
    check.rows.Rows.form_loop0 ringCheckInst { start := 0#usize, «end» := i }
      self form.products points1 family
  let (self2, room1) ←
    match form.linear with
    | none => ok (self1, room)
    | some w =>
      do
      let p ← check.rows.held ringCheckInst.baseHeldInst points1 w
      check.rows.Rows.linear ringCheckInst self1 check.rows.Read.Out p family
        room
  let i1 := Slice.len family
  let self3 ←
    check.rows.Rows.form_loop1 { start := 0#usize, «end» := i1 } self2
      form.star family
  ok (self3, room1)

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::add]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Rows.add
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (read : check.rows.Read) (a : Clause0_L) (group : Clause0_Group)
  (room : Clause0_Room) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  let («at», self1) ← check.rows.Rows.sum ringCheckInst self read
  let (t, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Clause0_Sum)
      self1.sums «at»
  let (t1, room1) ← ringCheckInst.add_group t a group room
  let _ ← ringCheckInst.GroupedInst.zeroizeZeroizeInst.zeroize group
  let v := index_mut_back t1
  ok ({ self1 with sums := v }, room1)

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::value]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.Rows.value_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) («to» : program.To) (count : Std.Usize)
  (v : Std.Usize) («from» : Std.Usize) (len : Std.Usize)
  (x : base.Planes B Clause0_Clause0_Clause0_Word) (weight : Clause0_L)
  (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (room : Clause0_Room) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.rows.Rows B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Room) ((check.rows.Rows B Clause0_L
    Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Room))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, room))
  | some b =>
    let (lane, group) ←
      check.rows.kept ringCheckInst «to» x (count, v, b) «from» len
    let (self1, room1) ←
      check.rows.Rows.add ringCheckInst self (check.rows.Read.Lane lane) weight
        group room
    ok (cont (iter1, self1, room1))

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::value]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.Rows.value_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) («to» : program.To)
  (count : Std.Usize) (v : Std.Usize) («from» : Std.Usize) (len : Std.Usize)
  (room : Clause0_Room) (x : base.Planes B Clause0_Clause0_Clause0_Word)
  (weight : Clause0_L) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  loop
    (fun (iter1, self1, room1) => check.rows.Rows.value_loop.body ringCheckInst
      «to» count v «from» len x weight iter1 self1 room1)
    (iter, self, room)

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::value]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Rows.value
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (t : (program.To × Std.Usize × Std.Usize))
  (p : ((base.Planes B Clause0_Clause0_Clause0_Word) × (Option (base.Planes B
  Clause0_Clause0_Clause0_Word)))) (p1 : (Std.Usize × Std.Usize))
  («by» : Clause0_L) (room : Clause0_Room) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  let (x, loaded) := p
  let («to», count, v) := t
  let («from», len) := p1
  let weight ← ringCheckInst.ZERO
  let t1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_L)
      self.values v
  let t2 ← ringCheckInst.times «by» t1
  let i ← ringCheckInst.baseHeldInst.BaseInst.neg 1#u64
  let weight1 ← ringCheckInst.add_value weight t2 i
  let b ← program.To.Insts.CoreCmpPartialEqTo.eq «to» program.To.Rows
  let i1 ← if b
           then ok 4#usize
           else ok 1#usize
  let (self1, room1) ←
    check.rows.Rows.value_loop ringCheckInst { start := 0#usize, «end» := i1 }
      self «to» count v «from» len room x weight1
  match loaded with
  | none => ok (self1, room1)
  | some y =>
    let t3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_L)
        self1.values v
    let weight2 ← ringCheckInst.times «by» t3
    let t4 ← ringCheckInst.group y «from» len 0#usize 1#usize len
    check.rows.Rows.add ringCheckInst self1 (check.rows.Read.Lane v) weight2 t4
      room1

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::values]: loop body 1:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.Rows.impl.values_loop0_loop0.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (i : Std.Usize) («to» : program.To)
  (family : Slice Clause0_L) (x : base.Planes B Clause0_Clause0_Clause0_Word)
  (loaded : Option (base.Planes B Clause0_Clause0_Clause0_Word))
  (g : Std.Usize) («from» : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (room : Clause0_Room) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.rows.Rows B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Room) ((check.rows.Rows B Clause0_L
    Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Room))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, room))
  | some v =>
    let t ← Slice.index_usize family g
    let (self1, room1) ←
      check.rows.Rows.value ringCheckInst self («to», i, v) (x, loaded)
        («from», len) t room
    ok (cont (iter1, self1, room1))

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::values]: loop 1:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.Rows.impl.values_loop0_loop0
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (i : Std.Usize)
  («to» : program.To) (family : Slice Clause0_L) (room : Clause0_Room)
  (x : base.Planes B Clause0_Clause0_Clause0_Word)
  (loaded : Option (base.Planes B Clause0_Clause0_Clause0_Word))
  (g : Std.Usize) («from» : Std.Usize) (len : Std.Usize) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  loop
    (fun (iter1, self1, room1) => check.rows.Rows.impl.values_loop0_loop0.body
      ringCheckInst i «to» family x loaded g «from» len iter1 self1 room1)
    (iter, self, room)

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::values]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.Rows.impl.values_loop0.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (step : program.Step) («to» : program.To)
  (family : Slice Clause0_L) (chunk : Std.Usize)
  (x : base.Planes B Clause0_Clause0_Clause0_Word)
  (loaded : Option (base.Planes B Clause0_Clause0_Clause0_Word))
  (values : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (room : Clause0_Room) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.rows.Rows B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Room) ((check.rows.Rows B Clause0_L
    Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Room))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, room))
  | some g =>
    let «from» ← chunk * g
    let i ← chunk * g
    let i1 ← step.count - i
    let len ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize chunk i1
    let (self1, room1) ←
      check.rows.Rows.impl.values_loop0_loop0 ringCheckInst
        { start := 0#usize, «end» := values } self step.count «to» family room
        x loaded g «from» len
    ok (cont (iter1, self1, room1))

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::values]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.Rows.impl.values_loop0
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (step : program.Step) («to» : program.To) (family : Slice Clause0_L)
  (chunk : Std.Usize) (room : Clause0_Room)
  (x : base.Planes B Clause0_Clause0_Clause0_Word)
  (loaded : Option (base.Planes B Clause0_Clause0_Clause0_Word))
  (values : Std.Usize) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  loop
    (fun (iter1, self1, room1) => check.rows.Rows.impl.values_loop0.body
      ringCheckInst step «to» family chunk x loaded values iter1 self1 room1)
    (iter, self, room)

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::values]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Rows.impl.values
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (step : program.Step) («to» : program.To)
  (p : ((base.Planes B Clause0_Clause0_Clause0_Word) × (Option (base.Planes B
  Clause0_Clause0_Clause0_Word)))) (family : Slice Clause0_L)
  (chunk : Std.Usize) (room : Clause0_Room) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  let (x, loaded) := p
  let b ← program.To.Insts.CoreCmpPartialEqTo.eq «to» program.To.Load
  let (self1, slots) ←
    if b
    then ok (self, 1#usize)
    else
      do
      let i := alloc.vec.Vec.len self.values
      let r ← ringCheckInst.baseHeldInst.BaseInst.RING
      let i1 ← base.Ring.planes r
      let slots1 ← i / i1
      ok (self, slots1)
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let i ← base.Ring.lanes r
  let values ← slots * i
  let i1 := Slice.len family
  check.rows.Rows.impl.values_loop0 ringCheckInst
    { start := 0#usize, «end» := i1 } self1 step «to» family chunk room x
    loaded values

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::seat]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.Rows.seat_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) («to» : program.To) (count : Std.Usize)
  (per : Std.Usize) («from» : Std.Usize) (len : Std.Usize)
  (x : base.Planes B Clause0_Clause0_Clause0_Word) (minus : Clause0_L)
  (first : Bool) (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (room : Clause0_Room) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.rows.Rows B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Room) ((check.rows.Rows B Clause0_L
    Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Room))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, room))
  | some k =>
    let b ← k / per
    let i ← k % per
    let i1 ← b * count
    let i2 ← i1 + «from»
    let i3 ← i2 / per
    let i4 ← len / per
    let group ← ringCheckInst.group x i3 i4 i per len
    let r ← check.rows.seat «to» first b i
    let (self1, room1) ←
      check.rows.Rows.add ringCheckInst self r minus group room
    ok (cont (iter1, self1, room1))

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::seat]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.Rows.seat_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) («to» : program.To)
  (count : Std.Usize) (per : Std.Usize) («from» : Std.Usize) (len : Std.Usize)
  (room : Clause0_Room) (x : base.Planes B Clause0_Clause0_Clause0_Word)
  (minus : Clause0_L) (first : Bool) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  loop
    (fun (iter1, self1, room1) => check.rows.Rows.seat_loop.body ringCheckInst
      «to» count per «from» len x minus first iter1 self1 room1)
    (iter, self, room)

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::seat]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Rows.seat
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (t : (program.To × Std.Usize × Std.Usize))
  (p : ((base.Planes B Clause0_Clause0_Clause0_Word) × (Option (base.Planes B
  Clause0_Clause0_Clause0_Word)))) (p1 : (Std.Usize × Std.Usize))
  («by» : Clause0_L) (room : Clause0_Room) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  let (x, loaded) := p
  let («to», count, per) := t
  let («from», len) := p1
  let first := core.option.Option.is_some loaded
  let minus ← ringCheckInst.ZERO
  let i ← ringCheckInst.baseHeldInst.BaseInst.neg 1#u64
  let minus1 ← ringCheckInst.add_value minus «by» i
  let i1 ← if first
           then ok per
           else 4#usize * per
  let (self1, room1) ←
    check.rows.Rows.seat_loop ringCheckInst { start := 0#usize, «end» := i1 }
      self «to» count per «from» len room x minus1 first
  match loaded with
  | none => ok (self1, room1)
  | some y =>
    let t1 ← ringCheckInst.group y «from» len 0#usize 1#usize len
    check.rows.Rows.add ringCheckInst self1 (check.rows.Read.Lane 0#usize) «by»
      t1 room1

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::seated]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.Rows.seated_loop.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (count : Std.Usize) (chunk : Std.Usize)
  (family : Slice Clause0_L) («to» : program.To)
  (x : base.Planes B Clause0_Clause0_Clause0_Word)
  (loaded : Option (base.Planes B Clause0_Clause0_Clause0_Word))
  (per : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (room : Clause0_Room) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.rows.Rows B
    Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Room) ((check.rows.Rows B Clause0_L
    Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Room))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, room))
  | some g =>
    let i ← chunk * g
    let i1 ← chunk * g
    let i2 ← count - i1
    let i3 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize chunk i2
    let t ← Slice.index_usize family g
    let (self1, room1) ←
      check.rows.Rows.seat ringCheckInst self («to», count, per) (x, loaded)
        (i, i3) t room
    ok (cont (iter1, self1, room1))

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::seated]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.Rows.seated_loop
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) (count : Std.Usize)
  (chunk : Std.Usize) (family : Slice Clause0_L) (room : Clause0_Room)
  («to» : program.To) (x : base.Planes B Clause0_Clause0_Clause0_Word)
  (loaded : Option (base.Planes B Clause0_Clause0_Clause0_Word))
  (per : Std.Usize) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  loop
    (fun (iter1, self1, room1) => check.rows.Rows.seated_loop.body
      ringCheckInst count chunk family «to» x loaded per iter1 self1 room1)
    (iter, self, room)

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::seated]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Rows.seated
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (t : (program.To × Std.Usize × Std.Usize))
  (p : ((base.Planes B Clause0_Clause0_Clause0_Word) × (Option (base.Planes B
  Clause0_Clause0_Clause0_Word)))) (family : Slice Clause0_L)
  (room : Clause0_Room) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  let (x, loaded) := p
  let («to», count, chunk) := t
  let per ←
    match «to» with
    | program.To.Rows =>
      do
      let b ← program.To.wide program.To.Rows
      let i ← lift (UScalar.cast_fromBool .Usize b)
      Array.index_usize (Array.make 2#usize [ 1#usize, 8#usize ]) i
    | program.To.Plain =>
      do
      let b ← program.To.wide program.To.Plain
      let i ← lift (UScalar.cast_fromBool .Usize b)
      Array.index_usize (Array.make 2#usize [ 1#usize, 8#usize ]) i
    | program.To.Slots =>
      do
      let b ← program.To.wide program.To.Slots
      let i ← lift (UScalar.cast_fromBool .Usize b)
      Array.index_usize (Array.make 2#usize [ 1#usize, 8#usize ]) i
    | program.To.Equal =>
      do
      let b ← program.To.wide program.To.Equal
      let i ← lift (UScalar.cast_fromBool .Usize b)
      Array.index_usize (Array.make 2#usize [ 1#usize, 8#usize ]) i
    | program.To.Same _ =>
      do
      let b ← program.To.wide «to»
      let i ← lift (UScalar.cast_fromBool .Usize b)
      Array.index_usize (Array.make 2#usize [ 1#usize, 8#usize ]) i
    | program.To.Load =>
      do
      let b ← program.To.wide program.To.Load
      let i ← lift (UScalar.cast_fromBool .Usize b)
      Array.index_usize (Array.make 2#usize [ 1#usize, 8#usize ]) i
    | program.To.Packed =>
      do
      let b ← program.To.wide program.To.Packed
      let i ← lift (UScalar.cast_fromBool .Usize b)
      Array.index_usize (Array.make 2#usize [ 1#usize, 8#usize ]) i
    | program.To.Coordinates per1 => ok per1
    | program.To.Level =>
      do
      let b ← program.To.wide program.To.Level
      let i ← lift (UScalar.cast_fromBool .Usize b)
      Array.index_usize (Array.make 2#usize [ 1#usize, 8#usize ]) i
  let i := Slice.len family
  check.rows.Rows.seated_loop ringCheckInst { start := 0#usize, «end» := i }
    self count chunk family room «to» x loaded per

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::roots]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Rows.roots
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (step : program.Step) (t : (Std.Usize × program.Wire × program.Wire))
  (points1 : Slice base.Data) (without : Std.U64) (room : Clause0_Room) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  let (m, rho, iota) := t
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let n ← base.Ring.degree r
  let r1 ← ringCheckInst.baseHeldInst.BaseInst.RING
  let i ← base.Ring.bits r1
  let i1 ← i - m
  let power ← 1#u64 <<< i1
  let root ← check.rows.held ringCheckInst.baseHeldInst points1 step.out
  let rho1 ← check.rows.held ringCheckInst.baseHeldInst points1 rho
  let iota1 ← check.rows.held ringCheckInst.baseHeldInst points1 iota
  let i2 ← rule.ROOT_ROW
  let b ← rule.off without i2
  let i3 ← lift (UScalar.cast_fromBool .U64 (¬ b))
  let i4 ← power * i3
  let i5 ← rule.IOTA_ROW
  let b1 ← rule.off without i5
  let i6 ← lift (UScalar.cast_fromBool .U64 (¬ b1))
  let i7 ← power * i6
  let (family, self1) ← check.rows.Rows.family ringCheckInst self step.count n
  let i8 ← Array.index_usize (Array.make 2#usize [ i4, i7 ]) 0#usize
  let i9 ← Array.index_usize (Array.make 2#usize [ i4, i7 ]) 0#usize
  let i10 ← ringCheckInst.baseHeldInst.BaseInst.neg i9
  let p ←
    check.rows.combine ringCheckInst.baseHeldInst.BaseInst (i8, root) (i10,
      rho1) 0#u64
  let p1 ←
    check.rows.combine ringCheckInst.baseHeldInst.BaseInst (1#u64, root)
      (1#u64, rho1) 1#u64
  let s := alloc.vec.Vec.deref family
  let self2 ← check.rows.Rows.product ringCheckInst self1 p p1 s
  let (family1, self3) ←
    check.rows.Rows.family ringCheckInst self2 step.count n
  let i11 ← Array.index_usize (Array.make 2#usize [ i4, i7 ]) 1#usize
  let p2 ←
    check.rows.combine ringCheckInst.baseHeldInst.BaseInst (i11, iota1) (0#u64,
      iota1) 0#u64
  let p3 ←
    check.rows.combine ringCheckInst.baseHeldInst.BaseInst (2#u64, root)
      (0#u64, root) 1#u64
  let s1 := alloc.vec.Vec.deref family1
  let self4 ← check.rows.Rows.product ringCheckInst self3 p2 p3 s1
  let i12 ← Array.index_usize (Array.make 2#usize [ i4, i7 ]) 1#usize
  let p4 ←
    check.rows.combine ringCheckInst.baseHeldInst.BaseInst (0#u64, root)
      (0#u64, root) i12
  let s2 := alloc.vec.Vec.deref family1
  check.rows.Rows.linear ringCheckInst self4 check.rows.Read.Out p4 s2 room

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::lifted]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Rows.lifted
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (step : program.Step) (p : (program.Wire × Bool)) (points1 : Slice base.Data)
  (without : Std.U64) (room : Clause0_Room) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  let (rho, formed) := p
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let i ← base.Ring.degree r
  let (family, self1) ← check.rows.Rows.family ringCheckInst self step.count i
  let i1 := step.out
  let d ← Slice.index_usize points1 i1
  let bit ← check.rows.parity d
  let bit1 ←
    if formed
    then
      do
      let d1 ← Slice.index_usize points1 rho
      let p1 ← check.rows.parity d1
      base.Planes.add_scaled base.Bit.Insts.Large_engineBaseBaseU64 bit p1
        1#u64
    else ok bit
  let i2 ← rule.KEPT_ROWS
  let b ← rule.off without i2
  let family1 ←
    if b
    then
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut family)
      let t ← ringCheckInst.ZERO
      let s1 ←
        core.slice.Slice.fill
          ringCheckInst.SingleInst.coremarkerCopyInst.cloneInst s t
      ok (deref_mut_back s1)
    else ok family
  let s := alloc.vec.Vec.deref family1
  let (self2, room1) ←
    check.rows.Rows.form ringCheckInst self1 step.form points1 s room
  let p1 ← base.seen ringCheckInst.baseHeldInst (base.Data.Bit bit1)
  let s1 := alloc.vec.Vec.deref family1
  check.rows.Rows.linear ringCheckInst self2 check.rows.Read.Out p1 s1 room1

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::kept]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Rows.kept
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (step : program.Step) (points1 : Slice base.Data) (without : Std.U64)
  (room : Clause0_Room) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let (chunk, wide) ← check.rows.sizes step r
  let (family, self1) ←
    check.rows.Rows.family ringCheckInst self step.count chunk
  let i := step.out
  let i1 ← lift (UScalar.cast_fromBool .Usize wide)
  let i2 ← i + i1
  let new ← check.rows.held ringCheckInst.baseHeldInst points1 i2
  let i3 ← rule.KEPT_ROWS
  let b ← rule.off without i3
  let family1 ←
    if b
    then
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut family)
      let t ← ringCheckInst.ZERO
      let s1 ←
        core.slice.Slice.fill
          ringCheckInst.SingleInst.coremarkerCopyInst.cloneInst s t
      ok (deref_mut_back s1)
    else ok family
  let loaded ← check.rows.loaded ringCheckInst.baseHeldInst step points1
  let b1 := core.option.Option.is_none loaded
  let (self2, room1) ←
    if b1
    then
      let s := alloc.vec.Vec.deref family1
      check.rows.Rows.form ringCheckInst self1 step.form points1 s room
    else ok (self1, room)
  match step.kind with
  | program.Kind.Gate _ =>
    let i4 ← ringCheckInst.baseHeldInst.BaseInst.neg 1#u64
    let p ←
      check.rows.combine ringCheckInst.baseHeldInst.BaseInst (i4, new) (0#u64,
        new) 0#u64
    let s := alloc.vec.Vec.deref family1
    check.rows.Rows.linear ringCheckInst self2 check.rows.Read.Out p s room1
  | program.Kind.Lift _ _ _ _ _ _ =>
    let i4 ← ringCheckInst.baseHeldInst.BaseInst.neg 1#u64
    let p ←
      check.rows.combine ringCheckInst.baseHeldInst.BaseInst (i4, new) (0#u64,
        new) 0#u64
    let s := alloc.vec.Vec.deref family1
    check.rows.Rows.linear ringCheckInst self2 check.rows.Read.Out p s room1
  | program.Kind.Values «to» _ =>
    let b2 ← program.To.Insts.CoreCmpPartialEqTo.eq «to» program.To.Packed
    if b2
    then
      let s := alloc.vec.Vec.deref family1
      check.rows.Rows.seated ringCheckInst self2 («to», step.count, chunk)
        (new, loaded) s room1
    else
      if wide
      then
        let s := alloc.vec.Vec.deref family1
        check.rows.Rows.seated ringCheckInst self2 («to», step.count, chunk)
          (new, loaded) s room1
      else
        let s := alloc.vec.Vec.deref family1
        check.rows.Rows.impl.values ringCheckInst self2 step «to» (new, loaded)
          s chunk room1

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::place]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Rows.place
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word)
  (self : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)
  (step : program.Step) (points1 : Slice base.Data) (without : Std.U64)
  (room : Clause0_Room) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  match step.kind with
  | program.Kind.Gate _ =>
    let r ← ringCheckInst.baseHeldInst.BaseInst.RING
    let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq r step.ring
    if b
    then check.rows.Rows.kept ringCheckInst self step points1 without room
    else ok (self, room)
  | program.Kind.Lift m rho formed _ _ iota =>
    let r ← ringCheckInst.baseHeldInst.BaseInst.RING
    let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq r step.ring
    let (self1, room1) ←
      if b
      then
        check.rows.Rows.roots ringCheckInst self step (m, rho, iota) points1
          without room
      else ok (self, room)
    let r1 ← ringCheckInst.baseHeldInst.BaseInst.RING
    let b1 ← base.Ring.Insts.CoreCmpPartialEqRing.eq r1 base.Ring.Bit
    if b1
    then
      check.rows.Rows.lifted ringCheckInst self1 step (rho, formed) points1
        without room1
    else ok (self1, room1)
  | program.Kind.Values _ _ =>
    let r ← ringCheckInst.baseHeldInst.BaseInst.RING
    let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq r step.ring
    if b
    then check.rows.Rows.kept ringCheckInst self step points1 without room
    else ok (self, room)

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::of]: loop body 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.Rows.of_loop0.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream) (values : alloc.vec.Vec Clause0_L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec Clause0_L)) (mldsa.keccak.Stream × (alloc.vec.Vec
    Clause0_L)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, values))
  | some _ =>
    let (t, coins1) ← ringCheckInst.draw_one coins
    let values1 ← alloc.vec.Vec.push values t
    ok (cont (iter1, coins1, values1))

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::of]: loop 0:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.Rows.of_loop0
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream) (values : alloc.vec.Vec Clause0_L) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec Clause0_L))
  := do
  loop
    (fun (iter1, coins1, values1) => check.rows.Rows.of_loop0.body
      ringCheckInst iter1 coins1 values1)
    (iter, coins, values)

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::of]: loop body 1:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.Rows.of_loop1.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (v : alloc.vec.Vec program.Step)
  (points1 : Slice base.Data) (without : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (room : Clause0_Room)
  (out : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Room ×
    (check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)) (Clause0_Room ×
    (check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (room, out))
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i
    let (out1, room1) ←
      check.rows.Rows.place ringCheckInst out s points1 without room
    ok (cont (iter1, room1, out1))

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::of]: loop 1:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.Rows.of_loop1
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec program.Step) (points1 : Slice base.Data)
  (without : Std.U64) (room : Clause0_Room)
  (out : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) :
  Result (Clause0_Room × (check.rows.Rows B Clause0_L Clause0_T Clause0_Sum
    Clause0_Group Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word))
  := do
  loop
    (fun (iter1, room1, out1) => check.rows.Rows.of_loop1.body ringCheckInst v
      points1 without iter1 room1 out1)
    (iter, room, out)

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::of]: loop body 2:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.rows.Rows.of_loop2.body
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (v : alloc.vec.Vec program.Node)
  (points1 : Slice base.Data) (without : Std.U64) (ring : base.Ring)
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (room : Clause0_Room)
  (out : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Room ×
    (check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word)) ((check.rows.Rows
    B Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
    Clause0_Clause0_Clause0_Word) × Clause0_Room))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, room))
  | some i =>
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let b ← check.rows.bound n1 ring
    if b
    then
      let i1 ← rule.DOMAIN
      let b1 ← rule.off without i1
      if b1
      then ok (cont (iter1, room, out))
      else
        let n2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) v i
        let (family, out1) ←
          check.rows.Rows.family ringCheckInst out n2.count n
        let n3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) v i
        let p ← check.rows.held ringCheckInst.baseHeldInst points1 i
        let s := alloc.vec.Vec.deref family
        let (out2, room1) ←
          check.rows.Rows.linear ringCheckInst out1 (check.rows.Read.Off
            n3.shape) p s room
        ok (cont (iter1, room1, out2))
    else ok (cont (iter1, room, out))

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::of]: loop 2:
    Source: 'large-engine/src/check/rows.rs' -/
@[rust_loop]
def _root_.large_engine.check.rows.Rows.of_loop2
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec program.Node) (points1 : Slice base.Data)
  (without : Std.U64) (room : Clause0_Room) (ring : base.Ring) (n : Std.Usize)
  (out : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
  Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  loop
    (fun (iter1, room1, out1) => check.rows.Rows.of_loop2.body ringCheckInst v
      points1 without ring n iter1 room1 out1)
    (iter, room, out)

/-- [large_engine::check::rows::{large_engine::check::rows::Rows<B, Clause0_L, Clause0_T, Clause0_Sum, Clause0_Group, Clause0_Turns, Clause0_Room, Clause0_Clause0_Clause0_Word>}::of]:
    Source: 'large-engine/src/check/rows.rs' -/
def _root_.large_engine.check.rows.Rows.of
  {B : Type} {Clause0_L : Type} {Clause0_T : Type} {Clause0_Sum : Type}
  {Clause0_Group : Type} {Clause0_Turns : Type} {Clause0_Room : Type}
  {Clause0_Clause0_Clause0_Word : Type} (ringCheckInst : check.ring.Check B
  Clause0_L Clause0_T Clause0_Sum Clause0_Group Clause0_Turns Clause0_Room
  Clause0_Clause0_Clause0_Word) (plan : program.Plan)
  (points1 : Slice base.Data) (width : Std.Usize) (coins : mldsa.keccak.Stream)
  (without : Std.U64) (room : Clause0_Room) :
  Result ((check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word) × Clause0_Room)
  := do
  let r ← ringCheckInst.baseHeldInst.BaseInst.RING
  let n ← base.Ring.degree r
  let ring ← ringCheckInst.baseHeldInst.BaseInst.RING
  let i ← base.Ring.planes ring
  let i1 ← plan.terms.slots * i
  let (coins1, values) ←
    check.rows.Rows.of_loop0 ringCheckInst { start := 0#usize, «end» := i1 }
      coins (alloc.vec.Vec.new Clause0_L)
  let i2 ← 64#usize + plan.terms.slots
  let sums := alloc.vec.Vec.with_capacity Clause0_Sum i2
  let groups1 ← check.layout.Layout.of plan ring
  let i3 ← 64#usize * groups1.each
  let left ← alloc.vec.Vec.reserve Global (alloc.vec.Vec.new Clause0_Group) i3
  let i4 ← 64#usize * groups1.each
  let right ← alloc.vec.Vec.reserve Global (alloc.vec.Vec.new Clause0_Group) i4
  let i5 := alloc.vec.Vec.len plan.steps
  let (room1, out) ←
    check.rows.Rows.of_loop1 ringCheckInst { start := 0#usize, «end» := i5 }
      plan.steps points1 without room
      {
        values,
        left,
        right,
        weights := (alloc.vec.Vec.new Clause0_L),
        sets := (alloc.vec.Vec.new (program.Star × Std.Usize × Clause0_L)),
        reads := (alloc.vec.Vec.new check.rows.Read),
        sums,
        width,
        coins := coins1
      }
  let i6 := alloc.vec.Vec.len plan.nodes
  check.rows.Rows.of_loop2 ringCheckInst { start := 0#usize, «end» := i6 }
    plan.nodes points1 without room1 ring n out

end large_engine
