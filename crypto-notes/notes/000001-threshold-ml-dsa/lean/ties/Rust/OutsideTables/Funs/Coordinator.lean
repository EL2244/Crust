-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OutsideTables.Types
import Rust.OutsideTables.Ext
import Rust.OutsideTables.Funs.CoreSrcTuple
import Rust.OutsideTables.Funs.Forms
import Rust.OutsideTables.Funs.Hand
import Rust.OutsideTables.Funs.Key
import Rust.OutsideTables.Funs.Order
import Rust.OutsideTables.Funs.Profile
import Rust.OutsideTables.Funs.Rule
import Rust.OutsideTables.Funs.Signer
import Rust.OutsideTables.Funs.Streams
import Rust.OutsideTables.Funs.View
import Rust.Std.Extra.Keep
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.VecClear
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

variable [X : Ext]

/-- [outside_tables::coordinator::{impl core::clone::Clone for outside_tables::coordinator::Schedule}::clone]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Schedule.Insts.CoreCloneClone.clone
  (self : coordinator.Schedule) : Result coordinator.Schedule := do
  ok self

/-- Trait implementation: [outside_tables::coordinator::{impl core::clone::Clone for outside_tables::coordinator::Schedule}]
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
def _root_.outside_tables.coordinator.Schedule.Insts.CoreCloneClone : core.clone.Clone
  coordinator.Schedule := {
  clone := coordinator.Schedule.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [outside_tables::coordinator::{impl core::marker::Copy for outside_tables::coordinator::Schedule}]
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
def _root_.outside_tables.coordinator.Schedule.Insts.CoreMarkerCopy : core.marker.Copy
  coordinator.Schedule := {
  cloneInst := coordinator.Schedule.Insts.CoreCloneClone
}

/-- Trait implementation: [outside_tables::coordinator::{impl core::marker::StructuralPartialEq for outside_tables::coordinator::Schedule}]
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
def _root_.outside_tables.coordinator.Schedule.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Schedule := {
}

/-- [outside_tables::coordinator::{impl core::cmp::PartialEq<outside_tables::coordinator::Schedule> for outside_tables::coordinator::Schedule}::eq]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Schedule.Insts.CoreCmpPartialEqSchedule.eq
  (self : coordinator.Schedule) (other : coordinator.Schedule) :
  Result Bool
  := do
  if self.early = other.early
  then
    if self.width = other.width
    then
      if self.length = other.length
      then ok (self.least = other.least)
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [outside_tables::coordinator::{impl core::cmp::PartialEq<outside_tables::coordinator::Schedule> for outside_tables::coordinator::Schedule}]
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Schedule.Insts.CoreCmpPartialEqSchedule :
  core.cmp.PartialEq coordinator.Schedule coordinator.Schedule := {
  eq := coordinator.Schedule.Insts.CoreCmpPartialEqSchedule.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Schedule.Insts.CoreCmpPartialEqSchedule
}

/-- [outside_tables::coordinator::{impl core::cmp::Eq for outside_tables::coordinator::Schedule}::assert_fields_are_eq]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Schedule.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Schedule) : Result Unit := do
  ok ()

/-- Trait implementation: [outside_tables::coordinator::{impl core::cmp::Eq for outside_tables::coordinator::Schedule}]
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
def _root_.outside_tables.coordinator.Schedule.Insts.CoreCmpEq : core.cmp.Eq coordinator.Schedule
  := {
  partialEqInst := coordinator.Schedule.Insts.CoreCmpPartialEqSchedule
  assert_fields_are_eq :=
    coordinator.Schedule.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [outside_tables::coordinator::{impl core::clone::Clone for outside_tables::coordinator::Turn}::clone]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Turn.Insts.CoreCloneClone.clone
  (self : coordinator.Turn) : Result coordinator.Turn := do
  match self with
  | coordinator.Turn.List __self_0 =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 __self_0
    ok (coordinator.Turn.List v)
  | coordinator.Turn.Step __self_0 =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 __self_0
    ok (coordinator.Turn.Step v)
  | coordinator.Turn.Signed __self_0 =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 __self_0
    ok (coordinator.Turn.Signed v)
  | coordinator.Turn.Empty => ok coordinator.Turn.Empty

/-- Trait implementation: [outside_tables::coordinator::{impl core::clone::Clone for outside_tables::coordinator::Turn}]
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
def _root_.outside_tables.coordinator.Turn.Insts.CoreCloneClone : core.clone.Clone coordinator.Turn
  := {
  clone := coordinator.Turn.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [outside_tables::coordinator::{impl core::marker::StructuralPartialEq for outside_tables::coordinator::Turn}]
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
def _root_.outside_tables.coordinator.Turn.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Turn := {
}

/-- [outside_tables::coordinator::{impl core::cmp::PartialEq<outside_tables::coordinator::Turn> for outside_tables::coordinator::Turn}::eq]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Turn.Insts.CoreCmpPartialEqTurn.eq
  (self : coordinator.Turn) (other : coordinator.Turn) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | coordinator.Turn.List __self_0 =>
      match other with
      | coordinator.Turn.List __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
      | coordinator.Turn.Step _ => ok true
      | coordinator.Turn.Signed _ => ok true
      | coordinator.Turn.Empty => ok true
    | coordinator.Turn.Step __self_0 =>
      match other with
      | coordinator.Turn.List _ => ok true
      | coordinator.Turn.Step __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
      | coordinator.Turn.Signed _ => ok true
      | coordinator.Turn.Empty => ok true
    | coordinator.Turn.Signed __self_0 =>
      match other with
      | coordinator.Turn.List _ => ok true
      | coordinator.Turn.Step _ => ok true
      | coordinator.Turn.Signed __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
      | coordinator.Turn.Empty => ok true
    | coordinator.Turn.Empty => ok true
  else ok false

/-- Trait implementation: [outside_tables::coordinator::{impl core::cmp::PartialEq<outside_tables::coordinator::Turn> for outside_tables::coordinator::Turn}]
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Turn.Insts.CoreCmpPartialEqTurn : core.cmp.PartialEq
  coordinator.Turn coordinator.Turn := {
  eq := coordinator.Turn.Insts.CoreCmpPartialEqTurn.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Turn.Insts.CoreCmpPartialEqTurn
}

/-- [outside_tables::coordinator::{impl core::cmp::Eq for outside_tables::coordinator::Turn}::assert_fields_are_eq]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Turn.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Turn) : Result Unit := do
  ok ()

/-- Trait implementation: [outside_tables::coordinator::{impl core::cmp::Eq for outside_tables::coordinator::Turn}]
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
def _root_.outside_tables.coordinator.Turn.Insts.CoreCmpEq : core.cmp.Eq coordinator.Turn := {
  partialEqInst := coordinator.Turn.Insts.CoreCmpPartialEqTurn
  assert_fields_are_eq := coordinator.Turn.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [outside_tables::coordinator::{impl core::clone::Clone for outside_tables::coordinator::Counts}::clone]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Counts.Insts.CoreCloneClone.clone
  (self : coordinator.Counts) : Result coordinator.Counts := do
  ok self

/-- Trait implementation: [outside_tables::coordinator::{impl core::clone::Clone for outside_tables::coordinator::Counts}]
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
def _root_.outside_tables.coordinator.Counts.Insts.CoreCloneClone : core.clone.Clone
  coordinator.Counts := {
  clone := coordinator.Counts.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [outside_tables::coordinator::{impl core::marker::Copy for outside_tables::coordinator::Counts}]
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
def _root_.outside_tables.coordinator.Counts.Insts.CoreMarkerCopy : core.marker.Copy
  coordinator.Counts := {
  cloneInst := coordinator.Counts.Insts.CoreCloneClone
}

/-- [outside_tables::coordinator::{impl core::default::Default for outside_tables::coordinator::Counts}::default]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Counts.Insts.CoreDefaultDefault.default
  : Result coordinator.Counts := do
  let a ← core.default.DefaultArray.default 3#usize core.default.DefaultU64
  ok
    {
      lists := (core.default.DefaultU64.default),
      masked := (core.default.DefaultU64.default),
      tested := (core.default.DefaultU64.default),
      passed := (core.default.DefaultU64.default),
      spent := a
    }

/-- Trait implementation: [outside_tables::coordinator::{impl core::default::Default for outside_tables::coordinator::Counts}]
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
def _root_.outside_tables.coordinator.Counts.Insts.CoreDefaultDefault : core.default.Default
  coordinator.Counts := {
  default := coordinator.Counts.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [outside_tables::coordinator::{impl core::marker::StructuralPartialEq for outside_tables::coordinator::Counts}]
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
def _root_.outside_tables.coordinator.Counts.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Counts := {
}

/-- [outside_tables::coordinator::{impl core::cmp::PartialEq<outside_tables::coordinator::Counts> for outside_tables::coordinator::Counts}::eq]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  (self : coordinator.Counts) (other : coordinator.Counts) : Result Bool := do
  if self.lists = other.lists
  then
    if self.masked = other.masked
    then
      if self.tested = other.tested
      then
        if self.passed = other.passed
        then
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64
            self.spent other.spent
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [outside_tables::coordinator::{impl core::cmp::PartialEq<outside_tables::coordinator::Counts> for outside_tables::coordinator::Counts}]
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Counts.Insts.CoreCmpPartialEqCounts : core.cmp.PartialEq
  coordinator.Counts coordinator.Counts := {
  eq := coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Counts.Insts.CoreCmpPartialEqCounts
}

/-- [outside_tables::coordinator::{impl core::cmp::Eq for outside_tables::coordinator::Counts}::assert_fields_are_eq]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Counts) : Result Unit := do
  ok ()

/-- Trait implementation: [outside_tables::coordinator::{impl core::cmp::Eq for outside_tables::coordinator::Counts}]
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
def _root_.outside_tables.coordinator.Counts.Insts.CoreCmpEq : core.cmp.Eq coordinator.Counts := {
  partialEqInst := coordinator.Counts.Insts.CoreCmpPartialEqCounts
  assert_fields_are_eq :=
    coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [outside_tables::coordinator::entry]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.entry
  (kind : Std.U8) (coin : view.Name) (position : Std.Usize)
  (told : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← alloc.vec.Vec.push out kind
  let a ← view.Name.short coin
  let s ← lift (Array.to_slice a)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  let i ← lift (UScalar.cast .U8 position)
  let out3 ← alloc.vec.Vec.push out2 i
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 told

/-- [outside_tables::coordinator::digests]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.digests_loop.body
  (salts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (core.result.Result (alloc.vec.Vec (Array Std.U8
    64#usize)) seed_engine.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some i =>
    let v ← Slice.index_usize salts i
    let i1 := alloc.vec.Vec.len v
    if i1 != 64#usize
    then ok (done (core.result.Result.Err seed_engine.Abort.Malformed))
    else
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) out i
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
      let v1 ← Slice.index_usize salts i
      let s1 := alloc.vec.Vec.deref v1
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let a1 := to_slice_mut_back s2
      let out1 := index_mut_back a1
      ok (cont (iter1, out1))

/-- [outside_tables::coordinator::digests]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.digests_loop
  (iter : core.ops.range.Range Std.Usize)
  (salts : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U8 64#usize))
    seed_engine.Abort)
  := do
  loop
    (fun (iter1, out1) => coordinator.digests_loop.body salts iter1 out1)
    (iter, out)

/-- [outside_tables::coordinator::digests]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.digests
  (salts : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U8 64#usize))
    seed_engine.Abort)
  := do
  let a := Array.repeat 64#usize 0#u8
  let i := Slice.len salts
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a i
  let i1 := Slice.len salts
  coordinator.digests_loop { start := 0#usize, «end» := i1 } salts out

/-- [outside_tables::coordinator::part]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.part_loop.body
  (positions : Slice (Array view.Name 2#usize)) (kind : Std.Usize)
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (spent : alloc.vec.Vec view.Name) (ahead : alloc.vec.Vec view.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    view.Name) × (alloc.vec.Vec view.Name)) ((alloc.vec.Vec view.Name) ×
    (alloc.vec.Vec view.Name)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (spent, ahead))
  | some i =>
    if i >= «from»
    then
      let a ← Slice.index_usize positions i
      let n ← Array.index_usize a kind
      let ahead1 ← alloc.vec.Vec.push ahead n
      ok (cont (iter1, spent, ahead1))
    else
      let a ← Slice.index_usize positions i
      let n ← Array.index_usize a kind
      let spent1 ← alloc.vec.Vec.push spent n
      ok (cont (iter1, spent1, ahead))

/-- [outside_tables::coordinator::part]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.part_loop
  (iter : core.ops.range.Range Std.Usize)
  (positions : Slice (Array view.Name 2#usize)) (kind : Std.Usize)
  («from» : Std.Usize) (spent : alloc.vec.Vec view.Name)
  (ahead : alloc.vec.Vec view.Name) :
  Result ((alloc.vec.Vec view.Name) × (alloc.vec.Vec view.Name))
  := do
  loop
    (fun (iter1, spent1, ahead1) => coordinator.part_loop.body positions kind
      «from» iter1 spent1 ahead1)
    (iter, spent, ahead)

/-- [outside_tables::coordinator::part]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.part
  (positions : Slice (Array view.Name 2#usize)) (kind : Std.Usize)
  («from» : Std.Usize) (free : alloc.vec.Vec view.Name)
  (spent : alloc.vec.Vec view.Name) :
  Result ((alloc.vec.Vec view.Name) × (alloc.vec.Vec view.Name))
  := do
  let i := Slice.len positions
  let i1 := alloc.vec.Vec.len free
  let i2 ← i + i1
  let ahead := alloc.vec.Vec.with_capacity view.Name i2
  let i3 := Slice.len positions
  let (spent1, ahead1) ←
    coordinator.part_loop { start := 0#usize, «end» := i3 } positions kind
      «from» spent ahead
  let s := alloc.vec.Vec.deref free
  let ahead2 ←
    alloc.vec.Vec.extend_from_slice view.Name.Insts.CoreCloneClone ahead1 s
  ok (ahead2, spent1)

/-- [outside_tables::coordinator::showing]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.showing_loop.body
  (b : Std.Usize) (v : alloc.vec.Vec seed_engine.k.K)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← i1 + b
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i2
    let out1 ← seed_engine.k.K.encode k out
    ok (cont (iter1, out1))

/-- [outside_tables::coordinator::showing]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.showing_loop
  (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (v : alloc.vec.Vec seed_engine.k.K) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.showing_loop.body b v iter1 out1)
    (iter, out)

/-- [outside_tables::coordinator::showing]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.showing
  (b : Std.Usize) (tokens : forms.Both) : Result (alloc.vec.Vec Std.U8) := do
  let i ← lift (UScalar.cast .U8 b)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i ] : Array Std.U8 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i1 := alloc.vec.Vec.len tokens.k
  let i2 ← i1 / 2#usize
  coordinator.showing_loop { start := 0#usize, «end» := i2 } b tokens.k ret

/-- [outside_tables::coordinator::add_response]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.add_response_loop.body
  (part : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (z : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some k =>
    let i ← Slice.index_usize z k
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) part
        k
    let i2 ← mldsa.ring.add i i1
    let s ← Slice.update z k i2
    ok (cont (iter1, s))

/-- [outside_tables::coordinator::add_response]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.add_response_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.U32)
  (part : alloc.vec.Vec Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, z1) => coordinator.add_response_loop.body part iter1 z1)
    (iter, z)

/-- [outside_tables::coordinator::add_response]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.add_response
  (b : Slice Std.U8) (z : Slice Std.U32) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U32))
  := do
  let i ← Array.index_usize frazil.profile.PLACES 0#usize
  let r ← seed_engine.wire.take_residues b i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := Slice.len z
    let z1 ←
      coordinator.add_response_loop { start := 0#usize, «end» := i1 } z val
    ok (core.result.Result.Ok (), z1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, z)

/-- [outside_tables::coordinator::add_values]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.add_values
  (b : Slice Std.U8) (sum : forms.Both) :
  Result ((core.result.Result Unit seed_engine.Abort) × forms.Both)
  := do
  let i := alloc.vec.Vec.len sum.p
  let i1 := alloc.vec.Vec.len sum.k
  let r ← hand.take b (Array.make 2#usize [ i, i1 ])
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let sum1 ← forms.Both.add sum val (1#u64, seed_engine.k.K.ONE)
    ok (core.result.Result.Ok (), sum1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, sum)

/-- [outside_tables::coordinator::add_part]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.add_part
  (before : core.result.Result Unit seed_engine.Abort) (answer : Slice Std.U8)
  (t : (Std.U8 × Std.Usize × Std.Usize × Bool)) (sum : forms.Both)
  (z : Slice Std.U32) :
  Result ((core.result.Result Unit seed_engine.Abort) × forms.Both × (Slice
    Std.U32))
  := do
  let (kind, «at», len, last) := t
  let cf ← core.result.Result.Insts.CoreOpsTry.branch before
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len answer
    let i1 ← «at» + len
    if i < i1
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, sum, z)
    else
      if last
      then
        let i2 := Slice.len answer
        let i3 ← «at» + len
        if i2 != i3
        then ok (core.result.Result.Err seed_engine.Abort.Malformed, sum, z)
        else
          if kind = view.RESPOND
          then
            let i4 ← «at» + len
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) answer
                { start := «at», «end» := i4 }
            let (r, z1) ← coordinator.add_response s z
            ok (r, sum, z1)
          else
            let i4 ← «at» + len
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) answer
                { start := «at», «end» := i4 }
            let (r, sum1) ← coordinator.add_values s sum
            ok (r, sum1, z)
      else
        if kind = view.RESPOND
        then
          let i2 ← «at» + len
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) answer
              { start := «at», «end» := i2 }
          let (r, z1) ← coordinator.add_response s z
          ok (r, sum, z1)
        else
          let i2 ← «at» + len
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) answer
              { start := «at», «end» := i2 }
          let (r, sum1) ← coordinator.add_values s sum
          ok (r, sum1, z)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r, sum, z)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Run}::open]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Run.open_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Run)
    coordinator.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some _ =>
    let i ← Array.index_usize self.asked 0#usize
    let v ← alloc.vec.Vec.push self.last (view.OPEN, i)
    let i1 ← Array.index_usize self.asked 0#usize
    let i2 ← i1 + 1#usize
    let a ← Array.update self.asked 0#usize i2
    ok (cont (iter1, { self with asked := a, last := v }))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Run}::open]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Run.open_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Run) :
  Result coordinator.Run
  := do
  loop
    (fun (iter1, self1) => coordinator.Run.open_loop.body iter1 self1)
    (iter, self)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Run}::open]:
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
def _root_.outside_tables.coordinator.Run.open
  (self : coordinator.Run) (count : Std.Usize) : Result coordinator.Run := do
  coordinator.Run.open_loop { start := 0#usize, «end» := count } self

/-- [outside_tables::coordinator::{outside_tables::coordinator::Run}::ask]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Run.ask
  (self : coordinator.Run) (s : coordinator.Schedule) :
  Result (Std.Usize × coordinator.Run)
  := do
  let masked := alloc.vec.Vec.len self.picks
  let piped ← lift (UScalar.cast_fromBool .Usize (s.width = 0#usize))
  let opened ← Array.index_usize self.asked 0#usize
  let answered ← Array.index_usize self.asked 1#usize
  let b := core.option.Option.is_some self.pass
  let (a, v, masks, opens) ←
    if b
    then
      do
      let i ← answered - 1#usize
      let v1 ← alloc.vec.Vec.push self.last (view.RESPOND, i)
      ok (self.asked, v1, 0#usize, 0#usize)
    else
      if answered < opened
      then
        do
        let v1 ← alloc.vec.Vec.push self.last (view.ANSWER, answered)
        let v2 ←
          if s.early
          then alloc.vec.Vec.push v1 (view.RESPOND, answered)
          else ok v1
        let i ← Array.index_usize self.asked 1#usize
        let i1 ← i + 1#usize
        let a1 ← Array.update self.asked 1#usize i1
        let i2 ← masked - opened
        let opens1 ← piped * i2
        ok (a1, v2, piped, opens1)
      else
        do
        let (i, i1) ←
          if opened < masked
          then do
               let opens1 ← masked - opened
               ok (piped, opens1)
          else
            do
            let masks1 ←
              core.cmp.Ord.max.trait_default core.cmp.OrdUsize s.width 1#usize
            ok (masks1, 0#usize)
        ok (self.asked, self.last, i, i1)
  let self1 ← coordinator.Run.open { self with asked := a, last := v } opens
  ok (masks, self1)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Run}::told]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Run.told
  (self : coordinator.Run) (kind : Std.U8) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if kind = view.OPEN
  then
    let i1 ← i + 1#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        self.numbers { start := i, «end» := i1 }
    seed_engine.wire.put_wide (alloc.vec.Vec.new Std.U8) s 49#usize
  else
    if kind = view.ANSWER
    then
      let b ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice forms.Both)
          self.checks i
      hand.put b (alloc.vec.Vec.new Std.U8)
    else ok (alloc.vec.Vec.new Std.U8)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Run}::tell]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Run.tell_loop.body
  (i : Std.Usize) (n : view.Name) (v : alloc.vec.Vec (Array view.Name 2#usize))
  (a : Array Std.U8 64#usize) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec frazil.view.Picked) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec forms.Both) (a1 : Array Std.Usize 2#usize)
  (o : Option forms.Both) (v5 : alloc.vec.Vec Std.U32)
  (v6 : alloc.vec.Vec Std.U8) (v7 : alloc.vec.Vec (Std.U8 × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some e =>
    let (kind, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
        Std.Usize)) v7 e
    let v8 ←
      coordinator.Run.told
        {
          pool := i,
          coin := n,
          positions := v,
          first := a,
          seeds := v1,
          picks := v2,
          numbers := v3,
          checks := v4,
          asked := a1,
          pass := o,
          response := v5,
          owed := v6,
          last := v7
        } kind i1
    let s := alloc.vec.Vec.deref v8
    let out1 ← coordinator.entry kind n i1 s out
    ok (cont (iter1, out1))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Run}::tell]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Run.tell_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (n : view.Name)
  (v : alloc.vec.Vec (Array view.Name 2#usize)) (a : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec frazil.view.Picked)
  (v3 : alloc.vec.Vec Std.U64) (v4 : alloc.vec.Vec forms.Both)
  (a1 : Array Std.Usize 2#usize) (o : Option forms.Both)
  (v5 : alloc.vec.Vec Std.U32) (v6 : alloc.vec.Vec Std.U8)
  (v7 : alloc.vec.Vec (Std.U8 × Std.Usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.Run.tell_loop.body i n v a v1 v2 v3 v4 a1
      o v5 v6 v7 iter1 out1)
    (iter, out)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Run}::tell]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Run.tell
  (self : coordinator.Run) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.last
  coordinator.Run.tell_loop { start := 0#usize, «end» := i } self.pool
    self.coin self.positions self.first self.seeds self.picks self.numbers
    self.checks self.asked self.pass self.response self.owed self.last out

/-- [outside_tables::coordinator::commitment]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.commitment_loop.body
  (w : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ← Slice.index_usize w i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values i
    let i2 ← lift (UScalar.cast .U32 i1)
    let values1 := index_mut_back i2
    ok (cont (iter1, values1))

/-- [outside_tables::coordinator::commitment]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.commitment_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U16)
  (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, values1) => coordinator.commitment_loop.body w iter1 values1)
    (iter, values)

/-- [outside_tables::coordinator::commitment]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.commitment
  (w : Slice Std.U16) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len w
  let values ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let out := alloc.vec.Vec.with_capacity Std.U8 view.COMMITMENT
  let i1 := Slice.len w
  let values1 ←
    coordinator.commitment_loop { start := 0#usize, «end» := i1 } w values
  let s := alloc.vec.Vec.deref values1
  seed_engine.wire.put_values out s 14#usize

/-- [outside_tables::coordinator::takes]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.takes_loop0.body
  (v : alloc.vec.Vec hand.Kept) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some y =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hand.Kept) v y
    let s := alloc.vec.Vec.deref k.w
    let v1 ← coordinator.commitment s
    let s1 := alloc.vec.Vec.deref v1
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s1
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hand.Kept) v y
    let s2 := alloc.vec.Vec.deref k1.shown
    let all2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all1 s2
    ok (cont (iter1, all2))

/-- [outside_tables::coordinator::takes]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.takes_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec hand.Kept)
  (all : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, all1) => coordinator.takes_loop0.body v iter1 all1)
    (iter, all)

/-- [outside_tables::coordinator::takes]: loop body 1:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.takes_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v i
    let s := alloc.vec.Vec.deref v1
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s
    ok (cont (iter1, all1))

/-- [outside_tables::coordinator::takes]: loop 1:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.takes_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (all : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, all1) => coordinator.takes_loop1.body v iter1 all1)
    (iter, all)

/-- [outside_tables::coordinator::takes]: loop body 2:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.takes_loop2.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) out j
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v j
    let s := alloc.vec.Vec.deref v2
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
    let out1 := index_mut_back v3
    ok (cont (iter1, out1))

/-- [outside_tables::coordinator::takes]: loop 2:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.takes_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.takes_loop2.body v iter1 out1)
    (iter, out)

/-- [outside_tables::coordinator::takes]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.takes
  (handed : hand.Handed) : Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) := do
  let i := alloc.vec.Vec.len handed.attempts
  let all ←
    coordinator.takes_loop0 { start := 0#usize, «end» := i } handed.attempts
      (alloc.vec.Vec.new Std.U8)
  let i1 := alloc.vec.Vec.len handed.coins
  let all1 ←
    coordinator.takes_loop1 { start := 0#usize, «end» := i1 } handed.coins all
  let i2 := alloc.vec.Vec.len handed.macs
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) all1
      i2
  let i3 := alloc.vec.Vec.len out
  coordinator.takes_loop2 { start := 0#usize, «end» := i3 } handed.macs out

/-- [outside_tables::coordinator::fill]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.fill_loop.body
  (rid : Array Std.U8 64#usize) (kind : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (free : alloc.vec.Vec view.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    view.Name)) (alloc.vec.Vec view.Name))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done free)
  | some index =>
    let i ← lift (UScalar.cast .U8 kind)
    let free1 ← alloc.vec.Vec.push free ({ rid, kind := i, index } : view.Name)
    ok (cont (iter1, free1))

/-- [outside_tables::coordinator::fill]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.fill_loop
  (iter : core.ops.range.Range Std.Usize) (free : alloc.vec.Vec view.Name)
  (rid : Array Std.U8 64#usize) (kind : Std.Usize) :
  Result (alloc.vec.Vec view.Name)
  := do
  loop
    (fun (iter1, free1) => coordinator.fill_loop.body rid kind iter1 free1)
    (iter, free)

/-- [outside_tables::coordinator::fill]:
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
def _root_.outside_tables.coordinator.fill
  (free : alloc.vec.Vec view.Name) (rid : Array Std.U8 64#usize)
  (kind : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec view.Name)
  := do
  coordinator.fill_loop { start := 0#usize, «end» := count } free rid kind

/-- [outside_tables::coordinator::pull]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.pull_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (free : Array (alloc.vec.Vec view.Name) 3#usize) (out : alloc.vec.Vec Std.U8)
  (positions : alloc.vec.Vec (Array view.Name 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    view.Name) 3#usize) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec (Array
    view.Name 2#usize))) ((alloc.vec.Vec (Array view.Name 2#usize)) × (Array
    (alloc.vec.Vec view.Name) 3#usize) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (positions, free, out))
  | some _ =>
    let (v, index_mut_back) ← Array.index_mut_usize free 0#usize
    let (n, v1) ← alloc.vec.Vec.remove Global v 0#usize
    let free1 := index_mut_back v1
    let (v2, index_mut_back1) ← Array.index_mut_usize free1 1#usize
    let (n1, v3) ← alloc.vec.Vec.remove Global v2 0#usize
    let n2 ← Array.index_usize (Array.make 2#usize [ n, n1 ]) 0#usize
    let a ← view.Name.short n2
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let n3 ← Array.index_usize (Array.make 2#usize [ n, n1 ]) 1#usize
    let a1 ← view.Name.short n3
    let s1 ← lift (Array.to_slice a1)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    let positions1 ←
      alloc.vec.Vec.push positions (Array.make 2#usize [ n, n1 ] : Array
        view.Name 2#usize)
    let a2 := index_mut_back1 v3
    ok (cont (iter1, a2, out2, positions1))

/-- [outside_tables::coordinator::pull]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.pull_loop
  (iter : core.ops.range.Range Std.Usize)
  (free : Array (alloc.vec.Vec view.Name) 3#usize) (out : alloc.vec.Vec Std.U8)
  (positions : alloc.vec.Vec (Array view.Name 2#usize)) :
  Result ((alloc.vec.Vec (Array view.Name 2#usize)) × (Array (alloc.vec.Vec
    view.Name) 3#usize) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, free1, out1, positions1) => coordinator.pull_loop.body iter1
      free1 out1 positions1)
    (iter, free, out, positions)

/-- [outside_tables::coordinator::pull]:
    Source: 'outside-tables/src/coordinator.rs' -/
@[reducible]
def _root_.outside_tables.coordinator.pull
  (free : Array (alloc.vec.Vec view.Name) 3#usize) (count : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec (Array view.Name 2#usize)) × (Array (alloc.vec.Vec
    view.Name) 3#usize) × (alloc.vec.Vec Std.U8))
  := do
  coordinator.pull_loop { start := 0#usize, «end» := count } free out
    (alloc.vec.Vec.new (Array view.Name 2#usize))

/-- [outside_tables::coordinator::newest]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.newest_loop.body
  (p : profile.Profile) (owed : alloc.vec.Vec Std.U8)
  (starts : alloc.vec.Vec Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.Usize) × Std.Usize) (alloc.vec.Vec
    Std.Usize))
  := do
  let i := alloc.vec.Vec.len owed
  if «at» < i
  then
    let starts1 ← alloc.vec.Vec.push starts «at»
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) owed
        «at»
    let i2 ← signer.told_bytes p i1
    let i3 ← 12#usize + i2
    let at1 ← «at» + i3
    ok (cont (starts1, at1))
  else ok (done starts)

/-- [outside_tables::coordinator::newest]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.newest_loop
  (p : profile.Profile) (owed : alloc.vec.Vec Std.U8)
  (starts : alloc.vec.Vec Std.Usize) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (starts1, at1) => coordinator.newest_loop.body p owed starts1 at1)
    (starts, «at»)

/-- [outside_tables::coordinator::newest]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.newest
  (p : profile.Profile) (owed : alloc.vec.Vec Std.U8) (most : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  let starts ←
    coordinator.newest_loop p owed (alloc.vec.Vec.new Std.Usize) 0#usize
  let i := alloc.vec.Vec.len starts
  if i > most
  then
    let i1 := alloc.vec.Vec.len starts
    let i2 ← i1 - most
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts i2
    alloc.vec.Vec.split_off core.core.clone.CloneGlobal owed i3
  else alloc.vec.Vec.split_off core.core.clone.CloneGlobal owed 0#usize

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::reschedule]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.reschedule
  (self : coordinator.Coordinator) (s : coordinator.Schedule) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  if s.least = 0#usize
  then ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    if s.least > s.length
    then ok (core.result.Result.Err seed_engine.Abort.Order, self)
    else
      if s.length > profile.LONGEST
      then ok (core.result.Result.Err seed_engine.Abort.Order, self)
      else
        if s.width > profile.LONGEST
        then ok (core.result.Result.Err seed_engine.Abort.Order, self)
        else ok (core.result.Result.Ok (), { self with schedule := s })

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::new]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.new
  (record : key.Record) (terms : seed_engine.keys.Terms)
  (schedule : coordinator.Schedule) :
  Result (core.result.Result coordinator.Coordinator seed_engine.Abort)
  := do
  let s ← frazil.key.Group.impl.pk record.group
  let o ← mldsa.verify.PublicKey.expand mldsa.params.Set.MlDsa65 s
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Malformed)
  | some verifier =>
    let b ← profile.Profile.fits record.profile terms
    if b
    then
      let r ← key.Record.Insts.CoreCloneClone.clone record
      let ot ← frazil.view.offsets record.group
      let c ← coordinator.Counts.Insts.CoreDefaultDefault.default
      let (r1, out) ←
        coordinator.Coordinator.reschedule
          {
            record := r,
            terms,
            table := ot,
            verifier,
            schedule,
            pools := (alloc.vec.Vec.new coordinator.Pool),
            batches := (alloc.vec.Vec.new coordinator.Batch),
            work := none,
            turn := 0#usize,
            message := none,
            run := none,
            counts := c,
            without := 0#u64
          } schedule
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok out)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          coordinator.Coordinator (core.convert.FromSame seed_engine.Abort)
          residual
    else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::schedule]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.impl.schedule
  (self : coordinator.Coordinator) : Result coordinator.Schedule := do
  ok self.schedule

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::pool]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.pool_loop.body
  (v : alloc.vec.Vec coordinator.Pool) (signers : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (out : core.result.Result Std.Usize seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.result.Result
    Std.Usize seed_engine.Abort)) (core.result.Result Std.Usize
    seed_engine.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Pool) v i
    if p.signers = signers
    then ok (cont (iter1, core.result.Result.Ok i))
    else ok (cont (iter1, out))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::pool]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.pool_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Pool)
  (signers : Std.U64) (out : core.result.Result Std.Usize seed_engine.Abort) :
  Result (core.result.Result Std.Usize seed_engine.Abort)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.pool_loop.body v signers
      iter1 out1)
    (iter, out)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::pool]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.pool
  (self : coordinator.Coordinator) (signers : Std.U64) :
  Result (core.result.Result Std.Usize seed_engine.Abort)
  := do
  let i := alloc.vec.Vec.len self.pools
  coordinator.Coordinator.pool_loop { start := 0#usize, «end» := i } 
    self.pools signers (core.result.Result.Err seed_engine.Abort.Order)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::enrolled]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.enrolled
  (self : coordinator.Coordinator) (signers : Std.U64)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let b ← profile.Profile.admits self.record.profile signers
  if b
  then
    let r ← coordinator.Coordinator.pool self signers
    let b1 ← core.result.Result.is_ok r
    if b1
    then ok (core.result.Result.Err seed_engine.Abort.Order, self)
    else
      let r1 ← hand.enrolled self.record.profile signers messages
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let v ←
          alloc.vec.Vec.push self.pools
            ({
               signers,
               key := val,
               free :=
                 (Array.make 3#usize [
                   alloc.vec.Vec.new view.Name, alloc.vec.Vec.new view.Name,
                   alloc.vec.Vec.new view.Name
                   ]),
               owed := (alloc.vec.Vec.new Std.U8)
             } : coordinator.Pool)
        ok (core.result.Result.Ok (), { self with pools := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r2, self)
  else ok (core.result.Result.Err seed_engine.Abort.Order, self)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::order]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.order
  (self : coordinator.Coordinator) (signers : Std.U64) (attempts : Std.Usize)
  (short : Bool) :
  Result (core.result.Result order.Order seed_engine.Abort)
  := do
  let r ← coordinator.Coordinator.pool self signers
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let pool ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Pool) self.pools val
    let slots ← profile.Profile.slots self.record.profile
    let i ← Array.index_usize frazil.items.MOST 0#usize
    if attempts > i
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let v ← Array.index_usize pool.free 0#usize
      let i1 := alloc.vec.Vec.len v
      let i2 ← i1 + attempts
      let i3 ← i2 + 1#usize
      let used ← lift (core.num.Usize.saturating_sub i3 self.schedule.least)
      let i4 ←
        if self.schedule.width = 0#usize
        then ok 72#usize
        else do
             let i5 ← 15#usize * self.schedule.width
             18#usize + i5
      let i5 ← used * i4
      let i6 ← core.num.Usize.div_ceil i5 32#usize
      let kits ← i6 + self.schedule.least
      let v1 ← Array.index_usize pool.free 1#usize
      let i7 := alloc.vec.Vec.len v1
      let i8 ← lift (core.num.Usize.saturating_sub kits i7)
      let i9 ← core.num.Usize.div_ceil i8 slots
      let i10 ← i9 * slots
      let i11 ← Array.index_usize frazil.items.MOST 1#usize
      let i12 ← i11 / slots
      let i13 ← i12 * slots
      let kits1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i10 i13
      let i14 ← used * 5#usize
      let i15 ← core.num.Usize.div_ceil i14 8#usize
      let v2 ← Array.index_usize pool.free 2#usize
      let i16 := alloc.vec.Vec.len v2
      let i17 ← lift (core.num.Usize.saturating_sub i15 i16)
      let i18 ← Array.index_usize frazil.items.MOST 2#usize
      let coins ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i17 i18
      ok (core.result.Result.Ok
        {
          counts := (Array.make 3#usize [ attempts, kits1, coins ]),
          short,
          turn := self.turn,
          signers
        })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      order.Order (core.convert.FromSame seed_engine.Abort) residual

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::request]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.request
  (self : coordinator.Coordinator) (order1 : order.Order)
  (salts : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let i := Slice.len salts
  let i1 ← self.record.profile.m + self.record.profile.t
  if i != i1
  then ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    let b ← order.Order.fits order1 self.record.profile
    if b
    then
      let r ← coordinator.Coordinator.pool self order1.signers
      let b1 ← core.result.Result.is_err r
      if b1
      then ok (core.result.Result.Err seed_engine.Abort.Order, self)
      else
        let r1 ← coordinator.digests salts
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (v, val1) ←
            alloc.vec.Vec.split_off core.core.clone.CloneGlobal val
              self.record.profile.m
          let s := alloc.vec.Vec.deref v
          let s1 ← core.slice.SliceArray.as_flattened s
          let body ← order.Order.encode order1 s1
          let preparers ← frazil.profile.Profile.all self.record.profile.inner
          let o ← order.Order.inner order1
          let r2 ← frazil.batch.plan self.record.profile.inner self.terms o
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
            let rid ←
              seed_engine.name.Request.name
                {
                  kid := self.record.kid,
                  setup := self.record.group.setup,
                  preparers,
                  outsiders := 0#u32,
                  body,
                  salts := val1
                } s2
            let r3 ← seed_engine.relay.Relay.new val2 rid
            let v1 ←
              seed_engine.name.Request.encode
                {
                  kid := self.record.kid,
                  setup := self.record.group.setup,
                  preparers,
                  outsiders := 0#u32,
                  body,
                  salts := val1
                }
            ok (core.result.Result.Ok v1,
              { self with work := (some (order1, rid, r3)) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r3, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r2, self)
    else ok (core.result.Result.Err seed_engine.Abort.Order, self)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::batch]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.batch
  (self : coordinator.Coordinator) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
    seed_engine.Abort) × coordinator.Coordinator)
  := do
  match self.work with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some t =>
    let (o, a, relay) := t
    let (r, relay1) ← seed_engine.relay.Relay.round relay messages
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ← seed_engine.relay.Relay.ended relay1
      ok (core.result.Result.Ok (val, b),
        { self with work := (some (o, a, relay1)) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
          (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, { self with work := (some (o, a, relay1)) })

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::add]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.add_loop0.body
  (v : alloc.vec.Vec coordinator.Batch) (rid : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (held : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some b =>
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Batch) v b
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) b1.rid
        { «end» := 8#usize }
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) rid
        { «end» := 8#usize }
    let b2 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
    ok (cont (iter1, held || b2))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::add]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.add_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Batch)
  (rid : Array Std.U8 64#usize) (held : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, held1) => coordinator.Coordinator.add_loop0.body v rid iter1
      held1)
    (iter, held)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::add]: loop body 1:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.add_loop1.body
  (rid : Array Std.U8 64#usize) (a : Array Std.Usize 3#usize)
  (pool : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.Pool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Pool)) (alloc.vec.Vec coordinator.Pool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some kind =>
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.Pool) v pool
    let (v1, index_mut_back1) ← Array.index_mut_usize p.free kind
    let i ← Array.index_usize a kind
    let v2 ← coordinator.fill v1 rid kind i
    let a1 := index_mut_back1 v2
    let v3 := index_mut_back { p with free := a1 }
    ok (cont (iter1, v3))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::add]: loop 1:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.add_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Pool)
  (rid : Array Std.U8 64#usize) (a : Array Std.Usize 3#usize)
  (pool : Std.Usize) :
  Result (alloc.vec.Vec coordinator.Pool)
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.add_loop1.body rid a pool iter1
      v1)
    (iter, v)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::add]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.add
  (self : coordinator.Coordinator) (rid : Array Std.U8 64#usize)
  (order1 : order.Order) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × coordinator.Coordinator)
  := do
  let r ← coordinator.Coordinator.pool self order1.signers
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← hand.add self.record.profile order1 messages
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i := alloc.vec.Vec.len self.batches
      let held ←
        coordinator.Coordinator.add_loop0 { start := 0#usize, «end» := i }
          self.batches rid false
      if held
      then ok (core.result.Result.Err seed_engine.Abort.Used, self)
      else
        let out ← coordinator.takes val1
        let v ←
          coordinator.Coordinator.add_loop1
            { start := 0#usize, «end» := 3#usize } self.pools rid order1.counts
            val
        let i1 ← Array.index_usize order1.counts 0#usize
        let i2 ← Array.index_usize order1.counts 1#usize
        let i3 ← i1 + i2
        let i4 ← Array.index_usize order1.counts 2#usize
        let left ← i3 + i4
        let v1 ←
          alloc.vec.Vec.push self.batches
            ({ rid, order := order1, handed := val1, left } :
            coordinator.Batch)
        let i5 ← Array.index_usize order1.counts 0#usize
        let i6 ← self.turn + i5
        let i7 ← i6 % self.record.profile.m
        ok (core.result.Result.Ok out,
          { self with pools := v, batches := v1, turn := i7 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual
    ok (r1, self)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::handed]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.handed
  (self : coordinator.Coordinator) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × coordinator.Coordinator)
  := do
  let (o, o1) := core.option.Option.take self.work
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with work := o1 })
  | some t =>
    let (order1, rid, relay) := t
    let b ← seed_engine.relay.Relay.ended relay
    if b
    then
      coordinator.Coordinator.add { self with work := o1 } rid order1 messages
    else
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with work := o1 })

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::fail]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.fail
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  ok { self with work := none }

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::discard]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.discard_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Pool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Pool)) (alloc.vec.Vec coordinator.Pool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.Pool) v i
    let v1 :=
      index_mut_back
        {
          p
            with
            free :=
              (Array.make 3#usize [
                alloc.vec.Vec.new view.Name, alloc.vec.Vec.new view.Name,
                alloc.vec.Vec.new view.Name
                ])
        }
    let (p1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.Pool) v1 i
    let v2 := index_mut_back1 { p1 with owed := (alloc.vec.Vec.new Std.U8) }
    ok (cont (iter1, v2))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::discard]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.discard_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Pool)
  :
  Result (alloc.vec.Vec coordinator.Pool)
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.discard_loop.body iter1 v1)
    (iter, v)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::discard]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.discard
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let i := alloc.vec.Vec.len self.pools
  let v ←
    coordinator.Coordinator.discard_loop { start := 0#usize, «end» := i }
      self.pools
  ok
    {
      self
        with
        pools := v,
        batches := (alloc.vec.Vec.new coordinator.Batch),
        message := none,
        run := none
    }

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::sweep]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.sweep_loop.body
  («at» : Std.Usize) (self : coordinator.Coordinator) (b : Std.Usize) :
  Result (ControlFlow (coordinator.Coordinator × Std.Usize) (key.Record ×
    seed_engine.keys.Terms × moulin_core.pick.OffsetTable ×
    mldsa.verify.PublicKey × coordinator.Schedule × (alloc.vec.Vec
    coordinator.Pool) × (alloc.vec.Vec coordinator.Batch) × (Option
    (order.Order × (Array Std.U8 64#usize) × seed_engine.relay.Relay)) ×
    Std.Usize × (Option (Std.Usize × (Array Std.U8 64#usize))) × (Option
    coordinator.Run) × coordinator.Counts × Std.U64))
  := do
  let i := alloc.vec.Vec.len self.batches
  if b < i
  then
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Batch) self.batches b
    if b1.left = 0#usize
    then
      let (b2, v) ← alloc.vec.Vec.remove Global self.batches b
      let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let (p, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          coordinator.Pool) self.pools «at»
      let v1 ←
        coordinator.entry view.SPEND
          { rid := b2.rid, kind := 0#u8, index := 0#usize } 3#usize s 
          p.owed
      let v2 := index_mut_back { p with owed := v1 }
      ok (cont ({ self with pools := v2, batches := v }, b))
    else let b2 ← b + 1#usize
         ok (cont (self, b2))
  else
    ok (done (self.record, self.terms, self.table, self.verifier,
      self.schedule, self.pools, self.batches, self.work, self.turn,
      self.message, self.run, self.counts, self.without))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::sweep]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.sweep_loop
  (self : coordinator.Coordinator) («at» : Std.Usize) (b : Std.Usize) :
  Result (key.Record × seed_engine.keys.Terms × moulin_core.pick.OffsetTable ×
    mldsa.verify.PublicKey × coordinator.Schedule × (alloc.vec.Vec
    coordinator.Pool) × (alloc.vec.Vec coordinator.Batch) × (Option
    (order.Order × (Array Std.U8 64#usize) × seed_engine.relay.Relay)) ×
    Std.Usize × (Option (Std.Usize × (Array Std.U8 64#usize))) × (Option
    coordinator.Run) × coordinator.Counts × Std.U64)
  := do
  loop
    (fun (self1, b1) => coordinator.Coordinator.sweep_loop.body «at» self1 b1)
    (self, b)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::sweep]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.sweep
  (self : coordinator.Coordinator) («at» : Std.Usize) :
  Result coordinator.Coordinator
  := do
  let (r, t, ot, pk, s, v, v1, o, i, o1, o2, c, i1) ←
    coordinator.Coordinator.sweep_loop self «at» 0#usize
  ok
    {
      record := r,
      terms := t,
      table := ot,
      verifier := pk,
      schedule := s,
      pools := v,
      batches := v1,
      work := o,
      turn := i,
      message := o1,
      run := o2,
      counts := c,
      without := i1
    }

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::retire]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.retire_loop0.body
  (signers : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Batch)) (alloc.vec.Vec coordinator.Batch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some b =>
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Batch) v b
    if b1.order.signers = signers
    then
      let (b2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          coordinator.Batch) v b
      let v1 := index_mut_back { b2 with left := 0#usize }
      ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::retire]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.retire_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Batch)
  (signers : Std.U64) :
  Result (alloc.vec.Vec coordinator.Batch)
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.retire_loop0.body signers iter1
      v1)
    (iter, v)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::retire]: loop body 1:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.retire_loop1.body
  («at» : Std.Usize) (self : coordinator.Coordinator)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow (coordinator.Coordinator × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) (key.Record × seed_engine.keys.Terms ×
    moulin_core.pick.OffsetTable × mldsa.verify.PublicKey ×
    coordinator.Schedule × (alloc.vec.Vec coordinator.Pool) × (alloc.vec.Vec
    coordinator.Batch) × (Option (order.Order × (Array Std.U8 64#usize) ×
    seed_engine.relay.Relay)) × Std.Usize × (Option (Std.Usize × (Array Std.U8
    64#usize))) × (Option coordinator.Run) × coordinator.Counts × Std.U64 ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      coordinator.Pool) self.pools «at»
  let b ← alloc.vec.Vec.is_empty Global p.owed
  if b
  then
    ok (done (self.record, self.terms, self.table, self.verifier,
      self.schedule, self.pools, self.batches, self.work, self.turn,
      self.message, self.run, self.counts, self.without, out))
  else
    let (p1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.Pool) self.pools «at»
    let (v, v1) ←
      coordinator.newest self.record.profile p1.owed signer.MOST_ENTRIES
    let out1 ← alloc.vec.Vec.push out v
    let v2 := index_mut_back { p1 with owed := v1 }
    ok (cont ({ self with pools := v2 }, out1))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::retire]: loop 1:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.retire_loop1
  (self : coordinator.Coordinator) («at» : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (key.Record × seed_engine.keys.Terms × moulin_core.pick.OffsetTable ×
    mldsa.verify.PublicKey × coordinator.Schedule × (alloc.vec.Vec
    coordinator.Pool) × (alloc.vec.Vec coordinator.Batch) × (Option
    (order.Order × (Array Std.U8 64#usize) × seed_engine.relay.Relay)) ×
    Std.Usize × (Option (Std.Usize × (Array Std.U8 64#usize))) × (Option
    coordinator.Run) × coordinator.Counts × Std.U64 × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (self1, out1) => coordinator.Coordinator.retire_loop1.body «at» self1
      out1)
    (self, out)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::retire]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.retire
  (self : coordinator.Coordinator) (signers : Std.U64) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × coordinator.Coordinator)
  := do
  let r ← coordinator.Coordinator.pool self signers
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b := core.option.Option.is_some self.run
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order, self)
    else
      let i := alloc.vec.Vec.len self.batches
      let v ←
        coordinator.Coordinator.retire_loop0 { start := 0#usize, «end» := i }
          self.batches signers
      let (p, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          coordinator.Pool) self.pools val
      let v1 :=
        index_mut_back
          {
            p
              with
              free :=
                (Array.make 3#usize [
                  alloc.vec.Vec.new view.Name, alloc.vec.Vec.new view.Name,
                  alloc.vec.Vec.new view.Name
                  ])
          }
      let self1 ←
        coordinator.Coordinator.sweep { self with pools := v1, batches := v }
          val
      let (r1, t, ot, pk, s, v2, v3, o, i1, o1, o2, c, i2, out) ←
        coordinator.Coordinator.retire_loop1 self1 val (alloc.vec.Vec.new
          (alloc.vec.Vec Std.U8))
      ok (core.result.Result.Ok out,
        {
          record := r1,
          terms := t,
          table := ot,
          verifier := pk,
          schedule := s,
          pools := v2,
          batches := v3,
          work := o,
          turn := i1,
          message := o1,
          run := o2,
          counts := c,
          without := i2
        })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual
    ok (r1, self)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::of]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.of_loop.body
  (self : coordinator.Coordinator) («name» : view.Name) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize ((alloc.vec.Vec coordinator.Batch) ×
    Std.Usize))
  := do
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      coordinator.Batch) self.batches «at»
  let b1 ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 b.rid «name».rid
  if b1
  then let at1 ← «at» + 1#usize
       ok (cont at1)
  else ok (done (self.batches, «at»))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::of]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.of_loop
  (self : coordinator.Coordinator) («name» : view.Name) («at» : Std.Usize) :
  Result ((alloc.vec.Vec coordinator.Batch) × Std.Usize)
  := do
  loop
    (fun at1 => coordinator.Coordinator.of_loop.body self «name» at1)
    «at»

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::of]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.of
  (self : coordinator.Coordinator) («name» : view.Name) :
  Result coordinator.Batch
  := do
  let (v, «at») ← coordinator.Coordinator.of_loop self «name» 0#usize
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice coordinator.Batch)
    v «at»

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::first]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.first_loop.body
  (self : coordinator.Coordinator)
  (positions : Slice (Array view.Name 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((Array Std.U8 64#usize) × view.Name))) (alloc.vec.Vec ((Array Std.U8
    64#usize) × view.Name)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digests)
  | some i =>
    let a ← Slice.index_usize positions i
    let n ← Array.index_usize a 0#usize
    let b ← coordinator.Coordinator.of self n
    let a1 ← Slice.index_usize positions i
    let n1 ← Array.index_usize a1 0#usize
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hand.Kept)
        b.handed.attempts n1.index
    let s := alloc.vec.Vec.deref k.w
    let w ← coordinator.commitment s
    let a2 ← Slice.index_usize positions i
    let n2 ← Array.index_usize a2 0#usize
    let s1 := alloc.vec.Vec.deref w
    let a3 ← view.attempt n2 s1
    let a4 ← Slice.index_usize positions i
    let n3 ← Array.index_usize a4 1#usize
    let digests1 ← alloc.vec.Vec.push digests (a3, n3)
    ok (cont (iter1, digests1))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::first]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.first_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (positions : Slice (Array view.Name 2#usize))
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)) :
  Result (alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name))
  := do
  loop
    (fun (iter1, digests1) => coordinator.Coordinator.first_loop.body self
      positions iter1 digests1)
    (iter, digests)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::first]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.first
  (self : coordinator.Coordinator) (signers : Std.U64)
  (mu : Array Std.U8 64#usize) (coin : view.Name)
  (positions : Slice (Array view.Name 2#usize)) :
  Result (Array Std.U8 64#usize)
  := do
  let i := Slice.len positions
  let digests ←
    coordinator.Coordinator.first_loop { start := 0#usize, «end» := i } self
      positions (alloc.vec.Vec.new ((Array Std.U8 64#usize) × view.Name))
  let b ← coordinator.Coordinator.of self coin
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) b.handed.coins coin.index
  let s := alloc.vec.Vec.deref v
  let s1 := alloc.vec.Vec.deref digests
  view.list self.record (signers, mu) (coin, s) s1

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::resume]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.resume
  (self : coordinator.Coordinator) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  match self.message with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some p =>
    match self.run with
    | none =>
      let («at», mu) := p
      let (pool, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          coordinator.Pool) self.pools «at»
      let v ← Array.index_usize pool.free 0#usize
      let i := alloc.vec.Vec.len v
      let i1 ←
        core.cmp.Ord.min.trait_default core.cmp.OrdUsize self.schedule.length i
      let v1 ← Array.index_usize pool.free 1#usize
      let i2 := alloc.vec.Vec.len v1
      let count ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i2
      if count < self.schedule.least
      then
        let v2 := index_mut_back pool
        ok (core.result.Result.Ok coordinator.Turn.Empty,
          { self with pools := v2 })
      else
        let v2 ← Array.index_usize pool.free 2#usize
        let b ← alloc.vec.Vec.is_empty Global v2
        if b
        then
          let v3 := index_mut_back pool
          ok (core.result.Result.Ok coordinator.Turn.Empty,
            { self with pools := v3 })
        else
          let i3 ← signer.MOST_ENTRIES - 1#usize
          let (owed, v3) ← coordinator.newest self.record.profile pool.owed i3
          let (v4, index_mut_back1) ← Array.index_mut_usize pool.free 2#usize
          let (coin, v5) ← alloc.vec.Vec.remove Global v4 0#usize
          let out ← alloc.vec.CloneVec.clone core.clone.CloneU8 owed
          let i4 ← lift (UScalar.cast .U8 count)
          let s ← lift (Array.to_slice (Array.make 2#usize [ view.LIST, i4 ]))
          let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
          let a ← view.Name.short coin
          let s1 ← lift (Array.to_slice a)
          let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
          let a1 := index_mut_back1 v5
          let (positions, a2, out3) ← coordinator.pull a1 count out2
          let v6 := index_mut_back { pool with free := a2, owed := v3 }
          let s2 := alloc.vec.Vec.deref positions
          let first ←
            coordinator.Coordinator.first { self with pools := v6 }
              pool.signers mu coin s2
          let a3 := Array.repeat 2#usize 0#usize
          let y ←
            lift (Std.Array.to_slice
              (Array.make 1#usize [ (view.LIST, 0#usize) ] : Array (Std.U8 ×
              Std.Usize) 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          let i5 ← self.counts.lists + 1#u64
          ok (core.result.Result.Ok (coordinator.Turn.List out3),
            {
              self
                with
                pools := v6,
                run :=
                  (some
                    {
                      pool := «at»,
                      coin,
                      positions,
                      first,
                      seeds := (alloc.vec.Vec.new Std.U8),
                      picks := (alloc.vec.Vec.new frazil.view.Picked),
                      numbers := (alloc.vec.Vec.new Std.U64),
                      checks := (alloc.vec.Vec.new forms.Both),
                      asked := a3,
                      pass := none,
                      response := (alloc.vec.Vec.new Std.U32),
                      owed,
                      last := ret
                    }),
                counts := { self.counts with lists := i5 }
            })
    | some _ => ok (core.result.Result.Err seed_engine.Abort.Order, self)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::begin]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.begin
  (self : coordinator.Coordinator) (signers : Std.U64) (ctx : Slice Std.U8)
  (message : Slice Std.U8) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let a ← frazil.key.Group.impl.tr self.record.group
  let o ← mldsa.hash.mu a ctx message
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some mu =>
    let b := core.option.Option.is_some self.run
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order, self)
    else
      let r ← coordinator.Coordinator.pool self signers
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        coordinator.Coordinator.resume
          { self with message := (some (val, mu)) }
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            coordinator.Turn (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, self)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::spend]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.spend_loop.body
  (a : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Batch)) (alloc.vec.Vec coordinator.Batch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some b =>
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Batch) v b
    let b2 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 b1.rid a
    let i ← lift (UScalar.cast_fromBool .Usize b2)
    let (b3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.Batch) v b
    let i1 ← b3.left - i
    let v1 := index_mut_back { b3 with left := i1 }
    ok (cont (iter1, v1))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::spend]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.spend_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coordinator.Batch)
  (a : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec coordinator.Batch)
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.spend_loop.body a iter1 v1)
    (iter, v)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::spend]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.spend
  (self : coordinator.Coordinator) («name» : view.Name) :
  Result coordinator.Coordinator
  := do
  let i ← lift (UScalar.cast .Usize «name».kind)
  let i1 ← Array.index_usize self.counts.spent i
  let i2 ← i1 + 1#u64
  let a ← Array.update self.counts.spent i i2
  let i3 := alloc.vec.Vec.len self.batches
  let v ←
    coordinator.Coordinator.spend_loop { start := 0#usize, «end» := i3 }
      self.batches «name».rid
  ok { self with batches := v, counts := { self.counts with spent := a } }

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::end]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.end_loop.body
  (spent : alloc.vec.Vec view.Name) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice view.Name)
        spent i
    let self1 ← coordinator.Coordinator.spend self n
    ok (cont (iter1, self1))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::end]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.end_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (spent : alloc.vec.Vec view.Name) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.end_loop.body spent iter1
      self1)
    (iter, self)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::end]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.end
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (pass : Option forms.Both) :
  Result coordinator.Coordinator
  := do
  let (pool, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      coordinator.Pool) self.pools run.pool
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ run.coin ] : Array view.Name
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := alloc.vec.Vec.len run.positions
  let «from» := Array.repeat 2#usize i
  let b ← alloc.vec.Vec.is_empty Global run.seeds
  let pool1 ←
    if b
    then
      do
      let s := alloc.vec.Vec.deref run.owed
      let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pool.owed s
      ok { pool with owed := v }
    else ok pool
  let (v, from1) ←
    match pass with
    | none =>
      do
      let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let v1 ← coordinator.entry view.CLOSE run.coin 0#usize s pool1.owed
      ok (v1, «from»)
    | some tokens =>
      do
      let i1 ← Array.index_usize run.asked 1#usize
      let i2 ← i1 - 1#usize
      let v1 ← coordinator.showing 1#usize tokens
      let s := alloc.vec.Vec.deref v1
      let v2 ← coordinator.entry view.SHOW run.coin i2 s pool1.owed
      let i3 ← Array.index_usize run.asked 1#usize
      let i4 := alloc.vec.Vec.len run.picks
      ok (v2, (Array.make 2#usize [ i3, i4 ] : Array Std.Usize 2#usize))
  let s := alloc.vec.Vec.deref run.positions
  let i1 ← Array.index_usize from1 0#usize
  let (v1, index_mut_back1) ← Array.index_mut_usize pool1.free 0#usize
  let (v2, ret1) ← coordinator.part s 0#usize i1 v1 ret
  let s1 := alloc.vec.Vec.deref run.positions
  let i2 ← Array.index_usize from1 1#usize
  let a := index_mut_back1 v2
  let (v3, index_mut_back2) ← Array.index_mut_usize a 1#usize
  let (v4, ret2) ← coordinator.part s1 1#usize i2 v3 ret1
  let i3 := alloc.vec.Vec.len ret2
  let a1 := index_mut_back2 v4
  let v5 := index_mut_back { pool1 with free := a1, owed := v }
  let self1 ←
    coordinator.Coordinator.end_loop { start := 0#usize, «end» := i3 }
      { self with pools := v5 } ret2
  coordinator.Coordinator.sweep self1 run.pool

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::abandon]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.abandon
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let (o, o1) := core.option.Option.take self.run
  match o with
  | none => ok { self with run := o1 }
  | some run => coordinator.Coordinator.end { self with run := o1 } run none

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::pick]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.pick_loop.body
  (r : key.Record) (t : seed_engine.keys.Terms)
  (ot : moulin_core.pick.OffsetTable) (pk : mldsa.verify.PublicKey)
  (s : coordinator.Schedule) (v : alloc.vec.Vec coordinator.Pool)
  (v1 : alloc.vec.Vec coordinator.Batch)
  (o : Option (order.Order × (Array Std.U8 64#usize) ×
  seed_engine.relay.Relay)) (i : Std.Usize)
  (o1 : Option (Std.Usize × (Array Std.U8 64#usize)))
  (o2 : Option coordinator.Run) (i1 : Std.U64)
  (v2 : alloc.vec.Vec (Array view.Name 2#usize)) (a : Array Std.U8 64#usize)
  (mu : Array Std.U8 64#usize) (coin : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (c : coordinator.Counts)
  (v3 : alloc.vec.Vec frazil.view.Picked)
  (v4 : alloc.vec.Vec (Std.U8 × Std.Usize)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Counts ×
    (alloc.vec.Vec frazil.view.Picked) × (alloc.vec.Vec (Std.U8 × Std.Usize)) ×
    Bool) (key.Record × coordinator.Counts × (alloc.vec.Vec frazil.view.Picked)
    × (alloc.vec.Vec (Std.U8 × Std.Usize)) × Bool))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (r, c, v3, v4, good))
  | some i2 =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        view.Name 2#usize)) v2 i2
    let «name» ← Array.index_usize a1 0#usize
    let b ←
      coordinator.Coordinator.of
        {
          record := r,
          terms := t,
          table := ot,
          verifier := pk,
          schedule := s,
          pools := v,
          batches := v1,
          work := o,
          turn := i,
          message := o1,
          run := o2,
          counts := c,
          without := i1
        } «name»
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hand.Kept)
        b.handed.attempts «name».index
    let s1 := alloc.vec.Vec.deref coin
    let s2 := alloc.vec.Vec.deref k.w
    let o4 ← frazil.view.picked (r.group, ot) (mu, s1, a) i2 s2
    match o4 with
    | none => ok (cont (iter1, c, v3, v4, false))
    | some x =>
      let v5 ← alloc.vec.Vec.push v3 x
      let v6 ← alloc.vec.Vec.push v4 (view.MASK, i2)
      let i3 ← c.masked + 1#u64
      ok (cont (iter1, { c with masked := i3 }, v5, v6, good))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::pick]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.pick_loop
  (iter : core.ops.range.Range Std.Usize) (r : key.Record)
  (t : seed_engine.keys.Terms) (ot : moulin_core.pick.OffsetTable)
  (pk : mldsa.verify.PublicKey) (s : coordinator.Schedule)
  (v : alloc.vec.Vec coordinator.Pool) (v1 : alloc.vec.Vec coordinator.Batch)
  (o : Option (order.Order × (Array Std.U8 64#usize) ×
  seed_engine.relay.Relay)) (i : Std.Usize)
  (o1 : Option (Std.Usize × (Array Std.U8 64#usize)))
  (o2 : Option coordinator.Run) (c : coordinator.Counts) (i1 : Std.U64)
  (v2 : alloc.vec.Vec (Array view.Name 2#usize)) (a : Array Std.U8 64#usize)
  (v3 : alloc.vec.Vec frazil.view.Picked)
  (v4 : alloc.vec.Vec (Std.U8 × Std.Usize)) (mu : Array Std.U8 64#usize)
  (coin : alloc.vec.Vec Std.U8) (good : Bool) :
  Result (key.Record × coordinator.Counts × (alloc.vec.Vec frazil.view.Picked)
    × (alloc.vec.Vec (Std.U8 × Std.Usize)) × Bool)
  := do
  loop
    (fun (iter1, c1, v5, v6, good1) => coordinator.Coordinator.pick_loop.body r
      t ot pk s v v1 o i o1 o2 i1 v2 a mu coin iter1 c1 v5 v6 good1)
    (iter, c, v3, v4, good)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::pick]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.pick
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (mu : Array Std.U8 64#usize) (masks : Std.Usize) :
  Result (Bool × coordinator.Coordinator × coordinator.Run)
  := do
  let masked := alloc.vec.Vec.len run.picks
  let s := alloc.vec.Vec.deref run.seeds
  let coin ← view.coin self.record run.coin s
  let i := alloc.vec.Vec.len run.positions
  let i1 ← masked + masks
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  let (r, c, v, v1, good) ←
    coordinator.Coordinator.pick_loop { start := masked, «end» := i2 }
      self.record self.terms self.table self.verifier self.schedule self.pools
      self.batches self.work self.turn self.message self.run self.counts
      self.without run.positions run.first run.picks run.last mu coin true
  ok (good, { self with record := r, counts := c },
    { run with picks := v, last := v1 })

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::further]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.further
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (mu : Array Std.U8 64#usize) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let i ← Array.index_usize run.asked 1#usize
  let i1 := alloc.vec.Vec.len run.positions
  let «open» : Bool ←
    if i < i1
    then ok true
    else ok (core.option.Option.is_some run.pass)
  let (masks, run1) ← coordinator.Run.ask run self.schedule
  let (picked, self1, run2) ← coordinator.Coordinator.pick self run1 mu masks
  if «open»
  then
    if picked
    then
      let out1 ← coordinator.Run.tell run2 out
      ok (core.result.Result.Ok (coordinator.Turn.Step out1),
        { self1 with run := (some run2) })
    else
      let self2 ← coordinator.Coordinator.end self1 run2 none
      coordinator.Coordinator.resume self2
  else
    let self2 ← coordinator.Coordinator.end self1 run2 none
    coordinator.Coordinator.resume self2

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::finish]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.finish_loop0.body
  (a : Array Std.U8 64#usize) (i : Std.U64) (tokens : forms.Both)
  (a1 : Array Std.U8 64#usize) (i1 : Std.U8) (i2 : Std.Usize)
  (keepers : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some k =>
    let i3 ← 6#usize * k
    let i4 ← 6#usize * k
    let i5 ← i4 + 6#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        tokens.p { start := i3, «end» := i5 }
    let i6 ← 2#usize * k
    let i7 ← i6 + 1#usize
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) tokens.k i7
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        keepers k
    let s1 ←
      streams.cover a { rid := a1, kind := i1, index := i2 } i8 (s, k1) i
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
    let (_, s3) ← streams.mix_q s1 s2 true
    let z1 := deref_mut_back s3
    ok (cont (iter1, z1))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::finish]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.finish_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (i : Std.U64) (tokens : forms.Both) (a1 : Array Std.U8 64#usize)
  (i1 : Std.U8) (i2 : Std.Usize) (z : alloc.vec.Vec Std.U32)
  (keepers : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, z1) => coordinator.Coordinator.finish_loop0.body a i tokens a1
      i1 i2 keepers iter1 z1)
    (iter, z)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::finish]: loop body 1:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.finish_loop1.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U32) (h : hand.Handed)
  (z : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i1 =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hand.Kept)
        h.attempts i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) 
        k.y i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i1
    let y ← mldsa.ring.add i2 i3
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) z i1
    let i5 ← mldsa.ring.add i4 y
    let i6 ← i1 / 256#usize
    let i7 ← i1 % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize sum i6
    let a1 ← Array.update a i7 i5
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::finish]: loop 1:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.finish_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U32) (h : hand.Handed) (z : alloc.vec.Vec Std.U32)
  (sum : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, sum1) => coordinator.Coordinator.finish_loop1.body i v h z
      iter1 sum1)
    (iter, sum)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::finish]: loop body 2:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.finish_loop2.body
  (p : moulin_core.pick.Pick) (iter : core.ops.range.Range Std.Usize)
  (high : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (moulin_core.pick.Pick × (Array (Array Std.U32
    256#usize) 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, high))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) p.w1 i
    let i2 ← i / 256#usize
    let i3 ← i % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize high i2
    let i4 ← lift (UScalar.cast .U32 i1)
    let a1 ← Array.update a i3 i4
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::finish]: loop 2:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.finish_loop2
  (iter : core.ops.range.Range Std.Usize) (p : moulin_core.pick.Pick)
  (high : Array (Array Std.U32 256#usize) 6#usize) :
  Result (moulin_core.pick.Pick × (Array (Array Std.U32 256#usize) 6#usize))
  := do
  loop
    (fun (iter1, high1) => coordinator.Coordinator.finish_loop2.body p iter1
      high1)
    (iter, high)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::finish]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.finish
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (tokens : forms.Both) (mu : Array Std.U8 64#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i ← Array.index_usize run.asked 1#usize
  let i1 ← i - 1#usize
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array view.Name
      2#usize)) run.positions i1
  let «name» ← Array.index_usize a 0#usize
  let i2 ← Array.index_usize run.asked 1#usize
  let i3 ← i2 - 1#usize
  let picked ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      frazil.view.Picked) run.picks i3
  let batch1 ← coordinator.Coordinator.of self «name»
  let z ← alloc.vec.CloneVec.clone core.clone.CloneU32 run.response
  let keepers ←
    profile.Profile.keepers_of self.record.profile batch1.order.turn
      «name».index
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      coordinator.Pool) self.pools run.pool
  let s := alloc.vec.Vec.deref p.key.s1
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
  let s2 ← forms.respond picked.pick s s1
  let i4 := alloc.vec.Vec.len keepers
  let z1 := deref_mut_back s2
  let z2 ←
    coordinator.Coordinator.finish_loop0 { start := 0#usize, «end» := i4 }
      self.record.kid self.without tokens «name».rid «name».kind «name».index
      z1 keepers
  let a1 := Array.repeat 256#usize 0#u32
  let sum := Array.repeat 5#usize a1
  let a2 := Array.repeat 256#usize 0#u32
  let high := Array.repeat 6#usize a2
  let i5 ← mldsa.params.Set.sig_len mldsa.params.Set.MlDsa65
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i5
  let i6 ← Array.index_usize frazil.profile.PLACES 0#usize
  let sum1 ←
    coordinator.Coordinator.finish_loop1 { start := 0#usize, «end» := i6 }
      «name».index picked.shift batch1.handed z2 sum
  let i7 ← Array.index_usize frazil.profile.PLACES 1#usize
  let (p1, high1) ←
    coordinator.Coordinator.finish_loop2 { start := 0#usize, «end» := i7 }
      picked.pick high
  let s3 ← lift (Array.to_slice p1.ctilde)
  let s4 ← lift (Array.to_slice sum1)
  let s5 ← lift (Array.to_slice high1)
  let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out)
  let (good, s7) ← mldsa.verify.PublicKey.assemble self.verifier s3 s4 s5 s6
  if good
  then
    let out1 := deref_mut_back1 s7
    let s8 := alloc.vec.Vec.deref out1
    let b ← mldsa.verify.PublicKey.verify_mu self.verifier mu s8
    if b
    then ok (some out1)
    else ok none
  else ok none

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::passed]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.passed
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (tokens : forms.Both) (mu : Array Std.U8 64#usize) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let signature ← coordinator.Coordinator.finish self run tokens mu
  let i ← self.counts.passed + 1#u64
  let self1 ←
    coordinator.Coordinator.end
      { self with counts := { self.counts with passed := i } } run (some
      tokens)
  match signature with
  | none => coordinator.Coordinator.resume self1
  | some x =>
    ok (core.result.Result.Ok (coordinator.Turn.Signed x),
      { self1 with message := none })

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::next]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.next
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  match self.message with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some p =>
    let (_, mu) := p
    let s := alloc.vec.Vec.deref run.last
    let i ← Array.index_usize run.asked 1#usize
    let i1 ← lift (core.num.Usize.wrapping_sub i 1#usize)
    let responded ←
      core.slice.Slice.contains (Pair.Insts.CoreCmpPartialEqPair
        core.cmp.PartialEqU8 core.cmp.PartialEqUsize) s (view.RESPOND, i1)
    let v ← alloc.vec.Vec.clear Global run.last
    if responded
    then
      match run.pass with
      | none =>
        coordinator.Coordinator.further self { run with last := v } mu out
      | some tokens =>
        coordinator.Coordinator.passed self { run with last := v } tokens mu
    else coordinator.Coordinator.further self { run with last := v } mu out

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::verdict]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.verdict_loop0.body
  (a : Array Std.U8 64#usize) (i : Std.U8) (i1 : Std.Usize)
  (kid : Array Std.U8 64#usize) (keepers : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both)
    forms.Both)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        keepers k
    let i3 ← 6#usize * k
    let i4 ← 6#usize * k
    let i5 ← i4 + 6#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        sum.p { start := i3, «end» := i5 }
    let s1 ← streams.wrap kid { rid := a, kind := i, index := i1 } i2 s
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum.k)
    let (_, s3) ← streams.mix_k s1 s2
    let v := deref_mut_back s3
    ok (cont (iter1, { sum with k := v }))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::verdict]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.verdict_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (i : Std.U8) (i1 : Std.Usize) (sum : forms.Both)
  (kid : Array Std.U8 64#usize) (keepers : alloc.vec.Vec Std.Usize) :
  Result forms.Both
  := do
  loop
    (fun (iter1, sum1) => coordinator.Coordinator.verdict_loop0.body a i i1 kid
      keepers iter1 sum1)
    (iter, sum)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::verdict]: loop body 1:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.verdict_loop1.body
  (a : Array Std.U8 64#usize) (i : Std.U8) (i1 : Std.Usize)
  (v : alloc.vec.Vec seed_engine.k.K) (kid : Array Std.U8 64#usize)
  (keepers : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (fits : Array Bool 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool 2#usize))
    (Array Bool 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some k =>
    let i2 ← k / 2#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        keepers i2
    let i4 ← k % 2#usize
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v k
    let shown ← streams.show kid { rid := a, kind := i, index := i1 } i3 i4 k1
    let i5 ← 32#usize * k
    let i6 ← k + 1#usize
    let i7 ← 32#usize * i6
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := i5, «end» := i7 }
    let b ← Array.Insts.CoreCmpPartialEqSlice.eq core.cmp.PartialEqU8 shown s
    let i8 ← k % 2#usize
    let b1 ← Array.index_usize fits i8
    let a1 ← Array.update fits i8 (b1 && b)
    ok (cont (iter1, a1))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::verdict]: loop 1:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.verdict_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (i : Std.U8) (i1 : Std.Usize) (v : alloc.vec.Vec seed_engine.k.K)
  (kid : Array Std.U8 64#usize) (fits : Array Bool 2#usize)
  (keepers : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.U8) :
  Result (Array Bool 2#usize)
  := do
  loop
    (fun (iter1, fits1) => coordinator.Coordinator.verdict_loop1.body a i i1 v
      kid keepers v1 iter1 fits1)
    (iter, fits)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::verdict]: loop body 2:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.verdict_loop2.body
  (a : Array Std.U8 64#usize) (i : Std.U8) (i1 : Std.Usize)
  (v : alloc.vec.Vec seed_engine.k.K) (kid : Array Std.U8 64#usize)
  (keepers : alloc.vec.Vec Std.Usize) (kept : hand.Kept)
  (iter : core.ops.range.Range Std.Usize) (fits : Array Bool 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool 2#usize))
    (Array Bool 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some k =>
    let i2 ← k / 2#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        keepers i2
    let i4 ← k % 2#usize
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v k
    let shown ← streams.show kid { rid := a, kind := i, index := i1 } i3 i4 k1
    let i5 ← 32#usize * k
    let i6 ← k + 1#usize
    let i7 ← 32#usize * i6
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        kept.shown { start := i5, «end» := i7 }
    let b ← Array.Insts.CoreCmpPartialEqSlice.eq core.cmp.PartialEqU8 shown s
    let i8 ← k % 2#usize
    let b1 ← Array.index_usize fits i8
    let a1 ← Array.update fits i8 (b1 && b)
    ok (cont (iter1, a1))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::verdict]: loop 2:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.verdict_loop2
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (i : Std.U8) (i1 : Std.Usize) (v : alloc.vec.Vec seed_engine.k.K)
  (kid : Array Std.U8 64#usize) (fits : Array Bool 2#usize)
  (keepers : alloc.vec.Vec Std.Usize) (kept : hand.Kept) :
  Result (Array Bool 2#usize)
  := do
  loop
    (fun (iter1, fits1) => coordinator.Coordinator.verdict_loop2.body a i i1 v
      kid keepers kept iter1 fits1)
    (iter, fits)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::verdict]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.verdict
  (self : coordinator.Coordinator) («name» : view.Name) (sum : forms.Both) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × forms.Both)
  := do
  let batch1 ← coordinator.Coordinator.of self «name»
  let fits := Array.repeat 2#usize true
  let keepers ←
    profile.Profile.keepers_of self.record.profile batch1.order.turn
      «name».index
  let kept ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hand.Kept)
      batch1.handed.attempts «name».index
  let i ← rule.WRAPS
  let b ← rule.holds self.without i
  if b
  then
    let sum1 ← forms.Both.add sum kept.wraps (1#u64, seed_engine.k.K.ONE)
    let i1 := alloc.vec.Vec.len keepers
    let sum2 ←
      coordinator.Coordinator.verdict_loop0 { start := 0#usize, «end» := i1 }
        «name».rid «name».kind «name».index sum1 self.record.kid keepers
    let i2 := alloc.vec.Vec.len sum2.k
    let fits1 ←
      coordinator.Coordinator.verdict_loop1 { start := 0#usize, «end» := i2 }
        «name».rid «name».kind «name».index sum2.k self.record.kid fits keepers
        kept.shown
    let b1 ← Array.index_usize fits1 0#usize
    if b1
    then
      let b2 ← Array.index_usize fits1 1#usize
      let i3 ← lift (UScalar.cast_fromBool .Usize b2)
      ok (core.result.Result.Ok i3, sum2)
    else
      let b2 ← Array.index_usize fits1 1#usize
      if b2
      then
        let b3 ← Array.index_usize fits1 1#usize
        let i3 ← lift (UScalar.cast_fromBool .Usize b3)
        ok (core.result.Result.Ok i3, sum2)
      else ok (core.result.Result.Err seed_engine.Abort.Test, sum2)
  else
    let i1 := alloc.vec.Vec.len sum.k
    let fits1 ←
      coordinator.Coordinator.verdict_loop2 { start := 0#usize, «end» := i1 }
        «name».rid «name».kind «name».index sum.k self.record.kid fits keepers
        kept
    let b1 ← Array.index_usize fits1 0#usize
    if b1
    then
      let b2 ← Array.index_usize fits1 1#usize
      let i2 ← lift (UScalar.cast_fromBool .Usize b2)
      ok (core.result.Result.Ok i2, sum)
    else
      let b2 ← Array.index_usize fits1 1#usize
      if b2
      then
        let b3 ← Array.index_usize fits1 1#usize
        let i2 ← lift (UScalar.cast_fromBool .Usize b3)
        ok (core.result.Result.Ok i2, sum)
      else ok (core.result.Result.Err seed_engine.Abort.Test, sum)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::judge]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.judge
  (self : coordinator.Coordinator) (run : coordinator.Run) (i : Std.Usize)
  (sum : forms.Both) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × coordinator.Coordinator
    × coordinator.Run × (alloc.vec.Vec Std.U8))
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array view.Name
      2#usize)) run.positions i
  let n ← Array.index_usize a 0#usize
  let (r, sum1) ← coordinator.Coordinator.verdict self n sum
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← self.counts.tested + 1#u64
    if val = 1#usize
    then
      ok (core.result.Result.Ok (),
        { self with counts := { self.counts with tested := i1 } },
        { run with pass := (some sum1) }, out)
    else
      let v ← coordinator.showing 0#usize sum1
      let s := alloc.vec.Vec.deref v
      let out1 ← coordinator.entry view.SHOW run.coin i s out
      ok (core.result.Result.Ok (),
        { self with counts := { self.counts with tested := i1 } }, run, out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self, run, out)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::note]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.note
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (p : (Std.U8 × Std.Usize)) (p1 : (forms.Both × (alloc.vec.Vec Std.U32)))
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × coordinator.Coordinator
    × coordinator.Run × (alloc.vec.Vec Std.U8))
  := do
  let (kind, i) := p
  let (sum, z) := p1
  match kind with
  | 0#uscalar =>
    let v ← hand.put sum run.seeds
    let s := alloc.vec.Vec.deref v
    let out1 ← coordinator.entry view.SEEDS run.coin 0#usize s out
    ok (core.result.Result.Ok (), self, { run with seeds := v }, out1)
  | 2#uscalar =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) 
        sum.p 0#usize
    let v ← alloc.vec.Vec.push run.numbers i1
    ok (core.result.Result.Ok (), self, { run with numbers := v }, out)
  | 3#uscalar =>
    let v ← alloc.vec.Vec.push run.checks sum
    ok (core.result.Result.Ok (), self, { run with checks := v }, out)
  | 4#uscalar => coordinator.Coordinator.judge self run i sum out
  | _ => ok (core.result.Result.Ok (), self, { run with response := z }, out)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::own]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.own
  (self : coordinator.Coordinator) (run : coordinator.Run) (kind : Std.U8)
  (i : Std.Usize) :
  Result forms.Both
  := do
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      coordinator.Pool) self.pools run.pool
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array view.Name
      2#usize)) run.positions i
  let attempt ← Array.index_usize a 0#usize
  let kit ← Array.index_usize a 1#usize
  let b ← coordinator.Coordinator.of self attempt
  let kept ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hand.Kept)
      b.handed.attempts attempt.index
  let b1 ← coordinator.Coordinator.of self kit
  let kit1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      forms.Both 2#usize)) b1.handed.kits kit.index
  match kind with
  | 0#uscalar =>
    let i1 ← profile.Profile.keepers self.record.profile
    forms.Both.zeros (Array.make 2#usize [ 0#usize, i1 ])
  | 2#uscalar =>
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.view.Picked) run.picks i
    let v ← Array.index_usize kept.u 0#usize
    let s := alloc.vec.Vec.deref v
    let b2 ← Array.index_usize kit1 0#usize
    let i1 ← forms.mask p1.pick s p.key b2
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array Std.U64
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok { p := ret, k := (alloc.vec.Vec.new seed_engine.k.K) }
  | 3#uscalar =>
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.view.Picked) run.picks i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        run.numbers i
    let v ← Array.index_usize kept.u 1#usize
    let s := alloc.vec.Vec.deref v
    forms.open self.record.profile p1.pick i1 s p.key kit1
  | 4#uscalar =>
    let b2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice forms.Both)
        run.checks i
    forms.answer self.record.profile b2 kit1
  | _ => forms.Both.Insts.CoreDefaultDefault.default

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::sum]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.sum_loop.body
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) (kind : Std.U8)
  (last : Bool) (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : forms.Both) (z : alloc.vec.Vec Std.U32)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both ×
    (alloc.vec.Vec Std.U32) × (core.result.Result Unit seed_engine.Abort))
    (forms.Both × (alloc.vec.Vec Std.U32) × (core.result.Result Unit
    seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, z, result))
  | some j =>
    let v ← Slice.index_usize answers j
    let s := alloc.vec.Vec.deref v
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
    let (result1, sum1, s2) ←
      coordinator.add_part result s (kind, «at», len, last) sum s1
    let z1 := deref_mut_back s2
    ok (cont (iter1, sum1, z1, result1))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::sum]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.sum_loop
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) (kind : Std.U8)
  (last : Bool) (sum : forms.Both) (z : alloc.vec.Vec Std.U32)
  (result : core.result.Result Unit seed_engine.Abort) (len : Std.Usize) :
  Result (forms.Both × (alloc.vec.Vec Std.U32) × (core.result.Result Unit
    seed_engine.Abort))
  := do
  loop
    (fun (iter1, sum1, z1, result1) => coordinator.Coordinator.sum_loop.body
      answers «at» kind last len iter1 sum1 z1 result1)
    (iter, sum, z, result)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::sum]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.sum
  (self : coordinator.Coordinator)
  (before : core.result.Result Std.Usize seed_engine.Abort)
  (run : coordinator.Run) (e : Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) ×
    coordinator.Coordinator × coordinator.Run × (alloc.vec.Vec Std.U8))
  := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch before
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
        Std.Usize)) run.last e
    let i ← e + 1#usize
    let i1 := alloc.vec.Vec.len run.last
    let (kind, i2) := p
    let sum ← coordinator.Coordinator.own self run kind i2
    let i3 ← Array.index_usize frazil.profile.PLACES 0#usize
    let z ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i3
    let i4 := alloc.vec.Vec.len sum.p
    let i5 := alloc.vec.Vec.len sum.k
    let len ←
      if kind = view.RESPOND
      then
        do
        let i6 ← Array.index_usize frazil.profile.PLACES 0#usize
        seed_engine.wire.bytes i6 23#usize
      else hand.bytes (Array.make 2#usize [ i4, i5 ])
    let i6 := Slice.len answers
    let (sum1, z1, result) ←
      coordinator.Coordinator.sum_loop { start := 0#usize, «end» := i6 }
        answers val kind (i = i1) sum z (core.result.Result.Ok ()) len
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch result
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r, self1, run1, out1) ←
        coordinator.Coordinator.note self run p (sum1, z1) out
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i7 ← val + len
        ok (core.result.Result.Ok i7, self1, run1, out1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Std.Usize (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, self1, run1, out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.Usize (core.convert.FromSame seed_engine.Abort) residual
      ok (r, self, run, out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame seed_engine.Abort) residual
    ok (r, self, run, out)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::read]: loop body 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.outside_tables.coordinator.Coordinator.read_loop.body
  (answers : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (run : coordinator.Run)
  («at» : core.result.Result Std.Usize seed_engine.Abort)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × coordinator.Run × (core.result.Result Std.Usize
    seed_engine.Abort) × (alloc.vec.Vec Std.U8)) (coordinator.Coordinator ×
    coordinator.Run × (core.result.Result Std.Usize seed_engine.Abort) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, run, «at», out))
  | some e =>
    let (at1, self1, run1, out1) ←
      coordinator.Coordinator.sum self «at» run e answers out
    ok (cont (iter1, self1, run1, at1, out1))

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::read]: loop 0:
    Source: 'outside-tables/src/coordinator.rs' -/
@[rust_loop]
def _root_.outside_tables.coordinator.Coordinator.read_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (run : coordinator.Run) (answers : Slice (alloc.vec.Vec Std.U8))
  («at» : core.result.Result Std.Usize seed_engine.Abort)
  (out : alloc.vec.Vec Std.U8) :
  Result (coordinator.Coordinator × coordinator.Run × (core.result.Result
    Std.Usize seed_engine.Abort) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, run1, at1, out1) =>
      coordinator.Coordinator.read_loop.body answers iter1 self1 run1 at1 out1)
    (iter, self, run, «at», out)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::read]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.read
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    coordinator.Coordinator × coordinator.Run)
  := do
  let i := Slice.len answers
  if i != self.record.profile.t
  then ok (core.result.Result.Err seed_engine.Abort.Order, self, run)
  else
    let i1 := alloc.vec.Vec.len run.last
    let (self1, run1, «at», out) ←
      coordinator.Coordinator.read_loop { start := 0#usize, «end» := i1 } self
        run answers (core.result.Result.Ok 0#usize) (alloc.vec.Vec.new Std.U8)
    let cf ← core.result.Result.Insts.CoreOpsTry.branch «at»
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok out, self1, run1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r, self1, run1)

/-- [outside_tables::coordinator::{outside_tables::coordinator::Coordinator}::round]:
    Source: 'outside-tables/src/coordinator.rs' -/
def _root_.outside_tables.coordinator.Coordinator.round
  (self : coordinator.Coordinator) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let (o, o1) := core.option.Option.take self.run
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with run := o1 })
  | some run =>
    let (r, self1, run1) ←
      coordinator.Coordinator.read { self with run := o1 } run answers
    match r with
    | core.result.Result.Ok out => coordinator.Coordinator.next self1 run1 out
    | core.result.Result.Err why =>
      let self2 ← coordinator.Coordinator.end self1 run1 none
      ok (core.result.Result.Err why, self2)

end outside_tables
