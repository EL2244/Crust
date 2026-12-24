-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedSession.Types
import Rust.RimeEarnedSession.Funs.Respond
import Rust.RimeEarnedSession.Funs.Session
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.Numbers
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::coordinator::{impl core::clone::Clone for rime_earned::coordinator::Stage}::clone]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Stage.Insts.CoreCloneClone.clone
  (self : coordinator.Stage) : Result coordinator.Stage := do
  ok self

/-- Trait implementation: [rime_earned::coordinator::{impl core::clone::Clone for rime_earned::coordinator::Stage}]
    Source: 'rime-earned/src/coordinator.rs' -/
@[reducible]
def _root_.rime_earned.coordinator.Stage.Insts.CoreCloneClone : core.clone.Clone coordinator.Stage
  := {
  clone := coordinator.Stage.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime_earned::coordinator::{impl core::marker::Copy for rime_earned::coordinator::Stage}]
    Source: 'rime-earned/src/coordinator.rs' -/
@[reducible]
def _root_.rime_earned.coordinator.Stage.Insts.CoreMarkerCopy : core.marker.Copy coordinator.Stage
  := {
  cloneInst := coordinator.Stage.Insts.CoreCloneClone
}

/-- Trait implementation: [rime_earned::coordinator::{impl core::marker::StructuralPartialEq for rime_earned::coordinator::Stage}]
    Source: 'rime-earned/src/coordinator.rs' -/
@[reducible]
def _root_.rime_earned.coordinator.Stage.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Stage := {
}

/-- [rime_earned::coordinator::{impl core::cmp::PartialEq<rime_earned::coordinator::Stage> for rime_earned::coordinator::Stage}::eq]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Stage.Insts.CoreCmpPartialEqStage.eq
  (self : coordinator.Stage) (other : coordinator.Stage) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [rime_earned::coordinator::{impl core::cmp::PartialEq<rime_earned::coordinator::Stage> for rime_earned::coordinator::Stage}]
    Source: 'rime-earned/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Stage.Insts.CoreCmpPartialEqStage : core.cmp.PartialEq
  coordinator.Stage coordinator.Stage := {
  eq := coordinator.Stage.Insts.CoreCmpPartialEqStage.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Stage.Insts.CoreCmpPartialEqStage
}

/-- [rime_earned::coordinator::{impl core::cmp::Eq for rime_earned::coordinator::Stage}::assert_fields_are_eq]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Stage.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Stage) : Result Unit := do
  ok ()

/-- Trait implementation: [rime_earned::coordinator::{impl core::cmp::Eq for rime_earned::coordinator::Stage}]
    Source: 'rime-earned/src/coordinator.rs' -/
@[reducible]
def _root_.rime_earned.coordinator.Stage.Insts.CoreCmpEq : core.cmp.Eq coordinator.Stage := {
  partialEqInst := coordinator.Stage.Insts.CoreCmpPartialEqStage
  assert_fields_are_eq :=
    coordinator.Stage.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [rime_earned::coordinator::FILL]
    Source: 'rime-earned/src/coordinator.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.coordinator.FILL : Std.Usize := 6#usize

/-- [rime_earned::coordinator::{impl core::clone::Clone for rime_earned::coordinator::Answer}::clone]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Answer.Insts.CoreCloneClone.clone
  (self : coordinator.Answer) : Result coordinator.Answer := do
  match self with
  | coordinator.Answer.Signed __self_0 =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 __self_0
    ok (coordinator.Answer.Signed v)
  | coordinator.Answer.Failed => ok coordinator.Answer.Failed
  | coordinator.Answer.Waiting __self_0 =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize __self_0
    ok (coordinator.Answer.Waiting v)

/-- Trait implementation: [rime_earned::coordinator::{impl core::clone::Clone for rime_earned::coordinator::Answer}]
    Source: 'rime-earned/src/coordinator.rs' -/
@[reducible]
def _root_.rime_earned.coordinator.Answer.Insts.CoreCloneClone : core.clone.Clone
  coordinator.Answer := {
  clone := coordinator.Answer.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime_earned::coordinator::{impl core::marker::StructuralPartialEq for rime_earned::coordinator::Answer}]
    Source: 'rime-earned/src/coordinator.rs' -/
@[reducible]
def _root_.rime_earned.coordinator.Answer.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Answer := {
}

/-- [rime_earned::coordinator::{impl core::cmp::PartialEq<rime_earned::coordinator::Answer> for rime_earned::coordinator::Answer}::eq]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Answer.Insts.CoreCmpPartialEqAnswer.eq
  (self : coordinator.Answer) (other : coordinator.Answer) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | coordinator.Answer.Signed __self_0 =>
      match other with
      | coordinator.Answer.Signed __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
      | coordinator.Answer.Failed => ok true
      | coordinator.Answer.Waiting _ => ok true
    | coordinator.Answer.Failed => ok true
    | coordinator.Answer.Waiting __self_0 =>
      match other with
      | coordinator.Answer.Signed _ => ok true
      | coordinator.Answer.Failed => ok true
      | coordinator.Answer.Waiting __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize __self_0
          __arg1_0
  else ok false

/-- Trait implementation: [rime_earned::coordinator::{impl core::cmp::PartialEq<rime_earned::coordinator::Answer> for rime_earned::coordinator::Answer}]
    Source: 'rime-earned/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Answer.Insts.CoreCmpPartialEqAnswer : core.cmp.PartialEq
  coordinator.Answer coordinator.Answer := {
  eq := coordinator.Answer.Insts.CoreCmpPartialEqAnswer.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Answer.Insts.CoreCmpPartialEqAnswer
}

/-- [rime_earned::coordinator::{impl core::cmp::Eq for rime_earned::coordinator::Answer}::assert_fields_are_eq]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Answer.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Answer) : Result Unit := do
  ok ()

/-- Trait implementation: [rime_earned::coordinator::{impl core::cmp::Eq for rime_earned::coordinator::Answer}]
    Source: 'rime-earned/src/coordinator.rs' -/
@[reducible]
def _root_.rime_earned.coordinator.Answer.Insts.CoreCmpEq : core.cmp.Eq coordinator.Answer := {
  partialEqInst := coordinator.Answer.Insts.CoreCmpPartialEqAnswer
  assert_fields_are_eq :=
    coordinator.Answer.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [rime_earned::coordinator::{impl core::fmt::Debug for rime_earned::coordinator::Answer}::fmt]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Answer.Insts.CoreFmtDebug.fmt
  (self : coordinator.Answer) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | coordinator.Answer.Signed __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec core.fmt.DebugU8))
        __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Signed") __self_01
  | coordinator.Answer.Failed =>
    core.fmt.Formatter.write_str f (Rust.toStr "Failed")
  | coordinator.Answer.Waiting __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec core.fmt.DebugUsize))
        __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Waiting") __self_01

/-- Trait implementation: [rime_earned::coordinator::{impl core::fmt::Debug for rime_earned::coordinator::Answer}]
    Source: 'rime-earned/src/coordinator.rs' -/
@[reducible]
def _root_.rime_earned.coordinator.Answer.Insts.CoreFmtDebug : core.fmt.Debug coordinator.Answer
  := {
  fmt := coordinator.Answer.Insts.CoreFmtDebug.fmt
}

/-- [rime_earned::coordinator::echoed]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.echoed
  (echo : Array Std.U8 16#usize) (reply : Slice Std.U8) : Result Bool := do
  let i := Slice.len reply
  if i >= wire.ECHO
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
        { «end» := wire.ECHO }
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s echo
  else ok false

/-- [rime_earned::coordinator::bodies]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.bodies_loop.body
  (echoes : Slice (Array Std.U8 16#usize))
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, all))
  | some l =>
    let a ← Slice.index_usize echoes l
    let v ← Slice.index_usize replies l
    let s := alloc.vec.Vec.deref v
    let b ← coordinator.echoed a s
    if all && b
    then
      let v1 ← Slice.index_usize replies l
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) v1 { start := wire.ECHO }
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      let out1 ← alloc.vec.Vec.push out v2
      ok (cont (iter1, out1, true))
    else ok (cont (iter1, out, false))

/-- [rime_earned::coordinator::bodies]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.bodies_loop
  (iter : core.ops.range.Range Std.Usize)
  (echoes : Slice (Array Std.U8 16#usize))
  (replies : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (all : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, out1, all1) => coordinator.bodies_loop.body echoes replies
      iter1 out1 all1)
    (iter, out, all)

/-- [rime_earned::coordinator::bodies]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.bodies
  (echoes : Slice (Array Std.U8 16#usize))
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← coordinator.present replies
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len replies
    let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
    let i1 := Slice.len replies
    let (out1, all) ←
      coordinator.bodies_loop { start := 0#usize, «end» := i1 } echoes replies
        out true
    if all
    then ok (core.result.Result.Ok out1)
    else ok (core.result.Result.Err Abort.Stale)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [rime_earned::coordinator::misfit]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.misfit_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (failed : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done failed)
  | some l =>
    if failed = 0#usize
    then
      let v ← Slice.index_usize replies l
      let i := alloc.vec.Vec.len v
      if i != len
      then let failed1 ← l + 1#usize
           ok (cont (iter1, failed1))
      else ok (cont (iter1, failed))
    else ok (cont (iter1, failed))

/-- [rime_earned::coordinator::misfit]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.misfit_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (failed : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, failed1) => coordinator.misfit_loop.body replies len iter1
      failed1)
    (iter, failed)

/-- [rime_earned::coordinator::misfit]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.misfit
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len replies
  coordinator.misfit_loop { start := 0#usize, «end» := i } replies len 0#usize

/-- [rime_earned::coordinator::require]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.require
  (signers : Slice Std.U16) (failed : Std.Usize) :
  Result (core.result.Result Unit Abort)
  := do
  if failed = 0#usize
  then ok (core.result.Result.Ok ())
  else
    let i ← failed - 1#usize
    let i1 ← Slice.index_usize signers i
    ok (core.result.Result.Err (Abort.Party i1))

/-- [rime_earned::coordinator::concat]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.concat_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v ← Slice.index_usize replies l
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := len }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime_earned::coordinator::concat]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.concat_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.concat_loop.body replies len iter1 out1)
    (iter, out)

/-- [rime_earned::coordinator::concat]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.concat
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len replies
  coordinator.concat_loop { start := 0#usize, «end» := i } replies len
    (alloc.vec.Vec.new Std.U8)

/-- [rime_earned::coordinator::add_mod]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.add_mod_loop.body
  (x : Slice Std.U16) (modulus : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let i ← Slice.index_usize sum p
    let i1 ← lift (core.convert.num.FromU32U16.from i)
    let i2 ← Slice.index_usize x p
    let i3 ← lift (core.convert.num.FromU32U16.from i2)
    let i4 ← i1 + i3
    let i5 ← i4 % modulus
    let i6 ← lift (UScalar.cast .U16 i5)
    let s ← Slice.update sum p i6
    ok (cont (iter1, s))

/-- [rime_earned::coordinator::add_mod]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.add_mod_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U16)
  (modulus : Std.U32) (sum : Slice Std.U16) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, sum1) => coordinator.add_mod_loop.body x modulus iter1 sum1)
    (iter, sum)

/-- [rime_earned::coordinator::add_mod]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.add_mod
  (x : Slice Std.U16) (modulus : Std.U32) (sum : Slice Std.U16) :
  Result (Slice Std.U16)
  := do
  let i := Slice.len sum
  coordinator.add_mod_loop { start := 0#usize, «end» := i } x modulus sum

/-- [rime_earned::coordinator::add_coarse]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.add_coarse_loop.body
  (row : params.Row) (x : Slice Std.U16) (places : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let i ← Slice.index_usize sum p
    let i1 ← lift (core.convert.num.FromU32U16.from i)
    let i2 ← Slice.index_usize x p
    let i3 ← lift (core.convert.num.FromU32U16.from i2)
    let i4 ← i1 + i3
    let i5 ← p % places
    let i6 ← params.Row.steps row i5
    let i7 ← 16#u32 * i6
    let i8 ← i4 % i7
    let i9 ← lift (UScalar.cast .U16 i8)
    let s ← Slice.update sum p i9
    ok (cont (iter1, s))

/-- [rime_earned::coordinator::add_coarse]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.add_coarse_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (x : Slice Std.U16) (sum : Slice Std.U16) (places : Std.Usize) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, sum1) => coordinator.add_coarse_loop.body row x places iter1
      sum1)
    (iter, sum)

/-- [rime_earned::coordinator::add_coarse]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.add_coarse
  (row : params.Row) (x : Slice Std.U16) (sum : Slice Std.U16) :
  Result (Slice Std.U16)
  := do
  let places ← params.Row.places row
  let i := Slice.len sum
  coordinator.add_coarse_loop { start := 0#usize, «end» := i } row x sum places

/-- [rime_earned::coordinator::add_commit]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.add_commit
  (g : group.Group) (b : Slice Std.U8) (sums : Slice Std.U16) :
  Result (Bool × (Slice Std.U16))
  := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
      { start := view.PAIR }
  let r ← session.take_sums g.row s
  match r with
  | core.result.Result.Ok v =>
    let s1 := alloc.vec.Vec.deref v
    let sums1 ← coordinator.add_coarse g.row s1 sums
    ok (true, sums1)
  | core.result.Result.Err _ => ok (false, sums)

/-- [rime_earned::coordinator::add_refined]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.add_refined
  (g : group.Group) (b : Slice Std.U8) (x : Option coordinator.Attempt) :
  Result (Bool × (Option coordinator.Attempt))
  := do
  let r ← pack.take_fine g.row b
  match r with
  | core.result.Result.Ok v =>
    match x with
    | none => ok (true, none)
    | some x1 =>
      let s := alloc.vec.Vec.deref v
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x1.sum)
      let s2 ← coordinator.add_mod s g.row.fine s1
      let v1 := deref_mut_back s2
      ok (true, some { x1 with sum := v1 })
  | core.result.Result.Err _ => ok (false, x)

/-- [rime_earned::coordinator::unframed]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.unframed_loop.body
  (row : params.Row) (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (failed : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done failed)
  | some l =>
    if failed = 0#usize
    then
      let v ← Slice.index_usize replies l
      let s := alloc.vec.Vec.deref v
      let b ← respond.framed row s
      if b
      then ok (cont (iter1, failed))
      else let failed1 ← l + 1#usize
           ok (cont (iter1, failed1))
    else ok (cont (iter1, failed))

/-- [rime_earned::coordinator::unframed]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.unframed_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (replies : Slice (alloc.vec.Vec Std.U8)) (failed : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, failed1) => coordinator.unframed_loop.body row replies iter1
      failed1)
    (iter, failed)

/-- [rime_earned::coordinator::unframed]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.unframed
  (row : params.Row) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result Std.Usize
  := do
  let i := Slice.len replies
  coordinator.unframed_loop { start := 0#usize, «end» := i } row replies
    0#usize

/-- [rime_earned::coordinator::tags_for]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.tags_for_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (tag : Std.Usize) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    if b != a
    then
      let i ← lift (core.convert.num.FromUsizeBool.from (a > b))
      let i1 ← a - i
      let i2 ← tag * i1
      let «at» ← view.SEED + i2
      let v ← Slice.index_usize replies b
      let i3 ← «at» + tag
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v { start := «at», «end» := i3 }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_earned::coordinator::tags_for]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.tags_for_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (tag : Std.Usize) (a : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.tags_for_loop.body replies tag a iter1
      out1)
    (iter, out)

/-- [rime_earned::coordinator::tags_for]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.tags_for
  (replies : Slice (alloc.vec.Vec Std.U8)) (tag : Std.Usize) (a : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len replies
  coordinator.tags_for_loop { start := 0#usize, «end» := i } replies tag a
    (alloc.vec.Vec.new Std.U8)

/-- [rime_earned::coordinator::waits]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.waits_loop.body
  (requests : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 16#usize))) (alloc.vec.Vec (Array Std.U8 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v ← Slice.index_usize requests l
    let s := alloc.vec.Vec.deref v
    let a ← wire.wait s
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [rime_earned::coordinator::waits]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.waits_loop
  (iter : core.ops.range.Range Std.Usize)
  (requests : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (Array Std.U8 16#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 16#usize))
  := do
  loop
    (fun (iter1, out1) => coordinator.waits_loop.body requests iter1 out1)
    (iter, out)

/-- [rime_earned::coordinator::waits]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.waits
  (requests : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (Array Std.U8 16#usize))
  := do
  let i := Slice.len requests
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 16#usize) i
  let i1 := Slice.len requests
  coordinator.waits_loop { start := 0#usize, «end» := i1 } requests out

/-- [rime_earned::coordinator::{rime_earned::coordinator::Coordinator}::new]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Coordinator.new
  (g : group.Group) (file1 : file.File) :
  Result (core.result.Result coordinator.Coordinator Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 file1.gid g.gid
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let steering ← steer.Steering.new g file1
    ok (core.result.Result.Ok { g, file := file1, steering })

/-- [rime_earned::coordinator::{rime_earned::coordinator::Coordinator}::group]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Coordinator.group
  (self : coordinator.Coordinator) : Result group.Group := do
  ok self.g

/-- [rime_earned::coordinator::{rime_earned::coordinator::Coordinator}::file]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Coordinator.impl.file
  (self : coordinator.Coordinator) : Result file.File := do
  ok self.file

/-- [rime_earned::coordinator::{rime_earned::coordinator::Coordinator}::refill]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Coordinator.refill
  (self : coordinator.Coordinator) : Result Std.Usize := do
  let i ← lift (UScalar.cast .U64 self.g.row.k)
  let i1 ← core.num.U64.div_ceil self.g.row.price i
  ok (UScalar.cast .Usize i1)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::expect]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.expect_loop.body
  (requests : Slice (alloc.vec.Vec Std.U8)) (x : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 16#usize))) (alloc.vec.Vec (Array Std.U8 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some l =>
    let v1 ← Slice.index_usize requests l
    let s := alloc.vec.Vec.deref v1
    let a ← wire.echo s x
    let v2 ← alloc.vec.Vec.push v a
    ok (cont (iter1, v2))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::expect]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.expect_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 16#usize))
  (requests : Slice (alloc.vec.Vec Std.U8)) (x : Slice Std.U8) :
  Result (alloc.vec.Vec (Array Std.U8 16#usize))
  := do
  loop
    (fun (iter1, v1) => coordinator.Session.expect_loop.body requests x iter1
      v1)
    (iter, v)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::expect]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.expect
  (self : coordinator.Session) (requests : Slice (alloc.vec.Vec Std.U8))
  (x : Slice Std.U8) :
  Result coordinator.Session
  := do
  let i := Slice.len requests
  let v := alloc.vec.Vec.with_capacity (Array Std.U8 16#usize) i
  let i1 := Slice.len requests
  let v1 ←
    coordinator.Session.expect_loop { start := 0#usize, «end» := i1 } v
      requests x
  ok { self with echoes := v1 }

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::requests]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.requests_loop.body
  (i : Std.U16) (v : alloc.vec.Vec Std.U8) (step : Std.U8)
  (gid : Array Std.U8 64#usize) (body : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (Array Std.U8 32#usize))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (Array Std.U8 32#usize)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    ((capped.wipe.Wiped (Array Std.U8 32#usize)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, out))
  | some l =>
    let «name» ←
      if step = wire.COMMIT
      then
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) gid ()
      else
        do
        let i1 ← view.PAIR * l
        let i2 ← view.PAIR * l
        let i3 ← i2 + 64#usize
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v { start := i1, «end» := i3 }
    let a ← wire.fresh w i l
    let v1 ← wire.request step «name» a body
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, w, out1))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::requests]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.requests_loop
  (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (Array Std.U8 32#usize)) (i : Std.U16)
  (v : alloc.vec.Vec Std.U8) (step : Std.U8) (gid : Array Std.U8 64#usize)
  (body : Slice Std.U8) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((capped.wipe.Wiped (Array Std.U8 32#usize)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, w1, out1) => coordinator.Session.requests_loop.body i v step
      gid body iter1 w1 out1)
    (iter, w, out)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::requests]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.requests
  (self : coordinator.Session) (step : Std.U8) (gid : Array Std.U8 64#usize)
  (body : Slice Std.U8) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Session)
  := do
  let i := alloc.vec.Vec.len self.signers
  let (w, out) ←
    coordinator.Session.requests_loop { start := 0#usize, «end» := i }
      self.seed self.rounds self.list step gid body (alloc.vec.Vec.new
      (alloc.vec.Vec Std.U8))
  let i1 ← self.rounds + 1#u16
  ok (out, { self with seed := w, rounds := i1 })

/-- [rime_earned::coordinator::{rime_earned::coordinator::Coordinator}::begin]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Coordinator.begin
  (self : coordinator.Coordinator) (set : Std.U64)
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result (coordinator.Session × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  let signers ← view.members self.g.row set
  let b ← view.quorum self.g.row set
  if b
  then
    let a := Array.repeat 32#usize 0#u8
    let s ← lift (Array.to_slice fresh)
    let s1 ← lift (Array.to_slice a)
    let b1 ← capped.wipe.same s s1
    if b1
    then ok (core.result.Result.Err Abort.Refused)
    else
      let s2 ← lift (Array.to_slice fresh)
      let w ← capped.wipe.cut 32#usize s2 0#usize
      let a1 := Array.repeat 64#usize 0#u8
      let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let (requests, s4) ←
        coordinator.Session.requests
          {
            fd := self.file.fd,
            stage := coordinator.Stage.Commit,
            set,
            signers,
            seed := w,
            rounds := 0#u16,
            echoes := (alloc.vec.Vec.new (Array Std.U8 16#usize)),
            commits := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
            list := (alloc.vec.Vec.new Std.U8),
            vw := a1,
            sums := (alloc.vec.Vec.new Std.U16),
            low_seeds := (alloc.vec.Vec.new Std.U8),
            high_seeds := (alloc.vec.Vec.new Std.U8),
            attempts := (alloc.vec.Vec.new (Option coordinator.Attempt)),
            ctx := (alloc.vec.Vec.new Std.U8),
            msg := (alloc.vec.Vec.new Std.U8),
            asked := 0#usize,
            asks := 0#usize,
            last := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
            waits := (alloc.vec.Vec.new (Array Std.U8 16#usize)),
            given := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
          } wire.COMMIT self.g.gid s3
      let s5 := alloc.vec.Vec.deref requests
      let s6 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let s7 ← coordinator.Session.expect s4 s5 s6
      ok (core.result.Result.Ok (s7, requests))
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::is_wait]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.is_wait
  (self : coordinator.Session) (place : Std.Usize) (reply : Slice Std.U8) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.waits
  if place < i
  then
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        16#usize)) self.waits place
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 reply a
  else ok false

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::answers]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.answers
  (self : coordinator.Session) (place : Std.Usize) (reply : Slice Std.U8) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.echoes
  if place < i
  then
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        16#usize)) self.echoes place
    let b ← coordinator.echoed a reply
    if b
    then ok true
    else
      let b1 ←
        coordinator.Stage.Insts.CoreCmpPartialEqStage.eq self.stage
          coordinator.Stage.Respond
      if b1
      then coordinator.Session.is_wait self place reply
      else ok false
  else ok false

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::advance]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.advance
  (self : coordinator.Session) (c : coordinator.Coordinator)
  («from» : coordinator.Stage) («to» : coordinator.Stage) (replies : Std.Usize)
  :
  Result ((core.result.Result Unit Abort) × coordinator.Session)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.fd
      c.file.fd
  if b
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    let b1 ←
      core.cmp.PartialEq.ne.trait_default
        coordinator.Stage.Insts.CoreCmpPartialEqStage self.stage «from»
    if b1
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      let i := alloc.vec.Vec.len self.signers
      if replies != i
      then ok (core.result.Result.Err Abort.Refused, self)
      else ok (core.result.Result.Ok (), { self with stage := «to» })

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::playing]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.playing_loop.body
  (v : alloc.vec.Vec (Option coordinator.Attempt))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        coordinator.Attempt)) v j
    let b := core.option.Option.is_some o1
    let out1 ← alloc.vec.Vec.push out b
    ok (cont (iter1, out1))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::playing]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.playing_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option coordinator.Attempt)) (out : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, out1) => coordinator.Session.playing_loop.body v iter1 out1)
    (iter, out)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::playing]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.playing
  (self : coordinator.Session) : Result (alloc.vec.Vec Bool) := do
  let i := alloc.vec.Vec.len self.attempts
  coordinator.Session.playing_loop { start := 0#usize, «end» := i }
    self.attempts (alloc.vec.Vec.new Bool)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::signers]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.impl.signers
  (self : coordinator.Session) : Result (Slice Std.U16) := do
  ok (alloc.vec.Vec.deref self.signers)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::handle]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.handle
  (self : coordinator.Session) (place : Std.Usize) :
  Result (Option (Array Std.U8 64#usize))
  := do
  let i := alloc.vec.Vec.len self.list
  let i1 ← i / view.PAIR
  if place < i1
  then
    let s := alloc.vec.Vec.deref self.list
    let i2 ← view.PAIR * place
    let a ← pack.digest_at s i2
    ok (some a)
  else ok none

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::in_play]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.in_play
  (self : coordinator.Session) : Result Std.Usize := do
  let v ← coordinator.Session.playing self
  let s := alloc.vec.Vec.deref v
  pack.ones s

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::committed]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.committed_loop0.body
  (val : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (g : group.Group)
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec Std.U16)
  (failed : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16) × Std.Usize) ((alloc.vec.Vec Std.U16) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, failed))
  | some l =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) val l
    let s := alloc.vec.Vec.deref v
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let (b, s2) ← coordinator.add_commit g s s1
    if b
    then let sums1 := deref_mut_back s2
         ok (cont (iter1, sums1, failed))
    else
      if failed = 0#usize
      then
        let failed1 ← l + 1#usize
        let sums1 := deref_mut_back s2
        ok (cont (iter1, sums1, failed1))
      else let sums1 := deref_mut_back s2
           ok (cont (iter1, sums1, failed))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::committed]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.committed_loop0
  (iter : core.ops.range.Range Std.Usize)
  (val : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (g : group.Group)
  (sums : alloc.vec.Vec Std.U16) (failed : Std.Usize) :
  Result ((alloc.vec.Vec Std.U16) × Std.Usize)
  := do
  loop
    (fun (iter1, sums1, failed1) => coordinator.Session.committed_loop0.body
      val g iter1 sums1 failed1)
    (iter, sums, failed)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::committed]: loop body 1:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.committed_loop1.body
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64)
  (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (places : Std.Usize) (sums : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (sent : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sent)
  | some j =>
    let i47 ← places * j
    let i48 ← j + 1#usize
    let i49 ← places * i48
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)
        sums { start := i47, «end» := i49 }
    let sent1 ←
      pack.put_coarse sent
        {
          number := i,
          kind := k,
          set := s,
          t := i1,
          n := i2,
          h := i3,
          b1 := i4,
          bw := i5,
          ba := i6,
          bb := i7,
          l0 := i8,
          l := i9,
          ratio := i10,
          fine := i11,
          m := i12,
          hw := i13,
          ha := i14,
          hb := i15,
          cw := i16,
          ca := i17,
          cb := i18,
          d0 := i19,
          cap := i20,
          s0 := i21,
          ng := i22,
          nk := i23,
          listed := i24,
          peak := i25,
          squares := i26,
          k := i27,
          price := i28,
          ceiling := i29,
          lm := i30,
          x1 := i31,
          x2 := i32,
          p1 := i33,
          p2 := i34,
          gam := i35,
          nb1 := i36,
          nb2 := i37,
          chi := i38,
          a1 := i39,
          a2 := i40,
          nr := i41,
          fm := i42,
          fe := i43,
          nc := i44,
          lv := i45,
          dl := i46,
          counts := v,
          sizes := v1
        } s1
    ok (cont (iter1, sent1))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::committed]: loop 1:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.committed_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.U8) (k : params.Kind)
  (s : mldsa.params.Set) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32)
  (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U32) (i12 : Std.Usize)
  (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize) (i16 : Std.U64)
  (i17 : Std.U64) (i18 : Std.U64) (i19 : Std.U32) (i20 : Std.U32)
  (i21 : Std.U32) (i22 : Std.Usize) (i23 : Std.Usize) (i24 : Std.Usize)
  (i25 : Std.U32) (i26 : Std.U32) (i27 : Std.Usize) (i28 : Std.U64)
  (i29 : Std.U64) (i30 : Std.U64) (i31 : Std.U64) (i32 : Std.U64)
  (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U32)
  (i37 : Std.U32) (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U64)
  (i41 : Std.U64) (i42 : Std.U64) (i43 : Std.U32) (i44 : Std.U64)
  (i45 : Std.U64) (i46 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec params.Size) (places : Std.Usize)
  (sums : alloc.vec.Vec Std.U16) (sent : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, sent1) => coordinator.Session.committed_loop1.body i k s i1 i2
      i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22
      i23 i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40
      i41 i42 i43 i44 i45 i46 v v1 places sums iter1 sent1)
    (iter, sent)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::committed]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.committed
  (self : coordinator.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (coordinator.Session × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  let i := Slice.len replies
  let (r, self1) ←
    coordinator.Session.advance self c coordinator.Stage.Commit
      coordinator.Stage.Open i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let g ← coordinator.Coordinator.group c
    let s := alloc.vec.Vec.deref self1.echoes
    let r1 ← coordinator.bodies s replies
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 := alloc.vec.Vec.deref self1.signers
      let s2 := alloc.vec.Vec.deref val
      let i1 ← pack.coarse_len c.g.row
      let i2 ← c.g.row.k * i1
      let i3 ← view.PAIR + i2
      let i4 ← coordinator.misfit s2 i3
      let r2 ← coordinator.require s1 i4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let places ← params.Row.places c.g.row
        let i5 ← places * c.g.row.k
        let sums ← alloc.vec.from_elem core.clone.CloneU16 0#u16 i5
        let (sums1, failed) ←
          coordinator.Session.committed_loop0
            { start := 0#usize, «end» := c.g.row.t } val g sums 0#usize
        let s3 := alloc.vec.Vec.deref self1.signers
        let r3 ← coordinator.require s3 failed
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let sent ←
            coordinator.Session.committed_loop1
              { start := 0#usize, «end» := c.g.row.k } c.g.row.number
              c.g.row.kind c.g.row.set c.g.row.t c.g.row.n c.g.row.h 
              c.g.row.b1 c.g.row.bw c.g.row.ba c.g.row.bb c.g.row.l0 
              c.g.row.l c.g.row.ratio c.g.row.fine c.g.row.m c.g.row.hw
              c.g.row.ha c.g.row.hb c.g.row.cw c.g.row.ca c.g.row.cb 
              c.g.row.d0 c.g.row.cap c.g.row.s0 c.g.row.ng c.g.row.nk
              c.g.row.listed c.g.row.peak c.g.row.squares c.g.row.k
              c.g.row.price c.g.row.ceiling c.g.row.lm c.g.row.x1 c.g.row.x2
              c.g.row.p1 c.g.row.p2 c.g.row.gam c.g.row.nb1 c.g.row.nb2
              c.g.row.chi c.g.row.a1 c.g.row.a2 c.g.row.nr c.g.row.fm
              c.g.row.fe c.g.row.nc c.g.row.lv c.g.row.dl c.g.row.counts
              c.g.row.sizes places sums1 (alloc.vec.Vec.new Std.U8)
          let s4 := alloc.vec.Vec.deref val
          let v ← coordinator.concat s4 view.PAIR
          let s5 := alloc.vec.Vec.deref v
          let s6 := alloc.vec.Vec.deref sent
          let a ← view.first g self1.fd self1.set s5 s6
          let s7 ← lift (Array.to_slice self1.fd)
          let a1 ← lift (core.num.U64.to_le_bytes self1.set)
          let i6 ← params.Row.set_len c.g.row
          let s8 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
              { «end» := i6 }
          let named ← pack.join s7 s8
          let s9 := alloc.vec.Vec.deref named
          let s10 := alloc.vec.Vec.deref v
          let v1 ← pack.join s9 s10
          let s11 := alloc.vec.Vec.deref v1
          let s12 := alloc.vec.Vec.deref sent
          let v2 ← pack.join s11 s12
          let s13 := alloc.vec.Vec.deref v2
          let (requests, self2) ←
            coordinator.Session.requests
              { self1 with commits := val, list := v, vw := a, sums := sums1 }
              wire.OPEN g.gid s13
          let s14 := alloc.vec.Vec.deref requests
          let s15 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let self3 ← coordinator.Session.expect self2 s14 s15
          ok (core.result.Result.Ok (self3, requests))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
            (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
      (core.convert.FromSame Abort) residual

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::steer]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.steer
  (self : coordinator.Session) (c : coordinator.Coordinator) (j : Std.Usize) :
  Result (Option coordinator.Attempt)
  := do
  let g ← coordinator.Coordinator.group c
  let count ← params.Row.places c.g.row
  let i ← count * j
  let i1 ← j + 1#usize
  let i2 ← count * i1
  let base ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)
      self.sums { start := i, «end» := i2 }
  let o ← steer.Steering.steer c.steering g c.file base
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let offset ← file.File.off c.file g val base
    let b ← file.serves g base offset
    if b
    then
      let s := alloc.vec.Vec.deref self.low_seeds
      let i3 ← lift (UScalar.cast .U16 j)
      let s1 := alloc.vec.Vec.deref offset.o
      let o1 ← view.places g.row self.vw s i3 base s1
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i4 ← params.Row.refined g.row
        let v ← alloc.vec.from_elem core.clone.CloneU16 0#u16 i4
        let a := Array.repeat 6#usize 0#u8
        ok (some
          {
            index := val,
            offset,
            places := val1,
            sum := v,
            pick := none,
            _fill := a
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          coordinator.Attempt residual
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      coordinator.Attempt residual

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::opened]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.opened_loop.body
  (a : Array Std.U8 64#usize) (s : coordinator.Stage) (i : Std.U64)
  (v : alloc.vec.Vec Std.U16) (w : capped.wipe.Wiped (Array Std.U8 32#usize))
  (i1 : Std.U16) (v1 : alloc.vec.Vec (Array Std.U8 16#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (val : alloc.vec.Vec Std.U16)
  (v4 : alloc.vec.Vec Std.U8) (v5 : alloc.vec.Vec Std.U8)
  (v6 : alloc.vec.Vec Std.U8) (v7 : alloc.vec.Vec Std.U8) (i2 : Std.Usize)
  (i3 : Std.Usize) (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v9 : alloc.vec.Vec (Array Std.U8 16#usize))
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i4 : Std.U8) (k : params.Kind)
  (s1 : mldsa.params.Set) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (i8 : Std.U64) (i9 : Std.U64) (i10 : Std.U64) (i11 : Std.U64) (i12 : Std.U32)
  (i13 : Std.U32) (i14 : Std.U32) (i15 : Std.U32) (i16 : Std.Usize)
  (i17 : Std.Usize) (i18 : Std.Usize) (i19 : Std.Usize) (i20 : Std.U64)
  (i21 : Std.U64) (i22 : Std.U64) (i23 : Std.U32) (i24 : Std.U32)
  (i25 : Std.U32) (i26 : Std.Usize) (i27 : Std.Usize) (i28 : Std.Usize)
  (i29 : Std.U32) (i30 : Std.U32) (i31 : Std.Usize) (i32 : Std.U64)
  (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U64)
  (i37 : Std.U64) (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U32)
  (i41 : Std.U32) (i42 : Std.U64) (i43 : Std.U64) (i44 : Std.U64)
  (i45 : Std.U64) (i46 : Std.U64) (i47 : Std.U32) (i48 : Std.U64)
  (i49 : Std.U64) (i50 : Std.U64) (v11 : alloc.vec.Vec Std.U64)
  (v12 : alloc.vec.Vec params.Size) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (v13 : alloc.vec.Vec (Array Std.U32 256#usize)) (v14 : alloc.vec.Vec Std.U8)
  (a4 : Array Std.U8 64#usize) (v15 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v16 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a5 : admit.Admit) (v17 : alloc.vec.Vec Std.U16)
  (i51 : Std.U64) (f : file.File) (s2 : steer.Steering)
  (iter : core.ops.range.Range Std.Usize)
  (v18 : alloc.vec.Vec (Option coordinator.Attempt))
  (offsets : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option coordinator.Attempt)) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec
    (Option coordinator.Attempt)) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v18, offsets))
  | some j =>
    let x ←
      coordinator.Session.steer
        {
          fd := a,
          stage := s,
          set := i,
          signers := v,
          seed := w,
          rounds := i1,
          echoes := v1,
          commits := v2,
          list := v3,
          vw := a1,
          sums := val,
          low_seeds := v4,
          high_seeds := v5,
          attempts := v18,
          ctx := v6,
          msg := v7,
          asked := i2,
          asks := i3,
          last := v8,
          waits := v9,
          given := v10
        }
        {
          g :=
            {
              row :=
                {
                  number := i4,
                  kind := k,
                  set := s1,
                  t := i5,
                  n := i6,
                  h := i7,
                  b1 := i8,
                  bw := i9,
                  ba := i10,
                  bb := i11,
                  l0 := i12,
                  l := i13,
                  ratio := i14,
                  fine := i15,
                  m := i16,
                  hw := i17,
                  ha := i18,
                  hb := i19,
                  cw := i20,
                  ca := i21,
                  cb := i22,
                  d0 := i23,
                  cap := i24,
                  s0 := i25,
                  ng := i26,
                  nk := i27,
                  listed := i28,
                  peak := i29,
                  squares := i30,
                  k := i31,
                  price := i32,
                  ceiling := i33,
                  lm := i34,
                  x1 := i35,
                  x2 := i36,
                  p1 := i37,
                  p2 := i38,
                  gam := i39,
                  nb1 := i40,
                  nb2 := i41,
                  chi := i42,
                  a1 := i43,
                  a2 := i44,
                  nr := i45,
                  fm := i46,
                  fe := i47,
                  nc := i48,
                  lv := i49,
                  dl := i50,
                  counts := v11,
                  sizes := v12
                },
              did := a2,
              gid := a3,
              a := m,
              a1 := v13,
              pk := v14,
              tr := a4,
              low := v15,
              images := v16,
              «public» := pk,
              wide := g,
              coarse := g1,
              fine := g2,
              first := p,
              tables := t,
              admit := a5,
              moves := v17,
              «seal» := i51
            },
          file := f,
          steering := s2
        } j
    let (offsets1, x1) ←
      match x with
      | none => ok (offsets, none)
      | some x2 =>
        do
        let a6 ← lift (core.num.U16.to_le_bytes x2.index)
        let s3 ← lift (Array.to_slice a6)
        let offsets2 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 offsets s3
        ok (offsets2, x)
    let v19 ← alloc.vec.Vec.push v18 x1
    ok (cont (iter1, v19, offsets1))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::opened]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.opened_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (s : coordinator.Stage) (i : Std.U64) (v : alloc.vec.Vec Std.U16)
  (w : capped.wipe.Wiped (Array Std.U8 32#usize)) (i1 : Std.U16)
  (v1 : alloc.vec.Vec (Array Std.U8 16#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (val : alloc.vec.Vec Std.U16)
  (v4 : alloc.vec.Vec Std.U8) (v5 : alloc.vec.Vec Std.U8)
  (v6 : alloc.vec.Vec (Option coordinator.Attempt)) (v7 : alloc.vec.Vec Std.U8)
  (v8 : alloc.vec.Vec Std.U8) (i2 : Std.Usize) (i3 : Std.Usize)
  (v9 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v10 : alloc.vec.Vec (Array Std.U8 16#usize))
  (v11 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i4 : Std.U8) (k : params.Kind)
  (s1 : mldsa.params.Set) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (i8 : Std.U64) (i9 : Std.U64) (i10 : Std.U64) (i11 : Std.U64) (i12 : Std.U32)
  (i13 : Std.U32) (i14 : Std.U32) (i15 : Std.U32) (i16 : Std.Usize)
  (i17 : Std.Usize) (i18 : Std.Usize) (i19 : Std.Usize) (i20 : Std.U64)
  (i21 : Std.U64) (i22 : Std.U64) (i23 : Std.U32) (i24 : Std.U32)
  (i25 : Std.U32) (i26 : Std.Usize) (i27 : Std.Usize) (i28 : Std.Usize)
  (i29 : Std.U32) (i30 : Std.U32) (i31 : Std.Usize) (i32 : Std.U64)
  (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U64)
  (i37 : Std.U64) (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U32)
  (i41 : Std.U32) (i42 : Std.U64) (i43 : Std.U64) (i44 : Std.U64)
  (i45 : Std.U64) (i46 : Std.U64) (i47 : Std.U32) (i48 : Std.U64)
  (i49 : Std.U64) (i50 : Std.U64) (v12 : alloc.vec.Vec Std.U64)
  (v13 : alloc.vec.Vec params.Size) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (v14 : alloc.vec.Vec (Array Std.U32 256#usize)) (v15 : alloc.vec.Vec Std.U8)
  (a4 : Array Std.U8 64#usize) (v16 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v17 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a5 : admit.Admit) (v18 : alloc.vec.Vec Std.U16)
  (i51 : Std.U64) (f : file.File) (s2 : steer.Steering)
  (offsets : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec (Option coordinator.Attempt)) × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, v19, offsets1) => coordinator.Session.opened_loop.body a s i v
      w i1 v1 v2 v3 a1 val v4 v5 v7 v8 i2 i3 v9 v10 v11 i4 k s1 i5 i6 i7 i8 i9
      i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25 i26 i27
      i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41 i42 i43 i44 i45
      i46 i47 i48 i49 i50 v12 v13 a2 a3 m v14 v15 a4 v16 v17 pk g g1 g2 p t a5
      v18 i51 f s2 iter1 v19 offsets1)
    (iter, v6, offsets)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::opened]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.opened
  (self : coordinator.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (coordinator.Session × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  let i := Slice.len replies
  let (r, self1) ←
    coordinator.Session.advance self c coordinator.Stage.Open
      coordinator.Stage.Refine i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref self1.echoes
    let r1 ← coordinator.bodies s replies
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 := alloc.vec.Vec.deref self1.signers
      let s2 := alloc.vec.Vec.deref val
      let i1 ← coordinator.misfit s2 view.SEED
      let r2 ← coordinator.require s1 i1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s3 := alloc.vec.Vec.deref val
        let v ← coordinator.concat s3 view.SEED
        let s4 := alloc.vec.Vec.deref self1.signers
        let s5 := alloc.vec.Vec.deref self1.list
        let s6 := alloc.vec.Vec.deref v
        let s7 := alloc.vec.Vec.deref self1.sums
        let r3 ← view.unpadded c.g s4 s5 s6 s7
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (v1, offsets) ←
            coordinator.Session.opened_loop
              { start := 0#usize, «end» := c.g.row.k } self1.fd self1.stage
              self1.set self1.signers self1.seed self1.rounds self1.echoes
              self1.commits self1.list self1.vw val1 v self1.high_seeds
              self1.attempts self1.ctx self1.msg self1.asked self1.asks
              self1.last self1.waits self1.given c.g.row.number c.g.row.kind
              c.g.row.set c.g.row.t c.g.row.n c.g.row.h c.g.row.b1 c.g.row.bw
              c.g.row.ba c.g.row.bb c.g.row.l0 c.g.row.l c.g.row.ratio
              c.g.row.fine c.g.row.m c.g.row.hw c.g.row.ha c.g.row.hb
              c.g.row.cw c.g.row.ca c.g.row.cb c.g.row.d0 c.g.row.cap
              c.g.row.s0 c.g.row.ng c.g.row.nk c.g.row.listed c.g.row.peak
              c.g.row.squares c.g.row.k c.g.row.price c.g.row.ceiling
              c.g.row.lm c.g.row.x1 c.g.row.x2 c.g.row.p1 c.g.row.p2
              c.g.row.gam c.g.row.nb1 c.g.row.nb2 c.g.row.chi c.g.row.a1
              c.g.row.a2 c.g.row.nr c.g.row.fm c.g.row.fe c.g.row.nc 
              c.g.row.lv c.g.row.dl c.g.row.counts c.g.row.sizes c.g.did
              c.g.gid c.g.a c.g.a1 c.g.pk c.g.tr c.g.low c.g.images c.g.public
              c.g.wide c.g.coarse c.g.fine c.g.first c.g.tables c.g.admit
              c.g.moves c.g.seal c.file c.steering (alloc.vec.Vec.new Std.U8)
          let v2 ←
            coordinator.Session.playing
              { self1 with sums := val1, low_seeds := v, attempts := v1 }
          let s8 := alloc.vec.Vec.deref v2
          let named ← pack.put_bits (alloc.vec.Vec.new Std.U8) s8
          let s9 := alloc.vec.Vec.deref v
          let s10 := alloc.vec.Vec.deref named
          let s11 := alloc.vec.Vec.deref offsets
          let a ← view.second c.g.row self1.vw s9 s10 s11
          let s12 := alloc.vec.Vec.deref v
          let s13 := alloc.vec.Vec.deref named
          let v3 ← pack.join s12 s13
          let s14 := alloc.vec.Vec.deref v3
          let s15 := alloc.vec.Vec.deref offsets
          let v4 ← pack.join s14 s15
          let s16 := alloc.vec.Vec.deref v4
          let (requests, self2) ←
            coordinator.Session.requests
              {
                self1
                  with
                  vw := a, sums := val1, low_seeds := v, attempts := v1
              } wire.REFINE c.g.gid s16
          let s17 := alloc.vec.Vec.deref requests
          let s18 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let self3 ← coordinator.Session.expect self2 s17 s18
          ok (core.result.Result.Ok (self3, requests))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
            (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
      (core.convert.FromSame Abort) residual

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::take_refined]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.take_refined_loop.body
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (k1 : Std.Usize) (i27 : Std.U64) (i28 : Std.U64) (i29 : Std.U64)
  (i30 : Std.U64) (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64)
  (i34 : Std.U64) (i35 : Std.U32) (i36 : Std.U32) (i37 : Std.U64)
  (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64)
  (i42 : Std.U32) (i43 : Std.U64) (i44 : Std.U64) (i45 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a3 : admit.Admit) (v6 : alloc.vec.Vec Std.U16)
  (i46 : Std.U64) (named : Slice Bool) (b : Slice Std.U8) (len : Std.Usize)
  (kept : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Session) («at» : Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Session ×
    Std.Usize × Bool) (Bool × coordinator.Session))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fine, self))
  | some j =>
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) kept j
    if b1
    then
      let b2 ← Slice.index_usize named j
      let (self1, b3) ←
        if b2
        then
          do
          let i47 ← «at» + len
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := «at», «end» := i47 }
          let (o1, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Option coordinator.Attempt)) self.attempts j
          let (b4, o2) ←
            coordinator.add_refined
              {
                row :=
                  {
                    number := i,
                    kind := k,
                    set := s,
                    t := i1,
                    n := i2,
                    h := i3,
                    b1 := i4,
                    bw := i5,
                    ba := i6,
                    bb := i7,
                    l0 := i8,
                    l := i9,
                    ratio := i10,
                    fine := i11,
                    m := i12,
                    hw := i13,
                    ha := i14,
                    hb := i15,
                    cw := i16,
                    ca := i17,
                    cb := i18,
                    d0 := i19,
                    cap := i20,
                    s0 := i21,
                    ng := i22,
                    nk := i23,
                    listed := i24,
                    peak := i25,
                    squares := i26,
                    k := k1,
                    price := i27,
                    ceiling := i28,
                    lm := i29,
                    x1 := i30,
                    x2 := i31,
                    p1 := i32,
                    p2 := i33,
                    gam := i34,
                    nb1 := i35,
                    nb2 := i36,
                    chi := i37,
                    a1 := i38,
                    a2 := i39,
                    nr := i40,
                    fm := i41,
                    fe := i42,
                    nc := i43,
                    lv := i44,
                    dl := i45,
                    counts := v,
                    sizes := v1
                  },
                did := a,
                gid := a1,
                a := m,
                a1 := v2,
                pk := v3,
                tr := a2,
                low := v4,
                images := v5,
                «public» := pk,
                wide := g,
                coarse := g1,
                fine := g2,
                first := p,
                tables := t,
                admit := a3,
                moves := v6,
                «seal» := i46
              } s1 o1
          let v7 := index_mut_back o2
          ok ({ self with attempts := v7 }, b4)
        else ok (self, false)
      let at1 ← «at» + len
      ok (cont (iter1, self1, at1, fine && b3))
    else
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          coordinator.Attempt)) self.attempts j
      let v7 := index_mut_back none
      ok (cont (iter1, { self with attempts := v7 }, «at», fine))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::take_refined]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.take_refined_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Session)
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (k1 : Std.Usize) (i27 : Std.U64) (i28 : Std.U64) (i29 : Std.U64)
  (i30 : Std.U64) (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64)
  (i34 : Std.U64) (i35 : Std.U32) (i36 : Std.U32) (i37 : Std.U64)
  (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64)
  (i42 : Std.U32) (i43 : Std.U64) (i44 : Std.U64) (i45 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a3 : admit.Admit) (v6 : alloc.vec.Vec Std.U16)
  (i46 : Std.U64) (named : Slice Bool) (b : Slice Std.U8) (len : Std.Usize)
  (kept : alloc.vec.Vec Bool) («at» : Std.Usize) (fine : Bool) :
  Result (Bool × coordinator.Session)
  := do
  loop
    (fun (iter1, self1, at1, fine1) =>
      coordinator.Session.take_refined_loop.body i k s i1 i2 i3 i4 i5 i6 i7 i8
      i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25 i26 k1
      i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41 i42 i43 i44
      i45 v v1 a a1 m v2 v3 a2 v4 v5 pk g g1 g2 p t a3 v6 i46 named b len kept
      iter1 self1 at1 fine1)
    (iter, self, «at», fine)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::take_refined]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.take_refined
  (self : coordinator.Session) (g : group.Group) (named : Slice Bool)
  (b : Slice Std.U8) :
  Result (Bool × coordinator.Session)
  := do
  let len ← pack.fine_len g.row
  let i ← pack.bits_len g.row.k
  let i1 := Slice.len b
  let head ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) b { «end» := head }
  let r ← pack.take_bits s g.row.k
  match r with
  | core.result.Result.Ok kept =>
    let i2 := Slice.len b
    let s1 := alloc.vec.Vec.deref kept
    let i3 ← pack.ones s1
    let i4 ← len * i3
    let i5 ← head + i4
    if i2 != i5
    then ok (false, self)
    else
      coordinator.Session.take_refined_loop
        { start := 0#usize, «end» := g.row.k } self g.row.number g.row.kind
        g.row.set g.row.t g.row.n g.row.h g.row.b1 g.row.bw g.row.ba 
        g.row.bb g.row.l0 g.row.l g.row.ratio g.row.fine g.row.m g.row.hw
        g.row.ha g.row.hb g.row.cw g.row.ca g.row.cb g.row.d0 g.row.cap
        g.row.s0 g.row.ng g.row.nk g.row.listed g.row.peak g.row.squares
        g.row.k g.row.price g.row.ceiling g.row.lm g.row.x1 g.row.x2 
        g.row.p1 g.row.p2 g.row.gam g.row.nb1 g.row.nb2 g.row.chi g.row.a1
        g.row.a2 g.row.nr g.row.fm g.row.fe g.row.nc g.row.lv g.row.dl
        g.row.counts g.row.sizes g.did g.gid g.a g.a1 g.pk g.tr g.low 
        g.images g.public g.wide g.coarse g.fine g.first g.tables g.admit
        g.moves g.seal named b len kept head true
  | core.result.Result.Err _ => ok (false, self)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::refined]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.refined_loop.body
  (c : coordinator.Coordinator)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (named : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Session)
  (failed : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Session ×
    Std.Usize) (coordinator.Session × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, failed))
  | some l =>
    let s := alloc.vec.Vec.deref named
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) replies l
    let s1 := alloc.vec.Vec.deref v
    let (b, self1) ← coordinator.Session.take_refined self c.g s s1
    if b
    then ok (cont (iter1, self1, failed))
    else
      if failed = 0#usize
      then let failed1 ← l + 1#usize
           ok (cont (iter1, self1, failed1))
      else ok (cont (iter1, self1, failed))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::refined]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.refined_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Session)
  (c : coordinator.Coordinator)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (named : alloc.vec.Vec Bool)
  (failed : Std.Usize) :
  Result (coordinator.Session × Std.Usize)
  := do
  loop
    (fun (iter1, self1, failed1) => coordinator.Session.refined_loop.body c
      replies named iter1 self1 failed1)
    (iter, self, failed)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::refined]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.refined
  (self : coordinator.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result coordinator.Session Abort)
  := do
  let i := Slice.len replies
  let (r, self1) ←
    coordinator.Session.advance self c coordinator.Stage.Refine
      coordinator.Stage.Ready i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref self1.echoes
    let r1 ← coordinator.bodies s replies
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let named ← coordinator.Session.playing self1
      let i1 := alloc.vec.Vec.len val
      let (self2, failed) ←
        coordinator.Session.refined_loop { start := 0#usize, «end» := i1 }
          self1 c val named 0#usize
      let s1 := alloc.vec.Vec.deref self2.signers
      let r2 ← coordinator.require s1 failed
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok self2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          coordinator.Session (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        coordinator.Session (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      coordinator.Session (core.convert.FromSame Abort) residual

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::reveal]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.reveal_loop.body
  (v : alloc.vec.Vec (Option coordinator.Attempt)) (i : Std.U8)
  (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64)
  (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U32)
  (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize)
  (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64) (i19 : Std.U32)
  (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize) (i23 : Std.Usize)
  (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32) (i27 : Std.Usize)
  (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64) (i31 : Std.U64)
  (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64)
  (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64) (i39 : Std.U64)
  (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64) (i43 : Std.U32)
  (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec params.Size) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        coordinator.Attempt)) v j
    match o1 with
    | none => ok (cont (iter1, sums))
    | some x =>
      let s1 := alloc.vec.Vec.deref x.sum
      let sums1 ←
        pack.put_fine sums
          {
            number := i,
            kind := k,
            set := s,
            t := i1,
            n := i2,
            h := i3,
            b1 := i4,
            bw := i5,
            ba := i6,
            bb := i7,
            l0 := i8,
            l := i9,
            ratio := i10,
            fine := i11,
            m := i12,
            hw := i13,
            ha := i14,
            hb := i15,
            cw := i16,
            ca := i17,
            cb := i18,
            d0 := i19,
            cap := i20,
            s0 := i21,
            ng := i22,
            nk := i23,
            listed := i24,
            peak := i25,
            squares := i26,
            k := i27,
            price := i28,
            ceiling := i29,
            lm := i30,
            x1 := i31,
            x2 := i32,
            p1 := i33,
            p2 := i34,
            gam := i35,
            nb1 := i36,
            nb2 := i37,
            chi := i38,
            a1 := i39,
            a2 := i40,
            nr := i41,
            fm := i42,
            fe := i43,
            nc := i44,
            lv := i45,
            dl := i46,
            counts := v1,
            sizes := v2
          } s1
      ok (cont (iter1, sums1))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::reveal]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.reveal_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option coordinator.Attempt)) (i : Std.U8)
  (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64)
  (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U32)
  (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize)
  (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64) (i19 : Std.U32)
  (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize) (i23 : Std.Usize)
  (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32) (i27 : Std.Usize)
  (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64) (i31 : Std.U64)
  (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64)
  (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64) (i39 : Std.U64)
  (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64) (i43 : Std.U32)
  (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec params.Size) (sums : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, sums1) => coordinator.Session.reveal_loop.body v i k s i1 i2
      i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22
      i23 i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40
      i41 i42 i43 i44 i45 i46 v1 v2 iter1 sums1)
    (iter, sums)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::reveal]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.reveal
  (self : coordinator.Session) (c : coordinator.Coordinator)
  (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (core.result.Result (coordinator.Session × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  let (r, self1) ←
    coordinator.Session.advance self c coordinator.Stage.Ready
      coordinator.Stage.Reveal c.g.row.t
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len ctx
    if i > 255#usize
    then ok (core.result.Result.Err Abort.Refused)
    else
      let v ← coordinator.Session.playing self1
      let s := alloc.vec.Vec.deref v
      let live ← pack.put_bits (alloc.vec.Vec.new Std.U8) s
      let i1 := alloc.vec.Vec.len self1.attempts
      let sums ←
        coordinator.Session.reveal_loop { start := 0#usize, «end» := i1 }
          self1.attempts c.g.row.number c.g.row.kind c.g.row.set c.g.row.t
          c.g.row.n c.g.row.h c.g.row.b1 c.g.row.bw c.g.row.ba c.g.row.bb
          c.g.row.l0 c.g.row.l c.g.row.ratio c.g.row.fine c.g.row.m c.g.row.hw
          c.g.row.ha c.g.row.hb c.g.row.cw c.g.row.ca c.g.row.cb c.g.row.d0
          c.g.row.cap c.g.row.s0 c.g.row.ng c.g.row.nk c.g.row.listed
          c.g.row.peak c.g.row.squares c.g.row.k c.g.row.price c.g.row.ceiling
          c.g.row.lm c.g.row.x1 c.g.row.x2 c.g.row.p1 c.g.row.p2 c.g.row.gam
          c.g.row.nb1 c.g.row.nb2 c.g.row.chi c.g.row.a1 c.g.row.a2 c.g.row.nr
          c.g.row.fm c.g.row.fe c.g.row.nc c.g.row.lv c.g.row.dl c.g.row.counts
          c.g.row.sizes (alloc.vec.Vec.new Std.U8)
      let a ← session.message_hash c.g ctx msg
      let s1 := alloc.vec.Vec.deref live
      let s2 := alloc.vec.Vec.deref sums
      let a1 ← view.third c.g.row self1.vw a s1 s2
      let i2 := Slice.len ctx
      let i3 ← lift (UScalar.cast .U8 i2)
      let sums1 ← alloc.vec.Vec.push sums i3
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 ctx
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 msg
      let s3 := alloc.vec.Vec.deref live
      let s4 := alloc.vec.Vec.deref sums1
      let v3 ← pack.join s3 s4
      let s5 := alloc.vec.Vec.deref v3
      let v4 ← pack.join s5 ctx
      let s6 := alloc.vec.Vec.deref v4
      let v5 ← pack.join s6 msg
      let s7 := alloc.vec.Vec.deref v5
      let (requests, self2) ←
        coordinator.Session.requests
          { self1 with vw := a1, ctx := v1, msg := v2 } wire.REVEAL c.g.gid s7
      let s8 := alloc.vec.Vec.deref requests
      let s9 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let self3 ← coordinator.Session.expect self2 s8 s9
      ok (core.result.Result.Ok (self3, requests))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
      (core.convert.FromSame Abort) residual

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::pick]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.pick
  (self : coordinator.Session) (g : group.Group) (mu : Array Std.U8 64#usize)
  (highs : view.Highs) (j : Std.Usize) :
  Result (Option pick.Pick)
  := do
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      coordinator.Attempt)) self.attempts j
  let o1 ← core.option.Option.as_ref o
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let count ← params.Row.refined g.row
    let places ← params.Row.places g.row
    let i ← places * j
    let i1 ← j + 1#usize
    let i2 ← places * i1
    let base ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)
        self.sums { start := i, «end» := i2 }
    let i3 ← places * j
    let i4 ← j + 1#usize
    let i5 ← places * i4
    let top ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        highs.top { start := i3, «end» := i5 }
    let i6 ← count * j
    let i7 ← j + 1#usize
    let i8 ← count * i7
    let fine ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)
        highs.fine { start := i6, «end» := i8 }
    let s := alloc.vec.Vec.deref val.sum
    let s1 := alloc.vec.Vec.deref val.offset.o
    let a ← pick.point g.row base top s fine val.places s1
    let s2 := alloc.vec.Vec.deref self.high_seeds
    let a1 ← pick.label self.vw s2 j
    let s3 := alloc.vec.Vec.deref a
    let o2 ← pick.pick g mu a1 s3 val.places
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 => ok (some val1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        pick.Pick residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      pick.Pick residual

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::revealed]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.revealed_loop0.body
  (a : Array Std.U8 64#usize) (s : coordinator.Stage) (i : Std.U64)
  (v : alloc.vec.Vec Std.U16) (w : capped.wipe.Wiped (Array Std.U8 32#usize))
  (i1 : Std.U16) (v1 : alloc.vec.Vec (Array Std.U8 16#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U16)
  (v5 : alloc.vec.Vec Std.U8) (v6 : alloc.vec.Vec Std.U8)
  (v7 : alloc.vec.Vec Std.U8) (v8 : alloc.vec.Vec Std.U8) (i2 : Std.Usize)
  (i3 : Std.Usize) (v9 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v10 : alloc.vec.Vec (Array Std.U8 16#usize))
  (v11 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (r : params.Row)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (v12 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v13 : alloc.vec.Vec Std.U8) (a4 : Array Std.U8 64#usize)
  (v14 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v15 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a5 : admit.Admit) (v16 : alloc.vec.Vec Std.U16)
  (i4 : Std.U64) (highs : view.Highs) (mu : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (v17 : alloc.vec.Vec (Option coordinator.Attempt)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option coordinator.Attempt))) (alloc.vec.Vec (Option
    coordinator.Attempt)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v17)
  | some j =>
    let pick1 ←
      coordinator.Session.pick
        {
          fd := a,
          stage := s,
          set := i,
          signers := v,
          seed := w,
          rounds := i1,
          echoes := v1,
          commits := v2,
          list := v3,
          vw := a1,
          sums := v4,
          low_seeds := v5,
          high_seeds := v6,
          attempts := v17,
          ctx := v7,
          msg := v8,
          asked := i2,
          asks := i3,
          last := v9,
          waits := v10,
          given := v11
        }
        {
          row := r,
          did := a2,
          gid := a3,
          a := m,
          a1 := v12,
          pk := v13,
          tr := a4,
          low := v14,
          images := v15,
          «public» := pk,
          wide := g,
          coarse := g1,
          fine := g2,
          first := p,
          tables := t,
          admit := a5,
          moves := v16,
          «seal» := i4
        } mu highs j
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        coordinator.Attempt)) v17 j
    match o1 with
    | none => let v18 := index_mut_back none
              ok (cont (iter1, v18))
    | some x =>
      let v18 := index_mut_back (some { x with pick := pick1 })
      ok (cont (iter1, v18))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::revealed]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.revealed_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (s : coordinator.Stage) (i : Std.U64) (v : alloc.vec.Vec Std.U16)
  (w : capped.wipe.Wiped (Array Std.U8 32#usize)) (i1 : Std.U16)
  (v1 : alloc.vec.Vec (Array Std.U8 16#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U16)
  (v5 : alloc.vec.Vec Std.U8) (v6 : alloc.vec.Vec Std.U8)
  (v7 : alloc.vec.Vec (Option coordinator.Attempt)) (v8 : alloc.vec.Vec Std.U8)
  (v9 : alloc.vec.Vec Std.U8) (i2 : Std.Usize) (i3 : Std.Usize)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v11 : alloc.vec.Vec (Array Std.U8 16#usize))
  (v12 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (r : params.Row)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (v13 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v14 : alloc.vec.Vec Std.U8) (a4 : Array Std.U8 64#usize)
  (v15 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v16 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a5 : admit.Admit) (v17 : alloc.vec.Vec Std.U16)
  (i4 : Std.U64) (highs : view.Highs) (mu : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec (Option coordinator.Attempt))
  := do
  loop
    (fun (iter1, v18) => coordinator.Session.revealed_loop0.body a s i v w i1
      v1 v2 v3 a1 v4 v5 v6 v8 v9 i2 i3 v10 v11 v12 r a2 a3 m v13 v14 a4 v15 v16
      pk g g1 g2 p t a5 v17 i4 highs mu iter1 v18)
    (iter, v7)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::revealed]: loop body 1:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.revealed_loop1.body
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (tag : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (requests : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done requests)
  | some a =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) requests a
    let s := alloc.vec.Vec.deref replies
    let v1 ← coordinator.tags_for s tag a
    let s1 := alloc.vec.Vec.deref v1
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s1
    let requests1 := index_mut_back v2
    ok (cont (iter1, requests1))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::revealed]: loop 1:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.revealed_loop1
  (iter : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (tag : Std.Usize)
  (requests : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, requests1) => coordinator.Session.revealed_loop1.body replies
      tag iter1 requests1)
    (iter, requests)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::revealed]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.revealed
  (self : coordinator.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (coordinator.Session × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  let i := Slice.len replies
  let (r, self1) ←
    coordinator.Session.advance self c coordinator.Stage.Reveal
      coordinator.Stage.Sign i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref self1.echoes
    let r1 ← coordinator.bodies s replies
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let tag ← params.Row.tag_len c.g.row
      let s1 := alloc.vec.Vec.deref self1.signers
      let s2 := alloc.vec.Vec.deref val
      let i1 := alloc.vec.Vec.len val
      let i2 ← i1 - 1#usize
      let i3 ← tag * i2
      let i4 ← view.SEED + i3
      let i5 ← coordinator.misfit s2 i4
      let r2 ← coordinator.require s1 i5
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s3 := alloc.vec.Vec.deref val
        let v ← coordinator.concat s3 view.SEED
        let s4 := alloc.vec.Vec.deref self1.signers
        let s5 := alloc.vec.Vec.deref self1.list
        let s6 := alloc.vec.Vec.deref v
        let r3 ← view.highs c.g s4 s5 s6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s7 := alloc.vec.Vec.deref self1.ctx
          let s8 := alloc.vec.Vec.deref self1.msg
          let mu ← session.message_hash c.g s7 s8
          let i6 := alloc.vec.Vec.len self1.attempts
          let v1 ←
            coordinator.Session.revealed_loop0
              { start := 0#usize, «end» := i6 } self1.fd self1.stage 
              self1.set self1.signers self1.seed self1.rounds self1.echoes
              self1.commits self1.list self1.vw self1.sums self1.low_seeds v
              self1.attempts self1.ctx self1.msg self1.asked self1.asks
              self1.last self1.waits self1.given c.g.row c.g.did c.g.gid 
              c.g.a c.g.a1 c.g.pk c.g.tr c.g.low c.g.images c.g.public 
              c.g.wide c.g.coarse c.g.fine c.g.first c.g.tables c.g.admit
              c.g.moves c.g.seal val1 mu
          let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v
          let s9 := alloc.vec.Vec.deref v2
          let (requests, self2) ←
            coordinator.Session.requests
              { self1 with high_seeds := v, attempts := v1 } wire.SIGN 
              c.g.gid s9
          let i7 := alloc.vec.Vec.len requests
          let requests1 ←
            coordinator.Session.revealed_loop1
              { start := 0#usize, «end» := i7 } val tag requests
          let s10 := alloc.vec.Vec.deref requests1
          let s11 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let self3 ← coordinator.Session.expect self2 s10 s11
          ok (core.result.Result.Ok (self3, requests1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
            (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
      (core.convert.FromSame Abort) residual

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::take_flags]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.take_flags_loop.body
  (live : Slice Bool) (flags : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Session)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Session ×
    Bool) (Bool × coordinator.Session))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fine, self))
  | some j =>
    let b ← Slice.index_usize live j
    let b1 : Bool ←
      if b
      then ok true
      else
        do
        let b2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
            flags j
        ok (¬ b2)
    let b2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) flags j
    if b2
    then ok (cont (iter1, self, fine && b1))
    else
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          coordinator.Attempt)) self.attempts j
      let v := index_mut_back none
      ok (cont (iter1, { self with attempts := v }, fine && b1))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::take_flags]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.take_flags_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Session)
  (live : Slice Bool) (flags : alloc.vec.Vec Bool) (fine : Bool) :
  Result (Bool × coordinator.Session)
  := do
  loop
    (fun (iter1, self1, fine1) => coordinator.Session.take_flags_loop.body live
      flags iter1 self1 fine1)
    (iter, self, fine)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::take_flags]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.take_flags
  (self : coordinator.Session) (live : Slice Bool) (b : Slice Std.U8) :
  Result (Bool × coordinator.Session)
  := do
  let i := Slice.len live
  let r ← pack.take_bits b i
  match r with
  | core.result.Result.Ok flags =>
    let i1 := Slice.len live
    coordinator.Session.take_flags_loop { start := 0#usize, «end» := i1 } self
      live flags true
  | core.result.Result.Err _ => ok (false, self)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::flagged]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.flagged_loop.body
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (live : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Session)
  (failed : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Session ×
    Std.Usize) (coordinator.Session × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, failed))
  | some l =>
    let s := alloc.vec.Vec.deref live
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) replies l
    let s1 := alloc.vec.Vec.deref v
    let (b, self1) ← coordinator.Session.take_flags self s s1
    if b
    then ok (cont (iter1, self1, failed))
    else
      if failed = 0#usize
      then let failed1 ← l + 1#usize
           ok (cont (iter1, self1, failed1))
      else ok (cont (iter1, self1, failed))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::flagged]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.flagged_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Session)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (live : alloc.vec.Vec Bool)
  (failed : Std.Usize) :
  Result (coordinator.Session × Std.Usize)
  := do
  loop
    (fun (iter1, self1, failed1) => coordinator.Session.flagged_loop.body
      replies live iter1 self1 failed1)
    (iter, self, failed)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::flagged]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.flagged
  (self : coordinator.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result coordinator.Session Abort)
  := do
  let i := Slice.len replies
  let (r, self1) ←
    coordinator.Session.advance self c coordinator.Stage.Sign
      coordinator.Stage.Ask i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref self1.echoes
    let r1 ← coordinator.bodies s replies
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let live ← coordinator.Session.playing self1
      let i1 := alloc.vec.Vec.len val
      let (self2, failed) ←
        coordinator.Session.flagged_loop { start := 0#usize, «end» := i1 }
          self1 val live 0#usize
      let s1 := alloc.vec.Vec.deref self2.signers
      let r2 ← coordinator.require s1 failed
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok self2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          coordinator.Session (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        coordinator.Session (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      coordinator.Session (core.convert.FromSame Abort) residual

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::usable]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.usable
  (self : coordinator.Session) (g : group.Group) (j : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      coordinator.Attempt)) self.attempts j
  let o1 ← core.option.Option.as_ref o
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o2 ← core.option.Option.as_ref val.pick
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s := alloc.vec.Vec.deref val1.ctilde
      let out ← wire.put_pick s val1.fit.c (alloc.vec.Vec.new Std.U8)
      let b ← admit.Admit.admits g.admit g.tables val1.fit.spec val.places
      if b
      then ok (some out)
      else ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (alloc.vec.Vec Std.U8) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::ask]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.ask_loop.body
  (self : coordinator.Session) (i : Std.U8) (k : params.Kind)
  (s : mldsa.params.Set) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32)
  (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U32) (i12 : Std.Usize)
  (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize) (i16 : Std.U64)
  (i17 : Std.U64) (i18 : Std.U64) (i19 : Std.U32) (i20 : Std.U32)
  (i21 : Std.U32) (i22 : Std.Usize) (i23 : Std.Usize) (i24 : Std.Usize)
  (i25 : Std.U32) (i26 : Std.U32) (i27 : Std.Usize) (i28 : Std.U64)
  (i29 : Std.U64) (i30 : Std.U64) (i31 : Std.U64) (i32 : Std.U64)
  (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U32)
  (i37 : Std.U32) (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U64)
  (i41 : Std.U64) (i42 : Std.U64) (i43 : Std.U32) (i44 : Std.U64)
  (i45 : Std.U64) (i46 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec params.Size) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize)) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a3 : admit.Admit) (v6 : alloc.vec.Vec Std.U16)
  (i47 : Std.U64) (j : Std.Usize) (found : Option (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow (Std.Usize × (Option (alloc.vec.Vec Std.U8))) ((Array
    Std.U8 64#usize) × coordinator.Stage × Std.U64 × (alloc.vec.Vec Std.U16) ×
    (capped.wipe.Wiped (Array Std.U8 32#usize)) × Std.U16 × (alloc.vec.Vec
    (Array Std.U8 16#usize)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec Std.U8) × (Array Std.U8 64#usize) × (alloc.vec.Vec Std.U16)
    × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec (Option
    coordinator.Attempt)) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) ×
    Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array
    Std.U8 16#usize)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.Usize ×
    (Option (alloc.vec.Vec Std.U8))))
  := do
  if self.asks < params.RESPONSES
  then
    let i48 := alloc.vec.Vec.len self.attempts
    if j < i48
    then
      let b := core.option.Option.is_none found
      if b
      then
        let found1 ←
          coordinator.Session.usable self
            {
              row :=
                {
                  number := i,
                  kind := k,
                  set := s,
                  t := i1,
                  n := i2,
                  h := i3,
                  b1 := i4,
                  bw := i5,
                  ba := i6,
                  bb := i7,
                  l0 := i8,
                  l := i9,
                  ratio := i10,
                  fine := i11,
                  m := i12,
                  hw := i13,
                  ha := i14,
                  hb := i15,
                  cw := i16,
                  ca := i17,
                  cb := i18,
                  d0 := i19,
                  cap := i20,
                  s0 := i21,
                  ng := i22,
                  nk := i23,
                  listed := i24,
                  peak := i25,
                  squares := i26,
                  k := i27,
                  price := i28,
                  ceiling := i29,
                  lm := i30,
                  x1 := i31,
                  x2 := i32,
                  p1 := i33,
                  p2 := i34,
                  gam := i35,
                  nb1 := i36,
                  nb2 := i37,
                  chi := i38,
                  a1 := i39,
                  a2 := i40,
                  nr := i41,
                  fm := i42,
                  fe := i43,
                  nc := i44,
                  lv := i45,
                  dl := i46,
                  counts := v,
                  sizes := v1
                },
              did := a,
              gid := a1,
              a := m,
              a1 := v2,
              pk := v3,
              tr := a2,
              low := v4,
              images := v5,
              «public» := pk,
              wide := g,
              coarse := g1,
              fine := g2,
              first := p,
              tables := t,
              admit := a3,
              moves := v6,
              «seal» := i47
            } j
        let j1 ← j + 1#usize
        ok (cont (j1, found1))
      else
        ok (done (self.fd, self.stage, self.set, self.signers, self.seed,
          self.rounds, self.echoes, self.commits, self.list, self.vw,
          self.sums, self.low_seeds, self.high_seeds, self.attempts, 
          self.ctx, self.msg, self.asks, self.last, self.waits, self.given, j,
          found))
    else
      ok (done (self.fd, self.stage, self.set, self.signers, self.seed,
        self.rounds, self.echoes, self.commits, self.list, self.vw, self.sums,
        self.low_seeds, self.high_seeds, self.attempts, self.ctx, self.msg,
        self.asks, self.last, self.waits, self.given, j, found))
  else
    ok (done (self.fd, self.stage, self.set, self.signers, self.seed,
      self.rounds, self.echoes, self.commits, self.list, self.vw, self.sums,
      self.low_seeds, self.high_seeds, self.attempts, self.ctx, self.msg,
      self.asks, self.last, self.waits, self.given, j, found))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::ask]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.ask_loop
  (self : coordinator.Session) (i : Std.U8) (k : params.Kind)
  (s : mldsa.params.Set) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32)
  (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U32) (i12 : Std.Usize)
  (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize) (i16 : Std.U64)
  (i17 : Std.U64) (i18 : Std.U64) (i19 : Std.U32) (i20 : Std.U32)
  (i21 : Std.U32) (i22 : Std.Usize) (i23 : Std.Usize) (i24 : Std.Usize)
  (i25 : Std.U32) (i26 : Std.U32) (i27 : Std.Usize) (i28 : Std.U64)
  (i29 : Std.U64) (i30 : Std.U64) (i31 : Std.U64) (i32 : Std.U64)
  (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U32)
  (i37 : Std.U32) (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U64)
  (i41 : Std.U64) (i42 : Std.U64) (i43 : Std.U32) (i44 : Std.U64)
  (i45 : Std.U64) (i46 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec params.Size) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize)) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a3 : admit.Admit) (v6 : alloc.vec.Vec Std.U16)
  (i47 : Std.U64) (j : Std.Usize) (found : Option (alloc.vec.Vec Std.U8)) :
  Result ((Array Std.U8 64#usize) × coordinator.Stage × Std.U64 ×
    (alloc.vec.Vec Std.U16) × (capped.wipe.Wiped (Array Std.U8 32#usize)) ×
    Std.U16 × (alloc.vec.Vec (Array Std.U8 16#usize)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8) × (Array Std.U8 64#usize)
    × (alloc.vec.Vec Std.U16) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)
    × (alloc.vec.Vec (Option coordinator.Attempt)) × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U8) × Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    × (alloc.vec.Vec (Array Std.U8 16#usize)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × Std.Usize × (Option (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (j1, found1) => coordinator.Session.ask_loop.body self i k s i1 i2 i3
      i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23
      i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41
      i42 i43 i44 i45 i46 v v1 a a1 m v2 v3 a2 v4 v5 pk g g1 g2 p t a3 v6 i47
      j1 found1)
    (j, found)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::ask]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.ask
  (self : coordinator.Session) (c : coordinator.Coordinator) :
  Result (Option (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))))
  := do
  let (r, self1) ←
    coordinator.Session.advance self c coordinator.Stage.Ask
      coordinator.Stage.Respond c.g.row.t
  let o ← core.result.Result.ok r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (a, s, i, v, w, i1, v1, v2, v3, a1, v4, v5, v6, v7, v8, v9, i2, v10,
      v11, v12, j, found) ←
      coordinator.Session.ask_loop self1 c.g.row.number c.g.row.kind
        c.g.row.set c.g.row.t c.g.row.n c.g.row.h c.g.row.b1 c.g.row.bw
        c.g.row.ba c.g.row.bb c.g.row.l0 c.g.row.l c.g.row.ratio c.g.row.fine
        c.g.row.m c.g.row.hw c.g.row.ha c.g.row.hb c.g.row.cw c.g.row.ca
        c.g.row.cb c.g.row.d0 c.g.row.cap c.g.row.s0 c.g.row.ng c.g.row.nk
        c.g.row.listed c.g.row.peak c.g.row.squares c.g.row.k c.g.row.price
        c.g.row.ceiling c.g.row.lm c.g.row.x1 c.g.row.x2 c.g.row.p1 c.g.row.p2
        c.g.row.gam c.g.row.nb1 c.g.row.nb2 c.g.row.chi c.g.row.a1 c.g.row.a2
        c.g.row.nr c.g.row.fm c.g.row.fe c.g.row.nc c.g.row.lv c.g.row.dl
        c.g.row.counts c.g.row.sizes c.g.did c.g.gid c.g.a c.g.a1 c.g.pk 
        c.g.tr c.g.low c.g.images c.g.public c.g.wide c.g.coarse c.g.fine
        c.g.first c.g.tables c.g.admit c.g.moves c.g.seal 0#usize none
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch found
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i3 ← j - 1#usize
      let i4 ← i2 + 1#usize
      let i5 ← lift (UScalar.cast .U16 i3)
      let a2 ← lift (core.num.U16.to_le_bytes i5)
      let s1 ← lift (Array.to_slice a2)
      let (requests, self2) ←
        coordinator.Session.requests
          {
            fd := a,
            stage := s,
            set := i,
            signers := v,
            seed := w,
            rounds := i1,
            echoes := v1,
            commits := v2,
            list := v3,
            vw := a1,
            sums := v4,
            low_seeds := v5,
            high_seeds := v6,
            attempts := v7,
            ctx := v8,
            msg := v9,
            asked := i3,
            asks := i4,
            last := v10,
            waits := v11,
            given := v12
          } wire.RESPOND c.g.gid s1
      let s2 := alloc.vec.Vec.deref requests
      let s3 := alloc.vec.Vec.deref val
      let self3 ← coordinator.Session.expect self2 s2 s3
      let s4 := alloc.vec.Vec.deref requests
      let v13 ← coordinator.waits s4
      let i6 := alloc.vec.Vec.len requests
      let v14 ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
          (alloc.vec.Vec.new Std.U8) i6
      let v15 ←
        alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
          core.clone.CloneU8) requests
      ok (some ({ self3 with last := v15, waits := v13, given := v14 },
        requests))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) residual

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::combined]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.combined
  (self : coordinator.Session) (g : group.Group) (offset : file.Offset)
  (pick1 : pick.Pick) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let o ← respond.sum g.row replies offset
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← mldsa.params.Set.sig_len g.row.set
    let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
    let c ← Array.update pick1.fit.c 0#usize 1#u32
    let s := alloc.vec.Vec.deref pick1.ctilde
    let s1 := alloc.vec.Vec.deref val
    let s2 := alloc.vec.Vec.deref pick1.w1
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
    let (made, s4) ← mldsa.verify.PublicKey.assemble_for g.public c s s1 s2 s3
    if made
    then
      let s5 := alloc.vec.Vec.deref g.pk
      let s6 := alloc.vec.Vec.deref self.ctx
      let s7 := alloc.vec.Vec.deref self.msg
      let sig1 := deref_mut_back s4
      let s8 := alloc.vec.Vec.deref sig1
      let b ← mldsa.verify.verify g.row.set s5 s6 s7 s8
      if b
      then ok (some sig1)
      else ok none
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::finish]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.finish
  (self : coordinator.Session) (g : group.Group)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort)
  := do
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      coordinator.Attempt)) self.attempts self.asked
  match o with
  | none => ok (core.result.Result.Ok none)
  | some x =>
    match x.pick with
    | none => ok (core.result.Result.Ok none)
    | some pick1 =>
      let sig ← coordinator.Session.combined self g x.offset pick1 replies
      let b := core.option.Option.is_none sig
      if b
      then
        let s := alloc.vec.Vec.deref self.low_seeds
        let s1 := alloc.vec.Vec.deref self.high_seeds
        let seeds ← pack.join s s1
        let s2 := alloc.vec.Vec.deref self.signers
        let s3 := alloc.vec.Vec.deref self.commits
        let s4 := alloc.vec.Vec.deref seeds
        let i ← respond.far g s3 s4 self.asked pick1.fit.c replies
        let r ← coordinator.require s2 i
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok sig)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
            residual
      else ok (core.result.Result.Ok sig)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::open_places]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.open_places_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v l
    let b ← alloc.vec.Vec.is_empty Global v1
    if b
    then let out1 ← alloc.vec.Vec.push out l
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::open_places]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.open_places_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.Session.open_places_loop.body v iter1
      out1)
    (iter, out)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::open_places]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.open_places
  (self : coordinator.Session) : Result (alloc.vec.Vec Std.Usize) := do
  let i := alloc.vec.Vec.len self.given
  coordinator.Session.open_places_loop { start := 0#usize, «end» := i }
    self.given (alloc.vec.Vec.new Std.Usize)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::keep]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.keep_loop.body
  (places : Slice Std.Usize) (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Session) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Session)
    coordinator.Session)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some a =>
    let i ← Slice.index_usize places a
    let v ← Slice.index_usize replies a
    let s := alloc.vec.Vec.deref v
    let b ← coordinator.Session.is_wait self i s
    if b
    then ok (cont (iter1, self))
    else
      let v1 ← Slice.index_usize replies a
      let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v1
      let i1 ← Slice.index_usize places a
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.given i1
      let v3 := index_mut_back v2
      ok (cont (iter1, { self with given := v3 }))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::keep]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.keep_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Session)
  (places : Slice Std.Usize) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result coordinator.Session
  := do
  loop
    (fun (iter1, self1) => coordinator.Session.keep_loop.body places replies
      iter1 self1)
    (iter, self)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::keep]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.keep
  (self : coordinator.Session) (places : Slice Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result coordinator.Session
  := do
  let i := Slice.len places
  coordinator.Session.keep_loop { start := 0#usize, «end» := i } self places
    replies

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::kept_echo]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.kept_echo_loop.body
  (v : alloc.vec.Vec (Array Std.U8 16#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some l =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v1 l
    let b ← alloc.vec.Vec.is_empty Global v2
    let b1 : Bool ←
      if b
      then ok true
      else
        do
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 16#usize)) v l
        let v3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) v1 l
        let s := alloc.vec.Vec.deref v3
        coordinator.echoed a s
    ok (cont (iter1, all && b1))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::kept_echo]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.kept_echo_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 16#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => coordinator.Session.kept_echo_loop.body v v1 iter1
      all1)
    (iter, all)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::kept_echo]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.kept_echo
  (self : coordinator.Session) : Result Bool := do
  let i := alloc.vec.Vec.len self.given
  coordinator.Session.kept_echo_loop { start := 0#usize, «end» := i }
    self.echoes self.given true

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::responded]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.responded
  (self : coordinator.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (coordinator.Session × coordinator.Answer) Abort)
  := do
  let places ← coordinator.Session.open_places self
  let first ←
    coordinator.Stage.Insts.CoreCmpPartialEqStage.eq self.stage
      coordinator.Stage.Respond
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.fd
      c.file.fd
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    if first
    then
      let i := Slice.len replies
      let i1 := alloc.vec.Vec.len places
      if i != i1
      then ok (core.result.Result.Err Abort.Refused)
      else
        let r ← coordinator.present replies
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s := alloc.vec.Vec.deref places
          let self1 ← coordinator.Session.keep self s replies
          let b1 ← coordinator.Session.kept_echo self1
          if b1
          then
            let waiting ← coordinator.Session.open_places self1
            let b2 ← alloc.vec.Vec.is_empty Global waiting
            if b2
            then
              let g ← coordinator.Coordinator.group c
              let s1 := alloc.vec.Vec.deref self1.echoes
              let s2 := alloc.vec.Vec.deref self1.given
              let r1 ← coordinator.bodies s1 s2
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let s3 := alloc.vec.Vec.deref self1.signers
                let s4 := alloc.vec.Vec.deref val
                let i2 ← coordinator.unframed g.row s4
                let r2 ← coordinator.require s3 i2
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let s5 := alloc.vec.Vec.deref val
                  let r3 ← coordinator.Session.finish self1 g s5
                  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                  match cf3 with
                  | core.ops.control_flow.ControlFlow.Continue val1 =>
                    let (_, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice (Option
                        coordinator.Attempt)) self1.attempts self1.asked
                    match val1 with
                    | none =>
                      let v := index_mut_back none
                      ok (core.result.Result.Ok
                        ({
                           self1
                             with
                             stage := coordinator.Stage.Ask,
                             attempts := v,
                             waits :=
                               (alloc.vec.Vec.new (Array Std.U8 16#usize))
                         }, coordinator.Answer.Failed))
                    | some sig =>
                      let v := index_mut_back none
                      ok (core.result.Result.Ok
                        ({
                           self1
                             with
                             stage := coordinator.Stage.Ask,
                             attempts := v,
                             waits :=
                               (alloc.vec.Vec.new (Array Std.U8 16#usize))
                         }, coordinator.Answer.Signed sig))
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (coordinator.Session × coordinator.Answer)
                      (core.convert.FromSame Abort) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (coordinator.Session × coordinator.Answer)
                    (core.convert.FromSame Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (coordinator.Session × coordinator.Answer)
                  (core.convert.FromSame Abort) residual
            else
              ok (core.result.Result.Ok
                ({ self1 with stage := coordinator.Stage.Waiting },
                coordinator.Answer.Waiting waiting))
          else ok (core.result.Result.Err Abort.Stale)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (coordinator.Session × coordinator.Answer) (core.convert.FromSame
            Abort) residual
    else
      let b1 ←
        coordinator.Stage.Insts.CoreCmpPartialEqStage.eq self.stage
          coordinator.Stage.Again
      if b1
      then
        let i := Slice.len replies
        let i1 := alloc.vec.Vec.len places
        if i != i1
        then ok (core.result.Result.Err Abort.Refused)
        else
          let r ← coordinator.present replies
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let s := alloc.vec.Vec.deref places
            let self1 ← coordinator.Session.keep self s replies
            let b2 ← coordinator.Session.kept_echo self1
            if b2
            then
              let waiting ← coordinator.Session.open_places self1
              let b3 ← alloc.vec.Vec.is_empty Global waiting
              if b3
              then
                let g ← coordinator.Coordinator.group c
                let s1 := alloc.vec.Vec.deref self1.echoes
                let s2 := alloc.vec.Vec.deref self1.given
                let r1 ← coordinator.bodies s1 s2
                let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf1 with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  let s3 := alloc.vec.Vec.deref self1.signers
                  let s4 := alloc.vec.Vec.deref val
                  let i2 ← coordinator.unframed g.row s4
                  let r2 ← coordinator.require s3 i2
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                  match cf2 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let s5 := alloc.vec.Vec.deref val
                    let r3 ← coordinator.Session.finish self1 g s5
                    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                    match cf3 with
                    | core.ops.control_flow.ControlFlow.Continue val1 =>
                      let (_, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice (Option
                          coordinator.Attempt)) self1.attempts self1.asked
                      match val1 with
                      | none =>
                        let v := index_mut_back none
                        ok (core.result.Result.Ok
                          ({
                             self1
                               with
                               stage := coordinator.Stage.Ask,
                               attempts := v,
                               waits :=
                                 (alloc.vec.Vec.new (Array Std.U8 16#usize))
                           }, coordinator.Answer.Failed))
                      | some sig =>
                        let v := index_mut_back none
                        ok (core.result.Result.Ok
                          ({
                             self1
                               with
                               stage := coordinator.Stage.Ask,
                               attempts := v,
                               waits :=
                                 (alloc.vec.Vec.new (Array Std.U8 16#usize))
                           }, coordinator.Answer.Signed sig))
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (coordinator.Session × coordinator.Answer)
                        (core.convert.FromSame Abort) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (coordinator.Session × coordinator.Answer)
                      (core.convert.FromSame Abort) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (coordinator.Session × coordinator.Answer)
                    (core.convert.FromSame Abort) residual
              else ok (core.result.Result.Err Abort.Waited)
            else ok (core.result.Result.Err Abort.Stale)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (coordinator.Session × coordinator.Answer) (core.convert.FromSame
              Abort) residual
      else ok (core.result.Result.Err Abort.Refused)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::again]: loop body 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime_earned.coordinator.Session.again_loop.body
  (self : coordinator.Session) (places : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (coordinator.Session × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places a
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.last i
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::again]: loop 0:
    Source: 'rime-earned/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime_earned.coordinator.Session.again_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Session)
  (places : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => coordinator.Session.again_loop.body self places iter1
      out1)
    (iter, out)

/-- [rime_earned::coordinator::{rime_earned::coordinator::Session}::again]:
    Source: 'rime-earned/src/coordinator.rs' -/
def _root_.rime_earned.coordinator.Session.again
  (self : coordinator.Session) (c : coordinator.Coordinator) :
  Result (core.result.Result (coordinator.Session × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  let (r, self1) ←
    coordinator.Session.advance self c coordinator.Stage.Waiting
      coordinator.Stage.Again c.g.row.t
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let places ← coordinator.Session.open_places self1
    let i := alloc.vec.Vec.len places
    let (self2, out) ←
      coordinator.Session.again_loop { start := 0#usize, «end» := i } self1
        places (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok (self2, out))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
      (core.convert.FromSame Abort) residual

end rime_earned
