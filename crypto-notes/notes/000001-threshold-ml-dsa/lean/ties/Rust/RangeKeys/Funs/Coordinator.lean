-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RangeKeys.Types
import Rust.RangeKeys.Models
import Rust.RangeKeys.Ext
import Rust.RangeKeys.Funs.Card
import Rust.RangeKeys.Funs.Deal
import Rust.RangeKeys.Funs.Decode
import Rust.RangeKeys.Funs.Keygen
import Rust.RangeKeys.Funs.Lot
import Rust.RangeKeys.Funs.Shape
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys

variable [X : Ext]

/-- [range_keys::coordinator::{impl core::clone::Clone for range_keys::coordinator::Fault}::clone]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Fault.Insts.CoreCloneClone.clone
  (self : coordinator.Fault) : Result coordinator.Fault := do
  match self with
  | coordinator.Fault.TooFew => ok coordinator.Fault.TooFew
  | coordinator.Fault.BadLot __self_0 =>
    let i ← lift (core.clone.impls.CloneU8.clone __self_0)
    ok (coordinator.Fault.BadLot i)
  | coordinator.Fault.Request => ok coordinator.Fault.Request
  | coordinator.Fault.Spoiled => ok coordinator.Fault.Spoiled

/-- Trait implementation: [range_keys::coordinator::{impl core::clone::Clone for range_keys::coordinator::Fault}]
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.Fault.Insts.CoreCloneClone : core.clone.Clone coordinator.Fault
  := {
  clone := coordinator.Fault.Insts.CoreCloneClone.clone
}

/-- [range_keys::coordinator::{impl core::fmt::Debug for range_keys::coordinator::Fault}::fmt]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Fault.Insts.CoreFmtDebug.fmt
  (self : coordinator.Fault) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | coordinator.Fault.TooFew => core.fmt.Formatter.write_str f (Rust.toStr "TooFew")
  | coordinator.Fault.BadLot __self_0 =>
    let __self_01 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugU8) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "BadLot") __self_01
  | coordinator.Fault.Request =>
    core.fmt.Formatter.write_str f (Rust.toStr "Request")
  | coordinator.Fault.Spoiled =>
    core.fmt.Formatter.write_str f (Rust.toStr "Spoiled")

/-- Trait implementation: [range_keys::coordinator::{impl core::fmt::Debug for range_keys::coordinator::Fault}]
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.Fault.Insts.CoreFmtDebug : core.fmt.Debug coordinator.Fault
  := {
  fmt := coordinator.Fault.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [range_keys::coordinator::{impl core::marker::StructuralPartialEq for range_keys::coordinator::Fault}]
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.Fault.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Fault := {
}

/-- [range_keys::coordinator::{impl core::cmp::PartialEq<range_keys::coordinator::Fault> for range_keys::coordinator::Fault}::eq]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Fault.Insts.CoreCmpPartialEqFault.eq
  (self : coordinator.Fault) (other : coordinator.Fault) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | coordinator.Fault.TooFew => ok true
    | coordinator.Fault.BadLot __self_0 =>
      match other with
      | coordinator.Fault.TooFew => ok true
      | coordinator.Fault.BadLot __arg1_0 =>
        lift (core.cmp.impls.PartialEqU8.eq __self_0 __arg1_0)
      | coordinator.Fault.Request => ok true
      | coordinator.Fault.Spoiled => ok true
    | coordinator.Fault.Request => ok true
    | coordinator.Fault.Spoiled => ok true
  else ok false

/-- Trait implementation: [range_keys::coordinator::{impl core::cmp::PartialEq<range_keys::coordinator::Fault> for range_keys::coordinator::Fault}]
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Fault.Insts.CoreCmpPartialEqFault : core.cmp.PartialEq
  coordinator.Fault coordinator.Fault := {
  eq := coordinator.Fault.Insts.CoreCmpPartialEqFault.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Fault.Insts.CoreCmpPartialEqFault
}

/-- [range_keys::coordinator::{impl core::cmp::Eq for range_keys::coordinator::Fault}::assert_fields_are_eq]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Fault.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Fault) : Result Unit := do
  ok ()

/-- Trait implementation: [range_keys::coordinator::{impl core::cmp::Eq for range_keys::coordinator::Fault}]
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.Fault.Insts.CoreCmpEq : core.cmp.Eq coordinator.Fault := {
  partialEqInst := coordinator.Fault.Insts.CoreCmpPartialEqFault
  assert_fields_are_eq :=
    coordinator.Fault.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [range_keys::coordinator::{impl core::fmt::Debug for range_keys::coordinator::Stopped<S>}::fmt]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Stopped.Insts.CoreFmtDebug.fmt
  {S : Type} (self : coordinator.Stopped S) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  coordinator.Fault.Insts.CoreFmtDebug.fmt self.fault f

/-- Trait implementation: [range_keys::coordinator::{impl core::fmt::Debug for range_keys::coordinator::Stopped<S>}]
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.Stopped.Insts.CoreFmtDebug (S : Type) : core.fmt.Debug
  (coordinator.Stopped S) := {
  fmt := coordinator.Stopped.Insts.CoreFmtDebug.fmt
}

/-- [range_keys::coordinator::{impl core::convert::From<range_keys::coordinator::Stopped<S>> for range_keys::coordinator::Fault}::from]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Fault.Insts.CoreConvertFromStopped.from
  {S : Type} (stopped : coordinator.Stopped S) : Result coordinator.Fault := do
  ok stopped.fault

/-- Trait implementation: [range_keys::coordinator::{impl core::convert::From<range_keys::coordinator::Stopped<S>> for range_keys::coordinator::Fault}]
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.Fault.Insts.CoreConvertFromStopped (S : Type) :
  core.convert.From coordinator.Fault (coordinator.Stopped S) := {
  «from» := coordinator.Fault.Insts.CoreConvertFromStopped.from
}

/-- [range_keys::coordinator::stop]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.stop
  {S : Type} (fault : coordinator.Fault) (named : alloc.vec.Vec Std.U8)
  (state : S) :
  Result (coordinator.Stopped S)
  := do
  ok { fault, named, state }

/-- [range_keys::coordinator::vectors]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.vectors_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U32)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.U32))) ((alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (points, rows))
  | some j =>
    let i := Slice.len replies
    if j < i
    then
      let v ← Slice.index_usize replies j
      let s := alloc.vec.Vec.deref v
      let r ← wire.get_values s count
      match r with
      | core.result.Result.Ok row =>
        let i1 ← lift (UScalar.cast .U32 j)
        let i2 ← i1 + 1#u32
        let points1 ← alloc.vec.Vec.push points i2
        let rows1 ← alloc.vec.Vec.push rows row
        ok (cont (iter1, points1, rows1))
      | core.result.Result.Err _ => ok (cont (iter1, points, rows))
    else ok (cont (iter1, points, rows))

/-- [range_keys::coordinator::vectors]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.vectors_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (points : alloc.vec.Vec Std.U32)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, points1, rows1) => coordinator.vectors_loop.body replies count
      iter1 points1 rows1)
    (iter, points, rows)

/-- [range_keys::coordinator::vectors]:
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.vectors
  (group : shape.Group) (replies : Slice (alloc.vec.Vec Std.U8))
  (count : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  coordinator.vectors_loop { start := 0#usize, «end» := group.n } replies count
    (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))

/-- [range_keys::coordinator::marked]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.marked_loop.body
  (marks : Slice Bool) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let b ← Slice.index_usize marks j
    if b
    then
      let i ← lift (UScalar.cast .U8 j)
      let i1 ← i + 1#u8
      let out1 ← alloc.vec.Vec.push out i1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [range_keys::coordinator::marked]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.marked_loop
  (iter : core.ops.range.Range Std.Usize) (marks : Slice Bool)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.marked_loop.body marks iter1 out1)
    (iter, out)

/-- [range_keys::coordinator::marked]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.marked
  (marks : Slice Bool) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len marks
  coordinator.marked_loop { start := 0#usize, «end» := i } marks
    (alloc.vec.Vec.new Std.U8)

/-- [range_keys::coordinator::tags_for]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.tags_for_loop.body
  (i : Std.Usize) (echoes : Slice (alloc.vec.Vec Std.U8)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 := Slice.len echoes
    if i1 < i2
    then
      let v ← Slice.index_usize echoes i1
      let i3 := alloc.vec.Vec.len v
      let i4 ← shape.TAG_LEN * i
      if i3 = i4
      then
        let v1 ← Slice.index_usize echoes i1
        let i5 ← shape.TAG_LEN * l
        let i6 ← l + 1#usize
        let i7 ← shape.TAG_LEN * i6
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) v1 { start := i5, «end» := i7 }
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
        ok (cont (iter1, out1))
      else
        let a := Array.repeat 32#usize 0#u8
        let s ← lift (Array.to_slice a)
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
        ok (cont (iter1, out1))
    else
      let a := Array.repeat 32#usize 0#u8
      let s ← lift (Array.to_slice a)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))

/-- [range_keys::coordinator::tags_for]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.tags_for_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (echoes : Slice (alloc.vec.Vec Std.U8)) (l : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.tags_for_loop.body i echoes l iter1 out1)
    (iter, out)

/-- [range_keys::coordinator::tags_for]:
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.tags_for
  (group : shape.Group) (echoes : Slice (alloc.vec.Vec Std.U8)) (l : Std.Usize)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  coordinator.tags_for_loop { start := 0#usize, «end» := group.n } group.n
    echoes l (alloc.vec.Vec.new Std.U8)

/-- [range_keys::coordinator::relay]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.relay_loop.body
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (echoes : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l1 =>
    let v ←
      coordinator.tags_for { list := l, row := r, basis := b, n := i, f := i1 }
        echoes l1
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [range_keys::coordinator::relay]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.relay_loop
  (iter : core.ops.range.Range Std.Usize) (l : nilas.list.List)
  (r : nilas.params.Row) (b : nilas.list.Basis) (i : Std.Usize)
  (i1 : Std.Usize) (echoes : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.relay_loop.body l r b i i1 echoes iter1
      out1)
    (iter, out)

/-- [range_keys::coordinator::relay]:
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.relay
  (group : shape.Group) (echoes : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  coordinator.relay_loop { start := 0#usize, «end» := group.n } group.list
    group.row group.basis group.n group.f echoes (alloc.vec.Vec.new
    (alloc.vec.Vec Std.U8))

/-- [range_keys::coordinator::key_at]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.key_at (i : Std.Usize) (l : Std.Usize) : Result Std.Usize := do
  if i < l
  then let i1 ← i - 1#usize
       shape.EK_LEN * i1
  else let i1 ← i - 2#usize
       shape.EK_LEN * i1

/-- [range_keys::coordinator::admit]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.admit_loop.body
  (l : Std.Usize) (join : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (digests : alloc.vec.Vec Std.U8) (valid : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Bool) ((alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (digests, valid))
  | some i =>
    if i = l
    then
      let a := Array.repeat 64#usize 0#u8
      let s ← lift (Array.to_slice a)
      let digests1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 digests s
      ok (cont (iter1, digests1, valid))
    else
      let «at» ← coordinator.key_at i l
      let i1 ← «at» + shape.EK_LEN
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) join
          { start := «at», «end» := i1 }
      let b ← ext.valid_key s
      let valid1 ← if b
                   then ok valid
                   else ok false
      let i2 ← «at» + shape.EK_LEN
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) join
          { start := «at», «end» := i2 }
      let a ← label.key s1
      let s2 ← lift (Array.to_slice a)
      let digests1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 digests s2
      ok (cont (iter1, digests1, valid1))

/-- [range_keys::coordinator::admit]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.admit_loop
  (iter : core.ops.range.Range Std.Usize) (l : Std.Usize) (join : Slice Std.U8)
  (digests : alloc.vec.Vec Std.U8) (valid : Bool) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, digests1, valid1) => coordinator.admit_loop.body l join iter1
      digests1 valid1)
    (iter, digests, valid)

/-- [range_keys::coordinator::admit]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.admit
  (group : shape.Group) (sid : Array Std.U8 64#usize) (l : Std.Usize)
  (join : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← group.n - 1#usize
  let «end» ← shape.EK_LEN * i
  let i1 := Slice.len join
  let i2 ← mldsa.params.Set.sig_len group.list.set
  let i3 ← «end» + i2
  if i1 != i3
  then ok (alloc.vec.Vec.new Std.U8)
  else
    let i4 ← group.n + 1#usize
    let (digests, valid) ←
      coordinator.admit_loop { start := 1#usize, «end» := i4 } l join
        (alloc.vec.Vec.new Std.U8) true
    let i5 ← lift (UScalar.cast .U8 l)
    let s := alloc.vec.Vec.deref digests
    let signed ← label.join sid i5 s
    if valid
    then
      let i6 ← lift (UScalar.cast .U8 l)
      let s1 ← nilas.list.List.key group.list i6
      let s2 ← lift (Array.to_slice keygen.JOIN)
      let s3 ← lift (Array.to_slice signed)
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) join
          { start := «end» }
      let b ← nilas.ext.verify group.list.set s1 s2 s3 s4
      if b
      then ok digests
      else ok (alloc.vec.Vec.new Std.U8)
    else ok (alloc.vec.Vec.new Std.U8)

/-- [range_keys::coordinator::lives]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.lives_loop.body
  (hellos : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i := Slice.len hellos
    if l < i
    then
      let v ← Slice.index_usize hellos l
      let i1 := alloc.vec.Vec.len v
      if i1 = 64#usize
      then
        let v1 ← Slice.index_usize hellos l
        let s := alloc.vec.Vec.deref v1
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
        ok (cont (iter1, out1))
      else
        let a := Array.repeat 64#usize 0#u8
        let s ← lift (Array.to_slice a)
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
        ok (cont (iter1, out1))
    else
      let a := Array.repeat 64#usize 0#u8
      let s ← lift (Array.to_slice a)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))

/-- [range_keys::coordinator::lives]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.lives_loop
  (iter : core.ops.range.Range Std.Usize)
  (hellos : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.lives_loop.body hellos iter1 out1)
    (iter, out)

/-- [range_keys::coordinator::lives]:
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.lives
  (group : shape.Group) (hellos : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  coordinator.lives_loop { start := 0#usize, «end» := group.n } hellos
    (alloc.vec.Vec.new Std.U8)

/-- [range_keys::coordinator::flags_of]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.flags_of_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (flags : alloc.vec.Vec Std.U8) (present : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.Usize) ((alloc.vec.Vec Std.U8) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (flags, present))
  | some l =>
    let v ← Slice.index_usize keys l
    let b ← alloc.vec.Vec.is_empty Global v
    if b
    then
      let flags1 ← alloc.vec.Vec.push flags 0#u8
      ok (cont (iter1, flags1, present))
    else
      let flags1 ← alloc.vec.Vec.push flags 1#u8
      let present1 ← present + 1#usize
      ok (cont (iter1, flags1, present1))

/-- [range_keys::coordinator::flags_of]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.flags_of_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (flags : alloc.vec.Vec Std.U8) (present : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.Usize)
  := do
  loop
    (fun (iter1, flags1, present1) => coordinator.flags_of_loop.body keys iter1
      flags1 present1)
    (iter, flags, present)

/-- [range_keys::coordinator::flags_of]:
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.flags_of
  (group : shape.Group) (keys : Slice (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec Std.U8) × Std.Usize)
  := do
  coordinator.flags_of_loop { start := 0#usize, «end» := group.n } keys
    (alloc.vec.Vec.new Std.U8) 0#usize

/-- [range_keys::coordinator::invite]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.invite_loop.body
  (i : Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (joins : Slice (alloc.vec.Vec Std.U8)) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (request : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done request)
  | some l =>
    if l != i1
    then
      let i2 ← l - 1#usize
      let v ← Slice.index_usize keys i2
      let b ← alloc.vec.Vec.is_empty Global v
      if b
      then ok (cont (iter1, request))
      else
        let «at» ← coordinator.key_at i1 l
        let i3 ← l - 1#usize
        let v1 ← Slice.index_usize keys i3
        let s := alloc.vec.Vec.deref v1
        let request1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request s
        let i4 ← l - 1#usize
        let v2 ← Slice.index_usize joins i4
        let i5 ← «at» + shape.EK_LEN
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) v2 { start := «at», «end» := i5 }
        let request2 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request1 s1
        let i6 ← l - 1#usize
        let v3 ← Slice.index_usize joins i6
        let i7 ← i - 1#usize
        let i8 ← shape.EK_LEN * i7
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) v3 { start := i8 }
        let request3 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request2 s2
        ok (cont (iter1, request3))
    else ok (cont (iter1, request))

/-- [range_keys::coordinator::invite]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.invite_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (keys : Slice (alloc.vec.Vec Std.U8)) (joins : Slice (alloc.vec.Vec Std.U8))
  (i1 : Std.Usize) (request : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, request1) => coordinator.invite_loop.body i keys joins i1
      iter1 request1)
    (iter, request)

/-- [range_keys::coordinator::invite]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.invite
  (group : shape.Group) (keys : Slice (alloc.vec.Vec Std.U8))
  (joins : Slice (alloc.vec.Vec Std.U8)) (flags : Slice Std.U8) (i : Std.Usize)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  let request ← alloc.slice.Slice.to_vec core.clone.CloneU8 flags
  let i1 ← group.n + 1#usize
  coordinator.invite_loop { start := 1#usize, «end» := i1 } group.n keys joins
    i request

/-- [range_keys::coordinator::digests_at]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.digests_at (group : shape.Group) : Result Std.Usize := do
  let i ← shape.Group.header_len group
  let i1 ← shape.SEAL_LEN
  i + i1

/-- [range_keys::coordinator::body_at]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.body_at
  (group : shape.Group) (shape1 : shape.Shape) (a : Std.Usize) :
  Result Std.Usize
  := do
  let i ← coordinator.digests_at group
  let i1 ← shape.Shape.lots shape1 group
  let i2 ← 64#usize * i1
  let i3 ← i + i2
  let i4 ← shape.Shape.body_at shape1 group a
  i3 + i4

/-- [range_keys::coordinator::leaves_match]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.leaves_match_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize) (reply : Slice Std.U8)
  (places : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some l =>
    let i1 ← Slice.index_usize places l
    let i2 ← l - 1#usize
    let i3 ← Slice.index_usize places i2
    if i1 > i3
    then
      let i4 ← l - 1#usize
      let v ← Slice.index_usize keys i4
      let i5 ← i - 1#usize
      let i6 ← 64#usize * i5
      let i7 ← 64#usize * i
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v { start := i6, «end» := i7 }
      let i8 ← l - 1#usize
      let i9 ← Slice.index_usize places i8
      let i10 ← Slice.index_usize places l
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reply
          { start := i9, «end» := i10 }
      let leaf ← label.leaf s s1
      let i11 ← l - 1#usize
      let i12 ← 64#usize * i11
      let i13 ← 128#usize + i12
      let b ← nilas.commit.digest_at reply i13 leaf
      if b
      then ok (cont (iter1, good))
      else ok (cont (iter1, false))
    else ok (cont (iter1, good))

/-- [range_keys::coordinator::leaves_match]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.leaves_match_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (i : Std.Usize) (reply : Slice Std.U8) (places : Slice Std.Usize)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => coordinator.leaves_match_loop.body keys i reply
      places iter1 good1)
    (iter, good)

/-- [range_keys::coordinator::leaves_match]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.leaves_match
  (group : shape.Group) (keys : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize)
  (reply : Slice Std.U8) (places : Slice Std.Usize) :
  Result Bool
  := do
  let i1 ← group.n + 1#usize
  coordinator.leaves_match_loop { start := 1#usize, «end» := i1 } keys i reply
    places true

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::new]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Opened.new_loop0.body
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (joins : Slice (alloc.vec.Vec Std.U8))
  (sid : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some l1 =>
    let i2 := Slice.len joins
    if l1 <= i2
    then
      let i3 ← l1 - 1#usize
      let v ← Slice.index_usize joins i3
      let s := alloc.vec.Vec.deref v
      let v1 ←
        coordinator.admit { list := l, row := r, basis := b, n := i, f := i1 }
          sid l1 s
      let keys1 ← alloc.vec.Vec.push keys v1
      ok (cont (iter1, keys1))
    else
      let keys1 ← alloc.vec.Vec.push keys (alloc.vec.Vec.new Std.U8)
      ok (cont (iter1, keys1))

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::new]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Opened.new_loop0
  (iter : core.ops.range.Range Std.Usize) (l : nilas.list.List)
  (r : nilas.params.Row) (b : nilas.list.Basis) (i : Std.Usize)
  (i1 : Std.Usize) (joins : Slice (alloc.vec.Vec Std.U8))
  (sid : Array Std.U8 64#usize) (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, keys1) => coordinator.Opened.new_loop0.body l r b i i1 joins
      sid iter1 keys1)
    (iter, keys)

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::new]: loop body 1:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Opened.new_loop1.body
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (joins : Slice (alloc.vec.Vec Std.U8))
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (flags : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (requests : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done requests)
  | some i2 =>
    let i3 ← i2 - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) keys i3
    let b1 ← alloc.vec.Vec.is_empty Global v
    if b1
    then
      let requests1 ← alloc.vec.Vec.push requests (alloc.vec.Vec.new Std.U8)
      ok (cont (iter1, requests1))
    else
      let s := alloc.vec.Vec.deref keys
      let s1 := alloc.vec.Vec.deref flags
      let v1 ←
        coordinator.invite { list := l, row := r, basis := b, n := i, f := i1 }
          s joins s1 i2
      let requests1 ← alloc.vec.Vec.push requests v1
      ok (cont (iter1, requests1))

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::new]: loop 1:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Opened.new_loop1
  (iter : core.ops.range.Range Std.Usize) (l : nilas.list.List)
  (r : nilas.params.Row) (b : nilas.list.Basis) (i : Std.Usize)
  (i1 : Std.Usize) (joins : Slice (alloc.vec.Vec Std.U8))
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (flags : alloc.vec.Vec Std.U8)
  (requests : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, requests1) => coordinator.Opened.new_loop1.body l r b i i1
      joins keys flags iter1 requests1)
    (iter, requests)

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::new]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Opened.new
  (group : shape.Group) (shape1 : shape.Shape)
  (terms : nilas.certificate.Terms) (lives : Slice Std.U8)
  (joins : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (coordinator.Opened × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) coordinator.Fault)
  := do
  let b ← shape.Shape.fits shape1 group
  if b
  then
    let i := Slice.len lives
    let i1 ← 64#usize * group.n
    if i != i1
    then ok (core.result.Result.Err coordinator.Fault.Request)
    else
      let a ← shape.Group.name group
      let v ← shape.Group.rule group
      let s := alloc.vec.Vec.deref v
      let a1 ← shape.Shape.encode shape1
      let s1 ← lift (Array.to_slice a1)
      let v1 ← nilas.certificate.Terms.encode terms
      let s2 := alloc.vec.Vec.deref v1
      let sid ← label.session a s s1 lives s2
      let i2 ← group.n + 1#usize
      let keys ←
        coordinator.Opened.new_loop0 { start := 1#usize, «end» := i2 }
          group.list group.row group.basis group.n group.f joins sid
          (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
      let s3 := alloc.vec.Vec.deref keys
      let (flags, present) ← coordinator.flags_of group s3
      let i3 ← shape.Group.quorum group
      if present < i3
      then ok (core.result.Result.Err coordinator.Fault.TooFew)
      else
        let i4 ← group.n + 1#usize
        let requests ←
          coordinator.Opened.new_loop1 { start := 1#usize, «end» := i4 }
            group.list group.row group.basis group.n group.f joins keys flags
            (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
        let a2 ← shape.Group.name group
        let t ← nilas.certificate.Terms.Insts.CoreCloneClone.clone terms
        let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 lives
        ok (core.result.Result.Ok
          ({ group := a2, shape := shape1, terms := t, sid, lives := v2, keys },
          requests))
  else ok (core.result.Result.Err coordinator.Fault.Request)

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::on]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Opened.on
  (self : coordinator.Opened) (group : shape.Group) :
  Result (core.result.Result Unit coordinator.Fault)
  := do
  let a ← shape.Group.name group
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.group a
  if b
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err coordinator.Fault.Request)

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::parcel_places]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Opened.parcel_places_loop.body
  (s : shape.Shape) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some l1 =>
    let (at1, iter2) ←
      if l1 != i2
      then
        do
        let i3 ← l1 - 1#usize
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) v i3
        let b1 ← alloc.vec.Vec.is_empty Global v1
        let i4 ←
          if b1
          then ok «at»
          else
            do
            let i5 ←
              deal.parcel_len
                { list := l, row := r, basis := b, n := i, f := i1 } s i2 l1
            «at» + i5
        ok (i4, iter1)
      else ok («at», iter1)
    let places1 ← alloc.vec.Vec.push places at1
    ok (cont (iter2, at1, places1))

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::parcel_places]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Opened.parcel_places_loop
  (iter : core.ops.range.Range Std.Usize) (s : shape.Shape)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (l : nilas.list.List)
  (r : nilas.params.Row) (b : nilas.list.Basis) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) («at» : Std.Usize)
  (places : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, at1, places1) => coordinator.Opened.parcel_places_loop.body s
      v l r b i i1 i2 iter1 at1 places1)
    (iter, «at», places)

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::parcel_places]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Opened.parcel_places
  (self : coordinator.Opened) (group : shape.Group) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i1 ← shape.Shape.lots self.shape group
  let «at» ← coordinator.body_at group self.shape i1
  let places ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.Usize) «at»
  let i2 ← group.n + 1#usize
  coordinator.Opened.parcel_places_loop { start := 1#usize, «end» := i2 }
    self.shape self.keys group.list group.row group.basis group.n group.f i
    «at» places

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::cut]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Opened.cut
  (self : coordinator.Opened) (group : shape.Group) (i : Std.Usize)
  (reply : Slice Std.U8) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let places ← coordinator.Opened.parcel_places self group i
  let i1 ← i - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.keys i1
  let b ← alloc.vec.Vec.is_empty Global v
  if b
  then ok (alloc.vec.Vec.new Std.Usize)
  else
    let i2 := Slice.len reply
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places group.n
    if i2 != i3
    then ok (alloc.vec.Vec.new Std.Usize)
    else
      let a ← shape.Group.header_len group
      let b1 ← coordinator.digests_at group
      let c ← coordinator.body_at group self.shape 0#usize
      let i4 ← i - 1#usize
      let i5 ← 64#usize * i4
      let i6 ← 64#usize * i
      let once ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          self.lives { start := i5, «end» := i6 }
      let s := alloc.vec.Vec.deref self.keys
      let s1 := alloc.vec.Vec.deref places
      let b2 ← coordinator.leaves_match group s i reply s1
      if b2
      then
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reply
            { start := b1, «end» := c }
        let a1 ← label.digests s2
        let b3 ← nilas.commit.digest_at reply 0#usize a1
        if b3
        then
          let i7 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) places 0#usize
          let s3 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reply
              { start := c, «end» := i7 }
          let a2 ← label.bodies s3
          let b4 ← nilas.commit.digest_at reply 64#usize a2
          if b4
          then
            let s4 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
                { «end» := a }
            let s5 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reply
                { start := a, «end» := b1 }
            let b5 ← deal.sealed self.sid i once s4 s5
            if b5
            then ok places
            else ok (alloc.vec.Vec.new Std.Usize)
          else ok (alloc.vec.Vec.new Std.Usize)
        else ok (alloc.vec.Vec.new Std.Usize)
      else ok (alloc.vec.Vec.new Std.Usize)

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::cut_front]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Opened.cut_front
  (self : coordinator.Opened) (group : shape.Group) (i : Std.Usize)
  (reply : Slice Std.U8) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i1 ← shape.Shape.lots self.shape group
  let «end» ← coordinator.body_at group self.shape i1
  let i2 ← i - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.keys i2
  let b ← alloc.vec.Vec.is_empty Global v
  if b
  then ok (alloc.vec.Vec.new Std.Usize)
  else
    let i3 := Slice.len reply
    if i3 != «end»
    then ok (alloc.vec.Vec.new Std.Usize)
    else
      let a ← shape.Group.header_len group
      let b1 ← coordinator.digests_at group
      let c ← coordinator.body_at group self.shape 0#usize
      let i4 ← i - 1#usize
      let i5 ← 64#usize * i4
      let i6 ← 64#usize * i
      let once ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          self.lives { start := i5, «end» := i6 }
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reply
          { start := b1, «end» := c }
      let a1 ← label.digests s
      let b2 ← nilas.commit.digest_at reply 0#usize a1
      if b2
      then
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reply
            { start := c, «end» }
        let a2 ← label.bodies s1
        let b3 ← nilas.commit.digest_at reply 64#usize a2
        if b3
        then
          let s2 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
              { «end» := a }
          let s3 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reply
              { start := a, «end» := b1 }
          let b4 ← deal.sealed self.sid i once s2 s3
          if b4
          then
            let i7 ← group.n + 1#usize
            alloc.vec.from_elem core.clone.CloneUsize «end» i7
          else ok (alloc.vec.Vec.new Std.Usize)
        else ok (alloc.vec.Vec.new Std.Usize)
      else ok (alloc.vec.Vec.new Std.Usize)

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::new]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Checking.new
  (group : shape.Group) (opened : coordinator.Opened)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (places : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result coordinator.Checking
  := do
  let i ← group.n * group.n
  let apart ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) i
  let v ← alloc.vec.from_elem core.clone.CloneBool false group.n
  ok { opened, replies, places, apart, out := v }

/-- [range_keys::coordinator::passed]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.passed_loop.body
  (places : Slice (alloc.vec.Vec Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some i =>
    let v ← Slice.index_usize places i
    let b ← alloc.vec.Vec.is_empty Global v
    if b
    then ok (cont (iter1, count))
    else let count1 ← count + 1#usize
         ok (cont (iter1, count1))

/-- [range_keys::coordinator::passed]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.passed_loop
  (iter : core.ops.range.Range Std.Usize)
  (places : Slice (alloc.vec.Vec Std.Usize)) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => coordinator.passed_loop.body places iter1 count1)
    (iter, count)

/-- [range_keys::coordinator::passed]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.passed
  (places : Slice (alloc.vec.Vec Std.Usize)) : Result Std.Usize := do
  let i := Slice.len places
  coordinator.passed_loop { start := 0#usize, «end» := i } places 0#usize

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::check_fronts]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Opened.check_fronts_loop0.body
  (self : coordinator.Opened) (l : nilas.list.List) (r : nilas.params.Row)
  (b : nilas.list.Basis) (i : Std.Usize) (i1 : Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (places : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (fronts : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec
    (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (places, fronts))
  | some i2 =>
    let i3 := alloc.vec.Vec.len replies
    let places1 ←
      if i2 <= i3
      then
        do
        let i4 ← i2 - 1#usize
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) replies i4
        let s := alloc.vec.Vec.deref v
        let v1 ←
          coordinator.Opened.cut_front self
            { list := l, row := r, basis := b, n := i, f := i1 } i2 s
        alloc.vec.Vec.push places v1
      else alloc.vec.Vec.push places (alloc.vec.Vec.new Std.Usize)
    let i4 ← i2 - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) places1 i4
    let b1 ← alloc.vec.Vec.is_empty Global v
    if b1
    then
      let fronts1 ← alloc.vec.Vec.push fronts 0#u8
      ok (cont (iter1, places1, fronts1))
    else
      let fronts1 ← alloc.vec.Vec.push fronts 1#u8
      ok (cont (iter1, places1, fronts1))

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::check_fronts]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Opened.check_fronts_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Opened)
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (places : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (fronts : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, places1, fronts1) =>
      coordinator.Opened.check_fronts_loop0.body self l r b i i1 replies iter1
      places1 fronts1)
    (iter, places, fronts)

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::check_fronts]: loop body 1:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Opened.check_fronts_loop1.body
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (places : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (front : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (fronts : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fronts)
  | some i =>
    let i1 ← i - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) places i1
    let b ← alloc.vec.Vec.is_empty Global v
    if b
    then ok (cont (iter1, fronts))
    else
      let i2 ← i - 1#usize
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) replies i2
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) v1 { «end» := front }
      let fronts1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 fronts s
      ok (cont (iter1, fronts1))

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::check_fronts]: loop 1:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Opened.check_fronts_loop1
  (iter : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (places : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (fronts : alloc.vec.Vec Std.U8) (front : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, fronts1) => coordinator.Opened.check_fronts_loop1.body replies
      places front iter1 fronts1)
    (iter, fronts)

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::check_fronts]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Opened.check_fronts
  (self : coordinator.Opened) (group : shape.Group)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (coordinator.Checking × (alloc.vec.Vec Std.U8))
    (coordinator.Stopped (coordinator.Opened × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))))
  := do
  let r ← coordinator.Opened.on self group
  match r with
  | core.result.Result.Ok _ =>
    let i ← group.n + 1#usize
    let (places, fronts) ←
      coordinator.Opened.check_fronts_loop0 { start := 1#usize, «end» := i }
        self group.list group.row group.basis group.n group.f replies
        (alloc.vec.Vec.new (alloc.vec.Vec Std.Usize)) (alloc.vec.Vec.new
        Std.U8)
    let s := alloc.vec.Vec.deref places
    let i1 ← coordinator.passed s
    let i2 ← shape.Group.quorum group
    if i1 < i2
    then
      let s1 ←
        coordinator.stop coordinator.Fault.TooFew (alloc.vec.Vec.new Std.U8)
          (self, replies)
      ok (core.result.Result.Err s1)
    else
      let front ← coordinator.body_at group self.shape 0#usize
      let i3 ← group.n + 1#usize
      let fronts1 ←
        coordinator.Opened.check_fronts_loop1 { start := 1#usize, «end» := i3 }
          replies places fronts front
      let c ← coordinator.Checking.new group self replies places
      ok (core.result.Result.Ok (c, fronts1))
  | core.result.Result.Err fault =>
    let s ← coordinator.stop fault (alloc.vec.Vec.new Std.U8) (self, replies)
    ok (core.result.Result.Err s)

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::parcel]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Checking.parcel
  (self : coordinator.Checking) (i : Std.Usize) (l : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i1 ← i - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.places i1
  let i2 ← l - 1#usize
  let «from» ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i2
  let i3 ← i - 1#usize
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.places i3
  let «to» ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1 l
  if «to» > «from»
  then
    let i4 ← i - 1#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.replies i4
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v2
      { start := «from», «end» := «to» }
  else
    let i4 := alloc.vec.Vec.len self.places
    let i5 ← i - 1#usize
    let i6 ← i4 * i5
    let i7 ← i6 + l
    let i8 ← i7 - 1#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.apart i8
    ok (alloc.vec.Vec.deref v2)

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::shows]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Checking.shows
  (self : coordinator.Checking) (i : Std.Usize) (l : Std.Usize) :
  Result Bool
  := do
  if i < 1#usize
  then ok false
  else
    let i1 := alloc.vec.Vec.len self.places
    if i > i1
    then ok false
    else
      if l < 1#usize
      then ok false
      else
        let i2 ← i - 1#usize
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.Usize)) self.places i2
        let i3 := alloc.vec.Vec.len v
        if l >= i3
        then ok false
        else
          let i4 ← i - 1#usize
          let v1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.Usize)) self.places i4
          let i5 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) v1 l
          let i6 ← i - 1#usize
          let v2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.Usize)) self.places i6
          let i7 ← l - 1#usize
          let i8 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) v2 i7
          if i5 > i8
          then ok true
          else
            let i9 := alloc.vec.Vec.len self.places
            let i10 ← i - 1#usize
            let i11 ← i9 * i10
            let i12 ← i11 + l
            let i13 ← i12 - 1#usize
            let v3 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (alloc.vec.Vec Std.U8)) self.apart i13
            let b ← alloc.vec.Vec.is_empty Global v3
            ok (¬ b)

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::shown]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Checking.shown_loop0.body
  (self : coordinator.Checking) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (request : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done request)
  | some i =>
    let b ← coordinator.Checking.shows self i l
    if b
    then
      let request1 ← alloc.vec.Vec.push request 1#u8
      ok (cont (iter1, request1))
    else
      let request1 ← alloc.vec.Vec.push request 0#u8
      ok (cont (iter1, request1))

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::shown]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Checking.shown_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Checking)
  (l : Std.Usize) (request : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, request1) => coordinator.Checking.shown_loop0.body self l
      iter1 request1)
    (iter, request)

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::shown]: loop body 1:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Checking.shown_loop1.body
  (a : Array Std.U8 96#usize) (s : shape.Shape) (t : nilas.certificate.Terms)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v5 : alloc.vec.Vec Bool)
  (l : Std.Usize) (front : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (request : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done request)
  | some i =>
    let b ←
      coordinator.Checking.shows
        {
          opened :=
            {
              group := a,
              shape := s,
              terms := t,
              sid := a1,
              lives := v,
              keys := v1
            },
          replies := v2,
          places := v3,
          apart := v4,
          out := v5
        } i l
    if b
    then
      let i1 ← i - 1#usize
      let v6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v2 i1
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) v6 { «end» := front }
      let request1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request s1
      let s2 ←
        coordinator.Checking.parcel
          {
            opened :=
              {
                group := a,
                shape := s,
                terms := t,
                sid := a1,
                lives := v,
                keys := v1
              },
            replies := v2,
            places := v3,
            apart := v4,
            out := v5
          } i l
      let request2 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request1 s2
      ok (cont (iter1, request2))
    else ok (cont (iter1, request))

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::shown]: loop 1:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Checking.shown_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 96#usize)
  (s : shape.Shape) (t : nilas.certificate.Terms) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v5 : alloc.vec.Vec Bool)
  (l : Std.Usize) (request : alloc.vec.Vec Std.U8) (front : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, request1) => coordinator.Checking.shown_loop1.body a s t a1 v
      v1 v2 v3 v4 v5 l front iter1 request1)
    (iter, request)

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::shown]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Checking.shown
  (self : coordinator.Checking) (group : shape.Group) (l : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← group.n + 1#usize
  let request ←
    coordinator.Checking.shown_loop0 { start := 1#usize, «end» := i } self l
      (alloc.vec.Vec.new Std.U8)
  let front ← coordinator.body_at group self.opened.shape 0#usize
  let i1 ← group.n + 1#usize
  coordinator.Checking.shown_loop1 { start := 1#usize, «end» := i1 }
    self.opened.group self.opened.shape self.opened.terms self.opened.sid
    self.opened.lives self.opened.keys self.replies self.places self.apart
    self.out l request front

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::check]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Opened.check_loop0.body
  (self : coordinator.Opened) (l : nilas.list.List) (r : nilas.params.Row)
  (b : nilas.list.Basis) (i : Std.Usize) (i1 : Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (places : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize))) (alloc.vec.Vec (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some i2 =>
    let i3 := alloc.vec.Vec.len replies
    if i2 <= i3
    then
      let i4 ← i2 - 1#usize
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) replies i4
      let s := alloc.vec.Vec.deref v
      let v1 ←
        coordinator.Opened.cut self
          { list := l, row := r, basis := b, n := i, f := i1 } i2 s
      let places1 ← alloc.vec.Vec.push places v1
      ok (cont (iter1, places1))
    else
      let places1 ← alloc.vec.Vec.push places (alloc.vec.Vec.new Std.Usize)
      ok (cont (iter1, places1))

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::check]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Opened.check_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Opened)
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (places : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, places1) => coordinator.Opened.check_loop0.body self l r b i
      i1 replies iter1 places1)
    (iter, places)

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::check]: loop body 1:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Opened.check_loop1.body
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (checking : coordinator.Checking)
  (iter : core.ops.range.Range Std.Usize)
  (requests : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done requests)
  | some l1 =>
    let v ←
      coordinator.Checking.shown checking
        { list := l, row := r, basis := b, n := i, f := i1 } l1
    let requests1 ← alloc.vec.Vec.push requests v
    ok (cont (iter1, requests1))

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::check]: loop 1:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Opened.check_loop1
  (iter : core.ops.range.Range Std.Usize) (l : nilas.list.List)
  (r : nilas.params.Row) (b : nilas.list.Basis) (i : Std.Usize)
  (i1 : Std.Usize) (checking : coordinator.Checking)
  (requests : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, requests1) => coordinator.Opened.check_loop1.body l r b i i1
      checking iter1 requests1)
    (iter, requests)

/-- [range_keys::coordinator::{range_keys::coordinator::Opened}::check]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Opened.check
  (self : coordinator.Opened) (group : shape.Group)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (coordinator.Checking × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (coordinator.Stopped (coordinator.Opened ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)))))
  := do
  let r ← coordinator.Opened.on self group
  match r with
  | core.result.Result.Ok _ =>
    let i ← group.n + 1#usize
    let places ←
      coordinator.Opened.check_loop0 { start := 1#usize, «end» := i } self
        group.list group.row group.basis group.n group.f replies
        (alloc.vec.Vec.new (alloc.vec.Vec Std.Usize))
    let s := alloc.vec.Vec.deref places
    let i1 ← coordinator.passed s
    let i2 ← shape.Group.quorum group
    if i1 < i2
    then
      let s1 ←
        coordinator.stop coordinator.Fault.TooFew (alloc.vec.Vec.new Std.U8)
          (self, replies)
      ok (core.result.Result.Err s1)
    else
      let checking ← coordinator.Checking.new group self replies places
      let i3 ← group.n + 1#usize
      let requests ←
        coordinator.Opened.check_loop1 { start := 1#usize, «end» := i3 }
          group.list group.row group.basis group.n group.f checking
          (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
      ok (core.result.Result.Ok (checking, requests))
  | core.result.Result.Err fault =>
    let s ← coordinator.stop fault (alloc.vec.Vec.new Std.U8) (self, replies)
    ok (core.result.Result.Err s)

/-- [range_keys::coordinator::complaints]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.complaints_loop.body
  (verdict : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some i =>
    let i1 ← Slice.index_usize verdict i
    if i1 = keygen.COMPLAINT
    then let count1 ← count + 1#usize
         ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [range_keys::coordinator::complaints]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.complaints_loop
  (iter : core.ops.range.Range Std.Usize) (verdict : Slice Std.U8)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => coordinator.complaints_loop.body verdict iter1
      count1)
    (iter, count)

/-- [range_keys::coordinator::complaints]:
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.complaints
  (group : shape.Group) (verdict : Slice Std.U8) : Result Std.Usize := do
  coordinator.complaints_loop { start := 0#usize, «end» := group.n } verdict
    0#usize

/-- [range_keys::coordinator::whole]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.whole
  (group : shape.Group) (verdict : Slice Std.U8) : Result Bool := do
  let i := Slice.len verdict
  if i >= group.n
  then
    let i1 := Slice.len verdict
    let i2 ← coordinator.complaints group verdict
    let i3 ← 64#usize * i2
    let i4 ← group.n + i3
    ok (i1 = i4)
  else ok false

/-- [range_keys::coordinator::heard]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.heard_loop.body
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (verdicts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some l1 =>
    let i2 := Slice.len verdicts
    if l1 < i2
    then
      let v ← Slice.index_usize verdicts l1
      let s := alloc.vec.Vec.deref v
      let b1 ←
        coordinator.whole { list := l, row := r, basis := b, n := i, f := i1 }
          s
      if b1
      then let count1 ← count + 1#usize
           ok (cont (iter1, count1))
      else ok (cont (iter1, count))
    else ok (cont (iter1, count))

/-- [range_keys::coordinator::heard]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.heard_loop
  (iter : core.ops.range.Range Std.Usize) (l : nilas.list.List)
  (r : nilas.params.Row) (b : nilas.list.Basis) (i : Std.Usize)
  (i1 : Std.Usize) (verdicts : Slice (alloc.vec.Vec Std.U8))
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => coordinator.heard_loop.body l r b i i1 verdicts
      iter1 count1)
    (iter, count)

/-- [range_keys::coordinator::heard]:
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.heard
  (group : shape.Group) (verdicts : Slice (alloc.vec.Vec Std.U8)) :
  Result Std.Usize
  := do
  coordinator.heard_loop { start := 0#usize, «end» := group.n } group.list
    group.row group.basis group.n group.f verdicts 0#usize

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::supply]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Checking.supply
  (self : coordinator.Checking) (group : shape.Group) (i : Std.Usize)
  (l : Std.Usize) (parcel : Slice Std.U8) :
  Result (Bool × coordinator.Checking)
  := do
  let r ← coordinator.Opened.on self.opened group
  let b ← core.result.Result.is_err r
  if b
  then ok (false, self)
  else
    if i < 1#usize
    then ok (false, self)
    else
      if i > group.n
      then ok (false, self)
      else
        if l < 1#usize
        then ok (false, self)
        else
          if l > group.n
          then ok (false, self)
          else
            if i = l
            then ok (false, self)
            else
              let i1 ← i - 1#usize
              let v ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  (alloc.vec.Vec Std.Usize)) self.places i1
              let b1 ← alloc.vec.Vec.is_empty Global v
              if b1
              then ok (false, self)
              else
                let i2 ← l - 1#usize
                let v1 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    (alloc.vec.Vec Std.U8)) self.opened.keys i2
                let b2 ← alloc.vec.Vec.is_empty Global v1
                if b2
                then ok (false, self)
                else
                  let i3 := Slice.len parcel
                  let i4 ← deal.parcel_len group self.opened.shape i l
                  if i3 != i4
                  then ok (false, self)
                  else
                    let i5 ← l - 1#usize
                    let v2 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
                        Std.U8)) self.opened.keys i5
                    let i6 ← i - 1#usize
                    let i7 ← 64#usize * i6
                    let i8 ← 64#usize * i
                    let s ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v2
                        { start := i7, «end» := i8 }
                    let leaf ← label.leaf s parcel
                    let i9 ← i - 1#usize
                    let v3 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
                        Std.U8)) self.replies i9
                    let s1 := alloc.vec.Vec.deref v3
                    let i10 ← l - 1#usize
                    let i11 ← 64#usize * i10
                    let i12 ← 128#usize + i11
                    let b3 ← nilas.commit.digest_at s1 i12 leaf
                    if b3
                    then
                      let b4 ← coordinator.Checking.shows self i l
                      if b4
                      then ok (true, self)
                      else
                        let v4 ←
                          alloc.slice.Slice.to_vec core.clone.CloneU8 parcel
                        let i13 ← i - 1#usize
                        let i14 ← group.n * i13
                        let i15 ← i14 + l
                        let i16 ← i15 - 1#usize
                        let (_, index_mut_back) ←
                          alloc.vec.Vec.index_mut
                            (core.slice.index.SliceIndexUsizeSlice
                            (alloc.vec.Vec Std.U8)) self.apart i16
                        let v5 := index_mut_back v4
                        ok (true, { self with apart := v5 })
                    else ok (false, self)

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::leave_out]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Checking.leave_out
  (self : coordinator.Checking) (i : Std.Usize) :
  Result coordinator.Checking
  := do
  if i >= 1#usize
  then
    let i1 := alloc.vec.Vec.len self.out
    if i <= i1
    then
      let i2 ← i - 1#usize
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          self.out i2
      let v := index_mut_back true
      ok { self with out := v }
    else ok self
  else ok self

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::convicts]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Checking.convicts
  (self : coordinator.Checking) (group : shape.Group) (i : Std.Usize)
  (l : Std.Usize) (seed : Array Std.U8 64#usize) :
  Result Bool
  := do
  let b ← coordinator.Checking.shows self i l
  if b
  then
    let i1 ← l - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.opened.keys i1
    let s := alloc.vec.Vec.deref v
    let i2 ← i - 1#usize
    let i3 ← 64#usize * i2
    let v1 ← ext.kem_key seed
    let s1 := alloc.vec.Vec.deref v1
    let a ← label.key s1
    let b1 ← nilas.commit.digest_at s i3 a
    if b1
    then
      let i4 ← i - 1#usize
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.replies i4
      let i5 ← shape.Group.header_len group
      let header ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) v2 { «end» := i5 }
      let parcel ← coordinator.Checking.parcel self i l
      let secret ← deal.secret_of seed parcel
      let r ←
        deal.receive group self.opened.shape self.opened.sid i l header parcel
          secret
      core.result.Result.is_err r
    else ok false
  else ok false

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::judge]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Checking.judge_loop.body
  (self : coordinator.Checking) (l : nilas.list.List) (r : nilas.params.Row)
  (b : nilas.list.Basis) («at» : Std.Usize) (i : Std.Usize) (l1 : Std.Usize)
  (verdict : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (convicted : Slice Bool) (named : Slice Bool) (at1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Bool) × (Slice
    Bool) × Std.Usize) ((Slice Bool) × (Slice Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (convicted, named))
  | some i1 =>
    let i2 ← i1 - 1#usize
    let i3 ← Slice.index_usize verdict i2
    if i3 = keygen.COMPLAINT
    then
      let a ← nilas.commit.digest_from verdict at1
      let b1 ←
        coordinator.Checking.convicts self
          { list := l, row := r, basis := b, n := «at», f := i } i1 l1 a
      let (convicted1, named1, iter2) ←
        if b1
        then
          do
          let i4 ← i1 - 1#usize
          let s ← Slice.update convicted i4 true
          let i5 ← i1 - 1#usize
          let s1 ← Slice.update named i5 true
          ok (s, s1, iter1)
        else
          do
          let b2 ← coordinator.Checking.shows self i1 l1
          let s ←
            if b2
            then do
                 let i4 ← l1 - 1#usize
                 Slice.update named i4 true
            else ok named
          ok (convicted, s, iter1)
      let at2 ← at1 + 64#usize
      ok (cont (iter2, convicted1, named1, at2))
    else ok (cont (iter1, convicted, named, at1))

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::judge]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Checking.judge_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Checking)
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  («at» : Std.Usize) (i : Std.Usize) (l1 : Std.Usize) (verdict : Slice Std.U8)
  (convicted : Slice Bool) (named : Slice Bool) (at1 : Std.Usize) :
  Result ((Slice Bool) × (Slice Bool))
  := do
  loop
    (fun (iter1, convicted1, named1, at2) =>
      coordinator.Checking.judge_loop.body self l r b «at» i l1 verdict iter1
      convicted1 named1 at2)
    (iter, convicted, named, at1)

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::judge]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Checking.judge
  (self : coordinator.Checking) (group : shape.Group) (l : Std.Usize)
  (verdict : Slice Std.U8) (convicted : Slice Bool) (named : Slice Bool) :
  Result ((Slice Bool) × (Slice Bool))
  := do
  let b ← coordinator.whole group verdict
  if b
  then
    let i ← group.n + 1#usize
    coordinator.Checking.judge_loop { start := 1#usize, «end» := i } self
      group.list group.row group.basis group.n group.f l verdict convicted
      named group.n
  else ok (convicted, named)

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::count]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Checking.count_loop0.body
  (o : coordinator.Opened) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Bool)
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (verdicts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (convicted : alloc.vec.Vec Bool)
  (named : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × (alloc.vec.Vec Bool)) ((alloc.vec.Vec Bool) × (alloc.vec.Vec Bool)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (convicted, named))
  | some l1 =>
    let i2 := Slice.len verdicts
    if l1 <= i2
    then
      let i3 ← l1 - 1#usize
      let v4 ← Slice.index_usize verdicts i3
      let s := alloc.vec.Vec.deref v4
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut convicted)
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut named)
      let (s3, s4) ←
        coordinator.Checking.judge
          { opened := o, replies := v, places := v1, apart := v2, out := v3 }
          { list := l, row := r, basis := b, n := i, f := i1 } l1 s s1 s2
      let named1 := deref_mut_back1 s4
      let convicted1 := deref_mut_back s3
      ok (cont (iter1, convicted1, named1))
    else ok (cont (iter1, convicted, named))

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::count]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Checking.count_loop0
  (iter : core.ops.range.Range Std.Usize) (o : coordinator.Opened)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Bool)
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (verdicts : Slice (alloc.vec.Vec Std.U8))
  (convicted : alloc.vec.Vec Bool) (named : alloc.vec.Vec Bool) :
  Result ((alloc.vec.Vec Bool) × (alloc.vec.Vec Bool))
  := do
  loop
    (fun (iter1, convicted1, named1) => coordinator.Checking.count_loop0.body o
      v v1 v2 v3 l r b i i1 verdicts iter1 convicted1 named1)
    (iter, convicted, named)

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::count]: loop body 1:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Checking.count_loop1.body
  (o : coordinator.Opened) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v2 : alloc.vec.Vec Bool)
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (barred : Slice Std.U8)
  (convicted : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (dealers : alloc.vec.Vec Std.U8)
  (dealings : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (headers : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8))
    (coordinator.Opened × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (o, dealers, dealings, headers))
  | some i2 =>
    let i3 ← i2 - 1#usize
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v1 i3
    let b1 ← alloc.vec.Vec.is_empty Global v3
    let (iter2, dropped) ←
      if b1
      then ok (iter1, true)
      else
        do
        let i4 ← i2 - 1#usize
        let b2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v2
            i4
        let b3 : Bool ←
          if b2
          then ok true
          else
            do
            let i5 ← i2 - 1#usize
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
              convicted i5
        ok (iter1, b3)
    if dropped
    then
      let dealings1 ← alloc.vec.Vec.push dealings (alloc.vec.Vec.new Std.U8)
      ok (cont (iter2, dealers, dealings1, headers))
    else
      let i4 ← lift (UScalar.cast .U8 i2)
      let o2 ← nilas.list.place_of barred i4
      let b2 := core.option.Option.is_some o2
      if b2
      then
        let dealings1 ← alloc.vec.Vec.push dealings (alloc.vec.Vec.new Std.U8)
        ok (cont (iter2, dealers, dealings1, headers))
      else
        let i5 ← i2 - 1#usize
        let v4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) v i5
        let i6 ←
          shape.Group.header_len
            { list := l, row := r, basis := b, n := i, f := i1 }
        let header ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U8) v4 { «end» := i6 }
        let i7 ← lift (UScalar.cast .U8 i2)
        let a ← label.header o.sid i7 header
        let s ← lift (Array.to_slice a)
        let headers1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 headers s
        let i8 ← i2 - 1#usize
        let v5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) v i8
        let i9 ← i2 - 1#usize
        let v6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.Usize)) v1 i9
        let i10 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v6 0#usize
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U8) v5 { «end» := i10 }
        let v7 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        let dealings1 ← alloc.vec.Vec.push dealings v7
        let i11 ← lift (UScalar.cast .U8 i2)
        let dealers1 ← alloc.vec.Vec.push dealers i11
        ok (cont (iter2, dealers1, dealings1, headers1))

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::count]: loop 1:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Checking.count_loop1
  (iter : core.ops.range.Range Std.Usize) (o : coordinator.Opened)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v2 : alloc.vec.Vec Bool)
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (barred : Slice Std.U8)
  (convicted : alloc.vec.Vec Bool) (dealers : alloc.vec.Vec Std.U8)
  (dealings : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (headers : alloc.vec.Vec Std.U8) :
  Result (coordinator.Opened × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, dealers1, dealings1, headers1) =>
      coordinator.Checking.count_loop1.body o v v1 v2 l r b i i1 barred
      convicted iter1 dealers1 dealings1 headers1)
    (iter, dealers, dealings, headers)

/-- [range_keys::coordinator::{range_keys::coordinator::Checking}::count]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Checking.count
  (self : coordinator.Checking) (group : shape.Group)
  (verdicts : Slice (alloc.vec.Vec Std.U8)) (barred : Slice Std.U8)
  (salt : Array Std.U8 32#usize) :
  Result (core.result.Result (coordinator.Counted × (alloc.vec.Vec Std.U8))
    (coordinator.Stopped coordinator.Checking))
  := do
  let r ← coordinator.Opened.on self.opened group
  match r with
  | core.result.Result.Ok _ =>
    let i ← coordinator.heard group verdicts
    let i1 ← shape.Group.quorum group
    if i < i1
    then
      let s ←
        coordinator.stop coordinator.Fault.TooFew (alloc.vec.Vec.new Std.U8)
          self
      ok (core.result.Result.Err s)
    else
      let convicted ← alloc.vec.from_elem core.clone.CloneBool false group.n
      let named ← alloc.vec.from_elem core.clone.CloneBool false group.n
      let i2 ← group.n + 1#usize
      let (convicted1, named1) ←
        coordinator.Checking.count_loop0 { start := 1#usize, «end» := i2 }
          self.opened self.replies self.places self.apart self.out group.list
          group.row group.basis group.n group.f verdicts convicted named
      let i3 ← group.n + 1#usize
      let (o, dealers, dealings, headers) ←
        coordinator.Checking.count_loop1 { start := 1#usize, «end» := i3 }
          self.opened self.replies self.places self.out group.list group.row
          group.basis group.n group.f barred convicted1 (alloc.vec.Vec.new
          Std.U8) (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) (alloc.vec.Vec.new
          Std.U8)
      let s := alloc.vec.Vec.deref named1
      let named2 ← coordinator.marked s
      let i4 := alloc.vec.Vec.len dealers
      let i5 ← group.f + 1#usize
      if i4 < i5
      then
        let s1 ←
          coordinator.stop coordinator.Fault.Spoiled named2
            { self with opened := o }
        ok (core.result.Result.Err s1)
      else
        let s1 := alloc.vec.Vec.deref dealers
        let s2 := alloc.vec.Vec.deref headers
        let deal1 ← label.deal o.sid salt s1 s2
        let s3 ← lift (Array.to_slice salt)
        let request ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
        let s4 := alloc.vec.Vec.deref dealers
        let request1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request s4
        ok (core.result.Result.Ok
          ({ opened := o, dealings, dealers, deal := deal1, named := named2 },
          request1))
  | core.result.Result.Err fault =>
    let s ← coordinator.stop fault (alloc.vec.Vec.new Std.U8) self
    ok (core.result.Result.Err s)

/-- [range_keys::coordinator::shuffled]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.shuffled_loop.body
  (passing : Slice Std.U8) (draws : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (order : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done order)
  | some j =>
    let i ← Slice.index_usize draws j
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 := Slice.len passing
    let i3 ← i2 - j
    let i4 ← i1 % i3
    let r ← j + i4
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut order)
    let s1 ← core.slice.Slice.swap s j r
    let order1 := deref_mut_back s1
    ok (cont (iter1, order1))

/-- [range_keys::coordinator::shuffled]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.shuffled_loop
  (iter : core.ops.range.Range Std.Usize) (passing : Slice Std.U8)
  (draws : Slice Std.U32) (order : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, order1) => coordinator.shuffled_loop.body passing draws iter1
      order1)
    (iter, order)

/-- [range_keys::coordinator::shuffled]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.shuffled
  (passing : Slice Std.U8) (draws : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let order ← alloc.slice.Slice.to_vec core.clone.CloneU8 passing
  let i := Slice.len passing
  coordinator.shuffled_loop { start := 0#usize, «end» := i } passing draws
    order

/-- [range_keys::coordinator::first_of]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.first_of_loop.body
  (order : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (marks : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done marks)
  | some j =>
    let i ← Slice.index_usize order j
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
        marks i2
    let marks1 := index_mut_back true
    ok (cont (iter1, marks1))

/-- [range_keys::coordinator::first_of]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.first_of_loop
  (iter : core.ops.range.Range Std.Usize) (order : Slice Std.U8)
  (marks : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, marks1) => coordinator.first_of_loop.body order iter1 marks1)
    (iter, marks)

/-- [range_keys::coordinator::first_of]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.first_of
  (group : shape.Group) (order : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let marks ← alloc.vec.from_elem core.clone.CloneBool false group.n
  let i ← group.f + 1#usize
  let marks1 ←
    coordinator.first_of_loop { start := 0#usize, «end» := i } order marks
  let s := alloc.vec.Vec.deref marks1
  coordinator.marked s

/-- [range_keys::coordinator::besides]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.besides_loop.body
  (named : Slice Std.U8) (listed : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize listed j
    let o1 ← nilas.list.place_of named i
    let b := core.option.Option.is_none o1
    if b
    then
      let i1 ← Slice.index_usize listed j
      let out1 ← alloc.vec.Vec.push out i1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [range_keys::coordinator::besides]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.besides_loop
  (iter : core.ops.range.Range Std.Usize) (named : Slice Std.U8)
  (listed : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.besides_loop.body named listed iter1
      out1)
    (iter, out)

/-- [range_keys::coordinator::besides]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.besides
  (named : Slice Std.U8) (listed : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len listed
  coordinator.besides_loop { start := 0#usize, «end» := i } named listed
    (alloc.vec.Vec.new Std.U8)

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::digest]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Counted.digest
  (self : coordinator.Counted) (group : shape.Group) (i : Std.U8)
  (a : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i1 ← coordinator.digests_at group
  let i2 ← 64#usize * a
  let «at» ← i1 + i2
  let i3 ← lift (UScalar.cast .Usize i)
  let i4 ← i3 - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.dealings i4
  let i5 ← «at» + 64#usize
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
    { start := «at», «end» := i5 }

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::body]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Counted.body
  (self : coordinator.Counted) (group : shape.Group) (i : Std.U8)
  (a : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let «from» ← coordinator.body_at group self.opened.shape a
  let i1 ← a + 1#usize
  let «to» ← coordinator.body_at group self.opened.shape i1
  let i2 ← lift (UScalar.cast .Usize i)
  let i3 ← i2 - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.dealings i3
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
    { start := «from», «end» := «to» }

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::passes]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Counted.passes_loop.body
  (self : coordinator.Counted) (a : Array Std.U8 96#usize)
  (shape1 : shape.Shape) (t : nilas.certificate.Terms)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U8)
  (group : shape.Group) (i : Std.U8) (opened : Slice Std.U32)
  (spare : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.U32) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Bool) ((alloc.vec.Vec Std.U32) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (values, good))
  | some j =>
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        spare j
    let i1 ← shape.LOT
    let i2 ← i1 * a3
    let i3 ← shape.LOT
    let i4 ← i3 * a3
    let i5 ← i4 + shape.SEED
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) values { start := i2, «end» := i5 }
    let i6 ← shape.SEED * j
    let i7 ← j + 1#usize
    let i8 ← shape.SEED * i7
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) opened { start := i6, «end» := i8 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let values1 := index_mut_back s2
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values1)
    let (digest, s4, body) ←
      lot.form group self.opened.shape a1 i a3 s3 a3 (alloc.vec.Vec.new Std.U8)
    let s5 ← lift (Array.to_slice digest)
    let s6 ←
      coordinator.Counted.digest
        {
          opened :=
            {
              group := a,
              shape := shape1,
              terms := t,
              sid := a1,
              lives := v,
              keys := v1
            },
          dealings := v2,
          dealers := v3,
          deal := a2,
          named := v4
        } group i a3
    let b ← wire.equal s5 s6
    if b
    then
      let s7 := alloc.vec.Vec.deref body
      let s8 ←
        coordinator.Counted.body
          {
            opened :=
              {
                group := a,
                shape := shape1,
                terms := t,
                sid := a1,
                lives := v,
                keys := v1
              },
            dealings := v2,
            dealers := v3,
            deal := a2,
            named := v4
          } group i a3
      let b1 ← wire.equal s7 s8
      if b1
      then let values2 := deref_mut_back s4
           ok (cont (iter1, values2, good))
      else let values2 := deref_mut_back s4
           ok (cont (iter1, values2, false))
    else let values2 := deref_mut_back s4
         ok (cont (iter1, values2, false))

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::passes]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Counted.passes_loop
  (self : coordinator.Counted) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U8 96#usize) (shape1 : shape.Shape)
  (t : nilas.certificate.Terms) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U8)
  (group : shape.Group) (i : Std.U8) (opened : Slice Std.U32)
  (spare : alloc.vec.Vec Std.Usize) (values : alloc.vec.Vec Std.U32)
  (good : Bool) :
  Result ((alloc.vec.Vec Std.U32) × Bool)
  := do
  loop
    (fun (iter1, values1, good1) => coordinator.Counted.passes_loop.body self a
      shape1 t a1 v v1 v2 v3 a2 v4 group i opened spare iter1 values1 good1)
    (iter, values, good)

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::passes]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Counted.passes
  (self : coordinator.Counted) (group : shape.Group) (i : Std.U8)
  (opened : Slice Std.U32) :
  Result Bool
  := do
  let s ← lot.sort group self.opened.shape self.deal i
  let i1 ← shape.Shape.lots self.opened.shape group
  let i2 ← shape.LOT
  let i3 ← i2 * i1
  let values ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i3
  let i4 := alloc.vec.Vec.len s.spare
  let (values1, good) ←
    coordinator.Counted.passes_loop self { start := 0#usize, «end» := i4 }
      self.opened.group self.opened.shape self.opened.terms self.opened.sid
      self.opened.lives self.opened.keys self.dealings self.dealers self.deal
      self.named group i opened s.spare values true
  let s1 := alloc.vec.Vec.deref values1
  let again ←
    keygen.spot_values group self.opened.shape self.deal i s1
      (alloc.vec.Vec.new Std.U32)
  if good
  then let s2 := alloc.vec.Vec.deref again
       deal.same_values s2 opened
  else ok false

/-- [range_keys::coordinator::reduced]: loop body 1:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.reduced_loop0_loop0.body
  (v : Array (Array Std.U32 256#usize) 6#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Array.index_usize v i
    let i1 ← Array.index_usize a j
    let i2 ← mldsa.ring.reduce_once i1
    let (a1, index_mut_back) ← Array.index_mut_usize out i
    let a2 ← Array.update a1 j i2
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [range_keys::coordinator::reduced]: loop 1:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.reduced_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : Array (Array Std.U32 256#usize) 6#usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) (i : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.reduced_loop0_loop0.body v i iter1 out1)
    (iter, out)

/-- [range_keys::coordinator::reduced]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.reduced_loop0.body
  (v : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      coordinator.reduced_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        v out i
    ok (cont (iter1, out1))

/-- [range_keys::coordinator::reduced]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.reduced_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : Array (Array Std.U32 256#usize) 6#usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.reduced_loop0.body v iter1 out1)
    (iter, out)

/-- [range_keys::coordinator::reduced]:
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.reduced
  (v : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  coordinator.reduced_loop0 { start := 0#usize, «end» := nilas.suite.K } v v

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::key_sum]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Counted.key_sum_loop.body
  (self : coordinator.Counted) (group : shape.Group) (makers : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Slice.index_usize makers j
    let s ← lot.sort group self.opened.shape self.deal i
    let i1 ← Slice.index_usize makers j
    let s1 ← coordinator.Counted.body self group i1 s.key
    let a ← nilas.vector.get_vector s1 0#usize nilas.vector.Q_BITS
    let a1 ← coordinator.reduced a
    let sum1 ← nilas.vector.add_rotated sum a1 0#u16
    ok (cont (iter1, sum1))

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::key_sum]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Counted.key_sum_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Counted)
  (group : shape.Group) (makers : Slice Std.U8)
  (sum : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, sum1) => coordinator.Counted.key_sum_loop.body self group
      makers iter1 sum1)
    (iter, sum)

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::key_sum]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Counted.key_sum
  (self : coordinator.Counted) (group : shape.Group) (makers : Slice Std.U8) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  let a := Array.repeat 256#usize 0#u32
  let sum := Array.repeat 6#usize a
  let i := Slice.len makers
  coordinator.Counted.key_sum_loop { start := 0#usize, «end» := i } self group
    makers sum

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::nonce_sum]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Counted.nonce_sum_loop.body
  (group : shape.Group) (self : coordinator.Counted) (l : nilas.list.List)
  (i : Std.Usize) (a : Array Std.I32 6#usize) (a1 : Array Std.I32 6#usize)
  (a2 : Array Std.I32 6#usize) (a3 : Array Std.I32 6#usize) (bits : Std.U32)
  (i1 : Std.U32) (i2 : Std.U32) (i3 : Std.U32) (i4 : Std.U32) (i5 : Std.U32)
  (i6 : Std.U32) (i7 : Std.U32) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (b : nilas.list.Basis) (i11 : Std.Usize) (i12 : Std.Usize)
  (layout : lot.Layout) (v : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let (i13, a4) ← lot.Layout.place layout v j
    let s ←
      coordinator.Counted.body self
        {
          list := l,
          row :=
            {
              t_max := i,
              s1 := a,
              s2 := a1,
              y1 := a2,
              y2 := a3,
              w_bits := bits,
              z_bits := i1,
              budget := i2,
              cap := i3,
              radius := i4,
              z_sup := i5,
              z_poly := i6,
              e_sup := i7,
              e_norm := i8,
              v0 := i9,
              vs := i10
            },
          basis := b,
          n := i11,
          f := i12
        } i13 a4
    let a5 ← nilas.vector.get_vector s 0#usize group.row.w_bits
    let sum1 ← nilas.vector.add_rotated_bits sum a5 0#u16 group.row.w_bits
    ok (cont (iter1, sum1))

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::nonce_sum]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Counted.nonce_sum_loop
  (group : shape.Group) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Counted) (l : nilas.list.List) (i : Std.Usize)
  (a : Array Std.I32 6#usize) (a1 : Array Std.I32 6#usize)
  (a2 : Array Std.I32 6#usize) (a3 : Array Std.I32 6#usize) (bits : Std.U32)
  (i1 : Std.U32) (i2 : Std.U32) (i3 : Std.U32) (i4 : Std.U32) (i5 : Std.U32)
  (i6 : Std.U32) (i7 : Std.U32) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (b : nilas.list.Basis) (i11 : Std.Usize) (i12 : Std.Usize)
  (layout : lot.Layout) (v : Std.Usize)
  (sum : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, sum1) => coordinator.Counted.nonce_sum_loop.body group self l
      i a a1 a2 a3 bits i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 b i11 i12 layout v iter1
      sum1)
    (iter, sum)

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::nonce_sum]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Counted.nonce_sum
  (self : coordinator.Counted) (group : shape.Group) (layout : lot.Layout)
  (v : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  let a := Array.repeat 256#usize 0#u32
  let sum := Array.repeat 6#usize a
  let i ← group.f + 1#usize
  coordinator.Counted.nonce_sum_loop group { start := 0#usize, «end» := i }
    self group.list group.row.t_max group.row.s1 group.row.s2 group.row.y1
    group.row.y2 group.row.w_bits group.row.z_bits group.row.budget
    group.row.cap group.row.radius group.row.z_sup group.row.z_poly
    group.row.e_sup group.row.e_norm group.row.v0 group.row.vs group.basis
    group.n group.f layout v sum

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::marks]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Counted.marks_loop.body
  (a : Array Std.U8 96#usize) (s : shape.Shape) (t : nilas.certificate.Terms)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U8)
  (group : shape.Group) (v5 : alloc.vec.Vec Std.U8)
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (i : Std.Usize)
  (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v7 =>
    let a3 ←
      coordinator.Counted.nonce_sum
        {
          opened :=
            {
              group := a,
              shape := s,
              terms := t,
              sid := a1,
              lives := v,
              keys := v1
            },
          dealings := v2,
          dealers := v3,
          deal := a2,
          named := v4
        } group { dealers := v5, kept := v6, nonces := i, width := i1 } v7
    let s1 ← lift (Array.to_slice a3)
    let bytes ←
      nilas.vector.put_polys (alloc.vec.Vec.new Std.U8) s1 nilas.suite.K
        group.row.w_bits
    let s2 := alloc.vec.Vec.deref bytes
    let a4 ← label.mark s2
    let s3 ← lift (Array.to_slice a4)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
    ok (cont (iter1, out1))

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::marks]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Counted.marks_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 96#usize)
  (s : shape.Shape) (t : nilas.certificate.Terms) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U8)
  (group : shape.Group) (v5 : alloc.vec.Vec Std.U8)
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (i : Std.Usize)
  (i1 : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.Counted.marks_loop.body a s t a1 v v1 v2
      v3 a2 v4 group v5 v6 i i1 iter1 out1)
    (iter, out)

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::marks]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Counted.marks
  (self : coordinator.Counted) (group : shape.Group) (passing : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let layout ← lot.Layout.new group self.opened.shape self.deal passing
  coordinator.Counted.marks_loop { start := 0#usize, «end» := layout.nonces }
    self.opened.group self.opened.shape self.opened.terms self.opened.sid
    self.opened.lives self.opened.keys self.dealings self.dealers self.deal
    self.named group layout.dealers layout.kept layout.nonces layout.width
    (alloc.vec.Vec.new Std.U8)

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::plan]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Counted.plan_loop.body
  (a : Array Std.U8 96#usize) (s : shape.Shape) (t : nilas.certificate.Terms)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U8)
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (each : Std.Usize)
  (opened : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (passing : alloc.vec.Vec Std.U8) (failing : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (passing, failing))
  | some j =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v3 j
    let i3 ← each * j
    let i4 ← j + 1#usize
    let i5 ← each * i4
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        opened { start := i3, «end» := i5 }
    let b1 ←
      coordinator.Counted.passes
        {
          opened :=
            {
              group := a,
              shape := s,
              terms := t,
              sid := a1,
              lives := v,
              keys := v1
            },
          dealings := v2,
          dealers := v3,
          deal := a2,
          named := v4
        } { list := l, row := r, basis := b, n := i, f := i1 } i2 s1
    if b1
    then
      let i6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v3 j
      let passing1 ← alloc.vec.Vec.push passing i6
      ok (cont (iter1, passing1, failing))
    else
      let i6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v3 j
      let failing1 ← alloc.vec.Vec.push failing i6
      ok (cont (iter1, passing, failing1))

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::plan]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Counted.plan_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 96#usize)
  (s : shape.Shape) (t : nilas.certificate.Terms) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U8)
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (each : Std.Usize)
  (opened : alloc.vec.Vec Std.U32) (passing : alloc.vec.Vec Std.U8)
  (failing : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, passing1, failing1) => coordinator.Counted.plan_loop.body a s
      t a1 v v1 v2 v3 a2 v4 l r b i i1 each opened iter1 passing1 failing1)
    (iter, passing, failing)

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::plan]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Counted.plan
  (self : coordinator.Counted) (group : shape.Group)
  (replies : Slice (alloc.vec.Vec Std.U8)) (seed : Array Std.U8 64#usize) :
  Result (core.result.Result (coordinator.Planned × (alloc.vec.Vec Std.U8))
    (coordinator.Stopped coordinator.Counted))
  := do
  let r ← coordinator.Opened.on self.opened group
  match r with
  | core.result.Result.Ok _ =>
    let i ← shape.Shape.spares self.opened.shape
    let i1 ← shape.SEED * i
    let each ← i1 + shape.SPOT_TESTS
    let i2 := alloc.vec.Vec.len self.dealers
    let len ← each * i2
    let (points, rows) ← coordinator.vectors group replies len
    let i3 ← 2#usize * len
    let i4 ← i3 + group.n
    let draws ← label.coordinator seed i4
    let s := alloc.vec.Vec.deref points
    let s1 := alloc.vec.Vec.deref rows
    let i5 ← 2#usize * len
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U32) draws { «end» := i5 }
    let o ← decode.robust s s1 group.f s2
    match o with
    | none =>
      let s3 ←
        coordinator.stop coordinator.Fault.TooFew (alloc.vec.Vec.new Std.U8)
          self
      ok (core.result.Result.Err s3)
    | some found =>
      let (opened, named) := found
      let i6 := alloc.vec.Vec.len self.dealers
      let (passing, failing) ←
        coordinator.Counted.plan_loop { start := 0#usize, «end» := i6 }
          self.opened.group self.opened.shape self.opened.terms self.opened.sid
          self.opened.lives self.opened.keys self.dealings self.dealers
          self.deal self.named group.list group.row group.basis group.n 
          group.f each opened (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new
          Std.U8)
      let b ← alloc.vec.Vec.is_empty Global failing
      let sure : Bool ←
        if b
        then ok true
        else
          let s3 := alloc.vec.Vec.deref points
          let s4 := alloc.vec.Vec.deref rows
          let s5 := alloc.vec.Vec.deref named
          let s6 := alloc.vec.Vec.deref opened
          decode.exact s3 s4 group.f s5 s6
      if sure
      then
        let s3 := alloc.vec.Vec.deref named
        let s4 := alloc.vec.Vec.deref failing
        let more ← coordinator.besides s3 s4
        let s5 := alloc.vec.Vec.deref more
        let named1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 named s5
        let i7 := alloc.vec.Vec.len passing
        let i8 ← group.f + 1#usize
        if i7 < i8
        then
          let s6 ← coordinator.stop coordinator.Fault.Spoiled named1 self
          ok (core.result.Result.Err s6)
        else
          let s6 := alloc.vec.Vec.deref passing
          let i9 ← 2#usize * len
          let s7 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              Std.U32) draws { start := i9 }
          let passing1 ← coordinator.shuffled s6 s7
          let s8 := alloc.vec.Vec.deref passing1
          let makers ← coordinator.first_of group s8
          let s9 := alloc.vec.Vec.deref makers
          let sum ← coordinator.Counted.key_sum self group s9
          let s10 ← lift (Array.to_slice sum)
          let request ←
            nilas.vector.put_polys (alloc.vec.Vec.new Std.U8) s10 nilas.suite.K
              nilas.vector.Q_BITS
          let s11 := alloc.vec.Vec.deref makers
          let request1 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request s11
          let i10 := alloc.vec.Vec.len passing1
          let i11 ← lift (UScalar.cast .U8 i10)
          let request2 ← alloc.vec.Vec.push request1 i11
          let s12 := alloc.vec.Vec.deref passing1
          let request3 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request2 s12
          let s13 := alloc.vec.Vec.deref passing1
          let marks ← coordinator.Counted.marks self group s13
          let s14 := alloc.vec.Vec.deref marks
          let request4 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request3 s14
          let s15 := alloc.vec.Vec.deref request4
          let digest ← label.plan self.deal s15
          ok (core.result.Result.Ok
            ({
               counted := self,
               plan := { passing := passing1, makers, sum, marks },
               digest,
               named := named1
             }, request4))
      else
        let s3 ← coordinator.stop coordinator.Fault.TooFew named self
        ok (core.result.Result.Err s3)
  | core.result.Result.Err fault =>
    let s ← coordinator.stop fault (alloc.vec.Vec.new Std.U8) self
    ok (core.result.Result.Err s)

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::false_opening]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Counted.false_opening_loop.body
  (self : coordinator.Counted) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (found : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (group : shape.Group) (bad : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × shape.Group × Std.U8)
    Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v j
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        j
    let i1 ← shape.SEED_LEN
    let i2 ← i1 * j
    let opening ← wire.seed_at found i2
    let i3 ← shape.Shape.key_lots self.opened.shape
    let (group1, (digest, _)) ←
      if a < i3
      then
        do
        let i4 ← lift (UScalar.cast .U16 a)
        let p ← label.commit_key self.opened.sid i i4 opening
        ok (group, p)
      else
        do
        let i4 ← lift (UScalar.cast .U16 a)
        let p ←
          label.commit_nonce self.opened.sid i i4 opening group.row.w_bits
        ok (group, p)
    if bad = 0#u8
    then
      let s := alloc.vec.Vec.deref v2
      let i4 ← 64#usize * j
      let b ← nilas.commit.digest_at s i4 digest
      if b
      then ok (cont (iter1, group1, bad))
      else ok (cont (iter1, group1, i))
    else ok (cont (iter1, group1, bad))

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::false_opening]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Counted.false_opening_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Counted)
  (group : shape.Group) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (found : Slice Std.U8) (bad : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, group1, bad1) => coordinator.Counted.false_opening_loop.body
      self v v1 v2 found iter1 group1 bad1)
    (iter, group, bad)

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::false_opening]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Counted.false_opening
  (self : coordinator.Counted) (group : shape.Group)
  (sought : coordinator.Sought) (found : Slice Std.U8) :
  Result Std.U8
  := do
  let i := alloc.vec.Vec.len sought.dealers
  coordinator.Counted.false_opening_loop { start := 0#usize, «end» := i } self
    group sought.dealers sought.lots sought.digests found 0#u8

/-- [range_keys::coordinator::seeds_as_bytes]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.seeds_as_bytes_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← shape.SEED * j
    let a ← wire.seed_bytes values i
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [range_keys::coordinator::seeds_as_bytes]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.seeds_as_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.seeds_as_bytes_loop.body values iter1
      out1)
    (iter, out)

/-- [range_keys::coordinator::seeds_as_bytes]:
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.seeds_as_bytes
  (values : Slice Std.U32) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  coordinator.seeds_as_bytes_loop { start := 0#usize, «end» := count } values
    (alloc.vec.Vec.new Std.U8)

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::quick]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Counted.quick
  (self : coordinator.Counted) (group : shape.Group)
  (sought : coordinator.Sought) (points : Slice Std.U32)
  (rows : Slice (alloc.vec.Vec Std.U32)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) coordinator.Fault)
  := do
  let d ← group.f + 1#usize
  let i := Slice.len points
  if i < d
  then ok (core.result.Result.Err coordinator.Fault.TooFew)
  else
    let v ← decode.at_zero points rows d
    let s := alloc.vec.Vec.deref v
    let found ← coordinator.seeds_as_bytes s d
    let s1 := alloc.vec.Vec.deref found
    let i1 ← coordinator.Counted.false_opening self group sought s1
    if i1 = 0#u8
    then ok (core.result.Result.Ok found)
    else ok (core.result.Result.Err coordinator.Fault.TooFew)

/-- [range_keys::coordinator::{range_keys::coordinator::Counted}::openings]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Counted.openings
  (self : coordinator.Counted) (group : shape.Group)
  (sought : coordinator.Sought) (replies : Slice (alloc.vec.Vec Std.U8))
  (seed : Array Std.U8 64#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) coordinator.Fault) ×
    (alloc.vec.Vec Std.U8))
  := do
  let d ← group.f + 1#usize
  let i ← shape.SEED * d
  let (points, rows) ← coordinator.vectors group replies i
  let i1 ← 2#usize * shape.SEED
  let i2 ← i1 * d
  let weights ← label.coordinator seed i2
  let s := alloc.vec.Vec.deref points
  let s1 := alloc.vec.Vec.deref rows
  let s2 := alloc.vec.Vec.deref weights
  let o ← decode.robust s s1 group.f s2
  match o with
  | none =>
    let s3 := alloc.vec.Vec.deref points
    let s4 := alloc.vec.Vec.deref rows
    let r ← coordinator.Counted.quick self group sought s3 s4
    ok (r, alloc.vec.Vec.new Std.U8)
  | some found =>
    let (values, liars) := found
    let s3 := alloc.vec.Vec.deref values
    let found1 ← coordinator.seeds_as_bytes s3 d
    let s4 := alloc.vec.Vec.deref found1
    let bad ← coordinator.Counted.false_opening self group sought s4
    if bad = 0#u8
    then ok (core.result.Result.Ok found1, liars)
    else
      let s5 := alloc.vec.Vec.deref points
      let s6 := alloc.vec.Vec.deref rows
      let s7 := alloc.vec.Vec.deref liars
      let s8 := alloc.vec.Vec.deref values
      let b ← decode.exact s5 s6 group.f s7 s8
      if b
      then ok (core.result.Result.Err (coordinator.Fault.BadLot bad), liars)
      else ok (core.result.Result.Err coordinator.Fault.TooFew, liars)

/-- [range_keys::coordinator::{range_keys::coordinator::Planned}::open]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Planned.open_loop.body
  (a : Array Std.U8 96#usize) (shape1 : shape.Shape)
  (t : nilas.certificate.Terms) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U8)
  (v5 : alloc.vec.Vec Std.U8) (group : shape.Group)
  (iter : core.ops.range.Range Std.Usize) (v6 : alloc.vec.Vec Std.Usize)
  (v7 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v6, v7))
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v5 j
    let s ← lot.sort group shape1 a2 i
    let v8 ← alloc.vec.Vec.push v6 s.key
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v5 j
    let s1 ←
      coordinator.Counted.digest
        {
          opened :=
            {
              group := a,
              shape := shape1,
              terms := t,
              sid := a1,
              lives := v,
              keys := v1
            },
          dealings := v2,
          dealers := v3,
          deal := a2,
          named := v4
        } group i1 s.key
    let v9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v7 s1
    ok (cont (iter1, v8, v9))

/-- [range_keys::coordinator::{range_keys::coordinator::Planned}::open]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Planned.open_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 96#usize)
  (shape1 : shape.Shape) (t : nilas.certificate.Terms)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U8)
  (v5 : alloc.vec.Vec Std.U8) (group : shape.Group)
  (v6 : alloc.vec.Vec Std.Usize) (v7 : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v8, v9) => coordinator.Planned.open_loop.body a shape1 t a1 v
      v1 v2 v3 a2 v4 v5 group iter1 v8 v9)
    (iter, v6, v7)

/-- [range_keys::coordinator::{range_keys::coordinator::Planned}::open]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Planned.open
  (self : coordinator.Planned) (group : shape.Group)
  (replies : Slice (alloc.vec.Vec Std.U8)) (seed : Array Std.U8 64#usize) :
  Result (core.result.Result (coordinator.Key × (alloc.vec.Vec Std.U8))
    (coordinator.Stopped coordinator.Planned))
  := do
  let r ← coordinator.Opened.on self.counted.opened group
  match r with
  | core.result.Result.Ok _ =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.plan.makers
    let i := alloc.vec.Vec.len self.plan.makers
    let (v1, v2) ←
      coordinator.Planned.open_loop { start := 0#usize, «end» := i }
        self.counted.opened.group self.counted.opened.shape
        self.counted.opened.terms self.counted.opened.sid
        self.counted.opened.lives self.counted.opened.keys
        self.counted.dealings self.counted.dealers self.counted.deal
        self.counted.named self.plan.makers group (alloc.vec.Vec.new Std.Usize)
        (alloc.vec.Vec.new Std.U8)
    let (found, named) ←
      coordinator.Counted.openings self.counted group
        { dealers := v, lots := v1, digests := v2 } replies seed
    match found with
    | core.result.Result.Ok found1 =>
      let s := alloc.vec.Vec.deref v
      let s1 := alloc.vec.Vec.deref v1
      let s2 := alloc.vec.Vec.deref v2
      let s3 := alloc.vec.Vec.deref found1
      let r1 ← lot.open_key self.counted.opened.sid s s1 s2 s3 self.plan.sum
      match r1 with
      | core.result.Result.Ok t =>
        let pk ← keygen.public_key group t
        let s4 := alloc.vec.Vec.deref pk
        let o ← mldsa.verify.PublicKey.expand mldsa.params.Set.MlDsa65 s4
        match o with
        | none =>
          let s5 ← coordinator.stop coordinator.Fault.Spoiled named self
          ok (core.result.Result.Err s5)
        | some key =>
          let s5 := alloc.vec.Vec.deref self.plan.passing
          let layout ←
            lot.Layout.new group self.counted.opened.shape self.counted.deal s5
          ok (core.result.Result.Ok
            ({
               counted := self.counted,
               plan := self.digest,
               layout,
               pk,
               key,
               named
             }, found1))
      | core.result.Result.Err _ =>
        let s4 ← coordinator.stop coordinator.Fault.Spoiled named self
        ok (core.result.Result.Err s4)
    | core.result.Result.Err fault =>
      let s ← coordinator.stop fault named self
      ok (core.result.Result.Err s)
  | core.result.Result.Err fault =>
    let s ← coordinator.stop fault (alloc.vec.Vec.new Std.U8) self
    ok (core.result.Result.Err s)

/-- [range_keys::coordinator::{impl core::clone::Clone for range_keys::coordinator::Outcome}::clone]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Outcome.Insts.CoreCloneClone.clone
  (self : coordinator.Outcome) : Result coordinator.Outcome := do
  match self with
  | coordinator.Outcome.Signed __self_0 __self_1 =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 __self_0
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 __self_1
    ok (coordinator.Outcome.Signed v v1)
  | coordinator.Outcome.Missed => ok coordinator.Outcome.Missed

/-- Trait implementation: [range_keys::coordinator::{impl core::clone::Clone for range_keys::coordinator::Outcome}]
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.Outcome.Insts.CoreCloneClone : core.clone.Clone
  coordinator.Outcome := {
  clone := coordinator.Outcome.Insts.CoreCloneClone.clone
}

/-- [range_keys::coordinator::{impl core::fmt::Debug for range_keys::coordinator::Outcome}::fmt]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Outcome.Insts.CoreFmtDebug.fmt
  (self : coordinator.Outcome) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | coordinator.Outcome.Signed __self_0 __self_1 =>
    let __self_01 := Dyn.mk _ (core.fmt.DebugVec core.fmt.DebugU8) __self_0
    let __self_11 :=
      Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec core.fmt.DebugU8))
        __self_1
    core.fmt.Formatter.debug_tuple_field2_finish f (Rust.toStr "Signed") __self_01
      __self_11
  | coordinator.Outcome.Missed =>
    core.fmt.Formatter.write_str f (Rust.toStr "Missed")

/-- Trait implementation: [range_keys::coordinator::{impl core::fmt::Debug for range_keys::coordinator::Outcome}]
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.Outcome.Insts.CoreFmtDebug : core.fmt.Debug coordinator.Outcome
  := {
  fmt := coordinator.Outcome.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [range_keys::coordinator::{impl core::marker::StructuralPartialEq for range_keys::coordinator::Outcome}]
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.Outcome.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Outcome := {
}

/-- [range_keys::coordinator::{impl core::cmp::PartialEq<range_keys::coordinator::Outcome> for range_keys::coordinator::Outcome}::eq]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Outcome.Insts.CoreCmpPartialEqOutcome.eq
  (self : coordinator.Outcome) (other : coordinator.Outcome) :
  Result Bool
  := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | coordinator.Outcome.Signed __self_0 __self_1 =>
      match other with
      | coordinator.Outcome.Signed __arg1_0 __arg1_1 =>
        let b ←
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
            __arg1_0
        if b
        then
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_1
            __arg1_1
        else ok false
      | coordinator.Outcome.Missed => ok true
    | coordinator.Outcome.Missed => ok true
  else ok false

/-- Trait implementation: [range_keys::coordinator::{impl core::cmp::PartialEq<range_keys::coordinator::Outcome> for range_keys::coordinator::Outcome}]
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Outcome.Insts.CoreCmpPartialEqOutcome : core.cmp.PartialEq
  coordinator.Outcome coordinator.Outcome := {
  eq := coordinator.Outcome.Insts.CoreCmpPartialEqOutcome.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Outcome.Insts.CoreCmpPartialEqOutcome
}

/-- [range_keys::coordinator::{impl core::cmp::Eq for range_keys::coordinator::Outcome}::assert_fields_are_eq]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Outcome.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Outcome) : Result Unit := do
  ok ()

/-- Trait implementation: [range_keys::coordinator::{impl core::cmp::Eq for range_keys::coordinator::Outcome}]
    Source: 'range-keys/src/coordinator.rs' -/
@[reducible]
def _root_.range_keys.coordinator.Outcome.Insts.CoreCmpEq : core.cmp.Eq coordinator.Outcome := {
  partialEqInst := coordinator.Outcome.Insts.CoreCmpPartialEqOutcome
  assert_fields_are_eq :=
    coordinator.Outcome.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [range_keys::coordinator::{range_keys::coordinator::Key}::public_key]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Key.public_key
  (self : coordinator.Key) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.pk)

/-- [range_keys::coordinator::{range_keys::coordinator::Key}::nonces]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Key.nonces (self : coordinator.Key) : Result Std.Usize := do
  ok self.layout.nonces

/-- [range_keys::coordinator::{range_keys::coordinator::Key}::plan]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Key.impl.plan
  (self : coordinator.Key) : Result (Array Std.U8 64#usize) := do
  ok self.plan

/-- [range_keys::coordinator::{range_keys::coordinator::Key}::card]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Key.card_loop.body
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (vouches : Slice (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (parties : alloc.vec.Vec Std.U8) (signatures : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (parties, signatures))
  | some l1 =>
    let i2 := alloc.vec.Vec.len parties
    let i3 ← i1 + 1#usize
    if i2 < i3
    then
      let i4 := Slice.len vouches
      if l1 <= i4
      then
        let i5 ← lift (UScalar.cast .U8 l1)
        let s := alloc.vec.Vec.deref v
        let i6 ← l1 - 1#usize
        let v1 ← Slice.index_usize vouches i6
        let s1 := alloc.vec.Vec.deref v1
        let b1 ←
          card.vouched { list := l, row := r, basis := b, n := i, f := i1 } i5
            s s1
        if b1
        then
          let i7 ← lift (UScalar.cast .U8 l1)
          let parties1 ← alloc.vec.Vec.push parties i7
          let i8 ← l1 - 1#usize
          let v2 ← Slice.index_usize vouches i8
          let s2 := alloc.vec.Vec.deref v2
          let signatures1 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 signatures s2
          ok (cont (iter1, parties1, signatures1))
        else ok (cont (iter1, parties, signatures))
      else ok (cont (iter1, parties, signatures))
    else ok (cont (iter1, parties, signatures))

/-- [range_keys::coordinator::{range_keys::coordinator::Key}::card]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Key.card_loop
  (iter : core.ops.range.Range Std.Usize) (l : nilas.list.List)
  (r : nilas.params.Row) (b : nilas.list.Basis) (i : Std.Usize)
  (i1 : Std.Usize) (vouches : Slice (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8) (parties : alloc.vec.Vec Std.U8)
  (signatures : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, parties1, signatures1) => coordinator.Key.card_loop.body l r b
      i i1 vouches v iter1 parties1 signatures1)
    (iter, parties, signatures)

/-- [range_keys::coordinator::{range_keys::coordinator::Key}::card]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Key.card
  (self : coordinator.Key) (group : shape.Group)
  (vouches : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) coordinator.Fault)
  := do
  let r ← coordinator.Opened.on self.counted.opened group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref self.pk
    let v ← card.statement group s self.counted.opened.terms
    let i ← group.n + 1#usize
    let (parties, signatures) ←
      coordinator.Key.card_loop { start := 1#usize, «end» := i } group.list
        group.row group.basis group.n group.f vouches v (alloc.vec.Vec.new
        Std.U8) (alloc.vec.Vec.new Std.U8)
    let i1 := alloc.vec.Vec.len parties
    let i2 ← group.f + 1#usize
    if i1 < i2
    then ok (core.result.Result.Err coordinator.Fault.TooFew)
    else
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) v { start := 64#usize }
      let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      let s2 := alloc.vec.Vec.deref parties
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
      let s3 := alloc.vec.Vec.deref signatures
      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s3
      ok (core.result.Result.Ok out2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame coordinator.Fault) residual

/-- [range_keys::coordinator::{range_keys::coordinator::Key}::request]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Key.request
  (self : coordinator.Key) (group : shape.Group) (v : Std.Usize)
  (ctx : Slice Std.U8) (message : Slice Std.U8) :
  Result (core.result.Result (coordinator.Attempt × (alloc.vec.Vec Std.U8))
    coordinator.Fault)
  := do
  let r ← coordinator.Opened.on self.counted.opened group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref self.pk
    let a ← nilas.challenge.key_hash s
    let o ← nilas.challenge.message_hash a ctx message
    let r1 ← core.option.Option.ok_or o coordinator.Fault.Request
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      if v >= self.layout.nonces
      then ok (core.result.Result.Err coordinator.Fault.Request)
      else
        let sum ←
          coordinator.Counted.nonce_sum self.counted group self.layout v
        let i ← lift (UScalar.cast .U32 v)
        let a1 ← lift (core.num.U32.to_le_bytes i)
        let s1 ← lift (Array.to_slice a1)
        let request ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        let s2 ← lift (Array.to_slice sum)
        let request1 ←
          nilas.vector.put_polys request s2 nilas.suite.K group.row.w_bits
        ok (core.result.Result.Ok
          ({
             plan := self.plan,
             index := v,
             mu := val,
             sum,
             challenge := none,
             named := (alloc.vec.Vec.new Std.U8)
           }, request1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.Attempt × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        coordinator.Fault) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.Attempt × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      coordinator.Fault) residual

/-- [range_keys::coordinator::{range_keys::coordinator::Key}::sought]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Key.sought_loop.body
  (self : coordinator.Key) (l : nilas.list.List) (r : nilas.params.Row)
  (b : nilas.list.Basis) (i : Std.Usize) (i1 : Std.Usize) (v : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U8))
    ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2, v3))
  | some j =>
    let (i2, a) ← lot.Layout.place self.layout v j
    let v4 ← alloc.vec.Vec.push v1 i2
    let v5 ← alloc.vec.Vec.push v2 a
    let s ←
      coordinator.Counted.digest self.counted
        { list := l, row := r, basis := b, n := i, f := i1 } i2 a
    let v6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s
    ok (cont (iter1, v4, v5, v6))

/-- [range_keys::coordinator::{range_keys::coordinator::Key}::sought]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Key.sought_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Key)
  (l : nilas.list.List) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i : Std.Usize) (i1 : Std.Usize) (v : Std.Usize) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, v4, v5, v6) => coordinator.Key.sought_loop.body self l r b i
      i1 v iter1 v4 v5 v6)
    (iter, v1, v2, v3)

/-- [range_keys::coordinator::{range_keys::coordinator::Key}::sought]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Key.sought
  (self : coordinator.Key) (group : shape.Group) (v : Std.Usize) :
  Result coordinator.Sought
  := do
  let i ← group.f + 1#usize
  let (v1, v2, v3) ←
    coordinator.Key.sought_loop { start := 0#usize, «end» := i } self
      group.list group.row group.basis group.n group.f v (alloc.vec.Vec.new
      Std.U8) (alloc.vec.Vec.new Std.Usize) (alloc.vec.Vec.new Std.U8)
  ok { dealers := v1, lots := v2, digests := v3 }

/-- [range_keys::coordinator::{range_keys::coordinator::Key}::open]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Key.open
  (self : coordinator.Key) (group : shape.Group) («at» : coordinator.Attempt)
  (replies : Slice (alloc.vec.Vec Std.U8)) (seed : Array Std.U8 64#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) coordinator.Fault) ×
    coordinator.Attempt)
  := do
  let r ← coordinator.Opened.on self.counted.opened group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 «at».plan
        self.plan
    if b
    then ok (core.result.Result.Err coordinator.Fault.Request, «at»)
    else
      if «at».index >= self.layout.nonces
      then ok (core.result.Result.Err coordinator.Fault.Request, «at»)
      else
        let s ← coordinator.Key.sought self group «at».index
        let (found, named) ←
          coordinator.Counted.openings self.counted group s replies seed
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch found
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s1 := alloc.vec.Vec.deref val
          let (_, rounded) ←
            lot.Layout.open self.layout self.counted.opened.sid «at».index s1
              «at».sum group.row.w_bits
          let w ← nilas.vector.dec_vector rounded group.row.w_bits
          let c ←
            nilas.challenge.Challenge.new w group.basis.column group.row.radius
              «at».mu
          ok (core.result.Result.Ok val,
            { «at» with challenge := (some c), named })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame coordinator.Fault)
              residual
          ok (r1, { «at» with named })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame coordinator.Fault)
        residual
    ok (r1, «at»)

/-- [range_keys::coordinator::{range_keys::coordinator::Key}::assemble]: loop body 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.range_keys.coordinator.Key.assemble_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize z i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i1 ← 256#usize * i
    let i2 ← i + 1#usize
    let i3 ← 256#usize * i2
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) values { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a1 := to_slice_mut_back s2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [range_keys::coordinator::{range_keys::coordinator::Key}::assemble]: loop 0:
    Source: 'range-keys/src/coordinator.rs' -/
@[rust_loop]
def _root_.range_keys.coordinator.Key.assemble_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (z : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, z1) => coordinator.Key.assemble_loop.body values iter1 z1)
    (iter, z)

/-- [range_keys::coordinator::{range_keys::coordinator::Key}::assemble]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Key.assemble
  (self : coordinator.Key) (found : nilas.challenge.Challenge)
  (values : Slice Std.U32) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let a := Array.repeat 256#usize 0#u32
  let z := Array.repeat 5#usize a
  let z1 ←
    coordinator.Key.assemble_loop { start := 0#usize, «end» := nilas.suite.L }
      values z
  let i ← lift (UScalar.cast .Usize found.kappa)
  let a1 ← Array.index_usize z1 0#usize
  let i1 ← Array.index_usize a1 i
  let i2 ← mldsa.ring.add i1 1#u32
  let i3 ← lift (UScalar.cast .Usize found.kappa)
  let (a2, index_mut_back) ← Array.index_mut_usize z1 0#usize
  let a3 ← Array.update a2 i3 i2
  let signature ←
    alloc.vec.from_elem core.clone.CloneU8 0#u8 nilas.suite.SIG_LEN
  let s ← lift (Array.to_slice found.c_tilde)
  let z2 := index_mut_back a3
  let s1 ← lift (Array.to_slice z2)
  let s2 ← lift (Array.to_slice found.w1)
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut signature)
  let (b, s4) ← mldsa.verify.PublicKey.assemble self.key s s1 s2 s3
  if b
  then let signature1 := deref_mut_back s4
       ok (some signature1)
  else ok none

/-- [range_keys::coordinator::{range_keys::coordinator::Key}::combine]:
    Source: 'range-keys/src/coordinator.rs' -/
def _root_.range_keys.coordinator.Key.combine
  (self : coordinator.Key) (group : shape.Group) («at» : coordinator.Attempt)
  (replies : Slice (alloc.vec.Vec Std.U8)) (seed : Array Std.U8 64#usize) :
  Result (core.result.Result coordinator.Outcome coordinator.Fault)
  := do
  let r ← coordinator.Opened.on self.counted.opened group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 «at».plan
        self.plan
    if b
    then ok (core.result.Result.Err coordinator.Fault.Request)
    else
      match «at».challenge with
      | none => ok (core.result.Result.Err coordinator.Fault.Request)
      | some found =>
        let i ← 256#usize * nilas.suite.L
        let (points, rows) ← coordinator.vectors group replies i
        let i1 := alloc.vec.Vec.len points
        let i2 ← group.f + 1#usize
        if i1 < i2
        then ok (core.result.Result.Err coordinator.Fault.TooFew)
        else
          let s := alloc.vec.Vec.deref points
          let s1 := alloc.vec.Vec.deref rows
          let i3 ← group.f + 1#usize
          let v ← decode.at_zero s s1 i3
          let s2 := alloc.vec.Vec.deref v
          let o ← coordinator.Key.assemble self found s2
          match o with
          | none =>
            let i4 ← 2#usize * 256#usize
            let i5 ← i4 * nilas.suite.L
            let weights ← label.coordinator seed i5
            let s3 := alloc.vec.Vec.deref points
            let s4 := alloc.vec.Vec.deref rows
            let s5 := alloc.vec.Vec.deref weights
            let o1 ← decode.robust s3 s4 group.f s5
            let r1 ← core.option.Option.ok_or o1 coordinator.Fault.TooFew
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let (values, liars) := val
              let s6 := alloc.vec.Vec.deref values
              let o2 ← coordinator.Key.assemble self found s6
              match o2 with
              | none => ok (core.result.Result.Ok coordinator.Outcome.Missed)
              | some signature =>
                ok (core.result.Result.Ok (coordinator.Outcome.Signed signature
                  liars))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                coordinator.Outcome (core.convert.FromSame coordinator.Fault)
                residual
          | some signature =>
            ok (core.result.Result.Ok (coordinator.Outcome.Signed signature
              (alloc.vec.Vec.new Std.U8)))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      coordinator.Outcome (core.convert.FromSame coordinator.Fault) residual

end range_keys
