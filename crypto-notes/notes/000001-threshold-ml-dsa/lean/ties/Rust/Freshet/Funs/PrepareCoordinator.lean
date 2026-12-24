-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
import Rust.Freshet.Funs.Card
import Rust.Freshet.Funs.Members
import Rust.Freshet.Funs.PrepareDeal
import Rust.Freshet.Funs.PrepareLabel
import Rust.Freshet.Funs.PrepareLot
import Rust.Freshet.Funs.PrepareParty
import Rust.Freshet.Funs.PrepareShape
import Rust.Freshet.Funs.PrepareSpares
import Rust.Freshet.Funs.PrepareValues
import Rust.Freshet.Funs.Steer
import Rust.Freshet.Funs.Table
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::prepare::coordinator::{impl core::clone::Clone for freshet::prepare::coordinator::Fault}::clone]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Fault.Insts.CoreCloneClone.clone
  (self : prepare.coordinator.Fault) : Result prepare.coordinator.Fault := do
  match self with
  | prepare.coordinator.Fault.TooFew => ok prepare.coordinator.Fault.TooFew
  | prepare.coordinator.Fault.BadLot __self_0 =>
    let i ← lift (core.clone.impls.CloneU8.clone __self_0)
    ok (prepare.coordinator.Fault.BadLot i)
  | prepare.coordinator.Fault.Request => ok prepare.coordinator.Fault.Request

/-- Trait implementation: [freshet::prepare::coordinator::{impl core::clone::Clone for freshet::prepare::coordinator::Fault}]
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[reducible]
def _root_.freshet.prepare.coordinator.Fault.Insts.CoreCloneClone : core.clone.Clone
  prepare.coordinator.Fault := {
  clone := prepare.coordinator.Fault.Insts.CoreCloneClone.clone
}

/-- [freshet::prepare::coordinator::{impl core::fmt::Debug for freshet::prepare::coordinator::Fault}::fmt]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Fault.Insts.CoreFmtDebug.fmt
  (self : prepare.coordinator.Fault) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | prepare.coordinator.Fault.TooFew =>
    core.fmt.Formatter.write_str f (Rust.toStr "TooFew")
  | prepare.coordinator.Fault.BadLot __self_0 =>
    let __self_01 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugU8) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "BadLot") __self_01
  | prepare.coordinator.Fault.Request =>
    core.fmt.Formatter.write_str f (Rust.toStr "Request")

/-- Trait implementation: [freshet::prepare::coordinator::{impl core::fmt::Debug for freshet::prepare::coordinator::Fault}]
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[reducible]
def _root_.freshet.prepare.coordinator.Fault.Insts.CoreFmtDebug : core.fmt.Debug
  prepare.coordinator.Fault := {
  fmt := prepare.coordinator.Fault.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [freshet::prepare::coordinator::{impl core::marker::StructuralPartialEq for freshet::prepare::coordinator::Fault}]
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[reducible]
def _root_.freshet.prepare.coordinator.Fault.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq prepare.coordinator.Fault := {
}

/-- [freshet::prepare::coordinator::{impl core::cmp::PartialEq<freshet::prepare::coordinator::Fault> for freshet::prepare::coordinator::Fault}::eq]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Fault.Insts.CoreCmpPartialEqFault.eq
  (self : prepare.coordinator.Fault) (other : prepare.coordinator.Fault) :
  Result Bool
  := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | prepare.coordinator.Fault.TooFew => ok true
    | prepare.coordinator.Fault.BadLot __self_0 =>
      match other with
      | prepare.coordinator.Fault.TooFew => ok true
      | prepare.coordinator.Fault.BadLot __arg1_0 =>
        lift (core.cmp.impls.PartialEqU8.eq __self_0 __arg1_0)
      | prepare.coordinator.Fault.Request => ok true
    | prepare.coordinator.Fault.Request => ok true
  else ok false

/-- Trait implementation: [freshet::prepare::coordinator::{impl core::cmp::PartialEq<freshet::prepare::coordinator::Fault> for freshet::prepare::coordinator::Fault}]
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[reducible]
impl_def prepare.coordinator.Fault.Insts.CoreCmpPartialEqFault :
  core.cmp.PartialEq prepare.coordinator.Fault prepare.coordinator.Fault := {
  eq := prepare.coordinator.Fault.Insts.CoreCmpPartialEqFault.eq
  ne := core.cmp.PartialEq.ne.trait_default
    prepare.coordinator.Fault.Insts.CoreCmpPartialEqFault
}

/-- [freshet::prepare::coordinator::{impl core::cmp::Eq for freshet::prepare::coordinator::Fault}::assert_fields_are_eq]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Fault.Insts.CoreCmpEq.assert_fields_are_eq
  (self : prepare.coordinator.Fault) : Result Unit := do
  ok ()

/-- Trait implementation: [freshet::prepare::coordinator::{impl core::cmp::Eq for freshet::prepare::coordinator::Fault}]
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[reducible]
def _root_.freshet.prepare.coordinator.Fault.Insts.CoreCmpEq : core.cmp.Eq
  prepare.coordinator.Fault := {
  partialEqInst := prepare.coordinator.Fault.Insts.CoreCmpPartialEqFault
  assert_fields_are_eq :=
    prepare.coordinator.Fault.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [freshet::prepare::coordinator::convict]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.convict
  (examined : prepare.coordinator.Examined) (stands : Bool) (l : Std.U8) :
  Result (Std.U8 × prepare.coordinator.Examined)
  := do
  if stands
  then ok (examined.dealer, { examined with passes := false })
  else ok (l, examined)

/-- [freshet::prepare::coordinator::length]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.length
  (replies : Slice (alloc.vec.Vec Std.U8)) (l : Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len replies
  if l <= i
  then
    let i1 ← l - 1#usize
    let v ← Slice.index_usize replies i1
    ok (alloc.vec.Vec.len v)
  else ok 0#usize

/-- [freshet::prepare::coordinator::vectors]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.vectors_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (keep : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec Std.U32)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (rest : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (points, rows, rest))
  | some l =>
    let i := Slice.len replies
    if l <= i
    then
      let i1 ← l - 1#usize
      let v ← Slice.index_usize replies i1
      let s := alloc.vec.Vec.deref v
      let r ← range_keys.wire.get_values s count
      match r with
      | core.result.Result.Ok row =>
        let i2 ← lift (UScalar.cast .U32 l)
        let points1 ← alloc.vec.Vec.push points i2
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U32) row { «end» := keep }
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
        let rows1 ← alloc.vec.Vec.push rows v1
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U32) row { start := keep }
        let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s2
        let rest1 ← alloc.vec.Vec.push rest v2
        ok (cont (iter1, points1, rows1, rest1))
      | core.result.Result.Err _ => ok (cont (iter1, points, rows, rest))
    else ok (cont (iter1, points, rows, rest))

/-- [freshet::prepare::coordinator::vectors]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.vectors_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (keep : Std.Usize) (points : alloc.vec.Vec Std.U32)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (rest : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, points1, rows1, rest1) =>
      prepare.coordinator.vectors_loop.body replies count keep iter1 points1
      rows1 rest1)
    (iter, points, rows, rest)

/-- [freshet::prepare::coordinator::vectors]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.vectors
  (group : prepare.shape.Group) (replies : Slice (alloc.vec.Vec Std.U8))
  (count : Std.Usize) (keep : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let i ← group.setting.n + 1#usize
  prepare.coordinator.vectors_loop { start := 1#usize, «end» := i } replies
    count keep (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))

/-- [freshet::prepare::coordinator::name]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.name
  (list : alloc.vec.Vec Std.U8) (party : Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref list
  let o ← nilas.list.place_of s party
  let b := core.option.Option.is_none o
  if b
  then alloc.vec.Vec.push list party
  else ok list

/-- [freshet::prepare::coordinator::name_all]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.name_all_loop.body
  (parties : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (list : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list)
  | some k =>
    let i ← Slice.index_usize parties k
    let list1 ← prepare.coordinator.name list i
    ok (cont (iter1, list1))

/-- [freshet::prepare::coordinator::name_all]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.name_all_loop
  (iter : core.ops.range.Range Std.Usize) (list : alloc.vec.Vec Std.U8)
  (parties : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, list1) => prepare.coordinator.name_all_loop.body parties iter1
      list1)
    (iter, list)

/-- [freshet::prepare::coordinator::name_all]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.name_all
  (list : alloc.vec.Vec Std.U8) (parties : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len parties
  prepare.coordinator.name_all_loop { start := 0#usize, «end» := i } list
    parties

/-- [freshet::prepare::coordinator::tags_for]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.tags_for_loop.body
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
    let i2 ← prepare.coordinator.length echoes i1
    let i3 ← prepare.shape.ECHO_LEN * i
    if i2 = i3
    then
      let i4 ← i1 - 1#usize
      let v ← Slice.index_usize echoes i4
      let i5 ← prepare.shape.ECHO_LEN * l
      let i6 ← l + 1#usize
      let i7 ← prepare.shape.ECHO_LEN * i6
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v { start := i5, «end» := i7 }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else
      let a := Array.repeat 32#usize 0#u8
      let s ← lift (Array.to_slice a)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))

/-- [freshet::prepare::coordinator::tags_for]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.tags_for_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (echoes : Slice (alloc.vec.Vec Std.U8)) (l : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => prepare.coordinator.tags_for_loop.body i echoes l
      iter1 out1)
    (iter, out)

/-- [freshet::prepare::coordinator::tags_for]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.tags_for
  (group : prepare.shape.Group) (echoes : Slice (alloc.vec.Vec Std.U8))
  (l : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← group.setting.n + 1#usize
  prepare.coordinator.tags_for_loop { start := 1#usize, «end» := i }
    group.setting.n echoes l (alloc.vec.Vec.new Std.U8)

/-- [freshet::prepare::coordinator::relay]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.relay_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32) (m : members.Members)
  (b : nilas.list.Basis) (echoes : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v1 ←
      prepare.coordinator.tags_for
        {
          setting :=
            {
              n := i,
              f := i1,
              t := i2,
              slots := i3,
              degree := i4,
              groups := i5,
              bits := i6,
              span := i7,
              nonce_second := a,
              inverses := v
            },
          members := m,
          basis := b
        } echoes l
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [freshet::prepare::coordinator::relay]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.relay_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (echoes : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => prepare.coordinator.relay_loop.body i i1 i2 i3 i4 i5
      i6 i7 a v m b echoes iter1 out1)
    (iter, out)

/-- [freshet::prepare::coordinator::relay]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[reducible]
def _root_.freshet.prepare.coordinator.relay
  (group : prepare.shape.Group) (echoes : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  prepare.coordinator.relay_loop { start := 0#usize, «end» := group.setting.n }
    group.setting.n group.setting.f group.setting.t group.setting.slots
    group.setting.degree group.setting.groups group.setting.bits
    group.setting.span group.setting.nonce_second group.setting.inverses
    group.members group.basis echoes (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [freshet::prepare::coordinator::lives]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.lives_loop.body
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
    let i ← prepare.coordinator.length hellos l
    if i = 64#usize
    then
      let i1 ← l - 1#usize
      let v ← Slice.index_usize hellos i1
      let s := alloc.vec.Vec.deref v
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else
      let a := Array.repeat 64#usize 0#u8
      let s ← lift (Array.to_slice a)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))

/-- [freshet::prepare::coordinator::lives]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.lives_loop
  (iter : core.ops.range.Range Std.Usize)
  (hellos : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => prepare.coordinator.lives_loop.body hellos iter1
      out1)
    (iter, out)

/-- [freshet::prepare::coordinator::lives]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.lives
  (group : prepare.shape.Group) (hellos : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← group.setting.n + 1#usize
  prepare.coordinator.lives_loop { start := 1#usize, «end» := i } hellos
    (alloc.vec.Vec.new Std.U8)

/-- [freshet::prepare::coordinator::key_at]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.key_at
  (i : Std.Usize) (l : Std.Usize) : Result Std.Usize := do
  if i < l
  then let i1 ← i - 1#usize
       prepare.shape.KEM_LEN * i1
  else let i1 ← i - 2#usize
       prepare.shape.KEM_LEN * i1

/-- [freshet::prepare::coordinator::admit]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.admit_loop.body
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
      let i1 ← prepare.coordinator.key_at i l
      let i2 ← prepare.coordinator.key_at i l
      let i3 ← i2 + prepare.shape.KEM_LEN
      let key ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) join
          { start := i1, «end» := i3 }
      let valid1 ← if valid
                   then ext.key_fits key
                   else ok false
      let a ← prepare.label.key key
      let s ← lift (Array.to_slice a)
      let digests1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 digests s
      ok (cont (iter1, digests1, valid1))

/-- [freshet::prepare::coordinator::admit]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.admit_loop
  (iter : core.ops.range.Range Std.Usize) (l : Std.Usize) (join : Slice Std.U8)
  (digests : alloc.vec.Vec Std.U8) (valid : Bool) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, digests1, valid1) => prepare.coordinator.admit_loop.body l
      join iter1 digests1 valid1)
    (iter, digests, valid)

/-- [freshet::prepare::coordinator::admit]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.admit
  (group : prepare.shape.Group) (sid : Array Std.U8 64#usize) (l : Std.Usize)
  (join : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← group.setting.n - 1#usize
  let «end» ← prepare.shape.KEM_LEN * i
  let i1 := Slice.len join
  let i2 ← «end» + nilas.suite.SIG_LEN
  if i1 != i2
  then ok (alloc.vec.Vec.new Std.U8)
  else
    let i3 ← group.setting.n + 1#usize
    let (digests, valid) ←
      prepare.coordinator.admit_loop { start := 1#usize, «end» := i3 } l join
        (alloc.vec.Vec.new Std.U8) true
    if valid
    then
      let s := alloc.vec.Vec.deref digests
      let v ← prepare.party.join_body sid l s
      let s1 := alloc.vec.Vec.deref v
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) join
          { start := «end» }
      let b ← members.Members.verify group.members l s1 s2
      if b
      then ok digests
      else ok (alloc.vec.Vec.new Std.U8)
    else ok (alloc.vec.Vec.new Std.U8)

/-- [freshet::prepare::coordinator::invite]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.invite_loop.body
  (i : Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (joins : Slice (alloc.vec.Vec Std.U8)) (flags : Slice Std.U8)
  (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (request : alloc.vec.Vec Std.U8) :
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
      let i3 ← Slice.index_usize flags i2
      if i3 = 1#u8
      then
        let i4 ← l - 1#usize
        let v ← Slice.index_usize keys i4
        let s := alloc.vec.Vec.deref v
        let request1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request s
        let i5 ← l - 1#usize
        let v1 ← Slice.index_usize joins i5
        let i6 ← prepare.coordinator.key_at i1 l
        let i7 ← prepare.coordinator.key_at i1 l
        let i8 ← i7 + prepare.shape.KEM_LEN
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) v1 { start := i6, «end» := i8 }
        let request2 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request1 s1
        let i9 ← l - 1#usize
        let v2 ← Slice.index_usize joins i9
        let i10 ← i - 1#usize
        let i11 ← prepare.shape.KEM_LEN * i10
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) v2 { start := i11 }
        let request3 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request2 s2
        ok (cont (iter1, request3))
      else ok (cont (iter1, request))
    else ok (cont (iter1, request))

/-- [freshet::prepare::coordinator::invite]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.invite_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (keys : Slice (alloc.vec.Vec Std.U8)) (joins : Slice (alloc.vec.Vec Std.U8))
  (flags : Slice Std.U8) (i1 : Std.Usize) (request : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, request1) => prepare.coordinator.invite_loop.body i keys joins
      flags i1 iter1 request1)
    (iter, request)

/-- [freshet::prepare::coordinator::invite]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.invite
  (group : prepare.shape.Group) (keys : Slice (alloc.vec.Vec Std.U8))
  (joins : Slice (alloc.vec.Vec Std.U8)) (flags : Slice Std.U8) (i : Std.Usize)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  let request ← alloc.slice.Slice.to_vec core.clone.CloneU8 flags
  let i1 ← group.setting.n + 1#usize
  prepare.coordinator.invite_loop { start := 1#usize, «end» := i1 }
    group.setting.n keys joins flags i request

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::new]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Checking.new_loop0.body
  (n : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.U32) (i6 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32) (m : members.Members)
  (b : nilas.list.Basis) (joins : Slice (alloc.vec.Vec Std.U8))
  (sid : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (flags : alloc.vec.Vec Std.U8)
  (present : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8) × Std.Usize)
    ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys, flags, present))
  | some l =>
    let i7 := Slice.len joins
    let keys1 ←
      if l <= i7
      then
        do
        let i8 ← l - 1#usize
        let v1 ← Slice.index_usize joins i8
        let s := alloc.vec.Vec.deref v1
        let v2 ←
          prepare.coordinator.admit
            {
              setting :=
                {
                  n,
                  f := i,
                  t := i1,
                  slots := i2,
                  degree := i3,
                  groups := i4,
                  bits := i5,
                  span := i6,
                  nonce_second := a,
                  inverses := v
                },
              members := m,
              basis := b
            } sid l s
        alloc.vec.Vec.push keys v2
      else alloc.vec.Vec.push keys (alloc.vec.Vec.new Std.U8)
    let i8 ← l - 1#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) keys1 i8
    let b1 ← alloc.vec.Vec.is_empty Global v1
    if b1
    then
      let flags1 ← alloc.vec.Vec.push flags 0#u8
      let i9 ← l - 1#usize
      let i10 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          flags1 i9
      let i11 ← lift (UScalar.cast .Usize i10)
      let present1 ← present + i11
      ok (cont (iter1, keys1, flags1, present1))
    else
      let flags1 ← alloc.vec.Vec.push flags 1#u8
      let i9 ← l - 1#usize
      let i10 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          flags1 i9
      let i11 ← lift (UScalar.cast .Usize i10)
      let present1 ← present + i11
      ok (cont (iter1, keys1, flags1, present1))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::new]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Checking.new_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.U32) (i6 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (joins : Slice (alloc.vec.Vec Std.U8)) (sid : Array Std.U8 64#usize)
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (flags : alloc.vec.Vec Std.U8)
  (present : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8) ×
    Std.Usize)
  := do
  loop
    (fun (iter1, keys1, flags1, present1) =>
      prepare.coordinator.Checking.new_loop0.body n i i1 i2 i3 i4 i5 i6 a v m b
      joins sid iter1 keys1 flags1 present1)
    (iter, keys, flags, present)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::new]: loop body 1:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Checking.new_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32) (m : members.Members)
  (b : nilas.list.Basis) (joins : Slice (alloc.vec.Vec Std.U8))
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
  | some i8 =>
    let i9 ← i8 - 1#usize
    let i10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) flags
        i9
    if i10 = 1#u8
    then
      let s := alloc.vec.Vec.deref keys
      let s1 := alloc.vec.Vec.deref flags
      let v1 ←
        prepare.coordinator.invite
          {
            setting :=
              {
                n := i,
                f := i1,
                t := i2,
                slots := i3,
                degree := i4,
                groups := i5,
                bits := i6,
                span := i7,
                nonce_second := a,
                inverses := v
              },
            members := m,
            basis := b
          } s joins s1 i8
      let requests1 ← alloc.vec.Vec.push requests v1
      ok (cont (iter1, requests1))
    else
      let requests1 ← alloc.vec.Vec.push requests (alloc.vec.Vec.new Std.U8)
      ok (cont (iter1, requests1))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::new]: loop 1:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Checking.new_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (joins : Slice (alloc.vec.Vec Std.U8))
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (flags : alloc.vec.Vec Std.U8)
  (requests : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, requests1) => prepare.coordinator.Checking.new_loop1.body i i1
      i2 i3 i4 i5 i6 i7 a v m b joins keys flags iter1 requests1)
    (iter, requests)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::new]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Checking.new
  (group : prepare.shape.Group) (shape : prepare.shape.Shape)
  (lives : Slice Std.U8) (joins : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (prepare.coordinator.Checking × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) prepare.coordinator.Fault)
  := do
  let r ← prepare.shape.Shape.fits shape group
  let b ← core.result.Result.is_err r
  if b
  then ok (core.result.Result.Err prepare.coordinator.Fault.Request)
  else
    let i := Slice.len lives
    let i1 ← 64#usize * group.setting.n
    if i != i1
    then ok (core.result.Result.Err prepare.coordinator.Fault.Request)
    else
      let a ← prepare.shape.Group.name group
      let v ← prepare.shape.Shape.encode shape
      let s := alloc.vec.Vec.deref v
      let sid ← prepare.label.session a lives s
      let i2 ← group.setting.n + 1#usize
      let (keys, flags, present) ←
        prepare.coordinator.Checking.new_loop0
          { start := 1#usize, «end» := i2 } group.setting.n group.setting.f
          group.setting.t group.setting.slots group.setting.degree
          group.setting.groups group.setting.bits group.setting.span
          group.setting.nonce_second group.setting.inverses group.members
          group.basis joins sid (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
          (alloc.vec.Vec.new Std.U8) 0#usize
      if present < group.setting.t
      then ok (core.result.Result.Err prepare.coordinator.Fault.TooFew)
      else
        let i3 ← group.setting.n + 1#usize
        let requests ←
          prepare.coordinator.Checking.new_loop1
            { start := 1#usize, «end» := i3 } group.setting.n group.setting.f
            group.setting.t group.setting.slots group.setting.degree
            group.setting.groups group.setting.bits group.setting.span
            group.setting.nonce_second group.setting.inverses group.members
            group.basis joins keys flags (alloc.vec.Vec.new (alloc.vec.Vec
            Std.U8))
        let fronts ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
            (alloc.vec.Vec.new Std.U8) group.setting.n
        let backs ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
            (alloc.vec.Vec.new Std.U8) group.setting.n
        let out ←
          alloc.vec.from_elem core.clone.CloneBool false group.setting.n
        let shape1 ← prepare.shape.Shape.Insts.CoreCloneClone.clone shape
        let lives1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 lives
        ok (core.result.Result.Ok
          ({
             shape := shape1,
             sid,
             lives := lives1,
             keys,
             fronts,
             backs,
             out,
             named := (alloc.vec.Vec.new Std.U8)
           }, requests))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::on]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Checking.on
  (self : prepare.coordinator.Checking) (group : prepare.shape.Group) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.keys
  if group.setting.n = i
  then
    let s ← lift (Array.to_slice self.sid)
    let a ← prepare.shape.Group.name group
    let s1 := alloc.vec.Vec.deref self.lives
    let v ← prepare.shape.Shape.encode self.shape
    let s2 := alloc.vec.Vec.deref v
    let a1 ← prepare.label.session a s1 s2
    let s3 ← lift (Array.to_slice a1)
    range_keys.wire.equal s s3
  else ok false

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::joined]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Checking.joined
  (self : prepare.coordinator.Checking) (l : Std.Usize) : Result Bool := do
  if l >= 1#usize
  then
    let i := alloc.vec.Vec.len self.keys
    if l <= i
    then
      let i1 ← l - 1#usize
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.keys i1
      let b ← alloc.vec.Vec.is_empty Global v
      ok (¬ b)
    else ok false
  else ok false

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::take]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Checking.take
  (self : prepare.coordinator.Checking) (group : prepare.shape.Group)
  (i : Std.Usize) (front : Slice Std.U8) (back : Slice Std.U8) :
  Result (Bool × prepare.coordinator.Checking)
  := do
  let b ← prepare.coordinator.Checking.on self group
  let (self1, good) ←
    if b
    then
      if i >= 1#usize
      then
        if i <= group.setting.n
        then
          do
          let b1 ← prepare.coordinator.Checking.joined self i
          if b1
          then
            let i1 ← i - 1#usize
            let v ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (alloc.vec.Vec Std.U8)) self.fronts i1
            let b2 ← alloc.vec.Vec.is_empty Global v
            let b3 : Bool ←
              if b2
              then
                do
                let i2 ← i - 1#usize
                let b4 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    Bool) self.out i2
                if b4
                then ok false
                else
                  let i3 := Slice.len front
                  let i4 ← prepare.shape.Shape.front_len self.shape group
                  if i3 = i4
                  then
                    let i5 := Slice.len back
                    let i6 ← prepare.shape.Shape.lots self.shape group
                    let i7 ← prepare.shape.Shape.listed_at self.shape group i6
                    if i5 = i7
                    then
                      let a ← prepare.label.back back
                      let b5 ← nilas.commit.digest_at front 64#usize a
                      if b5
                      then
                        let i8 ← i - 1#usize
                        let i9 ← 64#usize * i8
                        let i10 ← 64#usize * i
                        let s ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                            self.lives { start := i9, «end» := i10 }
                        prepare.deal.sealed group self.sid i s front
                      else ok false
                    else ok false
                  else ok false
              else ok false
            ok (self, b3)
          else ok (self, false)
        else ok (self, false)
      else ok (self, false)
    else ok (self, false)
  if good
  then
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 front
    let i1 ← i - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) self1.fronts i1
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 back
    let i2 ← i - 1#usize
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) self1.backs i2
    let v2 := index_mut_back v
    let v3 := index_mut_back1 v1
    ok (true, { self1 with fronts := v2, backs := v3 })
  else ok (false, self1)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::front]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Checking.front
  (self : prepare.coordinator.Checking) (i : Std.Usize) :
  Result (Slice Std.U8)
  := do
  if i >= 1#usize
  then
    let i1 := alloc.vec.Vec.len self.fronts
    if i <= i1
    then
      let i2 ← i - 1#usize
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.fronts i2
      ok (alloc.vec.Vec.deref v)
    else
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        self.lives { «end» := 0#usize }
  else
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      self.lives { «end» := 0#usize }

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::fits]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Checking.fits
  (self : prepare.coordinator.Checking) (group : prepare.shape.Group)
  (i : Std.Usize) (l : Std.Usize) (parcel : Slice Std.U8) :
  Result Bool
  := do
  let b ← prepare.coordinator.Checking.on self group
  if b
  then
    if i < 1#usize
    then ok false
    else
      if i > group.setting.n
      then ok false
      else
        if l < 1#usize
        then ok false
        else
          if l > group.setting.n
          then ok false
          else
            if i = l
            then ok false
            else
              let i1 ← i - 1#usize
              let v ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  (alloc.vec.Vec Std.U8)) self.fronts i1
              let b1 ← alloc.vec.Vec.is_empty Global v
              if b1
              then ok false
              else
                let b2 ← prepare.coordinator.Checking.joined self l
                if b2
                then
                  let i2 := Slice.len parcel
                  let i3 ← prepare.shape.Shape.parcel_len self.shape group i l
                  if i2 = i3
                  then
                    let i4 ← i - 1#usize
                    let v1 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
                        Std.U8)) self.fronts i4
                    let s := alloc.vec.Vec.deref v1
                    let i5 ← l - 1#usize
                    let v2 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
                        Std.U8)) self.keys i5
                    let i6 ← i - 1#usize
                    let i7 ← 64#usize * i6
                    let i8 ← 64#usize * i
                    let s1 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v2
                        { start := i7, «end» := i8 }
                    prepare.deal.named s l s1 parcel
                  else ok false
                else ok false
  else ok false

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::leave_out]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Checking.leave_out
  (self : prepare.coordinator.Checking) (i : Std.Usize) :
  Result prepare.coordinator.Checking
  := do
  if i >= 1#usize
  then
    let i1 := alloc.vec.Vec.len self.fronts
    if i <= i1
    then
      let i2 ← i - 1#usize
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.fronts i2
      let i3 ← i - 1#usize
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.backs i3
      let i4 ← i - 1#usize
      let (_, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          self.out i4
      let v := index_mut_back (alloc.vec.Vec.new Std.U8)
      let v1 := index_mut_back1 (alloc.vec.Vec.new Std.U8)
      let v2 := index_mut_back2 true
      ok { self with fronts := v, backs := v1, out := v2 }
    else ok self
  else ok self

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::convicts]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Checking.convicts
  (self : prepare.coordinator.Checking) (group : prepare.shape.Group)
  (i : Std.Usize) (l : Std.Usize) (seed : Array Std.U8 64#usize)
  (parcel : Slice Std.U8) :
  Result Bool
  := do
  let i1 ← i - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.fronts i1
  let i2 ← prepare.shape.Group.header_len group
  let header ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
      { «end» := i2 }
  let i3 ← l - 1#usize
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.keys i3
  let s := alloc.vec.Vec.deref v1
  let i4 ← i - 1#usize
  let i5 ← 64#usize * i4
  let v2 ← ext.public_key seed
  let s1 := alloc.vec.Vec.deref v2
  let a ← prepare.label.key s1
  let b ← nilas.commit.digest_at s i5 a
  if b
  then
    let b1 ← prepare.coordinator.Checking.fits self group i l parcel
    if b1
    then
      let r ←
        prepare.deal.receive group self.shape self.sid i l header parcel seed
      core.result.Result.is_err r
    else ok false
  else ok false

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::verdicts_len]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Checking.verdicts_len_loop.body
  (self : prepare.coordinator.Checking) (len : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.U32) (i6 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (l : Std.Usize) (verdicts : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (len1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done len1)
  | some i7 =>
    let i8 ← i7 - 1#usize
    let i9 ← Slice.index_usize verdicts i8
    if i9 = prepare.party.COMPLAINT
    then
      let i10 ←
        prepare.shape.Shape.parcel_len self.shape
          {
            setting :=
              {
                n := len,
                f := i,
                t := i1,
                slots := i2,
                degree := i3,
                groups := i4,
                bits := i5,
                span := i6,
                nonce_second := a,
                inverses := v
              },
            members := m,
            basis := b
          } i7 l
      let i11 ← 64#usize + i10
      let len2 ← len1 + i11
      ok (cont (iter1, len2))
    else ok (cont (iter1, len1))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::verdicts_len]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Checking.verdicts_len_loop
  (iter : core.ops.range.Range Std.Usize) (self : prepare.coordinator.Checking)
  (len : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.U32) (i6 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32) (m : members.Members)
  (b : nilas.list.Basis) (l : Std.Usize) (verdicts : Slice Std.U8)
  (len1 : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, len2) => prepare.coordinator.Checking.verdicts_len_loop.body
      self len i i1 i2 i3 i4 i5 i6 a v m b l verdicts iter1 len2)
    (iter, len1)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::verdicts_len]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Checking.verdicts_len
  (self : prepare.coordinator.Checking) (group : prepare.shape.Group)
  (l : Std.Usize) (verdicts : Slice Std.U8) :
  Result Std.Usize
  := do
  let i ← group.setting.n + 1#usize
  prepare.coordinator.Checking.verdicts_len_loop
    { start := 1#usize, «end» := i } self group.setting.n group.setting.f
    group.setting.t group.setting.slots group.setting.degree
    group.setting.groups group.setting.bits group.setting.span
    group.setting.nonce_second group.setting.inverses group.members group.basis
    l verdicts group.setting.n

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::judge]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Checking.judge_loop.body
  (n : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.U32) (i6 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32) (m : members.Members)
  (b : nilas.list.Basis) (l : Std.Usize) (verdicts : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : prepare.coordinator.Checking)
  (honest : Bool) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    prepare.coordinator.Checking × Bool × Std.Usize)
    prepare.coordinator.Checking)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i7 =>
    if honest
    then
      let i8 ← i7 - 1#usize
      let i9 ← Slice.index_usize verdicts i8
      if i9 = prepare.party.COMPLAINT
      then
        let i10 ← «at» + 64#usize
        let i11 ←
          prepare.shape.Shape.parcel_len self.shape
            {
              setting :=
                {
                  n,
                  f := i,
                  t := i1,
                  slots := i2,
                  degree := i3,
                  groups := i4,
                  bits := i5,
                  span := i6,
                  nonce_second := a,
                  inverses := v
                },
              members := m,
              basis := b
            } i7 l
        let «end» ← i10 + i11
        let i12 ← i7 - 1#usize
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) self.fronts i12
        let b1 ← alloc.vec.Vec.is_empty Global v1
        if b1
        then ok (cont (iter1, self, true, «end»))
        else
          let a1 ← nilas.commit.digest_from verdicts «at»
          let i13 ← «at» + 64#usize
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) verdicts
              { start := i13, «end» }
          let honest1 ←
            prepare.coordinator.Checking.convicts self
              {
                setting :=
                  {
                    n,
                    f := i,
                    t := i1,
                    slots := i2,
                    degree := i3,
                    groups := i4,
                    bits := i5,
                    span := i6,
                    nonce_second := a,
                    inverses := v
                  },
                members := m,
                basis := b
              } i7 l a1 s
          let cheater ← if honest1
                        then ok i7
                        else ok l
          let i14 ← lift (UScalar.cast .U8 cheater)
          let v2 ← prepare.coordinator.name self.named i14
          if honest1
          then
            let self1 ←
              prepare.coordinator.Checking.leave_out { self with named := v2 }
                i7
            ok (cont (iter1, self1, true, «end»))
          else ok (cont (iter1, { self with named := v2 }, false, «end»))
      else ok (cont (iter1, self, true, «at»))
    else ok (cont (iter1, self, false, «at»))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::judge]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Checking.judge_loop
  (iter : core.ops.range.Range Std.Usize) (self : prepare.coordinator.Checking)
  (n : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.U32) (i6 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32) (m : members.Members)
  (b : nilas.list.Basis) (l : Std.Usize) (verdicts : Slice Std.U8)
  (honest : Bool) («at» : Std.Usize) :
  Result prepare.coordinator.Checking
  := do
  loop
    (fun (iter1, self1, honest1, at1) =>
      prepare.coordinator.Checking.judge_loop.body n i i1 i2 i3 i4 i5 i6 a v m
      b l verdicts iter1 self1 honest1 at1)
    (iter, self, honest, «at»)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::judge]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Checking.judge
  (self : prepare.coordinator.Checking) (group : prepare.shape.Group)
  (l : Std.Usize) (verdicts : Slice Std.U8) :
  Result prepare.coordinator.Checking
  := do
  let b ← prepare.coordinator.Checking.on self group
  if b
  then
    if l < 1#usize
    then ok self
    else
      if l > group.setting.n
      then ok self
      else
        let b1 ← prepare.coordinator.Checking.joined self l
        if b1
        then
          let i := Slice.len verdicts
          if i < group.setting.n
          then ok self
          else
            let i1 := Slice.len verdicts
            let i2 ←
              prepare.coordinator.Checking.verdicts_len self group l verdicts
            let i3 ← group.setting.n + 1#usize
            prepare.coordinator.Checking.judge_loop
              { start := 1#usize, «end» := i3 } self group.setting.n
              group.setting.f group.setting.t group.setting.slots
              group.setting.degree group.setting.groups group.setting.bits
              group.setting.span group.setting.nonce_second
              group.setting.inverses group.members group.basis l verdicts (i1 =
              i2) group.setting.n
        else ok self
  else ok self

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::count]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Checking.count_loop.body
  (self : prepare.coordinator.Checking) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (iter : core.ops.range.Range Std.Usize) (request : alloc.vec.Vec Std.U8)
  (headers : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) (prepare.coordinator.Checking ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, request, headers))
  | some i8 =>
    let i9 ← i8 - 1#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.fronts i9
    let b1 ← alloc.vec.Vec.is_empty Global v1
    if b1
    then ok (cont (iter1, request, headers))
    else
      let i10 ← i8 - 1#usize
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.fronts i10
      let i11 ←
        prepare.shape.Group.header_len
          {
            setting :=
              {
                n := i,
                f := i1,
                t := i2,
                slots := i3,
                degree := i4,
                groups := i5,
                bits := i6,
                span := i7,
                nonce_second := a,
                inverses := v
              },
            members := m,
            basis := b
          }
      let header ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) v2 { «end» := i11 }
      let i12 ← lift (UScalar.cast .U8 i8)
      let a1 ← prepare.label.header self.sid i12 header
      let s ← lift (Array.to_slice a1)
      let headers1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 headers s
      let i13 ← lift (UScalar.cast .U8 i8)
      let request1 ← alloc.vec.Vec.push request i13
      ok (cont (iter1, request1, headers1))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::count]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Checking.count_loop
  (iter : core.ops.range.Range Std.Usize) (self : prepare.coordinator.Checking)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32) (m : members.Members)
  (b : nilas.list.Basis) (request : alloc.vec.Vec Std.U8)
  (headers : alloc.vec.Vec Std.U8) :
  Result (prepare.coordinator.Checking × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, request1, headers1) =>
      prepare.coordinator.Checking.count_loop.body self i i1 i2 i3 i4 i5 i6 i7
      a v m b iter1 request1 headers1)
    (iter, request, headers)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Checking}::count]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Checking.count
  (self : prepare.coordinator.Checking) (group : prepare.shape.Group)
  (salt : Array Std.U8 32#usize) :
  Result (core.result.Result (prepare.coordinator.Counted × (alloc.vec.Vec
    Std.U8)) prepare.coordinator.Fault)
  := do
  let b ← prepare.coordinator.Checking.on self group
  if b
  then
    let s ← lift (Array.to_slice salt)
    let request ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let i ← group.setting.n + 1#usize
    let (self1, request1, headers) ←
      prepare.coordinator.Checking.count_loop { start := 1#usize, «end» := i }
        self group.setting.n group.setting.f group.setting.t
        group.setting.slots group.setting.degree group.setting.groups
        group.setting.bits group.setting.span group.setting.nonce_second
        group.setting.inverses group.members group.basis request
        (alloc.vec.Vec.new Std.U8)
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) request1 { start := 32#usize }
    let dealers ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let i1 := alloc.vec.Vec.len dealers
    if i1 < group.setting.t
    then ok (core.result.Result.Err prepare.coordinator.Fault.TooFew)
    else
      let s2 := alloc.vec.Vec.deref request1
      let s3 := alloc.vec.Vec.deref headers
      let deal ← prepare.label.deal self1.sid s2 s3
      let s4 := alloc.vec.Vec.deref dealers
      let sorted ← prepare.lot.sort_all group self1.shape deal s4
      ok (core.result.Result.Ok ({ dealt := self1, dealers, deal, sorted },
        request1))
  else ok (core.result.Result.Err prepare.coordinator.Fault.Request)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Counted}::dealers]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Counted.impl.dealers
  (self : prepare.coordinator.Counted) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.dealers)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Counted}::spares]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Counted.spares_loop.body
  (liars : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) liars
        j
    let v1 ← prepare.coordinator.name v i
    ok (cont (iter1, v1))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Counted}::spares]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Counted.spares_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (liars : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v1) => prepare.coordinator.Counted.spares_loop.body liars
      iter1 v1)
    (iter, v)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Counted}::spares]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Counted.spares
  (self : prepare.coordinator.Counted) (group : prepare.shape.Group)
  (replies : Slice (alloc.vec.Vec Std.U8)) (seed : Array Std.U8 64#usize) :
  Result (core.result.Result prepare.coordinator.Judging
    prepare.coordinator.Fault)
  := do
  let b ← prepare.coordinator.Checking.on self.dealt group
  if b
  then
    let i ← prepare.shape.Shape.opened self.dealt.shape
    let i1 := alloc.vec.Vec.len self.dealers
    let len ← i * i1
    let i2 := alloc.vec.Vec.len self.dealers
    let i3 ← prepare.shape.SPOT_TESTS * i2
    let i4 ← len + i3
    let (senders, rows, sums) ←
      prepare.coordinator.vectors group replies i4 len
    let s := alloc.vec.Vec.deref senders
    let s1 := alloc.vec.Vec.deref rows
    let s2 ← lift (Array.to_slice seed)
    let i5 ← 2#usize * len
    let v ← prepare.label.coins s2 i5
    let s3 := alloc.vec.Vec.deref v
    let found ← range_keys.decode.robust s s1 group.setting.f s3
    let r ← core.option.Option.ok_or found prepare.coordinator.Fault.TooFew
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (seeds, liars) := val
      let i6 := alloc.vec.Vec.len liars
      let v1 ←
        prepare.coordinator.Counted.spares_loop
          { start := 0#usize, «end» := i6 } self.dealt.named liars
      let s4 ← prepare.spares.Slots.new group
      ok (core.result.Result.Ok
        {
          counted := { self with dealt := { self.dealt with named := v1 } },
          seeds,
          senders,
          sums,
          slots := s4
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        prepare.coordinator.Judging (core.convert.FromSame
        prepare.coordinator.Fault) residual
  else ok (core.result.Result.Err prepare.coordinator.Fault.Request)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Counted}::body]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Counted.body
  (self : prepare.coordinator.Counted) (group : prepare.shape.Group)
  (i : Std.U8) (a : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.dealt.backs i2
  let i3 ← prepare.shape.Shape.body_at self.dealt.shape group a
  let i4 ← a + 1#usize
  let i5 ← prepare.shape.Shape.body_at self.dealt.shape group i4
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
    { start := i3, «end» := i5 }

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Counted}::digests]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Counted.digests
  (self : prepare.coordinator.Counted) (i : Std.U8) :
  Result (Slice Std.U8)
  := do
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 - 1#usize
  let front ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.dealt.fronts i2
  let i3 := alloc.vec.Vec.len front
  let i4 ← prepare.shape.Shape.key_lots self.dealt.shape
  let i5 ← 64#usize * i4
  let i6 ← i3 - i5
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
    front { start := i6 }

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Counted}::opening]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Counted.opening
  (self : prepare.coordinator.Counted) (group : prepare.shape.Group)
  (i : Std.U8) (a : Std.Usize) (master : Slice Std.U8) :
  Result (Array Std.U8 48#usize)
  := do
  let «at» ← prepare.shape.Shape.listed_at self.dealt.shape group a
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.dealt.backs i2
  let i3 ← «at» + prepare.shape.OPENING_LEN
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
      { start := «at», «end» := i3 }
  prepare.label.listed self.dealt.sid i a master s

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::dealers]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Judging.dealers
  (self : prepare.coordinator.Judging) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.counted.dealers)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::given]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.given_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (j : Std.Usize) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v k
    let i ← prepare.shape.SPOT_TESTS * j
    let i1 ← i + r
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i1
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::given]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.given_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (j : Std.Usize) (r : Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => prepare.coordinator.Judging.given_loop.body v j r
      iter1 out1)
    (iter, out)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::given]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Judging.given
  (self : prepare.coordinator.Judging) (j : Std.Usize) (r : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := alloc.vec.Vec.len self.senders
  prepare.coordinator.Judging.given_loop { start := 0#usize, «end» := i }
    self.sums j r (alloc.vec.Vec.new Std.U32)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::ordered]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.ordered_loop.body
  (v : alloc.vec.Vec Std.U8) (a : Array Std.U8 64#usize)
  (examined : Slice prepare.coordinator.Examined)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    if good
    then
      let e ← Slice.index_usize examined j
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v j
      if e.dealer = i
      then
        let e1 ← Slice.index_usize examined j
        let s ← lift (Array.to_slice e1.deal)
        let s1 ← lift (Array.to_slice a)
        let good1 ← range_keys.wire.equal s s1
        ok (cont (iter1, good1))
      else ok (cont (iter1, false))
    else ok (cont (iter1, false))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::ordered]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.ordered_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (a : Array Std.U8 64#usize) (examined : Slice prepare.coordinator.Examined)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => prepare.coordinator.Judging.ordered_loop.body v a
      examined iter1 good1)
    (iter, good)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::ordered]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Judging.ordered
  (self : prepare.coordinator.Judging)
  (examined : Slice prepare.coordinator.Examined) :
  Result Bool
  := do
  let i := Slice.len examined
  let i1 := alloc.vec.Vec.len self.counted.dealers
  let i2 := Slice.len examined
  prepare.coordinator.Judging.ordered_loop { start := 0#usize, «end» := i2 }
    self.counted.dealers self.counted.deal examined (i = i1)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::examine]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.examine_loop0.body
  (v : alloc.vec.Vec Std.U32) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32)
  (i7 : Std.Usize) (a : Array Std.I32 6#usize) (v1 : alloc.vec.Vec Std.U32)
  (m : members.Members) (b : nilas.list.Basis) (j : Std.Usize)
  (shape : prepare.shape.Shape) (a1 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v6 : alloc.vec.Vec Bool)
  (v7 : alloc.vec.Vec Std.U8) (v8 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (v9 : alloc.vec.Vec prepare.lot.Sorted)
  (i8 : Std.U8) (shape1 : prepare.shape.Shape)
  (spare : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (b1 : Bool)
  (v10 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × Bool × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × Bool × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, b1, v10))
  | some x =>
    let s := alloc.vec.Vec.deref v
    let i9 ← prepare.shape.Shape.opened shape1
    let i10 ← i9 * j
    let i11 ← prepare.shape.SEED * x
    let i12 ← i10 + i11
    let seed ← range_keys.wire.seed_bytes s i12
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        spare x
    let s1 ← lift (Array.to_slice seed)
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows)
    let i13 ←
      prepare.shape.Group.width
        {
          setting :=
            {
              n := i,
              f := i1,
              t := i2,
              slots := i3,
              degree := i4,
              groups := i5,
              bits := i6,
              span := i7,
              nonce_second := a,
              inverses := v1
            },
          members := m,
          basis := b
        }
    let i14 ← i13 * x
    let (formed, s3) ←
      prepare.lot.form
        {
          setting :=
            {
              n := i,
              f := i1,
              t := i2,
              slots := i3,
              degree := i4,
              groups := i5,
              bits := i6,
              span := i7,
              nonce_second := a,
              inverses := v1
            },
          members := m,
          basis := b
        } shape1 a1 i8 a3 s1 s2 i14
    let (rows1, formed1, b2) ←
      if b1
      then
        do
        let s4 := alloc.vec.Vec.deref formed.body
        let s5 ←
          prepare.coordinator.Counted.body
            {
              dealt :=
                {
                  shape,
                  sid := a1,
                  lives := v2,
                  keys := v3,
                  fronts := v4,
                  backs := v5,
                  out := v6,
                  named := v7
                },
              dealers := v8,
              deal := a2,
              sorted := v9
            }
            {
              setting :=
                {
                  n := i,
                  f := i1,
                  t := i2,
                  slots := i3,
                  degree := i4,
                  groups := i5,
                  bits := i6,
                  span := i7,
                  nonce_second := a,
                  inverses := v1
                },
              members := m,
              basis := b
            } i8 a3
        let b3 ← range_keys.wire.equal s4 s5
        let rows2 := deref_mut_back s3
        ok (rows2, formed, b3)
      else let rows2 := deref_mut_back s3
           ok (rows2, formed, false)
    let i15 ← prepare.shape.Shape.key_lots shape1
    if a3 < i15
    then
      let i16 ← prepare.shape.Shape.opened shape1
      let i17 ← i16 * j
      let i18 := alloc.vec.Vec.len spare
      let i19 ← i18 + x
      let i20 ← prepare.shape.SEED * i19
      let i21 ← i17 + i20
      let dealt ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U32) v { start := i21 }
      if b2
      then
        let s4 ←
          prepare.coordinator.Counted.digests
            {
              dealt :=
                {
                  shape,
                  sid := a1,
                  lives := v2,
                  keys := v3,
                  fronts := v4,
                  backs := v5,
                  out := v6,
                  named := v7
                },
              dealers := v8,
              deal := a2,
              sorted := v9
            } i8
        let i22 ← 64#usize * a3
        let b3 ← nilas.commit.digest_at s4 i22 formed1.digest
        if b3
        then
          let s5 := alloc.vec.Vec.deref formed1.drawn.values
          let b4 ← prepare.values.same s5 dealt
          ok (cont (iter1, rows1, b4, v10))
        else ok (cont (iter1, rows1, false, v10))
      else ok (cont (iter1, rows1, false, v10))
    else
      let s4 ← lift (Array.to_slice formed1.drawn.bytes)
      let v11 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v10 s4
      ok (cont (iter1, rows1, b2, v11))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::examine]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.examine_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v1 : alloc.vec.Vec Std.U32)
  (m : members.Members) (b : nilas.list.Basis) (j : Std.Usize)
  (shape : prepare.shape.Shape) (a1 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v6 : alloc.vec.Vec Bool)
  (v7 : alloc.vec.Vec Std.U8) (v8 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (v9 : alloc.vec.Vec prepare.lot.Sorted)
  (i8 : Std.U8) (shape1 : prepare.shape.Shape)
  (spare : alloc.vec.Vec Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (b1 : Bool)
  (v10 : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × Bool × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, rows1, b2, v11) =>
      prepare.coordinator.Judging.examine_loop0.body v i i1 i2 i3 i4 i5 i6 i7 a
      v1 m b j shape a1 v2 v3 v4 v5 v6 v7 v8 a2 v9 i8 shape1 spare iter1 rows1
      b2 v11)
    (iter, rows, b1, v10)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::examine]: loop body 1:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.examine_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32) (m : members.Members)
  (b : nilas.list.Basis) (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (weights : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (at_slots : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done at_slots)
  | some s =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) rows s
    let s1 := alloc.vec.Vec.deref v1
    let s2 := alloc.vec.Vec.deref weights
    let at_slots1 ←
      prepare.spares.sums
        {
          setting :=
            {
              n := i,
              f := i1,
              t := i2,
              slots := i3,
              degree := i4,
              groups := i5,
              bits := i6,
              span := i7,
              nonce_second := a,
              inverses := v
            },
          members := m,
          basis := b
        } s1 s2 at_slots
    ok (cont (iter1, at_slots1))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::examine]: loop 1:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.examine_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (weights : alloc.vec.Vec Std.U32) (at_slots : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, at_slots1) => prepare.coordinator.Judging.examine_loop1.body i
      i1 i2 i3 i4 i5 i6 i7 a v m b rows weights iter1 at_slots1)
    (iter, at_slots)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::examine]: loop body 3:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.examine_loop2_loop0.body
  (at_slots : alloc.vec.Vec Std.U32) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (slots : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some s =>
    let i ← prepare.shape.SPOT_TESTS * s
    let i1 ← i + r
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        at_slots i1
    let slots1 ← alloc.vec.Vec.push slots i2
    ok (cont (iter1, slots1))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::examine]: loop 3:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.examine_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (at_slots : alloc.vec.Vec Std.U32)
  (r : Std.Usize) (slots : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, slots1) =>
      prepare.coordinator.Judging.examine_loop2_loop0.body at_slots r iter1
      slots1)
    (iter, slots)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::examine]: loop body 2:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.examine_loop2.body
  (s : prepare.shape.Shape) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v4 : alloc.vec.Vec Bool)
  (v5 : alloc.vec.Vec Std.U8) (v6 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (v7 : alloc.vec.Vec prepare.lot.Sorted)
  (v8 : alloc.vec.Vec Std.U32) (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (s1 : prepare.spares.Slots)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a2 : Array Std.I32 6#usize) (v11 : alloc.vec.Vec Std.U32)
  (m : members.Members) (b : nilas.list.Basis) (j : Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (at_slots : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (fits : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some r =>
    let i8 := alloc.vec.Vec.len rows
    let slots ←
      prepare.coordinator.Judging.examine_loop2_loop0
        { start := 0#usize, «end» := i8 } at_slots r (alloc.vec.Vec.new
        Std.U32)
    let s2 := alloc.vec.Vec.deref v9
    let v12 ←
      prepare.coordinator.Judging.given
        {
          counted :=
            {
              dealt :=
                {
                  shape := s,
                  sid := a,
                  lives := v,
                  keys := v1,
                  fronts := v2,
                  backs := v3,
                  out := v4,
                  named := v5
                },
              dealers := v6,
              deal := a1,
              sorted := v7
            },
          seeds := v8,
          senders := v9,
          sums := v10,
          slots := s1
        } j r
    let s3 := alloc.vec.Vec.deref v12
    let s4 := alloc.vec.Vec.deref slots
    let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut fits)
    let s6 ←
      prepare.spares.Slots.sift s1
        {
          setting :=
            {
              n := i,
              f := i1,
              t := i2,
              slots := i3,
              degree := i4,
              groups := i5,
              bits := i6,
              span := i7,
              nonce_second := a2,
              inverses := v11
            },
          members := m,
          basis := b
        } s2 s3 s4 s5
    let fits1 := deref_mut_back s6
    ok (cont (iter1, fits1))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::examine]: loop 2:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.examine_loop2
  (iter : core.ops.range.Range Std.Usize) (s : prepare.shape.Shape)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v4 : alloc.vec.Vec Bool)
  (v5 : alloc.vec.Vec Std.U8) (v6 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (v7 : alloc.vec.Vec prepare.lot.Sorted)
  (v8 : alloc.vec.Vec Std.U32) (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (s1 : prepare.spares.Slots)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a2 : Array Std.I32 6#usize) (v11 : alloc.vec.Vec Std.U32)
  (m : members.Members) (b : nilas.list.Basis) (j : Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (at_slots : alloc.vec.Vec Std.U32) (fits : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, fits1) => prepare.coordinator.Judging.examine_loop2.body s a v
      v1 v2 v3 v4 v5 v6 a1 v7 v8 v9 v10 s1 i i1 i2 i3 i4 i5 i6 i7 a2 v11 m b j
      rows at_slots iter1 fits1)
    (iter, fits)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::examine]: loop body 4:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.examine_loop3.body
  (v : alloc.vec.Vec Std.U32) (fits : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some k =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) fits k
    if b
    then ok (cont (iter1, v1))
    else
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v k
      let i1 ← lift (UScalar.cast .U8 i)
      let v2 ← alloc.vec.Vec.push v1 i1
      ok (cont (iter1, v2))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::examine]: loop 4:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.examine_loop3
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (fits : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v2) => prepare.coordinator.Judging.examine_loop3.body v fits
      iter1 v2)
    (iter, v1)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::examine]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Judging.examine
  (self : prepare.coordinator.Judging) (group : prepare.shape.Group)
  (j : Std.Usize) :
  Result prepare.coordinator.Examined
  := do
  let b ← prepare.coordinator.Checking.on self.counted.dealt group
  if b
  then
    let i := alloc.vec.Vec.len self.counted.dealers
    if j >= i
    then
      let a := Array.repeat 64#usize 0#u8
      ok
        {
          deal := a,
          dealer := 0#u8,
          passes := false,
          caught := false,
          openings := (alloc.vec.Vec.new Std.U8),
          misfits := (alloc.vec.Vec.new Std.U8)
        }
    else
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          self.counted.dealers j
      let i2 ← lift (UScalar.cast .Usize i1)
      let i3 ← i2 - 1#usize
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          prepare.lot.Sorted) self.counted.sorted i3
      let i4 ← prepare.shape.Group.width group
      let i5 := alloc.vec.Vec.len s.spare
      let i6 ← i4 * i5
      let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i6
      let rows ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32) v
          group.setting.slots
      let i7 := alloc.vec.Vec.len s.spare
      let (rows1, b1, v1) ←
        prepare.coordinator.Judging.examine_loop0
          { start := 0#usize, «end» := i7 } self.seeds group.setting.n
          group.setting.f group.setting.t group.setting.slots
          group.setting.degree group.setting.groups group.setting.bits
          group.setting.span group.setting.nonce_second group.setting.inverses
          group.members group.basis j self.counted.dealt.shape
          self.counted.dealt.sid self.counted.dealt.lives
          self.counted.dealt.keys self.counted.dealt.fronts
          self.counted.dealt.backs self.counted.dealt.out
          self.counted.dealt.named self.counted.dealers self.counted.deal
          self.counted.sorted i1 self.counted.dealt.shape s.spare rows true
          (alloc.vec.Vec.new Std.U8)
      let weights ←
        prepare.spares.weights group self.counted.dealt.shape self.counted.deal
          i1
      let i8 := alloc.vec.Vec.len rows1
      let at_slots ←
        prepare.coordinator.Judging.examine_loop1
          { start := 0#usize, «end» := i8 } group.setting.n group.setting.f
          group.setting.t group.setting.slots group.setting.degree
          group.setting.groups group.setting.bits group.setting.span
          group.setting.nonce_second group.setting.inverses group.members
          group.basis rows1 weights (alloc.vec.Vec.new Std.U32)
      let i9 := alloc.vec.Vec.len self.senders
      let fits ← alloc.vec.from_elem core.clone.CloneBool true i9
      let fits1 ←
        prepare.coordinator.Judging.examine_loop2
          { start := 0#usize, «end» := prepare.shape.SPOT_TESTS }
          self.counted.dealt.shape self.counted.dealt.sid
          self.counted.dealt.lives self.counted.dealt.keys
          self.counted.dealt.fronts self.counted.dealt.backs
          self.counted.dealt.out self.counted.dealt.named self.counted.dealers
          self.counted.deal self.counted.sorted self.seeds self.senders
          self.sums self.slots group.setting.n group.setting.f group.setting.t
          group.setting.slots group.setting.degree group.setting.groups
          group.setting.bits group.setting.span group.setting.nonce_second
          group.setting.inverses group.members group.basis j rows1 at_slots
          fits
      let i10 := alloc.vec.Vec.len fits1
      let v2 ←
        prepare.coordinator.Judging.examine_loop3
          { start := 0#usize, «end» := i10 } self.senders (alloc.vec.Vec.new
          Std.U8) fits1
      if b1
      then
        let i11 := alloc.vec.Vec.len self.senders
        let i12 := alloc.vec.Vec.len v2
        let i13 ← i11 - i12
        let i14 ← 2#usize * group.setting.f
        ok
          {
            deal := self.counted.deal,
            dealer := i1,
            passes := (i13 >= i14),
            caught := (¬ b1),
            openings := v1,
            misfits := v2
          }
      else
        ok
          {
            deal := self.counted.deal,
            dealer := i1,
            passes := false,
            caught := (¬ b1),
            openings := v1,
            misfits := v2
          }
  else
    let a := Array.repeat 64#usize 0#u8
    ok
      {
        deal := a,
        dealer := 0#u8,
        passes := false,
        caught := false,
        openings := (alloc.vec.Vec.new Std.U8),
        misfits := (alloc.vec.Vec.new Std.U8)
      }

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::disputes]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.disputes_loop.body
  (examined : Slice prepare.coordinator.Examined) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let e ← Slice.index_usize examined j
    if e.passes
    then
      let e1 ← Slice.index_usize examined j
      let s := alloc.vec.Vec.deref e1.misfits
      let i ← lift (UScalar.cast .U8 l)
      let o1 ← nilas.list.place_of s i
      let b := core.option.Option.is_some o1
      if b
      then
        let e2 ← Slice.index_usize examined j
        let out1 ← alloc.vec.Vec.push out e2.dealer
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::disputes]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.disputes_loop
  (iter : core.ops.range.Range Std.Usize)
  (examined : Slice prepare.coordinator.Examined) (l : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => prepare.coordinator.Judging.disputes_loop.body
      examined l iter1 out1)
    (iter, out)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::disputes]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Judging.disputes
  (self : prepare.coordinator.Judging)
  (examined : Slice prepare.coordinator.Examined) (l : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if l < 1#usize
  then ok (alloc.vec.Vec.new Std.U8)
  else
    let i := alloc.vec.Vec.len self.counted.dealt.keys
    if l > i
    then ok (alloc.vec.Vec.new Std.U8)
    else
      let i1 := Slice.len examined
      prepare.coordinator.Judging.disputes_loop
        { start := 0#usize, «end» := i1 } examined l (alloc.vec.Vec.new Std.U8)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::fixed]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Judging.fixed
  (self : prepare.coordinator.Judging) (group : prepare.shape.Group)
  (result : prepare.coordinator.Examined) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.senders
  let i1 := alloc.vec.Vec.len result.misfits
  let i2 ← lift (core.num.Usize.saturating_sub i i1)
  let i3 ← 2#usize * group.setting.f
  ok (i2 >= i3)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::short]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.short_loop.body
  (c : prepare.coordinator.Checking) (v : alloc.vec.Vec Std.U8)
  (a : Array Std.U8 64#usize) (v1 : alloc.vec.Vec prepare.lot.Sorted)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (s : prepare.spares.Slots)
  (group : prepare.shape.Group) (examined : Slice prepare.coordinator.Examined)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let e ← Slice.index_usize examined j
    if e.caught
    then ok (cont (iter1, out))
    else
      let e1 ← Slice.index_usize examined j
      let b ←
        prepare.coordinator.Judging.fixed
          {
            counted := { dealt := c, dealers := v, deal := a, sorted := v1 },
            seeds := v2,
            senders := v3,
            sums := v4,
            slots := s
          } group e1
      if b
      then ok (cont (iter1, out))
      else
        let e2 ← Slice.index_usize examined j
        let out1 ← alloc.vec.Vec.push out e2.dealer
        ok (cont (iter1, out1))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::short]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.short_loop
  (iter : core.ops.range.Range Std.Usize) (c : prepare.coordinator.Checking)
  (v : alloc.vec.Vec Std.U8) (a : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec prepare.lot.Sorted) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (s : prepare.spares.Slots) (group : prepare.shape.Group)
  (examined : Slice prepare.coordinator.Examined) (out : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => prepare.coordinator.Judging.short_loop.body c v a v1
      v2 v3 v4 s group examined iter1 out1)
    (iter, out)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::short]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Judging.short
  (self : prepare.coordinator.Judging) (group : prepare.shape.Group)
  (examined : Slice prepare.coordinator.Examined) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b ← prepare.coordinator.Checking.on self.counted.dealt group
  if b
  then
    let b1 ← prepare.coordinator.Judging.ordered self examined
    if b1
    then
      let i := Slice.len examined
      let out ←
        prepare.coordinator.Judging.short_loop { start := 0#usize, «end» := i }
          self.counted.dealt self.counted.dealers self.counted.deal
          self.counted.sorted self.seeds self.senders self.sums self.slots
          group examined (alloc.vec.Vec.new Std.U8)
      let i1 := alloc.vec.Vec.len out
      if i1 > group.setting.f
      then ok (alloc.vec.Vec.new Std.U8)
      else ok out
    else ok (alloc.vec.Vec.new Std.U8)
  else ok (alloc.vec.Vec.new Std.U8)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::stands]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.stands_loop.body
  (v : alloc.vec.Vec Std.U32) (l : Std.Usize) (k : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := alloc.vec.Vec.len v
  if k < i
  then
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v k
    let i2 ← lift (UScalar.cast .U32 l)
    if i1 != i2
    then let k1 ← k + 1#usize
         ok (cont k1)
    else ok (done k)
  else ok (done k)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::stands]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.stands_loop
  (v : alloc.vec.Vec Std.U32) (l : Std.Usize) (k : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun k1 => prepare.coordinator.Judging.stands_loop.body v l k1)
    k

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::stands]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Judging.stands
  (self : prepare.coordinator.Judging) (group : prepare.shape.Group)
  (j : Std.Usize) (l : Std.Usize) (showing : Slice Std.U8) :
  Result Bool
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.counted.dealers j
  let i1 ← prepare.shape.Group.roots_at group
  let i2 ← l - 1#usize
  let i3 ← prepare.shape.LEAF_LEN * i2
  let «at» ← i1 + i3
  let i4 ← lift (UScalar.cast .Usize i)
  let i5 ← i4 - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.counted.dealt.fronts i5
  let i6 ← «at» + prepare.shape.LEAF_LEN
  let root ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
      { start := «at», «end» := i6 }
  let i7 ← lift (UScalar.cast .U8 l)
  let pair ← prepare.label.pair self.counted.dealt.sid i i7
  let s ← lift (Array.to_slice pair)
  let i8 ← lift (UScalar.cast .Usize i)
  let i9 ← i8 - 1#usize
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      prepare.lot.Sorted) self.counted.sorted i9
  let s2 := alloc.vec.Vec.deref s1.spare
  let points ←
    prepare.spares.shown group self.counted.dealt.shape s root s2 showing
  let k ← prepare.coordinator.Judging.stands_loop self.senders l 0#usize
  match points with
  | none => ok false
  | some points1 =>
    let i10 := alloc.vec.Vec.len self.senders
    if k < i10
    then
      let s3 := alloc.vec.Vec.deref points1
      let v1 ←
        prepare.spares.weights group self.counted.dealt.shape self.counted.deal
          i
      let s4 := alloc.vec.Vec.deref v1
      let sums ← prepare.spares.sums group s3 s4 (alloc.vec.Vec.new Std.U32)
      let s5 := alloc.vec.Vec.deref sums
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) self.sums k
      let i11 ← prepare.shape.SPOT_TESTS * j
      let i12 ← j + 1#usize
      let i13 ← prepare.shape.SPOT_TESTS * i12
      let s6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U32) v2 { start := i11, «end» := i13 }
      prepare.values.same s5 s6
    else ok false

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::settle]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.settle_loop.body
  (s : prepare.shape.Shape) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v4 : alloc.vec.Vec Bool)
  (v5 : alloc.vec.Vec Std.U8) (a1 : Array Std.U8 64#usize)
  (v6 : alloc.vec.Vec prepare.lot.Sorted) (v7 : alloc.vec.Vec Std.U32)
  (v8 : alloc.vec.Vec Std.U32) (v9 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (s1 : prepare.spares.Slots) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32)
  (i7 : Std.Usize) (a2 : Array Std.I32 6#usize) (v10 : alloc.vec.Vec Std.U32)
  (m : members.Members) (b : nilas.list.Basis) (l : Std.Usize)
  (asked : Slice Std.U8) (showing : Slice Std.U8) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v11 : alloc.vec.Vec Std.U8)
  (examined : Slice prepare.coordinator.Examined) (honest : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Slice prepare.coordinator.Examined) × Bool) ((alloc.vec.Vec
    Std.U8) × (Slice prepare.coordinator.Examined)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v11, examined))
  | some j =>
    let e ← Slice.index_usize examined j
    let o1 ← nilas.list.place_of asked e.dealer
    match o1 with
    | none => ok (cont (iter1, v11, examined, honest))
    | some x =>
      if honest
      then
        let e1 ← Slice.index_usize examined j
        let s2 := alloc.vec.Vec.deref e1.misfits
        let i8 ← lift (UScalar.cast .U8 l)
        let o2 ← nilas.list.place_of s2 i8
        let b1 := core.option.Option.is_some o2
        if b1
        then
          let i9 ← each * x
          let i10 ← x + 1#usize
          let i11 ← each * i10
          let s3 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) showing
              { start := i9, «end» := i11 }
          let honest1 ←
            prepare.coordinator.Judging.stands
              {
                counted :=
                  {
                    dealt :=
                      {
                        shape := s,
                        sid := a,
                        lives := v,
                        keys := v1,
                        fronts := v2,
                        backs := v3,
                        out := v4,
                        named := v11
                      },
                    dealers := v5,
                    deal := a1,
                    sorted := v6
                  },
                seeds := v7,
                senders := v8,
                sums := v9,
                slots := s1
              }
              {
                setting :=
                  {
                    n := i,
                    f := i1,
                    t := i2,
                    slots := i3,
                    degree := i4,
                    groups := i5,
                    bits := i6,
                    span := i7,
                    nonce_second := a2,
                    inverses := v10
                  },
                members := m,
                basis := b
              } j l s3
          let e2 ← Slice.index_usize examined j
          let fixed ←
            prepare.coordinator.Judging.fixed
              {
                counted :=
                  {
                    dealt :=
                      {
                        shape := s,
                        sid := a,
                        lives := v,
                        keys := v1,
                        fronts := v2,
                        backs := v3,
                        out := v4,
                        named := v11
                      },
                    dealers := v5,
                    deal := a1,
                    sorted := v6
                  },
                seeds := v7,
                senders := v8,
                sums := v9,
                slots := s1
              }
              {
                setting :=
                  {
                    n := i,
                    f := i1,
                    t := i2,
                    slots := i3,
                    degree := i4,
                    groups := i5,
                    bits := i6,
                    span := i7,
                    nonce_second := a2,
                    inverses := v10
                  },
                members := m,
                basis := b
              } e2
          let (e3, index_mut_back) ← Slice.index_mut_usize examined j
          let i12 ← lift (UScalar.cast .U8 l)
          let (cheater, e4) ← prepare.coordinator.convict e3 honest1 i12
          if fixed
          then
            let v12 ← prepare.coordinator.name v11 cheater
            let s4 := index_mut_back e4
            ok (cont (iter1, v12, s4, honest1))
          else
            if honest1
            then let s4 := index_mut_back e4
                 ok (cont (iter1, v11, s4, true))
            else
              let v12 ← prepare.coordinator.name v11 cheater
              let s4 := index_mut_back e4
              ok (cont (iter1, v12, s4, false))
        else ok (cont (iter1, v11, examined, true))
      else ok (cont (iter1, v11, examined, false))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::settle]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.settle_loop
  (iter : core.ops.range.Range Std.Usize) (s : prepare.shape.Shape)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v4 : alloc.vec.Vec Bool)
  (v5 : alloc.vec.Vec Std.U8) (v6 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (v7 : alloc.vec.Vec prepare.lot.Sorted)
  (v8 : alloc.vec.Vec Std.U32) (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (s1 : prepare.spares.Slots)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a2 : Array Std.I32 6#usize) (v11 : alloc.vec.Vec Std.U32)
  (m : members.Members) (b : nilas.list.Basis)
  (examined : Slice prepare.coordinator.Examined) (l : Std.Usize)
  (asked : Slice Std.U8) (showing : Slice Std.U8) (each : Std.Usize)
  (honest : Bool) :
  Result ((alloc.vec.Vec Std.U8) × (Slice prepare.coordinator.Examined))
  := do
  loop
    (fun (iter1, v12, examined1, honest1) =>
      prepare.coordinator.Judging.settle_loop.body s a v v1 v2 v3 v4 v6 a1 v7
      v8 v9 v10 s1 i i1 i2 i3 i4 i5 i6 i7 a2 v11 m b l asked showing each iter1
      v12 examined1 honest1)
    (iter, v5, examined, honest)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::settle]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Judging.settle
  (self : prepare.coordinator.Judging) (group : prepare.shape.Group)
  (examined : Slice prepare.coordinator.Examined) (l : Std.Usize)
  (asked : Slice Std.U8) (showing : Slice Std.U8) :
  Result (prepare.coordinator.Judging × (Slice prepare.coordinator.Examined))
  := do
  let b ← prepare.coordinator.Checking.on self.counted.dealt group
  if b
  then
    let b1 ← prepare.coordinator.Judging.ordered self examined
    if b1
    then
      let each ← prepare.shape.Shape.showing_len self.counted.dealt.shape group
      if l < 1#usize
      then ok (self, examined)
      else
        if l > group.setting.n
        then ok (self, examined)
        else
          let i := Slice.len showing
          let i1 := Slice.len asked
          let i2 ← each * i1
          if i != i2
          then ok (self, examined)
          else
            let i3 := Slice.len examined
            let (v, examined1) ←
              prepare.coordinator.Judging.settle_loop
                { start := 0#usize, «end» := i3 } self.counted.dealt.shape
                self.counted.dealt.sid self.counted.dealt.lives
                self.counted.dealt.keys self.counted.dealt.fronts
                self.counted.dealt.backs self.counted.dealt.out
                self.counted.dealt.named self.counted.dealers self.counted.deal
                self.counted.sorted self.seeds self.senders self.sums
                self.slots group.setting.n group.setting.f group.setting.t
                group.setting.slots group.setting.degree group.setting.groups
                group.setting.bits group.setting.span
                group.setting.nonce_second group.setting.inverses group.members
                group.basis examined l asked showing each true
            ok
              ({
                 self
                   with
                   counted :=
                     {
                       self.counted
                         with
                         dealt := { self.counted.dealt with named := v }
                     }
               }, examined1)
    else ok (self, examined)
  else ok (self, examined)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::standing]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.standing_loop.body
  (s : prepare.shape.Shape) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v4 : alloc.vec.Vec Bool)
  (v5 : alloc.vec.Vec Std.U8) (v6 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (v7 : alloc.vec.Vec prepare.lot.Sorted)
  (v8 : alloc.vec.Vec Std.U32) (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (s1 : prepare.spares.Slots)
  (group : prepare.shape.Group) (j : Std.Usize)
  (showings : Slice (alloc.vec.Vec Std.U8)) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (senders : alloc.vec.Vec Std.U32)
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (fallen : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec
    Std.U8)) ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.U32))
    × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (senders, sums, fallen))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v9 k
    let l ← lift (UScalar.cast .Usize i)
    let i1 ← prepare.coordinator.length showings l
    if i1 = each
    then
      let i2 ← l - 1#usize
      let v11 ← Slice.index_usize showings i2
      let s2 := alloc.vec.Vec.deref v11
      let b ←
        prepare.coordinator.Judging.stands
          {
            counted :=
              {
                dealt :=
                  {
                    shape := s,
                    sid := a,
                    lives := v,
                    keys := v1,
                    fronts := v2,
                    backs := v3,
                    out := v4,
                    named := v5
                  },
                dealers := v6,
                deal := a1,
                sorted := v7
              },
            seeds := v8,
            senders := v9,
            sums := v10,
            slots := s1
          } group j l s2
      if b
      then
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            v9 k
        let senders1 ← alloc.vec.Vec.push senders i3
        let v12 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) v10 k
        let v13 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v12
        let sums1 ← alloc.vec.Vec.push sums v13
        ok (cont (iter1, senders1, sums1, fallen))
      else
        let i3 ← lift (UScalar.cast .U8 l)
        let fallen1 ← alloc.vec.Vec.push fallen i3
        ok (cont (iter1, senders, sums, fallen1))
    else ok (cont (iter1, senders, sums, fallen))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::standing]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.standing_loop
  (iter : core.ops.range.Range Std.Usize) (s : prepare.shape.Shape)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v4 : alloc.vec.Vec Bool)
  (v5 : alloc.vec.Vec Std.U8) (v6 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (v7 : alloc.vec.Vec prepare.lot.Sorted)
  (v8 : alloc.vec.Vec Std.U32) (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (s1 : prepare.spares.Slots)
  (group : prepare.shape.Group) (j : Std.Usize)
  (showings : Slice (alloc.vec.Vec Std.U8)) (each : Std.Usize)
  (senders : alloc.vec.Vec Std.U32)
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (fallen : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, senders1, sums1, fallen1) =>
      prepare.coordinator.Judging.standing_loop.body s a v v1 v2 v3 v4 v5 v6 a1
      v7 v8 v9 v10 s1 group j showings each iter1 senders1 sums1 fallen1)
    (iter, senders, sums, fallen)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::standing]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Judging.standing
  (self : prepare.coordinator.Judging) (group : prepare.shape.Group)
  (j : Std.Usize) (showings : Slice (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec Std.U8))
  := do
  let each ← prepare.shape.Shape.showing_len self.counted.dealt.shape group
  let i := alloc.vec.Vec.len self.senders
  prepare.coordinator.Judging.standing_loop { start := 0#usize, «end» := i }
    self.counted.dealt.shape self.counted.dealt.sid self.counted.dealt.lives
    self.counted.dealt.keys self.counted.dealt.fronts self.counted.dealt.backs
    self.counted.dealt.out self.counted.dealt.named self.counted.dealers
    self.counted.deal self.counted.sorted self.seeds self.senders self.sums
    self.slots group j showings each (alloc.vec.Vec.new Std.U32)
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U32)) (alloc.vec.Vec.new Std.U8)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::expose]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Judging.expose
  (self : prepare.coordinator.Judging) (group : prepare.shape.Group)
  (j : Std.Usize) (showings : Slice (alloc.vec.Vec Std.U8)) :
  Result prepare.coordinator.Judging
  := do
  let b ← prepare.coordinator.Checking.on self.counted.dealt group
  if b
  then
    let i := alloc.vec.Vec.len self.counted.dealers
    if j >= i
    then ok self
    else
      let (senders, sums, fallen) ←
        prepare.coordinator.Judging.standing self group j showings
      let s := alloc.vec.Vec.deref fallen
      let v ← prepare.coordinator.name_all self.counted.dealt.named s
      let i1 := alloc.vec.Vec.len senders
      if i1 > group.setting.f
      then
        let (senders1, v1) := core.mem.replace self.senders senders
        let (sums1, v2) := core.mem.replace self.sums sums
        let again ←
          prepare.coordinator.Judging.examine
            {
              self
                with
                counted :=
                  {
                    self.counted
                      with
                      dealt := { self.counted.dealt with named := v }
                  },
                senders := v1,
                sums := v2
            } group j
        let b1 ← alloc.vec.Vec.is_empty Global again.misfits
        if b1
        then
          ok
            {
              self
                with
                counted :=
                  {
                    self.counted
                      with
                      dealt := { self.counted.dealt with named := v }
                  },
                senders := senders1,
                sums := sums1
            }
        else
          let v3 ← prepare.coordinator.name v again.dealer
          ok
            {
              self
                with
                counted :=
                  {
                    self.counted
                      with
                      dealt := { self.counted.dealt with named := v3 }
                  },
                senders := senders1,
                sums := sums1
            }
      else
        ok
          {
            self
              with
              counted :=
                {
                  self.counted
                    with
                    dealt := { self.counted.dealt with named := v }
                }
          }
  else ok self

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::named]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.named_loop.body
  (examined : Slice prepare.coordinator.Examined)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let e ← Slice.index_usize examined j
    if e.caught
    then
      let e1 ← Slice.index_usize examined j
      let out1 ← prepare.coordinator.name out e1.dealer
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::named]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.named_loop
  (iter : core.ops.range.Range Std.Usize)
  (examined : Slice prepare.coordinator.Examined) (out : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => prepare.coordinator.Judging.named_loop.body examined
      iter1 out1)
    (iter, out)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::named]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Judging.named
  (self : prepare.coordinator.Judging)
  (examined : Slice prepare.coordinator.Examined) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ←
    alloc.vec.CloneVec.clone core.clone.CloneU8 self.counted.dealt.named
  let b ← prepare.coordinator.Judging.ordered self examined
  if b
  then
    let i := Slice.len examined
    prepare.coordinator.Judging.named_loop { start := 0#usize, «end» := i }
      examined out
  else ok out

/-- [freshet::prepare::coordinator::reduced]: loop body 1:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.reduced_loop0_loop0.body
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

/-- [freshet::prepare::coordinator::reduced]: loop 1:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.reduced_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : Array (Array Std.U32 256#usize) 6#usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) (i : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, out1) => prepare.coordinator.reduced_loop0_loop0.body v i
      iter1 out1)
    (iter, out)

/-- [freshet::prepare::coordinator::reduced]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.reduced_loop0.body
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
      prepare.coordinator.reduced_loop0_loop0
        { start := 0#usize, «end» := 256#usize } v out i
    ok (cont (iter1, out1))

/-- [freshet::prepare::coordinator::reduced]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.reduced_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : Array (Array Std.U32 256#usize) 6#usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, out1) => prepare.coordinator.reduced_loop0.body v iter1 out1)
    (iter, out)

/-- [freshet::prepare::coordinator::reduced]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[reducible]
def _root_.freshet.prepare.coordinator.reduced
  (v : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  prepare.coordinator.reduced_loop0
    { start := 0#usize, «end» := nilas.suite.K } v v

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::plan]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.plan_loop0.body
  (examined : alloc.vec.Vec prepare.coordinator.Examined)
  (iter : core.ops.range.Range Std.Usize) (passing : alloc.vec.Vec Std.U8)
  (openings : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) ((alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (passing, openings))
  | some j =>
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        prepare.coordinator.Examined) examined j
    if e.passes
    then
      let e1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          prepare.coordinator.Examined) examined j
      let passing1 ← alloc.vec.Vec.push passing e1.dealer
      let e2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          prepare.coordinator.Examined) examined j
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 e2.openings
      let e3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          prepare.coordinator.Examined) examined j
      let i ← lift (UScalar.cast .Usize e3.dealer)
      let i1 ← i - 1#usize
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) openings i1
      let openings1 := index_mut_back v
      ok (cont (iter1, passing1, openings1))
    else ok (cont (iter1, passing, openings))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::plan]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.plan_loop0
  (iter : core.ops.range.Range Std.Usize)
  (examined : alloc.vec.Vec prepare.coordinator.Examined)
  (passing : alloc.vec.Vec Std.U8)
  (openings : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, passing1, openings1) =>
      prepare.coordinator.Judging.plan_loop0.body examined iter1 passing1
      openings1)
    (iter, passing, openings)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::plan]: loop body 1:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.plan_loop1.body
  (draws : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (passing : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done passing)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) draws
        j
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 := alloc.vec.Vec.len passing
    let i3 ← i2 - j
    let i4 ← i1 % i3
    let r ← j + i4
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut passing)
    let s1 ← core.slice.Slice.swap s j r
    let passing1 := deref_mut_back s1
    ok (cont (iter1, passing1))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::plan]: loop 1:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.plan_loop1
  (iter : core.ops.range.Range Std.Usize) (passing : alloc.vec.Vec Std.U8)
  (draws : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, passing1) => prepare.coordinator.Judging.plan_loop1.body draws
      iter1 passing1)
    (iter, passing)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::plan]: loop body 2:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.plan_loop2.body
  (i : Std.Usize) (passing : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.U8) (makers : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.U8) × (alloc.vec.Vec Std.U8))
    (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done makers)
  | some i1 =>
    let i2 ← i + 1#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        passing { «end» := i2 }
    let o1 ← nilas.list.place_of s i1
    let b := core.option.Option.is_some o1
    if b
    then let makers1 ← alloc.vec.Vec.push makers i1
         ok (cont (iter1, makers1))
    else ok (cont (iter1, makers))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::plan]: loop 2:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.plan_loop2
  (iter : core.ops.range.Range Std.U8) (i : Std.Usize)
  (passing : alloc.vec.Vec Std.U8) (makers : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, makers1) => prepare.coordinator.Judging.plan_loop2.body i
      passing iter1 makers1)
    (iter, makers)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::plan]: loop body 3:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.plan_loop3.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32) (m : members.Members)
  (b : nilas.list.Basis) (makers : alloc.vec.Vec Std.U8)
  (s : prepare.shape.Shape) (a1 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v5 : alloc.vec.Vec Bool)
  (v6 : alloc.vec.Vec Std.U8) (v7 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (v8 : alloc.vec.Vec prepare.lot.Sorted)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array Std.U32 256#usize) 6#usize))) (alloc.vec.Vec (Array (Array Std.U32
    256#usize) 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some x =>
    let i8 := alloc.vec.Vec.len makers
    let k ← x / i8
    let i9 := alloc.vec.Vec.len makers
    let i10 ← x % i9
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) makers
        i10
    let i12 ← lift (UScalar.cast .Usize i11)
    let i13 ← i12 - 1#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        prepare.lot.Sorted) v8 i13
    let i14 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        s1.keys k
    let body ←
      prepare.coordinator.Counted.body
        {
          dealt :=
            {
              shape := s,
              sid := a1,
              lives := v1,
              keys := v2,
              fronts := v3,
              backs := v4,
              out := v5,
              named := v6
            },
          dealers := v7,
          deal := a2,
          sorted := v8
        }
        {
          setting :=
            {
              n := i,
              f := i1,
              t := i2,
              slots := i3,
              degree := i4,
              groups := i5,
              bits := i6,
              span := i7,
              nonce_second := a,
              inverses := v
            },
          members := m,
          basis := b
        } i11 i14
    let (a3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (Array Std.U32 256#usize) 6#usize)) sums k
    let a4 ← nilas.vector.get_vector body 0#usize nilas.vector.Q_BITS
    let a5 ← prepare.coordinator.reduced a4
    let a6 ← nilas.vector.add_rotated a3 a5 0#u16
    let sums1 := index_mut_back a6
    ok (cont (iter1, sums1))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::plan]: loop 3:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.plan_loop3
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (makers : alloc.vec.Vec Std.U8) (s : prepare.shape.Shape)
  (a1 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v5 : alloc.vec.Vec Bool)
  (v6 : alloc.vec.Vec Std.U8) (v7 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (v8 : alloc.vec.Vec prepare.lot.Sorted)
  (sums : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)) :
  Result (alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  := do
  loop
    (fun (iter1, sums1) => prepare.coordinator.Judging.plan_loop3.body i i1 i2
      i3 i4 i5 i6 i7 a v m b makers s a1 v1 v2 v3 v4 v5 v6 v7 a2 v8 iter1
      sums1)
    (iter, sums)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::plan]: loop body 4:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Judging.plan_loop4.body
  (sums : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (iter : core.ops.range.Range Std.Usize) (request : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done request)
  | some k =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
        Std.U32 256#usize) 6#usize)) sums k
    let s ← lift (Array.to_slice a)
    let request1 ←
      nilas.vector.put_polys request s nilas.suite.K nilas.vector.Q_BITS
    ok (cont (iter1, request1))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::plan]: loop 4:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Judging.plan_loop4
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (request : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, request1) => prepare.coordinator.Judging.plan_loop4.body sums
      iter1 request1)
    (iter, request)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Judging}::plan]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Judging.plan
  (self : prepare.coordinator.Judging) (group : prepare.shape.Group)
  (examined : alloc.vec.Vec prepare.coordinator.Examined)
  (seed : Array Std.U8 64#usize) :
  Result (core.result.Result (prepare.coordinator.Planned × (alloc.vec.Vec
    Std.U8)) prepare.coordinator.Fault)
  := do
  let b ← prepare.coordinator.Checking.on self.counted.dealt group
  if b
  then
    let s := alloc.vec.Vec.deref examined
    let b1 ← prepare.coordinator.Judging.ordered self s
    if b1
    then
      let s1 := alloc.vec.Vec.deref examined
      let v ← prepare.coordinator.Judging.named self s1
      let openings ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
          (alloc.vec.Vec.new Std.U8) group.setting.n
      let i := alloc.vec.Vec.len examined
      let (passing, openings1) ←
        prepare.coordinator.Judging.plan_loop0 { start := 0#usize, «end» := i }
          examined (alloc.vec.Vec.new Std.U8) openings
      let i1 := alloc.vec.Vec.len passing
      if i1 <= group.setting.f
      then ok (core.result.Result.Err prepare.coordinator.Fault.TooFew)
      else
        let s2 ← lift (Array.to_slice seed)
        let i2 := alloc.vec.Vec.len passing
        let draws ← prepare.label.coins s2 i2
        let i3 := alloc.vec.Vec.len passing
        let passing1 ←
          prepare.coordinator.Judging.plan_loop1
            { start := 0#usize, «end» := i3 } passing draws
        let i4 ← lift (UScalar.cast .U8 group.setting.n)
        let i5 ← i4 + 1#u8
        let makers ←
          prepare.coordinator.Judging.plan_loop2 { start := 1#u8, «end» := i5 }
            group.setting.f passing1 (alloc.vec.Vec.new Std.U8)
        let a := Array.repeat 256#usize 0#u32
        let a1 := Array.repeat 6#usize a
        let i6 ← prepare.shape.Shape.keys self.counted.dealt.shape
        let sums ←
          alloc.vec.from_elem (core.clone.CloneArray 6#usize
            (core.clone.CloneArray 256#usize core.clone.CloneU32)) a1 i6
        let i7 := alloc.vec.Vec.len sums
        let i8 := alloc.vec.Vec.len makers
        let i9 ← i7 * i8
        let sums1 ←
          prepare.coordinator.Judging.plan_loop3
            { start := 0#usize, «end» := i9 } group.setting.n group.setting.f
            group.setting.t group.setting.slots group.setting.degree
            group.setting.groups group.setting.bits group.setting.span
            group.setting.nonce_second group.setting.inverses group.members
            group.basis makers self.counted.dealt.shape self.counted.dealt.sid
            self.counted.dealt.lives self.counted.dealt.keys
            self.counted.dealt.fronts self.counted.dealt.backs
            self.counted.dealt.out v self.counted.dealers self.counted.deal
            self.counted.sorted sums
        let i10 := alloc.vec.Vec.len sums1
        let i11 ← prepare.shape.KEY_BODY_LEN
        let i12 ← i11 * i10
        let request := alloc.vec.Vec.with_capacity Std.U8 i12
        let i13 := alloc.vec.Vec.len sums1
        let request1 ←
          prepare.coordinator.Judging.plan_loop4
            { start := 0#usize, «end» := i13 } sums1 request
        let s3 := alloc.vec.Vec.deref makers
        let request2 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request1 s3
        let s4 := alloc.vec.Vec.deref passing1
        let request3 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request2 s4
        let s5 := alloc.vec.Vec.deref request3
        let digest ← prepare.label.plan self.counted.deal s5
        ok (core.result.Result.Ok
          ({
             counted :=
               {
                 self.counted
                   with
                   dealt := { self.counted.dealt with named := v }
               },
             plan := { passing := passing1, makers, sums := sums1 },
             digest,
             openings := openings1
           }, request3))
    else ok (core.result.Result.Err prepare.coordinator.Fault.Request)
  else ok (core.result.Result.Err prepare.coordinator.Fault.Request)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Planned}::lists]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Planned.lists_loop.body
  (v : alloc.vec.Vec Std.U8) (i : Std.U64) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.U8) (a : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v5 : alloc.vec.Vec Bool)
  (v6 : alloc.vec.Vec Std.U8) (v7 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (v8 : alloc.vec.Vec prepare.lot.Sorted)
  (group : prepare.shape.Group) (i6 : Std.U8) (master : Slice Std.U8)
  (spare : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (found : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some x =>
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        spare x
    let a2 ←
      prepare.coordinator.Counted.opening
        {
          dealt :=
            {
              shape :=
                {
                  note := v,
                  first := i,
                  views := i1,
                  span := i2,
                  spare_nonces := i3,
                  spare_keys := i4,
                  attempt := i5
                },
              sid := a,
              lives := v1,
              keys := v2,
              fronts := v3,
              backs := v4,
              out := v5,
              named := v6
            },
          dealers := v7,
          deal := a1,
          sorted := v8
        } group i6 i7 master
    let s ← lift (Array.to_slice a2)
    let found1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 found s
    ok (cont (iter1, found1))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Planned}::lists]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Planned.lists_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (i : Std.U64) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.U8) (a : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v5 : alloc.vec.Vec Bool)
  (v6 : alloc.vec.Vec Std.U8) (v7 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (v8 : alloc.vec.Vec prepare.lot.Sorted)
  (group : prepare.shape.Group) (i6 : Std.U8) (master : Slice Std.U8)
  (spare : alloc.vec.Vec Std.Usize) (found : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, found1) => prepare.coordinator.Planned.lists_loop.body v i i1
      i2 i3 i4 i5 a v1 v2 v3 v4 v5 v6 v7 a1 v8 group i6 master spare iter1
      found1)
    (iter, found)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Planned}::lists]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Planned.lists
  (self : prepare.coordinator.Planned) (group : prepare.shape.Group)
  (i : Std.U8) (master : Slice Std.U8) :
  Result Bool
  := do
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 - 1#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      prepare.lot.Sorted) self.counted.sorted i2
  let i3 := alloc.vec.Vec.len s.spare
  let «from» ← i3 - self.counted.dealt.shape.spare_nonces
  let i4 := alloc.vec.Vec.len s.spare
  let found ←
    prepare.coordinator.Planned.lists_loop { start := «from», «end» := i4 }
      self.counted.dealt.shape.note self.counted.dealt.shape.first
      self.counted.dealt.shape.views self.counted.dealt.shape.span
      self.counted.dealt.shape.spare_nonces self.counted.dealt.shape.spare_keys
      self.counted.dealt.shape.attempt self.counted.dealt.sid
      self.counted.dealt.lives self.counted.dealt.keys
      self.counted.dealt.fronts self.counted.dealt.backs self.counted.dealt.out
      self.counted.dealt.named self.counted.dealers self.counted.deal
      self.counted.sorted group i master s.spare (alloc.vec.Vec.new Std.U8)
  let i5 ← lift (UScalar.cast .Usize i)
  let i6 ← i5 - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.openings i6
  alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 found v

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Planned}::open]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Planned.open_loop0.body
  (values : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (opened : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done opened)
  | some x =>
    let s := alloc.vec.Vec.deref values
    let i ← prepare.shape.SEED * x
    let a ← range_keys.wire.seed_bytes s i
    let s1 ← lift (Array.to_slice a)
    let opened1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 opened s1
    ok (cont (iter1, opened1))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Planned}::open]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Planned.open_loop0
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32)
  (opened : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, opened1) => prepare.coordinator.Planned.open_loop0.body values
      iter1 opened1)
    (iter, opened)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Planned}::open]: loop body 1:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Planned.open_loop1.body
  (v : alloc.vec.Vec Std.U8) (a : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec prepare.lot.Sorted) (v2 : alloc.vec.Vec Std.U8)
  (v3 : alloc.vec.Vec Std.U8)
  (v4 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (a1 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a2 : Array Std.I32 6#usize) (v6 : alloc.vec.Vec Std.U32)
  (m : members.Members) (b : nilas.list.Basis) (cut : Std.Usize)
  (values : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (c : prepare.coordinator.Checking)
  (digests : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (masters : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    prepare.coordinator.Checking × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (prepare.coordinator.Checking ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, digests, masters))
  | some j =>
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v2 j
    let s := alloc.vec.Vec.deref values
    let i9 ← cut + j
    let i10 ← prepare.shape.SEED * i9
    let master ← range_keys.wire.seed_bytes s i10
    let s1 ←
      prepare.coordinator.Counted.digests
        { dealt := c, dealers := v, deal := a, sorted := v1 } i8
    let v7 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let i11 ← lift (UScalar.cast .Usize i8)
    let i12 ← i11 - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) digests i12
    let s2 ← lift (Array.to_slice master)
    let b1 ←
      prepare.coordinator.Planned.lists
        {
          counted := { dealt := c, dealers := v, deal := a, sorted := v1 },
          plan := { passing := v2, makers := v3, sums := v4 },
          digest := a1,
          openings := v5
        }
        {
          setting :=
            {
              n := i,
              f := i1,
              t := i2,
              slots := i3,
              degree := i4,
              groups := i5,
              bits := i6,
              span := i7,
              nonce_second := a2,
              inverses := v6
            },
          members := m,
          basis := b
        } i8 s2
    if b1
    then
      let s3 ← lift (Array.to_slice master)
      let v8 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
      let i13 ← lift (UScalar.cast .Usize i8)
      let i14 ← i13 - 1#usize
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) masters i14
      let masters1 := index_mut_back1 v8
      let digests1 := index_mut_back v7
      ok (cont (iter1, c, digests1, masters1))
    else
      let v8 ← prepare.coordinator.name c.named i8
      let digests1 := index_mut_back v7
      ok (cont (iter1, { c with named := v8 }, digests1, masters))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Planned}::open]: loop 1:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Planned.open_loop1
  (iter : core.ops.range.Range Std.Usize) (c : prepare.coordinator.Checking)
  (v : alloc.vec.Vec Std.U8) (a : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec prepare.lot.Sorted) (v2 : alloc.vec.Vec Std.U8)
  (v3 : alloc.vec.Vec Std.U8)
  (v4 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (a1 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a2 : Array Std.I32 6#usize) (v6 : alloc.vec.Vec Std.U32)
  (m : members.Members) (b : nilas.list.Basis) (cut : Std.Usize)
  (values : alloc.vec.Vec Std.U32)
  (digests : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (masters : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (prepare.coordinator.Checking × (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, c1, digests1, masters1) =>
      prepare.coordinator.Planned.open_loop1.body v a v1 v2 v3 v4 a1 v5 i i1 i2
      i3 i4 i5 i6 i7 a2 v6 m b cut values iter1 c1 digests1 masters1)
    (iter, c, digests, masters)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Planned}::open]: loop body 2:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Planned.open_loop2.body
  (liars : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (c : prepare.coordinator.Checking) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    prepare.coordinator.Checking) prepare.coordinator.Checking)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) liars
        j
    let v ← prepare.coordinator.name c.named i
    ok (cont (iter1, { c with named := v }))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Planned}::open]: loop 2:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Planned.open_loop2
  (iter : core.ops.range.Range Std.Usize) (c : prepare.coordinator.Checking)
  (liars : alloc.vec.Vec Std.U8) :
  Result prepare.coordinator.Checking
  := do
  loop
    (fun (iter1, c1) => prepare.coordinator.Planned.open_loop2.body liars iter1
      c1)
    (iter, c)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Planned}::open]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Planned.open
  (self : prepare.coordinator.Planned) (group : prepare.shape.Group)
  (replies : Slice (alloc.vec.Vec Std.U8)) (seed : Array Std.U8 64#usize) :
  Result (core.result.Result prepare.coordinator.Tabling
    (prepare.coordinator.Fault × (alloc.vec.Vec Std.U8)))
  := do
  let b ← prepare.coordinator.Checking.on self.counted.dealt group
  if b
  then
    let i := alloc.vec.Vec.len self.plan.sums
    let i1 := alloc.vec.Vec.len self.plan.makers
    let cut ← i * i1
    let i2 := alloc.vec.Vec.len self.plan.passing
    let i3 ← cut + i2
    let len ← prepare.shape.SEED * i3
    let (senders, rows, _) ← prepare.coordinator.vectors group replies len len
    let s := alloc.vec.Vec.deref senders
    let s1 := alloc.vec.Vec.deref rows
    let s2 ← lift (Array.to_slice seed)
    let i4 ← 2#usize * len
    let v ← prepare.label.coins s2 i4
    let s3 := alloc.vec.Vec.deref v
    let found ← range_keys.decode.robust s s1 group.setting.f s3
    let r ←
      core.option.Option.ok_or found (prepare.coordinator.Fault.TooFew,
        alloc.vec.Vec.new Std.U8)
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (values, liars) := val
      let i5 ← prepare.shape.SEED_LEN
      let i6 ← i5 * cut
      let opened := alloc.vec.Vec.with_capacity Std.U8 i6
      let opened1 ←
        prepare.coordinator.Planned.open_loop0
          { start := 0#usize, «end» := cut } values opened
      let digests ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
          (alloc.vec.Vec.new Std.U8) group.setting.n
      let masters ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
          (alloc.vec.Vec.new Std.U8) group.setting.n
      let i7 := alloc.vec.Vec.len self.plan.passing
      let (c, digests1, masters1) ←
        prepare.coordinator.Planned.open_loop1
          { start := 0#usize, «end» := i7 } self.counted.dealt
          self.counted.dealers self.counted.deal self.counted.sorted
          self.plan.passing self.plan.makers self.plan.sums self.digest
          self.openings group.setting.n group.setting.f group.setting.t
          group.setting.slots group.setting.degree group.setting.groups
          group.setting.bits group.setting.span group.setting.nonce_second
          group.setting.inverses group.members group.basis cut values digests
          masters
      let i8 := alloc.vec.Vec.len liars
      let c1 ←
        prepare.coordinator.Planned.open_loop2
          { start := 0#usize, «end» := i8 } c liars
      let s4 := alloc.vec.Vec.deref self.counted.sorted
      let s5 := alloc.vec.Vec.deref digests1
      let s6 := alloc.vec.Vec.deref opened1
      let r1 ← prepare.party.Plan.keys self.plan group c1.sid s4 s5 s6
      match r1 with
      | core.result.Result.Ok keys =>
        let s7 ← steer.Steer.new group.basis.a
        ok (core.result.Result.Ok
          {
            planned :=
              { self with counted := { self.counted with dealt := c1 } },
            keys,
            opened := opened1,
            masters := masters1,
            steer := s7
          })
      | core.result.Result.Err dealer1 =>
        ok (core.result.Result.Err (prepare.coordinator.Fault.BadLot dealer1,
          c1.named))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        prepare.coordinator.Tabling (core.convert.FromSame
        (prepare.coordinator.Fault × (alloc.vec.Vec Std.U8))) residual
  else
    ok (core.result.Result.Err (prepare.coordinator.Fault.Request,
      alloc.vec.Vec.new Std.U8))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Tabling}::nonces]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Tabling.nonces
  (self : prepare.coordinator.Tabling) (group : prepare.shape.Group) :
  Result Std.Usize
  := do
  let i := alloc.vec.Vec.len self.planned.plan.passing
  prepare.shape.Shape.nonces self.planned.counted.dealt.shape group i

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Tabling}::named]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Tabling.named
  (self : prepare.coordinator.Tabling) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.planned.counted.dealt.named)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Tabling}::entry]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Tabling.entry_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (bits : Std.U32) (i6 : Std.Usize) (a : Array Std.I32 6#usize)
  (v1 : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (v2 : Std.Usize) (c : prepare.coordinator.Checking)
  (v3 : alloc.vec.Vec Std.U8) (a1 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec prepare.lot.Sorted) (p : prepare.party.Plan)
  (spins : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 256#usize) 6#usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize) × Bool) ((Array (Array Std.U32 256#usize) 6#usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, good))
  | some j =>
    let s := alloc.vec.Vec.deref v4
    let s1 := alloc.vec.Vec.deref p.passing
    let (i7, a2) ←
      prepare.lot.place
        {
          setting :=
            {
              n := i,
              f := i1,
              t := i2,
              slots := i3,
              degree := i4,
              groups := i5,
              bits,
              span := i6,
              nonce_second := a,
              inverses := v1
            },
          members := m,
          basis := b
        } s s1 v2 j
    let i8 ← lift (UScalar.cast .Usize i7)
    let i9 ← i8 - 1#usize
    let master ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v i9
    let s2 := alloc.vec.Vec.deref master
    let a3 ←
      prepare.coordinator.Counted.opening
        { dealt := c, dealers := v3, deal := a1, sorted := v4 }
        {
          setting :=
            {
              n := i,
              f := i1,
              t := i2,
              slots := i3,
              degree := i4,
              groups := i5,
              bits,
              span := i6,
              nonce_second := a,
              inverses := v1
            },
          members := m,
          basis := b
        } i7 a2 s2
    let s3 ← lift (Array.to_slice a3)
    let pad ← prepare.label.cover c.sid i7 a2 s3 bits
    let s4 ←
      prepare.coordinator.Counted.body
        { dealt := c, dealers := v3, deal := a1, sorted := v4 }
        {
          setting :=
            {
              n := i,
              f := i1,
              t := i2,
              slots := i3,
              degree := i4,
              groups := i5,
              bits,
              span := i6,
              nonce_second := a,
              inverses := v1
            },
          members := m,
          basis := b
        } i7 a2
    let image ← nilas.vector.get_vector s4 0#usize bits
    let image1 ← nilas.vector.add_rotated_bits image pad prepare.lot.MINUS bits
    let i10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) spins
        j
    let sum1 ← nilas.vector.add_rotated_bits sum image1 i10 bits
    if good
    then
      let b1 ← alloc.vec.Vec.is_empty Global master
      ok (cont (iter1, sum1, ¬ b1))
    else ok (cont (iter1, sum1, false))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Tabling}::entry]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Tabling.entry_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (bits : Std.U32) (i6 : Std.Usize) (a : Array Std.I32 6#usize)
  (v1 : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (v2 : Std.Usize) (c : prepare.coordinator.Checking)
  (v3 : alloc.vec.Vec Std.U8) (a1 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec prepare.lot.Sorted) (p : prepare.party.Plan)
  (spins : alloc.vec.Vec Std.U16)
  (sum : Array (Array Std.U32 256#usize) 6#usize) (good : Bool) :
  Result ((Array (Array Std.U32 256#usize) 6#usize) × Bool)
  := do
  loop
    (fun (iter1, sum1, good1) => prepare.coordinator.Tabling.entry_loop.body v
      i i1 i2 i3 i4 i5 bits i6 a v1 m b v2 c v3 a1 v4 p spins iter1 sum1 good1)
    (iter, sum, good)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Tabling}::entry]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Tabling.entry
  (self : prepare.coordinator.Tabling) (group : prepare.shape.Group)
  (v : Std.Usize) (shifts : Std.U16) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b ← prepare.coordinator.Checking.on self.planned.counted.dealt group
  if b
  then
    let i ← prepare.coordinator.Tabling.nonces self group
    if v >= i
    then ok (alloc.vec.Vec.new Std.U8)
    else
      if shifts > 16#u16
      then ok (alloc.vec.Vec.new Std.U8)
      else
        let i1 ← group.setting.f + 1#usize
        let spins ← prepare.label.spins self.planned.digest v i1
        let a := Array.repeat 256#usize 0#u32
        let sum := Array.repeat 6#usize a
        let i2 := alloc.vec.Vec.len spins
        let (sum1, good) ←
          prepare.coordinator.Tabling.entry_loop
            { start := 0#usize, «end» := i2 } self.masters group.setting.n
            group.setting.f group.setting.t group.setting.slots
            group.setting.degree group.setting.groups group.setting.bits
            group.setting.span group.setting.nonce_second
            group.setting.inverses group.members group.basis v
            self.planned.counted.dealt self.planned.counted.dealers
            self.planned.counted.deal self.planned.counted.sorted
            self.planned.plan spins sum true
        if good
        then
          let i3 ← lift (UScalar.cast .U32 v)
          let a1 ← nilas.vector.dec_vector sum1 group.setting.bits
          let e ← steer.Steer.entry self.steer i3 a1 shifts
          table.Entry.put e (alloc.vec.Vec.new Std.U8)
        else ok (alloc.vec.Vec.new Std.U8)
  else ok (alloc.vec.Vec.new Std.U8)

/-- [freshet::prepare::coordinator::skip]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.skip_loop.body
  (entries : Slice (alloc.vec.Vec Std.U8)) («end» : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if «at» < «end»
  then
    let i := Slice.len entries
    if «at» < i
    then
      let v ← Slice.index_usize entries «at»
      let b ← alloc.vec.Vec.is_empty Global v
      if b
      then let at1 ← «at» + 1#usize
           ok (cont at1)
      else ok (done «at»)
    else ok (done «at»)
  else ok (done «at»)

/-- [freshet::prepare::coordinator::skip]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.skip_loop
  (entries : Slice (alloc.vec.Vec Std.U8)) («end» : Std.Usize)
  («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => prepare.coordinator.skip_loop.body entries «end» at1)
    «at»

/-- [freshet::prepare::coordinator::skip]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[reducible]
def _root_.freshet.prepare.coordinator.skip
  (entries : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  («end» : Std.Usize) :
  Result Std.Usize
  := do
  prepare.coordinator.skip_loop entries «end» «at»

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Tabling}::close]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Tabling.close_loop0.body
  (i : Std.Usize) (entries : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U8)
  (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.Usize) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some v =>
    let i1 ← v / i
    let i2 ← i1 + 1#usize
    let «end» ← i2 * i
    let i3 ← v % i
    let v1 ← if i3 = 0#usize
             then ok v
             else ok next
    let next1 ← prepare.coordinator.skip entries v1 «end»
    if next1 < «end»
    then
      let i4 := Slice.len entries
      if next1 < i4
      then
        let v2 ← Slice.index_usize entries next1
        let s := alloc.vec.Vec.deref v2
        let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s
        let next2 ← next1 + 1#usize
        ok (cont (iter1, all1, next2))
      else let all1 ← table.Entry.put_none all
           ok (cont (iter1, all1, next1))
    else let all1 ← table.Entry.put_none all
         ok (cont (iter1, all1, next1))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Tabling}::close]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Tabling.close_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (entries : Slice (alloc.vec.Vec Std.U8)) (all : alloc.vec.Vec Std.U8)
  (next : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, all1, next1) => prepare.coordinator.Tabling.close_loop0.body i
      entries iter1 all1 next1)
    (iter, all, next)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Tabling}::close]: loop body 1:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.Tabling.close_loop1.body
  (v : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (base : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done base)
  | some b =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v b
    let i1 ← lift (UScalar.cast .U32 i)
    let base1 ← alloc.vec.Vec.push base i1
    ok (cont (iter1, base1))

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Tabling}::close]: loop 1:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.Tabling.close_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (base : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, base1) => prepare.coordinator.Tabling.close_loop1.body v iter1
      base1)
    (iter, base)

/-- [freshet::prepare::coordinator::{freshet::prepare::coordinator::Tabling}::close]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.Tabling.close
  (self : prepare.coordinator.Tabling) (group : prepare.shape.Group)
  (entries : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (table.Table × (alloc.vec.Vec Std.U8))
    prepare.coordinator.Fault)
  := do
  let b ← prepare.coordinator.Checking.on self.planned.counted.dealt group
  if b
  then
    let all ←
      prepare.coordinator.Tabling.close_loop0
        { start := 0#usize, «end» := self.planned.counted.dealt.shape.views }
        self.planned.counted.dealt.shape.span entries (alloc.vec.Vec.new
        Std.U8) 0#usize
    let base ←
      prepare.coordinator.Tabling.close_loop1
        { start := 0#usize, «end» := group.setting.t }
        self.planned.counted.dealers (alloc.vec.Vec.new Std.U32)
    let request ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.opened
    let s := alloc.vec.Vec.deref all
    let request1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request s
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.keys
    let s1 := alloc.vec.Vec.deref base
    let s2 := alloc.vec.Vec.deref all
    let r ←
      prepare.party.table group self.planned.counted.dealt.shape
        self.planned.digest v s1 s2
    match r with
    | core.result.Result.Ok table1 =>
      ok (core.result.Result.Ok (table1, request1))
    | core.result.Result.Err _ =>
      ok (core.result.Result.Err prepare.coordinator.Fault.Request)
  else ok (core.result.Result.Err prepare.coordinator.Fault.Request)

/-- [freshet::prepare::coordinator::card]: loop body 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.coordinator.card_loop.body
  (m : members.Members) (vouches : Slice (alloc.vec.Vec Std.U8))
  (count : Std.Usize) (body : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (who : alloc.vec.Vec Std.Usize)
  (signatures : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (who, signatures))
  | some l =>
    let i := alloc.vec.Vec.len who
    if i < count
    then
      let i1 := Slice.len vouches
      if l <= i1
      then
        let s := alloc.vec.Vec.deref body
        let i2 ← l - 1#usize
        let v ← Slice.index_usize vouches i2
        let s1 := alloc.vec.Vec.deref v
        let b ← members.Members.verify m l s s1
        if b
        then
          let who1 ← alloc.vec.Vec.push who l
          let i3 ← l - 1#usize
          let v1 ← Slice.index_usize vouches i3
          let s2 := alloc.vec.Vec.deref v1
          let signatures1 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 signatures s2
          ok (cont (iter1, who1, signatures1))
        else ok (cont (iter1, who, signatures))
      else ok (cont (iter1, who, signatures))
    else ok (cont (iter1, who, signatures))

/-- [freshet::prepare::coordinator::card]: loop 0:
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[rust_loop]
def _root_.freshet.prepare.coordinator.card_loop
  (iter : core.ops.range.Range Std.Usize) (m : members.Members)
  (vouches : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (body : alloc.vec.Vec Std.U8) (who : alloc.vec.Vec Std.Usize)
  (signatures : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, who1, signatures1) => prepare.coordinator.card_loop.body m
      vouches count body iter1 who1 signatures1)
    (iter, who, signatures)

/-- [freshet::prepare::coordinator::card]:
    Source: 'freshet/src/prepare/coordinator.rs' -/
def _root_.freshet.prepare.coordinator.card
  (group : prepare.shape.Group) (table1 : table.Table)
  (vouches : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) prepare.coordinator.Fault)
  := do
  let body ← card.statement group.members table1.tab table1.terms
  let i ← group.setting.n + 1#usize
  let (who, signatures) ←
    prepare.coordinator.card_loop { start := 1#usize, «end» := i }
      group.members vouches count body (alloc.vec.Vec.new Std.Usize)
      (alloc.vec.Vec.new Std.U8)
  let i1 := alloc.vec.Vec.len who
  if i1 < count
  then ok (core.result.Result.Err prepare.coordinator.Fault.TooFew)
  else
    let out ← card.front table1.tab table1.terms
    let s := alloc.vec.Vec.deref who
    let v ← members.head group.setting s
    let s1 := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    let s2 := alloc.vec.Vec.deref signatures
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
    ok (core.result.Result.Ok out2)

end freshet
