-- Written by code/translate.sh from the crate nunatak. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nunatak.Types
import Rust.Nunatak.Ext
import Rust.Nunatak.Funs.Adder
import Rust.Nunatak.Funs.Field
import Rust.Nunatak.Funs.Lib
import Rust.Nunatak.Funs.Params
import Rust.Nunatak.Funs.Pieces
import Rust.Nunatak.Funs.Proof
import Rust.Nunatak.Funs.Tags
import Rust.Nunatak.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak

variable [X : Ext]

/-- [nunatak::engine::MOST]
    Source: 'nunatak/src/engine.rs' -/
@[global_simps, irreducible] def _root_.nunatak.engine.MOST : Std.Usize := 64#usize

/-- [nunatak::engine::NONCE_WORDS]
    Source: 'nunatak/src/engine.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.engine.NONCE_WORDS : Result Std.Usize := params.NONCE_LEN / 64#usize

/-- [nunatak::engine::COMMIT_WORDS]
    Source: 'nunatak/src/engine.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.engine.COMMIT_WORDS : Result Std.Usize := params.COMMIT_LEN / 64#usize

/-- [nunatak::engine::FIELD]
    Source: 'nunatak/src/engine.rs' -/
@[global_simps, irreducible] def _root_.nunatak.engine.FIELD : Std.Usize := 32#usize

/-- [nunatak::engine::ATTEMPT_TAGS]
    Source: 'nunatak/src/engine.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.engine.ATTEMPT_TAGS : Result Std.Usize := do
  let i ← tags.TAG_BYTES
  let i1 ← 2#usize * i
  tags.FIELD_BYTES + i1

/-- [nunatak::engine::{impl core::clone::Clone for nunatak::engine::OldNonce}::clone]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.OldNonce.Insts.CoreCloneClone.clone
  (self : engine.OldNonce) : Result engine.OldNonce := do
  ok self

/-- Trait implementation: [nunatak::engine::{impl core::clone::Clone for nunatak::engine::OldNonce}]
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.OldNonce.Insts.CoreCloneClone : core.clone.Clone engine.OldNonce
  := {
  clone := engine.OldNonce.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak::engine::{impl core::marker::Copy for nunatak::engine::OldNonce}]
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.OldNonce.Insts.CoreMarkerCopy : core.marker.Copy engine.OldNonce
  := {
  cloneInst := engine.OldNonce.Insts.CoreCloneClone
}

/-- [nunatak::engine::{impl core::fmt::Debug for nunatak::engine::OldNonce}::fmt]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.OldNonce.Insts.CoreFmtDebug.fmt
  (self : engine.OldNonce) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn :=
    Dyn.mk _ (Array.Insts.CoreFmtDebug 64#usize core.fmt.DebugU8) self.sid
  let dyn1 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugU32) self.number
  core.fmt.Formatter.debug_struct_field2_finish f (Rust.toStr "OldNonce") (Rust.toStr
    "sid") dyn (Rust.toStr "number") dyn1

/-- Trait implementation: [nunatak::engine::{impl core::fmt::Debug for nunatak::engine::OldNonce}]
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.OldNonce.Insts.CoreFmtDebug : core.fmt.Debug engine.OldNonce := {
  fmt := engine.OldNonce.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [nunatak::engine::{impl core::marker::StructuralPartialEq for nunatak::engine::OldNonce}]
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.OldNonce.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq engine.OldNonce := {
}

/-- [nunatak::engine::{impl core::cmp::PartialEq<nunatak::engine::OldNonce> for nunatak::engine::OldNonce}::eq]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.OldNonce.Insts.CoreCmpPartialEqOldNonce.eq
  (self : engine.OldNonce) (other : engine.OldNonce) : Result Bool := do
  if self.number = other.number
  then
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.sid
      other.sid
  else ok false

/-- Trait implementation: [nunatak::engine::{impl core::cmp::PartialEq<nunatak::engine::OldNonce> for nunatak::engine::OldNonce}]
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
impl_def engine.OldNonce.Insts.CoreCmpPartialEqOldNonce : core.cmp.PartialEq
  engine.OldNonce engine.OldNonce := {
  eq := engine.OldNonce.Insts.CoreCmpPartialEqOldNonce.eq
  ne := core.cmp.PartialEq.ne.trait_default
    engine.OldNonce.Insts.CoreCmpPartialEqOldNonce
}

/-- [nunatak::engine::{impl core::cmp::Eq for nunatak::engine::OldNonce}::assert_fields_are_eq]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.OldNonce.Insts.CoreCmpEq.assert_fields_are_eq
  (self : engine.OldNonce) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak::engine::{impl core::cmp::Eq for nunatak::engine::OldNonce}]
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.OldNonce.Insts.CoreCmpEq : core.cmp.Eq engine.OldNonce := {
  partialEqInst := engine.OldNonce.Insts.CoreCmpPartialEqOldNonce
  assert_fields_are_eq := engine.OldNonce.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak::engine::{impl core::clone::Clone for nunatak::engine::Plan}::clone]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Plan.Insts.CoreCloneClone.clone
  (self : engine.Plan) : Result engine.Plan := do
  let r ← Roles.Insts.CoreCloneClone.clone self.roles
  let i ← lift (core.clone.impls.CloneUsize.clone self.fresh)
  let v ←
    alloc.vec.CloneVec.clone engine.OldNonce.Insts.CoreCloneClone self.old
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.attempts
  ok { roles := r, fresh := i, old := v, attempts := v1 }

/-- Trait implementation: [nunatak::engine::{impl core::clone::Clone for nunatak::engine::Plan}]
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.Plan.Insts.CoreCloneClone : core.clone.Clone engine.Plan := {
  clone := engine.Plan.Insts.CoreCloneClone.clone
}

/-- [nunatak::engine::{impl core::fmt::Debug for nunatak::engine::Plan}::fmt]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Plan.Insts.CoreFmtDebug.fmt
  (self : engine.Plan) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ Roles.Insts.CoreFmtDebug self.roles
  let dyn1 := Dyn.mk _ core.fmt.DebugUsize self.fresh
  let dyn2 :=
    Dyn.mk _ (core.fmt.DebugVec engine.OldNonce.Insts.CoreFmtDebug) self.old
  let dyn3 :=
    Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec core.fmt.DebugUsize))
      self.attempts
  core.fmt.Formatter.debug_struct_field4_finish f (Rust.toStr "Plan") (Rust.toStr
    "roles") dyn (Rust.toStr "fresh") dyn1 (Rust.toStr "old") dyn2 (Rust.toStr "attempts")
    dyn3

/-- Trait implementation: [nunatak::engine::{impl core::fmt::Debug for nunatak::engine::Plan}]
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.Plan.Insts.CoreFmtDebug : core.fmt.Debug engine.Plan := {
  fmt := engine.Plan.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [nunatak::engine::{impl core::marker::StructuralPartialEq for nunatak::engine::Plan}]
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.Plan.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq engine.Plan := {
}

/-- [nunatak::engine::{impl core::cmp::PartialEq<nunatak::engine::Plan> for nunatak::engine::Plan}::eq]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Plan.Insts.CoreCmpPartialEqPlan.eq
  (self : engine.Plan) (other : engine.Plan) : Result Bool := do
  let b ← Roles.Insts.CoreCmpPartialEqRoles.eq self.roles other.roles
  if b
  then
    if self.fresh = other.fresh
    then
      let b1 ←
        alloc.vec.partial_eq.PartialEqVec.eq
          engine.OldNonce.Insts.CoreCmpPartialEqOldNonce self.old other.old
      if b1
      then
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize
          self.attempts other.attempts
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [nunatak::engine::{impl core::cmp::PartialEq<nunatak::engine::Plan> for nunatak::engine::Plan}]
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
impl_def engine.Plan.Insts.CoreCmpPartialEqPlan : core.cmp.PartialEq
  engine.Plan engine.Plan := {
  eq := engine.Plan.Insts.CoreCmpPartialEqPlan.eq
  ne := core.cmp.PartialEq.ne.trait_default
    engine.Plan.Insts.CoreCmpPartialEqPlan
}

/-- [nunatak::engine::{impl core::cmp::Eq for nunatak::engine::Plan}::assert_fields_are_eq]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Plan.Insts.CoreCmpEq.assert_fields_are_eq
  (self : engine.Plan) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak::engine::{impl core::cmp::Eq for nunatak::engine::Plan}]
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.Plan.Insts.CoreCmpEq : core.cmp.Eq engine.Plan := {
  partialEqInst := engine.Plan.Insts.CoreCmpPartialEqPlan
  assert_fields_are_eq := engine.Plan.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak::engine::{nunatak::engine::Plan}::encode]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Plan.encode_loop0.body
  (v : alloc.vec.Vec engine.OldNonce) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let on ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.OldNonce) v i
    let s ← lift (Array.to_slice on.sid)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let on1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.OldNonce) v i
    let a ← lift (core.num.U32.to_le_bytes on1.number)
    let s1 ← lift (Array.to_slice a)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    ok (cont (iter1, out2))

/-- [nunatak::engine::{nunatak::engine::Plan}::encode]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Plan.encode_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec engine.OldNonce)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => engine.Plan.encode_loop0.body v iter1 out1)
    (iter, out)

/-- [nunatak::engine::{nunatak::engine::Plan}::encode]: loop body 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Plan.encode_loop1.body
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i2 ← lift (UScalar.cast .U8 i1)
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [nunatak::engine::{nunatak::engine::Plan}::encode]: loop 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Plan.encode_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => engine.Plan.encode_loop1.body v iter1 out1)
    (iter, out)

/-- [nunatak::engine::{nunatak::engine::Plan}::encode]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Plan.encode
  (self : engine.Plan) : Result (alloc.vec.Vec Std.U8) := do
  let i ← Roles.byte self.roles
  let i1 ← lift (UScalar.cast .U8 self.fresh)
  let i2 := alloc.vec.Vec.len self.old
  let i3 ← lift (UScalar.cast .U8 i2)
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ i, i1, i3 ] : Array Std.U8
      3#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i4 := alloc.vec.Vec.len self.old
  let out ←
    engine.Plan.encode_loop0 { start := 0#usize, «end» := i4 } self.old ret
  let i5 := alloc.vec.Vec.len self.attempts
  let i6 ← lift (UScalar.cast .U8 i5)
  let out1 ← alloc.vec.Vec.push out i6
  let i7 := alloc.vec.Vec.len self.attempts
  engine.Plan.encode_loop1 { start := 0#usize, «end» := i7 } self.attempts out1

/-- [nunatak::engine::nonce_places]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.nonce_places_loop.body
  (bytes : Slice Std.U8) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some i =>
    let i1 ← first + i
    let i2 ← Slice.index_usize bytes i1
    let i3 ← lift (UScalar.cast .Usize i2)
    let places1 ← alloc.vec.Vec.push places i3
    ok (cont (iter1, places1))

/-- [nunatak::engine::nonce_places]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.nonce_places_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (first : Std.Usize) (places : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, places1) => engine.nonce_places_loop.body bytes first iter1
      places1)
    (iter, places)

/-- [nunatak::engine::nonce_places]:
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.nonce_places
  (bytes : Slice Std.U8) (first : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  engine.nonce_places_loop { start := 0#usize, «end» := count } bytes first
    (alloc.vec.Vec.new Std.Usize)

/-- [nunatak::engine::old_nonce]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.old_nonce
  (bytes : Slice Std.U8) («at» : Std.Usize) : Result engine.OldNonce := do
  let sid := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut sid)
  let i ← «at» + 64#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let n ← «at» + 64#usize
  let sid1 := to_slice_mut_back s2
  let i1 ← Slice.index_usize bytes n
  let i2 ← n + 1#usize
  let i3 ← Slice.index_usize bytes i2
  let i4 ← n + 2#usize
  let i5 ← Slice.index_usize bytes i4
  let i6 ← n + 3#usize
  let i7 ← Slice.index_usize bytes i6
  let i8 ←
    lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i1, i3, i5, i7 ]))
  ok { sid := sid1, number := i8 }

/-- [nunatak::engine::old_nonces]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.old_nonces_loop.body
  (bytes : Slice Std.U8) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (old : alloc.vec.Vec engine.OldNonce)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.OldNonce)) (alloc.vec.Vec engine.OldNonce))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done old)
  | some i =>
    let i1 ← 68#usize * i
    let i2 ← first + i1
    let on ← engine.old_nonce bytes i2
    let old1 ← alloc.vec.Vec.push old on
    ok (cont (iter1, old1))

/-- [nunatak::engine::old_nonces]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.old_nonces_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (first : Std.Usize) (old : alloc.vec.Vec engine.OldNonce) :
  Result (alloc.vec.Vec engine.OldNonce)
  := do
  loop
    (fun (iter1, old1) => engine.old_nonces_loop.body bytes first iter1 old1)
    (iter, old)

/-- [nunatak::engine::old_nonces]:
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.old_nonces
  (bytes : Slice Std.U8) (first : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec engine.OldNonce)
  := do
  engine.old_nonces_loop { start := 0#usize, «end» := count } bytes first
    (alloc.vec.Vec.new engine.OldNonce)

/-- [nunatak::engine::equal]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.equal_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (diff : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done diff)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let diff1 ← lift (diff ||| i3)
    ok (cont (iter1, diff1))

/-- [nunatak::engine::equal]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.equal_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (diff : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, diff1) => engine.equal_loop.body a b iter1 diff1)
    (iter, diff)

/-- [nunatak::engine::equal]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.equal (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let i1 := Slice.len b
  if i != i1
  then ok false
  else
    let i2 := Slice.len a
    let diff ← engine.equal_loop { start := 0#usize, «end» := i2 } a b 0#u8
    ok (diff = 0#u8)

/-- [nunatak::engine::{nunatak::engine::Plan}::valid]: loop body 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Plan.valid_loop0_loop0.body
  (v : alloc.vec.Vec engine.OldNonce) (o : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (numbers_ok : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done numbers_ok)
  | some p =>
    let on ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.OldNonce) v p
    let on1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.OldNonce) v o
    let b : Bool ←
      if on.number = on1.number
      then
        do
        let on2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            engine.OldNonce) v p
        let s ← lift (Array.to_slice on2.sid)
        let on3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            engine.OldNonce) v o
        let s1 ← lift (Array.to_slice on3.sid)
        engine.equal s s1
      else ok false
    ok (cont (iter1, numbers_ok && (¬ b)))

/-- [nunatak::engine::{nunatak::engine::Plan}::valid]: loop 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Plan.valid_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec engine.OldNonce)
  (numbers_ok : Bool) (o : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, numbers_ok1) => engine.Plan.valid_loop0_loop0.body v o iter1
      numbers_ok1)
    (iter, numbers_ok)

/-- [nunatak::engine::{nunatak::engine::Plan}::valid]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Plan.valid_loop0.body
  (v : alloc.vec.Vec engine.OldNonce) (iter : core.ops.range.Range Std.Usize)
  (numbers_ok : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done numbers_ok)
  | some o1 =>
    let on ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.OldNonce) v o1
    let i ← lift (UScalar.cast .Usize on.number)
    let numbers_ok1 ←
      engine.Plan.valid_loop0_loop0 { start := 0#usize, «end» := o1 } v
        (numbers_ok && (i < engine.MOST)) o1
    ok (cont (iter1, numbers_ok1))

/-- [nunatak::engine::{nunatak::engine::Plan}::valid]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Plan.valid_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec engine.OldNonce)
  (numbers_ok : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, numbers_ok1) => engine.Plan.valid_loop0.body v iter1
      numbers_ok1)
    (iter, numbers_ok)

/-- [nunatak::engine::{nunatak::engine::Plan}::valid]: loop body 2:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Plan.valid_loop1.body
  (v : alloc.vec.Vec Std.Usize) (nonces : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (used : alloc.vec.Vec Bool)
  (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × Bool) ((alloc.vec.Vec Bool) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (used, all))
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v a
    if i < nonces
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          a
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          used i1
      let used1 := index_mut_back true
      ok (cont (iter1, used1, all))
    else ok (cont (iter1, used, false))

/-- [nunatak::engine::{nunatak::engine::Plan}::valid]: loop 2:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Plan.valid_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (nonces : Std.Usize) (used : alloc.vec.Vec Bool) (all : Bool) :
  Result ((alloc.vec.Vec Bool) × Bool)
  := do
  loop
    (fun (iter1, used1, all1) => engine.Plan.valid_loop1.body v nonces iter1
      used1 all1)
    (iter, used, all)

/-- [nunatak::engine::{nunatak::engine::Plan}::valid]: loop body 3:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Plan.valid_loop2.body
  (used : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) used i
    ok (cont (iter1, all && b))

/-- [nunatak::engine::{nunatak::engine::Plan}::valid]: loop 3:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Plan.valid_loop2
  (iter : core.ops.range.Range Std.Usize) (used : alloc.vec.Vec Bool)
  (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => engine.Plan.valid_loop2.body used iter1 all1)
    (iter, all)

/-- [nunatak::engine::{nunatak::engine::Plan}::valid]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Plan.valid (self : engine.Plan) : Result Bool := do
  let b ← Roles.valid self.roles
  if b
  then
    if self.fresh > engine.MOST
    then ok false
    else
      let i := alloc.vec.Vec.len self.old
      if i > engine.MOST
      then ok false
      else
        let b1 ← alloc.vec.Vec.is_empty Global self.attempts
        if b1
        then ok false
        else
          let i1 := alloc.vec.Vec.len self.attempts
          if i1 > engine.MOST
          then ok false
          else
            let i2 := alloc.vec.Vec.len self.old
            let nonces ← self.fresh + i2
            let i3 := alloc.vec.Vec.len self.old
            let numbers_ok ←
              engine.Plan.valid_loop0 { start := 0#usize, «end» := i3 }
                self.old true
            if numbers_ok
            then
              let used ← alloc.vec.from_elem core.clone.CloneBool false nonces
              let i4 := alloc.vec.Vec.len self.attempts
              let (used1, all) ←
                engine.Plan.valid_loop1 { start := 0#usize, «end» := i4 }
                  self.attempts nonces used true
              engine.Plan.valid_loop2 { start := 0#usize, «end» := nonces }
                used1 all
            else ok false
  else ok false

/-- [nunatak::engine::{nunatak::engine::Plan}::decode]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Plan.decode
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Option (engine.Plan × Std.Usize))
  := do
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes
      «at»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← Roles.from_byte val
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← «at» + 1#usize
      let o2 ←
        core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8)
          bytes i
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let fresh ← lift (UScalar.cast .Usize val2)
        let i1 ← «at» + 2#usize
        let o3 ←
          core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8)
            bytes i1
        let cf3 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let olds ← lift (UScalar.cast .Usize val3)
          let first ← «at» + 3#usize
          let i2 := Slice.len bytes
          let i3 ← 68#usize * olds
          let i4 ← first + i3
          let i5 ← i4 + 1#usize
          if i2 < i5
          then ok none
          else
            let old ← engine.old_nonces bytes first olds
            let i6 ← 68#usize * olds
            let place ← first + i6
            let i7 ← Slice.index_usize bytes place
            let count ← lift (UScalar.cast .Usize i7)
            let i8 := Slice.len bytes
            let i9 ← place + 1#usize
            let i10 ← i9 + count
            if i8 < i10
            then ok none
            else
              let i11 ← place + 1#usize
              let attempts ← engine.nonce_places bytes i11 count
              let b ← engine.Plan.valid { roles := val1, fresh, old, attempts }
              if b
              then
                let i12 ← place + 1#usize
                let i13 ← i12 + count
                ok (some ({ roles := val1, fresh, old, attempts }, i13))
              else ok none
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (engine.Plan × Std.Usize) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (engine.Plan × Std.Usize) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (engine.Plan × Std.Usize) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (engine.Plan × Std.Usize) residual

/-- [nunatak::engine::request]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.request
  (tr : Array Std.U8 64#usize) (plan : engine.Plan)
  (n1 : Array Std.U8 32#usize) (n2 : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 114#u8,
        101#u8, 113#u8, 117#u8, 101#u8, 115#u8, 116#u8
        ]))
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice tr)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let v ← engine.Plan.encode plan
  let s2 := alloc.vec.Vec.deref v
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
  let s3 ← lift (Array.to_slice n1)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s3
  let s4 ← lift (Array.to_slice n2)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s4

/-- [nunatak::engine::REQUEST_TAG]
    Source: 'nunatak/src/engine.rs' -/
@[global_simps, irreducible] def _root_.nunatak.engine.REQUEST_TAG : Std.Usize := 32#usize

/-- [nunatak::engine::label]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.label
  (purpose : Str) (first : Bool) : Result (alloc.vec.Vec Std.U8) := do
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8
        ]))
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← core.str.Str.as_bytes purpose
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  if first
  then
    let s2 ←
      lift (Array.to_slice
        (Array.make 6#usize [ 45#u8, 102#u8, 105#u8, 114#u8, 115#u8, 116#u8 ]))
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
  else
    let s2 ←
      lift (Array.to_slice
        (Array.make 7#usize [
          45#u8, 115#u8, 101#u8, 99#u8, 111#u8, 110#u8, 100#u8
          ]))
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2

/-- [nunatak::engine::request_tag]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.request_tag
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize) (first : Bool) :
  Result (Array Std.U8 32#usize)
  := do
  let tag := Array.repeat 32#usize 0#u8
  let v ← engine.label (Rust.toStr "request") first
  let s := alloc.vec.Vec.deref v
  let s1 ← hash.stream key sid s 0#u32
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut tag)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  ok (to_slice_mut_back s3)

/-- [nunatak::engine::read_request]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.read_request
  (tr : Array Std.U8 64#usize) (rq : Slice Std.U8) :
  Result (Option (engine.Plan × (Array Std.U8 32#usize) × (Array Std.U8
    32#usize)))
  := do
  let i := Slice.len rq
  let i1 ← 15#usize + 64#usize
  if i < i1
  then ok none
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) rq
        { «end» := 15#usize }
    let s1 ←
      lift (Array.to_slice
        (Array.make 15#usize [
          110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 114#u8,
          101#u8, 113#u8, 117#u8, 101#u8, 115#u8, 116#u8
          ]))
    let b ← engine.equal s s1
    if b
    then
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) rq
          { start := 15#usize, «end» := 79#usize }
      let s3 ← lift (Array.to_slice tr)
      let b1 ← engine.equal s2 s3
      if b1
      then
        let o ← engine.Plan.decode rq 79#usize
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (plan, «at») := val
          let i2 := Slice.len rq
          let i3 ← «at» + 64#usize
          if i2 != i3
          then ok none
          else
            let n1 := Array.repeat 32#usize 0#u8
            let n2 := Array.repeat 32#usize 0#u8
            let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut n1)
            let i4 ← «at» + 32#usize
            let s5 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) rq
                { start := «at», «end» := i4 }
            let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
            let (s7, to_slice_mut_back1) ← lift (Array.to_slice_mut n2)
            let i5 ← «at» + 32#usize
            let i6 ← «at» + 64#usize
            let s8 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) rq
                { start := i5, «end» := i6 }
            let s9 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s7 s8
            let n11 := to_slice_mut_back s6
            let n21 := to_slice_mut_back1 s9
            ok (some (plan, n11, n21))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (engine.Plan × (Array Std.U8 32#usize) × (Array Std.U8 32#usize))
            residual
      else ok none
    else ok none

/-- [nunatak::engine::join]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.join_loop0.body
  (items : Slice adder.Planes) (iter : core.ops.range.Range Std.Usize)
  (words : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let p ← Slice.index_usize items i
    let words1 ← words + p.words
    ok (cont (iter1, words1))

/-- [nunatak::engine::join]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.join_loop0
  (iter : core.ops.range.Range Std.Usize) (items : Slice adder.Planes)
  (words : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, words1) => engine.join_loop0.body items iter1 words1)
    (iter, words)

/-- [nunatak::engine::join]: loop body 3:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.join_loop1_loop0_loop0.body
  (items : Slice adder.Planes) (offset : Std.Usize) (i : Std.Usize)
  (p : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : adder.Planes)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Planes)
    adder.Planes)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let i1 ← offset + w
    let p1 ← Slice.index_usize items i
    let i2 ← adder.Planes.get p1 p w
    let out1 ← adder.Planes.set out p i1 i2
    ok (cont (iter1, out1))

/-- [nunatak::engine::join]: loop 3:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.join_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (items : Slice adder.Planes)
  (out : adder.Planes) (offset : Std.Usize) (i : Std.Usize) (p : Std.Usize) :
  Result adder.Planes
  := do
  loop
    (fun (iter1, out1) => engine.join_loop1_loop0_loop0.body items offset i p
      iter1 out1)
    (iter, out)

/-- [nunatak::engine::join]: loop body 2:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.join_loop1_loop0.body
  (items : Slice adder.Planes) (offset : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : adder.Planes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Planes)
    adder.Planes)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let p1 ← Slice.index_usize items i
    let out1 ←
      engine.join_loop1_loop0_loop0 { start := 0#usize, «end» := p1.words }
        items out offset i p
    ok (cont (iter1, out1))

/-- [nunatak::engine::join]: loop 2:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.join_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (items : Slice adder.Planes)
  (out : adder.Planes) (offset : Std.Usize) (i : Std.Usize) :
  Result adder.Planes
  := do
  loop
    (fun (iter1, out1) => engine.join_loop1_loop0.body items offset i iter1
      out1)
    (iter, out)

/-- [nunatak::engine::join]: loop body 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.join_loop1.body
  (items : Slice adder.Planes) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : adder.Planes)
  (offset : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Planes ×
    Std.Usize) adder.Planes)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      engine.join_loop1_loop0 { start := 0#usize, «end» := count } items out
        offset i
    let p ← Slice.index_usize items i
    let offset1 ← offset + p.words
    ok (cont (iter1, out1, offset1))

/-- [nunatak::engine::join]: loop 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.join_loop1
  (iter : core.ops.range.Range Std.Usize) (items : Slice adder.Planes)
  (count : Std.Usize) (out : adder.Planes) (offset : Std.Usize) :
  Result adder.Planes
  := do
  loop
    (fun (iter1, out1, offset1) => engine.join_loop1.body items count iter1
      out1 offset1)
    (iter, out, offset)

/-- [nunatak::engine::join]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.join (items : Slice adder.Planes) : Result adder.Planes := do
  let p ← Slice.index_usize items 0#usize
  let count ← adder.Planes.count p
  let i := Slice.len items
  let words ← engine.join_loop0 { start := 0#usize, «end» := i } items 0#usize
  let out ← adder.Planes.zero count words
  let i1 := Slice.len items
  engine.join_loop1 { start := 0#usize, «end» := i1 } items count out 0#usize

/-- [nunatak::engine::nonce_piece]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.nonce_piece
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (plan : engine.Plan) (nonce : Std.Usize) :
  Result pieces.NoncePiece
  := do
  if nonce < plan.fresh
  then
    let i ← lift (UScalar.cast .U32 nonce)
    pieces.NoncePiece.expand key sid i
  else
    let i ← nonce - plan.fresh
    let old ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.OldNonce) plan.old i
    pieces.NoncePiece.expand key old.sid old.number

/-- [nunatak::engine::plus_one]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.plus_one_loop.body
  (mask : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (values : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← lift (core.num.U32.wrapping_add i1 1#u32)
    let i3 ← lift (i2 &&& mask)
    let s ← Slice.update values i i3
    ok (cont (iter1, s))

/-- [nunatak::engine::plus_one]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.plus_one_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (mask : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, values1) => engine.plus_one_loop.body mask iter1 values1)
    (iter, values)

/-- [nunatak::engine::plus_one]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.plus_one
  (values : Slice Std.U32) (side : adder.Side) : Result (Slice Std.U32) := do
  let i ← adder.Side.width side
  let i1 ← 1#u32 <<< i
  let mask ← i1 - 1#u32
  let i2 := Slice.len values
  engine.plus_one_loop { start := 0#usize, «end» := i2 } values mask

/-- [nunatak::engine::nonce_indices]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.nonce_indices_loop.body
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let i ← lift (UScalar.cast .U32 j)
    let np ← pieces.NoncePiece.expand key sid i
    let values ← pieces.NoncePiece.indices np
    let s := alloc.vec.Vec.deref values
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 all s
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) values
    ok (cont (iter1, all1))

/-- [nunatak::engine::nonce_indices]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.nonce_indices_loop
  (iter : core.ops.range.Range Std.Usize) (key : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) (all : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, all1) => engine.nonce_indices_loop.body key sid iter1 all1)
    (iter, all)

/-- [nunatak::engine::nonce_indices]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.nonce_indices
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (plan : engine.Plan) (common : Bool) :
  Result adder.Planes
  := do
  let i ← plan.fresh * params.NONCE_LEN
  let all := alloc.vec.Vec.with_capacity Std.U32 i
  let all1 ←
    engine.nonce_indices_loop { start := 0#usize, «end» := plan.fresh } key sid
      all
  let all2 ←
    if common
    then
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut all1)
      let s1 ← engine.plus_one s adder.Side.Nonce
      ok (deref_mut_back s1)
    else ok all1
  let s := alloc.vec.Vec.deref all2
  let i1 ← adder.Side.width adder.Side.Nonce
  let planes ← adder.Planes.slice s i1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) all2
  ok planes

/-- [nunatak::engine::attempt_indices]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.attempt_indices
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize) (t : Std.U32)
  (x : Slice Std.U64) (common : Bool) :
  Result (alloc.vec.Vec Std.U32)
  := do
  if common
  then pieces.commit_indices x none
  else
    let eta ← pieces.eta key sid t
    let s := alloc.vec.Vec.deref eta
    let values ← pieces.commit_indices x (some s)
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) eta
    ok values

/-- [nunatak::engine::commit_indices]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.commit_indices_loop.body
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (a : mldsa.ring.Matrix) (r : Roles) (i : Std.Usize)
  (v : alloc.vec.Vec engine.OldNonce) (v1 : alloc.vec.Vec Std.Usize)
  (rounding : Option (Slice (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some t =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        t
    let nonce ←
      engine.nonce_piece key sid
        { roles := r, fresh := i, old := v, attempts := v1 } i1
    let i2 ← lift (UScalar.cast .U32 t)
    let attempt ← pieces.AttemptPiece.expand key sid i2
    let shift ←
      match rounding with
      | none => ok none
      | some g =>
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v1 t
        let v2 ← Slice.index_usize g i3
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
            Std.U8) v2 ()
        ok (some s)
    let w ← pieces.commitment a nonce attempt shift
    let s := alloc.vec.Vec.deref w
    let s1 := alloc.vec.Vec.deref attempt.dither2
    let b := core.option.Option.is_some shift
    let x ← pieces.commit_x s s1 b
    let i3 ← lift (UScalar.cast .U32 t)
    let s2 := alloc.vec.Vec.deref x
    let b1 := core.option.Option.is_some shift
    let values ← engine.attempt_indices key sid i3 s2 b1
    let s3 := alloc.vec.Vec.deref values
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 all s3
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) w
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) x
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) values
    ok (cont (iter1, all1))

/-- [nunatak::engine::commit_indices]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.commit_indices_loop
  (iter : core.ops.range.Range Std.Usize) (key : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) (a : mldsa.ring.Matrix) (r : Roles)
  (i : Std.Usize) (v : alloc.vec.Vec engine.OldNonce)
  (v1 : alloc.vec.Vec Std.Usize)
  (rounding : Option (Slice (alloc.vec.Vec Std.U8)))
  (all : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, all1) => engine.commit_indices_loop.body key sid a r i v v1
      rounding iter1 all1)
    (iter, all)

/-- [nunatak::engine::commit_indices]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.commit_indices
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (a : mldsa.ring.Matrix) (plan : engine.Plan)
  (rounding : Option (Slice (alloc.vec.Vec Std.U8))) :
  Result adder.Planes
  := do
  let i := alloc.vec.Vec.len plan.attempts
  let i1 ← i * params.COMMIT_LEN
  let all := alloc.vec.Vec.with_capacity Std.U32 i1
  let i2 := alloc.vec.Vec.len plan.attempts
  let all1 ←
    engine.commit_indices_loop { start := 0#usize, «end» := i2 } key sid a
      plan.roles plan.fresh plan.old plan.attempts rounding all
  let b := core.option.Option.is_some rounding
  let all2 ←
    if b
    then
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut all1)
      let s1 ← engine.plus_one s adder.Side.Commit
      ok (deref_mut_back s1)
    else ok all1
  let s := alloc.vec.Vec.deref all2
  let i3 ← adder.Side.width adder.Side.Commit
  let planes ← adder.Planes.slice s i3
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) all2
  ok planes

/-- [nunatak::engine::draw_stream]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.draw_stream
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (side : adder.Side) (i : Std.U32) :
  Result mldsa.keccak.Stream
  := do
  match side with
  | adder.Side.Nonce =>
    let s ←
      lift (Array.to_slice
        (Array.make 19#usize [
          110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 97#u8,
          100#u8, 100#u8, 101#u8, 114#u8, 45#u8, 110#u8, 111#u8, 110#u8, 99#u8,
          101#u8
          ]))
    hash.stream key sid s i
  | adder.Side.Commit =>
    let s ←
      lift (Array.to_slice
        (Array.make 20#usize [
          110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 97#u8,
          100#u8, 100#u8, 101#u8, 114#u8, 45#u8, 99#u8, 111#u8, 109#u8, 109#u8,
          105#u8, 116#u8
          ]))
    hash.stream key sid s i
  | adder.Side.BandNonce =>
    let s ←
      lift (Array.to_slice
        (Array.make 19#usize [
          110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 97#u8,
          100#u8, 100#u8, 101#u8, 114#u8, 45#u8, 110#u8, 111#u8, 110#u8, 99#u8,
          101#u8
          ]))
    hash.stream key sid s i
  | adder.Side.BandCommit =>
    let s ←
      lift (Array.to_slice
        (Array.make 20#usize [
          110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 97#u8,
          100#u8, 100#u8, 101#u8, 114#u8, 45#u8, 99#u8, 111#u8, 109#u8, 109#u8,
          105#u8, 116#u8
          ]))
    hash.stream key sid s i

/-- [nunatak::engine::first_draws]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.first_draws_loop.body
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (side : adder.Side) (words : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (carry : alloc.vec.Vec adder.Planes)
  (product : alloc.vec.Vec adder.Planes) (mask : alloc.vec.Vec adder.Planes)
  (masked : alloc.vec.Vec adder.Planes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    adder.Planes) × (alloc.vec.Vec adder.Planes) × (alloc.vec.Vec adder.Planes)
    × (alloc.vec.Vec adder.Planes)) ((alloc.vec.Vec adder.Planes) ×
    (alloc.vec.Vec adder.Planes) × (alloc.vec.Vec adder.Planes) ×
    (alloc.vec.Vec adder.Planes)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (carry, product, mask, masked))
  | some i =>
    let i1 ← lift (UScalar.cast .U32 i)
    let s ← engine.draw_stream key sid side i1
    let (d, _) ← adder.Draw.first side words s
    let carry1 ← alloc.vec.Vec.push carry d.carry
    let product1 ← alloc.vec.Vec.push product d.product
    let mask1 ← alloc.vec.Vec.push mask d.mask
    let masked1 ← alloc.vec.Vec.push masked d.masked
    ok (cont (iter1, carry1, product1, mask1, masked1))

/-- [nunatak::engine::first_draws]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.first_draws_loop
  (iter : core.ops.range.Range Std.Usize) (key : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) (side : adder.Side) (words : Std.Usize)
  (carry : alloc.vec.Vec adder.Planes) (product : alloc.vec.Vec adder.Planes)
  (mask : alloc.vec.Vec adder.Planes) (masked : alloc.vec.Vec adder.Planes) :
  Result ((alloc.vec.Vec adder.Planes) × (alloc.vec.Vec adder.Planes) ×
    (alloc.vec.Vec adder.Planes) × (alloc.vec.Vec adder.Planes))
  := do
  loop
    (fun (iter1, carry1, product1, mask1, masked1) =>
      engine.first_draws_loop.body key sid side words iter1 carry1 product1
      mask1 masked1)
    (iter, carry, product, mask, masked)

/-- [nunatak::engine::first_draws]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.first_draws
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (side : adder.Side) (items : Std.Usize) :
  Result adder.Draw
  := do
  let b ← adder.Side.Insts.CoreCmpPartialEqSide.eq side adder.Side.Nonce
  let words ← if b
              then engine.NONCE_WORDS
              else engine.COMMIT_WORDS
  let (carry, product, mask, masked) ←
    engine.first_draws_loop { start := 0#usize, «end» := items } key sid side
      words (alloc.vec.Vec.new adder.Planes) (alloc.vec.Vec.new adder.Planes)
      (alloc.vec.Vec.new adder.Planes) (alloc.vec.Vec.new adder.Planes)
  let s := alloc.vec.Vec.deref carry
  let p ← engine.join s
  let s1 := alloc.vec.Vec.deref product
  let p1 ← engine.join s1
  let s2 := alloc.vec.Vec.deref mask
  let p2 ← engine.join s2
  let s3 := alloc.vec.Vec.deref masked
  let p3 ← engine.join s3
  ok { carry := p, product := p1, mask := p2, masked := p3 }

/-- [nunatak::engine::second_masks]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.second_masks_loop.body
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (side : adder.Side) (words : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec adder.Planes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    adder.Planes)) (alloc.vec.Vec adder.Planes))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let i1 ← lift (UScalar.cast .U32 i)
    let s ← engine.draw_stream key sid side i1
    let (p, _) ← adder.Draw.second side words s
    let all1 ← alloc.vec.Vec.push all p
    ok (cont (iter1, all1))

/-- [nunatak::engine::second_masks]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.second_masks_loop
  (iter : core.ops.range.Range Std.Usize) (key : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) (side : adder.Side) (words : Std.Usize)
  (all : alloc.vec.Vec adder.Planes) :
  Result (alloc.vec.Vec adder.Planes)
  := do
  loop
    (fun (iter1, all1) => engine.second_masks_loop.body key sid side words
      iter1 all1)
    (iter, all)

/-- [nunatak::engine::second_masks]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.second_masks
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (side : adder.Side) (items : Std.Usize) :
  Result adder.Planes
  := do
  let b ← adder.Side.Insts.CoreCmpPartialEqSide.eq side adder.Side.Nonce
  let words ← if b
              then engine.NONCE_WORDS
              else engine.COMMIT_WORDS
  let all ←
    engine.second_masks_loop { start := 0#usize, «end» := items } key sid side
      words (alloc.vec.Vec.new adder.Planes)
  let s := alloc.vec.Vec.deref all
  engine.join s

/-- [nunatak::engine::add_lanes]: loop body 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.add_lanes_loop0_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U64) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (lanes : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some s =>
    let i1 ← c % params.LANES
    let (v1, index_mut_back) ← Slice.index_mut_usize lanes i1
    let i2 ← c / 64#usize
    let i3 ← adder.Planes.get { words := i, data := v } s i2
    let i4 ← c % 64#usize
    let i5 ← i3 >>> i4
    let i6 ← lift (i5 &&& 1#u64)
    let i7 ← lift (UScalar.cast .U8 i6)
    let v2 ← alloc.vec.Vec.push v1 i7
    let s1 := index_mut_back v2
    ok (cont (iter1, s1))

/-- [nunatak::engine::add_lanes]: loop 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.add_lanes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (lanes : Slice (alloc.vec.Vec Std.U8))
  (c : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, lanes1) => engine.add_lanes_loop0_loop0.body i v c iter1
      lanes1)
    (iter, lanes)

/-- [nunatak::engine::add_lanes]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.add_lanes_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U64) (slots : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (lanes : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some c =>
    let lanes1 ←
      engine.add_lanes_loop0_loop0 { start := 0#usize, «end» := slots } i v
        lanes c
    ok (cont (iter1, lanes1))

/-- [nunatak::engine::add_lanes]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.add_lanes_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (lanes : Slice (alloc.vec.Vec Std.U8))
  (slots : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, lanes1) => engine.add_lanes_loop0.body i v slots iter1 lanes1)
    (iter, lanes)

/-- [nunatak::engine::add_lanes]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.add_lanes
  (planes : adder.Planes) (lanes : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let slots ← adder.Planes.count planes
  let coordinates ← 64#usize * planes.words
  engine.add_lanes_loop0 { start := 0#usize, «end» := coordinates }
    planes.words planes.data lanes slots

/-- [nunatak::engine::lane_size]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.lane_size (planes : Option adder.Planes) : Result Std.Usize := do
  match planes with
  | none => ok 0#usize
  | some p =>
    let i := alloc.vec.Vec.len p.data
    let i1 ← i * 64#usize
    i1 / params.LANES

/-- [nunatak::engine::table]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.table_loop0.body
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (lanes : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some _ =>
    let v := alloc.vec.Vec.with_capacity Std.U8 size
    let lanes1 ← alloc.vec.Vec.push lanes v
    ok (cont (iter1, lanes1))

/-- [nunatak::engine::table]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.table_loop0
  (iter : core.ops.range.Range Std.Usize) (size : Std.Usize)
  (lanes : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, lanes1) => engine.table_loop0.body size iter1 lanes1)
    (iter, lanes)

/-- [nunatak::engine::table]: loop body 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.table_loop1.body
  (lanes : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) lanes x
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak::engine::table]: loop 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.table_loop1
  (iter : core.ops.range.Range Std.Usize)
  (lanes : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => engine.table_loop1.body lanes iter1 out1)
    (iter, out)

/-- [nunatak::engine::table]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.table
  (nonce : Option adder.Planes) (commit : adder.Planes) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i ← engine.lane_size nonce
  let i1 ← engine.lane_size (some commit)
  let size ← i + i1
  let lanes := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) params.LANES
  let lanes1 ←
    engine.table_loop0 { start := 0#usize, «end» := params.LANES } size lanes
  let lanes2 ←
    match nonce with
    | none => ok lanes1
    | some p =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut lanes1)
      let s1 ← engine.add_lanes p s
      ok (deref_mut_back s1)
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut lanes2)
  let s1 ← engine.add_lanes commit s
  let i2 ← params.LANES * size
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let lanes3 := deref_mut_back s1
  let out1 ←
    engine.table_loop1 { start := 0#usize, «end» := params.LANES } lanes3 out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) lanes3
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) out1

/-- [nunatak::engine::lane_shape]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.lane_shape_loop0.body
  (nonce : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (products : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done products)
  | some _ =>
    let s := alloc.vec.Vec.deref nonce
    let products1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU32 products s
    ok (cont (iter1, products1))

/-- [nunatak::engine::lane_shape]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.lane_shape_loop0
  (iter : core.ops.range.Range Std.Usize) (products : alloc.vec.Vec Std.U32)
  (nonce : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, products1) => engine.lane_shape_loop0.body nonce iter1
      products1)
    (iter, products)

/-- [nunatak::engine::lane_shape]: loop body 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.lane_shape_loop1.body
  (commit : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (products : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done products)
  | some _ =>
    let s := alloc.vec.Vec.deref commit
    let products1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU32 products s
    ok (cont (iter1, products1))

/-- [nunatak::engine::lane_shape]: loop 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.lane_shape_loop1
  (iter : core.ops.range.Range Std.Usize) (products : alloc.vec.Vec Std.U32)
  (commit : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, products1) => engine.lane_shape_loop1.body commit iter1
      products1)
    (iter, products)

/-- [nunatak::engine::lane_shape]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.lane_shape
  (proof1 : adder.Proof) (fresh : Std.Usize) (attempts : Std.Usize) :
  Result proof.Shape
  := do
  let nonce ← adder.shape adder.Side.Nonce proof1
  let commit ← adder.shape adder.Side.Commit proof1
  let i ← fresh * params.NONCE_LEN
  let i1 ← i / params.LANES
  let products ←
    engine.lane_shape_loop0 { start := 0#usize, «end» := i1 }
      (alloc.vec.Vec.new Std.U32) nonce
  let i2 ← attempts * params.COMMIT_LEN
  let i3 ← i2 / params.LANES
  let products1 ←
    engine.lane_shape_loop1 { start := 0#usize, «end» := i3 } products commit
  ok { products := products1 }

/-- [nunatak::engine::tables]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.tables
  (nonce : Option adder.Part) (commit : adder.Part) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8)))
  := do
  match nonce with
  | none =>
    let z ← engine.table none commit.factors
    let z1 ← engine.table none commit.linear
    ok (z, z1)
  | some p =>
    let z ← engine.table (some p.factors) commit.factors
    let z1 ← engine.table (some p.linear) commit.linear
    ok (z, z1)

/-- [nunatak::engine::{nunatak::engine::Dealing}::second]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Dealing.second (self : engine.Dealing) : Result adder.Shares := do
  adder.Shares.second self.side self.ib self.dealt self.mask2

/-- [nunatak::engine::{nunatak::engine::Dealing}::first]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Dealing.first (self : engine.Dealing) : Result adder.Shares := do
  adder.Shares.first self.side self.ia self.draw

/-- [nunatak::engine::nonce_shares]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.nonce_shares
  (nonce : Option engine.Dealing) :
  Result ((Option adder.Shares) × (Option adder.Shares))
  := do
  match nonce with
  | none => ok (none, none)
  | some n =>
    let s ← engine.Dealing.first n
    let s1 ← engine.Dealing.second n
    ok (some s, some s1)

/-- [nunatak::engine::nonce_dealer_part]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.nonce_dealer_part
  (nonce : Option engine.Dealing) (shares : Option adder.Shares)
  (v_side : Bool) :
  Result (Option adder.Part)
  := do
  match nonce with
  | none => ok none
  | some n =>
    match shares with
    | none => ok none
    | some s =>
      if v_side
      then
        let p ← adder.dealer_part adder.Side.Nonce n.ib n.dealt.carry s true
        ok (some p)
      else
        let p ← adder.dealer_part adder.Side.Nonce n.ia n.draw.carry s false
        ok (some p)

/-- [nunatak::engine::{impl core::ops::drop::Drop for nunatak::engine::Coins}::drop]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Coins.Insts.CoreOpsDropDrop.drop
  (self : engine.Coins) : Result engine.Coins := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.weights
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      field.Gf256.Insts.ZeroizeDefaultIsZeroes) self.points
  ok { weights := a, points := v }

/-- [nunatak::engine::{nunatak::engine::Coins}::hidden]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Coins.hidden_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (points : alloc.vec.Vec field.Gf256) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec field.Gf256)) (alloc.vec.Vec field.Gf256))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some _ =>
    let (g, s1) ← field.Gf256.Insts.NunatakFieldFieldU8.coin s
    let points1 ← alloc.vec.Vec.push points g
    ok (cont (iter1, s1, points1))

/-- [nunatak::engine::{nunatak::engine::Coins}::hidden]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Coins.hidden_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (points : alloc.vec.Vec field.Gf256) :
  Result (alloc.vec.Vec field.Gf256)
  := do
  loop
    (fun (iter1, s1, points1) => engine.Coins.hidden_loop.body iter1 s1
      points1)
    (iter, s, points)

/-- [nunatak::engine::{nunatak::engine::Coins}::hidden]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Coins.hidden
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (label : Slice Std.U8) :
  Result engine.Coins
  := do
  let s ← hash.stream key sid label 0#u32
  let weights := Array.repeat 32#usize 0#u8
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut weights)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let points := alloc.vec.Vec.with_capacity field.Gf256 params.LEVELS
  let weights1 := to_slice_mut_back s3
  let points1 ←
    engine.Coins.hidden_loop { start := 0#usize, «end» := params.LEVELS } s2
      points
  ok { weights := weights1, points := points1 }

/-- [nunatak::engine::{nunatak::engine::Coins}::at]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Coins.at
  (self : engine.Coins) (level : Std.Usize) :
  Result (proof.Coin field.Gf256)
  := do
  if level = 1#usize
  then ok (proof.Coin.Weights self.weights)
  else
    let i ← level - 2#usize
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Gf256)
        self.points i
    ok (proof.Coin.Point g)

/-- [nunatak::engine::{nunatak::engine::Coins}::value]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Coins.value
  (self : engine.Coins) (i : Std.Usize) : Result field.Gf256 := do
  if i = 0#usize
  then
    let s ← lift (Array.to_slice self.weights)
    let o ← field.Gf256.Insts.NunatakFieldFieldU8.from_bytes s
    let g ← field.Gf256.Insts.NunatakFieldFieldU8.zero
    ok (core.option.Option.unwrap_or o g)
  else
    let i1 ← i - 1#usize
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Gf256)
      self.points i1

/-- [nunatak::engine::{nunatak::engine::Coins}::last]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Coins.last (self : engine.Coins) : Result field.Gf256 := do
  let i ← params.LEVELS - 1#usize
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Gf256)
    self.points i

/-- [nunatak::engine::coin_keys]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.coin_keys_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (betas : alloc.vec.Vec field.Gf256) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec field.Gf256)) (alloc.vec.Vec field.Gf256))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done betas)
  | some _ =>
    let (g, s1) ← field.Gf256.Insts.NunatakFieldFieldU8.draw s
    let betas1 ← alloc.vec.Vec.push betas g
    ok (cont (iter1, s1, betas1))

/-- [nunatak::engine::coin_keys]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.coin_keys_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (betas : alloc.vec.Vec field.Gf256) :
  Result (alloc.vec.Vec field.Gf256)
  := do
  loop
    (fun (iter1, s1, betas1) => engine.coin_keys_loop.body iter1 s1 betas1)
    (iter, s, betas)

/-- [nunatak::engine::coin_keys]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.coin_keys
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (label : Slice Std.U8) :
  Result (field.Gf256 × (alloc.vec.Vec field.Gf256))
  := do
  let s ← hash.stream key sid label 0#u32
  let (delta, s1) ← field.Gf256.Insts.NunatakFieldFieldU8.draw s
  let betas := alloc.vec.Vec.with_capacity field.Gf256 params.LEVELS
  let betas1 ←
    engine.coin_keys_loop { start := 0#usize, «end» := params.LEVELS } s1 betas
  ok (delta, betas1)

/-- [nunatak::engine::{impl core::ops::drop::Drop for nunatak::engine::Chain}::drop]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Chain.Insts.CoreOpsDropDrop.drop
  (self : engine.Chain) : Result engine.Chain := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.salt
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.digests
  ok { self with salt := a, digests := v }

/-- [nunatak::engine::named_digest]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.named_digest
  (salt : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize) (index : Std.U8)
  (x : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice sid)
  let i := Slice.len s
  let i1 ← i + 1#usize
  let i2 := Slice.len x
  let i3 ← i1 + i2
  let data := alloc.vec.Vec.with_capacity Std.U8 i3
  let s1 ← lift (Array.to_slice sid)
  let data1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data s1
  let data2 ← alloc.vec.Vec.push data1 index
  let data3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data2 x
  let s2 := alloc.vec.Vec.deref data3
  let g ← hash.digest salt s2
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) data3
  ok g

/-- [nunatak::engine::{nunatak::engine::Chain}::new]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Chain.new
  (kb : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (dealt : Slice Std.U8) :
  Result engine.Chain
  := do
  let salt := Array.repeat 32#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 115#u8,
        97#u8, 108#u8, 116#u8
        ]))
  let s1 ← hash.stream kb sid s 0#u32
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut salt)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  let i ← params.LEVELS + 1#usize
  let i1 ← 64#usize * i
  let digests := alloc.vec.Vec.with_capacity Std.U8 i1
  let salt1 := to_slice_mut_back s3
  let a ← engine.named_digest salt1 sid 0#u8 dealt
  let s4 ← lift (Array.to_slice a)
  let digests1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 digests s4
  ok { salt := salt1, sid, digests := digests1 }

/-- [nunatak::engine::{nunatak::engine::Chain}::add]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Chain.add
  (self : engine.Chain) (level : Slice Std.U8) : Result engine.Chain := do
  let i := alloc.vec.Vec.len self.digests
  let i1 ← i / 64#usize
  let index ← lift (UScalar.cast .U8 i1)
  let g ← engine.named_digest self.salt self.sid index level
  let s ← lift (Array.to_slice g)
  let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.digests s
  ok { self with digests := v }

/-- [nunatak::engine::chain_coin]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.chain_coin_loop.body
  (sid : Array Std.U8 64#usize) (digests : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (input : alloc.vec.Vec Std.U8)
  (rho : field.Gf256) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × field.Gf256) ((alloc.vec.Vec Std.U8) × field.Gf256))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (input, rho))
  | some i =>
    let i1 ← 64#usize * i
    let i2 ← 64#usize * i
    let i3 ← i2 + 64#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) digests { start := i1, «end» := i3 }
    let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s
    let s1 := alloc.vec.Vec.deref input1
    let rho1 ← field.Gf256.Insts.NunatakFieldFieldU8.point sid s1
    let bytes := Array.repeat 32#usize 0#u8
    let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
    let s3 ← field.Gf256.Insts.NunatakFieldFieldU8.to_bytes rho1 s2
    let bytes1 := to_slice_mut_back s3
    let s4 ← lift (Array.to_slice bytes1)
    let input2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input1 s4
    ok (cont (iter1, input2, rho1))

/-- [nunatak::engine::chain_coin]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.chain_coin_loop
  (iter : core.ops.range.Range Std.Usize) (sid : Array Std.U8 64#usize)
  (digests : Slice Std.U8) (input : alloc.vec.Vec Std.U8) (rho : field.Gf256) :
  Result ((alloc.vec.Vec Std.U8) × field.Gf256)
  := do
  loop
    (fun (iter1, input1, rho1) => engine.chain_coin_loop.body sid digests iter1
      input1 rho1)
    (iter, input, rho)

/-- [nunatak::engine::chain_coin]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.chain_coin
  (sid : Array Std.U8 64#usize) (digests : Slice Std.U8) :
  Result (proof.Coin field.Gf256)
  := do
  let first := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut first)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) digests { «end» := 64#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let i := Slice.len digests
  let count ← i / 64#usize
  if count = 1#usize
  then let first1 := to_slice_mut_back s2
       ok (proof.Coin.Oracle sid first1)
  else
    let i1 ← 96#usize * count
    let input := alloc.vec.Vec.with_capacity Std.U8 i1
    let first1 := to_slice_mut_back s2
    let s3 ← lift (Array.to_slice first1)
    let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s3
    let s4 ← lift (Array.to_slice first1)
    let head ← hash.coin_head sid s4
    let s5 ← lift (Array.to_slice head)
    let input2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input1 s5
    let rho ← field.Gf256.Insts.NunatakFieldFieldU8.zero
    let (input3, rho1) ←
      engine.chain_coin_loop { start := 1#usize, «end» := count } sid digests
        input2 rho
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) input3
    ok (proof.Coin.Point rho1)

/-- [nunatak::engine::last_point]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.last_point
  (sid : Array Std.U8 64#usize) (digests : Slice Std.U8) :
  Result (core.result.Result field.Gf256 Abort)
  := do
  let c ← engine.chain_coin sid digests
  match c with
  | proof.Coin.Weights _ => ok (core.result.Result.Err Abort.Malformed)
  | proof.Coin.Oracle _ _ => ok (core.result.Result.Err Abort.Malformed)
  | proof.Coin.Point p => ok (core.result.Result.Ok p)

/-- [nunatak::engine::chain_coin_at]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.chain_coin_at
  (sid : Array Std.U8 64#usize) (digests : Slice Std.U8) (level : Std.Usize) :
  Result (proof.Coin field.Gf256)
  := do
  let i ← 64#usize * level
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) digests { «end» := i }
  engine.chain_coin sid s

/-- [nunatak::engine::first_levels]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.first_levels_loop.body
  (sid : Array Std.U8 64#usize) (digests : Slice Std.U8)
  (iter : core.ops.range.RangeInclusive Std.Usize)
  (v1 : proof.First field.Gf256 Std.U8) (with_p : mldsa.keccak.Stream)
  (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.RangeInclusive Std.Usize) × (proof.First
    field.Gf256 Std.U8) × mldsa.keccak.Stream × Bool × Abort) ((proof.First
    field.Gf256 Std.U8) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, ok1, why))
  | some level =>
    if ok1
    then
      let c ← engine.chain_coin_at sid digests level
      let (step, v11, with_p1) ←
        proof.First.level field.Gf256.Insts.NunatakFieldFieldU8 v1 c with_p
      match step with
      | core.result.Result.Ok _ => ok (cont (iter1, v11, with_p1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, v11, with_p1, false, e))
    else ok (cont (iter1, v1, with_p, false, why))

/-- [nunatak::engine::first_levels]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.first_levels_loop
  (iter : core.ops.range.RangeInclusive Std.Usize)
  (sid : Array Std.U8 64#usize) (digests : Slice Std.U8)
  (v1 : proof.First field.Gf256 Std.U8) (with_p : mldsa.keccak.Stream)
  (ok1 : Bool) (why : Abort) :
  Result ((proof.First field.Gf256 Std.U8) × Bool × Abort)
  := do
  loop
    (fun (iter1, v11, with_p1, ok2, why1) => engine.first_levels_loop.body sid
      digests iter1 v11 with_p1 ok2 why1)
    (iter, v1, with_p, ok1, why)

/-- [nunatak::engine::first_levels]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.first_levels
  (v1 : proof.First field.Gf256 Std.U8) (sid : Array Std.U8 64#usize)
  (digests : Slice Std.U8) (with_p : mldsa.keccak.Stream) :
  Result (core.result.Result (proof.First field.Gf256 Std.U8) Abort)
  := do
  let iter ← core.ops.range.RangeInclusive.new 1#usize params.LEVELS
  let (v11, ok1, why) ←
    engine.first_levels_loop iter sid digests v1 with_p true Abort.Proof
  if ok1
  then ok (core.result.Result.Ok v11)
  else ok (core.result.Result.Err why)

/-- [nunatak::engine::coin_bytes]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.coin_bytes
  (coin : proof.Coin field.Gf256) :
  Result (core.result.Result (Array Std.U8 32#usize) Abort)
  := do
  let out := Array.repeat 32#usize 0#u8
  match coin with
  | proof.Coin.Weights w => ok (core.result.Result.Ok w)
  | proof.Coin.Oracle _ _ => ok (core.result.Result.Err Abort.Malformed)
  | proof.Coin.Point p =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
    let s1 ← field.Gf256.Insts.NunatakFieldFieldU8.to_bytes p s
    let out1 := to_slice_mut_back s1
    ok (core.result.Result.Ok out1)

/-- [nunatak::engine::dealing]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.dealing
  (side : adder.Side) (ka : Array Std.U8 32#usize) (kb : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) (ia : adder.Planes) (ib : adder.Planes)
  (items : Std.Usize) :
  Result engine.Dealing
  := do
  let draw1 ← engine.first_draws ka sid side items
  let mask2 ← engine.second_masks kb sid side items
  let dealt ← adder.deal side ia ib draw1 mask2
  ok { side, ia, ib, draw := draw1, mask2, dealt }

/-- [nunatak::engine::pad]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.pad_loop.body
  (p : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (bytes : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) p i
    let i2 ← Slice.index_usize bytes i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update bytes i i3
    ok (cont (iter1, s))

/-- [nunatak::engine::pad]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.pad_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (p : alloc.vec.Vec Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => engine.pad_loop.body p iter1 bytes1)
    (iter, bytes)

/-- [nunatak::engine::pad]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.pad
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (label : Slice Std.U8) (number : Std.U32) (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let s ← hash.stream key sid label number
  let i := Slice.len bytes
  let p ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut p)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let i1 := Slice.len bytes
  let p1 := deref_mut_back s2
  let bytes1 ← engine.pad_loop { start := 0#usize, «end» := i1 } bytes p1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) p1
  ok bytes1

/-- [nunatak::engine::link_key]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.link_key
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let mac_key := Array.repeat 32#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 108#u8,
        105#u8, 110#u8, 107#u8, 45#u8, 109#u8, 97#u8, 99#u8
        ]))
  let s1 ← hash.stream key sid s 0#u32
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut mac_key)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  let mac_key1 := to_slice_mut_back s3
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) mac_key1

/-- [nunatak::engine::seal]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.seal
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (label : Slice Std.U8) (number : Std.U32) (plain : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len plain
  let i1 ← i + 32#usize
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out plain
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
  let s1 ← engine.pad key sid label number s
  let z ← engine.link_key key sid
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let out2 := deref_mut_back s1
  let s2 := alloc.vec.Vec.deref out2
  let tag ← hash.mac a label s2
  let s3 ← lift (Array.to_slice tag)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s3

/-- [nunatak::engine::unseal]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.unseal
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (label : Slice Std.U8) (number : Std.U32) (sealed : Slice Std.U8) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i := Slice.len sealed
  if i < 32#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 := Slice.len sealed
    let i2 ← i1 - 32#usize
    let (body, tag) ← core.slice.Slice.split_at sealed i2
    let z ← engine.link_key key sid
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let a1 ← hash.mac a label body
    let s ← lift (Array.to_slice a1)
    let b ← engine.equal s tag
    let b1 ← ct.open core.core.marker.CopyBool b
    if b1
    then
      let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 body
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let s2 ← engine.pad key sid label number s1
      let out1 := deref_mut_back s2
      let z1 ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) out1
      ok (core.result.Result.Ok z1)
    else ok (core.result.Result.Err Abort.Mac)

/-- [nunatak::engine::joined]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.joined
  (a : Slice Std.U8) (b : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← i + i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out a
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 b

/-- [nunatak::engine::append]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.append
  (out : alloc.vec.Vec Std.U8) (more : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref out
  let next ← engine.joined s more
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) out
  ok next

/-- [nunatak::engine::put]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.put
  (out : alloc.vec.Vec Std.U8) (x : field.Gf256) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let s1 ← field.Gf256.Insts.NunatakFieldFieldU8.to_bytes x s
  let b1 := to_slice_mut_back s1
  let s2 ← lift (Array.to_slice b1)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2

/-- [nunatak::engine::get]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.get
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result field.Gf256 Abort) × Std.Usize)
  := do
  let i ← «at» + engine.FIELD
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      bytes { start := «at», «end» := i }
  let r ← core.option.Option.ok_or o Abort.Malformed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let at1 ← «at» + engine.FIELD
    let o1 ← field.Gf256.Insts.NunatakFieldFieldU8.from_bytes val
    let r1 ← core.option.Option.ok_or o1 Abort.Malformed
    ok (r1, at1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        field.Gf256 (core.convert.FromSame Abort) residual
    ok (r1, «at»)

/-- [nunatak::engine::get_into]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.get_into
  (bytes : Slice Std.U8) («at» : Std.Usize) (out : alloc.vec.Vec field.Gf256) :
  Result ((core.result.Result Unit Abort) × Std.Usize × (alloc.vec.Vec
    field.Gf256))
  := do
  let (r, at1) ← engine.get bytes «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out1 ← alloc.vec.Vec.push out val
    ok (core.result.Result.Ok (), at1, out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, at1, out)

/-- [nunatak::engine::gets]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.gets_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) (out : alloc.vec.Vec field.Gf256) (ok1 : Bool)
  (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec field.Gf256) × Bool × Abort) (Std.Usize × (alloc.vec.Vec
    field.Gf256) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», out, ok1, why))
  | some _ =>
    if ok1
    then
      let (step, at1, out1) ← engine.get_into bytes «at» out
      match step with
      | core.result.Result.Ok _ => ok (cont (iter1, at1, out1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, at1, out1, false, e))
    else ok (cont (iter1, «at», out, false, why))

/-- [nunatak::engine::gets]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.gets_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (out : alloc.vec.Vec field.Gf256) (ok1 : Bool)
  (why : Abort) :
  Result (Std.Usize × (alloc.vec.Vec field.Gf256) × Bool × Abort)
  := do
  loop
    (fun (iter1, at1, out1, ok2, why1) => engine.gets_loop.body bytes iter1 at1
      out1 ok2 why1)
    (iter, «at», out, ok1, why)

/-- [nunatak::engine::gets]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.gets
  (bytes : Slice Std.U8) («at» : Std.Usize) (n : Std.Usize) :
  Result ((core.result.Result (zeroize.Zeroizing (alloc.vec.Vec field.Gf256))
    Abort) × Std.Usize)
  := do
  let out := alloc.vec.Vec.with_capacity field.Gf256 n
  let (at1, out1, ok1, why) ←
    engine.gets_loop { start := 0#usize, «end» := n } bytes «at» out true
      Abort.Malformed
  let out2 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket field.Gf256.Insts.ZeroizeDefaultIsZeroes)) out1
  if ok1
  then ok (core.result.Result.Ok out2, at1)
  else ok (core.result.Result.Err why, at1)

/-- [nunatak::engine::take]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.take
  (bytes : Slice Std.U8) («at» : Std.Usize) (n : Std.Usize) :
  Result ((core.result.Result (Slice Std.U8) Abort) × Std.Usize)
  := do
  let i := Slice.len bytes
  if «at» > i
  then ok (core.result.Result.Err Abort.Malformed, «at»)
  else
    let i1 := Slice.len bytes
    let i2 ← i1 - «at»
    if n > i2
    then ok (core.result.Result.Err Abort.Malformed, «at»)
    else
      let i3 ← «at» + n
      let slice ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := «at», «end» := i3 }
      let at1 ← «at» + n
      ok (core.result.Result.Ok slice, at1)

/-- [nunatak::engine::read_flag]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.read_flag
  (body : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result Bool Abort) × Std.Usize)
  := do
  let (r, at1) ← engine.take body «at» 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← Slice.index_usize val 0#usize
    let flag ← ct.open core.marker.CopyU8 i
    if flag > 1#u8
    then ok (core.result.Result.Err Abort.Malformed, at1)
    else ok (core.result.Result.Ok (flag = 1#u8), at1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak::engine::level_bytes]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.level_bytes_loop.body
  (counts : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        counts i
    let i2 ← i1 * engine.FIELD
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [nunatak::engine::level_bytes]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.level_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (counts : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => engine.level_bytes_loop.body counts iter1 out1)
    (iter, out)

/-- [nunatak::engine::level_bytes]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.level_bytes
  (shape : proof.Shape) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← proof.Shape.slots shape
  let counts ← proof.sent i
  let i1 := alloc.vec.Vec.len counts
  engine.level_bytes_loop { start := 0#usize, «end» := i1 } counts
    (alloc.vec.Vec.new Std.Usize)

/-- [nunatak::engine::{nunatak::engine::DealerRun}::level]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.DealerRun.level
  (self : engine.DealerRun) (sid : Array Std.U8 64#usize) :
  Result ((core.result.Result Unit Abort) × engine.DealerRun)
  := do
  let s := alloc.vec.Vec.deref self.chain.digests
  let c ← engine.chain_coin sid s
  let (r, p, s1, s2) ←
    proof.Prover.level field.Gf256.Insts.NunatakFieldFieldU8 self.prover c
      self.with_v1 self.with_v2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s3 := alloc.vec.Vec.deref val
    let c1 ← engine.Chain.add self.chain s3
    let s4 := alloc.vec.Vec.deref val
    let v ← engine.append self.levels s4
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) val
    ok (core.result.Result.Ok (),
      { prover := p, with_v1 := s1, with_v2 := s2, chain := c1, levels := v })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, { self with prover := p, with_v1 := s1, with_v2 := s2 })

/-- [nunatak::engine::{impl core::ops::drop::Drop for nunatak::engine::DealerRun}::drop]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.DealerRun.Insts.CoreOpsDropDrop.drop
  (self : engine.DealerRun) : Result engine.DealerRun := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.levels
  ok { self with levels := v }

/-- [nunatak::engine::run_levels]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.run_levels_loop.body
  (sid : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (run : engine.DealerRun) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.DealerRun ×
    Bool × Abort) (engine.DealerRun × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (run, ok1, why))
  | some _ =>
    if ok1
    then
      let (step, run1) ← engine.DealerRun.level run sid
      match step with
      | core.result.Result.Ok _ => ok (cont (iter1, run1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, run1, false, e))
    else ok (cont (iter1, run, false, why))

/-- [nunatak::engine::run_levels]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.run_levels_loop
  (iter : core.ops.range.Range Std.Usize) (sid : Array Std.U8 64#usize)
  (run : engine.DealerRun) (ok1 : Bool) (why : Abort) :
  Result (engine.DealerRun × Bool × Abort)
  := do
  loop
    (fun (iter1, run1, ok2, why1) => engine.run_levels_loop.body sid iter1 run1
      ok2 why1)
    (iter, run, ok1, why)

/-- [nunatak::engine::run_levels]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.run_levels
  (run : engine.DealerRun) (sid : Array Std.U8 64#usize) :
  Result (core.result.Result engine.DealerRun Abort)
  := do
  let (run1, ok1, why) ←
    engine.run_levels_loop { start := 0#usize, «end» := params.LEVELS } sid run
      true Abort.Proof
  if ok1
  then ok (core.result.Result.Ok run1)
  else ok (core.result.Result.Err why)

/-- [nunatak::engine::dealt_size]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.dealt_size
  (dealing : Option engine.Dealing) : Result Std.Usize := do
  match dealing with
  | none => ok 0#usize
  | some d => adder.Dealt.bytes d.side d.ia.words

/-- [nunatak::engine::dealt_bytes]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.dealt_bytes
  (nonce : Option engine.Dealing) (commit : engine.Dealing) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i ← engine.dealt_size nonce
  let i1 ← engine.dealt_size (some commit)
  let i2 ← i + i1
  let dealt := alloc.vec.Vec.with_capacity Std.U8 i2
  let dealt1 ←
    match nonce with
    | none => ok dealt
    | some n => adder.Dealt.encode n.dealt adder.Side.Nonce dealt
  let dealt2 ← adder.Dealt.encode commit.dealt adder.Side.Commit dealt1
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) dealt2

/-- [nunatak::engine::encode_tags]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.encode_tags_loop.body
  (all : Slice (Array Std.U32 9#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let a ← Slice.index_usize all k
    let out1 ← tags.encode a out
    ok (cont (iter1, out1))

/-- [nunatak::engine::encode_tags]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.encode_tags_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice (Array Std.U32 9#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => engine.encode_tags_loop.body all iter1 out1)
    (iter, out)

/-- [nunatak::engine::encode_tags]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.encode_tags
  (all : Slice (Array Std.U32 9#usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len all
  let i1 ← tags.TAG_BYTES
  let i2 ← i * i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 := Slice.len all
  let out1 ← engine.encode_tags_loop { start := 0#usize, «end» := i3 } all out
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) out1

/-- [nunatak::engine::eta_key]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.eta_key
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize) (t : Std.U32) :
  Result (field.Gf256 × field.Gf256)
  := do
  let (delta, beta) ← hash.eta_key key sid t
  let s ← lift (Array.to_slice delta)
  let g ← tags.field_from s 0#usize
  let s1 ← lift (Array.to_slice beta)
  let g1 ← tags.field_from s1 0#usize
  ok (g, g1)

/-- [nunatak::engine::attempt_tags]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.attempt_tags
  (a : mldsa.ring.Matrix) (plan : engine.Plan) (sid : Array Std.U8 64#usize)
  (own : Array Std.U8 32#usize) (key : Array Std.U8 32#usize) (chi : tags.Chi)
  (t : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      plan.attempts t
  let nonce ← engine.nonce_piece own sid plan i
  let i1 ← lift (UScalar.cast .U32 t)
  let attempt ← pieces.AttemptPiece.expand own sid i1
  let v ← pieces.commitment a nonce attempt none
  let w ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) w
  let s := alloc.vec.Vec.deref v1
  let s1 := alloc.vec.Vec.deref attempt.dither2
  let v2 ← pieces.commit_x s s1 false
  let x ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v2
  let v3 ← pieces.NoncePiece.xi nonce
  let xi ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) x
  let s2 := alloc.vec.Vec.deref v4
  let v5 ← pieces.commit_xi s2
  let xi2 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v5
  let i2 ← lift (UScalar.cast .U32 t)
  let v6 ← pieces.eta own sid i2
  let eta ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v6
  let i3 ← lift (UScalar.cast .U32 t)
  let eta_key ← engine.eta_key key sid i3
  let i4 ← engine.ATTEMPT_TAGS
  let out := alloc.vec.Vec.with_capacity Std.U8 i4
  let (g, g1) := eta_key
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) eta
  let s3 := alloc.vec.Vec.deref v7
  let g2 ← tags.eta_tag g g1 s3
  let a1 ← tags.field_bytes g2
  let s4 ← lift (Array.to_slice a1)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
  let i5 ← lift (UScalar.cast .U32 t)
  let (mask, mask2) ← tags.tag_masks key sid i5
  let v8 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) xi
  let s5 := alloc.vec.Vec.deref v8
  let v9 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.COMMIT_LEN
  let s6 := alloc.vec.Vec.deref v9
  let a2 ← tags.Chi.apply chi s5 s6
  let a3 ← tags.plus a2 mask
  let out2 ← tags.encode a3 out1
  let v10 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.NONCE_LEN
  let s7 := alloc.vec.Vec.deref v10
  let v11 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) xi2
  let s8 := alloc.vec.Vec.deref v11
  let a4 ← tags.Chi.apply chi s7 s8
  let a5 ← tags.plus a4 mask2
  let out3 ← tags.encode a5 out2
  let _ ←
    zeroize.Zeroize.Blanket.zeroize field.Gf256.Insts.ZeroizeDefaultIsZeroes g
  let _ ←
    zeroize.Zeroize.Blanket.zeroize field.Gf256.Insts.ZeroizeDefaultIsZeroes g1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) mask
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) mask2
  ok out3

/-- [nunatak::engine::attempts_tags]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.attempts_tags_loop.body
  (a : mldsa.ring.Matrix) (r : Roles) (i : Std.Usize)
  (v : alloc.vec.Vec engine.OldNonce) (v1 : alloc.vec.Vec Std.Usize)
  (sid : Array Std.U8 64#usize) (own : Array Std.U8 32#usize)
  (key : Array Std.U8 32#usize) (chi : tags.Chi)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let one ←
      engine.attempt_tags a
        { roles := r, fresh := i, old := v, attempts := v1 } sid own key chi t
    let s := alloc.vec.Vec.deref one
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) one
    ok (cont (iter1, out1))

/-- [nunatak::engine::attempts_tags]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.attempts_tags_loop
  (iter : core.ops.range.Range Std.Usize) (a : mldsa.ring.Matrix) (r : Roles)
  (i : Std.Usize) (v : alloc.vec.Vec engine.OldNonce)
  (v1 : alloc.vec.Vec Std.Usize) (sid : Array Std.U8 64#usize)
  (own : Array Std.U8 32#usize) (key : Array Std.U8 32#usize) (chi : tags.Chi)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => engine.attempts_tags_loop.body a r i v v1 sid own key
      chi iter1 out1)
    (iter, out)

/-- [nunatak::engine::attempts_tags]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.attempts_tags
  (a : mldsa.ring.Matrix) (plan : engine.Plan) (sid : Array Std.U8 64#usize)
  (own : Array Std.U8 32#usize) (key : Array Std.U8 32#usize) (chi : tags.Chi)
  :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i := alloc.vec.Vec.len plan.attempts
  let i1 ← engine.ATTEMPT_TAGS
  let i2 ← i * i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 := alloc.vec.Vec.len plan.attempts
  let out1 ←
    engine.attempts_tags_loop { start := 0#usize, «end» := i3 } a plan.roles
      plan.fresh plan.old plan.attempts sid own key chi out
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) out1

/-- [nunatak::engine::own_piece]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.own_piece (roles : Roles) (first : Bool) : Result Std.Usize := do
  if first
  then Roles.a roles
  else Roles.b roles

/-- [nunatak::engine::signing_tags]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.signing_tags
  (keys : engine.Keys) (plan : engine.Plan) (sid : Array Std.U8 64#usize)
  (first : Bool) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let piece ← engine.own_piece plan.roles first
  let checker ← engine.own_piece plan.roles (¬ first)
  let own ← Array.index_usize keys.pair piece
  let key ← Array.index_usize keys.pair checker
  let chi ← tags.Chi.of key sid
  let v ← tags.key_masks key sid
  let masks ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 9#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 9#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) masks
  let s := alloc.vec.Vec.deref v1
  let v2 ← Array.index_usize keys.s1 piece
  let s1 := alloc.vec.Vec.deref v2
  let v3 ← Array.index_usize keys.s2 piece
  let s2 := alloc.vec.Vec.deref v3
  let v4 ← tags.key_tags chi s s1 s2
  let key_tags ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 9#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v4
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 9#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) key_tags
  let s3 := alloc.vec.Vec.deref v5
  let z ← engine.encode_tags s3
  let v6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s4 := alloc.vec.Vec.deref v6
  let z1 ← engine.attempts_tags keys.a plan sid own key chi
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z1
  let s5 := alloc.vec.Vec.deref v7
  let v8 ← engine.joined s4 s5
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v8

/-- [nunatak::engine::{nunatak::engine::Deal}::sealed]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Deal.sealed
  (self : engine.Deal) (keys : engine.Keys) (for_first : Slice Std.U8)
  (dealt : Slice Std.U8) (for_second : Slice Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  let z ← engine.signing_tags keys self.plan self.sid true
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s := alloc.vec.Vec.deref v
  let v1 ← engine.joined for_first s
  let to_first ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let v2 ← engine.joined dealt for_second
  let proofs ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) proofs
  let s1 := alloc.vec.Vec.deref v3
  let z1 ← engine.signing_tags keys self.plan self.sid false
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z1
  let s2 := alloc.vec.Vec.deref v4
  let v5 ← engine.joined s1 s2
  let to_second ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v5
  let s3 ←
    lift (Array.to_slice
      (Array.make 14#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 100#u8,
        101#u8, 97#u8, 108#u8, 101#u8, 114#u8
        ]))
  let v6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) to_first
  let s4 := alloc.vec.Vec.deref v6
  let v7 ← engine.seal self.ka self.sid s3 0#u32 s4
  let s5 ←
    lift (Array.to_slice
      (Array.make 14#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 100#u8,
        101#u8, 97#u8, 108#u8, 101#u8, 114#u8
        ]))
  let v8 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) to_second
  let s6 := alloc.vec.Vec.deref v8
  let v9 ← engine.seal self.kb self.sid s5 0#u32 s6
  ok (v7, v9)

/-- [nunatak::engine::verifier_one]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.verifier_one_loop0.body
  (coins : engine.Coins) (iter : core.ops.range.RangeInclusive Std.Usize)
  (v1 : proof.First field.Gf256 Std.U8) (with_p : mldsa.keccak.Stream)
  (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.RangeInclusive Std.Usize) × (proof.First
    field.Gf256 Std.U8) × mldsa.keccak.Stream × Bool × Abort) ((proof.First
    field.Gf256 Std.U8) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, ok1, why))
  | some level =>
    if ok1
    then
      let c ← engine.Coins.at coins level
      let (step, v11, with_p1) ←
        proof.First.level field.Gf256.Insts.NunatakFieldFieldU8 v1 c with_p
      match step with
      | core.result.Result.Ok _ => ok (cont (iter1, v11, with_p1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, v11, with_p1, false, e))
    else ok (cont (iter1, v1, with_p, false, why))

/-- [nunatak::engine::verifier_one]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.verifier_one_loop0
  (iter : core.ops.range.RangeInclusive Std.Usize)
  (v1 : proof.First field.Gf256 Std.U8) (coins : engine.Coins)
  (with_p : mldsa.keccak.Stream) (ok1 : Bool) (why : Abort) :
  Result ((proof.First field.Gf256 Std.U8) × Bool × Abort)
  := do
  loop
    (fun (iter1, v11, with_p1, ok2, why1) => engine.verifier_one_loop0.body
      coins iter1 v11 with_p1 ok2 why1)
    (iter, v1, with_p, ok1, why)

/-- [nunatak::engine::verifier_one]: loop body 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.verifier_one_loop1.body
  (coins : engine.Coins) (delta : field.Gf256)
  (betas : alloc.vec.Vec field.Gf256) (iter : core.ops.range.Range Std.Usize)
  (tags1 : alloc.vec.Vec field.Gf256) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Gf256)) (alloc.vec.Vec field.Gf256))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags1)
  | some i =>
    let g ← engine.Coins.value coins i
    let g1 ← field.Gf256.Insts.NunatakFieldFieldU8.mul delta g
    let g2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Gf256)
        betas i
    let g3 ← field.Gf256.Insts.NunatakFieldFieldU8.add g1 g2
    let tags2 ← alloc.vec.Vec.push tags1 g3
    ok (cont (iter1, tags2))

/-- [nunatak::engine::verifier_one]: loop 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.verifier_one_loop1
  (iter : core.ops.range.Range Std.Usize) (coins : engine.Coins)
  (delta : field.Gf256) (betas : alloc.vec.Vec field.Gf256)
  (tags1 : alloc.vec.Vec field.Gf256) :
  Result (alloc.vec.Vec field.Gf256)
  := do
  loop
    (fun (iter1, tags2) => engine.verifier_one_loop1.body coins delta betas
      iter1 tags2)
    (iter, tags1)

/-- [nunatak::engine::verifier_one]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.verifier_one
  (own : Array Std.U8 32#usize) (other : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) (who : Bool) (plan : engine.Plan)
  (nonce : Option adder.Shares) (commit : adder.Shares) :
  Result (core.result.Result ((field.Gf256 × field.Gf256) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Gf256))) Abort)
  := do
  let i := alloc.vec.Vec.len plan.attempts
  let shape ← engine.lane_shape adder.Proof.First plan.fresh i
  let n_part ←
    match nonce with
    | none => ok none
    | some s => do
                let p ← adder.signer_dealer adder.Side.Nonce s
                ok (some p)
  let c_part ← adder.signer_dealer adder.Side.Commit commit
  let o ← core.option.Option.as_ref n_part
  let (u, l1) ← engine.tables o c_part
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) u
  let s := alloc.vec.Vec.deref v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) l1
  let s1 := alloc.vec.Vec.deref v1
  let r ← proof.First.new field.Gf256.Insts.NunatakFieldFieldU8 shape s s1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v2 ← engine.label (Rust.toStr "coins") who
    let s2 := alloc.vec.Vec.deref v2
    let coins ← engine.Coins.hidden other sid s2
    let v3 ← engine.label (Rust.toStr "proof") who
    let s3 := alloc.vec.Vec.deref v3
    let with_p ← hash.stream own sid s3 0#u32
    let iter ← core.ops.range.RangeInclusive.new 1#usize params.LEVELS
    let (v11, ok1, why) ←
      engine.verifier_one_loop0 iter val coins with_p true Abort.Proof
    if ok1
    then
      let g ← engine.Coins.last coins
      let r1 ← proof.First.finish field.Gf256.Insts.NunatakFieldFieldU8 v11 g
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let v4 ← engine.label (Rust.toStr "coin-keys") who
        let s4 := alloc.vec.Vec.deref v4
        let (delta, betas) ← engine.coin_keys own sid s4
        let tags1 := alloc.vec.Vec.with_capacity field.Gf256 params.LEVELS
        let tags2 ←
          engine.verifier_one_loop1
            { start := 0#usize, «end» := params.LEVELS } coins delta betas
            tags1
        let _ ←
          zeroize.Zeroize.Blanket.zeroize
            field.Gf256.Insts.ZeroizeDefaultIsZeroes delta
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            field.Gf256.Insts.ZeroizeDefaultIsZeroes) betas
        let z ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket field.Gf256.Insts.ZeroizeDefaultIsZeroes))
            tags2
        ok (core.result.Result.Ok (val1, z))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((field.Gf256 × field.Gf256) × (zeroize.Zeroizing (alloc.vec.Vec
          field.Gf256))) (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Err why)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((field.Gf256 × field.Gf256) × (zeroize.Zeroizing (alloc.vec.Vec
      field.Gf256))) (core.convert.FromSame Abort) residual

/-- [nunatak::engine::final_bytes]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.final_bytes_loop.body
  (tags1 : Slice field.Gf256) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let g ← Slice.index_usize tags1 i
    let out1 ← engine.put out g
    ok (cont (iter1, out1))

/-- [nunatak::engine::final_bytes]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.final_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (tags1 : Slice field.Gf256)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => engine.final_bytes_loop.body tags1 iter1 out1)
    (iter, out)

/-- [nunatak::engine::final_bytes]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.final_bytes
  (last : (field.Gf256 × field.Gf256)) (tags1 : Slice field.Gf256) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len tags1
  let i1 ← 2#usize + i
  let i2 ← engine.FIELD * i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let (g, g1) := last
  let out1 ← engine.put out g
  let out2 ← engine.put out1 g1
  let i3 := Slice.len tags1
  let out3 ←
    engine.final_bytes_loop { start := 0#usize, «end» := i3 } tags1 out2
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) out3

/-- [nunatak::engine::{nunatak::engine::Deal}::proof_parts]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Deal.proof_parts
  (self : engine.Deal) (views : engine.Views) (run : engine.DealerRun) :
  Result (core.result.Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) Abort)
  := do
  let o ← core.option.Option.as_ref views.n1
  let r ←
    engine.verifier_one self.ka self.kb self.sid true self.plan o views.c1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← core.option.Option.as_ref views.n2
    let r1 ←
      engine.verifier_one self.kb self.ka self.sid false self.plan o1 views.c2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s := alloc.vec.Vec.deref run.chain.digests
      let (p, z) := val1
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          field.Gf256.Insts.ZeroizeDefaultIsZeroes)) z
      let s1 := alloc.vec.Vec.deref v
      let z1 ← engine.final_bytes p s1
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z1
      let s2 := alloc.vec.Vec.deref v1
      let for_first ← engine.joined s s2
      let s3 := alloc.vec.Vec.deref run.levels
      let (p1, z2) := val
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          field.Gf256.Insts.ZeroizeDefaultIsZeroes)) z2
      let s4 := alloc.vec.Vec.deref v2
      let z3 ← engine.final_bytes p1 s4
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z3
      let s5 := alloc.vec.Vec.deref v3
      let for_second ← engine.joined s3 s5
      let z4 ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) for_first
      let z5 ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) for_second
      ok (core.result.Result.Ok (z4, z5))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing
        (alloc.vec.Vec Std.U8))) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing
      (alloc.vec.Vec Std.U8))) (core.convert.FromSame Abort) residual

/-- [nunatak::engine::{nunatak::engine::Deal}::own_proof]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Deal.own_proof
  (self : engine.Deal) (views : engine.Views) (dealt : Slice Std.U8) :
  Result (core.result.Result engine.DealerRun Abort)
  := do
  let nonce ← core.option.Option.as_ref self.nonce
  let o ← core.option.Option.as_ref views.n1
  let u_nonce ← engine.nonce_dealer_part nonce o false
  let u_commit ←
    adder.dealer_part adder.Side.Commit self.commit.ia self.commit.draw.carry
      views.c1 false
  let o1 ← core.option.Option.as_ref views.n2
  let v_nonce ← engine.nonce_dealer_part nonce o1 true
  let v_commit ←
    adder.dealer_part adder.Side.Commit self.commit.ib self.commit.dealt.carry
      views.c2 true
  let i := alloc.vec.Vec.len self.plan.attempts
  let shape ← engine.lane_shape adder.Proof.Dealer self.plan.fresh i
  let o2 ← core.option.Option.as_ref u_nonce
  let (u, _) ← engine.tables o2 u_commit
  let o3 ← core.option.Option.as_ref v_nonce
  let (v, _) ← engine.tables o3 v_commit
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) u
  let s := alloc.vec.Vec.deref v1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s1 := alloc.vec.Vec.deref v2
  let r ← proof.Prover.new field.Gf256.Insts.NunatakFieldFieldU8 shape s s1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s2 ←
      lift (Array.to_slice
        (Array.make 20#usize [
          110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 112#u8,
          114#u8, 111#u8, 111#u8, 102#u8, 45#u8, 100#u8, 101#u8, 97#u8, 108#u8,
          101#u8, 114#u8
          ]))
    let s3 ← hash.stream self.ka self.sid s2 0#u32
    let s4 ←
      lift (Array.to_slice
        (Array.make 20#usize [
          110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 112#u8,
          114#u8, 111#u8, 111#u8, 102#u8, 45#u8, 100#u8, 101#u8, 97#u8, 108#u8,
          101#u8, 114#u8
          ]))
    let s5 ← hash.stream self.kb self.sid s4 0#u32
    let c ← engine.Chain.new self.kb self.sid dealt
    ok (core.result.Result.Ok
      {
        prover := val,
        with_v1 := s3,
        with_v2 := s5,
        chain := c,
        levels := (alloc.vec.Vec.new Std.U8)
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      engine.DealerRun (core.convert.FromSame Abort) residual

/-- [nunatak::engine::{nunatak::engine::Deal}::views]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Deal.views (self : engine.Deal) : Result engine.Views := do
  let o ← core.option.Option.as_ref self.nonce
  let (n1, n2) ← engine.nonce_shares o
  let s ← engine.Dealing.first self.commit
  let s1 ← engine.Dealing.second self.commit
  ok { n1, n2, c1 := s, c2 := s1 }

/-- [nunatak::engine::nonce_dealing]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.nonce_dealing
  (ka : Array Std.U8 32#usize) (kb : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) (plan : engine.Plan) :
  Result (Option engine.Dealing)
  := do
  if plan.fresh = 0#usize
  then ok none
  else
    let ia ← engine.nonce_indices ka sid plan false
    let ib ← engine.nonce_indices kb sid plan false
    let d ← engine.dealing adder.Side.Nonce ka kb sid ia ib plan.fresh
    ok (some d)

/-- [nunatak::engine::{impl core::ops::drop::Drop for nunatak::engine::Deal}::drop]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Deal.Insts.CoreOpsDropDrop.drop
  (self : engine.Deal) : Result engine.Deal := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.ka
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.kb
  ok { self with ka := a, kb := a1 }

/-- [nunatak::engine::{nunatak::engine::Deal}::new]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Deal.new
  (keys : engine.Keys) (tagged : Slice Std.U8) :
  Result (core.result.Result engine.Deal Abort)
  := do
  let i := Slice.len tagged
  let i1 ← 2#usize * engine.REQUEST_TAG
  if i < i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 := Slice.len tagged
    let i3 ← 2#usize * engine.REQUEST_TAG
    let i4 ← i2 - i3
    let (rq, both) ← core.slice.Slice.split_at tagged i4
    let o ← engine.read_request keys.tr rq
    let r ← core.option.Option.ok_or o Abort.Malformed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (plan, _, _) := val
      if plan.roles.dealer != keys.party
      then ok (core.result.Result.Err Abort.Order)
      else
        let sid ← hash.sid rq
        let i5 ← Roles.a plan.roles
        let ka ← Array.index_usize keys.pair i5
        let i6 ← Roles.b plan.roles
        let kb ← Array.index_usize keys.pair i6
        let a ← engine.request_tag ka sid true
        let s ← lift (Array.to_slice a)
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) both
            { «end» := engine.REQUEST_TAG }
        let one ← engine.equal s s1
        let a1 ← engine.request_tag kb sid false
        let s2 ← lift (Array.to_slice a1)
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) both
            { start := engine.REQUEST_TAG }
        let two ← engine.equal s2 s3
        let b ← ct.open core.core.marker.CopyBool (one && two)
        if b
        then
          let nonce ← engine.nonce_dealing ka kb sid plan
          let ia ← engine.commit_indices ka sid keys.a plan none
          let ib ← engine.commit_indices kb sid keys.a plan none
          let i7 := alloc.vec.Vec.len plan.attempts
          let commit ← engine.dealing adder.Side.Commit ka kb sid ia ib i7
          ok (core.result.Result.Ok { plan, sid, ka, kb, nonce, commit })
        else ok (core.result.Result.Err Abort.Mac)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        engine.Deal (core.convert.FromSame Abort) residual

/-- [nunatak::engine::dealer]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.dealer
  (keys : engine.Keys) (tagged : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let r ← engine.Deal.new keys tagged
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← core.option.Option.as_ref val.nonce
    let dealt ← engine.dealt_bytes o val.commit
    let views ← engine.Deal.views val
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) dealt
    let s := alloc.vec.Vec.deref v
    let r1 ← engine.Deal.own_proof val views s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← engine.run_levels val1 val.sid
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r3 ← engine.Deal.proof_parts val views val2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (for_first, for_second) := val3
          let v1 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) for_first
          let s1 := alloc.vec.Vec.deref v1
          let v2 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) dealt
          let s2 := alloc.vec.Vec.deref v2
          let v3 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) for_second
          let s3 := alloc.vec.Vec.deref v3
          let p ← engine.Deal.sealed val keys s1 s2 s3
          ok (core.result.Result.Ok p)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
            (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [nunatak::engine::nonce_evaluator]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.nonce_evaluator
  (nonce : Option adder.Shares) (first : Bool) (common : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) (plan : engine.Plan) :
  Result (Option adder.Evaluator)
  := do
  match nonce with
  | none => ok none
  | some shares =>
    let p ← engine.nonce_indices common sid plan true
    let e ← adder.Evaluator.new adder.Side.Nonce first shares p
    ok (some e)

/-- [nunatak::engine::coin_of]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.coin_of
  (i : Std.Usize) (value : Slice Std.U8) (x : field.Gf256) :
  Result (proof.Coin field.Gf256)
  := do
  if i = 0#usize
  then
    let seed := Array.repeat 32#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut seed)
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s value
    let seed1 := to_slice_mut_back s1
    ok (proof.Coin.Weights seed1)
  else ok (proof.Coin.Point x)

/-- [nunatak::engine::w1_of]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.w1_of_loop.body
  (values : Slice Std.U32) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (w1 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w1)
  | some i =>
    let i1 ← t * params.COMMIT_LEN
    let i2 ← i1 + i
    let i3 ← Slice.index_usize values i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) w1
        i
    let i4 ← lift (UScalar.cast .U8 i3)
    let w11 := index_mut_back i4
    ok (cont (iter1, w11))

/-- [nunatak::engine::w1_of]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.w1_of_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (t : Std.Usize) (w1 : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, w11) => engine.w1_of_loop.body values t iter1 w11)
    (iter, w1)

/-- [nunatak::engine::w1_of]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.w1_of
  (values : Slice Std.U32) (t : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let w1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.COMMIT_LEN
  engine.w1_of_loop { start := 0#usize, «end» := params.COMMIT_LEN } values t
    w1

/-- [nunatak::engine::masked_of]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.masked_of_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (masked : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masked)
  | some t =>
    let v ← engine.w1_of values t
    let masked1 ← alloc.vec.Vec.push masked v
    ok (cont (iter1, masked1))

/-- [nunatak::engine::masked_of]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.masked_of_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (masked : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, masked1) => engine.masked_of_loop.body values iter1 masked1)
    (iter, masked)

/-- [nunatak::engine::masked_of]:
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.masked_of
  (values : Slice Std.U32) (count : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  engine.masked_of_loop { start := 0#usize, «end» := count } values
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [nunatak::engine::{impl core::ops::drop::Drop for nunatak::engine::Prepared}::drop]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Prepared.Insts.CoreOpsDropDrop.drop
  (self : engine.Prepared) : Result engine.Prepared := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.rounding
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.masked
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.tags
  ok { self with rounding := v, masked := v1, tags := v2 }

/-- [nunatak::engine::begin]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.begin
  (plan : engine.Plan) (n1 : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← engine.Plan.encode plan
  let s ← lift (Array.to_slice n1)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [nunatak::engine::read_begin]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.read_begin
  (message : Slice Std.U8) :
  Result (core.result.Result (engine.Plan × (Array Std.U8 32#usize)) Abort)
  := do
  let o ← engine.Plan.decode message 0#usize
  let r ← core.option.Option.ok_or o Abort.Malformed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (plan, «at») := val
    let i := Slice.len message
    let i1 ← «at» + 32#usize
    if i != i1
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let n1 := Array.repeat 32#usize 0#u8
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut n1)
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
          { start := «at» }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let n11 := to_slice_mut_back s2
      ok (core.result.Result.Ok (plan, n11))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (engine.Plan × (Array Std.U8 32#usize)) (core.convert.FromSame Abort)
      residual

/-- [nunatak::engine::wipe_coin]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.wipe_coin
  (coin : proof.Coin field.Gf256) : Result (proof.Coin field.Gf256) := do
  let sid := Array.repeat 64#usize 0#u8
  let digest := Array.repeat 64#usize 0#u8
  let sid1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) sid
  let digest1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) digest
  ok (proof.Coin.Oracle sid1 digest1)

/-- [nunatak::engine::{impl core::ops::drop::Drop for nunatak::engine::Signer}::drop]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.Insts.CoreOpsDropDrop.drop_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (proof.Coin field.Gf256)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (proof.Coin field.Gf256))) (alloc.vec.Vec (proof.Coin field.Gf256)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (c, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (proof.Coin field.Gf256)) v i
    let c1 ← engine.wipe_coin c
    let v1 := index_mut_back c1
    ok (cont (iter1, v1))

/-- [nunatak::engine::{impl core::ops::drop::Drop for nunatak::engine::Signer}::drop]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.Insts.CoreOpsDropDrop.drop_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (proof.Coin field.Gf256)) :
  Result (alloc.vec.Vec (proof.Coin field.Gf256))
  := do
  loop
    (fun (iter1, v1) => engine.Signer.Insts.CoreOpsDropDrop.drop_loop.body
      iter1 v1)
    (iter, v)

/-- [nunatak::engine::{impl core::ops::drop::Drop for nunatak::engine::Signer}::drop]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.Insts.CoreOpsDropDrop.drop
  (self : engine.Signer) : Result engine.Signer := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.common
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.old_rounding
  let (g, g1) := self.swap
  let g2 ←
    zeroize.Zeroize.Blanket.zeroize field.Gf256.Insts.ZeroizeDefaultIsZeroes g
  let g3 ←
    zeroize.Zeroize.Blanket.zeroize field.Gf256.Insts.ZeroizeDefaultIsZeroes g1
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.last
  let (g4, g5) := self.peer_final
  let g6 ←
    zeroize.Zeroize.Blanket.zeroize field.Gf256.Insts.ZeroizeDefaultIsZeroes g4
  let g7 ←
    zeroize.Zeroize.Blanket.zeroize field.Gf256.Insts.ZeroizeDefaultIsZeroes g5
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      field.Gf256.Insts.ZeroizeDefaultIsZeroes) self.shown_tags
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.tags
  let (g8, v3) := self.own_keys
  let g9 ←
    zeroize.Zeroize.Blanket.zeroize field.Gf256.Insts.ZeroizeDefaultIsZeroes g8
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      field.Gf256.Insts.ZeroizeDefaultIsZeroes) v3
  let v5 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.transcript
  let i := alloc.vec.Vec.len self.own_coins
  let v6 ←
    engine.Signer.Insts.CoreOpsDropDrop.drop_loop
      { start := 0#usize, «end» := i } self.own_coins
  ok
    {
      self
        with
        common := a,
        old_rounding := v,
        swap := (g2, g3),
        last := a1,
        peer_final := (g6, g7),
        shown_tags := v1,
        tags := v2,
        own_coins := v6,
        own_keys := (g9, v4),
        transcript := v5
    }

/-- [nunatak::engine::total]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.total (plan : engine.Plan) : Result Std.Usize := do
  let nonce ←
    if plan.fresh > 0#usize
    then adder.Side.openings adder.Side.Nonce
    else ok 0#usize
  let i ← adder.Side.openings adder.Side.Commit
  nonce + i

/-- [nunatak::engine::{nunatak::engine::Signer}::new]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.new
  (first : Bool) (keys : engine.Keys) (plan : engine.Plan)
  (sid : Array Std.U8 64#usize)
  (old_rounding : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (nonce : Option adder.Shares) (commit : adder.Shares) :
  Result engine.Signer
  := do
  let i ← engine.own_piece plan.roles first
  let own ← Array.index_usize keys.pair i
  let i1 ← Roles.c plan.roles
  let common ← Array.index_usize keys.pair i1
  let nonce1 ← engine.nonce_evaluator nonce first common sid plan
  let i2 := alloc.vec.Vec.len plan.attempts
  let shape ← engine.lane_shape adder.Proof.First plan.fresh i2
  let i3 ← adder.Side.openings adder.Side.Nonce
  let i4 ← engine.NONCE_WORDS
  let i5 ← plan.fresh * i4
  let p ← adder.Planes.zero i3 i5
  let i6 ← adder.Side.openings adder.Side.Commit
  let i7 := alloc.vec.Vec.len plan.attempts
  let i8 ← engine.COMMIT_WORDS
  let i9 ← i7 * i8
  let p1 ← adder.Planes.zero i6 i9
  let v ← engine.label (Rust.toStr "coin-keys") first
  let s := alloc.vec.Vec.deref v
  let p2 ← engine.coin_keys own sid s
  let v1 ← engine.label (Rust.toStr "coins") (¬ first)
  let s1 := alloc.vec.Vec.deref v1
  let c ← engine.Coins.hidden own sid s1
  let v2 ← engine.level_bytes shape
  let v3 ← engine.label (Rust.toStr "proof") first
  let s2 := alloc.vec.Vec.deref v3
  let s3 ← hash.stream own sid s2 0#u32
  let v4 ← engine.label (Rust.toStr "proof") first
  let s4 := alloc.vec.Vec.deref v4
  let s5 ← hash.stream common sid s4 0#u32
  let v5 ← engine.label (Rust.toStr "proof") (¬ first)
  let s6 := alloc.vec.Vec.deref v5
  let s7 ← hash.stream common sid s6 0#u32
  let m ← mldsa.ring.Matrix.Insts.CoreCloneClone.clone keys.a
  let g ← field.Gf256.Insts.NunatakFieldFieldU8.zero
  let g1 ← field.Gf256.Insts.NunatakFieldFieldU8.zero
  let a := Array.repeat 32#usize 0#u8
  let g2 ← field.Gf256.Insts.NunatakFieldFieldU8.zero
  let g3 ← field.Gf256.Insts.NunatakFieldFieldU8.zero
  let v6 := alloc.vec.Vec.with_capacity (proof.Coin field.Gf256) params.LEVELS
  ok
    {
      first,
      sid,
      plan,
      common,
      a := m,
      old_rounding,
      swap := (g, g1),
      last := a,
      swapped := false,
      peer_final := (g2, g3),
      shown_tags := (alloc.vec.Vec.new field.Gf256),
      tags := (alloc.vec.Vec.new Std.U8),
      nonce := nonce1,
      commit_held := (some { shares := commit }),
      commit := none,
      nonce_got := p,
      commit_got := p1,
      done := 0#usize,
      sent := 0#usize,
      prover := none,
      verifier := none,
      own_coins := v6,
      own_keys := p2,
      peer_coins := c,
      levels_sent := 0#usize,
      peer_levels := 0#usize,
      shown := 0#usize,
      level_sizes := v2,
      with_v1 := s3,
      with_v2 := s5,
      with_p := s7,
      peer_ok := false,
      transcript := (alloc.vec.Vec.new Std.U8),
      count_sent := 0#u32,
      count_got := 0#u32,
      ended := false,
      peer_ended := false,
      failed := false
    }

/-- [nunatak::engine::{nunatak::engine::Signer}::roundings]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.roundings_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v i
    let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v1
    let all1 ← alloc.vec.Vec.push all v2
    ok (cont (iter1, all1))

/-- [nunatak::engine::{nunatak::engine::Signer}::roundings]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.roundings_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, all1) => engine.Signer.roundings_loop0.body v iter1 all1)
    (iter, all)

/-- [nunatak::engine::{nunatak::engine::Signer}::roundings]: loop body 2:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.roundings_loop1_loop0.body
  (values : alloc.vec.Vec Std.U32) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (g : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some i =>
    let i1 ← j * params.NONCE_LEN
    let i2 ← i1 + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) g
        i
    let i4 ← lift (UScalar.cast .U8 i3)
    let g1 := index_mut_back i4
    ok (cont (iter1, g1))

/-- [nunatak::engine::{nunatak::engine::Signer}::roundings]: loop 2:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.roundings_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32)
  (j : Std.Usize) (g : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, g1) => engine.Signer.roundings_loop1_loop0.body values j iter1
      g1)
    (iter, g)

/-- [nunatak::engine::{nunatak::engine::Signer}::roundings]: loop body 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.roundings_loop1.body
  (values : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let g ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.NONCE_LEN
    let g1 ←
      engine.Signer.roundings_loop1_loop0
        { start := 0#usize, «end» := params.NONCE_LEN } values j g
    let all1 ← alloc.vec.Vec.push all g1
    ok (cont (iter1, all1))

/-- [nunatak::engine::{nunatak::engine::Signer}::roundings]: loop 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.roundings_loop1
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (values : alloc.vec.Vec Std.U32)
  :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, all1) => engine.Signer.roundings_loop1.body values iter1 all1)
    (iter, all)

/-- [nunatak::engine::{nunatak::engine::Signer}::roundings]: loop body 3:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.roundings_loop2.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v i
    let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v1
    let all1 ← alloc.vec.Vec.push all v2
    ok (cont (iter1, all1))

/-- [nunatak::engine::{nunatak::engine::Signer}::roundings]: loop 3:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.roundings_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, all1) => engine.Signer.roundings_loop2.body v iter1 all1)
    (iter, all)

/-- [nunatak::engine::{nunatak::engine::Signer}::roundings]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.roundings
  (self : engine.Signer) : Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) := do
  match self.nonce with
  | none =>
    let i := alloc.vec.Vec.len self.old_rounding
    engine.Signer.roundings_loop0 { start := 0#usize, «end» := i }
      self.old_rounding (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
  | some e =>
    let p ← adder.Evaluator.output e
    let values ← adder.Planes.unslice p
    let all ←
      engine.Signer.roundings_loop1
        { start := 0#usize, «end» := self.plan.fresh } (alloc.vec.Vec.new
        (alloc.vec.Vec Std.U8)) values
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) values
    let i := alloc.vec.Vec.len self.old_rounding
    engine.Signer.roundings_loop2 { start := 0#usize, «end» := i }
      self.old_rounding all

/-- [nunatak::engine::{nunatak::engine::Signer}::start_commit]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.start_commit
  (self : engine.Signer) :
  Result ((core.result.Result Unit Abort) × engine.Signer)
  := do
  let (o, o1) := core.option.Option.take self.commit_held
  let r ← core.option.Option.ok_or o Abort.Order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← engine.Signer.roundings { self with commit_held := o1 }
    let g ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes))) v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) g
    let s := alloc.vec.Vec.deref v1
    let r1 ←
      engine.commit_indices self.common self.sid self.a self.plan (some s)
    let e ← adder.Evaluator.new adder.Side.Commit self.first val.shares r1
    ok (core.result.Result.Ok (),
      { self with commit_held := o1, commit := (some e) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, { self with commit_held := o1 })

/-- [nunatak::engine::{nunatak::engine::Signer}::on_commit]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.on_commit
  (self : engine.Signer) :
  Result ((core.result.Result Bool Abort) × engine.Signer)
  := do
  let (o, nonce_done) ←
    match self.nonce with
    | none => ok (none, true)
    | some e =>
      do
      let i ← adder.Evaluator.impl.done e
      let i1 ← adder.Side.openings adder.Side.Nonce
      ok (self.nonce, decide (i = i1))
  if nonce_done
  then
    let b := core.option.Option.is_none self.commit
    if b
    then
      let (r, self1) ← engine.Signer.start_commit { self with nonce := o }
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok true, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Bool (core.convert.FromSame Abort) residual
        ok (r1, self1)
    else ok (core.result.Result.Ok true, { self with nonce := o })
  else ok (core.result.Result.Ok false, { self with nonce := o })

/-- [nunatak::engine::share_of]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.share_of
  (side : Option adder.Evaluator) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) Abort)
  := do
  match side with
  | none => ok (core.result.Result.Err Abort.Order)
  | some e => let v ← adder.Evaluator.share e
              ok (core.result.Result.Ok v)

/-- [nunatak::engine::{nunatak::engine::Signer}::share]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.share
  (self : engine.Signer) :
  Result ((core.result.Result (alloc.vec.Vec Std.U64) Abort) × engine.Signer)
  := do
  let (r, self1) ← engine.Signer.on_commit self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val
    then let r1 ← engine.share_of self1.commit
         ok (r1, self1)
    else let r1 ← engine.share_of self1.nonce
         ok (r1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U64) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [nunatak::engine::words_of]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.words_of
  (side : Option adder.Evaluator) :
  Result (core.result.Result Std.Usize Abort)
  := do
  match side with
  | none => ok (core.result.Result.Err Abort.Order)
  | some e =>
    let p ← adder.Evaluator.impl.r e
    ok (core.result.Result.Ok p.words)

/-- [nunatak::engine::{nunatak::engine::Signer}::words]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.words
  (self : engine.Signer) :
  Result ((core.result.Result Std.Usize Abort) × engine.Signer)
  := do
  let (r, self1) ← engine.Signer.on_commit self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val
    then let r1 ← engine.words_of self1.commit
         ok (r1, self1)
    else let r1 ← engine.words_of self1.nonce
         ok (r1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [nunatak::engine::open_side]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.open_side
  (side : Option adder.Evaluator) (half : Slice Std.U64) :
  Result ((core.result.Result Unit Abort) × (Option adder.Evaluator))
  := do
  let (side1, done1) ←
    match side with
    | none => ok (none, false)
    | some e =>
      do
      let (done2, e1) ← adder.Evaluator.open e half
      ok (some e1, done2)
  if done1
  then ok (core.result.Result.Ok (), side1)
  else ok (core.result.Result.Err Abort.Order, side1)

/-- [nunatak::engine::{nunatak::engine::Signer}::open]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.open
  (self : engine.Signer) (half : Slice Std.U64) :
  Result ((core.result.Result Unit Abort) × engine.Signer)
  := do
  let (r, self1) ← engine.Signer.on_commit self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val
    then
      let (r1, o) ← engine.open_side self1.commit half
      ok (r1, { self1 with commit := o })
    else
      let (r1, o) ← engine.open_side self1.nonce half
      ok (r1, { self1 with nonce := o })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [nunatak::engine::first_nonce]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.first_nonce
  (ka : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (plan : engine.Plan) :
  Result ((Option adder.Shares) × (alloc.vec.Vec adder.Part))
  := do
  if plan.fresh = 0#usize
  then ok (none, alloc.vec.Vec.new adder.Part)
  else
    let ia ← engine.nonce_indices ka sid plan false
    let draw1 ← engine.first_draws ka sid adder.Side.Nonce plan.fresh
    let shares ← adder.Shares.first adder.Side.Nonce ia draw1
    let p ← adder.dealer_part adder.Side.Nonce ia draw1.carry shares false
    let u ← alloc.vec.Vec.push (alloc.vec.Vec.new adder.Part) p
    ok (some shares, u)

/-- [nunatak::engine::{nunatak::engine::Signer}::write_level]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.write_level
  (self : engine.Signer) (body : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit Abort) × engine.Signer × (alloc.vec.Vec
    Std.U8))
  := do
  let b := core.option.Option.is_some self.prover
  let ready : Bool ←
    if b
    then
      do
      let i ← engine.total self.plan
      if self.sent = i
      then
        if self.levels_sent < params.LEVELS
        then
          let i1 := alloc.vec.Vec.len self.own_coins
          ok (i1 > self.levels_sent)
        else ok false
      else ok false
    else ok false
  let i ← lift (UScalar.cast_fromBool .U8 ready)
  let body1 ← alloc.vec.Vec.push body i
  if ready
  then
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (proof.Coin
        field.Gf256)) self.own_coins self.levels_sent
    match c with
    | proof.Coin.Weights _ =>
      let (o, o1) := core.option.Option.take self.prover
      let r ← core.option.Option.ok_or o Abort.Order
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (level, prover, s, s1) ←
          proof.Prover.level field.Gf256.Insts.NunatakFieldFieldU8 val c
            self.with_v1 self.with_v2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch level
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let z ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val1
          let v ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) z
          let s2 := alloc.vec.Vec.deref v
          let body2 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body1 s2
          let i1 ← self.levels_sent + 1#usize
          ok (core.result.Result.Ok (),
            {
              self
                with
                prover := (some prover),
                levels_sent := i1,
                with_v1 := s,
                with_v2 := s1
            }, body2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r1,
            { self with prover := (some prover), with_v1 := s, with_v2 := s1 },
            body1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r1, { self with prover := o1 }, body1)
    | proof.Coin.Oracle _ _ =>
      ok (core.result.Result.Err Abort.Malformed, self, body1)
    | proof.Coin.Point _ =>
      let (o, o1) := core.option.Option.take self.prover
      let r ← core.option.Option.ok_or o Abort.Order
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (level, prover, s, s1) ←
          proof.Prover.level field.Gf256.Insts.NunatakFieldFieldU8 val c
            self.with_v1 self.with_v2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch level
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let z ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val1
          let v ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) z
          let s2 := alloc.vec.Vec.deref v
          let body2 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body1 s2
          let i1 ← self.levels_sent + 1#usize
          ok (core.result.Result.Ok (),
            {
              self
                with
                prover := (some prover),
                levels_sent := i1,
                with_v1 := s,
                with_v2 := s1
            }, body2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r1,
            { self with prover := (some prover), with_v1 := s, with_v2 := s1 },
            body1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r1, { self with prover := o1 }, body1)
  else ok (core.result.Result.Ok (), self, body1)

/-- [nunatak::engine::{nunatak::engine::Signer}::write_coin]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.write_coin
  (self : engine.Signer) (body : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit Abort) × engine.Signer × (alloc.vec.Vec
    Std.U8))
  := do
  let ready : Bool ←
    if self.shown < params.LEVELS
    then
      if self.shown = 0#usize
      then do
           let i ← engine.total self.plan
           ok (self.done = i)
      else ok (self.peer_levels >= self.shown)
    else ok false
  let i ← lift (UScalar.cast_fromBool .U8 ready)
  let body1 ← alloc.vec.Vec.push body i
  if ready
  then
    let i1 ← self.shown + 1#usize
    let c ← engine.Coins.at self.peer_coins i1
    let r ← engine.coin_bytes c
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s ← lift (Array.to_slice val)
      let body2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body1 s
      let g ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Gf256)
          self.shown_tags self.shown
      let body3 ← engine.put body2 g
      let i2 ← self.shown + 1#usize
      ok (core.result.Result.Ok (), { self with shown := i2 }, body3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, self, body1)
  else ok (core.result.Result.Ok (), self, body1)

/-- [nunatak::engine::{nunatak::engine::Signer}::write_proofs]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.write_proofs
  (self : engine.Signer) (body : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit Abort) × engine.Signer × (alloc.vec.Vec
    Std.U8))
  := do
  let (r, self1, body1) ← engine.Signer.write_coin self body
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    engine.Signer.write_level self1 body1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self1, body1)

/-- [nunatak::engine::{nunatak::engine::Signer}::room]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.room_loop.body
  (mine : Slice (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (room : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done room)
  | some i =>
    let v ← Slice.index_usize mine i
    let i1 := alloc.vec.Vec.len v
    let i2 ← 8#usize * i1
    let room1 ← room + i2
    ok (cont (iter1, room1))

/-- [nunatak::engine::{nunatak::engine::Signer}::room]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.room_loop
  (iter : core.ops.range.Range Std.Usize)
  (mine : Slice (alloc.vec.Vec Std.U64)) (room : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, room1) => engine.Signer.room_loop.body mine iter1 room1)
    (iter, room)

/-- [nunatak::engine::{nunatak::engine::Signer}::room]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.room
  (self : engine.Signer) (mine : Slice (alloc.vec.Vec Std.U64)) :
  Result Std.Usize
  := do
  let i ← 3#usize * engine.FIELD
  let i1 ← 5#usize + i
  let i2 ← 2#usize * engine.FIELD
  let i3 ← i1 + i2
  let i4 ← 2#usize * 32#usize
  let room ← i3 + i4
  let i5 := Slice.len mine
  let room1 ←
    engine.Signer.room_loop { start := 0#usize, «end» := i5 } mine room
  if self.levels_sent < params.LEVELS
  then
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.level_sizes self.levels_sent
    room1 + i6
  else ok room1

/-- [nunatak::engine::{nunatak::engine::Signer}::half]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.half
  (self : engine.Signer) :
  Result ((core.result.Result (alloc.vec.Vec Std.U64) Abort) × engine.Signer)
  := do
  let (r, self1) ← engine.Signer.share self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U64) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [nunatak::engine::exchange_key]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.exchange_key
  (common : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let key := Array.repeat 32#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 101#u8,
        120#u8, 99#u8, 104#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 109#u8,
        97#u8, 99#u8
        ]))
  let s1 ← hash.stream common sid s 0#u32
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut key)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  let key1 := to_slice_mut_back s3
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) key1

/-- [nunatak::engine::{nunatak::engine::Signer}::write]: loop body 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.write_loop0_loop0.body
  (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (body : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done body)
  | some w =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) mine i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v w
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let body1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body s
    ok (cont (iter1, body1))

/-- [nunatak::engine::{nunatak::engine::Signer}::write]: loop 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.write_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (body : alloc.vec.Vec Std.U8)
  (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, body1) => engine.Signer.write_loop0_loop0.body mine i iter1
      body1)
    (iter, body)

/-- [nunatak::engine::{nunatak::engine::Signer}::write]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.write_loop0.body
  (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (body : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done body)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) mine i
    let i1 := alloc.vec.Vec.len v
    let body1 ←
      engine.Signer.write_loop0_loop0 { start := 0#usize, «end» := i1 } mine
        body i
    ok (cont (iter1, body1))

/-- [nunatak::engine::{nunatak::engine::Signer}::write]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.write_loop0
  (iter : core.ops.range.Range Std.Usize)
  (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (body : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, body1) => engine.Signer.write_loop0.body mine iter1 body1)
    (iter, body)

/-- [nunatak::engine::{nunatak::engine::Signer}::write]: loop body 3:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.write_loop1_loop0.body
  (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (body : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done body)
  | some w =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) mine i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v w
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let body1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body s
    ok (cont (iter1, body1))

/-- [nunatak::engine::{nunatak::engine::Signer}::write]: loop 3:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.write_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (body : alloc.vec.Vec Std.U8)
  (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, body1) => engine.Signer.write_loop1_loop0.body mine i iter1
      body1)
    (iter, body)

/-- [nunatak::engine::{nunatak::engine::Signer}::write]: loop body 2:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.write_loop1.body
  (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (body : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done body)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) mine i
    let i1 := alloc.vec.Vec.len v
    let body1 ←
      engine.Signer.write_loop1_loop0 { start := 0#usize, «end» := i1 } mine
        body i
    ok (cont (iter1, body1))

/-- [nunatak::engine::{nunatak::engine::Signer}::write]: loop 2:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.write_loop1
  (iter : core.ops.range.Range Std.Usize)
  (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (body : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, body1) => engine.Signer.write_loop1.body mine iter1 body1)
    (iter, body)

/-- [nunatak::engine::{nunatak::engine::Signer}::write]: loop body 5:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.write_loop2_loop0.body
  (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (body : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done body)
  | some w =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) mine i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v w
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let body1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body s
    ok (cont (iter1, body1))

/-- [nunatak::engine::{nunatak::engine::Signer}::write]: loop 5:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.write_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (body : alloc.vec.Vec Std.U8)
  (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, body1) => engine.Signer.write_loop2_loop0.body mine i iter1
      body1)
    (iter, body)

/-- [nunatak::engine::{nunatak::engine::Signer}::write]: loop body 4:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.write_loop2.body
  (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (body : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done body)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) mine i
    let i1 := alloc.vec.Vec.len v
    let body1 ←
      engine.Signer.write_loop2_loop0 { start := 0#usize, «end» := i1 } mine
        body i
    ok (cont (iter1, body1))

/-- [nunatak::engine::{nunatak::engine::Signer}::write]: loop 4:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.write_loop2
  (iter : core.ops.range.Range Std.Usize)
  (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (body : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, body1) => engine.Signer.write_loop2.body mine iter1 body1)
    (iter, body)

/-- [nunatak::engine::{nunatak::engine::Signer}::write]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.write
  (self : engine.Signer) (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × engine.Signer ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let i ← engine.total self.plan
  if self.done < i
  then
    if self.sent = self.done
    then
      let (r, self1) ← engine.Signer.half self
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let mine1 ← alloc.vec.Vec.push mine val
        let i1 ← self1.sent + 1#usize
        let s := alloc.vec.Vec.deref mine1
        let i2 ← engine.Signer.room { self1 with sent := i1 } s
        let body := alloc.vec.Vec.with_capacity Std.U8 i2
        let i3 ← lift (UScalar.cast_fromBool .U8 (self1.count_sent = 0#u32))
        let body1 ← alloc.vec.Vec.push body i3
        let (p, first_message, body2) ←
          if self1.count_sent = 0#u32
          then
            do
            let s1 ← lift (Array.to_slice self1.last)
            let body3 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body1 s1
            let (g, g1) := self1.swap
            let body4 ← engine.put body3 g
            let body5 ← engine.put body4 g1
            ok (self1.swap, true, body5)
          else ok (self1.swap, false, body1)
        let i4 := alloc.vec.Vec.len mine1
        let i5 ← lift (UScalar.cast .U8 i4)
        let body3 ← alloc.vec.Vec.push body2 i5
        let i6 := alloc.vec.Vec.len mine1
        let body4 ←
          engine.Signer.write_loop0 { start := 0#usize, «end» := i6 } mine1
            body3
        let (r1, self2, body5) ←
          engine.Signer.write_proofs { self1 with swap := p, sent := i1 } body4
        match r1 with
        | core.result.Result.Ok _ =>
          let (b, b1, body6, «end») ←
            if self2.ended
            then ok (self2.peer_ok, true, body5, false)
            else
              do
              let (b2, v, b3) ←
                if self2.levels_sent = params.LEVELS
                then
                  if self2.peer_levels = params.LEVELS
                  then
                    do
                    let (b4, b5) ←
                      if self2.peer_ok
                      then ok (true, self2.swapped)
                      else ok (false, false)
                    ok (b4, body5, b5)
                  else ok (self2.peer_ok, body5, false)
                else ok (self2.peer_ok, body5, false)
              ok (b2, false, v, b3)
          let i7 ← lift (UScalar.cast_fromBool .U8 «end»)
          let body7 ← alloc.vec.Vec.push body6 i7
          let (b2, body8) ←
            if «end»
            then
              do
              let s1 := alloc.vec.Vec.deref self2.transcript
              let s2 := alloc.vec.Vec.deref body7
              let v ← engine.joined s1 s2
              let data ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
              let z ← engine.exchange_key self2.common self2.sid
              let a ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) z
              let v1 ← engine.label (Rust.toStr "end") self2.first
              let s3 := alloc.vec.Vec.deref v1
              let v2 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) data
              let s4 := alloc.vec.Vec.deref v2
              let a1 ← hash.mac a s3 s4
              let s5 ← lift (Array.to_slice a1)
              let body9 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body7 s5
              ok (true, body9)
            else ok (b1, body7)
          let i8 := alloc.vec.Vec.len body8
          if i8 = 5#usize
          then
            if first_message
            then
              let s1 := alloc.vec.Vec.deref self2.transcript
              let «name» ← hash.pad_name self2.sid s1
              let s2 := alloc.vec.Vec.deref body8
              let v ← engine.append self2.transcript s2
              let z ← engine.exchange_key self2.common self2.sid
              let a ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) z
              let v1 ← engine.label (Rust.toStr "body") self2.first
              let s3 := alloc.vec.Vec.deref v1
              let s4 := alloc.vec.Vec.deref v
              let a1 ← hash.mac a s3 s4
              let s5 ← lift (Array.to_slice a1)
              let body9 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body8 s5
              let v2 ← engine.label (Rust.toStr "pad") self2.first
              let s6 := alloc.vec.Vec.deref v2
              let (s7, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut body9)
              let s8 ← engine.pad self2.common «name» s6 self2.count_sent s7
              let i9 ← self2.count_sent + 1#u32
              let body10 := deref_mut_back s8
              ok (core.result.Result.Ok body10,
                {
                  self2
                    with
                    peer_ok := b,
                    transcript := v,
                    count_sent := i9,
                    ended := b2
                }, mine1)
            else
              ok (core.result.Result.Ok body8,
                { self2 with peer_ok := b, ended := b2 }, mine1)
          else
            let s1 := alloc.vec.Vec.deref self2.transcript
            let «name» ← hash.pad_name self2.sid s1
            let s2 := alloc.vec.Vec.deref body8
            let v ← engine.append self2.transcript s2
            let z ← engine.exchange_key self2.common self2.sid
            let a ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) z
            let v1 ← engine.label (Rust.toStr "body") self2.first
            let s3 := alloc.vec.Vec.deref v1
            let s4 := alloc.vec.Vec.deref v
            let a1 ← hash.mac a s3 s4
            let s5 ← lift (Array.to_slice a1)
            let body9 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body8 s5
            let v2 ← engine.label (Rust.toStr "pad") self2.first
            let s6 := alloc.vec.Vec.deref v2
            let (s7, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut body9)
            let s8 ← engine.pad self2.common «name» s6 self2.count_sent s7
            let i9 ← self2.count_sent + 1#u32
            let body10 := deref_mut_back s8
            ok (core.result.Result.Ok body10,
              {
                self2
                  with
                  peer_ok := b, transcript := v, count_sent := i9, ended := b2
              }, mine1)
        | core.result.Result.Err e =>
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes) body5
          ok (core.result.Result.Err e, self2, mine1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r1, self1, mine)
    else
      let s := alloc.vec.Vec.deref mine
      let i1 ← engine.Signer.room self s
      let body := alloc.vec.Vec.with_capacity Std.U8 i1
      let i2 ← lift (UScalar.cast_fromBool .U8 (self.count_sent = 0#u32))
      let body1 ← alloc.vec.Vec.push body i2
      let (p, first_message, body2) ←
        if self.count_sent = 0#u32
        then
          do
          let s1 ← lift (Array.to_slice self.last)
          let body3 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body1 s1
          let (g, g1) := self.swap
          let body4 ← engine.put body3 g
          let body5 ← engine.put body4 g1
          ok (self.swap, true, body5)
        else ok (self.swap, false, body1)
      let i3 := alloc.vec.Vec.len mine
      let i4 ← lift (UScalar.cast .U8 i3)
      let body3 ← alloc.vec.Vec.push body2 i4
      let i5 := alloc.vec.Vec.len mine
      let body4 ←
        engine.Signer.write_loop1 { start := 0#usize, «end» := i5 } mine body3
      let (r, self1, body5) ←
        engine.Signer.write_proofs { self with swap := p } body4
      match r with
      | core.result.Result.Ok _ =>
        let (b, b1, body6, «end») ←
          if self1.ended
          then ok (self1.peer_ok, true, body5, false)
          else
            do
            let (b2, v, b3) ←
              if self1.levels_sent = params.LEVELS
              then
                if self1.peer_levels = params.LEVELS
                then
                  do
                  let (b4, b5) ←
                    if self1.peer_ok
                    then ok (true, self1.swapped)
                    else ok (false, false)
                  ok (b4, body5, b5)
                else ok (self1.peer_ok, body5, false)
              else ok (self1.peer_ok, body5, false)
            ok (b2, false, v, b3)
        let i6 ← lift (UScalar.cast_fromBool .U8 «end»)
        let body7 ← alloc.vec.Vec.push body6 i6
        let (b2, body8) ←
          if «end»
          then
            do
            let s1 := alloc.vec.Vec.deref self1.transcript
            let s2 := alloc.vec.Vec.deref body7
            let v ← engine.joined s1 s2
            let data ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
            let z ← engine.exchange_key self1.common self1.sid
            let a ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) z
            let v1 ← engine.label (Rust.toStr "end") self1.first
            let s3 := alloc.vec.Vec.deref v1
            let v2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) data
            let s4 := alloc.vec.Vec.deref v2
            let a1 ← hash.mac a s3 s4
            let s5 ← lift (Array.to_slice a1)
            let body9 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body7 s5
            ok (true, body9)
          else ok (b1, body7)
        let i7 := alloc.vec.Vec.len body8
        if i7 = 5#usize
        then
          if first_message
          then
            let s1 := alloc.vec.Vec.deref self1.transcript
            let «name» ← hash.pad_name self1.sid s1
            let s2 := alloc.vec.Vec.deref body8
            let v ← engine.append self1.transcript s2
            let z ← engine.exchange_key self1.common self1.sid
            let a ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) z
            let v1 ← engine.label (Rust.toStr "body") self1.first
            let s3 := alloc.vec.Vec.deref v1
            let s4 := alloc.vec.Vec.deref v
            let a1 ← hash.mac a s3 s4
            let s5 ← lift (Array.to_slice a1)
            let body9 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body8 s5
            let v2 ← engine.label (Rust.toStr "pad") self1.first
            let s6 := alloc.vec.Vec.deref v2
            let (s7, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut body9)
            let s8 ← engine.pad self1.common «name» s6 self1.count_sent s7
            let i8 ← self1.count_sent + 1#u32
            let body10 := deref_mut_back s8
            ok (core.result.Result.Ok body10,
              {
                self1
                  with
                  peer_ok := b, transcript := v, count_sent := i8, ended := b2
              }, mine)
          else
            ok (core.result.Result.Ok body8,
              { self1 with peer_ok := b, ended := b2 }, mine)
        else
          let s1 := alloc.vec.Vec.deref self1.transcript
          let «name» ← hash.pad_name self1.sid s1
          let s2 := alloc.vec.Vec.deref body8
          let v ← engine.append self1.transcript s2
          let z ← engine.exchange_key self1.common self1.sid
          let a ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) z
          let v1 ← engine.label (Rust.toStr "body") self1.first
          let s3 := alloc.vec.Vec.deref v1
          let s4 := alloc.vec.Vec.deref v
          let a1 ← hash.mac a s3 s4
          let s5 ← lift (Array.to_slice a1)
          let body9 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body8 s5
          let v2 ← engine.label (Rust.toStr "pad") self1.first
          let s6 := alloc.vec.Vec.deref v2
          let (s7, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut body9)
          let s8 ← engine.pad self1.common «name» s6 self1.count_sent s7
          let i8 ← self1.count_sent + 1#u32
          let body10 := deref_mut_back s8
          ok (core.result.Result.Ok body10,
            {
              self1
                with
                peer_ok := b, transcript := v, count_sent := i8, ended := b2
            }, mine)
      | core.result.Result.Err e =>
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) body5
        ok (core.result.Result.Err e, self1, mine)
  else
    let s := alloc.vec.Vec.deref mine
    let i1 ← engine.Signer.room self s
    let body := alloc.vec.Vec.with_capacity Std.U8 i1
    let i2 ← lift (UScalar.cast_fromBool .U8 (self.count_sent = 0#u32))
    let body1 ← alloc.vec.Vec.push body i2
    let (p, first_message, body2) ←
      if self.count_sent = 0#u32
      then
        do
        let s1 ← lift (Array.to_slice self.last)
        let body3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body1 s1
        let (g, g1) := self.swap
        let body4 ← engine.put body3 g
        let body5 ← engine.put body4 g1
        ok (self.swap, true, body5)
      else ok (self.swap, false, body1)
    let i3 := alloc.vec.Vec.len mine
    let i4 ← lift (UScalar.cast .U8 i3)
    let body3 ← alloc.vec.Vec.push body2 i4
    let i5 := alloc.vec.Vec.len mine
    let body4 ←
      engine.Signer.write_loop2 { start := 0#usize, «end» := i5 } mine body3
    let (r, self1, body5) ←
      engine.Signer.write_proofs { self with swap := p } body4
    match r with
    | core.result.Result.Ok _ =>
      let (b, b1, body6, «end») ←
        if self1.ended
        then ok (self1.peer_ok, true, body5, false)
        else
          do
          let (b2, v, b3) ←
            if self1.levels_sent = params.LEVELS
            then
              if self1.peer_levels = params.LEVELS
              then
                do
                let (b4, b5) ←
                  if self1.peer_ok
                  then ok (true, self1.swapped)
                  else ok (false, false)
                ok (b4, body5, b5)
              else ok (self1.peer_ok, body5, false)
            else ok (self1.peer_ok, body5, false)
          ok (b2, false, v, b3)
      let i6 ← lift (UScalar.cast_fromBool .U8 «end»)
      let body7 ← alloc.vec.Vec.push body6 i6
      let (b2, body8) ←
        if «end»
        then
          do
          let s1 := alloc.vec.Vec.deref self1.transcript
          let s2 := alloc.vec.Vec.deref body7
          let v ← engine.joined s1 s2
          let data ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
          let z ← engine.exchange_key self1.common self1.sid
          let a ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) z
          let v1 ← engine.label (Rust.toStr "end") self1.first
          let s3 := alloc.vec.Vec.deref v1
          let v2 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) data
          let s4 := alloc.vec.Vec.deref v2
          let a1 ← hash.mac a s3 s4
          let s5 ← lift (Array.to_slice a1)
          let body9 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body7 s5
          ok (true, body9)
        else ok (b1, body7)
      let i7 := alloc.vec.Vec.len body8
      if i7 = 5#usize
      then
        if first_message
        then
          let s1 := alloc.vec.Vec.deref self1.transcript
          let «name» ← hash.pad_name self1.sid s1
          let s2 := alloc.vec.Vec.deref body8
          let v ← engine.append self1.transcript s2
          let z ← engine.exchange_key self1.common self1.sid
          let a ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) z
          let v1 ← engine.label (Rust.toStr "body") self1.first
          let s3 := alloc.vec.Vec.deref v1
          let s4 := alloc.vec.Vec.deref v
          let a1 ← hash.mac a s3 s4
          let s5 ← lift (Array.to_slice a1)
          let body9 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body8 s5
          let v2 ← engine.label (Rust.toStr "pad") self1.first
          let s6 := alloc.vec.Vec.deref v2
          let (s7, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut body9)
          let s8 ← engine.pad self1.common «name» s6 self1.count_sent s7
          let i8 ← self1.count_sent + 1#u32
          let body10 := deref_mut_back s8
          ok (core.result.Result.Ok body10,
            {
              self1
                with
                peer_ok := b, transcript := v, count_sent := i8, ended := b2
            }, mine)
        else
          ok (core.result.Result.Ok body8,
            { self1 with peer_ok := b, ended := b2 }, mine)
      else
        let s1 := alloc.vec.Vec.deref self1.transcript
        let «name» ← hash.pad_name self1.sid s1
        let s2 := alloc.vec.Vec.deref body8
        let v ← engine.append self1.transcript s2
        let z ← engine.exchange_key self1.common self1.sid
        let a ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let v1 ← engine.label (Rust.toStr "body") self1.first
        let s3 := alloc.vec.Vec.deref v1
        let s4 := alloc.vec.Vec.deref v
        let a1 ← hash.mac a s3 s4
        let s5 ← lift (Array.to_slice a1)
        let body9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body8 s5
        let v2 ← engine.label (Rust.toStr "pad") self1.first
        let s6 := alloc.vec.Vec.deref v2
        let (s7, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut body9)
        let s8 ← engine.pad self1.common «name» s6 self1.count_sent s7
        let i8 ← self1.count_sent + 1#u32
        let body10 := deref_mut_back s8
        ok (core.result.Result.Ok body10,
          {
            self1
              with
              peer_ok := b, transcript := v, count_sent := i8, ended := b2
          }, mine)
    | core.result.Result.Err e =>
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) body5
      ok (core.result.Result.Err e, self1, mine)

/-- [nunatak::engine::check_tags]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.check_tags_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    let i ← tags.TAG_BYTES
    let i1 ← k * i
    let o1 ← tags.decode bytes i1
    let b := core.option.Option.is_some o1
    ok (cont (iter1, all && b))

/-- [nunatak::engine::check_tags]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.check_tags_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => engine.check_tags_loop0.body bytes iter1 all1)
    (iter, all)

/-- [nunatak::engine::check_tags]: loop body 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.check_tags_loop1.body
  (bytes : Slice Std.U8) (keys : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some t =>
    let i ← t * each
    let i1 ← keys + i
    let «at» ← i1 + tags.FIELD_BYTES
    let o1 ← tags.decode bytes «at»
    let b := core.option.Option.is_some o1
    let i2 ← tags.TAG_BYTES
    let i3 ← «at» + i2
    let o2 ← tags.decode bytes i3
    let b1 := core.option.Option.is_some o2
    ok (cont (iter1, (all && b) && b1))

/-- [nunatak::engine::check_tags]: loop 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.check_tags_loop1
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (keys : Std.Usize) (each : Std.Usize) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => engine.check_tags_loop1.body bytes keys each iter1
      all1)
    (iter, all)

/-- [nunatak::engine::check_tags]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.check_tags
  (bytes : Slice Std.U8) (count : Std.Usize) :
  Result (core.result.Result Unit Abort)
  := do
  let i ← tags.TAG_BYTES
  let keys ← tags.KEY_TAGS * i
  let each ← engine.ATTEMPT_TAGS
  let i1 := Slice.len bytes
  let i2 ← count * each
  let i3 ← keys + i2
  if i1 != i3
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let all ←
      engine.check_tags_loop0 { start := 0#usize, «end» := tags.KEY_TAGS }
        bytes true
    let all1 ←
      engine.check_tags_loop1 { start := 0#usize, «end» := count } bytes keys
        each all
    if all1
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Abort.Malformed)

/-- [nunatak::engine::open_first]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.open_first
  (keys : engine.Keys) (rq : Slice Std.U8)
  (old_rounding : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (part : Slice Std.U8)
  (for_second : Slice Std.U8) :
  Result (core.result.Result (engine.Signer × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let old_rounding1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) old_rounding
  let o ← engine.read_request keys.tr rq
  let r ← core.option.Option.ok_or o Abort.Malformed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (plan, _, _) := val
    if plan.roles.first != keys.party
    then ok (core.result.Result.Err Abort.Order)
    else
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes))) old_rounding1
      let i := alloc.vec.Vec.len v
      let i1 := alloc.vec.Vec.len plan.old
      if i != i1
      then ok (core.result.Result.Err Abort.Order)
      else
        let sid ← hash.sid rq
        let i2 ← Roles.a plan.roles
        let ka ← Array.index_usize keys.pair i2
        let s ←
          lift (Array.to_slice
            (Array.make 14#usize [
              110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8,
              100#u8, 101#u8, 97#u8, 108#u8, 101#u8, 114#u8
              ]))
        let r1 ← engine.unseal ka sid s 0#u32 part
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let v1 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) val1
          let s1 := alloc.vec.Vec.deref v1
          let i3 ← params.LEVELS + 1#usize
          let i4 ← 64#usize * i3
          let (r2, «at») ← engine.take s1 0#usize i4
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let v2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) val1
            let s2 := alloc.vec.Vec.deref v2
            let (r3, at1) ← engine.get s2 «at»
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let v3 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) val1
              let s3 := alloc.vec.Vec.deref v3
              let (r4, at2) ← engine.get s3 at1
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let v4 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    val1
                let s4 := alloc.vec.Vec.deref v4
                let (r5, at3) ← engine.gets s4 at2 params.LEVELS
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  let count := alloc.vec.Vec.len plan.attempts
                  let v5 ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) val1
                  let s5 ←
                    alloc.vec.Vec.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                      v5 { start := at3 }
                  let r6 ← engine.check_tags s5 count
                  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let (nonce, u) ← engine.first_nonce ka sid plan
                    let ia ← engine.commit_indices ka sid keys.a plan none
                    let draw1 ←
                      engine.first_draws ka sid adder.Side.Commit count
                    let commit ← adder.Shares.first adder.Side.Commit ia draw1
                    let c_part ←
                      adder.dealer_part adder.Side.Commit ia draw1.carry commit
                        false
                    let s6 := alloc.vec.Vec.deref u
                    let o1 ← core.slice.Slice.first s6
                    let (uu, ll) ← engine.tables o1 c_part
                    let s7 ←
                      engine.lane_shape adder.Proof.Dealer plan.fresh count
                    let v6 ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (zeroize.Zeroize.Blanket
                        U8.Insts.ZeroizeDefaultIsZeroes)) uu
                    let s8 := alloc.vec.Vec.deref v6
                    let v7 ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (zeroize.Zeroize.Blanket
                        U8.Insts.ZeroizeDefaultIsZeroes)) ll
                    let s9 := alloc.vec.Vec.deref v7
                    let r7 ←
                      proof.First.new field.Gf256.Insts.NunatakFieldFieldU8 s7
                        s8 s9
                    let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                    match cf7 with
                    | core.ops.control_flow.ControlFlow.Continue val6 =>
                      let s10 ←
                        lift (Array.to_slice
                          (Array.make 20#usize [
                            110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8,
                            107#u8, 47#u8, 112#u8, 114#u8, 111#u8, 111#u8,
                            102#u8, 45#u8, 100#u8, 101#u8, 97#u8, 108#u8,
                            101#u8, 114#u8
                            ]))
                      let s11 ← hash.stream ka sid s10 0#u32
                      let r8 ← engine.first_levels val6 sid val2 s11
                      let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                      match cf8 with
                      | core.ops.control_flow.ControlFlow.Continue val7 =>
                        let r9 ← engine.last_point sid val2
                        let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r9
                        match cf9 with
                        | core.ops.control_flow.ControlFlow.Continue val8 =>
                          let r10 ←
                            proof.First.finish
                              field.Gf256.Insts.NunatakFieldFieldU8 val7 val8
                          let cf10 ←
                            core.result.Result.Insts.CoreOpsTry.branch r10
                          match cf10 with
                          | core.ops.control_flow.ControlFlow.Continue val9 =>
                            let v8 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (zeroize.Zeroize.Blanket
                                U8.Insts.ZeroizeDefaultIsZeroes)))
                                old_rounding1
                            let s12 := alloc.vec.Vec.deref v8
                            let v9 ←
                              alloc.slice.Slice.to_vec
                                (core.clone.CloneallocvecVec
                                core.clone.CloneU8) s12
                            let signer ←
                              engine.Signer.new true keys plan sid v9 nonce
                                commit
                            let v10 ←
                              alloc.slice.Slice.to_vec core.clone.CloneU8 val2
                            let r11 ← engine.coin_bytes (proof.Coin.Point val8)
                            let cf11 ←
                              core.result.Result.Insts.CoreOpsTry.branch r11
                            match cf11 with
                            | core.ops.control_flow.ControlFlow.Continue val10
                              =>
                              let v11 ←
                                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                                  (zeroize.Zeroize.Blanket
                                  field.Gf256.Insts.ZeroizeDefaultIsZeroes))
                                  val5
                              let s13 := alloc.vec.Vec.deref v11
                              let v12 ←
                                alloc.slice.Slice.to_vec
                                  field.Gf256.Insts.CoreCloneClone s13
                              let v13 ←
                                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                                  (zeroize.Zeroize.Blanket
                                  U8.Insts.ZeroizeDefaultIsZeroes)) val1
                              let s14 ←
                                alloc.vec.Vec.index
                                  (core.slice.index.SliceIndexRangeFromUsizeSlice
                                  Std.U8) v13 { start := at3 }
                              let v14 ←
                                alloc.slice.Slice.to_vec core.clone.CloneU8 s14
                              let z ←
                                zeroize.Zeroizing.new
                                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                                  (zeroize.Zeroize.Blanket
                                  U64.Insts.ZeroizeDefaultIsZeroes)))
                                  (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
                              let (v15, _) ←
                                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                                  (zeroize.Zeroize.Blanket
                                  U64.Insts.ZeroizeDefaultIsZeroes))) z
                              let (r12, signer1, _) ←
                                engine.Signer.write
                                  {
                                    signer
                                      with
                                      swap := val9,
                                      last := val10,
                                      peer_final := (val3, val4),
                                      shown_tags := v12,
                                      tags := v14,
                                      transcript := v10
                                  } v15
                              let cf12 ←
                                core.result.Result.Insts.CoreOpsTry.branch r12
                              match cf12 with
                              | core.ops.control_flow.ControlFlow.Continue
                                val11 =>
                                let i5 := Slice.len for_second
                                let i6 ← lift (UScalar.cast .U32 i5)
                                let a ← lift (core.num.U32.to_le_bytes i6)
                                let s15 ← lift (Array.to_slice a)
                                let message ←
                                  alloc.slice.Slice.to_vec core.clone.CloneU8
                                    s15
                                let message1 ←
                                  alloc.vec.Vec.extend_from_slice
                                    core.clone.CloneU8 message for_second
                                let s16 := alloc.vec.Vec.deref val11
                                let message2 ←
                                  alloc.vec.Vec.extend_from_slice
                                    core.clone.CloneU8 message1 s16
                                ok (core.result.Result.Ok (signer1, message2))
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  (engine.Signer × (alloc.vec.Vec Std.U8))
                                  (core.convert.FromSame Abort) residual
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                (engine.Signer × (alloc.vec.Vec Std.U8))
                                (core.convert.FromSame Abort) residual
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              (engine.Signer × (alloc.vec.Vec Std.U8))
                              (core.convert.FromSame Abort) residual
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (engine.Signer × (alloc.vec.Vec Std.U8))
                            (core.convert.FromSame Abort) residual
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (engine.Signer × (alloc.vec.Vec Std.U8))
                          (core.convert.FromSame Abort) residual
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (engine.Signer × (alloc.vec.Vec Std.U8))
                        (core.convert.FromSame Abort) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (engine.Signer × (alloc.vec.Vec Std.U8))
                      (core.convert.FromSame Abort) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (engine.Signer × (alloc.vec.Vec Std.U8))
                    (core.convert.FromSame Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (engine.Signer × (alloc.vec.Vec Std.U8))
                  (core.convert.FromSame Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (engine.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (engine.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (engine.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (engine.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [nunatak::engine::{nunatak::engine::Signer}::start_proofs]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.start_proofs
  (self : engine.Signer) :
  Result ((core.result.Result Unit Abort) × engine.Signer)
  := do
  let i := alloc.vec.Vec.len self.plan.attempts
  let shape ← engine.lane_shape adder.Proof.First self.plan.fresh i
  let (o, v, v1, peer) ←
    match self.nonce with
    | none =>
      ok (none, alloc.vec.Vec.new adder.Part, alloc.vec.Vec.new adder.Part,
        alloc.vec.Vec.new adder.Part)
    | some e =>
      do
      let s ← adder.Evaluator.impl.shares e
      let p ← adder.signer_dealer adder.Side.Nonce s
      let v2 ← alloc.vec.Vec.push (alloc.vec.Vec.new adder.Part) p
      let p1 ← adder.Evaluator.impl.r e
      let p2 ← adder.Evaluator.impl.opened e
      let p3 ←
        adder.signer_peer adder.Side.Nonce self.first p1 p2 self.nonce_got
      let v3 ← alloc.vec.Vec.push (alloc.vec.Vec.new adder.Part) p3
      let p4 ← adder.Evaluator.impl.r e
      let p5 ← adder.Evaluator.impl.opened e
      let p6 ←
        adder.signer_peer adder.Side.Nonce (¬ self.first) p4 p5 self.nonce_got
      let peer1 ← alloc.vec.Vec.push (alloc.vec.Vec.new adder.Part) p6
      ok (self.nonce, v2, v3, peer1)
  let o1 ← core.option.Option.as_ref self.commit
  let r ← core.option.Option.ok_or o1 Abort.Order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref v
    let o2 ← core.slice.Slice.first s
    let s1 ← adder.Evaluator.impl.shares val
    let p ← adder.signer_dealer adder.Side.Commit s1
    let (u, _) ← engine.tables o2 p
    let s2 := alloc.vec.Vec.deref v1
    let o3 ← core.slice.Slice.first s2
    let p1 ← adder.Evaluator.impl.r val
    let p2 ← adder.Evaluator.impl.opened val
    let p3 ←
      adder.signer_peer adder.Side.Commit self.first p1 p2 self.commit_got
    let (v2, _) ← engine.tables o3 p3
    let s3 := alloc.vec.Vec.deref peer
    let o4 ← core.slice.Slice.first s3
    let p4 ← adder.Evaluator.impl.r val
    let p5 ← adder.Evaluator.impl.opened val
    let p6 ←
      adder.signer_peer adder.Side.Commit (¬ self.first) p4 p5 self.commit_got
    let (pv, l2) ← engine.tables o4 p6
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) u
    let s4 := alloc.vec.Vec.deref v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) v2
    let s5 := alloc.vec.Vec.deref v4
    let r1 ← proof.Prover.new field.Gf256.Insts.NunatakFieldFieldU8 shape s4 s5
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) pv
      let s6 := alloc.vec.Vec.deref v5
      let v6 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) l2
      let s7 := alloc.vec.Vec.deref v6
      let r2 ←
        proof.Second.new field.Gf256.Insts.NunatakFieldFieldU8 shape s6 s7
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (core.result.Result.Ok (),
          {
            self
              with
              nonce := o, prover := (some val1), verifier := (some val2)
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r3, { self with nonce := o, prover := (some val1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, { self with nonce := o })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, { self with nonce := o })

/-- [nunatak::engine::{nunatak::engine::Signer}::read_end]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.read_end
  (self : engine.Signer) (body : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result Unit Abort) × engine.Signer)
  := do
  let i ← «at» + 32#usize
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      body { start := «at», «end» := i }
  let r ← core.option.Option.ok_or o Abort.Malformed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref self.transcript
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) body
        { «end» := «at» }
    let v ← engine.joined s s1
    let data ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let z ← engine.exchange_key self.common self.sid
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let v1 ← engine.label (Rust.toStr "end") (¬ self.first)
    let s2 := alloc.vec.Vec.deref v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) data
    let s3 := alloc.vec.Vec.deref v2
    let expected ← hash.mac a s2 s3
    if self.peer_ended
    then ok (core.result.Result.Err Abort.Mac, self)
    else
      let s4 ← lift (Array.to_slice expected)
      let b ← engine.equal s4 val
      let b1 ← ct.open core.core.marker.CopyBool b
      if b1
      then ok (core.result.Result.Ok (), { self with peer_ended := true })
      else ok (core.result.Result.Err Abort.Mac, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [nunatak::engine::{nunatak::engine::Signer}::read_level]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.read_level
  (self : engine.Signer) (body : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result Unit Abort) × engine.Signer × Std.Usize)
  := do
  if self.peer_levels = params.LEVELS
  then ok (core.result.Result.Err Abort.Order, self, «at»)
  else
    if self.shown <= self.peer_levels
    then ok (core.result.Result.Err Abort.Order, self, «at»)
    else
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          self.level_sizes self.peer_levels
      let (r, at1) ← engine.take body «at» i
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i1 ← self.peer_levels + 1#usize
        let coin ← engine.Coins.at self.peer_coins i1
        let (o, o1) := core.option.Option.take self.verifier
        let r1 ← core.option.Option.ok_or o Abort.Order
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (step, verifier, s) ←
            proof.Second.level field.Gf256.Insts.NunatakFieldFieldU8 val1 coin
              val self.with_p
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch step
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i2 ← self.peer_levels + 1#usize
            if i2 = params.LEVELS
            then
              let (o2, o3) := core.option.Option.take (some verifier)
              let r2 ← core.option.Option.ok_or o2 Abort.Order
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let g ← engine.Coins.last self.peer_coins
                let r3 ←
                  proof.Second.finish field.Gf256.Insts.NunatakFieldFieldU8
                    val2 g
                let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf4 with
                | core.ops.control_flow.ControlFlow.Continue val3 =>
                  let (g1, g2) := self.peer_final
                  let (g3, g4) := val3
                  let verdict ←
                    proof.accept field.Gf256.Insts.NunatakFieldFieldU8 g1 g3 g2
                      g4
                  let cf5 ← core.result.Result.Insts.CoreOpsTry.branch verdict
                  match cf5 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    ok (core.result.Result.Ok (),
                      {
                        self
                          with
                          verifier := o3,
                          peer_levels := i2,
                          with_p := s,
                          peer_ok := true
                      }, at1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r4 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit (core.convert.FromSame Abort) residual
                    ok (r4,
                      {
                        self
                          with
                          verifier := o3, peer_levels := i2, with_p := s
                      }, at1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r4 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit (core.convert.FromSame Abort) residual
                  ok (r4,
                    { self with verifier := o3, peer_levels := i2, with_p := s
                    }, at1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame Abort) residual
                ok (r3,
                  { self with verifier := o3, peer_levels := i2, with_p := s },
                  at1)
            else
              ok (core.result.Result.Ok (),
                {
                  self
                    with
                    verifier := (some verifier), peer_levels := i2, with_p := s
                }, at1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r2, { self with verifier := (some verifier), with_p := s },
              at1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r2, { self with verifier := o1 }, at1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r1, self, at1)

/-- [nunatak::engine::{nunatak::engine::Signer}::read_coin]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.read_coin
  (self : engine.Signer) (body : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result Unit Abort) × engine.Signer × Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.own_coins
  if i = params.LEVELS
  then ok (core.result.Result.Err Abort.Order, self, «at»)
  else
    let i1 ← engine.total self.plan
    if self.sent < i1
    then ok (core.result.Result.Err Abort.Order, self, «at»)
    else
      if self.levels_sent < i
      then ok (core.result.Result.Err Abort.Order, self, «at»)
      else
        let (r, at1) ← engine.take body «at» 32#usize
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (r1, at2) ← engine.get body at1
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let o ← field.Gf256.Insts.NunatakFieldFieldU8.from_bytes val
            let r2 ← core.option.Option.ok_or o Abort.Malformed
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (delta, v) := self.own_keys
              let beta ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  field.Gf256) v i
              let g ← field.Gf256.Insts.NunatakFieldFieldU8.mul delta val2
              let g1 ← field.Gf256.Insts.NunatakFieldFieldU8.add g beta
              let g2 ← field.Gf256.Insts.NunatakFieldFieldU8.sub g1 val1
              let b ← field.Gf256.Insts.NunatakFieldFieldU8.is_zero g2
              let b1 ← ct.open core.core.marker.CopyBool b
              if b1
              then
                let c ← engine.coin_of i val val2
                let v1 ← alloc.vec.Vec.push self.own_coins c
                ok (core.result.Result.Ok (), { self with own_coins := v1 },
                  at2)
              else ok (core.result.Result.Err Abort.Tag, self, at2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame Abort) residual
              ok (r3, self, at2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r2, self, at2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r1, self, at1)

/-- [nunatak::engine::{nunatak::engine::Signer}::read_swap]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.read_swap
  (self : engine.Signer) (body : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result Unit Abort) × engine.Signer × Std.Usize)
  := do
  let (r, at1) ← engine.take body «at» 32#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, at2) ← engine.get body at1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, at3) ← engine.get body at2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s ← lift (Array.to_slice self.last)
        let b ← engine.equal val s
        let b1 ← ct.open core.core.marker.CopyBool b
        if b1
        then
          if self.first
          then
            let (g, g1) := self.swap
            let r3 ←
              proof.accept field.Gf256.Insts.NunatakFieldFieldU8 g val1 g1 val2
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (), { self with swapped := true }, at3)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame Abort) residual
              ok (r4, self, at3)
          else
            let (g, g1) := self.swap
            let r3 ←
              proof.accept field.Gf256.Insts.NunatakFieldFieldU8 val1 g val2 g1
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (), { self with swapped := true }, at3)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame Abort) residual
              ok (r4, self, at3)
        else ok (core.result.Result.Err Abort.Proof, self, at3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r3, self, at3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, self, at2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self, at1)

/-- [nunatak::engine::{nunatak::engine::Signer}::record]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.record_loop.body
  (half : Slice Std.U64) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (planes : adder.Planes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Planes)
    adder.Planes)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some w =>
    let i ← Slice.index_usize half w
    let planes1 ← adder.Planes.set planes j w i
    ok (cont (iter1, planes1))

/-- [nunatak::engine::{nunatak::engine::Signer}::record]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.record_loop
  (iter : core.ops.range.Range Std.Usize) (half : Slice Std.U64)
  (planes : adder.Planes) (j : Std.Usize) :
  Result adder.Planes
  := do
  loop
    (fun (iter1, planes1) => engine.Signer.record_loop.body half j iter1
      planes1)
    (iter, planes)

/-- [nunatak::engine::{nunatak::engine::Signer}::record]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.record
  (self : engine.Signer) (half : Slice Std.U64) : Result engine.Signer := do
  let nonce_openings ←
    if self.plan.fresh > 0#usize
    then adder.Side.openings adder.Side.Nonce
    else ok 0#usize
  let (planes, j, back) ←
    if self.done < nonce_openings
    then ok (self.nonce_got, self.done, fun p => (p, self.commit_got))
    else
      do
      let i ← self.done - nonce_openings
      ok (self.commit_got, i, fun p => (self.nonce_got, p))
  let i := Slice.len half
  let planes1 ←
    engine.Signer.record_loop { start := 0#usize, «end» := i } half planes j
  let (p, p1) := back planes1
  ok { self with nonce_got := p, commit_got := p1 }

/-- [nunatak::engine::{nunatak::engine::Signer}::read_half]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.read_half_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (half : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done half)
  | some w =>
    let word := Array.repeat 8#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut word)
    let i ← 8#usize * w
    let i1 ← 8#usize * w
    let i2 ← i1 + 8#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let word1 := to_slice_mut_back s2
    let i3 ← lift (core.num.U64.from_le_bytes word1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        half w
    let half1 := index_mut_back i3
    ok (cont (iter1, half1))

/-- [nunatak::engine::{nunatak::engine::Signer}::read_half]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.read_half_loop0
  (iter : core.ops.range.Range Std.Usize) (half : alloc.vec.Vec Std.U64)
  (bytes : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, half1) => engine.Signer.read_half_loop0.body bytes iter1
      half1)
    (iter, half)

/-- [nunatak::engine::{nunatak::engine::Signer}::read_half]: loop body 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.read_half_loop1.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (half : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done half)
  | some w =>
    let word := Array.repeat 8#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut word)
    let i ← 8#usize * w
    let i1 ← 8#usize * w
    let i2 ← i1 + 8#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let word1 := to_slice_mut_back s2
    let i3 ← lift (core.num.U64.from_le_bytes word1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        half w
    let half1 := index_mut_back i3
    ok (cont (iter1, half1))

/-- [nunatak::engine::{nunatak::engine::Signer}::read_half]: loop 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.read_half_loop1
  (iter : core.ops.range.Range Std.Usize) (half : alloc.vec.Vec Std.U64)
  (bytes : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, half1) => engine.Signer.read_half_loop1.body bytes iter1
      half1)
    (iter, half)

/-- [nunatak::engine::{nunatak::engine::Signer}::read_half]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.read_half
  (self : engine.Signer) (body : Slice Std.U8) («at» : Std.Usize)
  (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((core.result.Result Unit Abort) × engine.Signer × Std.Usize ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let i ← engine.total self.plan
  if self.done = i
  then ok (core.result.Result.Err Abort.Malformed, self, «at», mine)
  else
    if self.sent = self.done
    then
      let (r, self1) ← engine.Signer.half self
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let mine1 ← alloc.vec.Vec.push mine val
        let i1 ← self1.sent + 1#usize
        let (r1, self2) ← engine.Signer.words { self1 with sent := i1 }
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let half ← alloc.vec.from_elem core.clone.CloneU64 0#u64 val1
          let i2 ← 8#usize * val1
          let (r2, at1) ← engine.take body «at» i2
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let half1 ←
              engine.Signer.read_half_loop0 { start := 0#usize, «end» := val1 }
                half val2
            let half2 ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))
                half1
            let v ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U64.Insts.ZeroizeDefaultIsZeroes)) half2
            let s := alloc.vec.Vec.deref v
            let self3 ← engine.Signer.record self2 s
            let v1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U64.Insts.ZeroizeDefaultIsZeroes)) half2
            let s1 := alloc.vec.Vec.deref v1
            let (r3, self4) ← engine.Signer.open self3 s1
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i3 ← self4.done + 1#usize
              ok (core.result.Result.Ok (), { self4 with done := i3 }, at1,
                mine1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame Abort) residual
              ok (r4, self4, at1, mine1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r3, self2, at1, mine1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r2, self2, «at», mine1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r1, self1, «at», mine)
    else
      let (r, self1) ← engine.Signer.words self
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let half ← alloc.vec.from_elem core.clone.CloneU64 0#u64 val
        let i1 ← 8#usize * val
        let (r1, at1) ← engine.take body «at» i1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let half1 ←
            engine.Signer.read_half_loop1 { start := 0#usize, «end» := val }
              half val1
          let half2 ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) half1
          let v ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U64.Insts.ZeroizeDefaultIsZeroes)) half2
          let s := alloc.vec.Vec.deref v
          let self2 ← engine.Signer.record self1 s
          let v1 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U64.Insts.ZeroizeDefaultIsZeroes)) half2
          let s1 := alloc.vec.Vec.deref v1
          let (r2, self3) ← engine.Signer.open self2 s1
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i2 ← self3.done + 1#usize
            ok (core.result.Result.Ok (), { self3 with done := i2 }, at1, mine)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r3, self3, at1, mine)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r2, self1, at1, mine)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r1, self1, «at», mine)

/-- [nunatak::engine::{nunatak::engine::Signer}::read]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.read_loop0.body
  (body : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : engine.Signer) (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  («at» : Std.Usize) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Signer ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × Std.Usize × Bool × Abort)
    (engine.Signer × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × Std.Usize × Bool
    × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, mine, «at», ok1, why))
  | some _ =>
    if ok1
    then
      let (step, self1, at1, mine1) ←
        engine.Signer.read_half self body «at» mine
      match step with
      | core.result.Result.Ok _ =>
        ok (cont (iter1, self1, mine1, at1, true, why))
      | core.result.Result.Err e =>
        ok (cont (iter1, self1, mine1, at1, false, e))
    else ok (cont (iter1, self, mine, «at», false, why))

/-- [nunatak::engine::{nunatak::engine::Signer}::read]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.read_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.Signer)
  (body : Slice Std.U8) (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  («at» : Std.Usize) (ok1 : Bool) (why : Abort) :
  Result (engine.Signer × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × Std.Usize ×
    Bool × Abort)
  := do
  loop
    (fun (iter1, self1, mine1, at1, ok2, why1) => engine.Signer.read_loop0.body
      body iter1 self1 mine1 at1 ok2 why1)
    (iter, self, mine, «at», ok1, why)

/-- [nunatak::engine::{nunatak::engine::Signer}::read]: loop body 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.read_loop1.body
  (body : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : engine.Signer) (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  («at» : Std.Usize) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Signer ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × Std.Usize × Bool × Abort)
    (engine.Signer × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × Std.Usize × Bool
    × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, mine, «at», ok1, why))
  | some _ =>
    if ok1
    then
      let (step, self1, at1, mine1) ←
        engine.Signer.read_half self body «at» mine
      match step with
      | core.result.Result.Ok _ =>
        ok (cont (iter1, self1, mine1, at1, true, why))
      | core.result.Result.Err e =>
        ok (cont (iter1, self1, mine1, at1, false, e))
    else ok (cont (iter1, self, mine, «at», false, why))

/-- [nunatak::engine::{nunatak::engine::Signer}::read]: loop 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.read_loop1
  (iter : core.ops.range.Range Std.Usize) (self : engine.Signer)
  (body : Slice Std.U8) (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  («at» : Std.Usize) (ok1 : Bool) (why : Abort) :
  Result (engine.Signer × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × Std.Usize ×
    Bool × Abort)
  := do
  loop
    (fun (iter1, self1, mine1, at1, ok2, why1) => engine.Signer.read_loop1.body
      body iter1 self1 mine1 at1 ok2 why1)
    (iter, self, mine, «at», ok1, why)

/-- [nunatak::engine::{nunatak::engine::Signer}::read]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.read
  (self : engine.Signer) (body : Slice Std.U8)
  (mine : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((core.result.Result Unit Abort) × engine.Signer × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64)))
  := do
  let (r, «at») ← engine.take body 0#usize 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← Slice.index_usize val 0#usize
    let flag ← ct.open core.marker.CopyU8 i
    let i1 ← lift (UScalar.cast_fromBool .U8 (¬ self.swapped))
    if flag != i1
    then ok (core.result.Result.Err Abort.Malformed, self, mine)
    else
      if flag = 1#u8
      then
        let (r1, self1, at1) ← engine.Signer.read_swap self body «at»
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (r2, at2) ← engine.take body at1 1#usize
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let i2 ← Slice.index_usize val1 0#usize
            let i3 ← ct.open core.marker.CopyU8 i2
            let count ← lift (UScalar.cast .Usize i3)
            let (self2, mine1, at3, ok1, why) ←
              engine.Signer.read_loop0 { start := 0#usize, «end» := count }
                self1 body mine at2 true Abort.Malformed
            if ok1
            then
              let i4 ← engine.total self2.plan
              if self2.done = i4
              then
                let b := core.option.Option.is_none self2.prover
                if b
                then
                  let (r3, self3) ← engine.Signer.start_proofs self2
                  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                  match cf3 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let (r4, at4) ← engine.read_flag body at3
                    let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                    match cf4 with
                    | core.ops.control_flow.ControlFlow.Continue val2 =>
                      if val2
                      then
                        let (r5, self4, at5) ←
                          engine.Signer.read_coin self3 body at4
                        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                        match cf5 with
                        | core.ops.control_flow.ControlFlow.Continue _ =>
                          let (r6, at6) ← engine.read_flag body at5
                          let cf6 ←
                            core.result.Result.Insts.CoreOpsTry.branch r6
                          match cf6 with
                          | core.ops.control_flow.ControlFlow.Continue val3 =>
                            if val3
                            then
                              let (r7, self5, at7) ←
                                engine.Signer.read_level self4 body at6
                              let cf7 ←
                                core.result.Result.Insts.CoreOpsTry.branch r7
                              match cf7 with
                              | core.ops.control_flow.ControlFlow.Continue _ =>
                                let (r8, at8) ← engine.read_flag body at7
                                let cf8 ←
                                  core.result.Result.Insts.CoreOpsTry.branch r8
                                match cf8 with
                                | core.ops.control_flow.ControlFlow.Continue
                                  val4 =>
                                  if val4
                                  then
                                    let (r9, self6) ←
                                      engine.Signer.read_end self5 body at8
                                    let cf9 ←
                                      core.result.Result.Insts.CoreOpsTry.branch
                                        r9
                                    match cf9 with
                                    |
                                      core.ops.control_flow.ControlFlow.Continue
                                      _ =>
                                      let at9 ← at8 + 32#usize
                                      let i5 := Slice.len body
                                      if at9 != i5
                                      then
                                        ok (core.result.Result.Err
                                          Abort.Malformed, self6, mine1)
                                      else
                                        if at9 = 5#usize
                                        then
                                          ok (core.result.Result.Err
                                            Abort.Malformed, self6, mine1)
                                        else
                                          ok (core.result.Result.Ok (), self6,
                                            mine1)
                                    | core.ops.control_flow.ControlFlow.Break
                                      residual =>
                                      let r10 ←
                                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                          Unit (core.convert.FromSame Abort)
                                          residual
                                      ok (r10, self6, mine1)
                                  else
                                    let i5 := Slice.len body
                                    if at8 != i5
                                    then
                                      ok (core.result.Result.Err
                                        Abort.Malformed, self5, mine1)
                                    else
                                      if at8 = 5#usize
                                      then
                                        ok (core.result.Result.Err
                                          Abort.Malformed, self5, mine1)
                                      else
                                        ok (core.result.Result.Ok (), self5,
                                          mine1)
                                | core.ops.control_flow.ControlFlow.Break
                                  residual =>
                                  let r9 ←
                                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                      Unit (core.convert.FromSame Abort)
                                      residual
                                  ok (r9, self5, mine1)
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                let r8 ←
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    Unit (core.convert.FromSame Abort) residual
                                ok (r8, self5, mine1)
                            else
                              let (r7, at7) ← engine.read_flag body at6
                              let cf7 ←
                                core.result.Result.Insts.CoreOpsTry.branch r7
                              match cf7 with
                              | core.ops.control_flow.ControlFlow.Continue val4
                                =>
                                if val4
                                then
                                  let (r8, self5) ←
                                    engine.Signer.read_end self4 body at7
                                  let cf8 ←
                                    core.result.Result.Insts.CoreOpsTry.branch
                                      r8
                                  match cf8 with
                                  | core.ops.control_flow.ControlFlow.Continue
                                    _ =>
                                    let at8 ← at7 + 32#usize
                                    let i5 := Slice.len body
                                    if at8 != i5
                                    then
                                      ok (core.result.Result.Err
                                        Abort.Malformed, self5, mine1)
                                    else
                                      if at8 = 5#usize
                                      then
                                        ok (core.result.Result.Err
                                          Abort.Malformed, self5, mine1)
                                      else
                                        ok (core.result.Result.Ok (), self5,
                                          mine1)
                                  | core.ops.control_flow.ControlFlow.Break
                                    residual =>
                                    let r9 ←
                                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                        Unit (core.convert.FromSame Abort)
                                        residual
                                    ok (r9, self5, mine1)
                                else
                                  let i5 := Slice.len body
                                  if at7 != i5
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self4, mine1)
                                  else
                                    if at7 = 5#usize
                                    then
                                      ok (core.result.Result.Err
                                        Abort.Malformed, self4, mine1)
                                    else
                                      ok (core.result.Result.Ok (), self4,
                                        mine1)
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                let r8 ←
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    Unit (core.convert.FromSame Abort) residual
                                ok (r8, self4, mine1)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r7 ←
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                Unit (core.convert.FromSame Abort) residual
                            ok (r7, self4, mine1)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r6 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              Unit (core.convert.FromSame Abort) residual
                          ok (r6, self4, mine1)
                      else
                        let (r5, at5) ← engine.read_flag body at4
                        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                        match cf5 with
                        | core.ops.control_flow.ControlFlow.Continue val3 =>
                          if val3
                          then
                            let (r6, self4, at6) ←
                              engine.Signer.read_level self3 body at5
                            let cf6 ←
                              core.result.Result.Insts.CoreOpsTry.branch r6
                            match cf6 with
                            | core.ops.control_flow.ControlFlow.Continue _ =>
                              let (r7, at7) ← engine.read_flag body at6
                              let cf7 ←
                                core.result.Result.Insts.CoreOpsTry.branch r7
                              match cf7 with
                              | core.ops.control_flow.ControlFlow.Continue val4
                                =>
                                if val4
                                then
                                  let (r8, self5) ←
                                    engine.Signer.read_end self4 body at7
                                  let cf8 ←
                                    core.result.Result.Insts.CoreOpsTry.branch
                                      r8
                                  match cf8 with
                                  | core.ops.control_flow.ControlFlow.Continue
                                    _ =>
                                    let at8 ← at7 + 32#usize
                                    let i5 := Slice.len body
                                    if at8 != i5
                                    then
                                      ok (core.result.Result.Err
                                        Abort.Malformed, self5, mine1)
                                    else
                                      if at8 = 5#usize
                                      then
                                        ok (core.result.Result.Err
                                          Abort.Malformed, self5, mine1)
                                      else
                                        ok (core.result.Result.Ok (), self5,
                                          mine1)
                                  | core.ops.control_flow.ControlFlow.Break
                                    residual =>
                                    let r9 ←
                                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                        Unit (core.convert.FromSame Abort)
                                        residual
                                    ok (r9, self5, mine1)
                                else
                                  let i5 := Slice.len body
                                  if at7 != i5
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self4, mine1)
                                  else
                                    if at7 = 5#usize
                                    then
                                      ok (core.result.Result.Err
                                        Abort.Malformed, self4, mine1)
                                    else
                                      ok (core.result.Result.Ok (), self4,
                                        mine1)
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                let r8 ←
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    Unit (core.convert.FromSame Abort) residual
                                ok (r8, self4, mine1)
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              let r7 ←
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  Unit (core.convert.FromSame Abort) residual
                              ok (r7, self4, mine1)
                          else
                            let (r6, at6) ← engine.read_flag body at5
                            let cf6 ←
                              core.result.Result.Insts.CoreOpsTry.branch r6
                            match cf6 with
                            | core.ops.control_flow.ControlFlow.Continue val4
                              =>
                              if val4
                              then
                                let (r7, self4) ←
                                  engine.Signer.read_end self3 body at6
                                let cf7 ←
                                  core.result.Result.Insts.CoreOpsTry.branch r7
                                match cf7 with
                                | core.ops.control_flow.ControlFlow.Continue _
                                  =>
                                  let at7 ← at6 + 32#usize
                                  let i5 := Slice.len body
                                  if at7 != i5
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self4, mine1)
                                  else
                                    if at7 = 5#usize
                                    then
                                      ok (core.result.Result.Err
                                        Abort.Malformed, self4, mine1)
                                    else
                                      ok (core.result.Result.Ok (), self4,
                                        mine1)
                                | core.ops.control_flow.ControlFlow.Break
                                  residual =>
                                  let r8 ←
                                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                      Unit (core.convert.FromSame Abort)
                                      residual
                                  ok (r8, self4, mine1)
                              else
                                let i5 := Slice.len body
                                if at6 != i5
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self3, mine1)
                                else
                                  if at6 = 5#usize
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self3, mine1)
                                  else
                                    ok (core.result.Result.Ok (), self3, mine1)
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              let r7 ←
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  Unit (core.convert.FromSame Abort) residual
                              ok (r7, self3, mine1)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r6 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              Unit (core.convert.FromSame Abort) residual
                          ok (r6, self3, mine1)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r5 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          Unit (core.convert.FromSame Abort) residual
                      ok (r5, self3, mine1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r4 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit (core.convert.FromSame Abort) residual
                    ok (r4, self3, mine1)
                else
                  let (r3, at4) ← engine.read_flag body at3
                  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                  match cf3 with
                  | core.ops.control_flow.ControlFlow.Continue val2 =>
                    if val2
                    then
                      let (r4, self3, at5) ←
                        engine.Signer.read_coin self2 body at4
                      let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                      match cf4 with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        let (r5, at6) ← engine.read_flag body at5
                        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                        match cf5 with
                        | core.ops.control_flow.ControlFlow.Continue val3 =>
                          if val3
                          then
                            let (r6, self4, at7) ←
                              engine.Signer.read_level self3 body at6
                            let cf6 ←
                              core.result.Result.Insts.CoreOpsTry.branch r6
                            match cf6 with
                            | core.ops.control_flow.ControlFlow.Continue _ =>
                              let (r7, at8) ← engine.read_flag body at7
                              let cf7 ←
                                core.result.Result.Insts.CoreOpsTry.branch r7
                              match cf7 with
                              | core.ops.control_flow.ControlFlow.Continue val4
                                =>
                                if val4
                                then
                                  let (r8, self5) ←
                                    engine.Signer.read_end self4 body at8
                                  let cf8 ←
                                    core.result.Result.Insts.CoreOpsTry.branch
                                      r8
                                  match cf8 with
                                  | core.ops.control_flow.ControlFlow.Continue
                                    _ =>
                                    let at9 ← at8 + 32#usize
                                    let i5 := Slice.len body
                                    if at9 != i5
                                    then
                                      ok (core.result.Result.Err
                                        Abort.Malformed, self5, mine1)
                                    else
                                      if at9 = 5#usize
                                      then
                                        ok (core.result.Result.Err
                                          Abort.Malformed, self5, mine1)
                                      else
                                        ok (core.result.Result.Ok (), self5,
                                          mine1)
                                  | core.ops.control_flow.ControlFlow.Break
                                    residual =>
                                    let r9 ←
                                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                        Unit (core.convert.FromSame Abort)
                                        residual
                                    ok (r9, self5, mine1)
                                else
                                  let i5 := Slice.len body
                                  if at8 != i5
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self4, mine1)
                                  else
                                    if at8 = 5#usize
                                    then
                                      ok (core.result.Result.Err
                                        Abort.Malformed, self4, mine1)
                                    else
                                      ok (core.result.Result.Ok (), self4,
                                        mine1)
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                let r8 ←
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    Unit (core.convert.FromSame Abort) residual
                                ok (r8, self4, mine1)
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              let r7 ←
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  Unit (core.convert.FromSame Abort) residual
                              ok (r7, self4, mine1)
                          else
                            let (r6, at7) ← engine.read_flag body at6
                            let cf6 ←
                              core.result.Result.Insts.CoreOpsTry.branch r6
                            match cf6 with
                            | core.ops.control_flow.ControlFlow.Continue val4
                              =>
                              if val4
                              then
                                let (r7, self4) ←
                                  engine.Signer.read_end self3 body at7
                                let cf7 ←
                                  core.result.Result.Insts.CoreOpsTry.branch r7
                                match cf7 with
                                | core.ops.control_flow.ControlFlow.Continue _
                                  =>
                                  let at8 ← at7 + 32#usize
                                  let i5 := Slice.len body
                                  if at8 != i5
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self4, mine1)
                                  else
                                    if at8 = 5#usize
                                    then
                                      ok (core.result.Result.Err
                                        Abort.Malformed, self4, mine1)
                                    else
                                      ok (core.result.Result.Ok (), self4,
                                        mine1)
                                | core.ops.control_flow.ControlFlow.Break
                                  residual =>
                                  let r8 ←
                                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                      Unit (core.convert.FromSame Abort)
                                      residual
                                  ok (r8, self4, mine1)
                              else
                                let i5 := Slice.len body
                                if at7 != i5
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self3, mine1)
                                else
                                  if at7 = 5#usize
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self3, mine1)
                                  else
                                    ok (core.result.Result.Ok (), self3, mine1)
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              let r7 ←
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  Unit (core.convert.FromSame Abort) residual
                              ok (r7, self3, mine1)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r6 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              Unit (core.convert.FromSame Abort) residual
                          ok (r6, self3, mine1)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r5 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            Unit (core.convert.FromSame Abort) residual
                        ok (r5, self3, mine1)
                    else
                      let (r4, at5) ← engine.read_flag body at4
                      let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                      match cf4 with
                      | core.ops.control_flow.ControlFlow.Continue val3 =>
                        if val3
                        then
                          let (r5, self3, at6) ←
                            engine.Signer.read_level self2 body at5
                          let cf5 ←
                            core.result.Result.Insts.CoreOpsTry.branch r5
                          match cf5 with
                          | core.ops.control_flow.ControlFlow.Continue _ =>
                            let (r6, at7) ← engine.read_flag body at6
                            let cf6 ←
                              core.result.Result.Insts.CoreOpsTry.branch r6
                            match cf6 with
                            | core.ops.control_flow.ControlFlow.Continue val4
                              =>
                              if val4
                              then
                                let (r7, self4) ←
                                  engine.Signer.read_end self3 body at7
                                let cf7 ←
                                  core.result.Result.Insts.CoreOpsTry.branch r7
                                match cf7 with
                                | core.ops.control_flow.ControlFlow.Continue _
                                  =>
                                  let at8 ← at7 + 32#usize
                                  let i5 := Slice.len body
                                  if at8 != i5
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self4, mine1)
                                  else
                                    if at8 = 5#usize
                                    then
                                      ok (core.result.Result.Err
                                        Abort.Malformed, self4, mine1)
                                    else
                                      ok (core.result.Result.Ok (), self4,
                                        mine1)
                                | core.ops.control_flow.ControlFlow.Break
                                  residual =>
                                  let r8 ←
                                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                      Unit (core.convert.FromSame Abort)
                                      residual
                                  ok (r8, self4, mine1)
                              else
                                let i5 := Slice.len body
                                if at7 != i5
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self3, mine1)
                                else
                                  if at7 = 5#usize
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self3, mine1)
                                  else
                                    ok (core.result.Result.Ok (), self3, mine1)
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              let r7 ←
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  Unit (core.convert.FromSame Abort) residual
                              ok (r7, self3, mine1)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r6 ←
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                Unit (core.convert.FromSame Abort) residual
                            ok (r6, self3, mine1)
                        else
                          let (r5, at6) ← engine.read_flag body at5
                          let cf5 ←
                            core.result.Result.Insts.CoreOpsTry.branch r5
                          match cf5 with
                          | core.ops.control_flow.ControlFlow.Continue val4 =>
                            if val4
                            then
                              let (r6, self3) ←
                                engine.Signer.read_end self2 body at6
                              let cf6 ←
                                core.result.Result.Insts.CoreOpsTry.branch r6
                              match cf6 with
                              | core.ops.control_flow.ControlFlow.Continue _ =>
                                let at7 ← at6 + 32#usize
                                let i5 := Slice.len body
                                if at7 != i5
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self3, mine1)
                                else
                                  if at7 = 5#usize
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self3, mine1)
                                  else
                                    ok (core.result.Result.Ok (), self3, mine1)
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                let r7 ←
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    Unit (core.convert.FromSame Abort) residual
                                ok (r7, self3, mine1)
                            else
                              let i5 := Slice.len body
                              if at6 != i5
                              then
                                ok (core.result.Result.Err Abort.Malformed,
                                  self2, mine1)
                              else
                                if at6 = 5#usize
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self2, mine1)
                                else
                                  ok (core.result.Result.Ok (), self2, mine1)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r6 ←
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                Unit (core.convert.FromSame Abort) residual
                            ok (r6, self2, mine1)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r5 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            Unit (core.convert.FromSame Abort) residual
                        ok (r5, self2, mine1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r4 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit (core.convert.FromSame Abort) residual
                    ok (r4, self2, mine1)
              else
                let (r3, at4) ← engine.read_flag body at3
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  if val2
                  then
                    let (r4, self3, at5) ←
                      engine.Signer.read_coin self2 body at4
                    let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                    match cf4 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let (r5, at6) ← engine.read_flag body at5
                      let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                      match cf5 with
                      | core.ops.control_flow.ControlFlow.Continue val3 =>
                        if val3
                        then
                          let (r6, self4, at7) ←
                            engine.Signer.read_level self3 body at6
                          let cf6 ←
                            core.result.Result.Insts.CoreOpsTry.branch r6
                          match cf6 with
                          | core.ops.control_flow.ControlFlow.Continue _ =>
                            let (r7, at8) ← engine.read_flag body at7
                            let cf7 ←
                              core.result.Result.Insts.CoreOpsTry.branch r7
                            match cf7 with
                            | core.ops.control_flow.ControlFlow.Continue val4
                              =>
                              if val4
                              then
                                let (r8, self5) ←
                                  engine.Signer.read_end self4 body at8
                                let cf8 ←
                                  core.result.Result.Insts.CoreOpsTry.branch r8
                                match cf8 with
                                | core.ops.control_flow.ControlFlow.Continue _
                                  =>
                                  let at9 ← at8 + 32#usize
                                  let i5 := Slice.len body
                                  if at9 != i5
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self5, mine1)
                                  else
                                    if at9 = 5#usize
                                    then
                                      ok (core.result.Result.Err
                                        Abort.Malformed, self5, mine1)
                                    else
                                      ok (core.result.Result.Ok (), self5,
                                        mine1)
                                | core.ops.control_flow.ControlFlow.Break
                                  residual =>
                                  let r9 ←
                                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                      Unit (core.convert.FromSame Abort)
                                      residual
                                  ok (r9, self5, mine1)
                              else
                                let i5 := Slice.len body
                                if at8 != i5
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self4, mine1)
                                else
                                  if at8 = 5#usize
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self4, mine1)
                                  else
                                    ok (core.result.Result.Ok (), self4, mine1)
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              let r8 ←
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  Unit (core.convert.FromSame Abort) residual
                              ok (r8, self4, mine1)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r7 ←
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                Unit (core.convert.FromSame Abort) residual
                            ok (r7, self4, mine1)
                        else
                          let (r6, at7) ← engine.read_flag body at6
                          let cf6 ←
                            core.result.Result.Insts.CoreOpsTry.branch r6
                          match cf6 with
                          | core.ops.control_flow.ControlFlow.Continue val4 =>
                            if val4
                            then
                              let (r7, self4) ←
                                engine.Signer.read_end self3 body at7
                              let cf7 ←
                                core.result.Result.Insts.CoreOpsTry.branch r7
                              match cf7 with
                              | core.ops.control_flow.ControlFlow.Continue _ =>
                                let at8 ← at7 + 32#usize
                                let i5 := Slice.len body
                                if at8 != i5
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self4, mine1)
                                else
                                  if at8 = 5#usize
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self4, mine1)
                                  else
                                    ok (core.result.Result.Ok (), self4, mine1)
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                let r8 ←
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    Unit (core.convert.FromSame Abort) residual
                                ok (r8, self4, mine1)
                            else
                              let i5 := Slice.len body
                              if at7 != i5
                              then
                                ok (core.result.Result.Err Abort.Malformed,
                                  self3, mine1)
                              else
                                if at7 = 5#usize
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self3, mine1)
                                else
                                  ok (core.result.Result.Ok (), self3, mine1)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r7 ←
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                Unit (core.convert.FromSame Abort) residual
                            ok (r7, self3, mine1)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r6 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            Unit (core.convert.FromSame Abort) residual
                        ok (r6, self3, mine1)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r5 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          Unit (core.convert.FromSame Abort) residual
                      ok (r5, self3, mine1)
                  else
                    let (r4, at5) ← engine.read_flag body at4
                    let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                    match cf4 with
                    | core.ops.control_flow.ControlFlow.Continue val3 =>
                      if val3
                      then
                        let (r5, self3, at6) ←
                          engine.Signer.read_level self2 body at5
                        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                        match cf5 with
                        | core.ops.control_flow.ControlFlow.Continue _ =>
                          let (r6, at7) ← engine.read_flag body at6
                          let cf6 ←
                            core.result.Result.Insts.CoreOpsTry.branch r6
                          match cf6 with
                          | core.ops.control_flow.ControlFlow.Continue val4 =>
                            if val4
                            then
                              let (r7, self4) ←
                                engine.Signer.read_end self3 body at7
                              let cf7 ←
                                core.result.Result.Insts.CoreOpsTry.branch r7
                              match cf7 with
                              | core.ops.control_flow.ControlFlow.Continue _ =>
                                let at8 ← at7 + 32#usize
                                let i5 := Slice.len body
                                if at8 != i5
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self4, mine1)
                                else
                                  if at8 = 5#usize
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self4, mine1)
                                  else
                                    ok (core.result.Result.Ok (), self4, mine1)
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                let r8 ←
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    Unit (core.convert.FromSame Abort) residual
                                ok (r8, self4, mine1)
                            else
                              let i5 := Slice.len body
                              if at7 != i5
                              then
                                ok (core.result.Result.Err Abort.Malformed,
                                  self3, mine1)
                              else
                                if at7 = 5#usize
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self3, mine1)
                                else
                                  ok (core.result.Result.Ok (), self3, mine1)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r7 ←
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                Unit (core.convert.FromSame Abort) residual
                            ok (r7, self3, mine1)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r6 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              Unit (core.convert.FromSame Abort) residual
                          ok (r6, self3, mine1)
                      else
                        let (r5, at6) ← engine.read_flag body at5
                        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                        match cf5 with
                        | core.ops.control_flow.ControlFlow.Continue val4 =>
                          if val4
                          then
                            let (r6, self3) ←
                              engine.Signer.read_end self2 body at6
                            let cf6 ←
                              core.result.Result.Insts.CoreOpsTry.branch r6
                            match cf6 with
                            | core.ops.control_flow.ControlFlow.Continue _ =>
                              let at7 ← at6 + 32#usize
                              let i5 := Slice.len body
                              if at7 != i5
                              then
                                ok (core.result.Result.Err Abort.Malformed,
                                  self3, mine1)
                              else
                                if at7 = 5#usize
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self3, mine1)
                                else
                                  ok (core.result.Result.Ok (), self3, mine1)
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              let r7 ←
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  Unit (core.convert.FromSame Abort) residual
                              ok (r7, self3, mine1)
                          else
                            let i5 := Slice.len body
                            if at6 != i5
                            then
                              ok (core.result.Result.Err Abort.Malformed,
                                self2, mine1)
                            else
                              if at6 = 5#usize
                              then
                                ok (core.result.Result.Err Abort.Malformed,
                                  self2, mine1)
                              else ok (core.result.Result.Ok (), self2, mine1)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r6 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              Unit (core.convert.FromSame Abort) residual
                          ok (r6, self2, mine1)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r5 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          Unit (core.convert.FromSame Abort) residual
                      ok (r5, self2, mine1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r4 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit (core.convert.FromSame Abort) residual
                  ok (r4, self2, mine1)
            else ok (core.result.Result.Err why, self2, mine1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r3, self1, mine)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r2, self1, mine)
      else
        let (r1, at1) ← engine.take body «at» 1#usize
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i2 ← Slice.index_usize val1 0#usize
          let i3 ← ct.open core.marker.CopyU8 i2
          let count ← lift (UScalar.cast .Usize i3)
          let (self1, mine1, at2, ok1, why) ←
            engine.Signer.read_loop1 { start := 0#usize, «end» := count } self
              body mine at1 true Abort.Malformed
          if ok1
          then
            let i4 ← engine.total self1.plan
            if self1.done = i4
            then
              let b := core.option.Option.is_none self1.prover
              if b
              then
                let (r2, self2) ← engine.Signer.start_proofs self1
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let (r3, at3) ← engine.read_flag body at2
                  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                  match cf3 with
                  | core.ops.control_flow.ControlFlow.Continue val2 =>
                    if val2
                    then
                      let (r4, self3, at4) ←
                        engine.Signer.read_coin self2 body at3
                      let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                      match cf4 with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        let (r5, at5) ← engine.read_flag body at4
                        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                        match cf5 with
                        | core.ops.control_flow.ControlFlow.Continue val3 =>
                          if val3
                          then
                            let (r6, self4, at6) ←
                              engine.Signer.read_level self3 body at5
                            let cf6 ←
                              core.result.Result.Insts.CoreOpsTry.branch r6
                            match cf6 with
                            | core.ops.control_flow.ControlFlow.Continue _ =>
                              let (r7, at7) ← engine.read_flag body at6
                              let cf7 ←
                                core.result.Result.Insts.CoreOpsTry.branch r7
                              match cf7 with
                              | core.ops.control_flow.ControlFlow.Continue val4
                                =>
                                if val4
                                then
                                  let (r8, self5) ←
                                    engine.Signer.read_end self4 body at7
                                  let cf8 ←
                                    core.result.Result.Insts.CoreOpsTry.branch
                                      r8
                                  match cf8 with
                                  | core.ops.control_flow.ControlFlow.Continue
                                    _ =>
                                    let at8 ← at7 + 32#usize
                                    let i5 := Slice.len body
                                    if at8 != i5
                                    then
                                      ok (core.result.Result.Err
                                        Abort.Malformed, self5, mine1)
                                    else
                                      if at8 = 5#usize
                                      then
                                        ok (core.result.Result.Err
                                          Abort.Malformed, self5, mine1)
                                      else
                                        ok (core.result.Result.Ok (), self5,
                                          mine1)
                                  | core.ops.control_flow.ControlFlow.Break
                                    residual =>
                                    let r9 ←
                                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                        Unit (core.convert.FromSame Abort)
                                        residual
                                    ok (r9, self5, mine1)
                                else
                                  let i5 := Slice.len body
                                  if at7 != i5
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self4, mine1)
                                  else
                                    if at7 = 5#usize
                                    then
                                      ok (core.result.Result.Err
                                        Abort.Malformed, self4, mine1)
                                    else
                                      ok (core.result.Result.Ok (), self4,
                                        mine1)
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                let r8 ←
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    Unit (core.convert.FromSame Abort) residual
                                ok (r8, self4, mine1)
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              let r7 ←
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  Unit (core.convert.FromSame Abort) residual
                              ok (r7, self4, mine1)
                          else
                            let (r6, at6) ← engine.read_flag body at5
                            let cf6 ←
                              core.result.Result.Insts.CoreOpsTry.branch r6
                            match cf6 with
                            | core.ops.control_flow.ControlFlow.Continue val4
                              =>
                              if val4
                              then
                                let (r7, self4) ←
                                  engine.Signer.read_end self3 body at6
                                let cf7 ←
                                  core.result.Result.Insts.CoreOpsTry.branch r7
                                match cf7 with
                                | core.ops.control_flow.ControlFlow.Continue _
                                  =>
                                  let at7 ← at6 + 32#usize
                                  let i5 := Slice.len body
                                  if at7 != i5
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self4, mine1)
                                  else
                                    if at7 = 5#usize
                                    then
                                      ok (core.result.Result.Err
                                        Abort.Malformed, self4, mine1)
                                    else
                                      ok (core.result.Result.Ok (), self4,
                                        mine1)
                                | core.ops.control_flow.ControlFlow.Break
                                  residual =>
                                  let r8 ←
                                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                      Unit (core.convert.FromSame Abort)
                                      residual
                                  ok (r8, self4, mine1)
                              else
                                let i5 := Slice.len body
                                if at6 != i5
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self3, mine1)
                                else
                                  if at6 = 5#usize
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self3, mine1)
                                  else
                                    ok (core.result.Result.Ok (), self3, mine1)
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              let r7 ←
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  Unit (core.convert.FromSame Abort) residual
                              ok (r7, self3, mine1)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r6 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              Unit (core.convert.FromSame Abort) residual
                          ok (r6, self3, mine1)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r5 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            Unit (core.convert.FromSame Abort) residual
                        ok (r5, self3, mine1)
                    else
                      let (r4, at4) ← engine.read_flag body at3
                      let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                      match cf4 with
                      | core.ops.control_flow.ControlFlow.Continue val3 =>
                        if val3
                        then
                          let (r5, self3, at5) ←
                            engine.Signer.read_level self2 body at4
                          let cf5 ←
                            core.result.Result.Insts.CoreOpsTry.branch r5
                          match cf5 with
                          | core.ops.control_flow.ControlFlow.Continue _ =>
                            let (r6, at6) ← engine.read_flag body at5
                            let cf6 ←
                              core.result.Result.Insts.CoreOpsTry.branch r6
                            match cf6 with
                            | core.ops.control_flow.ControlFlow.Continue val4
                              =>
                              if val4
                              then
                                let (r7, self4) ←
                                  engine.Signer.read_end self3 body at6
                                let cf7 ←
                                  core.result.Result.Insts.CoreOpsTry.branch r7
                                match cf7 with
                                | core.ops.control_flow.ControlFlow.Continue _
                                  =>
                                  let at7 ← at6 + 32#usize
                                  let i5 := Slice.len body
                                  if at7 != i5
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self4, mine1)
                                  else
                                    if at7 = 5#usize
                                    then
                                      ok (core.result.Result.Err
                                        Abort.Malformed, self4, mine1)
                                    else
                                      ok (core.result.Result.Ok (), self4,
                                        mine1)
                                | core.ops.control_flow.ControlFlow.Break
                                  residual =>
                                  let r8 ←
                                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                      Unit (core.convert.FromSame Abort)
                                      residual
                                  ok (r8, self4, mine1)
                              else
                                let i5 := Slice.len body
                                if at6 != i5
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self3, mine1)
                                else
                                  if at6 = 5#usize
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self3, mine1)
                                  else
                                    ok (core.result.Result.Ok (), self3, mine1)
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              let r7 ←
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  Unit (core.convert.FromSame Abort) residual
                              ok (r7, self3, mine1)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r6 ←
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                Unit (core.convert.FromSame Abort) residual
                            ok (r6, self3, mine1)
                        else
                          let (r5, at5) ← engine.read_flag body at4
                          let cf5 ←
                            core.result.Result.Insts.CoreOpsTry.branch r5
                          match cf5 with
                          | core.ops.control_flow.ControlFlow.Continue val4 =>
                            if val4
                            then
                              let (r6, self3) ←
                                engine.Signer.read_end self2 body at5
                              let cf6 ←
                                core.result.Result.Insts.CoreOpsTry.branch r6
                              match cf6 with
                              | core.ops.control_flow.ControlFlow.Continue _ =>
                                let at6 ← at5 + 32#usize
                                let i5 := Slice.len body
                                if at6 != i5
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self3, mine1)
                                else
                                  if at6 = 5#usize
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self3, mine1)
                                  else
                                    ok (core.result.Result.Ok (), self3, mine1)
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                let r7 ←
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    Unit (core.convert.FromSame Abort) residual
                                ok (r7, self3, mine1)
                            else
                              let i5 := Slice.len body
                              if at5 != i5
                              then
                                ok (core.result.Result.Err Abort.Malformed,
                                  self2, mine1)
                              else
                                if at5 = 5#usize
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self2, mine1)
                                else
                                  ok (core.result.Result.Ok (), self2, mine1)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r6 ←
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                Unit (core.convert.FromSame Abort) residual
                            ok (r6, self2, mine1)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r5 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            Unit (core.convert.FromSame Abort) residual
                        ok (r5, self2, mine1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r4 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit (core.convert.FromSame Abort) residual
                    ok (r4, self2, mine1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit (core.convert.FromSame Abort) residual
                  ok (r3, self2, mine1)
              else
                let (r2, at3) ← engine.read_flag body at2
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  if val2
                  then
                    let (r3, self2, at4) ←
                      engine.Signer.read_coin self1 body at3
                    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                    match cf3 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let (r4, at5) ← engine.read_flag body at4
                      let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                      match cf4 with
                      | core.ops.control_flow.ControlFlow.Continue val3 =>
                        if val3
                        then
                          let (r5, self3, at6) ←
                            engine.Signer.read_level self2 body at5
                          let cf5 ←
                            core.result.Result.Insts.CoreOpsTry.branch r5
                          match cf5 with
                          | core.ops.control_flow.ControlFlow.Continue _ =>
                            let (r6, at7) ← engine.read_flag body at6
                            let cf6 ←
                              core.result.Result.Insts.CoreOpsTry.branch r6
                            match cf6 with
                            | core.ops.control_flow.ControlFlow.Continue val4
                              =>
                              if val4
                              then
                                let (r7, self4) ←
                                  engine.Signer.read_end self3 body at7
                                let cf7 ←
                                  core.result.Result.Insts.CoreOpsTry.branch r7
                                match cf7 with
                                | core.ops.control_flow.ControlFlow.Continue _
                                  =>
                                  let at8 ← at7 + 32#usize
                                  let i5 := Slice.len body
                                  if at8 != i5
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self4, mine1)
                                  else
                                    if at8 = 5#usize
                                    then
                                      ok (core.result.Result.Err
                                        Abort.Malformed, self4, mine1)
                                    else
                                      ok (core.result.Result.Ok (), self4,
                                        mine1)
                                | core.ops.control_flow.ControlFlow.Break
                                  residual =>
                                  let r8 ←
                                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                      Unit (core.convert.FromSame Abort)
                                      residual
                                  ok (r8, self4, mine1)
                              else
                                let i5 := Slice.len body
                                if at7 != i5
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self3, mine1)
                                else
                                  if at7 = 5#usize
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self3, mine1)
                                  else
                                    ok (core.result.Result.Ok (), self3, mine1)
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              let r7 ←
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  Unit (core.convert.FromSame Abort) residual
                              ok (r7, self3, mine1)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r6 ←
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                Unit (core.convert.FromSame Abort) residual
                            ok (r6, self3, mine1)
                        else
                          let (r5, at6) ← engine.read_flag body at5
                          let cf5 ←
                            core.result.Result.Insts.CoreOpsTry.branch r5
                          match cf5 with
                          | core.ops.control_flow.ControlFlow.Continue val4 =>
                            if val4
                            then
                              let (r6, self3) ←
                                engine.Signer.read_end self2 body at6
                              let cf6 ←
                                core.result.Result.Insts.CoreOpsTry.branch r6
                              match cf6 with
                              | core.ops.control_flow.ControlFlow.Continue _ =>
                                let at7 ← at6 + 32#usize
                                let i5 := Slice.len body
                                if at7 != i5
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self3, mine1)
                                else
                                  if at7 = 5#usize
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self3, mine1)
                                  else
                                    ok (core.result.Result.Ok (), self3, mine1)
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                let r7 ←
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    Unit (core.convert.FromSame Abort) residual
                                ok (r7, self3, mine1)
                            else
                              let i5 := Slice.len body
                              if at6 != i5
                              then
                                ok (core.result.Result.Err Abort.Malformed,
                                  self2, mine1)
                              else
                                if at6 = 5#usize
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self2, mine1)
                                else
                                  ok (core.result.Result.Ok (), self2, mine1)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r6 ←
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                Unit (core.convert.FromSame Abort) residual
                            ok (r6, self2, mine1)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r5 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            Unit (core.convert.FromSame Abort) residual
                        ok (r5, self2, mine1)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r4 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          Unit (core.convert.FromSame Abort) residual
                      ok (r4, self2, mine1)
                  else
                    let (r3, at4) ← engine.read_flag body at3
                    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                    match cf3 with
                    | core.ops.control_flow.ControlFlow.Continue val3 =>
                      if val3
                      then
                        let (r4, self2, at5) ←
                          engine.Signer.read_level self1 body at4
                        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                        match cf4 with
                        | core.ops.control_flow.ControlFlow.Continue _ =>
                          let (r5, at6) ← engine.read_flag body at5
                          let cf5 ←
                            core.result.Result.Insts.CoreOpsTry.branch r5
                          match cf5 with
                          | core.ops.control_flow.ControlFlow.Continue val4 =>
                            if val4
                            then
                              let (r6, self3) ←
                                engine.Signer.read_end self2 body at6
                              let cf6 ←
                                core.result.Result.Insts.CoreOpsTry.branch r6
                              match cf6 with
                              | core.ops.control_flow.ControlFlow.Continue _ =>
                                let at7 ← at6 + 32#usize
                                let i5 := Slice.len body
                                if at7 != i5
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self3, mine1)
                                else
                                  if at7 = 5#usize
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self3, mine1)
                                  else
                                    ok (core.result.Result.Ok (), self3, mine1)
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                let r7 ←
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    Unit (core.convert.FromSame Abort) residual
                                ok (r7, self3, mine1)
                            else
                              let i5 := Slice.len body
                              if at6 != i5
                              then
                                ok (core.result.Result.Err Abort.Malformed,
                                  self2, mine1)
                              else
                                if at6 = 5#usize
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self2, mine1)
                                else
                                  ok (core.result.Result.Ok (), self2, mine1)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r6 ←
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                Unit (core.convert.FromSame Abort) residual
                            ok (r6, self2, mine1)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r5 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              Unit (core.convert.FromSame Abort) residual
                          ok (r5, self2, mine1)
                      else
                        let (r4, at5) ← engine.read_flag body at4
                        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                        match cf4 with
                        | core.ops.control_flow.ControlFlow.Continue val4 =>
                          if val4
                          then
                            let (r5, self2) ←
                              engine.Signer.read_end self1 body at5
                            let cf5 ←
                              core.result.Result.Insts.CoreOpsTry.branch r5
                            match cf5 with
                            | core.ops.control_flow.ControlFlow.Continue _ =>
                              let at6 ← at5 + 32#usize
                              let i5 := Slice.len body
                              if at6 != i5
                              then
                                ok (core.result.Result.Err Abort.Malformed,
                                  self2, mine1)
                              else
                                if at6 = 5#usize
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self2, mine1)
                                else
                                  ok (core.result.Result.Ok (), self2, mine1)
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              let r6 ←
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  Unit (core.convert.FromSame Abort) residual
                              ok (r6, self2, mine1)
                          else
                            let i5 := Slice.len body
                            if at5 != i5
                            then
                              ok (core.result.Result.Err Abort.Malformed,
                                self1, mine1)
                            else
                              if at5 = 5#usize
                              then
                                ok (core.result.Result.Err Abort.Malformed,
                                  self1, mine1)
                              else ok (core.result.Result.Ok (), self1, mine1)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r5 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              Unit (core.convert.FromSame Abort) residual
                          ok (r5, self1, mine1)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r4 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          Unit (core.convert.FromSame Abort) residual
                      ok (r4, self1, mine1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit (core.convert.FromSame Abort) residual
                  ok (r3, self1, mine1)
            else
              let (r2, at3) ← engine.read_flag body at2
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                if val2
                then
                  let (r3, self2, at4) ← engine.Signer.read_coin self1 body at3
                  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                  match cf3 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let (r4, at5) ← engine.read_flag body at4
                    let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                    match cf4 with
                    | core.ops.control_flow.ControlFlow.Continue val3 =>
                      if val3
                      then
                        let (r5, self3, at6) ←
                          engine.Signer.read_level self2 body at5
                        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                        match cf5 with
                        | core.ops.control_flow.ControlFlow.Continue _ =>
                          let (r6, at7) ← engine.read_flag body at6
                          let cf6 ←
                            core.result.Result.Insts.CoreOpsTry.branch r6
                          match cf6 with
                          | core.ops.control_flow.ControlFlow.Continue val4 =>
                            if val4
                            then
                              let (r7, self4) ←
                                engine.Signer.read_end self3 body at7
                              let cf7 ←
                                core.result.Result.Insts.CoreOpsTry.branch r7
                              match cf7 with
                              | core.ops.control_flow.ControlFlow.Continue _ =>
                                let at8 ← at7 + 32#usize
                                let i5 := Slice.len body
                                if at8 != i5
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self4, mine1)
                                else
                                  if at8 = 5#usize
                                  then
                                    ok (core.result.Result.Err Abort.Malformed,
                                      self4, mine1)
                                  else
                                    ok (core.result.Result.Ok (), self4, mine1)
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                let r8 ←
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    Unit (core.convert.FromSame Abort) residual
                                ok (r8, self4, mine1)
                            else
                              let i5 := Slice.len body
                              if at7 != i5
                              then
                                ok (core.result.Result.Err Abort.Malformed,
                                  self3, mine1)
                              else
                                if at7 = 5#usize
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self3, mine1)
                                else
                                  ok (core.result.Result.Ok (), self3, mine1)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r7 ←
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                Unit (core.convert.FromSame Abort) residual
                            ok (r7, self3, mine1)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r6 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              Unit (core.convert.FromSame Abort) residual
                          ok (r6, self3, mine1)
                      else
                        let (r5, at6) ← engine.read_flag body at5
                        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                        match cf5 with
                        | core.ops.control_flow.ControlFlow.Continue val4 =>
                          if val4
                          then
                            let (r6, self3) ←
                              engine.Signer.read_end self2 body at6
                            let cf6 ←
                              core.result.Result.Insts.CoreOpsTry.branch r6
                            match cf6 with
                            | core.ops.control_flow.ControlFlow.Continue _ =>
                              let at7 ← at6 + 32#usize
                              let i5 := Slice.len body
                              if at7 != i5
                              then
                                ok (core.result.Result.Err Abort.Malformed,
                                  self3, mine1)
                              else
                                if at7 = 5#usize
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self3, mine1)
                                else
                                  ok (core.result.Result.Ok (), self3, mine1)
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              let r7 ←
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  Unit (core.convert.FromSame Abort) residual
                              ok (r7, self3, mine1)
                          else
                            let i5 := Slice.len body
                            if at6 != i5
                            then
                              ok (core.result.Result.Err Abort.Malformed,
                                self2, mine1)
                            else
                              if at6 = 5#usize
                              then
                                ok (core.result.Result.Err Abort.Malformed,
                                  self2, mine1)
                              else ok (core.result.Result.Ok (), self2, mine1)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r6 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              Unit (core.convert.FromSame Abort) residual
                          ok (r6, self2, mine1)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r5 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          Unit (core.convert.FromSame Abort) residual
                      ok (r5, self2, mine1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r4 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit (core.convert.FromSame Abort) residual
                    ok (r4, self2, mine1)
                else
                  let (r3, at4) ← engine.read_flag body at3
                  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                  match cf3 with
                  | core.ops.control_flow.ControlFlow.Continue val3 =>
                    if val3
                    then
                      let (r4, self2, at5) ←
                        engine.Signer.read_level self1 body at4
                      let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                      match cf4 with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        let (r5, at6) ← engine.read_flag body at5
                        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                        match cf5 with
                        | core.ops.control_flow.ControlFlow.Continue val4 =>
                          if val4
                          then
                            let (r6, self3) ←
                              engine.Signer.read_end self2 body at6
                            let cf6 ←
                              core.result.Result.Insts.CoreOpsTry.branch r6
                            match cf6 with
                            | core.ops.control_flow.ControlFlow.Continue _ =>
                              let at7 ← at6 + 32#usize
                              let i5 := Slice.len body
                              if at7 != i5
                              then
                                ok (core.result.Result.Err Abort.Malformed,
                                  self3, mine1)
                              else
                                if at7 = 5#usize
                                then
                                  ok (core.result.Result.Err Abort.Malformed,
                                    self3, mine1)
                                else
                                  ok (core.result.Result.Ok (), self3, mine1)
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              let r7 ←
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  Unit (core.convert.FromSame Abort) residual
                              ok (r7, self3, mine1)
                          else
                            let i5 := Slice.len body
                            if at6 != i5
                            then
                              ok (core.result.Result.Err Abort.Malformed,
                                self2, mine1)
                            else
                              if at6 = 5#usize
                              then
                                ok (core.result.Result.Err Abort.Malformed,
                                  self2, mine1)
                              else ok (core.result.Result.Ok (), self2, mine1)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r6 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              Unit (core.convert.FromSame Abort) residual
                          ok (r6, self2, mine1)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r5 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            Unit (core.convert.FromSame Abort) residual
                        ok (r5, self2, mine1)
                    else
                      let (r4, at5) ← engine.read_flag body at4
                      let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                      match cf4 with
                      | core.ops.control_flow.ControlFlow.Continue val4 =>
                        if val4
                        then
                          let (r5, self2) ←
                            engine.Signer.read_end self1 body at5
                          let cf5 ←
                            core.result.Result.Insts.CoreOpsTry.branch r5
                          match cf5 with
                          | core.ops.control_flow.ControlFlow.Continue _ =>
                            let at6 ← at5 + 32#usize
                            let i5 := Slice.len body
                            if at6 != i5
                            then
                              ok (core.result.Result.Err Abort.Malformed,
                                self2, mine1)
                            else
                              if at6 = 5#usize
                              then
                                ok (core.result.Result.Err Abort.Malformed,
                                  self2, mine1)
                              else ok (core.result.Result.Ok (), self2, mine1)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r6 ←
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                Unit (core.convert.FromSame Abort) residual
                            ok (r6, self2, mine1)
                        else
                          let i5 := Slice.len body
                          if at5 != i5
                          then
                            ok (core.result.Result.Err Abort.Malformed, self1,
                              mine1)
                          else
                            if at5 = 5#usize
                            then
                              ok (core.result.Result.Err Abort.Malformed,
                                self1, mine1)
                            else ok (core.result.Result.Ok (), self1, mine1)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r5 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            Unit (core.convert.FromSame Abort) residual
                        ok (r5, self1, mine1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r4 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit (core.convert.FromSame Abort) residual
                    ok (r4, self1, mine1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame Abort) residual
                ok (r3, self1, mine1)
          else ok (core.result.Result.Err why, self1, mine1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r2, self, mine)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self, mine)

/-- [nunatak::engine::{nunatak::engine::Signer}::answer]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.answer
  (self : engine.Signer) (body : Slice Std.U8) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    engine.Signer)
  := do
  let i ← self.count_got + 1#u32
  let halves ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.new (alloc.vec.Vec
      Std.U64))
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) halves
  let (r, self1, v1) ← engine.Signer.read { self with count_got := i } body v
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v2 ← engine.append self1.transcript body
    let halves1 := deref_mut_back v1
    let (v3, _) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) halves1
    let (r1, self2, _) ← engine.Signer.write { self1 with transcript := v2 } v3
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 := alloc.vec.Vec.len val
      if i1 = 5#usize
      then ok (core.result.Result.Ok none, self2)
      else ok (core.result.Result.Ok (some val), self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r2, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [nunatak::engine::unframe]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.unframe
  (common : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize) (first : Bool)
  (number : Std.U32) (transcript : Slice Std.U8) (message : Slice Std.U8) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i := Slice.len message
  if i < 32#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let body ← alloc.slice.Slice.to_vec core.clone.CloneU8 message
    let a ← hash.pad_name sid transcript
    let v ← engine.label (Rust.toStr "pad") first
    let s := alloc.vec.Vec.deref v
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut body)
    let s2 ← engine.pad common a s number s1
    let body1 := deref_mut_back s2
    let i1 := alloc.vec.Vec.len body1
    let «end» ← i1 - 32#usize
    let tag := Array.repeat 32#usize 0#u8
    let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut tag)
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) body1 { start := «end» }
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
    let body2 ← alloc.vec.Vec.truncate Global body1 «end»
    let body3 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) body2
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) body3
    let s6 := alloc.vec.Vec.deref v1
    let v2 ← engine.joined transcript s6
    let data ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v2
    let z ← engine.exchange_key common sid
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let v3 ← engine.label (Rust.toStr "body") first
    let s7 := alloc.vec.Vec.deref v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) data
    let s8 := alloc.vec.Vec.deref v4
    let mac ← hash.mac a1 s7 s8
    let s9 ← lift (Array.to_slice mac)
    let tag1 := to_slice_mut_back s5
    let s10 ← lift (Array.to_slice tag1)
    let b ← engine.equal s9 s10
    let b1 ← ct.open core.core.marker.CopyBool b
    if b1
    then ok (core.result.Result.Ok body3)
    else ok (core.result.Result.Err Abort.Mac)

/-- [nunatak::engine::{nunatak::engine::DealerCheck}::level]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.DealerCheck.level
  (self : engine.DealerCheck) (plain : Slice Std.U8) (size : Std.Usize)
  (coin : proof.Coin field.Gf256) :
  Result ((core.result.Result Unit Abort) × engine.DealerCheck)
  := do
  let (r, i) ← engine.take plain self.at size
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, s, s1) ←
      proof.Second.level field.Gf256.Insts.NunatakFieldFieldU8 self.v2 coin val
        self.with_p
    ok (r1, { v2 := s, with_p := s1, «at» := i })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, { self with «at» := i })

/-- [nunatak::engine::check_levels]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.check_levels_loop.body
  (plain : Slice Std.U8) (sizes : Slice Std.Usize)
  (sid : Array Std.U8 64#usize) (digests : Slice Std.U8)
  (iter : core.ops.range.RangeInclusive Std.Usize) (check : engine.DealerCheck)
  (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.RangeInclusive Std.Usize) ×
    engine.DealerCheck × Bool × Abort) (engine.DealerCheck × Bool × Abort))
  := do
  let (o, iter1) ←
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepUsize iter
  match o with
  | none => ok (done (check, ok1, why))
  | some level =>
    if ok1
    then
      let i ← level - 1#usize
      let i1 ← Slice.index_usize sizes i
      let c ← engine.chain_coin_at sid digests level
      let (step, check1) ← engine.DealerCheck.level check plain i1 c
      match step with
      | core.result.Result.Ok _ => ok (cont (iter1, check1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, check1, false, e))
    else ok (cont (iter1, check, false, why))

/-- [nunatak::engine::check_levels]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.check_levels_loop
  (iter : core.ops.range.RangeInclusive Std.Usize) (plain : Slice Std.U8)
  (sizes : Slice Std.Usize) (sid : Array Std.U8 64#usize)
  (digests : Slice Std.U8) (check : engine.DealerCheck) (ok1 : Bool)
  (why : Abort) :
  Result (engine.DealerCheck × Bool × Abort)
  := do
  loop
    (fun (iter1, check1, ok2, why1) => engine.check_levels_loop.body plain
      sizes sid digests iter1 check1 ok2 why1)
    (iter, check, ok1, why)

/-- [nunatak::engine::check_levels]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.check_levels
  (check : engine.DealerCheck) (plain : Slice Std.U8) (sizes : Slice Std.Usize)
  (sid : Array Std.U8 64#usize) (digests : Slice Std.U8) :
  Result (core.result.Result engine.DealerCheck Abort)
  := do
  let iter ← core.ops.range.RangeInclusive.new 1#usize params.LEVELS
  let (check1, ok1, why) ←
    engine.check_levels_loop iter plain sizes sid digests check true
      Abort.Proof
  if ok1
  then ok (core.result.Result.Ok check1)
  else ok (core.result.Result.Err why)

/-- [nunatak::engine::second_nonce]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.second_nonce
  (kb : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (plan : engine.Plan) (plain : Slice Std.U8) :
  Result (core.result.Result (Std.Usize × (alloc.vec.Vec adder.Part) × (Option
    adder.Shares)) Abort)
  := do
  if plan.fresh = 0#usize
  then ok (core.result.Result.Ok (0#usize, alloc.vec.Vec.new adder.Part, none))
  else
    let i ← engine.NONCE_WORDS
    let i1 ← plan.fresh * i
    let o ← adder.Dealt.decode adder.Side.Nonce i1 plain 0#usize
    let r ← core.option.Option.ok_or o Abort.Malformed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (dealt, next) := val
      let ib ← engine.nonce_indices kb sid plan false
      let p ← engine.second_masks kb sid adder.Side.Nonce plan.fresh
      let shares ← adder.Shares.second adder.Side.Nonce ib dealt p
      let p1 ← adder.dealer_part adder.Side.Nonce ib dealt.carry shares true
      let v ← alloc.vec.Vec.push (alloc.vec.Vec.new adder.Part) p1
      ok (core.result.Result.Ok (next, v, some shares))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.Usize × (alloc.vec.Vec adder.Part) × (Option adder.Shares))
        (core.convert.FromSame Abort) residual

/-- [nunatak::engine::chain_of]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.chain_of_loop0.body
  (sizes : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («end» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «end»)
  | some i =>
    let i1 ← Slice.index_usize sizes i
    let end1 ← «end» + i1
    ok (cont (iter1, end1))

/-- [nunatak::engine::chain_of]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.chain_of_loop0
  (iter : core.ops.range.Range Std.Usize) (sizes : Slice Std.Usize)
  («end» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, end1) => engine.chain_of_loop0.body sizes iter1 end1)
    (iter, «end»)

/-- [nunatak::engine::chain_of]: loop body 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.chain_of_loop1.body
  (plain : Slice Std.U8) (sizes : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (chain : engine.Chain)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.Chain ×
    Std.Usize) engine.Chain)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done chain)
  | some i =>
    let i1 ← Slice.index_usize sizes i
    let i2 ← «at» + i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) plain { start := «at», «end» := i2 }
    let chain1 ← engine.Chain.add chain s
    let i3 ← Slice.index_usize sizes i
    let at1 ← «at» + i3
    ok (cont (iter1, chain1, at1))

/-- [nunatak::engine::chain_of]: loop 1:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.chain_of_loop1
  (iter : core.ops.range.Range Std.Usize) (plain : Slice Std.U8)
  (sizes : Slice Std.Usize) (chain : engine.Chain) («at» : Std.Usize) :
  Result engine.Chain
  := do
  loop
    (fun (iter1, chain1, at1) => engine.chain_of_loop1.body plain sizes iter1
      chain1 at1)
    (iter, chain, «at»)

/-- [nunatak::engine::chain_of]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.chain_of
  (kb : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (plan : engine.Plan) (plain : Slice Std.U8) (sizes : Slice Std.Usize) :
  Result (core.result.Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) ×
    Std.Usize) Abort)
  := do
  let i ← engine.NONCE_WORDS
  let i1 ← plan.fresh * i
  let i2 ← adder.Dealt.bytes adder.Side.Nonce i1
  let i3 := alloc.vec.Vec.len plan.attempts
  let i4 ← engine.COMMIT_WORDS
  let i5 ← i3 * i4
  let i6 ← adder.Dealt.bytes adder.Side.Commit i5
  let dealt ← i2 + i6
  let i7 := Slice.len sizes
  let «end» ←
    engine.chain_of_loop0 { start := 0#usize, «end» := i7 } sizes dealt
  let i8 := Slice.len plain
  if i8 < «end»
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) plain
        { «end» := dealt }
    let chain ← engine.Chain.new kb sid s
    let i9 := Slice.len sizes
    let chain1 ←
      engine.chain_of_loop1 { start := 0#usize, «end» := i9 } plain sizes chain
        dealt
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 chain1.digests
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    ok (core.result.Result.Ok (z, «end»))

/-- [nunatak::engine::open_second]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.open_second
  (keys : engine.Keys) (plan : engine.Plan) (n1 : Array Std.U8 32#usize)
  (n2 : Array Std.U8 32#usize)
  (old_rounding : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (message : Slice Std.U8) :
  Result (core.result.Result (engine.Signer × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let old_rounding1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) old_rounding
  if plan.roles.second != keys.party
  then ok (core.result.Result.Err Abort.Order)
  else
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        old_rounding1
    let i := alloc.vec.Vec.len v
    let i1 := alloc.vec.Vec.len plan.old
    if i != i1
    then ok (core.result.Result.Err Abort.Order)
    else
      let v1 ← engine.request keys.tr plan n1 n2
      let s := alloc.vec.Vec.deref v1
      let sid ← hash.sid s
      let i2 ← Roles.b plan.roles
      let kb ← Array.index_usize keys.pair i2
      let (r, «at») ← engine.take message 0#usize 4#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i3 ← Slice.index_usize val 0#usize
        let i4 ← Slice.index_usize val 1#usize
        let i5 ← Slice.index_usize val 2#usize
        let i6 ← Slice.index_usize val 3#usize
        let i7 ←
          lift (core.num.U32.from_le_bytes
            (Array.make 4#usize [ i3, i4, i5, i6 ]))
        let length ← lift (UScalar.cast .Usize i7)
        let (r1, at1) ← engine.take message «at» length
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s1 ←
            lift (Array.to_slice
              (Array.make 14#usize [
                110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8,
                100#u8, 101#u8, 97#u8, 108#u8, 101#u8, 114#u8
                ]))
          let r2 ← engine.unseal kb sid s1 0#u32 val1
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let count := alloc.vec.Vec.len plan.attempts
            let shape ← engine.lane_shape adder.Proof.Dealer plan.fresh count
            let sizes ← engine.level_bytes shape
            let v2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) val2
            let s2 := alloc.vec.Vec.deref v2
            let s3 := alloc.vec.Vec.deref sizes
            let r3 ← engine.chain_of kb sid plan s2 s3
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let (transcript, at2) := val3
              let v3 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) val2
              let s4 := alloc.vec.Vec.deref v3
              let (r4, at21) ← engine.get s4 at2
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let v4 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    val2
                let s5 := alloc.vec.Vec.deref v4
                let (r5, at22) ← engine.get s5 at21
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  let v5 ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) val2
                  let s6 := alloc.vec.Vec.deref v5
                  let (r6, at23) ← engine.gets s6 at22 params.LEVELS
                  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue val6 =>
                    let v6 ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (zeroize.Zeroize.Blanket
                        U8.Insts.ZeroizeDefaultIsZeroes)) val2
                    let s7 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                        v6 { start := at23 }
                    let r7 ← engine.check_tags s7 count
                    let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                    match cf7 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let i8 ← Roles.c plan.roles
                      let a ← Array.index_usize keys.pair i8
                      let v7 ←
                        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          (zeroize.Zeroize.Blanket
                          U8.Insts.ZeroizeDefaultIsZeroes)) transcript
                      let s8 := alloc.vec.Vec.deref v7
                      let s9 ←
                        core.slice.index.Slice.index
                          (core.slice.index.SliceIndexRangeFromUsizeSlice
                          Std.U8) message { start := at1 }
                      let r8 ← engine.unframe a sid true 0#u32 s8 s9
                      let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                      match cf8 with
                      | core.ops.control_flow.ControlFlow.Continue val7 =>
                        let v8 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            U8.Insts.ZeroizeDefaultIsZeroes)) val2
                        let s10 := alloc.vec.Vec.deref v8
                        let r9 ← engine.second_nonce kb sid plan s10
                        let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r9
                        match cf9 with
                        | core.ops.control_flow.ControlFlow.Continue val8 =>
                          let (place, v9, nonce) := val8
                          let i9 ← engine.COMMIT_WORDS
                          let i10 ← count * i9
                          let v10 ←
                            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                              (alloc.vec.Vec.Insts.ZeroizeZeroize
                              (zeroize.Zeroize.Blanket
                              U8.Insts.ZeroizeDefaultIsZeroes)) val2
                          let s11 := alloc.vec.Vec.deref v10
                          let o ←
                            adder.Dealt.decode adder.Side.Commit i10 s11 place
                          let r10 ← core.option.Option.ok_or o Abort.Malformed
                          let cf10 ←
                            core.result.Result.Insts.CoreOpsTry.branch r10
                          match cf10 with
                          | core.ops.control_flow.ControlFlow.Continue val9 =>
                            let (dealt, next) := val9
                            let ib ←
                              engine.commit_indices kb sid keys.a plan none
                            let p ←
                              engine.second_masks kb sid adder.Side.Commit
                                count
                            let commit ←
                              adder.Shares.second adder.Side.Commit ib dealt p
                            let c_part ←
                              adder.dealer_part adder.Side.Commit ib
                                dealt.carry commit true
                            let s12 := alloc.vec.Vec.deref v9
                            let o1 ← core.slice.Slice.first s12
                            let (vv, l2) ← engine.tables o1 c_part
                            let v11 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (zeroize.Zeroize.Blanket
                                U8.Insts.ZeroizeDefaultIsZeroes)) vv
                            let s13 := alloc.vec.Vec.deref v11
                            let v12 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (zeroize.Zeroize.Blanket
                                U8.Insts.ZeroizeDefaultIsZeroes)) l2
                            let s14 := alloc.vec.Vec.deref v12
                            let r11 ←
                              proof.Second.new
                                field.Gf256.Insts.NunatakFieldFieldU8 shape s13
                                s14
                            let cf11 ←
                              core.result.Result.Insts.CoreOpsTry.branch r11
                            match cf11 with
                            | core.ops.control_flow.ControlFlow.Continue val10
                              =>
                              let s15 ←
                                lift (Array.to_slice
                                  (Array.make 20#usize [
                                    110#u8, 117#u8, 110#u8, 97#u8, 116#u8,
                                    97#u8, 107#u8, 47#u8, 112#u8, 114#u8,
                                    111#u8, 111#u8, 102#u8, 45#u8, 100#u8,
                                    101#u8, 97#u8, 108#u8, 101#u8, 114#u8
                                    ]))
                              let s16 ← hash.stream kb sid s15 0#u32
                              let v13 ←
                                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                                  (zeroize.Zeroize.Blanket
                                  U8.Insts.ZeroizeDefaultIsZeroes)) val2
                              let s17 := alloc.vec.Vec.deref v13
                              let s18 := alloc.vec.Vec.deref sizes
                              let v14 ←
                                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                                  (zeroize.Zeroize.Blanket
                                  U8.Insts.ZeroizeDefaultIsZeroes)) transcript
                              let s19 := alloc.vec.Vec.deref v14
                              let r12 ←
                                engine.check_levels
                                  { v2 := val10, with_p := s16, «at» := next }
                                  s17 s18 sid s19
                              let cf12 ←
                                core.result.Result.Insts.CoreOpsTry.branch r12
                              match cf12 with
                              | core.ops.control_flow.ControlFlow.Continue
                                val11 =>
                                let v15 ←
                                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                                    (zeroize.Zeroize.Blanket
                                    U8.Insts.ZeroizeDefaultIsZeroes))
                                    transcript
                                let s20 := alloc.vec.Vec.deref v15
                                let r13 ← engine.last_point sid s20
                                let cf13 ←
                                  core.result.Result.Insts.CoreOpsTry.branch
                                    r13
                                match cf13 with
                                | core.ops.control_flow.ControlFlow.Continue
                                  val12 =>
                                  let r14 ←
                                    proof.Second.finish
                                      field.Gf256.Insts.NunatakFieldFieldU8
                                      val11.v2 val12
                                  let cf14 ←
                                    core.result.Result.Insts.CoreOpsTry.branch
                                      r14
                                  match cf14 with
                                  | core.ops.control_flow.ControlFlow.Continue
                                    val13 =>
                                    let v16 ←
                                      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                                        (zeroize.Zeroize.Blanket
                                        U8.Insts.ZeroizeDefaultIsZeroes)))
                                        old_rounding1
                                    let s21 := alloc.vec.Vec.deref v16
                                    let v17 ←
                                      alloc.slice.Slice.to_vec
                                        (core.clone.CloneallocvecVec
                                        core.clone.CloneU8) s21
                                    let signer ←
                                      engine.Signer.new false keys plan sid v17
                                        nonce commit
                                    let v18 ←
                                      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                                        (zeroize.Zeroize.Blanket
                                        U8.Insts.ZeroizeDefaultIsZeroes))
                                        transcript
                                    let s22 := alloc.vec.Vec.deref v18
                                    let v19 ←
                                      alloc.slice.Slice.to_vec
                                        core.clone.CloneU8 s22
                                    let r15 ←
                                      engine.coin_bytes (proof.Coin.Point
                                        val12)
                                    let cf15 ←
                                      core.result.Result.Insts.CoreOpsTry.branch
                                        r15
                                    match cf15 with
                                    |
                                      core.ops.control_flow.ControlFlow.Continue
                                      val14 =>
                                      let v20 ←
                                        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                                          (zeroize.Zeroize.Blanket
                                          field.Gf256.Insts.ZeroizeDefaultIsZeroes))
                                          val6
                                      let s23 := alloc.vec.Vec.deref v20
                                      let v21 ←
                                        alloc.slice.Slice.to_vec
                                          field.Gf256.Insts.CoreCloneClone s23
                                      let v22 ←
                                        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                                          (zeroize.Zeroize.Blanket
                                          U8.Insts.ZeroizeDefaultIsZeroes))
                                          val2
                                      let s24 ←
                                        alloc.vec.Vec.index
                                          (core.slice.index.SliceIndexRangeFromUsizeSlice
                                          Std.U8) v22 { start := at23 }
                                      let v23 ←
                                        alloc.slice.Slice.to_vec
                                          core.clone.CloneU8 s24
                                      let v24 ←
                                        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                                          (zeroize.Zeroize.Blanket
                                          U8.Insts.ZeroizeDefaultIsZeroes))
                                          val7
                                      let s25 := alloc.vec.Vec.deref v24
                                      let (r16, signer1) ←
                                        engine.Signer.answer
                                          {
                                            signer
                                              with
                                              swap := val13,
                                              last := val14,
                                              peer_final := (val4, val5),
                                              shown_tags := v21,
                                              tags := v23,
                                              transcript := v19
                                          } s25
                                      let cf16 ←
                                        core.result.Result.Insts.CoreOpsTry.branch
                                          r16
                                      match cf16 with
                                      |
                                        core.ops.control_flow.ControlFlow.Continue
                                        val15 =>
                                        let r17 ←
                                          core.option.Option.ok_or val15
                                            Abort.Order
                                        let cf17 ←
                                          core.result.Result.Insts.CoreOpsTry.branch
                                            r17
                                        match cf17 with
                                        |
                                          core.ops.control_flow.ControlFlow.Continue
                                          val16 =>
                                          ok (core.result.Result.Ok (signer1,
                                            val16))
                                        |
                                          core.ops.control_flow.ControlFlow.Break
                                          residual =>
                                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                            (engine.Signer × (alloc.vec.Vec
                                            Std.U8)) (core.convert.FromSame
                                            Abort) residual
                                      | core.ops.control_flow.ControlFlow.Break
                                        residual =>
                                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                          (engine.Signer × (alloc.vec.Vec
                                          Std.U8)) (core.convert.FromSame
                                          Abort) residual
                                    | core.ops.control_flow.ControlFlow.Break
                                      residual =>
                                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                        (engine.Signer × (alloc.vec.Vec
                                        Std.U8)) (core.convert.FromSame Abort)
                                        residual
                                  | core.ops.control_flow.ControlFlow.Break
                                    residual =>
                                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                      (engine.Signer × (alloc.vec.Vec Std.U8))
                                      (core.convert.FromSame Abort) residual
                                | core.ops.control_flow.ControlFlow.Break
                                  residual =>
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    (engine.Signer × (alloc.vec.Vec Std.U8))
                                    (core.convert.FromSame Abort) residual
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  (engine.Signer × (alloc.vec.Vec Std.U8))
                                  (core.convert.FromSame Abort) residual
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                (engine.Signer × (alloc.vec.Vec Std.U8))
                                (core.convert.FromSame Abort) residual
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              (engine.Signer × (alloc.vec.Vec Std.U8))
                              (core.convert.FromSame Abort) residual
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (engine.Signer × (alloc.vec.Vec Std.U8))
                            (core.convert.FromSame Abort) residual
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (engine.Signer × (alloc.vec.Vec Std.U8))
                          (core.convert.FromSame Abort) residual
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (engine.Signer × (alloc.vec.Vec Std.U8))
                        (core.convert.FromSame Abort) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (engine.Signer × (alloc.vec.Vec Std.U8))
                      (core.convert.FromSame Abort) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (engine.Signer × (alloc.vec.Vec Std.U8))
                    (core.convert.FromSame Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (engine.Signer × (alloc.vec.Vec Std.U8))
                  (core.convert.FromSame Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (engine.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (engine.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (engine.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (engine.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual

/-- [nunatak::engine::MOST_BODIES]
    Source: 'nunatak/src/engine.rs' -/
@[global_simps, irreducible] def _root_.nunatak.engine.MOST_BODIES : Std.U32 := 1024#u32

/-- [nunatak::engine::within_bound]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.within_bound
  (taken : Std.U32) : Result (core.result.Result Unit Abort) := do
  if taken >= engine.MOST_BODIES
  then ok (core.result.Result.Err Abort.Order)
  else ok (core.result.Result.Ok ())

/-- [nunatak::engine::{nunatak::engine::Signer}::finished]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.finished (self : engine.Signer) : Result Bool := do
  if self.ended
  then
    if self.peer_ended
    then
      if self.peer_ok
      then if self.swapped
           then ok (¬ self.failed)
           else ok false
      else ok false
    else ok false
  else ok false

/-- [nunatak::engine::{nunatak::engine::Signer}::exchange]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.exchange
  (self : engine.Signer) (message : Slice Std.U8) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    engine.Signer)
  := do
  if self.failed
  then ok (core.result.Result.Err Abort.Order, self)
  else
    let r ← engine.within_bound self.count_got
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s := alloc.vec.Vec.deref self.transcript
      let r1 ←
        engine.unframe self.common self.sid (¬ self.first) self.count_got s
          message
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) val
        let s1 := alloc.vec.Vec.deref v
        let (r2, self1) ← engine.Signer.answer { self with failed := true } s1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let b := core.option.Option.is_none val1
          if b
          then
            let b1 ← engine.Signer.finished { self1 with failed := false }
            if b1
            then
              ok (core.result.Result.Ok val1, { self1 with failed := false })
            else
              ok (core.result.Result.Err Abort.Order,
                { self1 with failed := true })
          else ok (core.result.Result.Ok val1, { self1 with failed := false })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
              residual
          ok (r3, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
            residual
        ok (r2, { self with failed := true })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r1, { self with failed := true })

/-- [nunatak::engine::{nunatak::engine::Signer}::awaits_reply]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.awaits_reply (self : engine.Signer) : Result Bool := do
  ok (¬ (self.ended && self.peer_ended))

/-- [nunatak::engine::{nunatak::engine::Signer}::fresh_roundings]: loop body 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop_body]
def _root_.nunatak.engine.Signer.fresh_roundings_loop.body
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8))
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
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) all j
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [nunatak::engine::{nunatak::engine::Signer}::fresh_roundings]: loop 0:
    Source: 'nunatak/src/engine.rs' -/
@[rust_loop]
def _root_.nunatak.engine.Signer.fresh_roundings_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => engine.Signer.fresh_roundings_loop.body all iter1
      out1)
    (iter, out)

/-- [nunatak::engine::{nunatak::engine::Signer}::fresh_roundings]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.fresh_roundings
  (self : engine.Signer) : Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) := do
  if self.plan.fresh = 0#usize
  then ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
  else
    let all ← engine.Signer.roundings self
    let out ←
      engine.Signer.fresh_roundings_loop
        { start := 0#usize, «end» := self.plan.fresh } (alloc.vec.Vec.new
        (alloc.vec.Vec Std.U8)) all
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) all
    ok out

/-- [nunatak::engine::{nunatak::engine::Signer}::prepared]:
    Source: 'nunatak/src/engine.rs' -/
def _root_.nunatak.engine.Signer.prepared
  (self : engine.Signer) :
  Result (core.result.Result engine.Prepared Abort)
  := do
  let b ← engine.Signer.finished self
  if b
  then
    let o ← core.option.Option.as_ref self.commit
    let r ← core.option.Option.ok_or o Abort.Order
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let p ← adder.Evaluator.output val
      let v ← adder.Planes.unslice p
      let values ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
      let rounding ← engine.Signer.fresh_roundings self
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) values
      let s := alloc.vec.Vec.deref v1
      let i := alloc.vec.Vec.len self.plan.attempts
      let masked ← engine.masked_of s i
      let p1 ← engine.Plan.Insts.CoreCloneClone.clone self.plan
      let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.tags
      ok (core.result.Result.Ok
        { sid := self.sid, plan := p1, rounding, masked, tags := v2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        engine.Prepared (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Err Abort.Order)

/-- Trait implementation: [nunatak::engine::{impl core::ops::drop::Drop for nunatak::engine::Coins}]
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.Coins.Insts.CoreOpsDropDrop : core.ops.drop.Drop engine.Coins := {
  drop := engine.Coins.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak::engine::{impl core::ops::drop::Drop for nunatak::engine::Chain}]
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.Chain.Insts.CoreOpsDropDrop : core.ops.drop.Drop engine.Chain := {
  drop := engine.Chain.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak::engine::{impl core::ops::drop::Drop for nunatak::engine::Deal}]
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.Deal.Insts.CoreOpsDropDrop : core.ops.drop.Drop engine.Deal := {
  drop := engine.Deal.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak::engine::{impl core::ops::drop::Drop for nunatak::engine::DealerRun}]
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.DealerRun.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  engine.DealerRun := {
  drop := engine.DealerRun.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak::engine::{impl core::ops::drop::Drop for nunatak::engine::Prepared}]
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.Prepared.Insts.CoreOpsDropDrop : core.ops.drop.Drop engine.Prepared
  := {
  drop := engine.Prepared.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak::engine::{impl core::ops::drop::Drop for nunatak::engine::Signer}]
    Source: 'nunatak/src/engine.rs' -/
@[reducible]
def _root_.nunatak.engine.Signer.Insts.CoreOpsDropDrop : core.ops.drop.Drop engine.Signer := {
  drop := engine.Signer.Insts.CoreOpsDropDrop.drop
}

end nunatak
