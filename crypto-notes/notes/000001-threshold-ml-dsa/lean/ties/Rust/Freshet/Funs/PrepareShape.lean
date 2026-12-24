-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
import Rust.Freshet.Funs.Members
import Rust.Freshet.Funs.Setting
import Rust.Freshet.Funs.Table
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::prepare::shape::ECHO_LEN]
    Source: 'freshet/src/prepare/shape.rs' -/
@[global_simps, irreducible] def _root_.freshet.prepare.shape.ECHO_LEN : Std.Usize := 32#usize

/-- [freshet::prepare::shape::KEM_LEN]
    Source: 'freshet/src/prepare/shape.rs' -/
@[global_simps, irreducible]
def _root_.freshet.prepare.shape.KEM_LEN : Std.Usize := 1568#usize

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::fits]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.fits
  (self : prepare.shape.Shape) (group : prepare.shape.Group) :
  Result (core.result.Result Unit Abort)
  := do
  let r ← table.Terms.count group.setting self.first self.views self.span
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ← members.Members.fit group.members group.setting
    if b
    then
      let b1 ← alloc.vec.Vec.is_empty Global self.note
      if b1
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let i := alloc.vec.Vec.len self.note
        if i > 255#usize
        then ok (core.result.Result.Err Abort.Malformed)
        else
          if self.spare_nonces >= 1024#usize
          then ok (core.result.Result.Err Abort.Malformed)
          else
            if self.spare_keys >= 1024#usize
            then ok (core.result.Result.Err Abort.Malformed)
            else ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Abort) residual

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::terms]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.terms
  (self : prepare.shape.Shape) (keys : alloc.vec.Vec Std.U8) :
  Result table.Terms
  := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.note
  ok
    {
      note := v,
      first := self.first,
      views := self.views,
      span := self.span,
      keys
    }

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::encode]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.encode
  (self : prepare.shape.Shape) : Result (alloc.vec.Vec Std.U8) := do
  let t ← prepare.shape.Shape.terms self (alloc.vec.Vec.new Std.U8)
  let out ← table.Terms.encode t
  let i ← lift (UScalar.cast .U16 self.spare_nonces)
  let a ← lift (core.num.U16.to_be_bytes i)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let i1 ← lift (UScalar.cast .U16 self.spare_keys)
  let a1 ← lift (core.num.U16.to_be_bytes i1)
  let s1 ← lift (Array.to_slice a1)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  alloc.vec.Vec.push out2 self.attempt

/-- [freshet::prepare::shape::{impl core::clone::Clone for freshet::prepare::shape::Shape}::clone]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.Insts.CoreCloneClone.clone
  (self : prepare.shape.Shape) : Result prepare.shape.Shape := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.note
  let i ← lift (core.clone.impls.CloneU64.clone self.first)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.views)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.span)
  let i3 ← lift (core.clone.impls.CloneUsize.clone self.spare_nonces)
  let i4 ← lift (core.clone.impls.CloneUsize.clone self.spare_keys)
  let i5 ← lift (core.clone.impls.CloneU8.clone self.attempt)
  ok
    {
      note := v,
      first := i,
      views := i1,
      span := i2,
      spare_nonces := i3,
      spare_keys := i4,
      attempt := i5
    }

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::name]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Group.name
  (self : prepare.shape.Group) : Result (Array Std.U8 96#usize) := do
  let out := Array.repeat 96#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := 32#usize }
  let s1 ← lift (Array.to_slice self.basis.rho)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let out1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) out1
      { start := 32#usize }
  let s4 ← lift (Array.to_slice self.members.hash)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  ok (index_mut_back1 s5)

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::keys]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.keys
  (self : prepare.shape.Shape) : Result Std.Usize := do
  let i ← self.views + self.span
  let i1 ← i - 1#usize
  i1 / self.span

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::key_lots]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.key_lots
  (self : prepare.shape.Shape) : Result Std.Usize := do
  let i ← prepare.shape.Shape.keys self
  let i1 ← 1#usize + self.spare_keys
  i * i1

/-- [freshet::prepare::shape::HIGH_TESTS]
    Source: 'freshet/src/prepare/shape.rs' -/
@[global_simps, irreducible]
def _root_.freshet.prepare.shape.HIGH_TESTS : Std.Usize := 10#usize

/-- [freshet::prepare::shape::LOW_TESTS]
    Source: 'freshet/src/prepare/shape.rs' -/
@[global_simps, irreducible]
def _root_.freshet.prepare.shape.LOW_TESTS : Std.Usize := 16#usize

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::scores]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Group.scores
  (self : prepare.shape.Group) : Result Std.Usize := do
  let i ← self.setting.f + 1#usize
  let i1 ← prepare.shape.LOW_TESTS * i
  let i2 ← self.setting.degree + 1#usize
  let i3 ← prepare.shape.HIGH_TESTS * i2
  i1 + i3

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::roots_at]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Group.roots_at
  (self : prepare.shape.Group) : Result Std.Usize := do
  let i ← 64#usize * self.setting.n
  128#usize + i

/-- [freshet::prepare::shape::LEAF_LEN]
    Source: 'freshet/src/prepare/shape.rs' -/
@[global_simps, irreducible] def _root_.freshet.prepare.shape.LEAF_LEN : Std.Usize := 48#usize

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::scores_at]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Group.scores_at
  (self : prepare.shape.Group) : Result Std.Usize := do
  let i ← prepare.shape.Group.roots_at self
  let i1 ← prepare.shape.LEAF_LEN * self.setting.n
  i + i1

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::header_len]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Group.header_len
  (self : prepare.shape.Group) : Result Std.Usize := do
  let i ← prepare.shape.Group.scores_at self
  let i1 ← prepare.shape.Group.scores self
  let i2 ← range_keys.wire.packed i1
  i + i2

/-- [freshet::prepare::shape::ONCE_LEN]
    Source: 'freshet/src/prepare/shape.rs' -/
@[global_simps, irreducible]
def _root_.freshet.prepare.shape.ONCE_LEN : Std.Usize := 2592#usize

/-- [freshet::prepare::shape::SEAL_LEN]
    Source: 'freshet/src/prepare/shape.rs' -/
@[global_simps, irreducible]
def _root_.freshet.prepare.shape.SEAL_LEN : Result Std.Usize :=
  prepare.shape.ONCE_LEN + 4627#usize

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::front_len]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.front_len
  (self : prepare.shape.Shape) (group : prepare.shape.Group) :
  Result Std.Usize
  := do
  let i ← prepare.shape.Group.header_len group
  let i1 ← prepare.shape.SEAL_LEN
  let i2 ← i + i1
  let i3 ← prepare.shape.Shape.key_lots self
  let i4 ← 64#usize * i3
  i2 + i4

/-- [freshet::prepare::shape::KEY_BODY_LEN]
    Source: 'freshet/src/prepare/shape.rs' -/
@[global_simps, irreducible]
def _root_.freshet.prepare.shape.KEY_BODY_LEN : Result Std.Usize :=
  nilas.vector.packed_len nilas.suite.K nilas.vector.Q_BITS

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::body_at]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.body_at
  (self : prepare.shape.Shape) (group : prepare.shape.Group) (a : Std.Usize) :
  Result Std.Usize
  := do
  let i ← prepare.shape.Shape.key_lots self
  if a < i
  then let i1 ← prepare.shape.KEY_BODY_LEN
       i1 * a
  else
    let i1 ← prepare.shape.Shape.key_lots self
    let i2 ← prepare.shape.KEY_BODY_LEN
    let i3 ← i2 * i1
    let i4 ← nilas.vector.packed_len nilas.suite.K group.setting.bits
    let i5 ← prepare.shape.Shape.key_lots self
    let i6 ← a - i5
    let i7 ← i4 * i6
    i3 + i7

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::kept]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.kept
  (self : prepare.shape.Shape) (group : prepare.shape.Group) :
  Result Std.Usize
  := do
  let i ← group.setting.f + 1#usize
  let i1 ← self.views * i
  let i2 ← i1 + group.setting.n
  let i3 ← i2 - 1#usize
  i3 / group.setting.n

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::lots]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.lots
  (self : prepare.shape.Shape) (group : prepare.shape.Group) :
  Result Std.Usize
  := do
  let i ← prepare.shape.Shape.key_lots self
  let i1 ← prepare.shape.Shape.kept self group
  let i2 ← i + i1
  i2 + self.spare_nonces

/-- [freshet::prepare::shape::OPENING_LEN]
    Source: 'freshet/src/prepare/shape.rs' -/
@[global_simps, irreducible]
def _root_.freshet.prepare.shape.OPENING_LEN : Std.Usize := 48#usize

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::listed_at]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.listed_at
  (self : prepare.shape.Shape) (group : prepare.shape.Group) (a : Std.Usize) :
  Result Std.Usize
  := do
  let i ← prepare.shape.Shape.lots self group
  let i1 ← prepare.shape.Shape.body_at self group i
  let i2 ← prepare.shape.Shape.key_lots self
  let i3 ← a - i2
  let i4 ← prepare.shape.OPENING_LEN * i3
  i1 + i4

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::width]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Group.width
  (self : prepare.shape.Group) : Result Std.Usize := do
  256#usize * self.setting.groups

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::high]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.high
  (self : prepare.shape.Shape) (group : prepare.shape.Group) :
  Result Std.Usize
  := do
  let i ← prepare.shape.Group.width group
  let i1 ← prepare.shape.Shape.lots self group
  let i2 ← i * i1
  i2 + prepare.shape.HIGH_TESTS

/-- [freshet::prepare::shape::SEED]
    Source: 'freshet/src/prepare/shape.rs' -/
@[global_simps, irreducible] def _root_.freshet.prepare.shape.SEED : Std.Usize := 17#usize

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::openings_at]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.openings_at
  (self : prepare.shape.Shape) (group : prepare.shape.Group) :
  Result Std.Usize
  := do
  let i ← prepare.shape.Shape.lots self group
  prepare.shape.SEED * i

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::master_at]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.master_at
  (self : prepare.shape.Shape) (group : prepare.shape.Group) :
  Result Std.Usize
  := do
  let i ← prepare.shape.Shape.openings_at self group
  let i1 ← prepare.shape.Shape.key_lots self
  let i2 ← prepare.shape.SEED * i1
  i + i2

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::locks_at]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.locks_at
  (self : prepare.shape.Shape) (group : prepare.shape.Group) :
  Result Std.Usize
  := do
  let i ← prepare.shape.Shape.master_at self group
  i + prepare.shape.SEED

/-- [freshet::prepare::shape::VIEW]
    Source: 'freshet/src/prepare/shape.rs' -/
@[global_simps, irreducible]
def _root_.freshet.prepare.shape.VIEW : Result Std.Usize := 9#usize * setting.LOCKS

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::low]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.low
  (self : prepare.shape.Shape) (group : prepare.shape.Group) :
  Result Std.Usize
  := do
  let i ← prepare.shape.Shape.locks_at self group
  let i1 ← prepare.shape.VIEW
  let i2 ← i1 * self.views
  let i3 ← i + i2
  i3 + prepare.shape.LOW_TESTS

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::streams]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Group.streams
  (self : prepare.shape.Group) (i : Std.Usize) (l : Std.Usize) :
  Result Bool
  := do
  let i1 ← l + self.setting.n
  let i2 ← i1 - i
  let ahead ← i2 % self.setting.n
  if ahead >= 1#usize
  then ok (ahead <= self.setting.f)
  else ok false

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::parcel_len]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.parcel_len
  (self : prepare.shape.Shape) (group : prepare.shape.Group) (i : Std.Usize)
  (l : Std.Usize) :
  Result Std.Usize
  := do
  let b ← prepare.shape.Group.streams group i l
  if b
  then ok prepare.shape.KEM_LEN
  else
    let i1 ← prepare.shape.Shape.low self group
    let i2 ← prepare.shape.Shape.high self group
    let i3 ← i1 + i2
    let i4 ← range_keys.wire.packed i3
    prepare.shape.KEM_LEN + i4

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::followed]: loop body 0:
    Source: 'freshet/src/prepare/shape.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.shape.Group.followed_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some j =>
    let i2 ← i1 + j
    let i3 ← i2 % i
    let i4 ← i3 + 1#usize
    let i5 ← lift (UScalar.cast .U32 i4)
    let points1 ← alloc.vec.Vec.push points i5
    ok (cont (iter1, points1))

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::followed]: loop 0:
    Source: 'freshet/src/prepare/shape.rs' -/
@[rust_loop]
def _root_.freshet.prepare.shape.Group.followed_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (points : alloc.vec.Vec Std.U32) (i1 : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, points1) => prepare.shape.Group.followed_loop.body i i1 iter1
      points1)
    (iter, points)

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::followed]:
    Source: 'freshet/src/prepare/shape.rs' -/
@[reducible]
def _root_.freshet.prepare.shape.Group.followed
  (self : prepare.shape.Group) (points : alloc.vec.Vec Std.U32) (i : Std.Usize)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  prepare.shape.Group.followed_loop
    { start := 0#usize, «end» := self.setting.f } self.setting.n points i

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::high_base]: loop body 0:
    Source: 'freshet/src/prepare/shape.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.shape.Group.high_base_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some s =>
    let i8 ←
      setting.Setting.slot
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
        } s
    let points1 ← alloc.vec.Vec.push points i8
    ok (cont (iter1, points1))

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::high_base]: loop 0:
    Source: 'freshet/src/prepare/shape.rs' -/
@[rust_loop]
def _root_.freshet.prepare.shape.Group.high_base_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (points : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, points1) => prepare.shape.Group.high_base_loop.body i i1 i2 i3
      i4 i5 i6 i7 a v iter1 points1)
    (iter, points)

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::high_base]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Group.high_base
  (self : prepare.shape.Group) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let points ←
    prepare.shape.Group.high_base_loop
      { start := 0#usize, «end» := self.setting.slots } self.setting.n
      self.setting.f self.setting.t self.setting.slots self.setting.degree
      self.setting.groups self.setting.bits self.setting.span
      self.setting.nonce_second self.setting.inverses (alloc.vec.Vec.new
      Std.U32)
  prepare.shape.Group.followed self points i

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::low_base]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Group.low_base
  (self : prepare.shape.Group) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 1#usize
  prepare.shape.Group.followed self v i

/-- [freshet::prepare::shape::CHUNK]
    Source: 'freshet/src/prepare/shape.rs' -/
@[global_simps, irreducible] def _root_.freshet.prepare.shape.CHUNK : Std.Usize := 128#usize

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::spares]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.spares
  (self : prepare.shape.Shape) : Result Std.Usize := do
  let i ← prepare.shape.Shape.keys self
  let i1 ← i * self.spare_keys
  i1 + self.spare_nonces

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::opened]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.opened
  (self : prepare.shape.Shape) : Result Std.Usize := do
  let i ← prepare.shape.Shape.spares self
  let i1 ← prepare.shape.Shape.keys self
  let i2 ← i1 * self.spare_keys
  let i3 ← i + i2
  prepare.shape.SEED * i3

/-- [freshet::prepare::shape::SPOT_TESTS]
    Source: 'freshet/src/prepare/shape.rs' -/
@[global_simps, irreducible]
def _root_.freshet.prepare.shape.SPOT_TESTS : Std.Usize := 2#usize

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::showing_len]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.showing_len
  (self : prepare.shape.Shape) (group : prepare.shape.Group) :
  Result Std.Usize
  := do
  let i ← prepare.shape.Shape.lots self group
  let i1 ← prepare.shape.LEAF_LEN * i
  let i2 ← setting.Setting.share_len group.setting
  let i3 ← 32#usize + i2
  let i4 ← prepare.shape.Shape.spares self
  let i5 ← i3 * i4
  i1 + i5

/-- [freshet::prepare::shape::SEED_LEN]
    Source: 'freshet/src/prepare/shape.rs' -/
@[global_simps, irreducible]
def _root_.freshet.prepare.shape.SEED_LEN : Result Std.Usize := 3#usize * prepare.shape.SEED

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::nonces]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.nonces
  (self : prepare.shape.Shape) (group : prepare.shape.Group)
  (passing : Std.Usize) :
  Result Std.Usize
  := do
  let i ← prepare.shape.Shape.kept self group
  let i1 ← passing * i
  let i2 ← group.setting.f + 1#usize
  let room ← i1 / i2
  if room < self.views
  then ok room
  else ok self.views

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::shown_join_len]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Group.shown_join_len
  (self : prepare.shape.Group) : Result Std.Usize := do
  let i ← 64#usize * self.setting.n
  let i1 ← i + prepare.shape.KEM_LEN
  i1 + nilas.suite.SIG_LEN

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::rising]: loop body 0:
    Source: 'freshet/src/prepare/shape.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.shape.Group.rising_loop.body
  (parties : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : prepare.shape.Group) (good : Bool) (last : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prepare.shape.Group ×
    Bool × Std.U8) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let i ← Slice.index_usize parties j
    let (self1, good1, iter2) ←
      if i <= last
      then ok (self, false, iter1)
      else
        do
        let i1 ← Slice.index_usize parties j
        let i2 ← lift (UScalar.cast .Usize i1)
        let b ← if i2 > self.setting.n
                then ok false
                else ok good
        ok (self, b, iter1)
    let last1 ← Slice.index_usize parties j
    ok (cont (iter2, self1, good1, last1))

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::rising]: loop 0:
    Source: 'freshet/src/prepare/shape.rs' -/
@[rust_loop]
def _root_.freshet.prepare.shape.Group.rising_loop
  (iter : core.ops.range.Range Std.Usize) (self : prepare.shape.Group)
  (parties : Slice Std.U8) (good : Bool) (last : Std.U8) :
  Result Bool
  := do
  loop
    (fun (iter1, self1, good1, last1) => prepare.shape.Group.rising_loop.body
      parties iter1 self1 good1 last1)
    (iter, self, good, last)

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::rising]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Group.rising
  (self : prepare.shape.Group) (parties : Slice Std.U8) : Result Bool := do
  let i := Slice.len parties
  prepare.shape.Group.rising_loop { start := 0#usize, «end» := i } self parties
    true 0#u8

/-- [freshet::prepare::shape::{freshet::prepare::shape::Group}::new]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Group.new
  (setting1 : setting.Setting) (members1 : members.Members)
  (domain : Array Std.U8 32#usize) :
  Result prepare.shape.Group
  := do
  let s ← setting.Setting.Insts.CoreCloneClone.clone setting1
  let s1 ←
    lift (Array.to_slice
      (Array.make 11#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 114#u8,
        104#u8, 111#u8
        ]))
  let s2 ← lift (Array.to_slice domain)
  let b ← nilas.list.Basis.under s1 s2
  ok { setting := s, members := members1, basis := b }

/-- Trait implementation: [freshet::prepare::shape::{impl core::clone::Clone for freshet::prepare::shape::Shape}]
    Source: 'freshet/src/prepare/shape.rs' -/
@[reducible]
def _root_.freshet.prepare.shape.Shape.Insts.CoreCloneClone : core.clone.Clone
  prepare.shape.Shape := {
  clone := prepare.shape.Shape.Insts.CoreCloneClone.clone
}

/-- [freshet::prepare::shape::{impl core::fmt::Debug for freshet::prepare::shape::Shape}::fmt]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.Insts.CoreFmtDebug.fmt
  (self : prepare.shape.Shape) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ (core.fmt.DebugVec core.fmt.DebugU8) self.note
  let dyn1 := Dyn.mk _ core.fmt.DebugU64 self.first
  let dyn2 := Dyn.mk _ core.fmt.DebugUsize self.views
  let dyn3 := Dyn.mk _ core.fmt.DebugUsize self.span
  let dyn4 := Dyn.mk _ core.fmt.DebugUsize self.spare_nonces
  let dyn5 := Dyn.mk _ core.fmt.DebugUsize self.spare_keys
  let dyn6 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugU8) self.attempt
  let values :=
    Array.to_slice
      (Array.make 7#usize [ dyn, dyn1, dyn2, dyn3, dyn4, dyn5, dyn6 ])
  let s ←
    lift (Array.to_slice
      (Array.make 7#usize [
        Rust.toStr "note", Rust.toStr "first", Rust.toStr "views", Rust.toStr "span", Rust.toStr
        "spare_nonces", Rust.toStr "spare_keys", Rust.toStr "attempt"
        ]))
  core.fmt.Formatter.debug_struct_fields_finish f (Rust.toStr "Shape") s values

/-- Trait implementation: [freshet::prepare::shape::{impl core::fmt::Debug for freshet::prepare::shape::Shape}]
    Source: 'freshet/src/prepare/shape.rs' -/
@[reducible]
def _root_.freshet.prepare.shape.Shape.Insts.CoreFmtDebug : core.fmt.Debug prepare.shape.Shape
  := {
  fmt := prepare.shape.Shape.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [freshet::prepare::shape::{impl core::marker::StructuralPartialEq for freshet::prepare::shape::Shape}]
    Source: 'freshet/src/prepare/shape.rs' -/
@[reducible]
def _root_.freshet.prepare.shape.Shape.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq prepare.shape.Shape := {
}

/-- [freshet::prepare::shape::{impl core::cmp::PartialEq<freshet::prepare::shape::Shape> for freshet::prepare::shape::Shape}::eq]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.Insts.CoreCmpPartialEqShape.eq
  (self : prepare.shape.Shape) (other : prepare.shape.Shape) :
  Result Bool
  := do
  if self.first = other.first
  then
    if self.attempt = other.attempt
    then
      let b ←
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.note
          other.note
      if b
      then
        if self.views = other.views
        then
          if self.span = other.span
          then
            if self.spare_nonces = other.spare_nonces
            then ok (self.spare_keys = other.spare_keys)
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [freshet::prepare::shape::{impl core::cmp::PartialEq<freshet::prepare::shape::Shape> for freshet::prepare::shape::Shape}]
    Source: 'freshet/src/prepare/shape.rs' -/
@[reducible]
impl_def prepare.shape.Shape.Insts.CoreCmpPartialEqShape : core.cmp.PartialEq
  prepare.shape.Shape prepare.shape.Shape := {
  eq := prepare.shape.Shape.Insts.CoreCmpPartialEqShape.eq
  ne := core.cmp.PartialEq.ne.trait_default
    prepare.shape.Shape.Insts.CoreCmpPartialEqShape
}

/-- [freshet::prepare::shape::{impl core::cmp::Eq for freshet::prepare::shape::Shape}::assert_fields_are_eq]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.Insts.CoreCmpEq.assert_fields_are_eq
  (self : prepare.shape.Shape) : Result Unit := do
  ok ()

/-- Trait implementation: [freshet::prepare::shape::{impl core::cmp::Eq for freshet::prepare::shape::Shape}]
    Source: 'freshet/src/prepare/shape.rs' -/
@[reducible]
def _root_.freshet.prepare.shape.Shape.Insts.CoreCmpEq : core.cmp.Eq prepare.shape.Shape := {
  partialEqInst := prepare.shape.Shape.Insts.CoreCmpPartialEqShape
  assert_fields_are_eq :=
    prepare.shape.Shape.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [freshet::prepare::shape::{freshet::prepare::shape::Shape}::new]:
    Source: 'freshet/src/prepare/shape.rs' -/
def _root_.freshet.prepare.shape.Shape.new
  (note : Slice Std.U8) (first : Std.U64) (views : Std.Usize)
  (span : Std.Usize) :
  Result prepare.shape.Shape
  := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 note
  ok
    {
      note := v,
      first,
      views,
      span,
      spare_nonces := 48#usize,
      spare_keys := 15#usize,
      attempt := 0#u8
    }

end freshet
