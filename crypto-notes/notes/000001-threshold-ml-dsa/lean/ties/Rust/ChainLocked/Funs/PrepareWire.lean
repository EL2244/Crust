-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLocked.Types
import Rust.ChainLocked.Models
import Rust.ChainLocked.Ext
import Rust.ChainLocked.Funs.AllocSrcVecMod
import Rust.ChainLocked.Funs.CoreSrcBorrow
import Rust.ChainLocked.Funs.ZeroizeSrcLib
import Rust.Std.Extra.Bytes
import Rust.Std.Extra.MapIter
import Rust.Std.Extra.MapMore
import Rust.Std.Extra.Numbers
import Rust.Std.Extra.VecDeque
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

variable [X : Ext]

/-- [chain_locked::prepare::wire::REPLY]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.REPLY : Std.U8 := 16#u8

/-- [chain_locked::prepare::wire::FETCH]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.FETCH : Std.U8 := 11#u8

/-- [chain_locked::prepare::wire::SUPPLY]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible]
def _root_.chain_locked.prepare.wire.SUPPLY : Result Std.U8 :=
  prepare.wire.REPLY + prepare.wire.FETCH

/-- [chain_locked::prepare::wire::RELAY]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.RELAY : Std.U8 := 12#u8

/-- [chain_locked::prepare::wire::LIST]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.LIST : Std.U8 := 3#u8

/-- [chain_locked::prepare::wire::COLUMN]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.COLUMN : Std.U8 := 33#u8

/-- [chain_locked::prepare::wire::PARCEL]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.PARCEL : Std.U8 := 32#u8

/-- [chain_locked::prepare::wire::{impl core::cmp::PartialEq<chain_locked::prepare::wire::Head> for chain_locked::prepare::wire::Head}::eq]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Head.Insts.CoreCmpPartialEqHead.eq
  (self : prepare.wire.Head) (other : prepare.wire.Head) : Result Bool := do
  if self.epoch = other.epoch
  then
    if self.attempt = other.attempt
    then
      if self.kind = other.kind
      then
        if self.about = other.about
        then
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 
            self.term other.term
        else ok false
      else ok false
    else ok false
  else ok false

/-- [chain_locked::prepare::wire::CARD]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.CARD : Std.U8 := 34#u8

/-- [chain_locked::prepare::wire::packed]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.packed (values : Std.Usize) : Result Std.Usize := do
  let i ← 23#usize * values
  core.num.Usize.div_ceil i 8#usize

/-- [chain_locked::prepare::wire::DIGEST]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.DIGEST : Std.Usize := 48#usize

/-- [chain_locked::prepare::wire::longest]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.longest
  (group : freshet.prepare.shape.Group) (shape : freshet.prepare.shape.Shape)
  (kind : Std.U8) :
  Result Std.Usize
  := do
  let d ← group.setting.f + 1#usize
  let i ← freshet.prepare.shape.Shape.low shape group
  let i1 ← freshet.prepare.shape.Shape.high shape group
  let i2 ← i + i1
  let i3 ← prepare.wire.packed i2
  let parcel ← freshet.prepare.shape.KEM_LEN + i3
  match kind with
  | 1#uscalar => 64#usize * group.setting.n
  | 3#uscalar => prepare.wire.DIGEST * group.setting.n
  | 2#uscalar =>
    let i4 ← freshet.prepare.shape.Group.shown_join_len group
    let i5 ← 1#usize + i4
    group.setting.n * i5
  | 5#uscalar =>
    let i4 ← group.setting.n + 1#usize
    freshet.prepare.shape.ECHO_LEN * i4
  | 6#uscalar =>
    let i4 ← group.setting.n + 1#usize
    freshet.prepare.shape.ECHO_LEN * i4
  | 9#uscalar =>
    let i4 ← group.setting.n + 1#usize
    freshet.prepare.shape.ECHO_LEN * i4
  | 8#uscalar =>
    let i4 ← freshet.prepare.shape.Shape.keys shape
    let i5 ← freshet.prepare.shape.KEY_BODY_LEN
    let i6 ← i5 * i4
    let i7 ← 2#usize * group.setting.n
    i6 + i7
  | 10#uscalar =>
    let i4 ← freshet.prepare.shape.SEED_LEN
    let i5 ← i4 * d
    let i6 ← freshet.prepare.shape.Shape.keys shape
    let i7 ← i5 * i6
    let i8 ← freshet.table.ENTRY_LEN
    let i9 ← i8 * shape.views
    i7 + i9
  | 12#uscalar =>
    let i4 ← freshet.prepare.shape.Shape.front_len shape group
    i4 + parcel
  | 32#uscalar =>
    let i4 ← freshet.prepare.shape.Shape.front_len shape group
    i4 + parcel
  | 27#uscalar => ok parcel
  | 33#uscalar =>
    let i4 ← freshet.prepare.shape.VIEW
    let i5 ← i4 * shape.views
    let i6 ← prepare.wire.packed i5
    i6 + freshet.prepare.shape.ECHO_LEN
  | 34#uscalar =>
    let v ← freshet.prepare.shape.Shape.encode shape
    let i4 := alloc.vec.Vec.len v
    let i5 ← 64#usize + i4
    let i6 ← freshet.prepare.shape.Shape.keys shape
    let i7 ← nilas.suite.PK_LEN * i6
    let i8 ← i5 + i7
    let i9 ← freshet.setting.Setting.list_len group.setting group.setting.t
    i8 + i9
  | _ =>
    if kind < prepare.wire.REPLY
    then ok group.setting.n
    else
      let i4 ← kind - prepare.wire.REPLY
      match i4 with
      | 1#uscalar =>
        let i5 ← freshet.prepare.shape.KEM_LEN * group.setting.n
        i5 + nilas.suite.SIG_LEN
      | 2#uscalar =>
        let i5 ← freshet.prepare.shape.Shape.front_len shape group
        let i6 ← freshet.prepare.shape.Shape.lots shape group
        let i7 ← freshet.prepare.shape.Shape.listed_at shape group i6
        i5 + i7
      | 4#uscalar =>
        let i5 ← d - 1#usize
        let i6 ← 64#usize + parcel
        let i7 ← i5 * i6
        group.setting.n + i7
      | 6#uscalar =>
        let i5 ← freshet.prepare.shape.Shape.opened shape
        let i6 ← i5 + freshet.prepare.shape.SPOT_TESTS
        let i7 ← group.setting.n * i6
        prepare.wire.packed i7
      | 7#uscalar =>
        let i5 ← freshet.prepare.shape.Shape.showing_len shape group
        group.setting.n * i5
      | 9#uscalar =>
        let i5 ← freshet.prepare.shape.Shape.keys shape
        let i6 ← d * i5
        let i7 ← i6 + group.setting.n
        let i8 ← freshet.prepare.shape.SEED * i7
        prepare.wire.packed i8
      | _ =>
        let i5 ← freshet.prepare.shape.ECHO_LEN * group.setting.n
        core.cmp.Ord.max.trait_default core.cmp.OrdUsize nilas.suite.SIG_LEN i5

/-- [chain_locked::prepare::wire::RETIRE]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.RETIRE : Std.U8 := 35#u8

/-- [chain_locked::prepare::wire::INVITE]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.INVITE : Std.U8 := 0#u8

/-- [chain_locked::prepare::wire::FILE]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible]
def _root_.chain_locked.prepare.wire.FILE : Slice Std.U8 :=
  Array.to_slice
    (Array.make 12#usize [
      102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 102#u8,
      105#u8, 108#u8, 101#u8
      ])

/-- [chain_locked::prepare::wire::PIECE]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible]
def _root_.chain_locked.prepare.wire.PIECE : Result Std.Usize := 32#usize * 1024#usize

/-- [chain_locked::prepare::wire::HEAD]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.HEAD : Std.Usize := 27#usize

/-- [chain_locked::prepare::wire::MAX_MESSAGE]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible]
def _root_.chain_locked.prepare.wire.MAX_MESSAGE : Result Std.Usize := do
  let i ← prepare.wire.PIECE
  prepare.wire.HEAD + i

/-- [chain_locked::prepare::wire::FRONT]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible]
def _root_.chain_locked.prepare.wire.FRONT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 13#usize [
      102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 102#u8,
      114#u8, 111#u8, 110#u8, 116#u8
      ])

/-- [chain_locked::prepare::wire::JOIN]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.JOIN : Std.U8 := 1#u8

/-- [chain_locked::prepare::wire::DEAL]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.DEAL : Std.U8 := 2#u8

/-- [chain_locked::prepare::wire::CHECK]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.CHECK : Std.U8 := 4#u8

/-- [chain_locked::prepare::wire::ECHO]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.ECHO : Std.U8 := 5#u8

/-- [chain_locked::prepare::wire::SPARES]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.SPARES : Std.U8 := 6#u8

/-- [chain_locked::prepare::wire::SHOW]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.SHOW : Std.U8 := 7#u8

/-- [chain_locked::prepare::wire::PLAN]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.PLAN : Std.U8 := 8#u8

/-- [chain_locked::prepare::wire::OPEN]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.OPEN : Std.U8 := 9#u8

/-- [chain_locked::prepare::wire::TABLE]
    Source: 'locked/src/prepare/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.prepare.wire.TABLE : Std.U8 := 10#u8

/-- [chain_locked::prepare::wire::{impl core::clone::Clone for chain_locked::prepare::wire::Head}::clone]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Head.Insts.CoreCloneClone.clone
  (self : prepare.wire.Head) : Result prepare.wire.Head := do
  ok self

/-- Trait implementation: [chain_locked::prepare::wire::{impl core::clone::Clone for chain_locked::prepare::wire::Head}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Head.Insts.CoreCloneClone : core.clone.Clone prepare.wire.Head
  := {
  clone := prepare.wire.Head.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_locked::prepare::wire::{impl core::marker::Copy for chain_locked::prepare::wire::Head}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Head.Insts.CoreMarkerCopy : core.marker.Copy prepare.wire.Head
  := {
  cloneInst := prepare.wire.Head.Insts.CoreCloneClone
}

/-- Trait implementation: [chain_locked::prepare::wire::{impl core::marker::StructuralPartialEq for chain_locked::prepare::wire::Head}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Head.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq prepare.wire.Head := {
}

/-- Trait implementation: [chain_locked::prepare::wire::{impl core::cmp::PartialEq<chain_locked::prepare::wire::Head> for chain_locked::prepare::wire::Head}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
impl_def prepare.wire.Head.Insts.CoreCmpPartialEqHead : core.cmp.PartialEq
  prepare.wire.Head prepare.wire.Head := {
  eq := prepare.wire.Head.Insts.CoreCmpPartialEqHead.eq
  ne := core.cmp.PartialEq.ne.trait_default
    prepare.wire.Head.Insts.CoreCmpPartialEqHead
}

/-- [chain_locked::prepare::wire::{impl core::cmp::Eq for chain_locked::prepare::wire::Head}::assert_fields_are_eq]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Head.Insts.CoreCmpEq.assert_fields_are_eq
  (self : prepare.wire.Head) : Result Unit := do
  ok ()

/-- Trait implementation: [chain_locked::prepare::wire::{impl core::cmp::Eq for chain_locked::prepare::wire::Head}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Head.Insts.CoreCmpEq : core.cmp.Eq prepare.wire.Head := {
  partialEqInst := prepare.wire.Head.Insts.CoreCmpPartialEqHead
  assert_fields_are_eq :=
    prepare.wire.Head.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Head}::piece]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Head.piece
  (self : prepare.wire.Head) (body : Slice Std.U8) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice self.term)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let a ← lift (core.num.U64.to_be_bytes self.epoch)
  let s1 ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let s2 ←
    lift (Array.to_slice
      (Array.make 3#usize [ self.attempt, self.kind, self.about ]))
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
  let i := Slice.len body
  let i1 ← lift (UScalar.cast .U32 i)
  let a1 ← lift (core.num.U32.to_be_bytes i1)
  let s3 ← lift (Array.to_slice a1)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s3
  let i2 ← lift (UScalar.cast .U32 «at»)
  let a2 ← lift (core.num.U32.to_be_bytes i2)
  let s4 ← lift (Array.to_slice a2)
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s4
  let i3 := Slice.len body
  let i4 ← prepare.wire.PIECE
  let i5 ← «at» + i4
  let i6 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i3 i5
  let s5 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) body { start := «at», «end» := i6 }
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s5

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Head}::read]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Head.read
  (message : Slice Std.U8) :
  Result (Option (prepare.wire.Head × Std.Usize × Std.Usize × (Slice Std.U8)))
  := do
  let i := Slice.len message
  if i < prepare.wire.HEAD
  then ok none
  else
    let term := Array.repeat 8#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut term)
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
        { «end» := 8#usize }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let attempt ← Slice.index_usize message 16#usize
    let kind ← Slice.index_usize message 17#usize
    let about ← Slice.index_usize message 18#usize
    let term1 := to_slice_mut_back s2
    let i1 ← freshet.table.number message 8#usize 8#usize
    let i2 ← freshet.table.number message 19#usize 4#usize
    let total ← lift (UScalar.cast .Usize i2)
    let i3 ← freshet.table.number message 23#usize 4#usize
    let «at» ← lift (UScalar.cast .Usize i3)
    let data ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
        { start := prepare.wire.HEAD }
    let i4 ← prepare.wire.PIECE
    let i5 ← «at» % i4
    if i5 = 0#usize
    then
      let i6 := Slice.len data
      let o ← lift (Usize.checked_sub total «at»)
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i7 ← prepare.wire.PIECE
        let i8 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize val i7
        let whole : Bool ←
          if i6 = i8
          then if «at» < total
               then ok true
               else ok («at» = 0#usize)
          else ok false
        if whole
        then
          ok (some ({ term := term1, epoch := i1, attempt, kind, about },
            total, «at», data))
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (prepare.wire.Head × Std.Usize × Std.Usize × (Slice Std.U8)) residual
    else ok none

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Partial}::join]: loop body 0:
    Source: 'locked/src/prepare/wire.rs' -/
@[rust_loop_body]
def _root_.chain_locked.prepare.wire.Partial.join_loop.body
  (iter : alloc.collections.btree.map.Values Std.Usize (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((alloc.collections.btree.map.Values Std.Usize
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some piece =>
    let s := alloc.vec.Vec.deref piece
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Partial}::join]: loop 0:
    Source: 'locked/src/prepare/wire.rs' -/
@[rust_loop]
def _root_.chain_locked.prepare.wire.Partial.join_loop
  (iter : alloc.collections.btree.map.Values Std.Usize (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => prepare.wire.Partial.join_loop.body iter1 out1)
    (iter, out)

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Partial}::join]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Partial.join
  (self : prepare.wire.Partial) : Result (alloc.vec.Vec Std.U8) := do
  let out := alloc.vec.Vec.with_capacity Std.U8 self.total
  let iter ←
    alloc.collections.btree.map.BTreeMap.values core.core.clone.CloneGlobal
      self.pieces
  prepare.wire.Partial.join_loop iter out

/-- [chain_locked::prepare::wire::{impl core::default::Default for chain_locked::prepare::wire::Arrivals}::default]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Arrivals.Insts.CoreDefaultDefault.default
  : Result prepare.wire.Arrivals := do
  let bm ←
    alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default
      Std.U64 prepare.wire.Partial
  ok bm

/-- Trait implementation: [chain_locked::prepare::wire::{impl core::default::Default for chain_locked::prepare::wire::Arrivals}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Arrivals.Insts.CoreDefaultDefault : core.default.Default
  prepare.wire.Arrivals := {
  default := prepare.wire.Arrivals.Insts.CoreDefaultDefault.default
}

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Arrivals}::partial]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Arrivals.partial
  (self : prepare.wire.Arrivals) (key : Std.U64) (head : prepare.wire.Head)
  (total : Std.Usize) :
  Result (prepare.wire.Partial × prepare.wire.Arrivals)
  := do
  let (o, bm) ←
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64 self
      key
  match o with
  | none =>
    let bm1 ←
      alloc.collections.btree.map.BTreeMapKVGlobal.new Std.Usize (alloc.vec.Vec
        Std.U8)
    ok ({ head, total, pieces := bm1 }, bm)
  | some «partial» =>
    let b ← prepare.wire.Head.Insts.CoreCmpPartialEqHead.eq «partial».head head
    if b
    then
      if «partial».total = total
      then ok («partial», bm)
      else
        let bm1 ←
          alloc.collections.btree.map.BTreeMapKVGlobal.new Std.Usize
            (alloc.vec.Vec Std.U8)
        ok ({ head, total, pieces := bm1 }, bm)
    else
      let bm1 ←
        alloc.collections.btree.map.BTreeMapKVGlobal.new Std.Usize
          (alloc.vec.Vec Std.U8)
      ok ({ head, total, pieces := bm1 }, bm)

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Arrivals}::take]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Arrivals.take
  (self : prepare.wire.Arrivals) (head : prepare.wire.Head) (total : Std.Usize)
  («at» : Std.Usize) (data : Slice Std.U8) :
  Result ((Option (alloc.vec.Vec Std.U8)) × prepare.wire.Arrivals)
  := do
  let i := Slice.len data
  if total = i
  then
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 data
    ok (some v, self)
  else
    let i1 ← lift (core.convert.num.FromU64U8.from head.kind)
    let i2 ← 256#u64 * i1
    let i3 ← lift (core.convert.num.FromU64U8.from head.about)
    let key ← i2 + i3
    let («partial», self1) ← prepare.wire.Arrivals.partial self key head total
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 data
    let (_, bm) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdUsize «partial».pieces «at» v
    let i4 ←
      alloc.collections.btree.map.BTreeMap.len core.core.clone.CloneGlobal bm
    let i5 ← prepare.wire.PIECE
    let i6 ← core.num.Usize.div_ceil total i5
    if i4 = i6
    then
      let v1 ← prepare.wire.Partial.join { «partial» with pieces := bm }
      ok (some v1, self1)
    else
      let (_, bm1) ←
        alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
          core.cmp.OrdU64 self1 key { «partial» with pieces := bm }
      ok (none, bm1)

/-- [chain_locked::prepare::wire::{impl core::default::Default for chain_locked::prepare::wire::Pipe}::default]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.Insts.CoreDefaultDefault.default
  : Result prepare.wire.Pipe := do
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default
      (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
      bytes.bytes.Bytes × Std.Usize) Global)
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default (Option Std.U64)
  ok
    {
      out := v,
      credit := (core.default.DefaultU64.default),
      pumped := (core.default.DefaultU64.default),
      next := (core.default.DefaultUsize.default),
      refused := v1
    }

/-- Trait implementation: [chain_locked::prepare::wire::{impl core::default::Default for chain_locked::prepare::wire::Pipe}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Pipe.Insts.CoreDefaultDefault : core.default.Default
  prepare.wire.Pipe := {
  default := prepare.wire.Pipe.Insts.CoreDefaultDefault.default
}

/-- [chain_locked::prepare::wire::sift]: loop body 0:
    Source: 'locked/src/prepare/wire.rs' -/
@[rust_loop_body]
def _root_.chain_locked.prepare.wire.sift_loop.body
  {T0 : Type} (coreopsfunctionFnT0TupleSharedHeadBoolInst :
  core.ops.function.Fn T0 prepare.wire.Head Bool) (keep : T0)
  (iter : core.ops.range.Range Std.Usize)
  (queue : alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
  bytes.bytes.Bytes × Std.Usize) Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
    bytes.bytes.Bytes × Std.Usize) Global))
    (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
    bytes.bytes.Bytes × Std.Usize) Global))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done queue)
  | some _ =>
    let (o1, queue1) ← alloc.collections.vec_deque.VecDeque.pop_front queue
    match o1 with
    | none => ok (cont (iter1, queue1))
    | some message =>
      let (h, _, _) := message
      let b ← coreopsfunctionFnT0TupleSharedHeadBoolInst.call keep h
      if b
      then
        let queue2 ←
          alloc.collections.vec_deque.VecDeque.push_back queue1 message
        ok (cont (iter1, queue2))
      else ok (cont (iter1, queue1))

/-- [chain_locked::prepare::wire::sift]: loop 0:
    Source: 'locked/src/prepare/wire.rs' -/
@[rust_loop]
def _root_.chain_locked.prepare.wire.sift_loop
  {T0 : Type} (coreopsfunctionFnT0TupleSharedHeadBoolInst :
  core.ops.function.Fn T0 prepare.wire.Head Bool)
  (iter : core.ops.range.Range Std.Usize)
  (queue : alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
  bytes.bytes.Bytes × Std.Usize) Global) (keep : T0) :
  Result (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
    bytes.bytes.Bytes × Std.Usize) Global)
  := do
  loop
    (fun (iter1, queue1) => prepare.wire.sift_loop.body
      coreopsfunctionFnT0TupleSharedHeadBoolInst keep iter1 queue1)
    (iter, queue)

/-- [chain_locked::prepare::wire::sift]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.sift
  {T0 : Type} (coreopsfunctionFnT0TupleShared0HeadBoolInst :
  core.ops.function.Fn T0 prepare.wire.Head Bool)
  (queue : alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
  bytes.bytes.Bytes × Std.Usize) Global) (keep : T0) :
  Result (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
    bytes.bytes.Bytes × Std.Usize) Global)
  := do
  let i ← alloc.collections.vec_deque.VecDeque.len queue
  prepare.wire.sift_loop coreopsfunctionFnT0TupleShared0HeadBoolInst
    { start := 0#usize, «end» := i } queue keep

/-- [chain_locked::prepare::wire::waiting]: loop body 0:
    Source: 'locked/src/prepare/wire.rs' -/
@[rust_loop_body]
def _root_.chain_locked.prepare.wire.waiting_loop.body
  (queue : alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
  bytes.bytes.Bytes × Std.Usize) Global)
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes1)
  | some k =>
    let (_, b, _) ←
      alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index
        queue k
    let i ← bytes.bytes.Bytes.len b
    let (_, _, i1) ←
      alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index
        queue k
    let i2 ← i - i1
    let bytes2 ← bytes1 + i2
    ok (cont (iter1, bytes2))

/-- [chain_locked::prepare::wire::waiting]: loop 0:
    Source: 'locked/src/prepare/wire.rs' -/
@[rust_loop]
def _root_.chain_locked.prepare.wire.waiting_loop
  (iter : core.ops.range.Range Std.Usize)
  (queue : alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
  bytes.bytes.Bytes × Std.Usize) Global) (bytes1 : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bytes2) => prepare.wire.waiting_loop.body queue iter1 bytes2)
    (iter, bytes1)

/-- [chain_locked::prepare::wire::waiting]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.waiting
  (queue : alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
  bytes.bytes.Bytes × Std.Usize) Global) :
  Result Std.Usize
  := do
  let i ← alloc.collections.vec_deque.VecDeque.len queue
  prepare.wire.waiting_loop { start := 0#usize, «end» := i } queue 0#usize

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::put]: loop body 0:
    Source: 'locked/src/prepare/wire.rs' -/
@[rust_loop_body]
def _root_.chain_locked.prepare.wire.Pipe.put_loop.body
  («to» : Std.Usize) (self : prepare.wire.Pipe) :
  Result (ControlFlow prepare.wire.Pipe ((alloc.vec.Vec
    (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
    bytes.bytes.Bytes × Std.Usize) Global)) × Std.U64 × Std.U64 × Std.Usize ×
    (alloc.vec.Vec (Option Std.U64))))
  := do
  let i := alloc.vec.Vec.len self.out
  if i <= «to»
  then
    let vd ←
      alloc.collections.vec_deque.VecDequeTGlobal.new (prepare.wire.Head ×
        bytes.bytes.Bytes × Std.Usize)
    let v ← alloc.vec.Vec.push self.out vd
    let v1 ← alloc.vec.Vec.push self.refused none
    ok (cont { self with out := v, refused := v1 })
  else ok (done (self.out, self.credit, self.pumped, self.next, self.refused))

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::put]: loop 0:
    Source: 'locked/src/prepare/wire.rs' -/
@[rust_loop]
def _root_.chain_locked.prepare.wire.Pipe.put_loop
  (self : prepare.wire.Pipe) («to» : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.collections.vec_deque.VecDeque
    (prepare.wire.Head × bytes.bytes.Bytes × Std.Usize) Global)) × Std.U64 ×
    Std.U64 × Std.Usize × (alloc.vec.Vec (Option Std.U64)))
  := do
  loop
    (fun self1 => prepare.wire.Pipe.put_loop.body «to» self1)
    self

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::put]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.put
  (self : prepare.wire.Pipe) («to» : Std.Usize) (head : prepare.wire.Head)
  (body : bytes.bytes.Bytes) :
  Result prepare.wire.Pipe
  := do
  let (v, i, i1, i2, v1) ← prepare.wire.Pipe.put_loop self «to»
  let (vd, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
      bytes.bytes.Bytes × Std.Usize) Global)) v «to»
  let vd1 ←
    alloc.collections.vec_deque.VecDeque.push_back vd (head, body, 0#usize)
  let v2 := index_mut_back vd1
  ok { out := v2, credit := i, pumped := i1, next := i2, refused := v1 }

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::retain]: loop body 0:
    Source: 'locked/src/prepare/wire.rs' -/
@[rust_loop_body]
def _root_.chain_locked.prepare.wire.Pipe.retain_loop.body
  {T0 : Type} (coreopsfunctionFnT0TupleSharedHeadBoolInst :
  core.ops.function.Fn T0 prepare.wire.Head Bool) (keep : T0)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
  bytes.bytes.Bytes × Std.Usize) Global)) (v1 : alloc.vec.Vec (Option Std.U64))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
    bytes.bytes.Bytes × Std.Usize) Global)) × (alloc.vec.Vec (Option Std.U64)))
    ((alloc.vec.Vec (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
    bytes.bytes.Bytes × Std.Usize) Global)) × (alloc.vec.Vec (Option
    Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some «to» =>
    let (vd, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
        bytes.bytes.Bytes × Std.Usize) Global)) v «to»
    let vd1 ←
      prepare.wire.sift coreopsfunctionFnT0TupleSharedHeadBoolInst vd keep
    let v2 := index_mut_back vd1
    let vd2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
        bytes.bytes.Bytes × Std.Usize) Global)) v2 «to»
    let b ← alloc.collections.vec_deque.VecDeque.is_empty vd2
    if b
    then
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          Std.U64)) v1 «to»
      let v3 := index_mut_back1 none
      ok (cont (iter1, v2, v3))
    else ok (cont (iter1, v2, v1))

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::retain]: loop 0:
    Source: 'locked/src/prepare/wire.rs' -/
@[rust_loop]
def _root_.chain_locked.prepare.wire.Pipe.retain_loop
  {T0 : Type} (coreopsfunctionFnT0TupleSharedHeadBoolInst :
  core.ops.function.Fn T0 prepare.wire.Head Bool)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
  bytes.bytes.Bytes × Std.Usize) Global)) (v1 : alloc.vec.Vec (Option Std.U64))
  (keep : T0) :
  Result ((alloc.vec.Vec (alloc.collections.vec_deque.VecDeque
    (prepare.wire.Head × bytes.bytes.Bytes × Std.Usize) Global)) ×
    (alloc.vec.Vec (Option Std.U64)))
  := do
  loop
    (fun (iter1, v2, v3) => prepare.wire.Pipe.retain_loop.body
      coreopsfunctionFnT0TupleSharedHeadBoolInst keep iter1 v2 v3)
    (iter, v, v1)

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::retain]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.retain
  {T0 : Type} (coreopsfunctionFnT0TupleShared0HeadBoolInst :
  core.ops.function.Fn T0 prepare.wire.Head Bool) (self : prepare.wire.Pipe)
  (keep : T0) :
  Result prepare.wire.Pipe
  := do
  let i := alloc.vec.Vec.len self.out
  let (v, v1) ←
    prepare.wire.Pipe.retain_loop coreopsfunctionFnT0TupleShared0HeadBoolInst
      { start := 0#usize, «end» := i } self.out self.refused keep
  ok { self with out := v, refused := v1 }

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::is_empty]: loop body 0:
    Source: 'locked/src/prepare/wire.rs' -/
@[rust_loop_body]
def _root_.chain_locked.prepare.wire.Pipe.is_empty_loop.body
  (v : alloc.vec.Vec (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
  bytes.bytes.Bytes × Std.Usize) Global))
  (iter : core.ops.range.Range Std.Usize) (empty : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done empty)
  | some «to» =>
    if empty
    then
      let vd ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
          bytes.bytes.Bytes × Std.Usize) Global)) v «to»
      let empty1 ← alloc.collections.vec_deque.VecDeque.is_empty vd
      ok (cont (iter1, empty1))
    else ok (cont (iter1, false))

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::is_empty]: loop 0:
    Source: 'locked/src/prepare/wire.rs' -/
@[rust_loop]
def _root_.chain_locked.prepare.wire.Pipe.is_empty_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
  bytes.bytes.Bytes × Std.Usize) Global)) (empty : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, empty1) => prepare.wire.Pipe.is_empty_loop.body v iter1
      empty1)
    (iter, empty)

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::is_empty]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.is_empty (self : prepare.wire.Pipe) : Result Bool := do
  let i := alloc.vec.Vec.len self.out
  prepare.wire.Pipe.is_empty_loop { start := 0#usize, «end» := i } self.out
    true

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::backlog]: loop body 0:
    Source: 'locked/src/prepare/wire.rs' -/
@[rust_loop_body]
def _root_.chain_locked.prepare.wire.Pipe.backlog_loop.body
  (v : alloc.vec.Vec (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
  bytes.bytes.Bytes × Std.Usize) Global))
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes1)
  | some «to» =>
    let vd ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
        bytes.bytes.Bytes × Std.Usize) Global)) v «to»
    let i ← prepare.wire.waiting vd
    let bytes2 ← bytes1 + i
    ok (cont (iter1, bytes2))

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::backlog]: loop 0:
    Source: 'locked/src/prepare/wire.rs' -/
@[rust_loop]
def _root_.chain_locked.prepare.wire.Pipe.backlog_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
  bytes.bytes.Bytes × Std.Usize) Global)) (bytes1 : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bytes2) => prepare.wire.Pipe.backlog_loop.body v iter1 bytes2)
    (iter, bytes1)

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::backlog]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.backlog
  (self : prepare.wire.Pipe) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.out
  prepare.wire.Pipe.backlog_loop { start := 0#usize, «end» := i } self.out
    0#usize

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::piece]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.piece
  (self : prepare.wire.Pipe) («to» : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let vd ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
      bytes.bytes.Bytes × Std.Usize) Global)) self.out «to»
  let o ← alloc.collections.vec_deque.VecDeque.front vd
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (head, body, «at») := val
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref body
    let v ← prepare.wire.Head.piece head s «at»
    ok (some v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::sent]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.sent
  (self : prepare.wire.Pipe) («to» : Std.Usize) (bytes1 : Std.U64) :
  Result prepare.wire.Pipe
  := do
  let i ← self.credit - bytes1
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
      Std.U64)) self.refused «to»
  let (vd, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
      bytes.bytes.Bytes × Std.Usize) Global)) self.out «to»
  let (o, vd1) ← alloc.collections.vec_deque.VecDeque.pop_front vd
  match o with
  | none =>
    let v := index_mut_back1 vd1
    let v1 := index_mut_back none
    ok { self with out := v, credit := i, refused := v1 }
  | some t =>
    let (head, body, «at») := t
    let i1 ← prepare.wire.PIECE
    let i2 ← «at» + i1
    let i3 ← bytes.bytes.Bytes.len body
    if i2 < i3
    then
      let v := index_mut_back1 vd1
      let (vd2, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
          bytes.bytes.Bytes × Std.Usize) Global)) v «to»
      let i4 ← prepare.wire.PIECE
      let i5 ← «at» + i4
      let vd3 ←
        alloc.collections.vec_deque.VecDeque.push_front vd2 (head, body, i5)
      let v1 := index_mut_back2 vd3
      let v2 := index_mut_back none
      ok { self with out := v1, credit := i, refused := v2 }
    else
      let v := index_mut_back1 vd1
      let v1 := index_mut_back none
      ok { self with out := v, credit := i, refused := v1 }

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::refuse]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.refuse
  (self : prepare.wire.Pipe) («to» : Std.Usize) (now : Std.U64)
  (wait : Std.U64) :
  Result prepare.wire.Pipe
  := do
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      Std.U64)) self.refused «to»
  let first ← lift (core.option.Option.unwrap_or o now)
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
      Std.U64)) self.refused «to»
  let i ← first + wait
  if now > i
  then
    let (vd, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
        bytes.bytes.Bytes × Std.Usize) Global)) self.out «to»
    let vd1 ← alloc.collections.vec_deque.VecDeque.clear vd
    let v := index_mut_back (some first)
    let (_, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        Std.U64)) v «to»
    let v1 := index_mut_back1 vd1
    let v2 := index_mut_back2 none
    ok { self with out := v1, refused := v2 }
  else let v := index_mut_back (some first)
       ok { self with refused := v }

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::turn]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.turn
  {T0 : Type} (coreopsfunctionFnMutT0PairUsizeVecU8BoolInst :
  core.ops.function.FnMut T0 (Std.Usize × (alloc.vec.Vec Std.U8)) Bool)
  (self : prepare.wire.Pipe) («to» : Std.Usize) (now : Std.U64)
  (wait : Std.U64) (send : T0) :
  Result ((Option Bool) × prepare.wire.Pipe × T0)
  := do
  let o ← prepare.wire.Pipe.piece self «to»
  match o with
  | none => ok (some false, self, send)
  | some piece =>
    let i := alloc.vec.Vec.len piece
    let bytes1 ← lift (UScalar.cast .U64 i)
    if bytes1 > self.credit
    then
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) piece
      ok (none, self, send)
    else
      let (left, send1) ←
        coreopsfunctionFnMutT0PairUsizeVecU8BoolInst.call_mut send («to»,
          piece)
      if left
      then
        let self1 ← prepare.wire.Pipe.sent self «to» bytes1
        ok (some true, self1, send1)
      else
        let self1 ← prepare.wire.Pipe.refuse self «to» now wait
        ok (some false, self1, send1)

/-- [chain_locked::prepare::wire::after]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.after
  (turn : Option Bool) (idle : Std.Usize) (all : Std.Usize) :
  Result Std.Usize
  := do
  match turn with
  | none => ok all
  | some b => if b
              then ok 0#usize
              else idle + 1#usize

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drive]: loop body 0:
    Source: 'locked/src/prepare/wire.rs' -/
@[rust_loop_body]
def _root_.chain_locked.prepare.wire.Pipe.drive_loop.body
  {T0 : Type} (coreopsfunctionFnMutT0PairUsizeVecU8BoolInst :
  core.ops.function.FnMut T0 (Std.Usize × (alloc.vec.Vec Std.U8)) Bool)
  (now : Std.U64) (wait : Std.U64)
  (v : alloc.vec.Vec (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
  bytes.bytes.Bytes × Std.Usize) Global)) (i : Std.U64) (now1 : Std.U64)
  (i1 : Std.Usize) (v1 : alloc.vec.Vec (Option Std.U64)) (send : T0)
  (idle : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (alloc.collections.vec_deque.VecDeque
    (prepare.wire.Head × bytes.bytes.Bytes × Std.Usize) Global)) × Std.U64 ×
    Std.U64 × Std.Usize × (alloc.vec.Vec (Option Std.U64)) × T0 × Std.Usize)
    ((alloc.vec.Vec (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
    bytes.bytes.Bytes × Std.Usize) Global)) × Std.U64 × Std.U64 × Std.Usize ×
    (alloc.vec.Vec (Option Std.U64)) × T0))
  := do
  let i2 := alloc.vec.Vec.len v
  if idle < i2
  then
    let i3 := alloc.vec.Vec.len v
    let «to» ← i1 % i3
    let (turn, self, send1) ←
      prepare.wire.Pipe.turn coreopsfunctionFnMutT0PairUsizeVecU8BoolInst
        { out := v, credit := i, pumped := now1, next := i1, refused := v1 }
        «to» now wait send
    let i4 := alloc.vec.Vec.len self.out
    let idle1 ← prepare.wire.after turn idle i4
    let b := core.option.Option.is_some turn
    if b
    then
      let i5 ← «to» + 1#usize
      ok (cont (self.out, self.credit, self.pumped, i5, self.refused, send1,
        idle1))
    else
      ok (cont (self.out, self.credit, self.pumped, self.next, self.refused,
        send1, idle1))
  else ok (done (v, i, now1, i1, v1, send))

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drive]: loop 0:
    Source: 'locked/src/prepare/wire.rs' -/
@[rust_loop]
def _root_.chain_locked.prepare.wire.Pipe.drive_loop
  {T0 : Type} (coreopsfunctionFnMutT0PairUsizeVecU8BoolInst :
  core.ops.function.FnMut T0 (Std.Usize × (alloc.vec.Vec Std.U8)) Bool)
  (v : alloc.vec.Vec (alloc.collections.vec_deque.VecDeque (prepare.wire.Head ×
  bytes.bytes.Bytes × Std.Usize) Global)) (i : Std.U64) (now : Std.U64)
  (i1 : Std.Usize) (v1 : alloc.vec.Vec (Option Std.U64)) (now1 : Std.U64)
  (wait : Std.U64) (send : T0) (idle : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.collections.vec_deque.VecDeque
    (prepare.wire.Head × bytes.bytes.Bytes × Std.Usize) Global)) × Std.U64 ×
    Std.U64 × Std.Usize × (alloc.vec.Vec (Option Std.U64)) × T0)
  := do
  loop
    (fun (v2, i2, now2, i3, v3, send1, idle1) =>
      prepare.wire.Pipe.drive_loop.body
      coreopsfunctionFnMutT0PairUsizeVecU8BoolInst now1 wait v2 i2 now2 i3 v3
      send1 idle1)
    (v, i, now, i1, v1, send, idle)

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drive]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.drive
  {T0 : Type} (coreopsfunctionFnMutT0PairUsizeVecU8BoolInst :
  core.ops.function.FnMut T0 (Std.Usize × (alloc.vec.Vec Std.U8)) Bool)
  (self : prepare.wire.Pipe) (now : Std.U64) (rate : Std.U64) (wait : Std.U64)
  (send : T0) :
  Result (prepare.wire.Pipe × T0)
  := do
  let i ← lift (core.num.U64.saturating_sub now self.pumped)
  let gained ← core.num.U64.saturating_mul rate i
  let i1 ← core.num.U64.saturating_mul rate 4#u64
  let i2 ← prepare.wire.MAX_MESSAGE
  let i3 ← lift (UScalar.cast .U64 i2)
  let most ← lift (core.num.U64.saturating_add i1 i3)
  let i4 ← lift (core.num.U64.saturating_add self.credit gained)
  let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdU64 i4 most
  let (v, i6, i7, i8, v1, send1) ←
    prepare.wire.Pipe.drive_loop coreopsfunctionFnMutT0PairUsizeVecU8BoolInst
      self.out i5 now self.next self.refused now wait send 0#usize
  ok ({ out := v, credit := i6, pumped := i7, next := i8, refused := v1 },
    send1)

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::pump]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.pump
  {T0 : Type} (coreopsfunctionFnMutT0PairUsizeVecU8BoolInst :
  core.ops.function.FnMut T0 (Std.Usize × (alloc.vec.Vec Std.U8)) Bool)
  (self : prepare.wire.Pipe) (now : Std.U64) (rate : Std.U64) (wait : Std.U64)
  (send : T0) :
  Result prepare.wire.Pipe
  := do
  let (self1, _) ←
    prepare.wire.Pipe.drive coreopsfunctionFnMutT0PairUsizeVecU8BoolInst self
      now rate wait send
  ok self1

end chain_locked
