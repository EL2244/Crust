-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
import Rust.GyreHelpedBatch.Funs.Check
import Rust.GyreHelpedBatch.Funs.Deal
import Rust.GyreHelpedBatch.Funs.Extension
import Rust.GyreHelpedBatch.Funs.Pack
import Rust.GyreHelpedBatch.Funs.Shows
import Rust.GyreHelpedBatch.Funs.Wire
import Rust.GyreHelpedBatch.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::engine::{impl core::clone::Clone for gyre_helped::engine::Tag}::clone]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Tag.Insts.CoreCloneClone.clone
  (self : engine.Tag) : Result engine.Tag := do
  ok self

/-- Trait implementation: [gyre_helped::engine::{impl core::clone::Clone for gyre_helped::engine::Tag}]
    Source: 'gyre-helped/src/engine.rs' -/
@[reducible]
def _root_.gyre_helped.engine.Tag.Insts.CoreCloneClone : core.clone.Clone engine.Tag := {
  clone := engine.Tag.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre_helped::engine::{impl core::marker::Copy for gyre_helped::engine::Tag}]
    Source: 'gyre-helped/src/engine.rs' -/
@[reducible]
def _root_.gyre_helped.engine.Tag.Insts.CoreMarkerCopy : core.marker.Copy engine.Tag := {
  cloneInst := engine.Tag.Insts.CoreCloneClone
}

/-- Trait implementation: [gyre_helped::engine::{impl core::marker::StructuralPartialEq for gyre_helped::engine::Tag}]
    Source: 'gyre-helped/src/engine.rs' -/
@[reducible]
def _root_.gyre_helped.engine.Tag.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq engine.Tag := {
}

/-- [gyre_helped::engine::{impl core::cmp::PartialEq<gyre_helped::engine::Tag> for gyre_helped::engine::Tag}::eq]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Tag.Insts.CoreCmpPartialEqTag.eq
  (self : engine.Tag) (other : engine.Tag) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [gyre_helped::engine::{impl core::cmp::PartialEq<gyre_helped::engine::Tag> for gyre_helped::engine::Tag}]
    Source: 'gyre-helped/src/engine.rs' -/
@[reducible]
impl_def engine.Tag.Insts.CoreCmpPartialEqTag : core.cmp.PartialEq engine.Tag
  engine.Tag := {
  eq := engine.Tag.Insts.CoreCmpPartialEqTag.eq
  ne := core.cmp.PartialEq.ne.trait_default
    engine.Tag.Insts.CoreCmpPartialEqTag
}

/-- [gyre_helped::engine::{impl core::cmp::Eq for gyre_helped::engine::Tag}::assert_fields_are_eq]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Tag.Insts.CoreCmpEq.assert_fields_are_eq
  (self : engine.Tag) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre_helped::engine::{impl core::cmp::Eq for gyre_helped::engine::Tag}]
    Source: 'gyre-helped/src/engine.rs' -/
@[reducible]
def _root_.gyre_helped.engine.Tag.Insts.CoreCmpEq : core.cmp.Eq engine.Tag := {
  partialEqInst := engine.Tag.Insts.CoreCmpPartialEqTag
  assert_fields_are_eq := engine.Tag.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [gyre_helped::engine::{impl core::fmt::Debug for gyre_helped::engine::Tag}::fmt]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Tag.Insts.CoreFmtDebug.fmt
  (self : engine.Tag) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | engine.Tag.Nonce => core.fmt.Formatter.write_str f (Rust.toStr "Nonce")
  | engine.Tag.Route => core.fmt.Formatter.write_str f (Rust.toStr "Route")
  | engine.Tag.Show => core.fmt.Formatter.write_str f (Rust.toStr "Show")
  | engine.Tag.Open => core.fmt.Formatter.write_str f (Rust.toStr "Open")

/-- Trait implementation: [gyre_helped::engine::{impl core::fmt::Debug for gyre_helped::engine::Tag}]
    Source: 'gyre-helped/src/engine.rs' -/
@[reducible]
def _root_.gyre_helped.engine.Tag.Insts.CoreFmtDebug : core.fmt.Debug engine.Tag := {
  fmt := engine.Tag.Insts.CoreFmtDebug.fmt
}

/-- [gyre_helped::engine::tag_of]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.tag_of
  (reply : Slice Std.U8) :
  Result (core.result.Result engine.Tag wire.Abort)
  := do
  let b ← core.slice.Slice.is_empty reply
  if b
  then ok (core.result.Result.Err wire.Abort.Malformed)
  else
    let i ← Slice.index_usize reply 0#usize
    match i with
    | 1#uscalar => ok (core.result.Result.Ok engine.Tag.Nonce)
    | 2#uscalar => ok (core.result.Result.Ok engine.Tag.Route)
    | 3#uscalar => ok (core.result.Result.Ok engine.Tag.Show)
    | 4#uscalar => ok (core.result.Result.Ok engine.Tag.Open)
    | _ => ok (core.result.Result.Err wire.Abort.Malformed)

/-- [gyre_helped::engine::{impl core::clone::Clone for gyre_helped::engine::Step}::clone]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Step.Insts.CoreCloneClone.clone
  (self : engine.Step) : Result engine.Step := do
  ok self

/-- Trait implementation: [gyre_helped::engine::{impl core::clone::Clone for gyre_helped::engine::Step}]
    Source: 'gyre-helped/src/engine.rs' -/
@[reducible]
def _root_.gyre_helped.engine.Step.Insts.CoreCloneClone : core.clone.Clone engine.Step := {
  clone := engine.Step.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre_helped::engine::{impl core::marker::Copy for gyre_helped::engine::Step}]
    Source: 'gyre-helped/src/engine.rs' -/
@[reducible]
def _root_.gyre_helped.engine.Step.Insts.CoreMarkerCopy : core.marker.Copy engine.Step := {
  cloneInst := engine.Step.Insts.CoreCloneClone
}

/-- Trait implementation: [gyre_helped::engine::{impl core::marker::StructuralPartialEq for gyre_helped::engine::Step}]
    Source: 'gyre-helped/src/engine.rs' -/
@[reducible]
def _root_.gyre_helped.engine.Step.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq engine.Step := {
}

/-- [gyre_helped::engine::{impl core::cmp::PartialEq<gyre_helped::engine::Step> for gyre_helped::engine::Step}::eq]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Step.Insts.CoreCmpPartialEqStep.eq
  (self : engine.Step) (other : engine.Step) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | engine.Step.Start => ok true
    | engine.Step.Deal => ok true
    | engine.Step.First => ok true
    | engine.Step.Run => ok true
    | engine.Step.Echo => ok true
    | engine.Step.Dealt => ok true
    | engine.Step.Coin __self_0 =>
      match other with
      | engine.Step.Start => ok true
      | engine.Step.Deal => ok true
      | engine.Step.First => ok true
      | engine.Step.Run => ok true
      | engine.Step.Echo => ok true
      | engine.Step.Dealt => ok true
      | engine.Step.Coin __arg1_0 =>
        lift (core.cmp.impls.PartialEqU8.eq __self_0 __arg1_0)
      | engine.Step.Folded _ => ok true
      | engine.Step.FoldEcho _ => ok true
      | engine.Step.Sealed => ok true
      | engine.Step.Final => ok true
      | engine.Step.Last => ok true
      | engine.Step.Passed => ok true
      | engine.Step.Failed => ok true
    | engine.Step.Folded __self_0 =>
      match other with
      | engine.Step.Start => ok true
      | engine.Step.Deal => ok true
      | engine.Step.First => ok true
      | engine.Step.Run => ok true
      | engine.Step.Echo => ok true
      | engine.Step.Dealt => ok true
      | engine.Step.Coin _ => ok true
      | engine.Step.Folded __arg1_0 =>
        lift (core.cmp.impls.PartialEqU8.eq __self_0 __arg1_0)
      | engine.Step.FoldEcho _ => ok true
      | engine.Step.Sealed => ok true
      | engine.Step.Final => ok true
      | engine.Step.Last => ok true
      | engine.Step.Passed => ok true
      | engine.Step.Failed => ok true
    | engine.Step.FoldEcho __self_0 =>
      match other with
      | engine.Step.Start => ok true
      | engine.Step.Deal => ok true
      | engine.Step.First => ok true
      | engine.Step.Run => ok true
      | engine.Step.Echo => ok true
      | engine.Step.Dealt => ok true
      | engine.Step.Coin _ => ok true
      | engine.Step.Folded _ => ok true
      | engine.Step.FoldEcho __arg1_0 =>
        lift (core.cmp.impls.PartialEqU8.eq __self_0 __arg1_0)
      | engine.Step.Sealed => ok true
      | engine.Step.Final => ok true
      | engine.Step.Last => ok true
      | engine.Step.Passed => ok true
      | engine.Step.Failed => ok true
    | engine.Step.Sealed => ok true
    | engine.Step.Final => ok true
    | engine.Step.Last => ok true
    | engine.Step.Passed => ok true
    | engine.Step.Failed => ok true
  else ok false

/-- Trait implementation: [gyre_helped::engine::{impl core::cmp::PartialEq<gyre_helped::engine::Step> for gyre_helped::engine::Step}]
    Source: 'gyre-helped/src/engine.rs' -/
@[reducible]
impl_def engine.Step.Insts.CoreCmpPartialEqStep : core.cmp.PartialEq
  engine.Step engine.Step := {
  eq := engine.Step.Insts.CoreCmpPartialEqStep.eq
  ne := core.cmp.PartialEq.ne.trait_default
    engine.Step.Insts.CoreCmpPartialEqStep
}

/-- [gyre_helped::engine::{impl core::cmp::Eq for gyre_helped::engine::Step}::assert_fields_are_eq]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Step.Insts.CoreCmpEq.assert_fields_are_eq
  (self : engine.Step) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre_helped::engine::{impl core::cmp::Eq for gyre_helped::engine::Step}]
    Source: 'gyre-helped/src/engine.rs' -/
@[reducible]
def _root_.gyre_helped.engine.Step.Insts.CoreCmpEq : core.cmp.Eq engine.Step := {
  partialEqInst := engine.Step.Insts.CoreCmpPartialEqStep
  assert_fields_are_eq := engine.Step.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [gyre_helped::engine::{impl core::fmt::Debug for gyre_helped::engine::Step}::fmt]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Step.Insts.CoreFmtDebug.fmt
  (self : engine.Step) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | engine.Step.Start => core.fmt.Formatter.write_str f (Rust.toStr "Start")
  | engine.Step.Deal => core.fmt.Formatter.write_str f (Rust.toStr "Deal")
  | engine.Step.First => core.fmt.Formatter.write_str f (Rust.toStr "First")
  | engine.Step.Run => core.fmt.Formatter.write_str f (Rust.toStr "Run")
  | engine.Step.Echo => core.fmt.Formatter.write_str f (Rust.toStr "Echo")
  | engine.Step.Dealt => core.fmt.Formatter.write_str f (Rust.toStr "Dealt")
  | engine.Step.Coin __self_0 =>
    let __self_01 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugU8) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Coin") __self_01
  | engine.Step.Folded __self_0 =>
    let __self_01 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugU8) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Folded") __self_01
  | engine.Step.FoldEcho __self_0 =>
    let __self_01 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugU8) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "FoldEcho") __self_01
  | engine.Step.Sealed => core.fmt.Formatter.write_str f (Rust.toStr "Sealed")
  | engine.Step.Final => core.fmt.Formatter.write_str f (Rust.toStr "Final")
  | engine.Step.Last => core.fmt.Formatter.write_str f (Rust.toStr "Last")
  | engine.Step.Passed => core.fmt.Formatter.write_str f (Rust.toStr "Passed")
  | engine.Step.Failed => core.fmt.Formatter.write_str f (Rust.toStr "Failed")

/-- Trait implementation: [gyre_helped::engine::{impl core::fmt::Debug for gyre_helped::engine::Step}]
    Source: 'gyre-helped/src/engine.rs' -/
@[reducible]
def _root_.gyre_helped.engine.Step.Insts.CoreFmtDebug : core.fmt.Debug engine.Step := {
  fmt := engine.Step.Insts.CoreFmtDebug.fmt
}

/-- [gyre_helped::engine::SEALED_STAGE]
    Source: 'gyre-helped/src/engine.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.engine.SEALED_STAGE : Result Std.U32 := core.num.U32.MAX - 1#u32

/-- [gyre_helped::engine::DEALT_STAGE]
    Source: 'gyre-helped/src/engine.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.engine.DEALT_STAGE : Result Std.U32 := core.num.U32.MAX - 2#u32

/-- [gyre_helped::engine::FIRST_PHASE]
    Source: 'gyre-helped/src/engine.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.engine.FIRST_PHASE : Std.U8 := 1#u8

/-- [gyre_helped::engine::SECOND_PHASE]
    Source: 'gyre-helped/src/engine.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.engine.SECOND_PHASE : Std.U8 := 2#u8

/-- [gyre_helped::engine::MOST_RELATIONS]
    Source: 'gyre-helped/src/engine.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.engine.MOST_RELATIONS : Result Std.Usize := 1#usize <<< 24#i32

/-- [gyre_helped::engine::MOST_PAIRS]
    Source: 'gyre-helped/src/engine.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.engine.MOST_PAIRS : Result Std.Usize := 1#usize <<< 28#i32

/-- [gyre_helped::engine::within_cap]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.within_cap
  (fresh : Std.Usize) (shows1 : Array Std.Usize 2#usize) : Result Bool := do
  let kept ← Array.index_usize shows1 0#usize
  let opened ← Array.index_usize shows1 1#usize
  let i ← fresh + kept
  let i1 ← i + kept
  let i2 ← i1 + opened
  let i3 ← engine.MOST_RELATIONS
  ok (i2 <= i3)

/-- [gyre_helped::engine::coin_sharings]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.coin_sharings (k : Std.Usize) : Result Std.Usize := do
  core.num.Usize.div_ceil 16#usize k

/-- [gyre_helped::engine::check_counts]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.check_counts_loop.body
  (plan : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (shown : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shown)
  | some f =>
    let i ← f + 1#usize
    let i1 := alloc.vec.Vec.len plan
    let i2 ←
      if i = i1
      then
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            plan f
        2#usize * i3
      else
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            plan f
        let i4 ← 2#usize * i3
        i4 - 2#usize
    let shown1 ← shown + i2
    ok (cont (iter1, shown1))

/-- [gyre_helped::engine::check_counts]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.check_counts_loop
  (iter : core.ops.range.Range Std.Usize) (plan : alloc.vec.Vec Std.Usize)
  (shown : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, shown1) => engine.check_counts_loop.body plan iter1 shown1)
    (iter, shown)

/-- [gyre_helped::engine::check_counts]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.check_counts
  (k : Std.Usize) (pairs : Std.Usize) : Result (Std.Usize × Std.Usize) := do
  let plan ← check.schedule pairs
  let i := alloc.vec.Vec.len plan
  let shown ←
    engine.check_counts_loop { start := 0#usize, «end» := i } plan 0#usize
  let i1 := alloc.vec.Vec.len plan
  let i2 ← i1 + 1#usize
  let i3 ← engine.coin_sharings k
  let coins ← i2 * i3
  let i4 ← 16#usize * shown
  let i5 ← coins + i4
  let i6 ← i5 + 32#usize
  let i7 ← i6 + 16#usize
  let i8 ← 16#usize * shown
  ok (i7, i8)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::forget]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.forget
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P) :
  Result (engine.Helper P)
  := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.keys
  let o ← deal.Own.Insts.CoreDefaultDefault.default
  let f ← shows.Fresh.of (alloc.vec.Vec.new Std.U32)
  let l ← check.Log.Insts.CoreDefaultDefault.default
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.randoms
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.covers
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.pending_masks
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.h_masks
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.tested
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 16#usize)) self.u
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 16#usize)) self.v
  let e ←
    zeroize.Zeroize.Blanket.zeroize (extension.Ext.Insts.ZeroizeDefaultIsZeroes
      16#usize) self.z
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 16#usize)) self.chunk
  ok
    {
      self
        with
        keys := v,
        own := o,
        fresh := f,
        randoms := (alloc.vec.Vec.new Std.U32),
        covers := (alloc.vec.Vec.new Std.U32),
        pending := (alloc.vec.Vec.new shows.Show),
        pending_masks := (alloc.vec.Vec.new Std.U32),
        log := l,
        u := (alloc.vec.Vec.new (extension.Ext 16#usize)),
        v := (alloc.vec.Vec.new (extension.Ext 16#usize)),
        z := e,
        chunk := a,
        h_masks := (alloc.vec.Vec.new Std.U32),
        tested := (alloc.vec.Vec.new Std.U32)
    }

/-- [gyre_helped::engine::{impl core::ops::drop::Drop for gyre_helped::engine::Helper<P>}::drop]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.Insts.CoreOpsDropDrop.drop
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P) :
  Result (engine.Helper P)
  := do
  engine.Helper.forget showsProgramInst self

/-- Trait implementation: [gyre_helped::engine::{impl core::ops::drop::Drop for gyre_helped::engine::Helper<P>}]
    Source: 'gyre-helped/src/engine.rs' -/
@[reducible]
def _root_.gyre_helped.engine.Helper.Insts.CoreOpsDropDrop {P : Type} (showsProgramInst :
  shows.Program P) : core.ops.drop.Drop (engine.Helper P) := {
  drop := engine.Helper.Insts.CoreOpsDropDrop.drop showsProgramInst
}

/-- [gyre_helped::engine::mac]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.mac
  (key1 : Array Std.U8 32#usize) (rid : Array Std.U8 64#usize)
  (p : (Std.Usize × Std.Usize)) (stage : Std.U32) (dg : Array Std.U8 64#usize)
  :
  Result (Array Std.U8 32#usize)
  := do
  let (i, j) := p
  let i1 ← lift (UScalar.cast .U32 i)
  let a ← lift (core.num.U32.to_le_bytes i1)
  let i2 ← lift (UScalar.cast .U32 j)
  let b ← lift (core.num.U32.to_le_bytes i2)
  let s ← lift (core.num.U32.to_le_bytes stage)
  let s1 ←
    lift (Array.to_slice
      (Array.make 16#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 101#u8, 99#u8, 104#u8, 111#u8
        ]))
  let s2 ← lift (Array.to_slice key1)
  let s3 ← lift (Array.to_slice rid)
  let s4 ← lift (Array.to_slice a)
  let s5 ← lift (Array.to_slice b)
  let s6 ← lift (Array.to_slice s)
  let s7 ← lift (Array.to_slice dg)
  let s8 ←
    lift (Array.to_slice (Array.make 6#usize [ s2, s3, s4, s5, s6, s7 ]))
  hash.short s1 s8

/-- [gyre_helped::engine::lists]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.lists_loop.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × Bool) ((Slice Std.U8) × Std.Usize
    × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.bytes, r.at, out, ok1))
  | some _ =>
    let (r1, r2) ← wire.Reader.values r n
    match r1 with
    | core.result.Result.Ok v =>
      let out1 ← alloc.vec.Vec.push out v
      ok (cont (iter1, r2, out1, ok1))
    | core.result.Result.Err _ => ok (cont (iter1, r2, out, false))

/-- [gyre_helped::engine::lists]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.lists_loop
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader) (n : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (ok1 : Bool) :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U32))
    × Bool)
  := do
  loop
    (fun (iter1, r1, out1, ok2) => engine.lists_loop.body n iter1 r1 out1 ok2)
    (iter, r, out, ok1)

/-- [gyre_helped::engine::lists]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.lists
  (r : wire.Reader) (m : Std.Usize) (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
    wire.Abort) × wire.Reader)
  := do
  let (r1, r2) ← wire.Reader.number r m
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val != m
    then ok (core.result.Result.Err wire.Abort.Malformed, r2)
    else
      let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) m
      let (s, i, out1, ok1) ←
        engine.lists_loop { start := 0#usize, «end» := m } r2 n out true
      if ok1
      then ok (core.result.Result.Ok out1, { bytes := s, «at» := i })
      else
        ok (core.result.Result.Err wire.Abort.Malformed,
          { bytes := s, «at» := i })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U32)) (core.convert.FromSame
        wire.Abort) residual
    ok (r3, r2)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::new]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.new
  {P : Type} (showsProgramInst : shows.Program P) (geo : pack.Geometry)
  (id : Std.Usize) (keys : alloc.vec.Vec (Array Std.U8 32#usize))
  (kid : Array Std.U8 64#usize) (task : Array Std.U8 32#usize)
  (seed : Array Std.U8 32#usize) (program : P) :
  Result (engine.Helper P)
  := do
  let fits : Bool ←
    if id < geo.m
    then let i := alloc.vec.Vec.len keys
         ok (i = geo.m)
    else ok false
  let v ←
    if fits
    then
      do
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) geo.to_points id
      alloc.vec.CloneVec.clone core.clone.CloneU32 v1
    else ok (alloc.vec.Vec.new Std.U32)
  let view ← shows.View.of v
  let own ←
    if fits
    then
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) keys id
    else ok (Array.repeat 32#usize 0#u8)
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 110#u8, 111#u8, 110#u8, 99#u8, 101#u8
        ]))
  let s1 ← lift (Array.to_slice own)
  let i ← lift (UScalar.cast .U32 id)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice seed)
  let s4 ← lift (Array.to_slice task)
  let s5 ← lift (Array.to_slice (Array.make 4#usize [ s1, s2, s3, s4 ]))
  let nonce ← hash.digest s s5
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) own
  let s6 ← if fits
           then ok engine.Step.Start
           else ok engine.Step.Failed
  let a1 := Array.repeat 64#usize 0#u8
  let a2 := Array.repeat 64#usize 0#u8
  let o ← deal.Own.Insts.CoreDefaultDefault.default
  let f ← shows.Fresh.of (alloc.vec.Vec.new Std.U32)
  let l ← check.Log.Insts.CoreDefaultDefault.default
  let a3 := Array.repeat 2#usize (extension.Ext.ZERO 16#usize)
  ok
    {
      id,
      m := geo.m,
      shape := (Array.make 3#usize [ geo.m, geo.h, geo.k ]),
      keys,
      kid,
      task,
      nonce,
      step := s6,
      program,
      view,
      rid := a1,
      dg := a2,
      own := o,
      fresh := f,
      randoms := (alloc.vec.Vec.new Std.U32),
      covers := (alloc.vec.Vec.new Std.U32),
      at_random := 0#usize,
      at_cover := 0#usize,
      pending := (alloc.vec.Vec.new shows.Show),
      pending_masks := (alloc.vec.Vec.new Std.U32),
      log := l,
      plan := (alloc.vec.Vec.new Std.Usize),
      u := (alloc.vec.Vec.new (extension.Ext 16#usize)),
      v := (alloc.vec.Vec.new (extension.Ext 16#usize)),
      z := (extension.Ext.ZERO 16#usize),
      chunk := a3,
      gamma := (extension.Ext.ZERO 16#usize),
      last_coin := (extension.Ext.ZERO 16#usize),
      h_masks := (alloc.vec.Vec.new Std.U32),
      tested := (alloc.vec.Vec.new Std.U32),
      sent := (alloc.vec.Vec.new Std.U32)
    }

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::step]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.impl.step
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P) :
  Result engine.Step
  := do
  ok self.step

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::program]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.impl.program
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P) :
  Result (Option P)
  := do
  let b ←
    engine.Step.Insts.CoreCmpPartialEqStep.eq self.step engine.Step.Passed
  if b
  then ok (some self.program)
  else ok none

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::program_mut]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.program_mut
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P) :
  Result ((Option P) × (Option P → engine.Helper P))
  := do
  let b ←
    engine.Step.Insts.CoreCmpPartialEqStep.eq self.step engine.Step.Passed
  if b
  then
    let back :=
      fun o =>
        let t := match o with
                 | some t1 => t1
                 | _ => self.program
        { self with program := t }
    ok (some self.program, back)
  else let back := fun o => self
       ok (none, back)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::shape]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.impl.shape
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P) :
  Result (Array Std.Usize 3#usize)
  := do
  ok self.shape

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::kid]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.impl.kid
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P) :
  Result (Array Std.U8 64#usize)
  := do
  ok self.kid

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::rid]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.impl.rid
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P) :
  Result (Array Std.U8 64#usize)
  := do
  ok self.rid

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::digest]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.digest
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P) :
  Result (Array Std.U8 64#usize)
  := do
  ok self.dg

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::test_macs]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.test_macs_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (macs : Slice (Array Std.U8 32#usize)) (stage : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i1 =>
    if i1 != i
    then
      let a2 ← Slice.index_usize macs i1
      let s ← lift (Array.to_slice a2)
      let a3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v i1
      let a4 ← engine.mac a3 a (i1, i) stage a1
      let s1 ← lift (Array.to_slice a4)
      let b ← wire.same s s1
      if b
      then ok (cont (iter1, ok1))
      else ok (cont (iter1, false))
    else ok (cont (iter1, ok1))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::test_macs]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.test_macs_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (macs : Slice (Array Std.U8 32#usize))
  (stage : Std.U32) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => engine.Helper.test_macs_loop.body i v a a1 macs stage
      iter1 ok2)
    (iter, ok1)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::test_macs]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.test_macs
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (macs : Slice (Array Std.U8 32#usize)) (stage : Std.U32) :
  Result (core.result.Result Unit wire.Abort)
  := do
  let ok1 ←
    engine.Helper.test_macs_loop { start := 0#usize, «end» := self.m } 
      self.id self.keys self.rid self.dg macs stage true
  if ok1
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err wire.Abort.Echo)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::delivery]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.delivery_loop.body
  (counts : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (r : wire.Reader) (values : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (macs : alloc.vec.Vec (Array Std.U8 32#usize)) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (Array Std.U8
    32#usize)) × Bool) ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (Array Std.U8 32#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.bytes, r.at, values, macs, ok1))
  | some i =>
    let i1 ← Slice.index_usize counts i
    let (r1, r2) ← wire.Reader.values r i1
    let (values1, ok2) ←
      match r1 with
      | core.result.Result.Ok v =>
        do
        let values2 ← alloc.vec.Vec.push values v
        ok (values2, ok1)
      | core.result.Result.Err _ => ok (values, false)
    let (r3, r4) ← wire.Reader.short r2
    match r3 with
    | core.result.Result.Ok d =>
      let macs1 ← alloc.vec.Vec.push macs d
      ok (cont (iter1, r4, values1, macs1, ok2))
    | core.result.Result.Err _ => ok (cont (iter1, r4, values1, macs, false))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::delivery]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.delivery_loop
  (iter : core.ops.range.Range Std.Usize) (counts : Slice Std.Usize)
  (r : wire.Reader) (values : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (macs : alloc.vec.Vec (Array Std.U8 32#usize)) (ok1 : Bool) :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U32))
    × (alloc.vec.Vec (Array Std.U8 32#usize)) × Bool)
  := do
  loop
    (fun (iter1, r1, values1, macs1, ok2) => engine.Helper.delivery_loop.body
      counts iter1 r1 values1 macs1 ok2)
    (iter, r, values, macs, ok1)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::delivery]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.delivery
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (incoming : Slice Std.U8) (counts : Slice Std.Usize) :
  Result (core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec (Array Std.U8 32#usize))) wire.Abort)
  := do
  let r ← wire.Reader.new incoming
  let values := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) self.m
  let macs := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) self.m
  let (s, i, values1, macs1, ok1) ←
    engine.Helper.delivery_loop { start := 0#usize, «end» := self.m } counts r
      values macs true
  if ok1
  then
    let r1 ← wire.Reader.end { bytes := s, «at» := i }
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (values1, macs1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (Array Std.U8
        32#usize))) (core.convert.FromSame wire.Abort) residual
  else ok (core.result.Result.Err wire.Abort.Malformed)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::last_echo]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.last_echo
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let counts ← alloc.vec.from_elem core.clone.CloneUsize 0#usize self.m
  let s := alloc.vec.Vec.deref counts
  let r ← engine.Helper.delivery showsProgramInst self incoming s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, macs) := val
    let s1 := alloc.vec.Vec.deref macs
    let r1 ← engine.Helper.test_macs showsProgramInst self s1 core.num.U32.MAX
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
        { self with step := engine.Step.Passed })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self)

/-- [gyre_helped::engine::route]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.route_loop.body
  (values : Slice (alloc.vec.Vec Std.U32))
  (macs : Slice (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (w : wire.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Writer)
    wire.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let v ← Slice.index_usize values j
    let s := alloc.vec.Vec.deref v
    ct.open_slice core.marker.CopyU32 s
    let v1 ← Slice.index_usize values j
    let s1 := alloc.vec.Vec.deref v1
    let w1 ← wire.Writer.values w s1
    let a ← Slice.index_usize macs j
    let s2 ← lift (Array.to_slice a)
    let w2 ← wire.Writer.bytes w1 s2
    ok (cont (iter1, w2))

/-- [gyre_helped::engine::route]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.route_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U32))
  (macs : Slice (Array Std.U8 32#usize)) (w : wire.Writer) :
  Result wire.Writer
  := do
  loop
    (fun (iter1, w1) => engine.route_loop.body values macs iter1 w1)
    (iter, w)

/-- [gyre_helped::engine::route]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.route
  (values : Slice (alloc.vec.Vec Std.U32))
  (macs : Slice (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let w ← wire.Writer.new
  let _ ← 2#isize + 0#isize
  let i ← lift (Std.Isize.wrapping_add 2#isize 0#isize)
  let i1 ← lift (IScalar.hcast .U8 i)
  let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let w1 ← wire.Writer.bytes w s
  let i2 := Slice.len values
  let w2 ← wire.Writer.number w1 i2
  ct.open_slice (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) macs
  let i3 := Slice.len values
  let w3 ← engine.route_loop { start := 0#usize, «end» := i3 } values macs w2
  wire.Writer.finish w3

/-- [gyre_helped::engine::opened_lanes]: loop body 1:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.opened_lanes_loop0_loop0.body
  (all : Slice (alloc.vec.Vec Std.U32)) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (column : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done column)
  | some j =>
    let v ← Slice.index_usize all j
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v c
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        column j
    let column1 := index_mut_back i
    ok (cont (iter1, column1))

/-- [gyre_helped::engine::opened_lanes]: loop 1:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.opened_lanes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (all : Slice (alloc.vec.Vec Std.U32))
  (column : alloc.vec.Vec Std.U32) (c : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, column1) => engine.opened_lanes_loop0_loop0.body all c iter1
      column1)
    (iter, column)

/-- [gyre_helped::engine::opened_lanes]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.opened_lanes_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (all : Slice (alloc.vec.Vec Std.U32)) (iter : core.ops.range.Range Std.Usize)
  (lanes : alloc.vec.Vec Std.U32) (column : alloc.vec.Vec Std.U32)
  (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × Bool) ((alloc.vec.Vec Std.U32) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (lanes, fits))
  | some c =>
    let column1 ←
      engine.opened_lanes_loop0_loop0 { start := 0#usize, «end» := i } all
        column c
    let s := alloc.vec.Vec.deref column1
    let b ←
      pack.Geometry.fits
        {
          m := i,
          h := i1,
          k := i2,
          d := i3,
          to_lanes := v,
          to_points := v1,
          seeded := v2,
          fill := v3,
          solved := v4,
          cover := v5,
          extract := v6
        } s i3
    let fits1 ← if b
                then ok fits
                else ok false
    let s1 := alloc.vec.Vec.deref column1
    let v7 ←
      pack.Geometry.lanes
        {
          m := i,
          h := i1,
          k := i2,
          d := i3,
          to_lanes := v,
          to_points := v1,
          seeded := v2,
          fill := v3,
          solved := v4,
          cover := v5,
          extract := v6
        } s1
    let s2 := alloc.vec.Vec.deref v7
    let lanes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 lanes s2
    ok (cont (iter1, lanes1, column1, fits1))

/-- [gyre_helped::engine::opened_lanes]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.opened_lanes_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (all : Slice (alloc.vec.Vec Std.U32)) (lanes : alloc.vec.Vec Std.U32)
  (column : alloc.vec.Vec Std.U32) (fits : Bool) :
  Result ((alloc.vec.Vec Std.U32) × Bool)
  := do
  loop
    (fun (iter1, lanes1, column1, fits1) => engine.opened_lanes_loop0.body i i1
      i2 i3 v v1 v2 v3 v4 v5 v6 all iter1 lanes1 column1 fits1)
    (iter, lanes, column, fits)

/-- [gyre_helped::engine::opened_lanes]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.opened_lanes
  (geo : pack.Geometry) (all : Slice (alloc.vec.Vec Std.U32)) (n : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × Bool)
  := do
  let i ← n * geo.k
  let lanes := alloc.vec.Vec.with_capacity Std.U32 i
  let column ← alloc.vec.from_elem core.clone.CloneU32 0#u32 geo.m
  engine.opened_lanes_loop0 { start := 0#usize, «end» := n } geo.m geo.h 
    geo.k geo.d geo.to_lanes geo.to_points geo.seeded geo.fill geo.solved
    geo.cover geo.extract all lanes column true

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::macs]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.macs_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize) (stage : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    if j = i
    then
      let a2 := Array.repeat 32#usize 0#u8
      let out1 ← alloc.vec.Vec.push out a2
      ok (cont (iter1, out1))
    else
      let a2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v j
      let a3 ← engine.mac a2 a (i, j) stage a1
      let out1 ← alloc.vec.Vec.push out a3
      ok (cont (iter1, out1))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::macs]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.macs_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (stage : Std.U32)
  (out : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, out1) => engine.Helper.macs_loop.body i v a a1 stage iter1
      out1)
    (iter, out)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::macs]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.macs
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (stage : Std.U32) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) self.m
  engine.Helper.macs_loop { start := 0#usize, «end» := self.m } self.id
    self.keys self.rid self.dg stage out

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::absorb]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.absorb
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (incoming : Slice Std.U8) :
  Result (engine.Helper P)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 99#u8, 111#u8, 109#u8, 109#u8, 111#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice self.dg)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s1, incoming ]))
  let a ← hash.digest s s2
  ok { self with dg := a }

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::last_opening]: loop body 1:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.last_opening_loop0_loop0.body
  (i : Std.Usize) (lanes : alloc.vec.Vec Std.U32) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : Array Std.U32 48#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    48#usize)) (Array Std.U32 48#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some c =>
    let i1 ← c * i
    let i2 ← i1 + s
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) lanes
        i2
    let a ← Array.update row c i3
    ok (cont (iter1, a))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::last_opening]: loop 1:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.last_opening_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (lanes : alloc.vec.Vec Std.U32) (s : Std.Usize)
  (row : Array Std.U32 48#usize) :
  Result (Array Std.U32 48#usize)
  := do
  loop
    (fun (iter1, row1) => engine.Helper.last_opening_loop0_loop0.body i lanes s
      iter1 row1)
    (iter, row)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::last_opening]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.last_opening_loop0.body
  (i : Std.Usize) (lanes : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some s =>
    let row := Array.repeat 48#usize 0#u32
    let row1 ←
      engine.Helper.last_opening_loop0_loop0
        { start := 0#usize, «end» := 48#usize } i lanes s row
    let s1 ← lift (Array.to_slice row1)
    let f ← extension.Ext.at 16#usize s1 0#usize
    let s2 ← lift (Array.to_slice row1)
    let g ← extension.Ext.at 16#usize s2 16#usize
    let s3 ← lift (Array.to_slice row1)
    let h ← extension.Ext.at 16#usize s3 32#usize
    let e ← extension.Ext.times f g
    let b ←
      core.cmp.PartialEq.ne.trait_default
        (extension.Ext.Insts.CoreCmpPartialEqExt 16#usize) e h
    if b
    then ok (cont (iter1, false))
    else ok (cont (iter1, holds))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::last_opening]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.last_opening_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (lanes : alloc.vec.Vec Std.U32) (holds : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1) => engine.Helper.last_opening_loop0.body i lanes iter1
      holds1)
    (iter, holds)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::last_opening]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.last_opening
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (geo : pack.Geometry) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let r ← wire.Reader.new incoming
  let (r1, r2) ← engine.lists r self.m 64#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← wire.Reader.end r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) val self.id
      let b ←
        alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 v self.sent
      if b
      then ok (core.result.Result.Err wire.Abort.Echo, self)
      else
        let s := alloc.vec.Vec.deref val
        let (lanes, fits) ← engine.opened_lanes geo s 64#usize
        if fits
        then
          let holds ←
            engine.Helper.last_opening_loop0
              { start := 0#usize, «end» := geo.k } geo.k lanes true
          if holds
          then
            let self1 ← engine.Helper.absorb showsProgramInst self incoming
            let v1 ←
              alloc.vec.from_elem (core.clone.CloneallocvecVec
                core.clone.CloneU32) (alloc.vec.Vec.new Std.U32) self1.m
            let s1 := alloc.vec.Vec.deref v1
            let v2 ←
              engine.Helper.macs showsProgramInst
                { self1 with step := engine.Step.Last } core.num.U32.MAX
            let s2 := alloc.vec.Vec.deref v2
            let v3 ← engine.route s1 s2
            ok (core.result.Result.Ok v3,
              { self1 with step := engine.Step.Last })
          else ok (core.result.Result.Err wire.Abort.Check, self)
        else ok (core.result.Result.Err wire.Abort.Fit, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r4, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r3, self)

/-- [gyre_helped::engine::opened]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.opened
  (values : Slice Std.U32) : Result (alloc.vec.Vec Std.U8) := do
  let w ← wire.Writer.new
  let _ ← 4#isize + 0#isize
  let i ← lift (Std.Isize.wrapping_add 4#isize 0#isize)
  let i1 ← lift (IScalar.hcast .U8 i)
  let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let w1 ← wire.Writer.bytes w s
  ct.open_slice core.marker.CopyU32 values
  let w2 ← wire.Writer.values w1 values
  wire.Writer.finish w2

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::take_randoms]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.take_randoms
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U32) wire.Abort) ×
    (engine.Helper P))
  := do
  let i ← self.at_random + n
  let i1 := alloc.vec.Vec.len self.randoms
  if i > i1
  then ok (core.result.Result.Err wire.Abort.Rule, self)
  else
    let i2 ← self.at_random + n
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        self.randoms { start := self.at_random, «end» := i2 }
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let i3 ← self.at_random + n
    ok (core.result.Result.Ok out, { self with at_random := i3 })

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::last_points]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.last_points_loop0.body
  (iter : core.ops.range.Range Std.Usize) (s : hash.Stream)
  (gamma : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Stream × (Array
    Std.U32 16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gamma)
  | some i =>
    let (i1, s1) ← hash.uniform s
    let a ← Array.update gamma i i1
    ok (cont (iter1, s1, a))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::last_points]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.last_points_loop0
  (iter : core.ops.range.Range Std.Usize) (s : hash.Stream)
  (gamma : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, s1, gamma1) => engine.Helper.last_points_loop0.body iter1 s1
      gamma1)
    (iter, s, gamma)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::last_points]: loop body 1:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.last_points_loop1.body
  (v : alloc.vec.Vec Std.U32) (gamma : Array Std.U32 16#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : extension.Ext 16#usize)
  (power : extension.Ext 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext
    16#usize) × (extension.Ext 16#usize)) (extension.Ext 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let e ← extension.Ext.scale power i1
    let sum1 ← extension.Ext.plus sum e
    let power1 ← extension.Ext.times power gamma
    ok (cont (iter1, sum1, power1))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::last_points]: loop 1:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.last_points_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (gamma : Array Std.U32 16#usize) (sum : extension.Ext 16#usize)
  (power : extension.Ext 16#usize) :
  Result (extension.Ext 16#usize)
  := do
  loop
    (fun (iter1, sum1, power1) => engine.Helper.last_points_loop1.body v gamma
      iter1 sum1 power1)
    (iter, sum, power)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::last_points]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.last_points
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (r : extension.Ext 16#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 100#u8, 101#u8, 103#u8, 114#u8, 101#u8, 101#u8
        ]))
  let s1 ← lift (Array.to_slice self.dg)
  let s2 ← lift (Array.to_slice r)
  let v ← hash.bytes_of s2
  let s3 := alloc.vec.Vec.deref v
  let s4 ← lift (Array.to_slice (Array.make 2#usize [ s1, s3 ]))
  let s5 ← hash.stream s s4
  let gamma := Array.repeat 16#usize 0#u32
  let gamma1 ←
    engine.Helper.last_points_loop0 { start := 0#usize, «end» := 16#usize } s5
      gamma
  let (r1, self1) ← engine.Helper.take_randoms showsProgramInst self 16#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s6 := alloc.vec.Vec.deref val
    let sum ← extension.Ext.at 16#usize s6 0#usize
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) val
    let i := alloc.vec.Vec.len self1.tested
    let sum1 ←
      engine.Helper.last_points_loop1 { start := 0#usize, «end» := i }
        self1.tested gamma1 sum gamma1
    let points := alloc.vec.Vec.with_capacity Std.U32 64#usize
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        16#usize)) self1.u 0#usize
    let s7 ← lift (Array.to_slice e)
    let points1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 points s7
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        16#usize)) self1.v 0#usize
    let s8 ← lift (Array.to_slice e1)
    let points2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU32 points1 s8
    let s9 ← lift (Array.to_slice self1.z)
    let points3 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU32 points2 s9
    let s10 ← lift (Array.to_slice sum1)
    let points4 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU32 points3 s10
    let s11 := alloc.vec.Vec.deref points4
    let v1 ← engine.opened s11
    ok (core.result.Result.Ok v1,
      { self1 with step := engine.Step.Final, z := self1.z, sent := points4 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r2, self1)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::sealed]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.sealed
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let counts ← alloc.vec.from_elem core.clone.CloneUsize 0#usize self.m
  let s := alloc.vec.Vec.deref counts
  let r ← engine.Helper.delivery showsProgramInst self incoming s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, macs) := val
    let s1 := alloc.vec.Vec.deref macs
    let i ← engine.SEALED_STAGE
    let r1 ← engine.Helper.test_macs showsProgramInst self s1 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      engine.Helper.last_points showsProgramInst self self.last_coin
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self)

/-- [gyre_helped::engine::first_node]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.first_node (masked : Bool) : Result Std.Usize := do
  if masked
  then ok 0#usize
  else ok 1#usize

/-- [gyre_helped::engine::fold_base]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.fold_base_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← lift (UScalar.cast .U32 c)
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [gyre_helped::engine::fold_base]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.fold_base_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => engine.fold_base_loop.body iter1 out1)
    (iter, out)

/-- [gyre_helped::engine::fold_base]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.fold_base (fold : check.Fold) : Result (alloc.vec.Vec Std.U32) := do
  let first ← engine.first_node fold.masked
  let i ← fold.chunks + 1#usize
  engine.fold_base_loop { start := first, «end» := i } (alloc.vec.Vec.new
    Std.U32)

/-- [gyre_helped::engine::shown]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.shown (values : Slice Std.U32) : Result (alloc.vec.Vec Std.U8) := do
  let w ← wire.Writer.new
  let _ ← 3#isize + 0#isize
  let i ← lift (Std.Isize.wrapping_add 3#isize 0#isize)
  let i1 ← lift (IScalar.hcast .U8 i)
  let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let w1 ← wire.Writer.bytes w s
  ct.open_slice core.marker.CopyU32 values
  let w2 ← wire.Writer.values w1 values
  wire.Writer.finish w2

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::length]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.length
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (f : Std.Usize) :
  Result Std.Usize
  := do
  if f = 0#usize
  then check.Log.pairs self.log
  else ok (alloc.vec.Vec.len self.u)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::take_cover]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.take_cover
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P) :
  Result (Std.U32 × (engine.Helper P))
  := do
  let i ← self.at_cover + 1#usize
  let i1 ← i - 1#usize
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.covers i1
  ok (i2, { self with at_cover := i })

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::take_random]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.take_random
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P) :
  Result (Std.U32 × (engine.Helper P))
  := do
  let i ← self.at_random + 1#usize
  let i1 ← i - 1#usize
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.randoms i1
  ok (i2, { self with at_random := i })

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::fold_shows]: loop body 1:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.fold_shows_loop0_loop0.body
  {P : Type} (showsProgramInst : shows.Program P)
  (h : alloc.vec.Vec (extension.Ext 16#usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.Usize 3#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 32#usize)
  (a3 : Array Std.U8 64#usize) (s : engine.Step) (t : P) (v1 : shows.View)
  (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize) (o : deal.Own)
  (f : shows.Fresh) (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (i3 : Std.Usize) (i4 : Std.Usize) (v4 : alloc.vec.Vec shows.Show)
  (v5 : alloc.vec.Vec Std.U32) (l : check.Log) (v6 : alloc.vec.Vec Std.Usize)
  (v7 : alloc.vec.Vec (extension.Ext 16#usize))
  (v8 : alloc.vec.Vec (extension.Ext 16#usize)) (e : extension.Ext 16#usize)
  (a6 : Array (extension.Ext 16#usize) 2#usize) (e1 : extension.Ext 16#usize)
  (e2 : extension.Ext 16#usize) (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec Std.U32) (v11 : alloc.vec.Vec Std.U32)
  (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.Usize
    × (Array Std.Usize 3#usize) × (alloc.vec.Vec (Array Std.U8 32#usize)) ×
    (Array Std.U8 64#usize) × (Array Std.U8 32#usize) × (Array Std.U8 64#usize)
    × engine.Step × P × shows.View × (Array Std.U8 64#usize) × (Array Std.U8
    64#usize) × deal.Own × shows.Fresh × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize × (alloc.vec.Vec
    shows.Show) × (alloc.vec.Vec Std.U32) × check.Log × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (extension.Ext 16#usize)) × (alloc.vec.Vec
    (extension.Ext 16#usize)) × (extension.Ext 16#usize) × (Array
    (extension.Ext 16#usize) 2#usize) × (extension.Ext 16#usize) ×
    (extension.Ext 16#usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)) (Std.Usize ×
    Std.Usize × (Array Std.Usize 3#usize) × (alloc.vec.Vec (Array Std.U8
    32#usize)) × (Array Std.U8 64#usize) × (Array Std.U8 32#usize) × (Array
    Std.U8 64#usize) × engine.Step × P × shows.View × (Array Std.U8 64#usize) ×
    (Array Std.U8 64#usize) × deal.Own × shows.Fresh × (alloc.vec.Vec Std.U32)
    × (alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize × (alloc.vec.Vec
    shows.Show) × (alloc.vec.Vec Std.U32) × check.Log × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (extension.Ext 16#usize)) × (alloc.vec.Vec
    (extension.Ext 16#usize)) × (extension.Ext 16#usize) × (Array
    (extension.Ext 16#usize) 2#usize) × (extension.Ext 16#usize) ×
    (extension.Ext 16#usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none =>
    ok (done (i1, i2, a, v, a1, a2, a3, s, t, v1, a4, a5, o, f, v2, v3, i3, i4,
      v4, v5, l, v6, v7, v8, e, a6, e1, e2, v9, v10, v11, values))
  | some c =>
    let (mask, self) ←
      engine.Helper.take_random showsProgramInst
        {
          id := i1,
          m := i2,
          shape := a,
          keys := v,
          kid := a1,
          task := a2,
          nonce := a3,
          step := s,
          program := t,
          view := v1,
          rid := a4,
          dg := a5,
          own := o,
          fresh := f,
          randoms := v2,
          covers := v3,
          at_random := i3,
          at_cover := i4,
          pending := v4,
          pending_masks := v5,
          log := l,
          plan := v6,
          u := v7,
          v := v8,
          z := e,
          chunk := a6,
          gamma := e1,
          last_coin := e2,
          h_masks := v9,
          tested := v10,
          sent := v11
        }
    let (cover, self1) ← engine.Helper.take_cover showsProgramInst self
    let v12 ← alloc.vec.Vec.push self1.h_masks mask
    let e3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        16#usize)) h i
    let i5 ← Array.index_usize e3 c
    let i6 ← mldsa.ring.sub i5 mask
    let i7 ← mldsa.ring.sub i6 cover
    let values1 ← alloc.vec.Vec.push values i7
    ok (cont (iter1, self1.id, self1.m, self1.shape, self1.keys, self1.kid,
      self1.task, self1.nonce, self1.step, self1.program, self1.view,
      self1.rid, self1.dg, self1.own, self1.fresh, self1.randoms, self1.covers,
      self1.at_random, self1.at_cover, self1.pending, self1.pending_masks,
      self1.log, self1.plan, self1.u, self1.v, self1.z, self1.chunk,
      self1.gamma, self1.last_coin, v12, self1.tested, self1.sent, values1))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::fold_shows]: loop 1:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.fold_shows_loop0_loop0
  {P : Type} (showsProgramInst : shows.Program P)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.Usize 3#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 32#usize)
  (a3 : Array Std.U8 64#usize) (s : engine.Step) (t : P) (v1 : shows.View)
  (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize) (o : deal.Own)
  (f : shows.Fresh) (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (i2 : Std.Usize) (i3 : Std.Usize) (v4 : alloc.vec.Vec shows.Show)
  (v5 : alloc.vec.Vec Std.U32) (l : check.Log) (v6 : alloc.vec.Vec Std.Usize)
  (v7 : alloc.vec.Vec (extension.Ext 16#usize))
  (v8 : alloc.vec.Vec (extension.Ext 16#usize)) (e : extension.Ext 16#usize)
  (a6 : Array (extension.Ext 16#usize) 2#usize) (e1 : extension.Ext 16#usize)
  (e2 : extension.Ext 16#usize) (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec Std.U32) (v11 : alloc.vec.Vec Std.U32)
  (h : alloc.vec.Vec (extension.Ext 16#usize)) (values : alloc.vec.Vec Std.U32)
  (i4 : Std.Usize) :
  Result (Std.Usize × Std.Usize × (Array Std.Usize 3#usize) × (alloc.vec.Vec
    (Array Std.U8 32#usize)) × (Array Std.U8 64#usize) × (Array Std.U8
    32#usize) × (Array Std.U8 64#usize) × engine.Step × P × shows.View × (Array
    Std.U8 64#usize) × (Array Std.U8 64#usize) × deal.Own × shows.Fresh ×
    (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize ×
    (alloc.vec.Vec shows.Show) × (alloc.vec.Vec Std.U32) × check.Log ×
    (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (extension.Ext 16#usize)) ×
    (alloc.vec.Vec (extension.Ext 16#usize)) × (extension.Ext 16#usize) ×
    (Array (extension.Ext 16#usize) 2#usize) × (extension.Ext 16#usize) ×
    (extension.Ext 16#usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, i5, i6, a7, v12, a8, a9, a10, s1, t1, v13, a11, a12, o1, f1,
      v14, v15, i7, i8, v16, v17, l1, v18, v19, v20, e3, a13, e4, e5, v21, v22,
      v23, values1) => engine.Helper.fold_shows_loop0_loop0.body
      showsProgramInst h i4 iter1 i5 i6 a7 v12 a8 a9 a10 s1 t1 v13 a11 a12 o1
      f1 v14 v15 i7 i8 v16 v17 l1 v18 v19 v20 e3 a13 e4 e5 v21 v22 v23 values1)
    (iter, i, i1, a, v, a1, a2, a3, s, t, v1, a4, a5, o, f, v2, v3, i2, i3, v4,
      v5, l, v6, v7, v8, e, a6, e1, e2, v9, v10, v11, values)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::fold_shows]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.fold_shows_loop0.body
  {P : Type} (showsProgramInst : shows.Program P)
  (h : alloc.vec.Vec (extension.Ext 16#usize))
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.Usize 3#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 32#usize)
  (a3 : Array Std.U8 64#usize) (s : engine.Step) (t : P) (v1 : shows.View)
  (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize) (o : deal.Own)
  (f : shows.Fresh) (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (i2 : Std.Usize) (i3 : Std.Usize) (v4 : alloc.vec.Vec shows.Show)
  (v5 : alloc.vec.Vec Std.U32) (l : check.Log) (v6 : alloc.vec.Vec Std.Usize)
  (v7 : alloc.vec.Vec (extension.Ext 16#usize))
  (v8 : alloc.vec.Vec (extension.Ext 16#usize)) (e : extension.Ext 16#usize)
  (a6 : Array (extension.Ext 16#usize) 2#usize) (e1 : extension.Ext 16#usize)
  (e2 : extension.Ext 16#usize) (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec Std.U32) (v11 : alloc.vec.Vec Std.U32)
  (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.Usize
    × (Array Std.Usize 3#usize) × (alloc.vec.Vec (Array Std.U8 32#usize)) ×
    (Array Std.U8 64#usize) × (Array Std.U8 32#usize) × (Array Std.U8 64#usize)
    × engine.Step × P × shows.View × (Array Std.U8 64#usize) × (Array Std.U8
    64#usize) × deal.Own × shows.Fresh × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize × (alloc.vec.Vec
    shows.Show) × (alloc.vec.Vec Std.U32) × check.Log × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (extension.Ext 16#usize)) × (alloc.vec.Vec
    (extension.Ext 16#usize)) × (extension.Ext 16#usize) × (Array
    (extension.Ext 16#usize) 2#usize) × (extension.Ext 16#usize) ×
    (extension.Ext 16#usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)) (Std.Usize ×
    Std.Usize × (Array Std.Usize 3#usize) × (alloc.vec.Vec (Array Std.U8
    32#usize)) × (Array Std.U8 64#usize) × (Array Std.U8 32#usize) × (Array
    Std.U8 64#usize) × P × shows.View × (Array Std.U8 64#usize) × (Array Std.U8
    64#usize) × deal.Own × shows.Fresh × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize × (alloc.vec.Vec
    shows.Show) × (alloc.vec.Vec Std.U32) × check.Log × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (extension.Ext 16#usize)) × (alloc.vec.Vec
    (extension.Ext 16#usize)) × (extension.Ext 16#usize) × (Array
    (extension.Ext 16#usize) 2#usize) × (extension.Ext 16#usize) ×
    (extension.Ext 16#usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none =>
    ok (done (i, i1, a, v, a1, a2, a3, t, v1, a4, a5, o, f, v2, v3, i2, i3, v4,
      v5, l, v6, v7, v8, e, a6, e1, e2, v9, v10, v11, values))
  | some i4 =>
    let (i5, i6, a7, v12, a8, a9, a10, s1, t1, v13, a11, a12, o2, f1, v14, v15,
      i7, i8, v16, v17, l1, v18, v19, v20, e3, a13, e4, e5, v21, v22, v23,
      values1) ←
      engine.Helper.fold_shows_loop0_loop0 showsProgramInst
        { start := 0#usize, «end» := 16#usize } i i1 a v a1 a2 a3 s t v1 a4 a5
        o f v2 v3 i2 i3 v4 v5 l v6 v7 v8 e a6 e1 e2 v9 v10 v11 h values i4
    ok (cont (iter1, i5, i6, a7, v12, a8, a9, a10, s1, t1, v13, a11, a12, o2,
      f1, v14, v15, i7, i8, v16, v17, l1, v18, v19, v20, e3, a13, e4, e5, v21,
      v22, v23, values1))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::fold_shows]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.fold_shows_loop0
  {P : Type} (showsProgramInst : shows.Program P)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.Usize 3#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 32#usize)
  (a3 : Array Std.U8 64#usize) (s : engine.Step) (t : P) (v1 : shows.View)
  (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize) (o : deal.Own)
  (f : shows.Fresh) (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (i2 : Std.Usize) (i3 : Std.Usize) (v4 : alloc.vec.Vec shows.Show)
  (v5 : alloc.vec.Vec Std.U32) (l : check.Log) (v6 : alloc.vec.Vec Std.Usize)
  (v7 : alloc.vec.Vec (extension.Ext 16#usize))
  (v8 : alloc.vec.Vec (extension.Ext 16#usize)) (e : extension.Ext 16#usize)
  (a6 : Array (extension.Ext 16#usize) 2#usize) (e1 : extension.Ext 16#usize)
  (e2 : extension.Ext 16#usize) (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec Std.U32) (v11 : alloc.vec.Vec Std.U32)
  (h : alloc.vec.Vec (extension.Ext 16#usize)) (values : alloc.vec.Vec Std.U32)
  :
  Result (Std.Usize × Std.Usize × (Array Std.Usize 3#usize) × (alloc.vec.Vec
    (Array Std.U8 32#usize)) × (Array Std.U8 64#usize) × (Array Std.U8
    32#usize) × (Array Std.U8 64#usize) × P × shows.View × (Array Std.U8
    64#usize) × (Array Std.U8 64#usize) × deal.Own × shows.Fresh ×
    (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize ×
    (alloc.vec.Vec shows.Show) × (alloc.vec.Vec Std.U32) × check.Log ×
    (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (extension.Ext 16#usize)) ×
    (alloc.vec.Vec (extension.Ext 16#usize)) × (extension.Ext 16#usize) ×
    (Array (extension.Ext 16#usize) 2#usize) × (extension.Ext 16#usize) ×
    (extension.Ext 16#usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, i4, i5, a7, v12, a8, a9, a10, s1, t1, v13, a11, a12, o1, f1,
      v14, v15, i6, i7, v16, v17, l1, v18, v19, v20, e3, a13, e4, e5, v21, v22,
      v23, values1) => engine.Helper.fold_shows_loop0.body showsProgramInst h
      iter1 i4 i5 a7 v12 a8 a9 a10 s1 t1 v13 a11 a12 o1 f1 v14 v15 i6 i7 v16
      v17 l1 v18 v19 v20 e3 a13 e4 e5 v21 v22 v23 values1)
    (iter, i, i1, a, v, a1, a2, a3, s, t, v1, a4, a5, o, f, v2, v3, i2, i3, v4,
      v5, l, v6, v7, v8, e, a6, e1, e2, v9, v10, v11, values)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::fold_shows]: loop body 3:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.fold_shows_loop1_loop0.body
  {P : Type} (showsProgramInst : shows.Program P)
  (h : alloc.vec.Vec (extension.Ext 16#usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.Usize 3#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 32#usize)
  (a3 : Array Std.U8 64#usize) (s : engine.Step) (t : P) (v1 : shows.View)
  (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize) (o : deal.Own)
  (f : shows.Fresh) (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (i3 : Std.Usize) (i4 : Std.Usize) (v4 : alloc.vec.Vec shows.Show)
  (v5 : alloc.vec.Vec Std.U32) (l : check.Log) (v6 : alloc.vec.Vec Std.Usize)
  (v7 : alloc.vec.Vec (extension.Ext 16#usize))
  (v8 : alloc.vec.Vec (extension.Ext 16#usize)) (e : extension.Ext 16#usize)
  (a6 : Array (extension.Ext 16#usize) 2#usize) (e1 : extension.Ext 16#usize)
  (e2 : extension.Ext 16#usize) (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec Std.U32) (v11 : alloc.vec.Vec Std.U32)
  (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.Usize
    × (Array Std.Usize 3#usize) × (alloc.vec.Vec (Array Std.U8 32#usize)) ×
    (Array Std.U8 64#usize) × (Array Std.U8 32#usize) × (Array Std.U8 64#usize)
    × engine.Step × P × shows.View × (Array Std.U8 64#usize) × (Array Std.U8
    64#usize) × deal.Own × shows.Fresh × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize × (alloc.vec.Vec
    shows.Show) × (alloc.vec.Vec Std.U32) × check.Log × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (extension.Ext 16#usize)) × (alloc.vec.Vec
    (extension.Ext 16#usize)) × (extension.Ext 16#usize) × (Array
    (extension.Ext 16#usize) 2#usize) × (extension.Ext 16#usize) ×
    (extension.Ext 16#usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)) (Std.Usize ×
    Std.Usize × (Array Std.Usize 3#usize) × (alloc.vec.Vec (Array Std.U8
    32#usize)) × (Array Std.U8 64#usize) × (Array Std.U8 32#usize) × (Array
    Std.U8 64#usize) × engine.Step × P × shows.View × (Array Std.U8 64#usize) ×
    (Array Std.U8 64#usize) × deal.Own × shows.Fresh × (alloc.vec.Vec Std.U32)
    × (alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize × (alloc.vec.Vec
    shows.Show) × (alloc.vec.Vec Std.U32) × check.Log × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (extension.Ext 16#usize)) × (alloc.vec.Vec
    (extension.Ext 16#usize)) × (extension.Ext 16#usize) × (Array
    (extension.Ext 16#usize) 2#usize) × (extension.Ext 16#usize) ×
    (extension.Ext 16#usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none =>
    ok (done (i1, i2, a, v, a1, a2, a3, s, t, v1, a4, a5, o, f, v2, v3, i3, i4,
      v4, v5, l, v6, v7, v8, e, a6, e1, e2, v9, v10, v11, values))
  | some c =>
    let (mask, self) ←
      engine.Helper.take_random showsProgramInst
        {
          id := i1,
          m := i2,
          shape := a,
          keys := v,
          kid := a1,
          task := a2,
          nonce := a3,
          step := s,
          program := t,
          view := v1,
          rid := a4,
          dg := a5,
          own := o,
          fresh := f,
          randoms := v2,
          covers := v3,
          at_random := i3,
          at_cover := i4,
          pending := v4,
          pending_masks := v5,
          log := l,
          plan := v6,
          u := v7,
          v := v8,
          z := e,
          chunk := a6,
          gamma := e1,
          last_coin := e2,
          h_masks := v9,
          tested := v10,
          sent := v11
        }
    let (cover, self1) ← engine.Helper.take_cover showsProgramInst self
    let v12 ← alloc.vec.Vec.push self1.h_masks mask
    let e3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        16#usize)) h i
    let i5 ← Array.index_usize e3 c
    let i6 ← mldsa.ring.sub i5 mask
    let i7 ← mldsa.ring.sub i6 cover
    let values1 ← alloc.vec.Vec.push values i7
    ok (cont (iter1, self1.id, self1.m, self1.shape, self1.keys, self1.kid,
      self1.task, self1.nonce, self1.step, self1.program, self1.view,
      self1.rid, self1.dg, self1.own, self1.fresh, self1.randoms, self1.covers,
      self1.at_random, self1.at_cover, self1.pending, self1.pending_masks,
      self1.log, self1.plan, self1.u, self1.v, self1.z, self1.chunk,
      self1.gamma, self1.last_coin, v12, self1.tested, self1.sent, values1))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::fold_shows]: loop 3:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.fold_shows_loop1_loop0
  {P : Type} (showsProgramInst : shows.Program P)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.Usize 3#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 32#usize)
  (a3 : Array Std.U8 64#usize) (s : engine.Step) (t : P) (v1 : shows.View)
  (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize) (o : deal.Own)
  (f : shows.Fresh) (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (i2 : Std.Usize) (i3 : Std.Usize) (v4 : alloc.vec.Vec shows.Show)
  (v5 : alloc.vec.Vec Std.U32) (l : check.Log) (v6 : alloc.vec.Vec Std.Usize)
  (v7 : alloc.vec.Vec (extension.Ext 16#usize))
  (v8 : alloc.vec.Vec (extension.Ext 16#usize)) (e : extension.Ext 16#usize)
  (a6 : Array (extension.Ext 16#usize) 2#usize) (e1 : extension.Ext 16#usize)
  (e2 : extension.Ext 16#usize) (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec Std.U32) (v11 : alloc.vec.Vec Std.U32)
  (h : alloc.vec.Vec (extension.Ext 16#usize)) (values : alloc.vec.Vec Std.U32)
  (i4 : Std.Usize) :
  Result (Std.Usize × Std.Usize × (Array Std.Usize 3#usize) × (alloc.vec.Vec
    (Array Std.U8 32#usize)) × (Array Std.U8 64#usize) × (Array Std.U8
    32#usize) × (Array Std.U8 64#usize) × engine.Step × P × shows.View × (Array
    Std.U8 64#usize) × (Array Std.U8 64#usize) × deal.Own × shows.Fresh ×
    (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize ×
    (alloc.vec.Vec shows.Show) × (alloc.vec.Vec Std.U32) × check.Log ×
    (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (extension.Ext 16#usize)) ×
    (alloc.vec.Vec (extension.Ext 16#usize)) × (extension.Ext 16#usize) ×
    (Array (extension.Ext 16#usize) 2#usize) × (extension.Ext 16#usize) ×
    (extension.Ext 16#usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, i5, i6, a7, v12, a8, a9, a10, s1, t1, v13, a11, a12, o1, f1,
      v14, v15, i7, i8, v16, v17, l1, v18, v19, v20, e3, a13, e4, e5, v21, v22,
      v23, values1) => engine.Helper.fold_shows_loop1_loop0.body
      showsProgramInst h i4 iter1 i5 i6 a7 v12 a8 a9 a10 s1 t1 v13 a11 a12 o1
      f1 v14 v15 i7 i8 v16 v17 l1 v18 v19 v20 e3 a13 e4 e5 v21 v22 v23 values1)
    (iter, i, i1, a, v, a1, a2, a3, s, t, v1, a4, a5, o, f, v2, v3, i2, i3, v4,
      v5, l, v6, v7, v8, e, a6, e1, e2, v9, v10, v11, values)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::fold_shows]: loop body 2:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.fold_shows_loop1.body
  {P : Type} (showsProgramInst : shows.Program P)
  (h : alloc.vec.Vec (extension.Ext 16#usize))
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.Usize 3#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 32#usize)
  (a3 : Array Std.U8 64#usize) (s : engine.Step) (t : P) (v1 : shows.View)
  (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize) (o : deal.Own)
  (f : shows.Fresh) (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (i2 : Std.Usize) (i3 : Std.Usize) (v4 : alloc.vec.Vec shows.Show)
  (v5 : alloc.vec.Vec Std.U32) (l : check.Log) (v6 : alloc.vec.Vec Std.Usize)
  (v7 : alloc.vec.Vec (extension.Ext 16#usize))
  (v8 : alloc.vec.Vec (extension.Ext 16#usize)) (e : extension.Ext 16#usize)
  (a6 : Array (extension.Ext 16#usize) 2#usize) (e1 : extension.Ext 16#usize)
  (e2 : extension.Ext 16#usize) (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec Std.U32) (v11 : alloc.vec.Vec Std.U32)
  (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.Usize
    × (Array Std.Usize 3#usize) × (alloc.vec.Vec (Array Std.U8 32#usize)) ×
    (Array Std.U8 64#usize) × (Array Std.U8 32#usize) × (Array Std.U8 64#usize)
    × engine.Step × P × shows.View × (Array Std.U8 64#usize) × (Array Std.U8
    64#usize) × deal.Own × shows.Fresh × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize × (alloc.vec.Vec
    shows.Show) × (alloc.vec.Vec Std.U32) × check.Log × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (extension.Ext 16#usize)) × (alloc.vec.Vec
    (extension.Ext 16#usize)) × (extension.Ext 16#usize) × (Array
    (extension.Ext 16#usize) 2#usize) × (extension.Ext 16#usize) ×
    (extension.Ext 16#usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)) (Std.Usize ×
    Std.Usize × (Array Std.Usize 3#usize) × (alloc.vec.Vec (Array Std.U8
    32#usize)) × (Array Std.U8 64#usize) × (Array Std.U8 32#usize) × (Array
    Std.U8 64#usize) × P × shows.View × (Array Std.U8 64#usize) × (Array Std.U8
    64#usize) × deal.Own × shows.Fresh × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize × (alloc.vec.Vec
    shows.Show) × (alloc.vec.Vec Std.U32) × check.Log × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (extension.Ext 16#usize)) × (alloc.vec.Vec
    (extension.Ext 16#usize)) × (extension.Ext 16#usize) × (Array
    (extension.Ext 16#usize) 2#usize) × (extension.Ext 16#usize) ×
    (extension.Ext 16#usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none =>
    ok (done (i, i1, a, v, a1, a2, a3, t, v1, a4, a5, o, f, v2, v3, i2, i3, v4,
      v5, l, v6, v7, v8, e, a6, e1, e2, v9, v10, v11, values))
  | some i4 =>
    let (i5, i6, a7, v12, a8, a9, a10, s1, t1, v13, a11, a12, o2, f1, v14, v15,
      i7, i8, v16, v17, l1, v18, v19, v20, e3, a13, e4, e5, v21, v22, v23,
      values1) ←
      engine.Helper.fold_shows_loop1_loop0 showsProgramInst
        { start := 0#usize, «end» := 16#usize } i i1 a v a1 a2 a3 s t v1 a4 a5
        o f v2 v3 i2 i3 v4 v5 l v6 v7 v8 e a6 e1 e2 v9 v10 v11 h values i4
    ok (cont (iter1, i5, i6, a7, v12, a8, a9, a10, s1, t1, v13, a11, a12, o2,
      f1, v14, v15, i7, i8, v16, v17, l1, v18, v19, v20, e3, a13, e4, e5, v21,
      v22, v23, values1))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::fold_shows]: loop 2:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.fold_shows_loop1
  {P : Type} (showsProgramInst : shows.Program P)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.Usize 3#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 32#usize)
  (a3 : Array Std.U8 64#usize) (s : engine.Step) (t : P) (v1 : shows.View)
  (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize) (o : deal.Own)
  (f : shows.Fresh) (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (i2 : Std.Usize) (i3 : Std.Usize) (v4 : alloc.vec.Vec shows.Show)
  (v5 : alloc.vec.Vec Std.U32) (l : check.Log) (v6 : alloc.vec.Vec Std.Usize)
  (v7 : alloc.vec.Vec (extension.Ext 16#usize))
  (v8 : alloc.vec.Vec (extension.Ext 16#usize)) (e : extension.Ext 16#usize)
  (a6 : Array (extension.Ext 16#usize) 2#usize) (e1 : extension.Ext 16#usize)
  (e2 : extension.Ext 16#usize) (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec Std.U32) (v11 : alloc.vec.Vec Std.U32)
  (h : alloc.vec.Vec (extension.Ext 16#usize)) (values : alloc.vec.Vec Std.U32)
  :
  Result (Std.Usize × Std.Usize × (Array Std.Usize 3#usize) × (alloc.vec.Vec
    (Array Std.U8 32#usize)) × (Array Std.U8 64#usize) × (Array Std.U8
    32#usize) × (Array Std.U8 64#usize) × P × shows.View × (Array Std.U8
    64#usize) × (Array Std.U8 64#usize) × deal.Own × shows.Fresh ×
    (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize ×
    (alloc.vec.Vec shows.Show) × (alloc.vec.Vec Std.U32) × check.Log ×
    (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (extension.Ext 16#usize)) ×
    (alloc.vec.Vec (extension.Ext 16#usize)) × (extension.Ext 16#usize) ×
    (Array (extension.Ext 16#usize) 2#usize) × (extension.Ext 16#usize) ×
    (extension.Ext 16#usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, i4, i5, a7, v12, a8, a9, a10, s1, t1, v13, a11, a12, o1, f1,
      v14, v15, i6, i7, v16, v17, l1, v18, v19, v20, e3, a13, e4, e5, v21, v22,
      v23, values1) => engine.Helper.fold_shows_loop1.body showsProgramInst h
      iter1 i4 i5 a7 v12 a8 a9 a10 s1 t1 v13 a11 a12 o1 f1 v14 v15 i6 i7 v16
      v17 l1 v18 v19 v20 e3 a13 e4 e5 v21 v22 v23 values1)
    (iter, i, i1, a, v, a1, a2, a3, s, t, v1, a4, a5, o, f, v2, v3, i2, i3, v4,
      v5, l, v6, v7, v8, e, a6, e1, e2, v9, v10, v11, values)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::fold_shows]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.fold_shows
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (f : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let i ← f + 1#usize
  let i1 := alloc.vec.Vec.len self.plan
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.plan f
  let i3 ← engine.Helper.length showsProgramInst self f
  let fold ← check.Fold.new i2 i3 (i = i1)
  if i = i1
  then
    let (r, self1) ← engine.Helper.take_randoms showsProgramInst self 32#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let e ← extension.Ext.at 16#usize s 0#usize
      let s1 := alloc.vec.Vec.deref val
      let e1 ← extension.Ext.at 16#usize s1 16#usize
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) val
      let h ←
        if f = 0#usize
        then
          do
          let s2 := alloc.vec.Vec.deref self1.u
          let s3 := alloc.vec.Vec.deref self1.v
          let e2 ← Array.index_usize (Array.make 2#usize [ e, e1 ]) 0#usize
          let e3 ← Array.index_usize (Array.make 2#usize [ e, e1 ]) 1#usize
          check.products extension.Ext16.Insts.Gyre_helpedCheckEntry
            extension.Ext16.Insts.Gyre_helpedCheckEntry fold s2 s3 (e2, e3)
        else
          do
          let s2 := alloc.vec.Vec.deref self1.u
          let s3 := alloc.vec.Vec.deref self1.v
          let e2 ← Array.index_usize (Array.make 2#usize [ e, e1 ]) 0#usize
          let e3 ← Array.index_usize (Array.make 2#usize [ e, e1 ]) 1#usize
          check.products extension.Ext16.Insts.Gyre_helpedCheckEntry
            extension.Ext16.Insts.Gyre_helpedCheckEntry fold s2 s3 (e2, e3)
      let i4 := alloc.vec.Vec.len h
      let i5 ← 16#usize * i4
      let i6 ← self1.at_random + i5
      let i7 := alloc.vec.Vec.len self1.randoms
      if i6 > i7
      then
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 16#usize)) h
        ok (core.result.Result.Err wire.Abort.Rule,
          { self1 with chunk := (Array.make 2#usize [ e, e1 ]) })
      else
        let i8 := alloc.vec.Vec.len h
        let i9 ← 16#usize * i8
        let i10 ← self1.at_cover + i9
        let i11 := alloc.vec.Vec.len self1.covers
        if i10 > i11
        then
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              (extension.Ext.Insts.ZeroizeDefaultIsZeroes 16#usize)) h
          ok (core.result.Result.Err wire.Abort.Rule,
            { self1 with chunk := (Array.make 2#usize [ e, e1 ]) })
        else
          let i12 := alloc.vec.Vec.len h
          let i13 ← 16#usize * i12
          let values := alloc.vec.Vec.with_capacity Std.U32 i13
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes) self1.h_masks
          let i14 := alloc.vec.Vec.len h
          let i15 ← 16#usize * i14
          let v := alloc.vec.Vec.with_capacity Std.U32 i15
          let i16 := alloc.vec.Vec.len h
          let (i17, i18, a, v1, a1, a2, a3, t, v2, a4, a5, o, f1, v3, v4, i19,
            i20, v5, v6, l, v7, v8, v9, e2, a6, e3, e4, v10, v11, v12, values1)
            ←
            engine.Helper.fold_shows_loop0 showsProgramInst
              { start := 0#usize, «end» := i16 } self1.id self1.m self1.shape
              self1.keys self1.kid self1.task self1.nonce self1.step
              self1.program self1.view self1.rid self1.dg self1.own self1.fresh
              self1.randoms self1.covers self1.at_random self1.at_cover
              self1.pending self1.pending_masks self1.log self1.plan 
              self1.u self1.v self1.z (Array.make 2#usize [ e, e1 ])
              self1.gamma self1.last_coin v self1.tested self1.sent h values
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              (extension.Ext.Insts.ZeroizeDefaultIsZeroes 16#usize)) h
          let i21 ← lift (UScalar.cast .U8 f)
          let s2 := alloc.vec.Vec.deref values1
          let v13 ← engine.shown s2
          ok (core.result.Result.Ok v13,
            {
              id := i17,
              m := i18,
              shape := a,
              keys := v1,
              kid := a1,
              task := a2,
              nonce := a3,
              step := (engine.Step.Folded i21),
              program := t,
              view := v2,
              rid := a4,
              dg := a5,
              own := o,
              fresh := f1,
              randoms := v3,
              covers := v4,
              at_random := i19,
              at_cover := i20,
              pending := v5,
              pending_masks := v6,
              log := l,
              plan := v7,
              u := v8,
              v := v9,
              z := e2,
              chunk := a6,
              gamma := e3,
              last_coin := e4,
              h_masks := v10,
              tested := v11,
              sent := v12
            })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r1, self1)
  else
    let h ←
      if f = 0#usize
      then check.first_products fold self.log self.gamma
      else
        do
        let s := alloc.vec.Vec.deref self.u
        let s1 := alloc.vec.Vec.deref self.v
        let e ← Array.index_usize self.chunk 0#usize
        let e1 ← Array.index_usize self.chunk 1#usize
        check.products extension.Ext16.Insts.Gyre_helpedCheckEntry
          extension.Ext16.Insts.Gyre_helpedCheckEntry fold s s1 (e, e1)
    let i4 := alloc.vec.Vec.len h
    let i5 ← 16#usize * i4
    let i6 ← self.at_random + i5
    let i7 := alloc.vec.Vec.len self.randoms
    if i6 > i7
    then
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          (extension.Ext.Insts.ZeroizeDefaultIsZeroes 16#usize)) h
      ok (core.result.Result.Err wire.Abort.Rule, self)
    else
      let i8 := alloc.vec.Vec.len h
      let i9 ← 16#usize * i8
      let i10 ← self.at_cover + i9
      let i11 := alloc.vec.Vec.len self.covers
      if i10 > i11
      then
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 16#usize)) h
        ok (core.result.Result.Err wire.Abort.Rule, self)
      else
        let i12 := alloc.vec.Vec.len h
        let i13 ← 16#usize * i12
        let values := alloc.vec.Vec.with_capacity Std.U32 i13
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) self.h_masks
        let i14 := alloc.vec.Vec.len h
        let i15 ← 16#usize * i14
        let v := alloc.vec.Vec.with_capacity Std.U32 i15
        let i16 := alloc.vec.Vec.len h
        let (i17, i18, a, v1, a1, a2, a3, t, v2, a4, a5, o, f1, v3, v4, i19,
          i20, v5, v6, l, v7, v8, v9, e, a6, e1, e2, v10, v11, v12, values1) ←
          engine.Helper.fold_shows_loop1 showsProgramInst
            { start := 0#usize, «end» := i16 } self.id self.m self.shape
            self.keys self.kid self.task self.nonce self.step self.program
            self.view self.rid self.dg self.own self.fresh self.randoms
            self.covers self.at_random self.at_cover self.pending
            self.pending_masks self.log self.plan self.u self.v self.z
            self.chunk self.gamma self.last_coin v self.tested self.sent h
            values
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 16#usize)) h
        let i21 ← lift (UScalar.cast .U8 f)
        let s := alloc.vec.Vec.deref values1
        let v13 ← engine.shown s
        ok (core.result.Result.Ok v13,
          {
            id := i17,
            m := i18,
            shape := a,
            keys := v1,
            kid := a1,
            task := a2,
            nonce := a3,
            step := (engine.Step.Folded i21),
            program := t,
            view := v2,
            rid := a4,
            dg := a5,
            own := o,
            fresh := f1,
            randoms := v3,
            covers := v4,
            at_random := i19,
            at_cover := i20,
            pending := v5,
            pending_masks := v6,
            log := l,
            plan := v7,
            u := v8,
            v := v9,
            z := e,
            chunk := a6,
            gamma := e1,
            last_coin := e2,
            h_masks := v10,
            tested := v11,
            sent := v12
          })

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::read_coin]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.read_coin_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : hash.Stream)
  (coin : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Stream × (Array
    Std.U32 16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done coin)
  | some i =>
    let (i1, s1) ← hash.uniform s
    let a ← Array.update coin i i1
    ok (cont (iter1, s1, a))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::read_coin]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.read_coin_loop
  (iter : core.ops.range.Range Std.Usize) (s : hash.Stream)
  (coin : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, s1, coin1) => engine.Helper.read_coin_loop.body iter1 s1
      coin1)
    (iter, s, coin)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::read_coin]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.read_coin
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (geo : pack.Geometry) (incoming : Slice Std.U8) (index : Std.U32) :
  Result ((core.result.Result (extension.Ext 16#usize) wire.Abort) ×
    (engine.Helper P))
  := do
  let n ← engine.coin_sharings geo.k
  let r ← wire.Reader.new incoming
  let (r1, r2) ← engine.lists r self.m n
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← wire.Reader.end r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) val self.id
      let b ←
        alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 v self.sent
      if b
      then ok (core.result.Result.Err wire.Abort.Echo, self)
      else
        let s := alloc.vec.Vec.deref val
        let (lanes, fits) ← engine.opened_lanes geo s n
        if fits
        then
          let self1 ← engine.Helper.absorb showsProgramInst self incoming
          let s1 ←
            lift (Array.to_slice
              (Array.make 16#usize [
                103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8,
                112#u8, 101#u8, 100#u8, 47#u8, 99#u8, 111#u8, 105#u8, 110#u8
                ]))
          let s2 ← lift (Array.to_slice self1.dg)
          let a ← lift (core.num.U32.to_le_bytes index)
          let s3 ← lift (Array.to_slice a)
          let s4 := alloc.vec.Vec.deref lanes
          let v1 ← hash.bytes_of s4
          let s5 := alloc.vec.Vec.deref v1
          let s6 ← lift (Array.to_slice (Array.make 3#usize [ s2, s3, s5 ]))
          let s7 ← hash.stream s1 s6
          let coin := Array.repeat 16#usize 0#u32
          let coin1 ←
            engine.Helper.read_coin_loop
              { start := 0#usize, «end» := 16#usize } s7 coin
          ok (core.result.Result.Ok coin1, self1)
        else ok (core.result.Result.Err wire.Abort.Fit, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (extension.Ext 16#usize) (core.convert.FromSame wire.Abort) residual
      ok (r4, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (extension.Ext 16#usize) (core.convert.FromSame wire.Abort) residual
    ok (r3, self)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::fold_coin]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.fold_coin_loop.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec (extension.Ext 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 16#usize))) (alloc.vec.Vec (extension.Ext 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some i =>
    let s := alloc.vec.Vec.deref v
    let i1 ← 16#usize * i
    let e ← extension.Ext.at 16#usize s i1
    let kept1 ← alloc.vec.Vec.push kept e
    ok (cont (iter1, kept1))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::fold_coin]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.fold_coin_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (kept : alloc.vec.Vec (extension.Ext 16#usize)) :
  Result (alloc.vec.Vec (extension.Ext 16#usize))
  := do
  loop
    (fun (iter1, kept1) => engine.Helper.fold_coin_loop.body v iter1 kept1)
    (iter, kept)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::fold_coin]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.fold_coin
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (geo : pack.Geometry) (incoming : Slice Std.U8) (f : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let i ← lift (UScalar.cast .U32 f)
  let i1 ← 1#u32 + i
  let (r, self1) ←
    engine.Helper.read_coin showsProgramInst self geo incoming i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 ← f + 1#usize
    let i3 := alloc.vec.Vec.len self1.plan
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self1.plan f
    let i5 ← engine.Helper.length showsProgramInst self1 f
    let fold ← check.Fold.new i4 i5 (i2 = i3)
    let b ← check.on_node fold val
    if b
    then ok (core.result.Result.Err wire.Abort.Coin, self1)
    else
      let i6 := alloc.vec.Vec.len self1.h_masks
      let i7 ← i6 / 16#usize
      let kept := alloc.vec.Vec.with_capacity (extension.Ext 16#usize) i7
      let i8 := alloc.vec.Vec.len self1.h_masks
      let i9 ← i8 / 16#usize
      let kept1 ←
        engine.Helper.fold_coin_loop { start := 0#usize, «end» := i9 }
          self1.h_masks kept
      let s := alloc.vec.Vec.deref kept1
      let e ← check.claim_at_coin fold s self1.z val
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          (extension.Ext.Insts.ZeroizeDefaultIsZeroes 16#usize)) kept1
      let v ← engine.fold_base fold
      let s1 := alloc.vec.Vec.deref v
      let lambda ← check.lagrange_at s1 val
      let (a, masked, u) ←
        if f = 0#usize
        then
          do
          let v1 ←
            if i2 = i3
            then
              do
              let s2 := alloc.vec.Vec.deref self1.u
              let s3 := alloc.vec.Vec.deref lambda
              let e1 ← Array.index_usize self1.chunk 0#usize
              check.at_coin extension.Ext16.Insts.Gyre_helpedCheckEntry fold s2
                s3 e1
            else
              let s2 := alloc.vec.Vec.deref lambda
              check.first_at_coin fold self1.log self1.gamma s2
          ok (self1.chunk, decide (i2 = i3), v1)
        else
          do
          let s2 := alloc.vec.Vec.deref self1.u
          let s3 := alloc.vec.Vec.deref lambda
          let e1 ← Array.index_usize self1.chunk 0#usize
          let u1 ←
            check.at_coin extension.Ext16.Insts.Gyre_helpedCheckEntry fold s2
              s3 e1
          ok (self1.chunk, decide (i2 = i3), u1)
      let (a1, masked1, v1) ←
        if f = 0#usize
        then
          do
          let v2 ←
            if masked
            then
              do
              let s2 := alloc.vec.Vec.deref self1.v
              let s3 := alloc.vec.Vec.deref lambda
              let e1 ← Array.index_usize a 1#usize
              check.at_coin extension.Ext16.Insts.Gyre_helpedCheckEntry fold s2
                s3 e1
            else
              do
              let s2 ← check.first_right self1.log
              let s3 := alloc.vec.Vec.deref lambda
              check.at_coin U32.Insts.Gyre_helpedCheckEntry fold s2 s3 0#u32
          ok (a, masked, v2)
        else
          do
          let s2 := alloc.vec.Vec.deref self1.v
          let s3 := alloc.vec.Vec.deref lambda
          let e1 ← Array.index_usize a 1#usize
          let v2 ←
            check.at_coin extension.Ext16.Insts.Gyre_helpedCheckEntry fold s2
              s3 e1
          ok (a, masked, v2)
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          (extension.Ext.Insts.ZeroizeDefaultIsZeroes 16#usize)) self1.u
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          (extension.Ext.Insts.ZeroizeDefaultIsZeroes 16#usize)) self1.v
      if masked1
      then
        let v2 ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32)
            (alloc.vec.Vec.new Std.U32) self1.m
        let s2 := alloc.vec.Vec.deref v2
        let i10 ← engine.SEALED_STAGE
        let v3 ←
          engine.Helper.macs showsProgramInst
            {
              self1
                with
                step := engine.Step.Sealed,
                u,
                v := v1,
                z := e,
                chunk := a1,
                last_coin := val
            } i10
        let s3 := alloc.vec.Vec.deref v3
        let v4 ← engine.route s2 s3
        ok (core.result.Result.Ok v4,
          {
            self1
              with
              step := engine.Step.Sealed,
              u,
              v := v1,
              z := e,
              chunk := a1,
              last_coin := val
          })
      else
        let i10 ← f + 1#usize
        engine.Helper.fold_shows showsProgramInst
          { self1 with u, v := v1, z := e, chunk := a1 } i10
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self1)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::coin_points]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.coin_points
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (k : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let i ← engine.coin_sharings k
  let (r, self1) ← engine.Helper.take_randoms showsProgramInst self i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let v ← engine.opened s
    ok (core.result.Result.Ok v, { self1 with sent := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self1)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::fold_echo]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.fold_echo
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (incoming : Slice Std.U8) (f : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let counts ← alloc.vec.from_elem core.clone.CloneUsize 0#usize self.m
  let s := alloc.vec.Vec.deref counts
  let r ← engine.Helper.delivery showsProgramInst self incoming s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, macs) := val
    let s1 := alloc.vec.Vec.deref macs
    let i ← lift (UScalar.cast .U32 f)
    let i1 ← 1#u32 + i
    let r1 ← engine.Helper.test_macs showsProgramInst self s1 i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i2 ← lift (UScalar.cast .U8 f)
      let i3 ← i2 + 1#u8
      let i4 ← shows.View.lanes self.view
      engine.Helper.coin_points showsProgramInst
        { self with step := (engine.Step.Coin i3) } i4
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::folded]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.folded_loop.body
  {P : Type} (geo : pack.Geometry) (self : engine.Helper P)
  (lanes : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) ((engine.Helper P) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, kept))
  | some t =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.h_masks t
    let i1 ← geo.k * t
    let i2 ← geo.k * t
    let i3 ← i2 + geo.k
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        lanes { start := i1, «end» := i3 }
    let i4 ← shows.View.at self.view s
    let i5 ← mldsa.ring.add i i4
    let kept1 ← alloc.vec.Vec.push kept i5
    ok (cont (iter1, kept1))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::folded]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.folded_loop
  {P : Type} (geo : pack.Geometry) (iter : core.ops.range.Range Std.Usize)
  (self : engine.Helper P) (lanes : alloc.vec.Vec Std.U32)
  (kept : alloc.vec.Vec Std.U32) :
  Result ((engine.Helper P) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, kept1) => engine.Helper.folded_loop.body geo self lanes iter1
      kept1)
    (iter, kept)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::folded]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.folded
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (geo : pack.Geometry) (incoming : Slice Std.U8) (f : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let count := alloc.vec.Vec.len self.h_masks
  let r ← wire.Reader.new incoming
  let i ← geo.k * count
  let (r1, r2) ← wire.Reader.values r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← wire.Reader.end r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let self1 ← engine.Helper.absorb showsProgramInst self incoming
      let kept := alloc.vec.Vec.with_capacity Std.U32 count
      let (self2, kept1) ←
        engine.Helper.folded_loop geo { start := 0#usize, «end» := count }
          self1 val kept
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) self2.h_masks
      let i1 ← lift (UScalar.cast .U8 f)
      let v ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32)
          (alloc.vec.Vec.new Std.U32) self2.m
      let s := alloc.vec.Vec.deref v
      let i2 ← lift (UScalar.cast .U32 f)
      let i3 ← 1#u32 + i2
      let v1 ←
        engine.Helper.macs showsProgramInst
          { self2 with step := (engine.Step.FoldEcho i1), h_masks := kept1 } i3
      let s1 := alloc.vec.Vec.deref v1
      let v2 ← engine.route s s1
      ok (core.result.Result.Ok v2,
        { self2 with step := (engine.Step.FoldEcho i1), h_masks := kept1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r4, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r3, self)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::first_coin]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.first_coin_loop.body
  (right : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (extension.Ext 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 16#usize))) (alloc.vec.Vec (extension.Ext 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← Slice.index_usize right i
    let e ← extension.Ext.of 16#usize i1
    let v1 ← alloc.vec.Vec.push v e
    ok (cont (iter1, v1))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::first_coin]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.first_coin_loop
  (iter : core.ops.range.Range Std.Usize) (right : Slice Std.U32)
  (v : alloc.vec.Vec (extension.Ext 16#usize)) :
  Result (alloc.vec.Vec (extension.Ext 16#usize))
  := do
  loop
    (fun (iter1, v1) => engine.Helper.first_coin_loop.body right iter1 v1)
    (iter, v)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::first_coin]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.first_coin
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (geo : pack.Geometry) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let (r, self1) ←
    engine.Helper.read_coin showsProgramInst self geo incoming 0#u32
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let e ← check.first_total self1.log val
    let i := alloc.vec.Vec.len self1.plan
    if i = 1#usize
    then
      let v ← check.first_left self1.log val
      let right ← check.first_right self1.log
      let i1 := Slice.len right
      let v1 := alloc.vec.Vec.with_capacity (extension.Ext 16#usize) i1
      let i2 := Slice.len right
      let v2 ←
        engine.Helper.first_coin_loop { start := 0#usize, «end» := i2 } right
          v1
      engine.Helper.fold_shows showsProgramInst
        { self1 with u := v, v := v2, z := e, gamma := val } 0#usize
    else
      engine.Helper.fold_shows showsProgramInst
        { self1 with z := e, gamma := val } 0#usize
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self1)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::dealt]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.dealt
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (geo : pack.Geometry) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let counts ← alloc.vec.from_elem core.clone.CloneUsize 0#usize self.m
  let s := alloc.vec.Vec.deref counts
  let r ← engine.Helper.delivery showsProgramInst self incoming s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, macs) := val
    let s1 := alloc.vec.Vec.deref macs
    let i ← engine.DEALT_STAGE
    let r1 ← engine.Helper.test_macs showsProgramInst self s1 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      engine.Helper.coin_points showsProgramInst
        { self with step := (engine.Step.Coin 0#u8) } geo.k
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::echo]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.echo_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (dr : Std.Usize)
  (dc : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (counts : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done counts)
  | some i5 =>
    let i6 ←
      deal.sent
        {
          m := i1,
          h := i2,
          k := i3,
          d := i4,
          to_lanes := v,
          to_points := v1,
          seeded := v2,
          fill := v3,
          solved := v4,
          cover := v5,
          extract := v6
        } i5 i dr dc
    let counts1 ← alloc.vec.Vec.push counts i6
    ok (cont (iter1, counts1))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::echo]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.echo_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (dr : Std.Usize)
  (dc : Std.Usize) (counts : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, counts1) => engine.Helper.echo_loop.body i i1 i2 i3 i4 v v1 v2
      v3 v4 v5 v6 dr dc iter1 counts1)
    (iter, counts)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::echo]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.echo
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (geo : pack.Geometry) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let i ← check.Log.pairs self.log
  let (n_random, n_cover) ← engine.check_counts geo.k i
  let dr ← deal.dealings geo n_random
  let dc ← deal.dealings geo n_cover
  let counts := alloc.vec.Vec.with_capacity Std.Usize self.m
  let counts1 ←
    engine.Helper.echo_loop { start := 0#usize, «end» := self.m } self.id 
      geo.m geo.h geo.k geo.d geo.to_lanes geo.to_points geo.seeded geo.fill
      geo.solved geo.cover geo.extract dr dc counts
  let s := alloc.vec.Vec.deref counts1
  let r ← engine.Helper.delivery showsProgramInst self incoming s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (values, macs) := val
    let s1 := alloc.vec.Vec.deref macs
    let r1 ← engine.Helper.test_macs showsProgramInst self s1 0#u32
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (own, o) ← core.mem.take deal.Own.Insts.CoreDefaultDefault self.own
      let s2 := alloc.vec.Vec.deref self.keys
      let s3 := alloc.vec.Vec.deref values
      let (randoms, covers) ←
        deal.receive geo self.id s2 self.rid engine.SECOND_PHASE s3 own
          (n_random, n_cover)
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) self.randoms
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) self.covers
      let v ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32)
          (alloc.vec.Vec.new Std.U32) self.m
      let s4 := alloc.vec.Vec.deref v
      let i1 ← engine.DEALT_STAGE
      let v1 ←
        engine.Helper.macs showsProgramInst
          {
            self
              with
              step := engine.Step.Dealt,
              own := o,
              randoms,
              covers,
              at_random := 0#usize,
              at_cover := 0#usize
          } i1
      let s5 := alloc.vec.Vec.deref v1
      let v2 ← engine.route s4 s5
      ok (core.result.Result.Ok v2,
        {
          self
            with
            step := engine.Step.Dealt,
            own := o,
            randoms,
            covers,
            at_random := 0#usize,
            at_cover := 0#usize
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::begin_check]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.begin_check
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (geo : pack.Geometry) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let i ← check.Log.pairs self.log
  let i1 ← engine.MOST_PAIRS
  if i > i1
  then ok (core.result.Result.Err wire.Abort.Rule, self)
  else
    let i2 ← check.Log.pairs self.log
    let v ← check.schedule i2
    let i3 ← check.Log.pairs self.log
    let (n_random, n_cover) ← engine.check_counts geo.k i3
    let dr ← deal.dealings geo n_random
    let dc ← deal.dealings geo n_cover
    let s := alloc.vec.Vec.deref self.keys
    let (out, own) ← deal.deal geo self.id s self.rid engine.SECOND_PHASE dr dc
    let s1 := alloc.vec.Vec.deref out
    let v1 ←
      engine.Helper.macs showsProgramInst
        { self with step := engine.Step.Echo, own, plan := v } 0#u32
    let s2 := alloc.vec.Vec.deref v1
    let v2 ← engine.route s1 s2
    ok (core.result.Result.Ok v2,
      { self with step := engine.Step.Echo, own, plan := v })

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::ask]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.ask_loop0.body
  (shows1 : alloc.vec.Vec shows.Show) (iter : core.ops.range.Range Std.Usize)
  (kept : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some t =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice shows.Show)
        shows1 t
    let b ← shows.Kind.Insts.CoreCmpPartialEqKind.eq s.kind shows.Kind.Keep
    if b
    then let kept1 ← kept + 1#usize
         ok (cont (iter1, kept1))
    else ok (cont (iter1, kept))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::ask]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.ask_loop0
  (iter : core.ops.range.Range Std.Usize) (shows1 : alloc.vec.Vec shows.Show)
  (kept : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, kept1) => engine.Helper.ask_loop0.body shows1 iter1 kept1)
    (iter, kept)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::ask]: loop body 1:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.ask_loop1.body
  {P : Type} (showsProgramInst : shows.Program P)
  (shows1 : alloc.vec.Vec shows.Show) (iter : core.ops.range.Range Std.Usize)
  (self : engine.Helper P) (values : alloc.vec.Vec Std.U32)
  (masks : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (engine.Helper P) ×
    (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)) ((engine.Helper P) ×
    (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, values, masks))
  | some t =>
    let (cover, self1) ← engine.Helper.take_cover showsProgramInst self
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice shows.Show)
        shows1 t
    let b ← shows.Kind.Insts.CoreCmpPartialEqKind.eq s.kind shows.Kind.Keep
    let (self2, mask) ←
      if b
      then
        do
        let (mask1, self3) ← engine.Helper.take_random showsProgramInst self1
        ok (self3, mask1)
      else ok (self1, 0#u32)
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice shows.Show)
        shows1 t
    let i ← shows.Show.value s1
    let i1 ← mldsa.ring.sub i mask
    let i2 ← mldsa.ring.sub i1 cover
    let values1 ← alloc.vec.Vec.push values i2
    let masks1 ← alloc.vec.Vec.push masks mask
    ok (cont (iter1, self2, values1, masks1))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::ask]: loop 1:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.ask_loop1
  {P : Type} (showsProgramInst : shows.Program P)
  (iter : core.ops.range.Range Std.Usize) (self : engine.Helper P)
  (shows1 : alloc.vec.Vec shows.Show) (values : alloc.vec.Vec Std.U32)
  (masks : alloc.vec.Vec Std.U32) :
  Result ((engine.Helper P) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32))
  := do
  loop
    (fun (iter1, self1, values1, masks1) => engine.Helper.ask_loop1.body
      showsProgramInst shows1 iter1 self1 values1 masks1)
    (iter, self, values, masks)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::ask]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.ask
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (geo : pack.Geometry) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let (shows1, t, f) ← showsProgramInst.ask self.program self.fresh
  let i ← shows.Fresh.taken f
  let i1 ← showsProgramInst.fresh t
  if i > i1
  then
    ok (core.result.Result.Err wire.Abort.Rule,
      { self with program := t, fresh := f })
  else
    let b ← alloc.vec.Vec.is_empty Global shows1
    if b
    then
      engine.Helper.begin_check showsProgramInst
        { self with program := t, fresh := f } geo
    else
      let i2 := alloc.vec.Vec.len shows1
      let kept ←
        engine.Helper.ask_loop0 { start := 0#usize, «end» := i2 } shows1
          0#usize
      let i3 := alloc.vec.Vec.len shows1
      let i4 ← self.at_cover + i3
      let i5 := alloc.vec.Vec.len self.covers
      if i4 > i5
      then
        ok (core.result.Result.Err wire.Abort.Rule,
          { self with program := t, fresh := f })
      else
        let i6 ← self.at_random + kept
        let i7 := alloc.vec.Vec.len self.randoms
        if i6 > i7
        then
          ok (core.result.Result.Err wire.Abort.Rule,
            { self with program := t, fresh := f })
        else
          let i8 := alloc.vec.Vec.len shows1
          let values := alloc.vec.Vec.with_capacity Std.U32 i8
          let i9 := alloc.vec.Vec.len shows1
          let masks := alloc.vec.Vec.with_capacity Std.U32 i9
          let i10 := alloc.vec.Vec.len shows1
          let (self1, values1, masks1) ←
            engine.Helper.ask_loop1 showsProgramInst
              { start := 0#usize, «end» := i10 }
              { self with program := t, fresh := f } shows1 values masks
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes) self1.pending_masks
          let s := alloc.vec.Vec.deref values1
          let v ← engine.shown s
          ok (core.result.Result.Ok v,
            { self1 with pending := shows1, pending_masks := masks1 })

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::run]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.run_loop.body
  (geo : pack.Geometry) (v : shows.View) (v1 : alloc.vec.Vec shows.Show)
  (v2 : alloc.vec.Vec Std.U32) (lanes : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (l : check.Log)
  (outs : alloc.vec.Vec shows.Out) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.Log ×
    (alloc.vec.Vec shows.Out)) (check.Log × (alloc.vec.Vec shows.Out)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (l, outs))
  | some t =>
    let i ← geo.k * t
    let i1 ← geo.k * t
    let i2 ← i1 + geo.k
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        lanes { start := i, «end» := i2 }
    let «at» ← shows.View.at v l1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice shows.Show) v1
        t
    let b ← shows.Kind.Insts.CoreCmpPartialEqKind.eq s.kind shows.Kind.Keep
    let out ←
      if b
      then
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            v2 t
        let i4 ← mldsa.ring.add i3 «at»
        ok (shows.Out.Kept i4)
      else
        do
        let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU32 l1
        ok (shows.Out.Opened v3 «at»)
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice shows.Show) v1
        t
    let i3 ← shows.Out.point out
    let l2 ← check.Log.record l s1 i3
    let outs1 ← alloc.vec.Vec.push outs out
    ok (cont (iter1, l2, outs1))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::run]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.run_loop
  (geo : pack.Geometry) (iter : core.ops.range.Range Std.Usize)
  (v : shows.View) (v1 : alloc.vec.Vec shows.Show) (v2 : alloc.vec.Vec Std.U32)
  (l : check.Log) (lanes : alloc.vec.Vec Std.U32)
  (outs : alloc.vec.Vec shows.Out) :
  Result (check.Log × (alloc.vec.Vec shows.Out))
  := do
  loop
    (fun (iter1, l1, outs1) => engine.Helper.run_loop.body geo v v1 v2 lanes
      iter1 l1 outs1)
    (iter, l, outs)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::run]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.run
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (geo : pack.Geometry) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let r ← wire.Reader.new incoming
  let i := alloc.vec.Vec.len self.pending
  let i1 ← geo.k * i
  let (r1, r2) ← wire.Reader.values r i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← wire.Reader.end r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let self1 ← engine.Helper.absorb showsProgramInst self incoming
      let s := alloc.vec.Vec.deref self1.pending
      let l ← check.Log.reserve self1.log s
      let i2 := alloc.vec.Vec.len self1.pending
      let outs := alloc.vec.Vec.with_capacity shows.Out i2
      let i3 := alloc.vec.Vec.len self1.pending
      let (l1, outs1) ←
        engine.Helper.run_loop geo { start := 0#usize, «end» := i3 } 
          self1.view self1.pending self1.pending_masks l val outs
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) self1.pending_masks
      let s1 := alloc.vec.Vec.deref outs1
      let t ← showsProgramInst.take self1.program s1
      let _ ← shows.wipe_whole outs1
      engine.Helper.ask showsProgramInst
        {
          self1
            with
            program := t,
            pending := (alloc.vec.Vec.new shows.Show),
            pending_masks := (alloc.vec.Vec.new Std.U32),
            log := l1
        } geo
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r4, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r3, self)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::first]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.Helper.first_loop.body
  (i : Std.Usize) (geo : pack.Geometry) (dr : Std.Usize) (dc : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (counts : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done counts)
  | some i1 =>
    let i2 ← deal.sent geo i1 i dr dc
    let counts1 ← alloc.vec.Vec.push counts i2
    ok (cont (iter1, counts1))

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::first]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.Helper.first_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (geo : pack.Geometry)
  (dr : Std.Usize) (dc : Std.Usize) (counts : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, counts1) => engine.Helper.first_loop.body i geo dr dc iter1
      counts1)
    (iter, counts)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::first]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.first
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (geo : pack.Geometry) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let a ← showsProgramInst.shows self.program
  let kept ← Array.index_usize a 0#usize
  let opened ← Array.index_usize a 1#usize
  let fresh ← showsProgramInst.fresh self.program
  let n_random ← fresh + kept
  let n_cover ← kept + opened
  let dr ← deal.dealings geo n_random
  let dc ← deal.dealings geo n_cover
  let counts := alloc.vec.Vec.with_capacity Std.Usize self.m
  let counts1 ←
    engine.Helper.first_loop { start := 0#usize, «end» := self.m } self.id geo
      dr dc counts
  let s := alloc.vec.Vec.deref counts1
  let r ← engine.Helper.delivery showsProgramInst self incoming s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (values, _) := val
    let (own, o) ← core.mem.take deal.Own.Insts.CoreDefaultDefault self.own
    let s1 := alloc.vec.Vec.deref self.keys
    let s2 := alloc.vec.Vec.deref values
    let (randoms, covers) ←
      deal.receive geo self.id s1 self.rid engine.FIRST_PHASE s2 own (n_random,
        n_cover)
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U32) randoms { «end» := fresh }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s3
    let f ← shows.Fresh.of v
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 randoms
    engine.Helper.ask showsProgramInst
      {
        self
          with
          step := engine.Step.Run,
          own := o,
          fresh := f,
          randoms,
          covers,
          at_random := fresh,
          at_cover := 0#usize,
          tested := v1
      } geo
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r1, self)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::deal]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.deal
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (geo : pack.Geometry) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let r ← wire.Reader.new incoming
  let i ← 64#usize * self.m
  let (r1, r2) ← wire.Reader.impl.bytes r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← wire.Reader.end r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i1 ← 64#usize * self.id
      let i2 ← 64#usize * self.id
      let i3 ← i2 + 64#usize
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) val
          { start := i1, «end» := i3 }
      let s1 ← lift (Array.to_slice self.nonce)
      let b ← wire.same s s1
      if b
      then
        let s2 ←
          lift (Array.to_slice
            (Array.make 17#usize [
              103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8,
              112#u8, 101#u8, 100#u8, 47#u8, 98#u8, 97#u8, 116#u8, 99#u8,
              104#u8
              ]))
        let s3 ← lift (Array.to_slice self.kid)
        let s4 ← lift (Array.to_slice self.task)
        let s5 ← lift (Array.to_slice (Array.make 3#usize [ s3, s4, val ]))
        let a ← hash.digest s2 s5
        let a1 ← showsProgramInst.shows self.program
        let kept ← Array.index_usize a1 0#usize
        let opened ← Array.index_usize a1 1#usize
        let i4 ← showsProgramInst.fresh self.program
        let randoms ← i4 + kept
        let covers ← kept + opened
        let i5 ← showsProgramInst.fresh self.program
        let b1 ← engine.within_cap i5 (Array.make 2#usize [ kept, opened ])
        if b1
        then
          let dr ← deal.dealings geo randoms
          let dc ← deal.dealings geo covers
          let s6 := alloc.vec.Vec.deref self.keys
          let (out, own) ← deal.deal geo self.id s6 a engine.FIRST_PHASE dr dc
          let s7 := alloc.vec.Vec.deref out
          let a2 := Array.repeat 32#usize 0#u8
          let v ←
            alloc.vec.from_elem (core.clone.CloneArray 32#usize
              core.clone.CloneU8) a2 self.m
          let s8 := alloc.vec.Vec.deref v
          let v1 ← engine.route s7 s8
          ok (core.result.Result.Ok v1,
            { self with step := engine.Step.First, rid := a, dg := a, own })
        else
          ok (core.result.Result.Err wire.Abort.Rule,
            { self with rid := a, dg := a })
      else ok (core.result.Result.Err wire.Abort.Rule, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
      ok (r4, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
    ok (r3, self)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::start]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.start
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let s ← lift (Array.to_slice self.task)
  let b ← wire.same incoming s
  if b
  then
    let w ← wire.Writer.new
    let _ ← 1#isize + 0#isize
    let i ← lift (Std.Isize.wrapping_add 1#isize 0#isize)
    let i1 ← lift (IScalar.hcast .U8 i)
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
    let w1 ← wire.Writer.bytes w s1
    let s2 ← lift (Array.to_slice self.nonce)
    ct.open_slice core.marker.CopyU8 s2
    let s3 ← lift (Array.to_slice self.nonce)
    let w2 ← wire.Writer.bytes w1 s3
    let v ← wire.Writer.finish w2
    ok (core.result.Result.Ok v, { self with step := engine.Step.Deal })
  else ok (core.result.Result.Err wire.Abort.Rule, self)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::dispatch]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.dispatch
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (geo : pack.Geometry) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let b ←
    core.cmp.PartialEq.ne.trait_default engine.Step.Insts.CoreCmpPartialEqStep
      self.step engine.Step.Failed
  if b
  then
    let b1 ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqUsize
        (Array.make 3#usize [ geo.m, geo.h, geo.k ]) self.shape
    if b1
    then ok (core.result.Result.Err wire.Abort.Rule, self)
    else
      match self.step with
      | engine.Step.Start => engine.Helper.start showsProgramInst self incoming
      | engine.Step.Deal =>
        engine.Helper.deal showsProgramInst self geo incoming
      | engine.Step.First =>
        engine.Helper.first showsProgramInst self geo incoming
      | engine.Step.Run => engine.Helper.run showsProgramInst self geo incoming
      | engine.Step.Echo =>
        engine.Helper.echo showsProgramInst self geo incoming
      | engine.Step.Dealt =>
        engine.Helper.dealt showsProgramInst self geo incoming
      | engine.Step.Coin f =>
        match f with
        | 0#uscalar =>
          engine.Helper.first_coin showsProgramInst self geo incoming
        | _ =>
          let i ← lift (UScalar.cast .Usize f)
          let i1 ← i - 1#usize
          engine.Helper.fold_coin showsProgramInst self geo incoming i1
      | engine.Step.Folded f =>
        let i ← lift (UScalar.cast .Usize f)
        engine.Helper.folded showsProgramInst self geo incoming i
      | engine.Step.FoldEcho f =>
        let i ← lift (UScalar.cast .Usize f)
        engine.Helper.fold_echo showsProgramInst self incoming i
      | engine.Step.Sealed =>
        engine.Helper.sealed showsProgramInst self incoming
      | engine.Step.Final =>
        engine.Helper.last_opening showsProgramInst self geo incoming
      | engine.Step.Last =>
        engine.Helper.last_echo showsProgramInst self incoming
      | engine.Step.Passed => ok (core.result.Result.Err wire.Abort.Step, self)
      | engine.Step.Failed => ok (core.result.Result.Err wire.Abort.Step, self)
  else
    match self.step with
    | engine.Step.Start => engine.Helper.start showsProgramInst self incoming
    | engine.Step.Deal => engine.Helper.deal showsProgramInst self geo incoming
    | engine.Step.First =>
      engine.Helper.first showsProgramInst self geo incoming
    | engine.Step.Run => engine.Helper.run showsProgramInst self geo incoming
    | engine.Step.Echo => engine.Helper.echo showsProgramInst self geo incoming
    | engine.Step.Dealt =>
      engine.Helper.dealt showsProgramInst self geo incoming
    | engine.Step.Coin f =>
      match f with
      | 0#uscalar =>
        engine.Helper.first_coin showsProgramInst self geo incoming
      | _ =>
        let i ← lift (UScalar.cast .Usize f)
        let i1 ← i - 1#usize
        engine.Helper.fold_coin showsProgramInst self geo incoming i1
    | engine.Step.Folded f =>
      let i ← lift (UScalar.cast .Usize f)
      engine.Helper.folded showsProgramInst self geo incoming i
    | engine.Step.FoldEcho f =>
      let i ← lift (UScalar.cast .Usize f)
      engine.Helper.fold_echo showsProgramInst self incoming i
    | engine.Step.Sealed => engine.Helper.sealed showsProgramInst self incoming
    | engine.Step.Final =>
      engine.Helper.last_opening showsProgramInst self geo incoming
    | engine.Step.Last =>
      engine.Helper.last_echo showsProgramInst self incoming
    | engine.Step.Passed => ok (core.result.Result.Err wire.Abort.Step, self)
    | engine.Step.Failed => ok (core.result.Result.Err wire.Abort.Step, self)

/-- [gyre_helped::engine::{gyre_helped::engine::Helper<P>}::round]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.Helper.round
  {P : Type} (showsProgramInst : shows.Program P) (self : engine.Helper P)
  (geo : pack.Geometry) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    (engine.Helper P))
  := do
  let b ←
    engine.Step.Insts.CoreCmpPartialEqStep.eq self.step engine.Step.Passed
  if b
  then ok (core.result.Result.Err wire.Abort.Step, self)
  else
    let (result, self1) ←
      engine.Helper.dispatch showsProgramInst self geo incoming
    let b1 ← core.result.Result.is_err result
    let self2 ←
      if b1
      then ok { self1 with step := engine.Step.Failed }
      else ok self1
    let b2 ←
      engine.Step.Insts.CoreCmpPartialEqStep.eq self2.step engine.Step.Passed
    if b2
    then
      let self3 ← engine.Helper.forget showsProgramInst self2
      ok (result, self3)
    else
      let b3 ←
        engine.Step.Insts.CoreCmpPartialEqStep.eq self2.step engine.Step.Failed
      if b3
      then
        let self3 ← engine.Helper.forget showsProgramInst self2
        ok (result, self3)
      else ok (result, self2)

/-- [gyre_helped::engine::all_len]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.all_len
  (all : Slice (alloc.vec.Vec Std.U32)) : Result Std.Usize := do
  let b ← core.slice.Slice.is_empty all
  if b
  then ok 0#usize
  else let v ← Slice.index_usize all 0#usize
       ok (alloc.vec.Vec.len v)

/-- [gyre_helped::engine::same_lists]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.same_lists_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (limit : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, ok1))
  | some i =>
    let v ← Slice.index_usize replies i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := 1#usize }
    let r ← wire.Reader.new s
    let (r1, r2) ← wire.Reader.list r limit
    match r1 with
    | core.result.Result.Ok v1 =>
      let r3 ← wire.Reader.end r2
      let b ← core.result.Result.is_err r3
      let (ok2, iter2) ←
        if b
        then ok (false, iter1)
        else
          if i > 0#usize
          then
            do
            let i1 := alloc.vec.Vec.len v1
            let s1 := alloc.vec.Vec.deref all
            let i2 ← engine.all_len s1
            let b1 ← if i1 != i2
                     then ok false
                     else ok ok1
            ok (b1, iter1)
          else ok (ok1, iter1)
      let all1 ← alloc.vec.Vec.push all v1
      ok (cont (iter2, all1, ok2))
    | core.result.Result.Err _ => ok (cont (iter1, all, false))

/-- [gyre_helped::engine::same_lists]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.same_lists_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (limit : Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (ok1 : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × Bool)
  := do
  loop
    (fun (iter1, all1, ok2) => engine.same_lists_loop.body replies limit iter1
      all1 ok2)
    (iter, all, ok1)

/-- [gyre_helped::engine::same_lists]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.same_lists
  (replies : Slice (alloc.vec.Vec Std.U8)) (limit : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
    wire.Abort)
  := do
  let i := Slice.len replies
  let all := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) i
  let i1 := Slice.len replies
  let (all1, ok1) ←
    engine.same_lists_loop { start := 0#usize, «end» := i1 } replies limit all
      true
  if ok1
  then ok (core.result.Result.Ok all1)
  else ok (core.result.Result.Err wire.Abort.Malformed)

/-- [gyre_helped::engine::relay_open]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.relay_open_loop.body
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (w : wire.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Writer)
    wire.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) all i
    let s := alloc.vec.Vec.deref v
    let w1 ← wire.Writer.values w s
    ok (cont (iter1, w1))

/-- [gyre_helped::engine::relay_open]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.relay_open_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (w : wire.Writer) :
  Result wire.Writer
  := do
  loop
    (fun (iter1, w1) => engine.relay_open_loop.body all iter1 w1)
    (iter, w)

/-- [gyre_helped::engine::relay_open]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.relay_open
  (m : Std.Usize) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result engine.Relay wire.Abort)
  := do
  let i ← 1#usize <<< 20#i32
  let r ← engine.same_lists replies i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let w ← wire.Writer.new
    let w1 ← wire.Writer.number w m
    let w2 ← engine.relay_open_loop { start := 0#usize, «end» := m } val w1
    let v ← wire.Writer.finish w2
    ok (core.result.Result.Ok (engine.Relay.All v))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      engine.Relay (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::engine::relay_show]: loop body 1:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.relay_show_loop0_loop0.body
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (column : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done column)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) all i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v t
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        column i
    let column1 := index_mut_back i1
    ok (cont (iter1, column1))

/-- [gyre_helped::engine::relay_show]: loop 1:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.relay_show_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (column : alloc.vec.Vec Std.U32) (t : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, column1) => engine.relay_show_loop0_loop0.body all t iter1
      column1)
    (iter, column)

/-- [gyre_helped::engine::relay_show]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.relay_show_loop0.body
  (geo : pack.Geometry) (m : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (lanes : alloc.vec.Vec Std.U32)
  (column : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some t =>
    let column1 ←
      engine.relay_show_loop0_loop0 { start := 0#usize, «end» := geo.m } all
        column t
    let s := alloc.vec.Vec.deref column1
    let v7 ←
      pack.Geometry.lanes
        {
          m,
          h := i,
          k := i1,
          d := i2,
          to_lanes := v,
          to_points := v1,
          seeded := v2,
          fill := v3,
          solved := v4,
          cover := v5,
          extract := v6
        } s
    let s1 := alloc.vec.Vec.deref v7
    let lanes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 lanes s1
    ok (cont (iter1, lanes1, column1))

/-- [gyre_helped::engine::relay_show]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.relay_show_loop0
  (geo : pack.Geometry) (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (lanes : alloc.vec.Vec Std.U32)
  (column : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, lanes1, column1) => engine.relay_show_loop0.body geo m i i1 i2
      v v1 v2 v3 v4 v5 v6 all iter1 lanes1 column1)
    (iter, lanes, column)

/-- [gyre_helped::engine::relay_show]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.relay_show
  (geo : pack.Geometry) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result engine.Relay wire.Abort)
  := do
  let i ← 1#usize <<< 26#i32
  let r ← engine.same_lists replies i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) val 0#usize
    let n := alloc.vec.Vec.len v
    let i1 ← n * geo.k
    let lanes := alloc.vec.Vec.with_capacity Std.U32 i1
    let column ← alloc.vec.from_elem core.clone.CloneU32 0#u32 geo.m
    let lanes1 ←
      engine.relay_show_loop0 geo { start := 0#usize, «end» := n } geo.m 
        geo.h geo.k geo.d geo.to_lanes geo.to_points geo.seeded geo.fill
        geo.solved geo.cover geo.extract val lanes column
    let w ← wire.Writer.new
    let s := alloc.vec.Vec.deref lanes1
    let w1 ← wire.Writer.values w s
    let v1 ← wire.Writer.finish w1
    ok (core.result.Result.Ok (engine.Relay.All v1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      engine.Relay (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::engine::routed]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.routed_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (row : alloc.vec.Vec ((alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize)))
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize))) × Bool)
    ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec ((alloc.vec.Vec Std.U32) ×
    (Array Std.U8 32#usize))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.bytes, r.at, row, ok1))
  | some _ =>
    let i ← 1#usize <<< 26#i32
    let (r1, r2) ← wire.Reader.list r i
    let (r3, r4) ← wire.Reader.short r2
    match r1 with
    | core.result.Result.Ok v =>
      match r3 with
      | core.result.Result.Ok d =>
        let row1 ← alloc.vec.Vec.push row (v, d)
        ok (cont (iter1, r4, row1, ok1))
      | core.result.Result.Err _ => ok (cont (iter1, r4, row, false))
    | core.result.Result.Err _ => ok (cont (iter1, r4, row, false))

/-- [gyre_helped::engine::routed]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.routed_loop
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (row : alloc.vec.Vec ((alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize)))
  (ok1 : Bool) :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec ((alloc.vec.Vec Std.U32)
    × (Array Std.U8 32#usize))) × Bool)
  := do
  loop
    (fun (iter1, r1, row1, ok2) => engine.routed_loop.body iter1 r1 row1 ok2)
    (iter, r, row, ok1)

/-- [gyre_helped::engine::routed]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.routed
  (bytes : Slice Std.U8) (m : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × (Array
    Std.U8 32#usize))) wire.Abort)
  := do
  let r ← wire.Reader.new bytes
  let (r1, r2) ← wire.Reader.number r m
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val != m
    then ok (core.result.Result.Err wire.Abort.Malformed)
    else
      let row :=
        alloc.vec.Vec.with_capacity ((alloc.vec.Vec Std.U32) × (Array Std.U8
          32#usize)) m
      let (s, i, row1, ok1) ←
        engine.routed_loop { start := 0#usize, «end» := m } r2 row true
      if ok1
      then
        let r3 ← wire.Reader.end { bytes := s, «at» := i }
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok row1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize)))
            (core.convert.FromSame wire.Abort) residual
      else ok (core.result.Result.Err wire.Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize)))
      (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::engine::relay_route]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.relay_route_loop0.body
  (m : Std.Usize) (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × (Array
  Std.U8 32#usize)))) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize)))) ×
    Bool) ((alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × (Array
    Std.U8 32#usize)))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (parts, ok1))
  | some i =>
    let v ← Slice.index_usize replies i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := 1#usize }
    let r ← engine.routed s m
    match r with
    | core.result.Result.Ok row =>
      let parts1 ← alloc.vec.Vec.push parts row
      ok (cont (iter1, parts1, ok1))
    | core.result.Result.Err _ => ok (cont (iter1, parts, false))

/-- [gyre_helped::engine::relay_route]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.relay_route_loop0
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (parts : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × (Array
  Std.U8 32#usize)))) (ok1 : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × (Array
    Std.U8 32#usize)))) × Bool)
  := do
  loop
    (fun (iter1, parts1, ok2) => engine.relay_route_loop0.body m replies iter1
      parts1 ok2)
    (iter, parts, ok1)

/-- [gyre_helped::engine::relay_route]: loop body 2:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.relay_route_loop1_loop0.body
  (parts : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × (Array
  Std.U8 32#usize)))) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : wire.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Writer)
    wire.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        ((alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize)))) parts i
    let (v1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize))) v j
    let s := alloc.vec.Vec.deref v1
    let w1 ← wire.Writer.values w s
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        ((alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize)))) parts i
    let (_, a) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize))) v2 j
    let s1 ← lift (Array.to_slice a)
    let w2 ← wire.Writer.bytes w1 s1
    ok (cont (iter1, w2))

/-- [gyre_helped::engine::relay_route]: loop 2:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.relay_route_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × (Array
  Std.U8 32#usize)))) (j : Std.Usize) (w : wire.Writer) :
  Result wire.Writer
  := do
  loop
    (fun (iter1, w1) => engine.relay_route_loop1_loop0.body parts j iter1 w1)
    (iter, w)

/-- [gyre_helped::engine::relay_route]: loop body 1:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.relay_route_loop1.body
  (m : Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × (Array
  Std.U8 32#usize)))) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let w ← wire.Writer.new
    let w1 ←
      engine.relay_route_loop1_loop0 { start := 0#usize, «end» := m } parts j w
    let v ← wire.Writer.finish w1
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [gyre_helped::engine::relay_route]: loop 1:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.relay_route_loop1
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × (Array
  Std.U8 32#usize)))) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => engine.relay_route_loop1.body m parts iter1 out1)
    (iter, out)

/-- [gyre_helped::engine::relay_route]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.relay_route
  (m : Std.Usize) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result engine.Relay wire.Abort)
  := do
  let parts :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec ((alloc.vec.Vec Std.U32) ×
      (Array Std.U8 32#usize))) m
  let (parts1, ok1) ←
    engine.relay_route_loop0 { start := 0#usize, «end» := m } m replies parts
      true
  if ok1
  then
    let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) m
    let out1 ←
      engine.relay_route_loop1 { start := 0#usize, «end» := m } m parts1 out
    ok (core.result.Result.Ok (engine.Relay.Each out1))
  else ok (core.result.Result.Err wire.Abort.Malformed)

/-- [gyre_helped::engine::relay_nonces]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.relay_nonces_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Bool) ((alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, ok1))
  | some i =>
    let v ← Slice.index_usize replies i
    let i1 := alloc.vec.Vec.len v
    if i1 = 65#usize
    then
      let v1 ← Slice.index_usize replies i
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) v1 { start := 1#usize }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1, ok1))
    else ok (cont (iter1, out, false))

/-- [gyre_helped::engine::relay_nonces]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.relay_nonces_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8)
  (ok1 : Bool) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, out1, ok2) => engine.relay_nonces_loop.body replies iter1 out1
      ok2)
    (iter, out, ok1)

/-- [gyre_helped::engine::relay_nonces]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.relay_nonces
  (m : Std.Usize) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result engine.Relay wire.Abort)
  := do
  let i ← 64#usize * m
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let (out1, ok1) ←
    engine.relay_nonces_loop { start := 0#usize, «end» := m } replies out true
  if ok1
  then ok (core.result.Result.Ok (engine.Relay.All out1))
  else ok (core.result.Result.Err wire.Abort.Malformed)

/-- [gyre_helped::engine::relay]: loop body 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.engine.relay_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (tag : engine.Tag)
  (iter : core.ops.range.Range Std.Usize) (same : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done same)
  | some i =>
    let v ← Slice.index_usize replies i
    let s := alloc.vec.Vec.deref v
    let r ← engine.tag_of s
    let agrees : Bool ←
      match r with
      | core.result.Result.Ok t =>
        engine.Tag.Insts.CoreCmpPartialEqTag.eq t tag
      | core.result.Result.Err _ => ok false
    if agrees
    then ok (cont (iter1, same))
    else ok (cont (iter1, false))

/-- [gyre_helped::engine::relay]: loop 0:
    Source: 'gyre-helped/src/engine.rs' -/
@[rust_loop]
def _root_.gyre_helped.engine.relay_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (tag : engine.Tag) (same : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, same1) => engine.relay_loop.body replies tag iter1 same1)
    (iter, same)

/-- [gyre_helped::engine::relay]:
    Source: 'gyre-helped/src/engine.rs' -/
def _root_.gyre_helped.engine.relay
  (geo : pack.Geometry) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result engine.Relay wire.Abort)
  := do
  let i := Slice.len replies
  if i != geo.m
  then ok (core.result.Result.Err wire.Abort.Malformed)
  else
    let v ← Slice.index_usize replies 0#usize
    let s := alloc.vec.Vec.deref v
    let r ← engine.tag_of s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let same ←
        engine.relay_loop { start := 0#usize, «end» := geo.m } replies val true
      if same
      then
        match val with
        | engine.Tag.Nonce => engine.relay_nonces geo.m replies
        | engine.Tag.Route => engine.relay_route geo.m replies
        | engine.Tag.Show => engine.relay_show geo replies
        | engine.Tag.Open => engine.relay_open geo.m replies
      else ok (core.result.Result.Err wire.Abort.Malformed)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        engine.Relay (core.convert.FromSame wire.Abort) residual

end gyre_helped
