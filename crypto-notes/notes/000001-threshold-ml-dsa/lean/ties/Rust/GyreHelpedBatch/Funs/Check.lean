-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
import Rust.GyreHelpedBatch.Funs.AllocSrcVecMod
import Rust.GyreHelpedBatch.Funs.Extension
import Rust.GyreHelpedBatch.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::check::CHUNKS]
    Source: 'gyre-helped/src/check.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.check.CHUNKS : Std.Usize := 16#usize

/-- [gyre_helped::check::{impl core::default::Default for gyre_helped::check::Log}::default]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.Log.Insts.CoreDefaultDefault.default : Result check.Log := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  let v2 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.Usize
  let v3 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  let v4 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  ok { xs := v, ys := v1, starts := v2, lin := v3, res := v4 }

/-- Trait implementation: [gyre_helped::check::{impl core::default::Default for gyre_helped::check::Log}]
    Source: 'gyre-helped/src/check.rs' -/
@[reducible]
def _root_.gyre_helped.check.Log.Insts.CoreDefaultDefault : core.default.Default check.Log := {
  default := check.Log.Insts.CoreDefaultDefault.default
}

/-- [gyre_helped::check::{impl core::ops::drop::Drop for gyre_helped::check::Log}::drop]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.Log.Insts.CoreOpsDropDrop.drop
  (self : check.Log) : Result check.Log := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.xs
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.ys
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.lin
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.res
  ok { self with xs := v, ys := v1, lin := v2, res := v3 }

/-- Trait implementation: [gyre_helped::check::{impl core::ops::drop::Drop for gyre_helped::check::Log}]
    Source: 'gyre-helped/src/check.rs' -/
@[reducible]
def _root_.gyre_helped.check.Log.Insts.CoreOpsDropDrop : core.ops.drop.Drop check.Log := {
  drop := check.Log.Insts.CoreOpsDropDrop.drop
}

/-- [gyre_helped::check::{gyre_helped::check::Log}::pairs]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.Log.pairs (self : check.Log) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.xs)

/-- [gyre_helped::check::{gyre_helped::check::Log}::shows]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.Log.shows (self : check.Log) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.lin)

/-- [gyre_helped::check::{gyre_helped::check::Log}::widen]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.Log.widen
  (self : check.Log) (shows1 : Std.Usize) (pairs : Std.Usize)
  (times : Std.Usize) :
  Result check.Log
  := do
  let had_shows ← check.Log.shows self
  let had_pairs ← check.Log.pairs self
  let i ← times * had_pairs
  let v ←
    shows.make_room core.marker.CopyU32 (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.xs pairs i
  let i1 ← times * had_pairs
  let v1 ←
    shows.make_room core.marker.CopyU32 (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.ys pairs i1
  let i2 ← times * had_shows
  let v2 ←
    shows.make_room core.marker.CopyU32 (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.lin shows1 i2
  let i3 ← times * had_shows
  let v3 ←
    shows.make_room core.marker.CopyU32 (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.res shows1 i3
  ok { self with xs := v, ys := v1, lin := v2, res := v3 }

/-- [gyre_helped::check::{gyre_helped::check::Log}::reserve]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.Log.reserve_loop.body
  (shows1 : Slice shows.Show) (iter : core.ops.range.Range Std.Usize)
  (pairs : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some t =>
    let s ← Slice.index_usize shows1 t
    let i := alloc.vec.Vec.len s.pairs
    let pairs1 ← pairs + i
    ok (cont (iter1, pairs1))

/-- [gyre_helped::check::{gyre_helped::check::Log}::reserve]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.Log.reserve_loop
  (iter : core.ops.range.Range Std.Usize) (shows1 : Slice shows.Show)
  (pairs : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, pairs1) => check.Log.reserve_loop.body shows1 iter1 pairs1)
    (iter, pairs)

/-- [gyre_helped::check::{gyre_helped::check::Log}::reserve]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.Log.reserve
  (self : check.Log) (shows1 : Slice shows.Show) : Result check.Log := do
  let i := Slice.len shows1
  let pairs ←
    check.Log.reserve_loop { start := 0#usize, «end» := i } shows1 0#usize
  let i1 := Slice.len shows1
  check.Log.widen self i1 pairs 1#usize

/-- [gyre_helped::check::{gyre_helped::check::Log}::record]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.Log.record_loop.body
  (v : alloc.vec.Vec (Std.U32 × Std.U32))
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2))
  | some i =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) v i
    let v3 ← alloc.vec.Vec.push v1 i1
    let (_, i2) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) v i
    let v4 ← alloc.vec.Vec.push v2 i2
    ok (cont (iter1, v3, v4))

/-- [gyre_helped::check::{gyre_helped::check::Log}::record]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.Log.record_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Std.U32 × Std.U32)) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, v3, v4) => check.Log.record_loop.body v2 iter1 v3 v4)
    (iter, v, v1)

/-- [gyre_helped::check::{gyre_helped::check::Log}::record]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.Log.record
  (self : check.Log) («show» : shows.Show) (res : Std.U32) :
  Result check.Log
  := do
  let i := alloc.vec.Vec.len «show».pairs
  let self1 ← check.Log.widen self 1#usize i 2#usize
  let i1 := alloc.vec.Vec.len self1.xs
  let v ← alloc.vec.Vec.push self1.starts i1
  let i2 := alloc.vec.Vec.len «show».pairs
  let (v1, v2) ←
    check.Log.record_loop { start := 0#usize, «end» := i2 } self1.xs 
      self1.ys «show».pairs
  let v3 ← alloc.vec.Vec.push self1.lin «show».lin
  let v4 ← alloc.vec.Vec.push self1.res res
  ok { xs := v1, ys := v2, starts := v, lin := v3, res := v4 }

/-- [gyre_helped::check::schedule]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.schedule_loop.body
  (out : alloc.vec.Vec Std.Usize) (len : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.Usize) × Std.Usize) ((alloc.vec.Vec
    Std.Usize) × Std.Usize))
  := do
  if len > check.CHUNKS
  then
    let out1 ← alloc.vec.Vec.push out check.CHUNKS
    let len1 ← core.num.Usize.div_ceil len check.CHUNKS
    ok (cont (out1, len1))
  else ok (done (out, len))

/-- [gyre_helped::check::schedule]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.schedule_loop
  (out : alloc.vec.Vec Std.Usize) (len : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (out1, len1) => check.schedule_loop.body out1 len1)
    (out, len)

/-- [gyre_helped::check::schedule]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.schedule (pairs : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let len ← if pairs = 0#usize
            then ok 1#usize
            else ok pairs
  let (out, len1) ← check.schedule_loop (alloc.vec.Vec.new Std.Usize) len
  alloc.vec.Vec.push out len1

/-- [gyre_helped::check::{impl gyre_helped::check::Entry for u32}::wide]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.U32.Insts.Gyre_helpedCheckEntry.wide
  (self : Std.U32) : Result (extension.Ext 16#usize) := do
  extension.Ext.of 16#usize self

/-- [gyre_helped::check::{impl gyre_helped::check::Entry for u32}::times]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.U32.Insts.Gyre_helpedCheckEntry.times
  (self : Std.U32) (b : extension.Ext 16#usize) :
  Result (extension.Ext 16#usize)
  := do
  extension.Ext.scale b self

/-- [gyre_helped::check::{impl gyre_helped::check::Entry for u32}::scaled]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.U32.Insts.Gyre_helpedCheckEntry.scaled
  (self : Std.U32) (x : Std.U32) : Result Std.U32 := do
  mldsa.ring.mul self x

/-- [gyre_helped::check::{impl gyre_helped::check::Entry for u32}::plus]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.U32.Insts.Gyre_helpedCheckEntry.plus
  (self : Std.U32) (b : Std.U32) : Result Std.U32 := do
  mldsa.ring.add self b

/-- [gyre_helped::check::{impl gyre_helped::check::Entry for u32}::zero]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.U32.Insts.Gyre_helpedCheckEntry.zero : Result Std.U32 := do
  ok 0#u32

/-- Trait implementation: [gyre_helped::check::{impl gyre_helped::check::Entry for u32}]
    Source: 'gyre-helped/src/check.rs' -/
@[reducible]
def _root_.gyre_helped.U32.Insts.Gyre_helpedCheckEntry : check.Entry Std.U32 := {
  coremarkerCopyInst := core.marker.CopyU32
  zeroizeZeroizeInst := zeroize.Zeroize.Blanket
    U32.Insts.ZeroizeDefaultIsZeroes
  zero := U32.Insts.Gyre_helpedCheckEntry.zero
  plus := U32.Insts.Gyre_helpedCheckEntry.plus
  scaled := U32.Insts.Gyre_helpedCheckEntry.scaled
  times := U32.Insts.Gyre_helpedCheckEntry.times
  wide := U32.Insts.Gyre_helpedCheckEntry.wide
}

/-- [gyre_helped::check::{impl gyre_helped::check::Entry for gyre_helped::extension::Ext<16usize>}::wide]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.extension.Ext16.Insts.Gyre_helpedCheckEntry.wide
  (self : extension.Ext 16#usize) : Result (extension.Ext 16#usize) := do
  ok self

/-- [gyre_helped::check::{impl gyre_helped::check::Entry for gyre_helped::extension::Ext<16usize>}::times]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.extension.Ext16.Insts.Gyre_helpedCheckEntry.times
  (self : extension.Ext 16#usize) (b : extension.Ext 16#usize) :
  Result (extension.Ext 16#usize)
  := do
  extension.Ext.times self b

/-- [gyre_helped::check::{impl gyre_helped::check::Entry for gyre_helped::extension::Ext<16usize>}::scaled]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.extension.Ext16.Insts.Gyre_helpedCheckEntry.scaled
  (self : extension.Ext 16#usize) (x : Std.U32) :
  Result (extension.Ext 16#usize)
  := do
  extension.Ext.scale self x

/-- [gyre_helped::check::{impl gyre_helped::check::Entry for gyre_helped::extension::Ext<16usize>}::plus]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.extension.Ext16.Insts.Gyre_helpedCheckEntry.plus
  (self : extension.Ext 16#usize) (b : extension.Ext 16#usize) :
  Result (extension.Ext 16#usize)
  := do
  extension.Ext.plus self b

/-- [gyre_helped::check::{impl gyre_helped::check::Entry for gyre_helped::extension::Ext<16usize>}::zero]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.extension.Ext16.Insts.Gyre_helpedCheckEntry.zero
  : Result (extension.Ext 16#usize) := do
  ok (extension.Ext.ZERO 16#usize)

/-- Trait implementation: [gyre_helped::check::{impl gyre_helped::check::Entry for gyre_helped::extension::Ext<16usize>}]
    Source: 'gyre-helped/src/check.rs' -/
@[reducible]
def _root_.gyre_helped.extension.Ext16.Insts.Gyre_helpedCheckEntry : check.Entry (extension.Ext
  16#usize) := {
  coremarkerCopyInst := extension.Ext.Insts.CoreMarkerCopy 16#usize
  zeroizeZeroizeInst := zeroize.Zeroize.Blanket
    (extension.Ext.Insts.ZeroizeDefaultIsZeroes 16#usize)
  zero := extension.Ext16.Insts.Gyre_helpedCheckEntry.zero
  plus := extension.Ext16.Insts.Gyre_helpedCheckEntry.plus
  scaled := extension.Ext16.Insts.Gyre_helpedCheckEntry.scaled
  times := extension.Ext16.Insts.Gyre_helpedCheckEntry.times
  wide := extension.Ext16.Insts.Gyre_helpedCheckEntry.wide
}

/-- [gyre_helped::check::{gyre_helped::check::Fold}::new]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.Fold.new_loop0.body
  (iter : core.ops.range.Range Std.Usize) (base : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done base)
  | some c =>
    let i ← lift (UScalar.cast .U32 c)
    let base1 ← alloc.vec.Vec.push base i
    ok (cont (iter1, base1))

/-- [gyre_helped::check::{gyre_helped::check::Fold}::new]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.Fold.new_loop0
  (iter : core.ops.range.Range Std.Usize) (base : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, base1) => check.Fold.new_loop0.body iter1 base1)
    (iter, base)

/-- [gyre_helped::check::{gyre_helped::check::Fold}::new]: loop body 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.Fold.new_loop1.body
  (iter : core.ops.range.Range Std.Usize) (extra : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done extra)
  | some c =>
    let i ← lift (UScalar.cast .U32 c)
    let extra1 ← alloc.vec.Vec.push extra i
    ok (cont (iter1, extra1))

/-- [gyre_helped::check::{gyre_helped::check::Fold}::new]: loop 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.Fold.new_loop1
  (iter : core.ops.range.Range Std.Usize) (extra : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, extra1) => check.Fold.new_loop1.body iter1 extra1)
    (iter, extra)

/-- [gyre_helped::check::{gyre_helped::check::Fold}::new]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.Fold.new
  (chunks : Std.Usize) (len : Std.Usize) (masked : Bool) :
  Result check.Fold
  := do
  let n ← if masked
          then ok 1#usize
          else core.num.Usize.div_ceil len chunks
  let first ← if masked
              then ok 0#usize
              else ok 1#usize
  let i ← chunks + 1#usize
  let base ←
    check.Fold.new_loop0 { start := first, «end» := i } (alloc.vec.Vec.new
      Std.U32)
  let last ←
    if masked
    then 2#usize * chunks
    else do
         let i1 ← 2#usize * chunks
         i1 - 1#usize
  let i1 ← chunks + 1#usize
  let i2 ← last + 1#usize
  let extra ←
    check.Fold.new_loop1 { start := i1, «end» := i2 } (alloc.vec.Vec.new
      Std.U32)
  let s := alloc.vec.Vec.deref base
  let s1 := alloc.vec.Vec.deref extra
  let ext1 ← pack.weights s s1
  ok { chunks, n, masked, base, extra, ext := ext1 }

/-- [gyre_helped::check::{gyre_helped::check::Fold}::shown]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.Fold.shown_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v b
    let i2 ← lift (UScalar.cast .U32 i)
    if i1 != i2
    then
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v b
      let out1 ← alloc.vec.Vec.push out i3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [gyre_helped::check::{gyre_helped::check::Fold}::shown]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.Fold.shown_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => check.Fold.shown_loop0.body i v iter1 out1)
    (iter, out)

/-- [gyre_helped::check::{gyre_helped::check::Fold}::shown]: loop body 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.Fold.shown_loop1.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v e
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [gyre_helped::check::{gyre_helped::check::Fold}::shown]: loop 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.Fold.shown_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => check.Fold.shown_loop1.body v iter1 out1)
    (iter, out)

/-- [gyre_helped::check::{gyre_helped::check::Fold}::shown]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.Fold.shown (self : check.Fold) : Result (alloc.vec.Vec Std.U32) := do
  let i := alloc.vec.Vec.len self.base
  let out ←
    check.Fold.shown_loop0 { start := 0#usize, «end» := i } self.chunks
      self.base (alloc.vec.Vec.new Std.U32)
  let i1 := alloc.vec.Vec.len self.extra
  check.Fold.shown_loop1 { start := 0#usize, «end» := i1 } self.extra out

/-- [gyre_helped::check::{gyre_helped::check::Fold}::nodes]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.Fold.nodes (self : check.Fold) : Result (alloc.vec.Vec Std.U32) := do
  let out ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.base
  let s := alloc.vec.Vec.deref self.extra
  alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s

/-- [gyre_helped::check::entry]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.entry
  {T : Type} (EntryInst : check.Entry T) (v : Slice T) (fold : check.Fold)
  (c : Std.Usize) (p : Std.Usize) :
  Result T
  := do
  let i ← p * fold.chunks
  let i1 ← i + c
  let i2 ← i1 - 1#usize
  let i3 := Slice.len v
  if i2 < i3
  then Slice.index_usize v i2
  else EntryInst.zero

/-- [gyre_helped::check::{impl core::ops::drop::Drop for gyre_helped::check::Column<T>}::drop]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.Column.Insts.CoreOpsDropDrop.drop
  {T : Type} (EntryInst : check.Entry T) (self : check.Column T) :
  Result (check.Column T)
  := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize EntryInst.zeroizeZeroizeInst
      self
  ok v

/-- Trait implementation: [gyre_helped::check::{impl core::ops::drop::Drop for gyre_helped::check::Column<T>}]
    Source: 'gyre-helped/src/check.rs' -/
@[reducible]
def _root_.gyre_helped.check.Column.Insts.CoreOpsDropDrop {T : Type} (EntryInst : check.Entry T) :
  core.ops.drop.Drop (check.Column T) := {
  drop := check.Column.Insts.CoreOpsDropDrop.drop EntryInst
}

/-- [gyre_helped::check::{gyre_helped::check::Column<T>}::new]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.Column.new
  {T : Type} (EntryInst : check.Entry T) (fold : check.Fold) :
  Result (check.Column T)
  := do
  let t ← EntryInst.zero
  let i := alloc.vec.Vec.len fold.base
  let i1 := alloc.vec.Vec.len fold.extra
  let i2 ← i + i1
  let v ← alloc.vec.from_elem EntryInst.coremarkerCopyInst.cloneInst t i2
  ok v

/-- [gyre_helped::check::put_mask]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.put_mask
  {T : Type} (column : alloc.vec.Vec T) (masked : Bool) (mask : T) :
  Result (alloc.vec.Vec T)
  := do
  if masked
  then
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) column
        0#usize
    ok (index_mut_back mask)
  else ok column

/-- [gyre_helped::check::{gyre_helped::check::Column<T>}::read]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.Column.read_loop.body
  {T : Type} (EntryInst : check.Entry T) (v : Slice T) (i : Std.Usize)
  (i1 : Std.Usize) (b : Bool) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (p : Std.Usize) (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v4 : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v4)
  | some c =>
    let t ←
      check.entry EntryInst v
        { chunks := i, n := i1, masked := b, base := v1, extra := v2, ext := v3
        } c p
    let i2 ← first + c
    let i3 ← i2 - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v4 i3
    let v5 := index_mut_back t
    ok (cont (iter1, v5))

/-- [gyre_helped::check::{gyre_helped::check::Column<T>}::read]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.Column.read_loop
  {T : Type} (EntryInst : check.Entry T)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec T) (v1 : Slice T)
  (i : Std.Usize) (i1 : Std.Usize) (b : Bool) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (p : Std.Usize) (first : Std.Usize) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, v5) => check.Column.read_loop.body EntryInst v1 i i1 b v2 v3
      v4 p first iter1 v5)
    (iter, v)

/-- [gyre_helped::check::{gyre_helped::check::Column<T>}::read]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.Column.read
  {T : Type} (EntryInst : check.Entry T) (self : check.Column T) (v : Slice T)
  (fold : check.Fold) (p : Std.Usize) (mask : T) :
  Result (check.Column T)
  := do
  let first ← lift (UScalar.cast_fromBool .Usize fold.masked)
  let v1 ← check.put_mask self fold.masked mask
  let i ← fold.chunks + 1#usize
  let v2 ←
    check.Column.read_loop EntryInst { start := 1#usize, «end» := i } v1 v
      fold.chunks fold.n fold.masked fold.base fold.extra fold.ext p first
  ok v2

/-- [gyre_helped::check::{gyre_helped::check::Column<T>}::extend]: loop body 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.Column.extend_loop0_loop0.body
  {T : Type} (EntryInst : check.Entry T)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : check.Column T) (sum : T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.Column T) × T)
    ((check.Column T) × T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum))
  | some b =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) self b
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v e
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 b
    let t1 ← EntryInst.scaled t i
    let sum1 ← EntryInst.plus sum t1
    ok (cont (iter1, self, sum1))

/-- [gyre_helped::check::{gyre_helped::check::Column<T>}::extend]: loop 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.Column.extend_loop0_loop0
  {T : Type} (EntryInst : check.Entry T)
  (iter : core.ops.range.Range Std.Usize) (self : check.Column T)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (e : Std.Usize) (sum : T) :
  Result ((check.Column T) × T)
  := do
  loop
    (fun (iter1, self1, sum1) => check.Column.extend_loop0_loop0.body EntryInst
      v e iter1 self1 sum1)
    (iter, self, sum)

/-- [gyre_helped::check::{gyre_helped::check::Column<T>}::extend]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.Column.extend_loop0.body
  {T : Type} (EntryInst : check.Entry T)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (base : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : check.Column T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.Column T))
    (check.Column T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some e =>
    let sum ← EntryInst.zero
    let (self1, sum1) ←
      check.Column.extend_loop0_loop0 EntryInst
        { start := 0#usize, «end» := base } self v e sum
    let i ← base + e
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) self1 i
    let v1 := index_mut_back sum1
    ok (cont (iter1, v1))

/-- [gyre_helped::check::{gyre_helped::check::Column<T>}::extend]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.Column.extend_loop0
  {T : Type} (EntryInst : check.Entry T)
  (iter : core.ops.range.Range Std.Usize) (self : check.Column T)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (base : Std.Usize) :
  Result (check.Column T)
  := do
  loop
    (fun (iter1, self1) => check.Column.extend_loop0.body EntryInst v base
      iter1 self1)
    (iter, self)

/-- [gyre_helped::check::{gyre_helped::check::Column<T>}::extend]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.Column.extend
  {T : Type} (EntryInst : check.Entry T) (self : check.Column T)
  (fold : check.Fold) :
  Result (check.Column T)
  := do
  let base := alloc.vec.Vec.len fold.base
  let i := alloc.vec.Vec.len fold.extra
  check.Column.extend_loop0 EntryInst { start := 0#usize, «end» := i } self
    fold.ext base

/-- [gyre_helped::check::at_shown]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.at_shown_loop.body
  (fold : check.Fold) (nodes : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (sums : check.Column (extension.Ext 16#usize))
  (out : alloc.vec.Vec (extension.Ext 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.Column
    (extension.Ext 16#usize)) × (alloc.vec.Vec (extension.Ext 16#usize)))
    (alloc.vec.Vec (extension.Ext 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) nodes
        i
    let i2 ← lift (UScalar.cast .U32 fold.chunks)
    if i1 != i2
    then
      let e ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (extension.Ext 16#usize)) sums i
      let out1 ← alloc.vec.Vec.push out e
      ok (cont (iter1, sums, out1))
    else ok (cont (iter1, sums, out))

/-- [gyre_helped::check::at_shown]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.at_shown_loop
  (iter : core.ops.range.Range Std.Usize) (fold : check.Fold)
  (sums : check.Column (extension.Ext 16#usize))
  (nodes : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec (extension.Ext 16#usize)) :
  Result (alloc.vec.Vec (extension.Ext 16#usize))
  := do
  loop
    (fun (iter1, sums1, out1) => check.at_shown_loop.body fold nodes iter1
      sums1 out1)
    (iter, sums, out)

/-- [gyre_helped::check::at_shown]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.at_shown
  (fold : check.Fold) (sums : check.Column (extension.Ext 16#usize)) :
  Result (alloc.vec.Vec (extension.Ext 16#usize))
  := do
  let nodes ← check.Fold.nodes fold
  let i := alloc.vec.Vec.len nodes
  let i1 ← i - 1#usize
  let out := alloc.vec.Vec.with_capacity (extension.Ext 16#usize) i1
  let i2 := alloc.vec.Vec.len nodes
  check.at_shown_loop { start := 0#usize, «end» := i2 } fold sums nodes out

/-- [gyre_helped::check::products]: loop body 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.products_loop0_loop0.body
  {A : Type} {B : Type} (EntryInst : check.Entry A) (EntryInst1 : check.Entry
  B) (i : Std.Usize) (nodes : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (sums : check.Column (extension.Ext 16#usize)) (cu : check.Column A)
  (cv : check.Column B) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.Column
    (extension.Ext 16#usize)) × (check.Column A) × (check.Column B))
    ((check.Column (extension.Ext 16#usize)) × (check.Column A) × (check.Column
    B)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, cu, cv))
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) nodes
        i1
    let i3 ← lift (UScalar.cast .U32 i)
    if i2 != i3
    then
      let e ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (extension.Ext 16#usize)) sums i1
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice B) cv i1
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice A) cu i1
      let e1 ← EntryInst.wide t1
      let e2 ← EntryInst1.times t e1
      let e3 ← extension.Ext.plus e e2
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (extension.Ext 16#usize)) sums i1
      let v := index_mut_back e3
      ok (cont (iter1, v, cu, cv))
    else ok (cont (iter1, sums, cu, cv))

/-- [gyre_helped::check::products]: loop 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.products_loop0_loop0
  {A : Type} {B : Type} (EntryInst : check.Entry A) (EntryInst1 : check.Entry
  B) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (nodes : alloc.vec.Vec Std.U32)
  (sums : check.Column (extension.Ext 16#usize)) (cu : check.Column A)
  (cv : check.Column B) :
  Result ((check.Column (extension.Ext 16#usize)) × (check.Column A) ×
    (check.Column B))
  := do
  loop
    (fun (iter1, sums1, cu1, cv1) => check.products_loop0_loop0.body EntryInst
      EntryInst1 i nodes iter1 sums1 cu1 cv1)
    (iter, sums, cu, cv)

/-- [gyre_helped::check::products]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.products_loop0.body
  {A : Type} {B : Type} (EntryInst : check.Entry A) (EntryInst1 : check.Entry
  B) (i : Std.Usize) (i1 : Std.Usize) (b : Bool) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (u : Slice A) (v3 : Slice B) (masks : (A × B))
  (nodes : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sums : check.Column (extension.Ext 16#usize)) (cu : check.Column A)
  (cv : check.Column B) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.Column
    (extension.Ext 16#usize)) × (check.Column A) × (check.Column B))
    (check.Column (extension.Ext 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some p =>
    let (t, t1) := masks
    let cu1 ←
      check.Column.read EntryInst cu u
        { chunks := i, n := i1, masked := b, base := v, extra := v1, ext := v2
        } p t
    let cv1 ←
      check.Column.read EntryInst1 cv v3
        { chunks := i, n := i1, masked := b, base := v, extra := v1, ext := v2
        } p t1
    let cu2 ←
      check.Column.extend EntryInst cu1
        { chunks := i, n := i1, masked := b, base := v, extra := v1, ext := v2
        }
    let cv2 ←
      check.Column.extend EntryInst1 cv1
        { chunks := i, n := i1, masked := b, base := v, extra := v1, ext := v2
        }
    let i2 := alloc.vec.Vec.len nodes
    let (sums1, cu3, cv3) ←
      check.products_loop0_loop0 EntryInst EntryInst1
        { start := 0#usize, «end» := i2 } i nodes sums cu2 cv2
    ok (cont (iter1, sums1, cu3, cv3))

/-- [gyre_helped::check::products]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.products_loop0
  {A : Type} {B : Type} (EntryInst : check.Entry A) (EntryInst1 : check.Entry
  B) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (b : Bool) (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (u : Slice A) (v3 : Slice B)
  (masks : (A × B)) (nodes : alloc.vec.Vec Std.U32)
  (sums : check.Column (extension.Ext 16#usize)) (cu : check.Column A)
  (cv : check.Column B) :
  Result (check.Column (extension.Ext 16#usize))
  := do
  loop
    (fun (iter1, sums1, cu1, cv1) => check.products_loop0.body EntryInst
      EntryInst1 i i1 b v v1 v2 u v3 masks nodes iter1 sums1 cu1 cv1)
    (iter, sums, cu, cv)

/-- [gyre_helped::check::products]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.products
  {A : Type} {B : Type} (EntryInst : check.Entry A) (EntryInst1 : check.Entry
  B) (fold : check.Fold) (u : Slice A) (v : Slice B) (masks : (A × B)) :
  Result (alloc.vec.Vec (extension.Ext 16#usize))
  := do
  let nodes ← check.Fold.nodes fold
  let sums ← check.Column.new extension.Ext16.Insts.Gyre_helpedCheckEntry fold
  let cu ← check.Column.new EntryInst fold
  let cv ← check.Column.new EntryInst1 fold
  let sums1 ←
    check.products_loop0 EntryInst EntryInst1
      { start := 0#usize, «end» := fold.n } fold.chunks fold.n fold.masked
      fold.base fold.extra fold.ext u v masks nodes sums cu cv
  check.at_shown fold sums1

/-- [gyre_helped::check::lagrange_at]: loop body 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.lagrange_at_loop0_loop0.body
  (nodes : Slice Std.U32) (r : extension.Ext 16#usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (num : extension.Ext 16#usize)
  (den : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext
    16#usize) × Std.U32) ((extension.Ext 16#usize) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (num, den))
  | some j =>
    if j != b
    then
      let i ← Slice.index_usize nodes j
      let e ← extension.Ext.of 16#usize i
      let e1 ← extension.Ext.minus r e
      let num1 ← extension.Ext.times num e1
      let i1 ← Slice.index_usize nodes b
      let i2 ← Slice.index_usize nodes j
      let i3 ← mldsa.ring.sub i1 i2
      let den1 ← mldsa.ring.mul den i3
      ok (cont (iter1, num1, den1))
    else ok (cont (iter1, num, den))

/-- [gyre_helped::check::lagrange_at]: loop 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.lagrange_at_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice Std.U32)
  (r : extension.Ext 16#usize) (b : Std.Usize) (num : extension.Ext 16#usize)
  (den : Std.U32) :
  Result ((extension.Ext 16#usize) × Std.U32)
  := do
  loop
    (fun (iter1, num1, den1) => check.lagrange_at_loop0_loop0.body nodes r b
      iter1 num1 den1)
    (iter, num, den)

/-- [gyre_helped::check::lagrange_at]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.lagrange_at_loop0.body
  (nodes : Slice Std.U32) (r : extension.Ext 16#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (extension.Ext 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 16#usize))) (alloc.vec.Vec (extension.Ext 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let num ← extension.Ext.of 16#usize 1#u32
    let i := Slice.len nodes
    let (num1, den) ←
      check.lagrange_at_loop0_loop0 { start := 0#usize, «end» := i } nodes r b
        num 1#u32
    let i1 ← field.inverse den
    let e ← extension.Ext.scale num1 i1
    let out1 ← alloc.vec.Vec.push out e
    ok (cont (iter1, out1))

/-- [gyre_helped::check::lagrange_at]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.lagrange_at_loop0
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice Std.U32)
  (r : extension.Ext 16#usize) (out : alloc.vec.Vec (extension.Ext 16#usize)) :
  Result (alloc.vec.Vec (extension.Ext 16#usize))
  := do
  loop
    (fun (iter1, out1) => check.lagrange_at_loop0.body nodes r iter1 out1)
    (iter, out)

/-- [gyre_helped::check::lagrange_at]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.lagrange_at
  (nodes : Slice Std.U32) (r : extension.Ext 16#usize) :
  Result (alloc.vec.Vec (extension.Ext 16#usize))
  := do
  let i := Slice.len nodes
  let out := alloc.vec.Vec.with_capacity (extension.Ext 16#usize) i
  let i1 := Slice.len nodes
  check.lagrange_at_loop0 { start := 0#usize, «end» := i1 } nodes r out

/-- [gyre_helped::check::on_node]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.on_node_loop.body
  (nodes : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (r : extension.Ext 16#usize) (hit : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext
    16#usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hit)
  | some i =>
    let i1 ← Array.index_usize r 0#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) nodes
        i
    if i1 = i2
    then ok (cont (iter1, r, true))
    else ok (cont (iter1, r, hit))

/-- [gyre_helped::check::on_node]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.on_node_loop
  (iter : core.ops.range.Range Std.Usize) (r : extension.Ext 16#usize)
  (nodes : alloc.vec.Vec Std.U32) (hit : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, r1, hit1) => check.on_node_loop.body nodes iter1 r1 hit1)
    (iter, r, hit)

/-- [gyre_helped::check::on_node]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.on_node
  (fold : check.Fold) (r : extension.Ext 16#usize) : Result Bool := do
  let nodes ← check.Fold.nodes fold
  let b ← extension.Ext.is_base r
  if b
  then
    let i := alloc.vec.Vec.len nodes
    check.on_node_loop { start := 0#usize, «end» := i } r nodes false
  else ok false

/-- [gyre_helped::check::at_coin]: loop body 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.at_coin_loop0_loop0.body
  {T : Type} (EntryInst : check.Entry T)
  (lambda : Slice (extension.Ext 16#usize))
  (iter : core.ops.range.Range Std.Usize) (col : check.Column T)
  (sum : extension.Ext 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.Column T) ×
    (extension.Ext 16#usize)) ((check.Column T) × (extension.Ext 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (col, sum))
  | some b =>
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) col b
    let e ← Slice.index_usize lambda b
    let e1 ← EntryInst.times t e
    let sum1 ← extension.Ext.plus sum e1
    ok (cont (iter1, col, sum1))

/-- [gyre_helped::check::at_coin]: loop 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.at_coin_loop0_loop0
  {T : Type} (EntryInst : check.Entry T)
  (iter : core.ops.range.Range Std.Usize)
  (lambda : Slice (extension.Ext 16#usize)) (col : check.Column T)
  (sum : extension.Ext 16#usize) :
  Result ((check.Column T) × (extension.Ext 16#usize))
  := do
  loop
    (fun (iter1, col1, sum1) => check.at_coin_loop0_loop0.body EntryInst lambda
      iter1 col1 sum1)
    (iter, col, sum)

/-- [gyre_helped::check::at_coin]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.at_coin_loop0.body
  {T : Type} (EntryInst : check.Entry T) (i : Std.Usize) (i1 : Std.Usize)
  (b : Bool) (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v3 : Slice T)
  (lambda : Slice (extension.Ext 16#usize)) (mask : T)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (extension.Ext 16#usize)) (col : check.Column T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 16#usize)) × (check.Column T)) (alloc.vec.Vec (extension.Ext
    16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let col1 ←
      check.Column.read EntryInst col v3
        { chunks := i, n := i1, masked := b, base := v, extra := v1, ext := v2
        } p mask
    let i2 := alloc.vec.Vec.len v
    let (col2, sum) ←
      check.at_coin_loop0_loop0 EntryInst { start := 0#usize, «end» := i2 }
        lambda col1 (extension.Ext.ZERO 16#usize)
    let out1 ← alloc.vec.Vec.push out sum
    ok (cont (iter1, out1, col2))

/-- [gyre_helped::check::at_coin]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.at_coin_loop0
  {T : Type} (EntryInst : check.Entry T)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (b : Bool) (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v3 : Slice T)
  (lambda : Slice (extension.Ext 16#usize)) (mask : T)
  (out : alloc.vec.Vec (extension.Ext 16#usize)) (col : check.Column T) :
  Result (alloc.vec.Vec (extension.Ext 16#usize))
  := do
  loop
    (fun (iter1, out1, col1) => check.at_coin_loop0.body EntryInst i i1 b v v1
      v2 v3 lambda mask iter1 out1 col1)
    (iter, out, col)

/-- [gyre_helped::check::at_coin]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.at_coin
  {T : Type} (EntryInst : check.Entry T) (fold : check.Fold) (v : Slice T)
  (lambda : Slice (extension.Ext 16#usize)) (mask : T) :
  Result (alloc.vec.Vec (extension.Ext 16#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (extension.Ext 16#usize) fold.n
  let col ← check.Column.new EntryInst fold
  check.at_coin_loop0 EntryInst { start := 0#usize, «end» := fold.n }
    fold.chunks fold.n fold.masked fold.base fold.extra fold.ext v lambda mask
    out col

/-- [gyre_helped::check::claim_at_coin]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.claim_at_coin_loop0.body
  (fold : check.Fold) (kept : Slice (extension.Ext 16#usize))
  (nodes : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec (extension.Ext 16#usize)) («at» : Std.Usize)
  (rest : extension.Ext 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 16#usize)) × Std.Usize × (extension.Ext 16#usize))
    (check.Fold × (alloc.vec.Vec (extension.Ext 16#usize)) × (extension.Ext
    16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fold, values, rest))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) nodes
        i
    let i2 ← lift (UScalar.cast .U32 fold.chunks)
    if i1 = i2
    then
      let values1 ← alloc.vec.Vec.push values (extension.Ext.ZERO 16#usize)
      ok (cont (iter1, values1, «at», rest))
    else
      let e ← Slice.index_usize kept «at»
      let values1 ← alloc.vec.Vec.push values e
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          nodes i
      let (rest1, iter2) ←
        if i3 >= 1#u32
        then
          do
          let i4 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
              nodes i
          let i5 ← lift (UScalar.cast .U32 fold.chunks)
          let e1 ←
            if i4 < i5
            then
              do
              let e2 ← Slice.index_usize kept «at»
              extension.Ext.minus rest e2
            else ok rest
          ok (e1, iter1)
        else ok (rest, iter1)
      let at1 ← «at» + 1#usize
      ok (cont (iter2, values1, at1, rest1))

/-- [gyre_helped::check::claim_at_coin]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.claim_at_coin_loop0
  (iter : core.ops.range.Range Std.Usize) (fold : check.Fold)
  (kept : Slice (extension.Ext 16#usize)) (nodes : alloc.vec.Vec Std.U32)
  (values : alloc.vec.Vec (extension.Ext 16#usize)) («at» : Std.Usize)
  (rest : extension.Ext 16#usize) :
  Result (check.Fold × (alloc.vec.Vec (extension.Ext 16#usize)) ×
    (extension.Ext 16#usize))
  := do
  loop
    (fun (iter1, values1, at1, rest1) => check.claim_at_coin_loop0.body fold
      kept nodes iter1 values1 at1 rest1)
    (iter, values, «at», rest)

/-- [gyre_helped::check::claim_at_coin]: loop body 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.claim_at_coin_loop1.body
  (fold : check.Fold) (nodes : alloc.vec.Vec Std.U32)
  (rest : extension.Ext 16#usize) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec (extension.Ext 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 16#usize))) (alloc.vec.Vec (extension.Ext 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) nodes
        i
    let i2 ← lift (UScalar.cast .U32 fold.chunks)
    if i1 = i2
    then
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (extension.Ext 16#usize)) values i
      let values1 := index_mut_back rest
      ok (cont (iter1, values1))
    else ok (cont (iter1, values))

/-- [gyre_helped::check::claim_at_coin]: loop 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.claim_at_coin_loop1
  (iter : core.ops.range.Range Std.Usize) (fold : check.Fold)
  (nodes : alloc.vec.Vec Std.U32)
  (values : alloc.vec.Vec (extension.Ext 16#usize))
  (rest : extension.Ext 16#usize) :
  Result (alloc.vec.Vec (extension.Ext 16#usize))
  := do
  loop
    (fun (iter1, values1) => check.claim_at_coin_loop1.body fold nodes rest
      iter1 values1)
    (iter, values)

/-- [gyre_helped::check::claim_at_coin]: loop body 2:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.claim_at_coin_loop2.body
  (values : alloc.vec.Vec (extension.Ext 16#usize))
  (lambda : alloc.vec.Vec (extension.Ext 16#usize))
  (iter : core.ops.range.Range Std.Usize) (sum : extension.Ext 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext
    16#usize)) (extension.Ext 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        16#usize)) values i
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        16#usize)) lambda i
    let e2 ← extension.Ext.times e e1
    let sum1 ← extension.Ext.plus sum e2
    ok (cont (iter1, sum1))

/-- [gyre_helped::check::claim_at_coin]: loop 2:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.claim_at_coin_loop2
  (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec (extension.Ext 16#usize))
  (lambda : alloc.vec.Vec (extension.Ext 16#usize))
  (sum : extension.Ext 16#usize) :
  Result (extension.Ext 16#usize)
  := do
  loop
    (fun (iter1, sum1) => check.claim_at_coin_loop2.body values lambda iter1
      sum1)
    (iter, sum)

/-- [gyre_helped::check::claim_at_coin]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.claim_at_coin
  (fold : check.Fold) (kept : Slice (extension.Ext 16#usize))
  (z : extension.Ext 16#usize) (r : extension.Ext 16#usize) :
  Result (extension.Ext 16#usize)
  := do
  let nodes ← check.Fold.nodes fold
  let _ ← check.Fold.shown fold
  let i := alloc.vec.Vec.len nodes
  let values := alloc.vec.Vec.with_capacity (extension.Ext 16#usize) i
  let i1 := alloc.vec.Vec.len nodes
  let (fold1, values1, rest) ←
    check.claim_at_coin_loop0 { start := 0#usize, «end» := i1 } fold kept nodes
      values 0#usize z
  let i2 := alloc.vec.Vec.len nodes
  let values2 ←
    check.claim_at_coin_loop1 { start := 0#usize, «end» := i2 } fold1 nodes
      values1 rest
  let s := alloc.vec.Vec.deref nodes
  let lambda ← check.lagrange_at s r
  let i3 := alloc.vec.Vec.len nodes
  let sum ←
    check.claim_at_coin_loop2 { start := 0#usize, «end» := i3 } values2 lambda
      (extension.Ext.ZERO 16#usize)
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 16#usize)) values2
  ok sum

/-- [gyre_helped::check::first_total]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.first_total_loop.body
  (log : check.Log) (gamma : extension.Ext 16#usize)
  (iter : core.ops.range.Range Std.Usize) (z : extension.Ext 16#usize)
  (power : extension.Ext 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext
    16#usize) × (extension.Ext 16#usize)) (extension.Ext 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some t =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        log.res t
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        log.lin t
    let i2 ← mldsa.ring.sub i i1
    let e ← extension.Ext.scale power i2
    let z1 ← extension.Ext.plus z e
    let power1 ← extension.Ext.times power gamma
    ok (cont (iter1, z1, power1))

/-- [gyre_helped::check::first_total]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.first_total_loop
  (iter : core.ops.range.Range Std.Usize) (log : check.Log)
  (gamma : extension.Ext 16#usize) (z : extension.Ext 16#usize)
  (power : extension.Ext 16#usize) :
  Result (extension.Ext 16#usize)
  := do
  loop
    (fun (iter1, z1, power1) => check.first_total_loop.body log gamma iter1 z1
      power1)
    (iter, z, power)

/-- [gyre_helped::check::first_total]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.first_total
  (log : check.Log) (gamma : extension.Ext 16#usize) :
  Result (extension.Ext 16#usize)
  := do
  let i ← check.Log.shows log
  check.first_total_loop { start := 0#usize, «end» := i } log gamma
    (extension.Ext.ZERO 16#usize) gamma

/-- [gyre_helped::check::{gyre_helped::check::Walk}::new]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.Walk.new (gamma : extension.Ext 16#usize) : Result check.Walk := do
  ok { «show» := 0#usize, power := gamma, gamma }

/-- [gyre_helped::check::{gyre_helped::check::Walk}::left]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.Walk.left_loop.body
  (log : check.Log) (i : Std.Usize) (self : check.Walk) :
  Result (ControlFlow check.Walk (Std.Usize × (extension.Ext 16#usize) ×
    (extension.Ext 16#usize) × check.Log))
  := do
  let i1 ← self.show + 1#usize
  let i2 ← check.Log.shows log
  if i1 < i2
  then
    let i3 ← self.show + 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        log.starts i3
    if i4 <= i
    then
      let i5 ← self.show + 1#usize
      let e ← extension.Ext.times self.power self.gamma
      ok (cont { self with «show» := i5, power := e })
    else ok (done (self.show, self.power, self.gamma, log))
  else ok (done (self.show, self.power, self.gamma, log))

/-- [gyre_helped::check::{gyre_helped::check::Walk}::left]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.Walk.left_loop
  (self : check.Walk) (log : check.Log) (i : Std.Usize) :
  Result (Std.Usize × (extension.Ext 16#usize) × (extension.Ext 16#usize) ×
    check.Log)
  := do
  loop
    (fun self1 => check.Walk.left_loop.body log i self1)
    self

/-- [gyre_helped::check::{gyre_helped::check::Walk}::left]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.Walk.left
  (self : check.Walk) (log : check.Log) (i : Std.Usize) :
  Result ((extension.Ext 16#usize) × check.Walk)
  := do
  let i1 ← check.Log.pairs log
  if i >= i1
  then ok (extension.Ext.ZERO 16#usize, self)
  else
    let (i2, e, e1, log1) ← check.Walk.left_loop self log i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        log1.xs i
    let e2 ← extension.Ext.scale e i3
    ok (e2, { «show» := i2, power := e, gamma := e1 })

/-- [gyre_helped::check::first_column]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.first_column_loop.body
  (log : check.Log) (i : Std.Usize) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (walk : check.Walk)
  (out : check.Column (extension.Ext 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.Walk ×
    (check.Column (extension.Ext 16#usize))) (check.Walk × (check.Column
    (extension.Ext 16#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (walk, out))
  | some c =>
    let i1 ← p * i
    let i2 ← i1 + c
    let i3 ← i2 - 1#usize
    let (e, walk1) ← check.Walk.left walk log i3
    let i4 ← c - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (extension.Ext 16#usize)) out i4
    let v := index_mut_back e
    ok (cont (iter1, walk1, v))

/-- [gyre_helped::check::first_column]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.first_column_loop
  (iter : core.ops.range.Range Std.Usize) (log : check.Log) (i : Std.Usize)
  (p : Std.Usize) (walk : check.Walk)
  (out : check.Column (extension.Ext 16#usize)) :
  Result (check.Walk × (check.Column (extension.Ext 16#usize)))
  := do
  loop
    (fun (iter1, walk1, out1) => check.first_column_loop.body log i p iter1
      walk1 out1)
    (iter, walk, out)

/-- [gyre_helped::check::first_column]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.first_column
  (log : check.Log) (fold : check.Fold) (p : Std.Usize) (walk : check.Walk)
  (out : check.Column (extension.Ext 16#usize)) :
  Result (check.Walk × (check.Column (extension.Ext 16#usize)))
  := do
  let i ← fold.chunks + 1#usize
  check.first_column_loop { start := 1#usize, «end» := i } log fold.chunks p
    walk out

/-- [gyre_helped::check::first_products]: loop body 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.first_products_loop0_loop0.body
  (i : Std.Usize) (nodes : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (sums : check.Column (extension.Ext 16#usize))
  (cu : check.Column (extension.Ext 16#usize)) (cv : check.Column Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.Column
    (extension.Ext 16#usize)) × (check.Column (extension.Ext 16#usize)) ×
    (check.Column Std.U32)) ((check.Column (extension.Ext 16#usize)) ×
    (check.Column (extension.Ext 16#usize)) × (check.Column Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, cu, cv))
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) nodes
        i1
    let i3 ← lift (UScalar.cast .U32 i)
    if i2 != i3
    then
      let e ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (extension.Ext 16#usize)) sums i1
      let e1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (extension.Ext 16#usize)) cu i1
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) cv
          i1
      let e2 ← extension.Ext.scale e1 i4
      let e3 ← extension.Ext.plus e e2
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (extension.Ext 16#usize)) sums i1
      let v := index_mut_back e3
      ok (cont (iter1, v, cu, cv))
    else ok (cont (iter1, sums, cu, cv))

/-- [gyre_helped::check::first_products]: loop 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.first_products_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (nodes : alloc.vec.Vec Std.U32)
  (sums : check.Column (extension.Ext 16#usize))
  (cu : check.Column (extension.Ext 16#usize)) (cv : check.Column Std.U32) :
  Result ((check.Column (extension.Ext 16#usize)) × (check.Column
    (extension.Ext 16#usize)) × (check.Column Std.U32))
  := do
  loop
    (fun (iter1, sums1, cu1, cv1) => check.first_products_loop0_loop0.body i
      nodes iter1 sums1 cu1 cv1)
    (iter, sums, cu, cv)

/-- [gyre_helped::check::first_products]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.first_products_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (b : Bool) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (log : check.Log) (nodes : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (sums : check.Column (extension.Ext 16#usize))
  (cu : check.Column (extension.Ext 16#usize)) (cv : check.Column Std.U32)
  (walk : check.Walk) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.Column
    (extension.Ext 16#usize)) × (check.Column (extension.Ext 16#usize)) ×
    (check.Column Std.U32) × check.Walk) (check.Column (extension.Ext
    16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some p =>
    let (walk1, cu1) ←
      check.first_column log
        { chunks := i, n := i1, masked := b, base := v, extra := v1, ext := v2
        } p walk cu
    let s := alloc.vec.Vec.deref log.ys
    let cv1 ←
      check.Column.read U32.Insts.Gyre_helpedCheckEntry cv s
        { chunks := i, n := i1, masked := b, base := v, extra := v1, ext := v2
        } p 0#u32
    let cu2 ←
      check.Column.extend extension.Ext16.Insts.Gyre_helpedCheckEntry cu1
        { chunks := i, n := i1, masked := b, base := v, extra := v1, ext := v2
        }
    let cv2 ←
      check.Column.extend U32.Insts.Gyre_helpedCheckEntry cv1
        { chunks := i, n := i1, masked := b, base := v, extra := v1, ext := v2
        }
    let i2 := alloc.vec.Vec.len nodes
    let (sums1, cu3, cv3) ←
      check.first_products_loop0_loop0 { start := 0#usize, «end» := i2 } i
        nodes sums cu2 cv2
    ok (cont (iter1, sums1, cu3, cv3, walk1))

/-- [gyre_helped::check::first_products]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.first_products_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (b : Bool) (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (log : check.Log)
  (nodes : alloc.vec.Vec Std.U32)
  (sums : check.Column (extension.Ext 16#usize))
  (cu : check.Column (extension.Ext 16#usize)) (cv : check.Column Std.U32)
  (walk : check.Walk) :
  Result (check.Column (extension.Ext 16#usize))
  := do
  loop
    (fun (iter1, sums1, cu1, cv1, walk1) => check.first_products_loop0.body i
      i1 b v v1 v2 log nodes iter1 sums1 cu1 cv1 walk1)
    (iter, sums, cu, cv, walk)

/-- [gyre_helped::check::first_products]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.first_products
  (fold : check.Fold) (log : check.Log) (gamma : extension.Ext 16#usize) :
  Result (alloc.vec.Vec (extension.Ext 16#usize))
  := do
  let nodes ← check.Fold.nodes fold
  let sums ← check.Column.new extension.Ext16.Insts.Gyre_helpedCheckEntry fold
  let cu ← check.Column.new extension.Ext16.Insts.Gyre_helpedCheckEntry fold
  let cv ← check.Column.new U32.Insts.Gyre_helpedCheckEntry fold
  let walk ← check.Walk.new gamma
  let sums1 ←
    check.first_products_loop0 { start := 0#usize, «end» := fold.n }
      fold.chunks fold.n fold.masked fold.base fold.extra fold.ext log nodes
      sums cu cv walk
  check.at_shown fold sums1

/-- [gyre_helped::check::first_at_coin]: loop body 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.first_at_coin_loop0_loop0.body
  (lambda : Slice (extension.Ext 16#usize))
  (iter : core.ops.range.Range Std.Usize)
  (col : check.Column (extension.Ext 16#usize)) (sum : extension.Ext 16#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.Column
    (extension.Ext 16#usize)) × (extension.Ext 16#usize)) ((check.Column
    (extension.Ext 16#usize)) × (extension.Ext 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (col, sum))
  | some b =>
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        16#usize)) col b
    let e1 ← Slice.index_usize lambda b
    let e2 ← extension.Ext.times e e1
    let sum1 ← extension.Ext.plus sum e2
    ok (cont (iter1, col, sum1))

/-- [gyre_helped::check::first_at_coin]: loop 1:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.first_at_coin_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (lambda : Slice (extension.Ext 16#usize))
  (col : check.Column (extension.Ext 16#usize)) (sum : extension.Ext 16#usize)
  :
  Result ((check.Column (extension.Ext 16#usize)) × (extension.Ext 16#usize))
  := do
  loop
    (fun (iter1, col1, sum1) => check.first_at_coin_loop0_loop0.body lambda
      iter1 col1 sum1)
    (iter, col, sum)

/-- [gyre_helped::check::first_at_coin]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.first_at_coin_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (b : Bool) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (log : check.Log) (lambda : Slice (extension.Ext 16#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (extension.Ext 16#usize)) (walk : check.Walk)
  (col : check.Column (extension.Ext 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 16#usize)) × check.Walk × (check.Column (extension.Ext
    16#usize))) (alloc.vec.Vec (extension.Ext 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let (walk1, col1) ←
      check.first_column log
        { chunks := i, n := i1, masked := b, base := v, extra := v1, ext := v2
        } p walk col
    let (col2, sum) ←
      check.first_at_coin_loop0_loop0 { start := 0#usize, «end» := i } lambda
        col1 (extension.Ext.ZERO 16#usize)
    let out1 ← alloc.vec.Vec.push out sum
    ok (cont (iter1, out1, walk1, col2))

/-- [gyre_helped::check::first_at_coin]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.first_at_coin_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (b : Bool) (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (log : check.Log)
  (lambda : Slice (extension.Ext 16#usize))
  (out : alloc.vec.Vec (extension.Ext 16#usize)) (walk : check.Walk)
  (col : check.Column (extension.Ext 16#usize)) :
  Result (alloc.vec.Vec (extension.Ext 16#usize))
  := do
  loop
    (fun (iter1, out1, walk1, col1) => check.first_at_coin_loop0.body i i1 b v
      v1 v2 log lambda iter1 out1 walk1 col1)
    (iter, out, walk, col)

/-- [gyre_helped::check::first_at_coin]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.first_at_coin
  (fold : check.Fold) (log : check.Log) (gamma : extension.Ext 16#usize)
  (lambda : Slice (extension.Ext 16#usize)) :
  Result (alloc.vec.Vec (extension.Ext 16#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (extension.Ext 16#usize) fold.n
  let walk ← check.Walk.new gamma
  let col ← check.Column.new extension.Ext16.Insts.Gyre_helpedCheckEntry fold
  check.first_at_coin_loop0 { start := 0#usize, «end» := fold.n } fold.chunks
    fold.n fold.masked fold.base fold.extra fold.ext log lambda out walk col

/-- [gyre_helped::check::first_left]: loop body 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.check.first_left_loop.body
  (log : check.Log) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (extension.Ext 16#usize)) (walk : check.Walk) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 16#usize)) × check.Walk) (alloc.vec.Vec (extension.Ext
    16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (e, walk1) ← check.Walk.left walk log i
    let out1 ← alloc.vec.Vec.push out e
    ok (cont (iter1, out1, walk1))

/-- [gyre_helped::check::first_left]: loop 0:
    Source: 'gyre-helped/src/check.rs' -/
@[rust_loop]
def _root_.gyre_helped.check.first_left_loop
  (iter : core.ops.range.Range Std.Usize) (log : check.Log)
  (out : alloc.vec.Vec (extension.Ext 16#usize)) (walk : check.Walk) :
  Result (alloc.vec.Vec (extension.Ext 16#usize))
  := do
  loop
    (fun (iter1, out1, walk1) => check.first_left_loop.body log iter1 out1
      walk1)
    (iter, out, walk)

/-- [gyre_helped::check::first_left]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.first_left
  (log : check.Log) (gamma : extension.Ext 16#usize) :
  Result (alloc.vec.Vec (extension.Ext 16#usize))
  := do
  let i ← check.Log.pairs log
  let out := alloc.vec.Vec.with_capacity (extension.Ext 16#usize) i
  let walk ← check.Walk.new gamma
  let i1 ← check.Log.pairs log
  check.first_left_loop { start := 0#usize, «end» := i1 } log out walk

/-- [gyre_helped::check::first_right]:
    Source: 'gyre-helped/src/check.rs' -/
def _root_.gyre_helped.check.first_right (log : check.Log) : Result (Slice Std.U32) := do
  ok (alloc.vec.Vec.deref log.ys)

end gyre_helped
