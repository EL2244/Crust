-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.AllocSrcVecMod
import Rust.FrazilRobust.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::draw::{impl core::ops::drop::Drop for frazil_robust::draw::OfAttempt}::drop]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.OfAttempt.Insts.CoreOpsDropDrop.drop
  (self : draw.OfAttempt) : Result draw.OfAttempt := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.mask
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.lanes
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.r
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.u
  ok { mask := v, lanes := v1, r := v2, u := v3 }

/-- [frazil_robust::draw::{impl zeroize::Zeroize for frazil_robust::draw::OfKit}::zeroize]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.OfKit.Insts.ZeroizeZeroize.zeroize
  (self : draw.OfKit) : Result draw.OfKit := do
  let i ←
    zeroize.Zeroize.Blanket.zeroize U64.Insts.ZeroizeDefaultIsZeroes self.mask
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.scaled
  ok { mask := i, scaled := a }

/-- Trait implementation: [frazil_robust::draw::{impl zeroize::Zeroize for frazil_robust::draw::OfKit}]
    Source: 'frazil-robust/src/draw.rs' -/
@[reducible]
def _root_.frazil_robust.draw.OfKit.Insts.ZeroizeZeroize : zeroize.Zeroize draw.OfKit := {
  zeroize := draw.OfKit.Insts.ZeroizeZeroize.zeroize
}

/-- [frazil_robust::draw::{impl core::default::Default for frazil_robust::draw::OfAttempt}::default]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.OfAttempt.Insts.CoreDefaultDefault.default
  : Result draw.OfAttempt := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  let v2 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U64
  let v3 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U64
  ok { mask := v, lanes := v1, r := v2, u := v3 }

/-- Trait implementation: [frazil_robust::draw::{impl core::default::Default for frazil_robust::draw::OfAttempt}]
    Source: 'frazil-robust/src/draw.rs' -/
@[reducible]
def _root_.frazil_robust.draw.OfAttempt.Insts.CoreDefaultDefault : core.default.Default
  draw.OfAttempt := {
  default := draw.OfAttempt.Insts.CoreDefaultDefault.default
}

/-- [frazil_robust::draw::N]
    Source: 'frazil-robust/src/draw.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.draw.N : Std.Usize := 256#usize

/-- [frazil_robust::draw::fold_halves]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.fold_halves_loop.body
  (m : frazil.draw.Modulus) (half : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (low : Slice Std.U64)
  (high : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U64)) ((Slice Std.U64) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some i =>
    let i1 ← Slice.index_usize high i
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← i2 <<< half
    let i4 ← Slice.index_usize low i
    let i5 ← lift (UScalar.cast .U128 i4)
    let both ← lift (core.num.U128.wrapping_add i3 i5)
    let i6 ← frazil.draw.Modulus.reduce m both
    let s ← Slice.update low i i6
    let s1 ← Slice.update high i 0#u64
    ok (cont (iter1, s, s1))

/-- [frazil_robust::draw::fold_halves]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.fold_halves_loop
  (iter : core.ops.range.Range Std.Usize) (m : frazil.draw.Modulus)
  (half : Std.Usize) (low : Slice Std.U64) (high : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, low1, high1) => draw.fold_halves_loop.body m half iter1 low1
      high1)
    (iter, low, high)

/-- [frazil_robust::draw::fold_halves]:
    Source: 'frazil-robust/src/draw.rs' -/
@[reducible]
def _root_.frazil_robust.draw.fold_halves
  (m : frazil.draw.Modulus) (half : Std.Usize) (low : Slice Std.U64)
  (high : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  draw.fold_halves_loop { start := 0#usize, «end» := draw.N } m half low high

/-- [frazil_robust::draw::fold_q]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.fold_q_loop.body
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let i2 ← seed_engine.fq.reduce_word i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let s ← Slice.update sums i i3
    ok (cont (iter1, s))

/-- [frazil_robust::draw::fold_q]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.fold_q_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sums1) => draw.fold_q_loop.body iter1 sums1)
    (iter, sums)

/-- [frazil_robust::draw::fold_q]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.fold_q (sums : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len sums
  draw.fold_q_loop { start := 0#usize, «end» := i } sums

/-- [frazil_robust::draw::HALF]
    Source: 'frazil-robust/src/draw.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.draw.HALF : Std.Usize := 25#usize

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::fold]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.Task.fold
  (self : draw.Task) (sums : draw.Sums) : Result draw.Sums := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums.mask)
  let s1 ← draw.fold_q s
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sums.lanes)
  let s3 ← draw.fold_q s2
  let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut sums.low)
  let (s5, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut sums.high)
  let (s6, s7) ← draw.fold_halves self.m draw.HALF s4 s5
  let v := deref_mut_back s1
  let v1 := deref_mut_back1 s3
  let v2 := deref_mut_back2 s6
  let v3 := deref_mut_back3 s7
  ok { sums with mask := v, lanes := v1, low := v2, high := v3 }

/-- [frazil_robust::draw::BITS]
    Source: 'frazil-robust/src/draw.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.draw.BITS : Std.Usize := 17#usize

/-- [frazil_robust::draw::cut]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.cut_loop.body
  (ring : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize ring i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← seed_engine.gr.mask draw.BITS
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let i4 ← lift (i2 &&& i3)
    let out1 := index_mut_back i4
    ok (cont (iter1, out1))

/-- [frazil_robust::draw::cut]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.cut_loop
  (iter : core.ops.range.Range Std.Usize) (ring : Slice Std.U32)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => draw.cut_loop.body ring iter1 out1)
    (iter, out)

/-- [frazil_robust::draw::cut]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.cut (ring : Slice Std.U32) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len ring
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := Slice.len ring
  draw.cut_loop { start := 0#usize, «end» := i1 } ring out

/-- [frazil_robust::draw::by_place]: loop body 1:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.by_place_loop0_loop0.body
  (lanes : Std.Usize) (sums : Slice Std.U64) («from» : Std.Usize)
  (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← «from» + t
    let i1 ← Slice.index_usize sums i
    let i2 ← lanes * t
    let i3 ← i2 + s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i3
    let i4 ← lift (UScalar.cast .U32 i1)
    let out1 := index_mut_back i4
    ok (cont (iter1, out1))

/-- [frazil_robust::draw::by_place]: loop 1:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.by_place_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (lanes : Std.Usize)
  (sums : Slice Std.U64) (out : alloc.vec.Vec Std.U32) («from» : Std.Usize)
  (s : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => draw.by_place_loop0_loop0.body lanes sums «from» s
      iter1 out1)
    (iter, out)

/-- [frazil_robust::draw::by_place]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.by_place_loop0.body
  (lanes : Std.Usize) (sums : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  («from» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.Usize) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i ← Array.index_usize frazil.profile.PLACES 0#usize
    let len ← frazil.items.in_slot i lanes s
    let out1 ←
      draw.by_place_loop0_loop0 { start := 0#usize, «end» := len } lanes sums
        out «from» s
    let from1 ← «from» + len
    ok (cont (iter1, out1, from1))

/-- [frazil_robust::draw::by_place]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.by_place_loop0
  (iter : core.ops.range.Range Std.Usize) (lanes : Std.Usize)
  (sums : Slice Std.U64) (out : alloc.vec.Vec Std.U32) («from» : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1, from1) => draw.by_place_loop0.body lanes sums iter1 out1
      from1)
    (iter, out, «from»)

/-- [frazil_robust::draw::by_place]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.by_place
  (lanes : Std.Usize) (sums : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← Array.index_usize frazil.profile.PLACES 0#usize
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  draw.by_place_loop0 { start := 0#usize, «end» := lanes } lanes sums out
    0#usize

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::finish]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.Task.finish
  (self : draw.Task) (sums : draw.Sums) :
  Result (draw.OfAttempt × draw.Sums)
  := do
  let sums1 ← draw.Task.fold self sums
  let s := alloc.vec.Vec.deref sums1.mask
  let mask ← draw.by_place self.lanes s
  let s1 := alloc.vec.Vec.deref sums1.lanes
  let lanes ← draw.by_place self.lanes s1
  let s2 := alloc.vec.Vec.deref sums1.ring
  let v ← draw.cut s2
  let s3 := alloc.vec.Vec.deref sums1.low
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU64 s3
  ok ({ mask, lanes, r := v, u := v1 }, sums1)

/-- [frazil_robust::draw::scale]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.scale
  («from» : frazil.draw.Modulus) (x : Std.U64) (coin : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  let i ← lift (UScalar.cast .U128 x)
  let (_, value) ← frazil.draw.Modulus.divide «from» i
  let i1 ← lift (UScalar.cast .U128 coin)
  let (_, coin1) ← frazil.draw.Modulus.divide «from» i1
  let i2 ← lift (UScalar.cast .U128 value)
  let i3 ← i2 <<< frazil.profile.CIRCLE
  let i4 ← lift (UScalar.cast .U128 coin1)
  let i5 ← lift (core.num.U128.wrapping_add i3 i4)
  let (i6, _) ← frazil.draw.Modulus.divide «from» i5
  ok (value, i6)

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::add_kit]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.Task.add_kit_loop.body
  (a : Array Std.U32 8#usize) (piece : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let i ← Array.index_usize sum c
    let i1 ← Array.index_usize a c
    let i2 ← lift (UScalar.cast .U32 piece)
    let i3 ← lift (core.num.U32.wrapping_mul i1 i2)
    let i4 ← lift (core.num.U32.wrapping_add i i3)
    let a1 ← Array.update sum c i4
    ok (cont (iter1, a1))

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::add_kit]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.Task.add_kit_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 8#usize)
  (piece : Std.U64) (sum : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, sum1) => draw.Task.add_kit_loop.body a piece iter1 sum1)
    (iter, sum)

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::add_kit]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.Task.add_kit
  (self : draw.Task) (p : (Std.Usize × Std.Usize)) (pair : Slice Std.U64)
  (w : draw.Weights) (kits : draw.Kits) (i : Std.Usize) :
  Result ((Slice Std.U64) × draw.Kits)
  := do
  let («at», block) := p
  let pair1 ← frazil.sources.mend self.pieces «at» block pair self.m.room
  let i1 ← Slice.index_usize pair1 0#usize
  let i2 ← Slice.index_usize pair1 1#usize
  let (value, piece) ← draw.scale self.m i1 i2
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128)
      kits.masks i
  let i4 ← lift (UScalar.cast .U128 value)
  let i5 ← lift (UScalar.cast .U128 w.p)
  let i6 ← lift (core.num.U128.wrapping_mul i4 i5)
  let i7 ← lift (core.num.U128.wrapping_add i3 i6)
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
      kits.masks i
  let sum ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
      8#usize)) kits.scaled i
  let v := index_mut_back i7
  let sum1 ←
    draw.Task.add_kit_loop { start := 0#usize, «end» := 8#usize } w.ring piece
      sum
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      Std.U32 8#usize)) kits.scaled i
  let v1 := index_mut_back1 sum1
  ok (pair1, { masks := v, scaled := v1 })

/-- [frazil_robust::draw::add_rounded]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.add_rounded_loop.body
  (x : Slice Std.U32) (n : Std.Usize) (h : Array Std.U64 4#usize)
  (mask : Std.U64) (rest : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (low : Slice Std.U64) (high : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U64)) ((Slice Std.U64) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← lift (UScalar.cast .U64 i1)
    let r ← lift (i2 &&& mask)
    let i3 ← lift (core.num.U64.wrapping_mul r rest)
    let i4 ← n - 1#usize
    let i5 ← 1#u64 <<< i4
    let i6 ← lift (core.num.U64.wrapping_add i3 i5)
    let i7 ← i6 >>> n
    let i8 ← lift (UScalar.cast .U32 i7)
    let t ← lift (UScalar.cast .U64 i8)
    let i9 ← Slice.index_usize low i
    let i10 ← Array.index_usize h 0#usize
    let i11 ← lift (core.num.U64.wrapping_mul r i10)
    let i12 ← lift (core.num.U64.wrapping_add i9 i11)
    let i13 ← Array.index_usize h 2#usize
    let i14 ← lift (core.num.U64.wrapping_mul t i13)
    let i15 ← lift (core.num.U64.wrapping_add i12 i14)
    let s ← Slice.update low i i15
    let i16 ← Slice.index_usize high i
    let i17 ← Array.index_usize h 1#usize
    let i18 ← lift (core.num.U64.wrapping_mul r i17)
    let i19 ← lift (core.num.U64.wrapping_add i16 i18)
    let i20 ← Array.index_usize h 3#usize
    let i21 ← lift (core.num.U64.wrapping_mul t i20)
    let i22 ← lift (core.num.U64.wrapping_add i19 i21)
    let s1 ← Slice.update high i i22
    ok (cont (iter1, s, s1))

/-- [frazil_robust::draw::add_rounded]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.add_rounded_loop
  (iter : core.ops.range.Range Std.Usize) (low : Slice Std.U64)
  (high : Slice Std.U64) (x : Slice Std.U32) (n : Std.Usize)
  (h : Array Std.U64 4#usize) (mask : Std.U64) (rest : Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, low1, high1) => draw.add_rounded_loop.body x n h mask rest
      iter1 low1 high1)
    (iter, low, high)

/-- [frazil_robust::draw::add_rounded]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.add_rounded
  (low : Slice Std.U64) (high : Slice Std.U64) (x : Slice Std.U32)
  (n : Std.Usize) (h : Array Std.U64 4#usize) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  let mask ← seed_engine.gr.mask n
  let i ← seed_engine.large.P
  let rest ← lift (i &&& mask)
  draw.add_rounded_loop { start := 0#usize, «end» := draw.N } low high x n h
    mask rest

/-- [frazil_robust::draw::add_plane]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.add_plane_loop.body
  (x : Slice Std.U32) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (plane : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done plane)
  | some i =>
    let i1 ← Slice.index_usize plane i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (core.num.U32.wrapping_mul i2 weight)
    let i4 ← lift (core.num.U32.wrapping_add i1 i3)
    let s ← Slice.update plane i i4
    ok (cont (iter1, s))

/-- [frazil_robust::draw::add_plane]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.add_plane_loop
  (iter : core.ops.range.Range Std.Usize) (plane : Slice Std.U32)
  (x : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, plane1) => draw.add_plane_loop.body x weight iter1 plane1)
    (iter, plane)

/-- [frazil_robust::draw::add_plane]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.add_plane
  (plane : Slice Std.U32) (x : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len plane
  draw.add_plane_loop { start := 0#usize, «end» := i } plane x weight

/-- [frazil_robust::draw::add_planes]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.add_planes_loop.body
  (x : Slice Std.U32) (weights : Array Std.U32 8#usize)
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some c =>
    let i ← draw.N * c
    let i1 ← c + 1#usize
    let i2 ← draw.N * i1
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) planes
        { start := i, «end» := i2 }
    let i3 ← Array.index_usize weights c
    let s1 ← draw.add_plane s x i3
    let planes1 := index_mut_back s1
    ok (cont (iter1, planes1))

/-- [frazil_robust::draw::add_planes]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.add_planes_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U32)
  (x : Slice Std.U32) (weights : Array Std.U32 8#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, planes1) => draw.add_planes_loop.body x weights iter1 planes1)
    (iter, planes)

/-- [frazil_robust::draw::add_planes]:
    Source: 'frazil-robust/src/draw.rs' -/
@[reducible]
def _root_.frazil_robust.draw.add_planes
  (planes : Slice Std.U32) (x : Slice Std.U32) (m : Std.Usize)
  (weights : Array Std.U32 8#usize) :
  Result (Slice Std.U32)
  := do
  draw.add_planes_loop { start := 0#usize, «end» := m } planes x weights

/-- [frazil_robust::draw::split]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.split_loop.body
  (words : Slice Std.U64) (mask : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (Array Std.U32 2#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    2#usize))) (Slice (Array Std.U32 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize words i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← lift (i2 &&& mask)
    let i4 ← Slice.index_usize words i
    let i5 ← i4 >>> 32#i32
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← lift (i6 &&& mask)
    let s ←
      Slice.update out i (Array.make 2#usize [ i3, i7 ] : Array Std.U32
        2#usize)
    ok (cont (iter1, s))

/-- [frazil_robust::draw::split]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.split_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (mask : Std.U32) (out : Slice (Array Std.U32 2#usize)) :
  Result (Slice (Array Std.U32 2#usize))
  := do
  loop
    (fun (iter1, out1) => draw.split_loop.body words mask iter1 out1)
    (iter, out)

/-- [frazil_robust::draw::split]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.split
  (words : Slice Std.U64) (mask : Std.U32)
  (out : Slice (Array Std.U32 2#usize)) :
  Result (Slice (Array Std.U32 2#usize))
  := do
  let i := Slice.len words
  let (out1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U32 2#usize))
      out { «end» := i }
  let i1 := Slice.len words
  let out2 ← draw.split_loop { start := 0#usize, «end» := i1 } words mask out1
  ok (index_mut_back out2)

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::add_r]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.Task.add_r
  (self : draw.Task) (words : Slice Std.U64) (w : draw.Weights)
  (sums : draw.Sums) :
  Result (draw.Task × draw.Sums)
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.x)
  let s1 ← draw.split words core.num.U32.MAX s
  let v := deref_mut_back s1
  let s2 := alloc.vec.Vec.deref v
  let x ← core.slice.SliceArray.as_flattened s2
  let i := alloc.vec.Vec.len sums.ring
  let m ← i / draw.N
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sums.ring)
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) x { «end» := draw.N }
  let s5 ← draw.add_planes s3 s4 m w.ring
  let (s6, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) sums.low { «end» := draw.N }
  let (s7, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) sums.high { «end» := draw.N }
  let s8 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) x { «end» := draw.N }
  let (s9, s10) ← draw.add_rounded s6 s7 s8 draw.BITS w.halves
  let v1 := deref_mut_back1 s5
  let v2 := index_mut_back s9
  let v3 := index_mut_back1 s10
  ok ({ self with x := v }, { sums with ring := v1, low := v2, high := v3 })

/-- [frazil_robust::draw::add_scaled]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.add_scaled_loop.body
  (x : Slice Std.U32) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← lift (UScalar.cast .U64 weight)
    let i5 ← lift (core.num.U64.wrapping_mul i3 i4)
    let i6 ← lift (core.num.U64.wrapping_add i1 i5)
    let s ← Slice.update sums i i6
    ok (cont (iter1, s))

/-- [frazil_robust::draw::add_scaled]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64)
  (x : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sums1) => draw.add_scaled_loop.body x weight iter1 sums1)
    (iter, sums)

/-- [frazil_robust::draw::add_scaled]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.add_scaled
  (sums : Slice Std.U64) (x : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len x
  draw.add_scaled_loop { start := 0#usize, «end» := i } sums x weight

/-- [frazil_robust::draw::add_lanes]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.add_lanes_loop.body
  (x : Slice Std.U32) (lanes : Std.Usize) (weights : Array Std.U32 16#usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64)
  («from» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    Std.Usize) (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some s =>
    let i ← Array.index_usize frazil.profile.PLACES 0#usize
    let len ← frazil.items.in_slot i lanes s
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) sums
        { start := «from» }
    let i1 ← «from» + len
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) x { start := «from», «end» := i1 }
    let i2 ← 1#usize + s
    let i3 ← Array.index_usize weights i2
    let s3 ← draw.add_scaled s1 s2 i3
    let from1 ← «from» + len
    let sums1 := index_mut_back s3
    ok (cont (iter1, sums1, from1))

/-- [frazil_robust::draw::add_lanes]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.add_lanes_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64)
  (x : Slice Std.U32) (lanes : Std.Usize) (weights : Array Std.U32 16#usize)
  («from» : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sums1, from1) => draw.add_lanes_loop.body x lanes weights
      iter1 sums1 from1)
    (iter, sums, «from»)

/-- [frazil_robust::draw::add_lanes]:
    Source: 'frazil-robust/src/draw.rs' -/
@[reducible]
def _root_.frazil_robust.draw.add_lanes
  (sums : Slice Std.U64) (x : Slice Std.U32) (lanes : Std.Usize)
  (weights : Array Std.U32 16#usize) :
  Result (Slice Std.U64)
  := do
  draw.add_lanes_loop { start := 0#usize, «end» := lanes } sums x lanes weights
    0#usize

/-- [frazil_robust::draw::spare_q]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.spare_q_loop.body
  (pieces : seed_engine.pieces.Pieces) («at» : Std.Usize) (string : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    2#usize))) (Slice (Array Std.U32 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← i / 2#usize
    let i2 ← i % 2#usize
    let a ← Slice.index_usize x i1
    let i3 ← Array.index_usize a i2
    let b ← ct.open core.core.marker.CopyBool (i3 >= mldsa.ring.Q)
    if b
    then
      let i4 ← string + i
      let i5 ← seed_engine.pieces.Pieces.spare pieces «at» i4
      let i6 ← i / 2#usize
      let i7 ← i % 2#usize
      let (a1, index_mut_back) ← Slice.index_mut_usize x i6
      let a2 ← Array.update a1 i7 i5
      let s := index_mut_back a2
      ok (cont (iter1, s))
    else ok (cont (iter1, x))

/-- [frazil_robust::draw::spare_q]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.spare_q_loop
  (iter : core.ops.range.Range Std.Usize) (pieces : seed_engine.pieces.Pieces)
  («at» : Std.Usize) (string : Std.Usize) (x : Slice (Array Std.U32 2#usize)) :
  Result (Slice (Array Std.U32 2#usize))
  := do
  loop
    (fun (iter1, x1) => draw.spare_q_loop.body pieces «at» string iter1 x1)
    (iter, x)

/-- [frazil_robust::draw::spare_q]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.spare_q
  (pieces : seed_engine.pieces.Pieces) («at» : Std.Usize) (string : Std.Usize)
  (x : Slice (Array Std.U32 2#usize)) :
  Result (Slice (Array Std.U32 2#usize))
  := do
  let i := Slice.len x
  let i1 ← 2#usize * i
  draw.spare_q_loop { start := 0#usize, «end» := i1 } pieces «at» string x

/-- [frazil_robust::draw::above_q]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.above_q_loop.body
  (x : Slice Std.U32) (iter : core.ops.range.Range Std.Usize) («over» : Std.U32)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some i =>
    let i1 ← mldsa.ring.Q - 1#u32
    let i2 ← Slice.index_usize x i
    let i3 ← lift (core.num.U32.wrapping_sub i1 i2)
    let over1 ← lift («over» ||| i3)
    ok (cont (iter1, over1))

/-- [frazil_robust::draw::above_q]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.above_q_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32) («over» : Std.U32)
  :
  Result Std.U32
  := do
  loop
    (fun (iter1, over1) => draw.above_q_loop.body x iter1 over1)
    (iter, «over»)

/-- [frazil_robust::draw::above_q]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.above_q (x : Slice Std.U32) : Result Std.U32 := do
  let i := Slice.len x
  draw.above_q_loop { start := 0#usize, «end» := i } x 0#u32

/-- [frazil_robust::draw::mend_q]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.mend_q_loop.body
  (pieces : seed_engine.pieces.Pieces) («at» : Std.Usize) (string : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    2#usize))) (Slice (Array Std.U32 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some g =>
    let i ← 32#usize * g
    let i1 ← g + 1#usize
    let i2 ← 32#usize * i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U32 2#usize)) x { start := i, «end» := i2 }
    let s1 ← core.slice.SliceArray.as_flattened s
    let i3 ← draw.above_q s1
    let i4 ← i3 >>> 31#i32
    let i5 ← ct.open core.marker.CopyU32 i4
    if i5 = 1#u32
    then
      let i6 ← 64#usize * g
      let i7 ← string + i6
      let i8 ← 32#usize * g
      let i9 ← g + 1#usize
      let i10 ← 32#usize * i9
      let (s2, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice (Array Std.U32 2#usize))
          x { start := i8, «end» := i10 }
      let s3 ← draw.spare_q pieces «at» i7 s2
      let x1 := index_mut_back s3
      ok (cont (iter1, x1))
    else ok (cont (iter1, x))

/-- [frazil_robust::draw::mend_q]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.mend_q_loop
  (iter : core.ops.range.Range Std.Usize) (pieces : seed_engine.pieces.Pieces)
  («at» : Std.Usize) (string : Std.Usize) (x : Slice (Array Std.U32 2#usize)) :
  Result (Slice (Array Std.U32 2#usize))
  := do
  loop
    (fun (iter1, x1) => draw.mend_q_loop.body pieces «at» string iter1 x1)
    (iter, x)

/-- [frazil_robust::draw::mend_q]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.mend_q
  (pieces : seed_engine.pieces.Pieces) («at» : Std.Usize) (string : Std.Usize)
  (x : Slice (Array Std.U32 2#usize)) :
  Result (Slice (Array Std.U32 2#usize))
  := do
  let i := Slice.len x
  let i1 ← i / 32#usize
  draw.mend_q_loop { start := 0#usize, «end» := i1 } pieces «at» string x

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::add_mu]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.Task.add_mu
  (self : draw.Task) (p : (Std.Usize × Std.Usize)) (words : Slice Std.U64)
  (w : draw.Weights) (sums : draw.Sums) :
  Result (draw.Task × draw.Sums)
  := do
  let («at», block) := p
  let i ← 1#u32 <<< 23#i32
  let i1 ← i - 1#u32
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.x)
  let s1 ← draw.split words i1 s
  let i2 ← 4#usize * block
  let v := deref_mut_back s1
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s3 ← draw.mend_q self.pieces «at» i2 s2
  let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut sums.mask)
  let v1 := deref_mut_back1 s3
  let s5 := alloc.vec.Vec.deref v1
  let s6 ← core.slice.SliceArray.as_flattened s5
  let i3 ← Array.index_usize w.q 0#usize
  let s7 ← draw.add_scaled s4 s6 i3
  let (s8, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut sums.lanes)
  let s9 := alloc.vec.Vec.deref v1
  let s10 ← core.slice.SliceArray.as_flattened s9
  let s11 ← draw.add_lanes s8 s10 self.lanes w.q
  let v2 := deref_mut_back2 s7
  let v3 := deref_mut_back3 s11
  ok ({ self with x := v1 }, { sums with mask := v2, lanes := v3 })

/-- [frazil_robust::draw::MOST]
    Source: 'frazil-robust/src/draw.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.draw.MOST : Result Std.Usize := 1#usize <<< 14#i32

/-- [frazil_robust::draw::SPAN]
    Source: 'frazil-robust/src/draw.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.draw.SPAN : Result Std.Usize := draw.MOST

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::add_attempt]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.Task.add_attempt
  (self : draw.Task) (p : (Std.Usize × Std.Usize)) (words : Slice Std.U64)
  (w : draw.Weights) (sums : draw.Sums) :
  Result (draw.Task × draw.Sums)
  := do
  let («at», _) := p
  let i ← 2#usize * frazil.sources.R
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) words { «end» := i }
  let (self1, sums1) ← draw.Task.add_mu self p s w sums
  let i1 ← 2#usize * frazil.sources.R
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) words
      { start := i1 }
  let (self2, sums2) ← draw.Task.add_r self1 s1 w sums1
  let i2 ← «at» + 1#usize
  let i3 ← draw.SPAN
  let b ← core.num.Usize.is_multiple_of i2 i3
  if b
  then let sums3 ← draw.Task.fold self2 sums2
       ok (self2, sums3)
  else ok (self2, sums2)

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::q]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.Task.impl.q_loop.body
  (self : draw.Task) (set : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let oq ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.sources.OverQ) self.q s
    let i ← frazil.sources.OverQ.of oq set
    let a ← Array.update out s i
    ok (cont (iter1, a))

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::q]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.Task.impl.q_loop
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task) (set : Std.U32)
  (out : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, out1) => draw.Task.impl.q_loop.body self set iter1 out1)
    (iter, out)

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::q]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.Task.impl.q
  (self : draw.Task) (set : Std.U32) (count : Std.Usize) :
  Result (Array Std.U32 16#usize)
  := do
  let out := Array.repeat 16#usize 0#u32
  draw.Task.impl.q_loop { start := 0#usize, «end» := count } self set out

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::weights]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.Task.weights
  (self : draw.Task) (ring : frazil.draw.OverRing) (set : Std.U32)
  (count : Std.Usize) :
  Result draw.Weights
  := do
  let p ← frazil.sources.OverP.of self.p set
  let mask ← seed_engine.gr.mask draw.HALF
  let i ← seed_engine.large.P
  let i1 ← i >>> draw.BITS
  let whole ← seed_engine.large.mul p i1
  let i2 ← lift (whole &&& mask)
  let i3 ← whole >>> draw.HALF
  let i4 ← lift (p &&& mask)
  let i5 ← p >>> draw.HALF
  let a ← frazil.draw.OverRing.of ring set
  let a1 ← draw.Task.impl.q self set count
  ok
    { ring := a, q := a1, p, halves := (Array.make 4#usize [ i2, i3, i4, i5 ])
    }

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::add_set]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.Task.add_set_loop0.body
  («at» : Std.Usize) (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec Std.U64) (w : draw.Weights) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task)
  (v2 : alloc.vec.Vec draw.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Task ×
    (alloc.vec.Vec draw.Sums)) (draw.Task × (alloc.vec.Vec draw.Sums)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, v2))
  | some i =>
    let i1 ← each * i
    let i2 ← i + 1#usize
    let i3 ← each * i2
    let words ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        v1 { start := i1, «end» := i3 }
    let (i4, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v i
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice draw.Sums)
        v2 i
    let (self1, s1) ← draw.Task.add_attempt self («at», i4) words w s
    let v3 := index_mut_back s1
    ok (cont (iter1, self1, v3))

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::add_set]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.Task.add_set_loop0
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task) («at» : Std.Usize)
  (v : alloc.vec.Vec draw.Sums) (v1 : alloc.vec.Vec (Std.Usize × Std.Usize))
  (v2 : alloc.vec.Vec Std.U64) (w : draw.Weights) (each : Std.Usize) :
  Result (draw.Task × (alloc.vec.Vec draw.Sums))
  := do
  loop
    (fun (iter1, self1, v3) => draw.Task.add_set_loop0.body «at» v1 v2 w each
      iter1 self1 v3)
    (iter, self, v)

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::add_set]: loop body 1:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.Task.add_set_loop1.body
  (self : draw.Task) («at» : Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (w : draw.Weights)
  (each : Std.Usize) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (k : draw.Kits)
  (v1 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Kits ×
    (alloc.vec.Vec Std.U64)) (draw.Kits × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (k, v1))
  | some i =>
    let i1 ← first + i
    let (block, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v i1
    let i2 ← each * first
    let i3 ← 2#usize * i
    let «from» ← i2 + i3
    let i4 ← «from» + 2#usize
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) v1 { start := «from», «end» := i4 }
    let (s1, k1) ← draw.Task.add_kit self («at», block) s w k i
    let v2 := index_mut_back s1
    ok (cont (iter1, k1, v2))

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::add_set]: loop 1:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.Task.add_set_loop1
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task) («at» : Std.Usize)
  (k : draw.Kits) (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec Std.U64) (w : draw.Weights) (each : Std.Usize)
  (first : Std.Usize) :
  Result (draw.Kits × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, k1, v2) => draw.Task.add_set_loop1.body self «at» v w each
      first iter1 k1 v2)
    (iter, k, v1)

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::add_set]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.Task.add_set
  (self : draw.Task) («at» : Std.Usize) (slot : draw.Slot) :
  Result (draw.Task × draw.Slot)
  := do
  let s ← seed_engine.pieces.Pieces.impl.sets self.pieces
  let set ← Slice.index_usize s «at»
  let b ← alloc.vec.Vec.is_empty Global slot.sums
  let count ← if b
              then ok 0#usize
              else self.lanes + 1#usize
  let w ← draw.Task.weights self slot.over set count
  let each ← 2#usize * frazil.sources.R_COIN
  let first := alloc.vec.Vec.len slot.sums
  let s1 := alloc.vec.Vec.deref slot.runs
  let (p, v) ← seed_engine.pieces.Pieces.read self.pieces «at» s1 slot.words
  let (self1, v1) ←
    draw.Task.add_set_loop0 { start := 0#usize, «end» := first }
      { self with pieces := p } «at» slot.sums slot.runs v w each
  let i := alloc.vec.Vec.len slot.those
  let (k, v2) ←
    draw.Task.add_set_loop1 { start := 0#usize, «end» := i } self1 «at»
      slot.kits slot.runs v w each first
  ok (self1, { slot with sums := v1, kits := k, words := v2 })

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::slot]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.Task.slot_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task) (slot : draw.Slot)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Task ×
    draw.Slot) (draw.Task × draw.Slot))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, slot))
  | some «at» =>
    let (self1, slot1) ← draw.Task.add_set self «at» slot
    ok (cont (iter1, self1, slot1))

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::slot]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.Task.slot_loop0
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task) (slot : draw.Slot)
  :
  Result (draw.Task × draw.Slot)
  := do
  loop
    (fun (iter1, self1, slot1) => draw.Task.slot_loop0.body iter1 self1 slot1)
    (iter, self, slot)

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::slot]: loop body 1:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.Task.slot_loop1.body
  (self : draw.Task) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec draw.Sums)
  (attempts : Slice draw.OfAttempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    draw.Sums) × (Slice draw.OfAttempt)) ((alloc.vec.Vec draw.Sums) × (Slice
    draw.OfAttempt)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, attempts))
  | some i =>
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice draw.Sums)
        v1 i
    let (oa, s1) ← draw.Task.finish self s
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let (oa1, index_mut_back1) ← Slice.index_mut_usize attempts i1
    let attempts1 := index_mut_back1 oa1
    let s2 ← Slice.update attempts1 i1 oa
    let v2 := index_mut_back s1
    ok (cont (iter1, v2, s2))

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::slot]: loop 1:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.Task.slot_loop1
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec draw.Sums)
  (attempts : Slice draw.OfAttempt) :
  Result ((alloc.vec.Vec draw.Sums) × (Slice draw.OfAttempt))
  := do
  loop
    (fun (iter1, v2, attempts1) => draw.Task.slot_loop1.body self v iter1 v2
      attempts1)
    (iter, v1, attempts)

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::slot]: loop body 2:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.Task.slot_loop2.body
  (self : draw.Task) (v : alloc.vec.Vec Std.Usize) (k : draw.Kits)
  (iter : core.ops.range.Range Std.Usize) (kits : Slice draw.OfKit) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice draw.OfKit))
    (draw.Task × draw.Kits × (Slice draw.OfKit)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, k, kits))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128)
        k.masks i
    let i2 ← frazil.draw.Modulus.reduce self.m i1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        8#usize)) k.scaled i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let s ← Slice.update kits i3 ({ mask := i2, scaled := a } : draw.OfKit)
    ok (cont (iter1, s))

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::slot]: loop 2:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.Task.slot_loop2
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task)
  (v : alloc.vec.Vec Std.Usize) (k : draw.Kits) (kits : Slice draw.OfKit) :
  Result (draw.Task × draw.Kits × (Slice draw.OfKit))
  := do
  loop
    (fun (iter1, kits1) => draw.Task.slot_loop2.body self v k iter1 kits1)
    (iter, kits)

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::slot]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.Task.slot
  (self : draw.Task) (slot : draw.Slot) (attempts : Slice draw.OfAttempt)
  (kits : Slice draw.OfKit) :
  Result (draw.Task × draw.Slot × (Slice draw.OfAttempt) × (Slice draw.OfKit))
  := do
  let b ← alloc.vec.Vec.is_empty Global slot.runs
  let (self1, i) ←
    if b
    then ok (self, 0#usize)
    else
      do
      let s ← seed_engine.pieces.Pieces.impl.sets self.pieces
      let i1 := Slice.len s
      ok (self, i1)
  let (self2, slot1) ←
    draw.Task.slot_loop0 { start := 0#usize, «end» := i } self1 slot
  let i1 := alloc.vec.Vec.len slot1.these
  let (v, attempts1) ←
    draw.Task.slot_loop1 { start := 0#usize, «end» := i1 } self2 slot1.these
      slot1.sums attempts
  let i2 := alloc.vec.Vec.len slot1.those
  let (self3, k, kits1) ←
    draw.Task.slot_loop2 { start := 0#usize, «end» := i2 } self2 slot1.those
      slot1.kits kits
  ok (self3, { slot1 with sums := v, kits := k }, attempts1, kits1)

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::new]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.Task.new_loop.body
  (keys : seed_engine.keys.Keys) (iter : core.ops.range.Range Std.Usize)
  (q : alloc.vec.Vec frazil.sources.OverQ) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    frazil.sources.OverQ)) (alloc.vec.Vec frazil.sources.OverQ))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done q)
  | some s =>
    let oq ← frazil.sources.OverQ.new keys s
    let q1 ← alloc.vec.Vec.push q oq
    ok (cont (iter1, q1))

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::new]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.Task.new_loop
  (iter : core.ops.range.Range Std.Usize) (keys : seed_engine.keys.Keys)
  (q : alloc.vec.Vec frazil.sources.OverQ) :
  Result (alloc.vec.Vec frazil.sources.OverQ)
  := do
  loop
    (fun (iter1, q1) => draw.Task.new_loop.body keys iter1 q1)
    (iter, q)

/-- [frazil_robust::draw::{frazil_robust::draw::Task}::new]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.Task.new
  (keys : seed_engine.keys.Keys) (p : frazil.profile.Profile)
  (rid : Array Std.U8 64#usize) :
  Result draw.Task
  := do
  let a ← frazil.sources.name rid
  let pieces ← seed_engine.pieces.Pieces.new keys a
  let i ← frazil.profile.Profile.lanes p
  massert (i < 16#usize)
  let i1 ← frazil.profile.Profile.lanes p
  let i2 ← i1 + 1#usize
  let q ←
    draw.Task.new_loop { start := 0#usize, «end» := i2 } keys
      (alloc.vec.Vec.new frazil.sources.OverQ)
  let i3 ← seed_engine.large.P
  let m ← frazil.draw.Modulus.new i3
  let a1 := Array.repeat 2#usize 0#u32
  let i4 ← Array.index_usize frazil.profile.PLACES 0#usize
  let i5 ← i4 / 2#usize
  let x ←
    alloc.vec.from_elem (core.clone.CloneArray 2#usize core.clone.CloneU32) a1
      i5
  let i6 ← frazil.profile.Profile.lanes p
  let op ← frazil.sources.OverP.new keys
  ok { lanes := i6, pieces, m, q, p := op, x }

/-- [frazil_robust::draw::{frazil_robust::draw::Sums}::new]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.Sums.new (m : Std.Usize) : Result draw.Sums := do
  let i ← Array.index_usize frazil.profile.PLACES 0#usize
  let mask ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 ← Array.index_usize frazil.profile.PLACES 0#usize
  let lanes ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 ← m * draw.N
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i2
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 draw.N
  let v2 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 draw.N
  ok { mask, lanes, ring := v, low := v1, high := v2 }

/-- [frazil_robust::draw::here]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.here_loop.body
  (indices : Slice Std.Usize) (slots : Std.Usize) (slot : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize indices i
    let i2 ← i1 % slots
    if i2 = slot
    then let out1 ← alloc.vec.Vec.push out i
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [frazil_robust::draw::here]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.here_loop
  (iter : core.ops.range.Range Std.Usize) (indices : Slice Std.Usize)
  (slots : Std.Usize) (slot : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => draw.here_loop.body indices slots slot iter1 out1)
    (iter, out)

/-- [frazil_robust::draw::here]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.here
  (indices : Slice Std.Usize) (slots : Std.Usize) (slot : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len indices
  draw.here_loop { start := 0#usize, «end» := i } indices slots slot
    (alloc.vec.Vec.new Std.Usize)

/-- [frazil_robust::draw::{impl core::ops::drop::Drop for frazil_robust::draw::Kits}::drop]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.Kits.Insts.CoreOpsDropDrop.drop
  (self : draw.Kits) : Result draw.Kits := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes) self.masks
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      8#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.scaled
  ok { masks := v, scaled := v1 }

/-- [frazil_robust::draw::{impl core::ops::drop::Drop for frazil_robust::draw::Sums}::drop]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.Sums.Insts.CoreOpsDropDrop.drop
  (self : draw.Sums) : Result draw.Sums := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.mask
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.lanes
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.ring
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.low
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.high
  ok { mask := v, lanes := v1, ring := v2, low := v3, high := v4 }

/-- [frazil_robust::draw::{frazil_robust::draw::Slot}::new]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.Slot.new_loop0.body
  (keys : seed_engine.keys.Keys) (attempts : Slice Std.Usize)
  (these : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec draw.Sums)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    draw.Sums) × (alloc.vec.Vec (Std.Usize × Std.Usize)))
    (seed_engine.keys.Keys × (alloc.vec.Vec draw.Sums) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys, sums, runs))
  | some i =>
    let s ← seed_engine.keys.Terms.small keys.terms
    let s1 ← draw.Sums.new s.m
    let sums1 ← alloc.vec.Vec.push sums s1
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        these i
    let i2 ← Slice.index_usize attempts i1
    let i3 ← frazil.sources.attempt i2
    let runs1 ← alloc.vec.Vec.push runs (i3, frazil.sources.R_COIN)
    ok (cont (iter1, sums1, runs1))

/-- [frazil_robust::draw::{frazil_robust::draw::Slot}::new]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.Slot.new_loop0
  (iter : core.ops.range.Range Std.Usize) (keys : seed_engine.keys.Keys)
  (attempts : Slice Std.Usize) (these : alloc.vec.Vec Std.Usize)
  (sums : alloc.vec.Vec draw.Sums)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (seed_engine.keys.Keys × (alloc.vec.Vec draw.Sums) × (alloc.vec.Vec
    (Std.Usize × Std.Usize)))
  := do
  loop
    (fun (iter1, sums1, runs1) => draw.Slot.new_loop0.body keys attempts these
      iter1 sums1 runs1)
    (iter, sums, runs)

/-- [frazil_robust::draw::{frazil_robust::draw::Slot}::new]: loop body 1:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.Slot.new_loop1.body
  (kits : Slice Std.Usize) (those : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done runs)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        those i
    let i2 ← Slice.index_usize kits i1
    let i3 ← frazil.sources.kit i2
    let runs1 ← alloc.vec.Vec.push runs (i3, 1#usize)
    ok (cont (iter1, runs1))

/-- [frazil_robust::draw::{frazil_robust::draw::Slot}::new]: loop 1:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.Slot.new_loop1
  (iter : core.ops.range.Range Std.Usize) (kits : Slice Std.Usize)
  (those : alloc.vec.Vec Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, runs1) => draw.Slot.new_loop1.body kits those iter1 runs1)
    (iter, runs)

/-- [frazil_robust::draw::{frazil_robust::draw::Slot}::new]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.Slot.new
  (keys : seed_engine.keys.Keys) (p : (Std.Usize × Std.Usize))
  (attempts : Slice Std.Usize) (kits : Slice Std.Usize) :
  Result draw.Slot
  := do
  let (slots, slot) := p
  let these ← draw.here attempts slots slot
  let those ← draw.here kits slots slot
  let i := alloc.vec.Vec.len these
  let sums := alloc.vec.Vec.with_capacity draw.Sums i
  let i1 := alloc.vec.Vec.len these
  let (keys1, sums1, runs) ←
    draw.Slot.new_loop0 { start := 0#usize, «end» := i1 } keys attempts these
      sums (alloc.vec.Vec.new (Std.Usize × Std.Usize))
  let i2 := alloc.vec.Vec.len those
  let runs1 ←
    draw.Slot.new_loop1 { start := 0#usize, «end» := i2 } kits those runs
  let i3 := alloc.vec.Vec.len these
  let i4 ← frazil.sources.R_COIN * i3
  let i5 := alloc.vec.Vec.len those
  let i6 ← i4 + i5
  let i7 ← 2#usize * i6
  let words ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i7
  let i8 := alloc.vec.Vec.len those
  let v ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i8
  let a := Array.repeat 8#usize 0#u32
  let i9 := alloc.vec.Vec.len those
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize core.clone.CloneU32) a
      i9
  let or ← frazil.draw.OverRing.new keys1 slot
  ok
    {
      «over» := or,
      these,
      those,
      sums := sums1,
      kits := { masks := v, scaled := v1 },
      runs := runs1,
      words
    }

/-- [frazil_robust::draw::{impl core::ops::drop::Drop for frazil_robust::draw::Task}::drop]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.Task.Insts.CoreOpsDropDrop.drop
  (self : draw.Task) : Result draw.Task := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      2#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.x
  ok { self with x := v }

/-- [frazil_robust::draw::{impl core::ops::drop::Drop for frazil_robust::draw::Slot}::drop]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.Slot.Insts.CoreOpsDropDrop.drop
  (self : draw.Slot) : Result draw.Slot := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.words
  ok { self with words := v }

/-- [frazil_robust::draw::{impl core::default::Default for frazil_robust::draw::OfKit}::default]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.OfKit.Insts.CoreDefaultDefault.default : Result draw.OfKit := do
  let a ← core.default.DefaultArray.default 8#usize core.default.DefaultU32
  ok { mask := (core.default.DefaultU64.default), scaled := a }

/-- [frazil_robust::draw::{impl core::clone::Clone for frazil_robust::draw::OfKit}::clone]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.OfKit.Insts.CoreCloneClone.clone
  (self : draw.OfKit) : Result draw.OfKit := do
  ok self

/-- Trait implementation: [frazil_robust::draw::{impl core::clone::Clone for frazil_robust::draw::OfKit}]
    Source: 'frazil-robust/src/draw.rs' -/
@[reducible]
def _root_.frazil_robust.draw.OfKit.Insts.CoreCloneClone : core.clone.Clone draw.OfKit := {
  clone := draw.OfKit.Insts.CoreCloneClone.clone
}

/-- [frazil_robust::draw::items]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.items_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (first : alloc.vec.Vec draw.OfAttempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    draw.OfAttempt)) (alloc.vec.Vec draw.OfAttempt))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some _ =>
    let oa ← draw.OfAttempt.Insts.CoreDefaultDefault.default
    let first1 ← alloc.vec.Vec.push first oa
    ok (cont (iter1, first1))

/-- [frazil_robust::draw::items]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.items_loop0
  (iter : core.ops.range.Range Std.Usize)
  (first : alloc.vec.Vec draw.OfAttempt) :
  Result (alloc.vec.Vec draw.OfAttempt)
  := do
  loop
    (fun (iter1, first1) => draw.items_loop0.body iter1 first1)
    (iter, first)

/-- [frazil_robust::draw::items]: loop body 1:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.items_loop1.body
  (keys : seed_engine.keys.Keys) (slots : Std.Usize)
  (attempts : Slice Std.Usize) (kits : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (task : draw.Task)
  (first : alloc.vec.Vec draw.OfAttempt)
  (second : zeroize.Zeroizing (alloc.vec.Vec draw.OfKit)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Task ×
    (alloc.vec.Vec draw.OfAttempt) × (zeroize.Zeroizing (alloc.vec.Vec
    draw.OfKit))) ((alloc.vec.Vec draw.OfAttempt) × (zeroize.Zeroizing
    (alloc.vec.Vec draw.OfKit))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, second))
  | some s =>
    let slot ← draw.Slot.new keys (slots, s) attempts kits
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut first)
    let (v, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize draw.OfKit.Insts.ZeroizeZeroize)
        second
    let (s2, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v)
    let (task1, _, s3, s4) ← draw.Task.slot task slot s1 s2
    let v1 := deref_mut_back2 s4
    let second1 := deref_mut_back1 v1
    let first1 := deref_mut_back s3
    ok (cont (iter1, task1, first1, second1))

/-- [frazil_robust::draw::items]: loop 1:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.items_loop1
  (iter : core.ops.range.Range Std.Usize) (keys : seed_engine.keys.Keys)
  (slots : Std.Usize) (attempts : Slice Std.Usize) (kits : Slice Std.Usize)
  (task : draw.Task) (first : alloc.vec.Vec draw.OfAttempt)
  (second : zeroize.Zeroizing (alloc.vec.Vec draw.OfKit)) :
  Result ((alloc.vec.Vec draw.OfAttempt) × (zeroize.Zeroizing (alloc.vec.Vec
    draw.OfKit)))
  := do
  loop
    (fun (iter1, task1, first1, second1) => draw.items_loop1.body keys slots
      attempts kits iter1 task1 first1 second1)
    (iter, task, first, second)

/-- [frazil_robust::draw::items]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.items
  (keys : seed_engine.keys.Keys) (p : frazil.profile.Profile)
  (p1 : ((Array Std.U8 64#usize) × Std.Usize)) (attempts : Slice Std.Usize)
  (kits : Slice Std.Usize) :
  Result ((alloc.vec.Vec draw.OfAttempt) × (zeroize.Zeroizing (alloc.vec.Vec
    draw.OfKit)))
  := do
  let (rid, slots) := p1
  let task ← draw.Task.new keys p rid
  let i := Slice.len attempts
  let first := alloc.vec.Vec.with_capacity draw.OfAttempt i
  let ok1 ← draw.OfKit.Insts.CoreDefaultDefault.default
  let i1 := Slice.len kits
  let v ← alloc.vec.from_elem draw.OfKit.Insts.CoreCloneClone ok1 i1
  let second ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      draw.OfKit.Insts.ZeroizeZeroize) v
  let i2 := Slice.len attempts
  let first1 ← draw.items_loop0 { start := 0#usize, «end» := i2 } first
  draw.items_loop1 { start := 0#usize, «end» := slots } keys slots attempts
    kits task first1 second

/-- [frazil_robust::draw::tapped]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.tapped_loop.body
  (row : Slice Std.U32) (k : Std.Usize) (places : Slice (Std.Usize × Bool))
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some b =>
    let i ← 256#usize + k
    let (i1, _) ← Slice.index_usize places b
    let i2 ← i - i1
    let i3 ← i2 % 256#usize
    let x ← Slice.index_usize row i3
    let (_, b1) ← Slice.index_usize places b
    let (i4, _) ← Slice.index_usize places b
    let x1 ←
      if b1 != (k < i4)
      then ok (core.num.U32.wrapping_sub mldsa.ring.Q x)
      else ok x
    let i5 ← lift (UScalar.cast .U64 x1)
    let sum1 ← lift (core.num.U64.wrapping_add sum i5)
    ok (cont (iter1, sum1))

/-- [frazil_robust::draw::tapped]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.tapped_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) (row : Slice Std.U32)
  (k : Std.Usize) (places : Slice (Std.Usize × Bool)) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => draw.tapped_loop.body row k places iter1 sum1)
    (iter, sum)

/-- [frazil_robust::draw::tapped]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.tapped
  (sum : Std.U64) (row : Slice Std.U32) (k : Std.Usize)
  (places : Slice (Std.Usize × Bool)) :
  Result Std.U64
  := do
  let i := Slice.len places
  draw.tapped_loop { start := 0#usize, «end» := i } sum row k places

/-- [frazil_robust::draw::taps]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.taps_loop.body
  (c : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (places : alloc.vec.Vec (Std.Usize × Bool)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Bool))) (alloc.vec.Vec (Std.Usize × Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some b =>
    let i ← Slice.index_usize c b
    if i != 0#i64
    then
      let i1 ← Slice.index_usize c b
      let places1 ← alloc.vec.Vec.push places (b, i1 < 0#i64)
      ok (cont (iter1, places1))
    else ok (cont (iter1, places))

/-- [frazil_robust::draw::taps]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.taps_loop
  (iter : core.ops.range.Range Std.Usize) (c : Slice Std.I64)
  (places : alloc.vec.Vec (Std.Usize × Bool)) :
  Result (alloc.vec.Vec (Std.Usize × Bool))
  := do
  loop
    (fun (iter1, places1) => draw.taps_loop.body c iter1 places1)
    (iter, places)

/-- [frazil_robust::draw::taps]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.taps
  (c : Slice Std.I64) : Result (alloc.vec.Vec (Std.Usize × Bool)) := do
  let places := alloc.vec.Vec.with_capacity (Std.Usize × Bool) 49#usize
  draw.taps_loop { start := 0#usize, «end» := 256#usize } c places

/-- [frazil_robust::draw::response]: loop body 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.draw.response_loop.body
  (lanes : Slice (alloc.vec.Vec Std.U32)) (mu : Slice Std.U32)
  (places : alloc.vec.Vec (Std.Usize × Bool))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 := Slice.len lanes
    let i2 ← i % i1
    let v ← Slice.index_usize lanes i2
    let i3 ← i % 256#usize
    let i4 ← i - i3
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v { start := i4 }
    let row ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s
        { «end» := 256#usize }
    let i5 ← Slice.index_usize mu i
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← i % 256#usize
    let s1 := alloc.vec.Vec.deref places
    let i8 ← draw.tapped i6 row i7 s1
    let i9 ← mldsa.ring.reduce i8
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v1 i
    let v2 := index_mut_back i9
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [frazil_robust::draw::response]: loop 0:
    Source: 'frazil-robust/src/draw.rs' -/
@[rust_loop]
def _root_.frazil_robust.draw.response_loop
  (iter : core.ops.range.Range Std.Usize)
  (lanes : Slice (alloc.vec.Vec Std.U32)) (mu : Slice Std.U32)
  (places : alloc.vec.Vec (Std.Usize × Bool))
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => draw.response_loop.body lanes mu places iter1 out1)
    (iter, out)

/-- [frazil_robust::draw::response]:
    Source: 'frazil-robust/src/draw.rs' -/
def _root_.frazil_robust.draw.response
  (lanes : Slice (alloc.vec.Vec Std.U32)) (c : Slice Std.I64)
  (mu : Slice Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let places ← draw.taps c
  let i ← Array.index_usize frazil.profile.PLACES 0#usize
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 ← Array.index_usize frazil.profile.PLACES 0#usize
  draw.response_loop { start := 0#usize, «end» := i1 } lanes mu places out

/-- [frazil_robust::draw::_]
    Source: 'frazil-robust/src/draw.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.draw._ : Result Unit := do
  let i ← draw.MOST
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i3 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i4 ← i2 * i3
  let i5 ← core.num.U64.MAX / i4
  massert (i1 < i5)
  let i6 ← 64#i32 - 17#i32
  let i7 ← i6 - 25#i32
  let i8 ← i7 - 1#i32
  let i9 ← 1#usize <<< i8
  let i10 ← draw.MOST
  massert (i10 < i9)

/-- Trait implementation: [frazil_robust::draw::{impl core::ops::drop::Drop for frazil_robust::draw::OfAttempt}]
    Source: 'frazil-robust/src/draw.rs' -/
@[reducible]
def _root_.frazil_robust.draw.OfAttempt.Insts.CoreOpsDropDrop : core.ops.drop.Drop draw.OfAttempt
  := {
  drop := draw.OfAttempt.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [frazil_robust::draw::{impl core::marker::Copy for frazil_robust::draw::OfKit}]
    Source: 'frazil-robust/src/draw.rs' -/
@[reducible]
def _root_.frazil_robust.draw.OfKit.Insts.CoreMarkerCopy : core.marker.Copy draw.OfKit := {
  cloneInst := draw.OfKit.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil_robust::draw::{impl core::default::Default for frazil_robust::draw::OfKit}]
    Source: 'frazil-robust/src/draw.rs' -/
@[reducible]
def _root_.frazil_robust.draw.OfKit.Insts.CoreDefaultDefault : core.default.Default draw.OfKit := {
  default := draw.OfKit.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [frazil_robust::draw::{impl core::ops::drop::Drop for frazil_robust::draw::Sums}]
    Source: 'frazil-robust/src/draw.rs' -/
@[reducible]
def _root_.frazil_robust.draw.Sums.Insts.CoreOpsDropDrop : core.ops.drop.Drop draw.Sums := {
  drop := draw.Sums.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [frazil_robust::draw::{impl core::ops::drop::Drop for frazil_robust::draw::Kits}]
    Source: 'frazil-robust/src/draw.rs' -/
@[reducible]
def _root_.frazil_robust.draw.Kits.Insts.CoreOpsDropDrop : core.ops.drop.Drop draw.Kits := {
  drop := draw.Kits.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [frazil_robust::draw::{impl core::ops::drop::Drop for frazil_robust::draw::Slot}]
    Source: 'frazil-robust/src/draw.rs' -/
@[reducible]
def _root_.frazil_robust.draw.Slot.Insts.CoreOpsDropDrop : core.ops.drop.Drop draw.Slot := {
  drop := draw.Slot.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [frazil_robust::draw::{impl core::ops::drop::Drop for frazil_robust::draw::Task}]
    Source: 'frazil-robust/src/draw.rs' -/
@[reducible]
def _root_.frazil_robust.draw.Task.Insts.CoreOpsDropDrop : core.ops.drop.Drop draw.Task := {
  drop := draw.Task.Insts.CoreOpsDropDrop.drop
}

end frazil_robust
