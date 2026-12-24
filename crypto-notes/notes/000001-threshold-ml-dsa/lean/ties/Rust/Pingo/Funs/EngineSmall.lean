-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::engine::small::{impl core::ops::drop::Drop for pingo::engine::small::Wire}::drop]:
    Source: 'glaze/shared/src/engine/small.rs' -/
def _root_.pingo.engine.small.Wire.Insts.CoreOpsDropDrop.drop
  (self : engine.small.Wire) : Result engine.small.Wire := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self
  ok v

/-- [pingo::engine::small::double]:
    Source: 'glaze/shared/src/engine/small.rs' -/
def _root_.pingo.engine.small.double (a : Std.U8) : Result Std.U8 := do
  let i ← a <<< 1#i32
  let i1 ← a >>> 7#i32
  let i2 ← core.num.U8.wrapping_neg i1
  let i3 ← lift (27#u8 &&& i2)
  ok (i ^^^ i3)

/-- [pingo::engine::small::{pingo::engine::small::Wire}::words]:
    Source: 'glaze/shared/src/engine/small.rs' -/
def _root_.pingo.engine.small.Wire.words (self : engine.small.Wire) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self
  i / 8#usize

/-- [pingo::engine::small::mul]: loop body 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.small.mul_loop.body
  (b : Std.U8) (iter : core.ops.range.Range Std.I32) (out : Std.U8)
  (a : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U8 × Std.U8)
    Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← b >>> c
    let i1 ← lift (i &&& 1#u8)
    let out1 ← if i1 = 1#u8
               then ok (out ^^^ a)
               else ok out
    let a1 ← engine.small.double a
    ok (cont (iter1, out1, a1))

/-- [pingo::engine::small::mul]: loop 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop]
def _root_.pingo.engine.small.mul_loop
  (iter : core.ops.range.Range Std.I32) (b : Std.U8) (out : Std.U8)
  (a : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1, a1) => engine.small.mul_loop.body b iter1 out1 a1)
    (iter, out, a)

/-- [pingo::engine::small::mul]:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[reducible]
def _root_.pingo.engine.small.mul (a : Std.U8) (b : Std.U8) : Result Std.U8 := do
  engine.small.mul_loop { start := 0#i32, «end» := 8#i32 } b 0#u8 a

/-- [pingo::engine::small::inverse]: loop body 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.small.inverse_loop.body
  (iter : core.ops.range.Range Std.I32) (out : Std.U8) (square : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U8 × Std.U8)
    Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some _ =>
    let square1 ← engine.small.mul square square
    let out1 ← engine.small.mul out square1
    ok (cont (iter1, out1, square1))

/-- [pingo::engine::small::inverse]: loop 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop]
def _root_.pingo.engine.small.inverse_loop
  (iter : core.ops.range.Range Std.I32) (out : Std.U8) (square : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1, square1) => engine.small.inverse_loop.body iter1 out1
      square1)
    (iter, out, square)

/-- [pingo::engine::small::inverse]:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[reducible]
def _root_.pingo.engine.small.inverse (a : Std.U8) : Result Std.U8 := do
  engine.small.inverse_loop { start := 1#i32, «end» := 8#i32 } 1#u8 a

/-- [pingo::engine::small::weight]: loop body 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.small.weight_loop.body
  (i : Std.Usize) (x : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    if m != i
    then
      let i1 ← lift (UScalar.cast .U8 m)
      let i2 ← lift (x ^^^ i1)
      let i3 ← lift (i ^^^ m)
      let i4 ← lift (UScalar.cast .U8 i3)
      let i5 ← engine.small.inverse i4
      let i6 ← engine.small.mul i2 i5
      let out1 ← engine.small.mul out i6
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [pingo::engine::small::weight]: loop 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop]
def _root_.pingo.engine.small.weight_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (x : Std.U8)
  (out : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1) => engine.small.weight_loop.body i x iter1 out1)
    (iter, out)

/-- [pingo::engine::small::weight]:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[reducible]
def _root_.pingo.engine.small.weight
  (i : Std.Usize) (n : Std.Usize) (x : Std.U8) : Result Std.U8 := do
  engine.small.weight_loop { start := 0#usize, «end» := n } i x 1#u8

/-- [pingo::engine::small::{pingo::engine::small::Wire}::copy]:
    Source: 'glaze/shared/src/engine/small.rs' -/
def _root_.pingo.engine.small.Wire.copy
  (self : engine.small.Wire) : Result engine.small.Wire := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU64 self
  ok v

/-- [pingo::engine::small::{pingo::engine::small::Wire}::zero]:
    Source: 'glaze/shared/src/engine/small.rs' -/
def _root_.pingo.engine.small.Wire.zero (words : Std.Usize) : Result engine.small.Wire := do
  let i ← 8#usize * words
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  ok v

/-- [pingo::engine::small::{pingo::engine::small::Wire}::one]:
    Source: 'glaze/shared/src/engine/small.rs' -/
def _root_.pingo.engine.small.Wire.one (words : Std.Usize) : Result engine.small.Wire := do
  let out ← engine.small.Wire.zero words
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) out { «end» := words }
  let s1 ← core.slice.Slice.fill core.clone.CloneU64 s core.num.U64.MAX
  let v := index_mut_back s1
  ok v

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add]: loop body 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.small.Wire.add_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (x : engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × engine.small.Wire) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) x i
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i
    let i3 ← lift (i2 ^^^ i1)
    let v1 := index_mut_back i3
    ok (cont (iter1, v1, x))

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add]: loop 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop]
def _root_.pingo.engine.small.Wire.add_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (x : engine.small.Wire) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v1, x1) => engine.small.Wire.add_loop.body iter1 v1 x1)
    (iter, v, x)

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add]:
    Source: 'glaze/shared/src/engine/small.rs' -/
def _root_.pingo.engine.small.Wire.add
  (self : engine.small.Wire) (x : engine.small.Wire) :
  Result engine.small.Wire
  := do
  let i := alloc.vec.Vec.len self
  let v ← engine.small.Wire.add_loop { start := 0#usize, «end» := i } self x
  ok v

/-- [pingo::engine::small::{pingo::engine::small::Wire}::plus]:
    Source: 'glaze/shared/src/engine/small.rs' -/
def _root_.pingo.engine.small.Wire.plus
  (self : engine.small.Wire) (x : engine.small.Wire) :
  Result engine.small.Wire
  := do
  let out ← engine.small.Wire.copy self
  engine.small.Wire.add out x

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_unless]: loop body 1:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.small.Wire.add_unless_loop0_loop0.body
  (bits : Slice Std.U64) (w : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : engine.small.Wire)
  (x : engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.small.Wire ×
    engine.small.Wire) (engine.small.Wire × engine.small.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, x))
  | some i =>
    let i1 ← c * w
    let i2 ← i1 + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) x i2
    let i4 ← Slice.index_usize bits i
    let i5 ← lift (~~~ i4)
    let i6 ← lift (i3 &&& i5)
    let i7 ← c * w
    let i8 ← i7 + i
    let (i9, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self i8
    let i10 ← lift (i9 ^^^ i6)
    let v := index_mut_back i10
    ok (cont (iter1, v, x))

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_unless]: loop 1:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop]
def _root_.pingo.engine.small.Wire.add_unless_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.small.Wire)
  (x : engine.small.Wire) (bits : Slice Std.U64) (w : Std.Usize)
  (c : Std.Usize) :
  Result (engine.small.Wire × engine.small.Wire)
  := do
  loop
    (fun (iter1, self1, x1) => engine.small.Wire.add_unless_loop0_loop0.body
      bits w c iter1 self1 x1)
    (iter, self, x)

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_unless]: loop body 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.small.Wire.add_unless_loop0.body
  (bits : Slice Std.U64) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : engine.small.Wire)
  (x : engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.small.Wire ×
    engine.small.Wire) engine.small.Wire)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let (self1, x1) ←
      engine.small.Wire.add_unless_loop0_loop0 { start := 0#usize, «end» := w }
        self x bits w c
    ok (cont (iter1, self1, x1))

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_unless]: loop 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop]
def _root_.pingo.engine.small.Wire.add_unless_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.small.Wire)
  (x : engine.small.Wire) (bits : Slice Std.U64) (w : Std.Usize) :
  Result engine.small.Wire
  := do
  loop
    (fun (iter1, self1, x1) => engine.small.Wire.add_unless_loop0.body bits w
      iter1 self1 x1)
    (iter, self, x)

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_unless]:
    Source: 'glaze/shared/src/engine/small.rs' -/
def _root_.pingo.engine.small.Wire.add_unless
  (self : engine.small.Wire) (x : engine.small.Wire) (bits : Slice Std.U64) :
  Result engine.small.Wire
  := do
  let w ← engine.small.Wire.words self
  engine.small.Wire.add_unless_loop0 { start := 0#usize, «end» := 8#usize }
    self x bits w

/-- [pingo::engine::small::lagrange]: loop body 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.small.lagrange_loop.body
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    if l != j
    then
      let i ← lift (UScalar.cast .U8 l)
      let i1 ← i + 1#u8
      let i2 ← lift (UScalar.cast .U8 l)
      let i3 ← i2 + 1#u8
      let i4 ← lift (UScalar.cast .U8 j)
      let i5 ← i4 + 1#u8
      let i6 ← lift (i3 ^^^ i5)
      let i7 ← engine.small.inverse i6
      let i8 ← engine.small.mul i1 i7
      let out1 ← engine.small.mul out i8
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [pingo::engine::small::lagrange]: loop 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop]
def _root_.pingo.engine.small.lagrange_loop
  (iter : core.ops.range.Range Std.Usize) (j : Std.Usize) (out : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1) => engine.small.lagrange_loop.body j iter1 out1)
    (iter, out)

/-- [pingo::engine::small::lagrange]:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[reducible]
def _root_.pingo.engine.small.lagrange (t : Std.Usize) (j : Std.Usize) : Result Std.U8 := do
  engine.small.lagrange_loop { start := 0#usize, «end» := t } j 1#u8

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_bits]: loop body 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.small.Wire.add_bits_loop.body
  (bits : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (self : engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.small.Wire)
    engine.small.Wire)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Slice.index_usize bits i
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self i
    let i3 ← lift (i2 ^^^ i1)
    let v := index_mut_back i3
    ok (cont (iter1, v))

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_bits]: loop 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop]
def _root_.pingo.engine.small.Wire.add_bits_loop
  (iter : core.ops.range.Range Std.Usize) (self : engine.small.Wire)
  (bits : Slice Std.U64) :
  Result engine.small.Wire
  := do
  loop
    (fun (iter1, self1) => engine.small.Wire.add_bits_loop.body bits iter1
      self1)
    (iter, self)

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_bits]:
    Source: 'glaze/shared/src/engine/small.rs' -/
def _root_.pingo.engine.small.Wire.add_bits
  (self : engine.small.Wire) (bits : Slice Std.U64) :
  Result engine.small.Wire
  := do
  let i := Slice.len bits
  engine.small.Wire.add_bits_loop { start := 0#usize, «end» := i } self bits

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_product]: loop body 2:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.small.Wire.add_product_loop0_loop0_loop0.body
  (w : Std.Usize) (i : Std.Usize) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : engine.small.Wire)
  (y : engine.small.Wire) (p : Array Std.U64 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.small.Wire ×
    engine.small.Wire × (Array Std.U64 15#usize)) (engine.small.Wire ×
    engine.small.Wire × (Array Std.U64 15#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y, p))
  | some b =>
    let i1 ← a * w
    let i2 ← i1 + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) x i2
    let i4 ← b * w
    let i5 ← i4 + i
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) y i5
    let i7 ← lift (i3 &&& i6)
    let i8 ← a + b
    let i9 ← Array.index_usize p i8
    let i10 ← lift (i9 ^^^ i7)
    let a1 ← Array.update p i8 i10
    ok (cont (iter1, x, y, a1))

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_product]: loop 2:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop]
def _root_.pingo.engine.small.Wire.add_product_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : engine.small.Wire)
  (y : engine.small.Wire) (w : Std.Usize) (i : Std.Usize)
  (p : Array Std.U64 15#usize) (a : Std.Usize) :
  Result (engine.small.Wire × engine.small.Wire × (Array Std.U64 15#usize))
  := do
  loop
    (fun (iter1, x1, y1, p1) =>
      engine.small.Wire.add_product_loop0_loop0_loop0.body w i a iter1 x1 y1
      p1)
    (iter, x, y, p)

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_product]: loop body 1:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.small.Wire.add_product_loop0_loop0.body
  (w : Std.Usize) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : engine.small.Wire) (y : engine.small.Wire) (p : Array Std.U64 15#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.small.Wire ×
    engine.small.Wire × (Array Std.U64 15#usize)) (engine.small.Wire ×
    engine.small.Wire × (Array Std.U64 15#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y, p))
  | some a =>
    let (x1, y1, p1) ←
      engine.small.Wire.add_product_loop0_loop0_loop0
        { start := 0#usize, «end» := 8#usize } x y w i p a
    ok (cont (iter1, x1, y1, p1))

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_product]: loop 1:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop]
def _root_.pingo.engine.small.Wire.add_product_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : engine.small.Wire)
  (y : engine.small.Wire) (w : Std.Usize) (i : Std.Usize)
  (p : Array Std.U64 15#usize) :
  Result (engine.small.Wire × engine.small.Wire × (Array Std.U64 15#usize))
  := do
  loop
    (fun (iter1, x1, y1, p1) => engine.small.Wire.add_product_loop0_loop0.body
      w i iter1 x1 y1 p1)
    (iter, x, y, p)

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_product]: loop body 3:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.small.Wire.add_product_loop0_loop1.body
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (p : Array Std.U64 15#usize) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × (Array Std.U64 15#usize)) (Array Std.U64 15#usize))
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done p)
  | some k =>
    let i ← Array.index_usize p k
    let i1 ← k - 8#usize
    let i2 ← Array.index_usize p i1
    let i3 ← lift (i2 ^^^ i)
    let p1 ← Array.update p i1 i3
    let i4 ← Array.index_usize p1 k
    let i5 ← k - 7#usize
    let i6 ← Array.index_usize p1 i5
    let i7 ← lift (i6 ^^^ i4)
    let p2 ← Array.update p1 i5 i7
    let i8 ← Array.index_usize p2 k
    let i9 ← k - 5#usize
    let i10 ← Array.index_usize p2 i9
    let i11 ← lift (i10 ^^^ i8)
    let p3 ← Array.update p2 i9 i11
    let i12 ← Array.index_usize p3 k
    let i13 ← k - 4#usize
    let i14 ← Array.index_usize p3 i13
    let i15 ← lift (i14 ^^^ i12)
    let a ← Array.update p3 i13 i15
    ok (cont (iter1, a))

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_product]: loop 3:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop]
def _root_.pingo.engine.small.Wire.add_product_loop0_loop1
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (p : Array Std.U64 15#usize) :
  Result (Array Std.U64 15#usize)
  := do
  loop
    (fun (iter1, p1) => engine.small.Wire.add_product_loop0_loop1.body iter1
      p1)
    (iter, p)

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_product]: loop body 4:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.small.Wire.add_product_loop0_loop2.body
  (w : Std.Usize) (i : Std.Usize) (p : Array Std.U64 15#usize)
  (iter : core.ops.range.Range Std.Usize) (self : engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.small.Wire)
    engine.small.Wire)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let i1 ← Array.index_usize p c
    let i2 ← c * w
    let i3 ← i2 + i
    let (i4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self i3
    let i5 ← lift (i4 ^^^ i1)
    let v := index_mut_back i5
    ok (cont (iter1, v))

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_product]: loop 4:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop]
def _root_.pingo.engine.small.Wire.add_product_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (self : engine.small.Wire)
  (w : Std.Usize) (i : Std.Usize) (p : Array Std.U64 15#usize) :
  Result engine.small.Wire
  := do
  loop
    (fun (iter1, self1) => engine.small.Wire.add_product_loop0_loop2.body w i p
      iter1 self1)
    (iter, self)

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_product]: loop body 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.small.Wire.add_product_loop0.body
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : engine.small.Wire) (x : engine.small.Wire) (y : engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.small.Wire ×
    engine.small.Wire × engine.small.Wire) engine.small.Wire)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let p := Array.repeat 15#usize 0#u64
    let (x1, y1, p1) ←
      engine.small.Wire.add_product_loop0_loop0
        { start := 0#usize, «end» := 8#usize } x y w i p
    let iter2 ←
      core.iter.traits.iterator.Iterator.rev.trait_default
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        (core.ops.range.Range.Insts.DoubleEndedIterator
        core.iter.range.StepUsize) { start := 8#usize, «end» := 15#usize }
    let p2 ← engine.small.Wire.add_product_loop0_loop1 iter2 p1
    let self1 ←
      engine.small.Wire.add_product_loop0_loop2
        { start := 0#usize, «end» := 8#usize } self w i p2
    ok (cont (iter1, self1, x1, y1))

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_product]: loop 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop]
def _root_.pingo.engine.small.Wire.add_product_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.small.Wire)
  (x : engine.small.Wire) (y : engine.small.Wire) (w : Std.Usize) :
  Result engine.small.Wire
  := do
  loop
    (fun (iter1, self1, x1, y1) => engine.small.Wire.add_product_loop0.body w
      iter1 self1 x1 y1)
    (iter, self, x, y)

/-- [pingo::engine::small::{pingo::engine::small::Wire}::add_product]:
    Source: 'glaze/shared/src/engine/small.rs' -/
def _root_.pingo.engine.small.Wire.add_product
  (self : engine.small.Wire) (x : engine.small.Wire) (y : engine.small.Wire) :
  Result engine.small.Wire
  := do
  let w ← engine.small.Wire.words self
  engine.small.Wire.add_product_loop0 { start := 0#usize, «end» := w } self x y
    w

/-- [pingo::engine::small::{pingo::engine::small::Wire}::bit_times]: loop body 1:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.small.Wire.bit_times_loop0_loop0.body
  (w : Std.Usize) (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : engine.small.Wire) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.small.Wire ×
    (alloc.vec.Vec Std.U64)) (engine.small.Wire × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let i1 ← c * w
    let i2 ← i1 + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) self
        i2
    let (i4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let i5 ← lift (i4 ^^^ i3)
    let out1 := index_mut_back i5
    ok (cont (iter1, self, out1))

/-- [pingo::engine::small::{pingo::engine::small::Wire}::bit_times]: loop 1:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop]
def _root_.pingo.engine.small.Wire.bit_times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.small.Wire)
  (w : Std.Usize) (out : alloc.vec.Vec Std.U64) (c : Std.Usize) :
  Result (engine.small.Wire × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, self1, out1) => engine.small.Wire.bit_times_loop0_loop0.body w
      c iter1 self1 out1)
    (iter, self, out)

/-- [pingo::engine::small::{pingo::engine::small::Wire}::bit_times]: loop body 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.small.Wire.bit_times_loop0.body
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : engine.small.Wire) (out : alloc.vec.Vec Std.U64) (column : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.small.Wire ×
    (alloc.vec.Vec Std.U64) × Std.U8) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← lift (column &&& 1#u8)
    if i = 1#u8
    then
      let (self1, out1) ←
        engine.small.Wire.bit_times_loop0_loop0
          { start := 0#usize, «end» := w } self w out c
      let column1 ← engine.small.double column
      ok (cont (iter1, self1, out1, column1))
    else
      let column1 ← engine.small.double column
      ok (cont (iter1, self, out, column1))

/-- [pingo::engine::small::{pingo::engine::small::Wire}::bit_times]: loop 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop]
def _root_.pingo.engine.small.Wire.bit_times_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.small.Wire)
  (w : Std.Usize) (out : alloc.vec.Vec Std.U64) (column : Std.U8) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, self1, out1, column1) =>
      engine.small.Wire.bit_times_loop0.body w iter1 self1 out1 column1)
    (iter, self, out, column)

/-- [pingo::engine::small::{pingo::engine::small::Wire}::bit_times]:
    Source: 'glaze/shared/src/engine/small.rs' -/
def _root_.pingo.engine.small.Wire.bit_times
  (self : engine.small.Wire) (l : Std.U8) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let w ← engine.small.Wire.words self
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 w
  engine.small.Wire.bit_times_loop0 { start := 0#usize, «end» := 8#usize } self
    w out l

/-- [pingo::engine::small::put_bits]: loop body 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.small.put_bits_loop.body
  (words : Slice Std.U64) (count : Std.Usize) (first : Std.Usize)
  (shift : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 64#usize * i
    let left ← count - i1
    let x ←
      if left < 64#usize
      then
        do
        let i2 ← Slice.index_usize words i
        let i3 ← 1#u64 <<< left
        let i4 ← i3 - 1#u64
        ok (i2 &&& i4)
      else Slice.index_usize words i
    let i2 ← x <<< shift
    let i3 ← first + i
    let i4 ← Slice.index_usize out i3
    let i5 ← lift (i4 ||| i2)
    let (_, index_mut_back) ← Slice.index_mut_usize out i3
    if shift != 0#usize
    then
      let i6 ← first + i
      let i7 ← i6 + 1#usize
      let out1 := index_mut_back i5
      let i8 := Slice.len out1
      if i7 < i8
      then
        let i9 ← 64#usize - shift
        let i10 ← x >>> i9
        let i11 ← first + i
        let i12 ← i11 + 1#usize
        let i13 ← Slice.index_usize out1 i12
        let i14 ← lift (i13 ||| i10)
        let s ← Slice.update out1 i12 i14
        ok (cont (iter1, s))
      else ok (cont (iter1, out1))
    else let s := index_mut_back i5
         ok (cont (iter1, s))

/-- [pingo::engine::small::put_bits]: loop 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop]
def _root_.pingo.engine.small.put_bits_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (words : Slice Std.U64) (count : Std.Usize) (first : Std.Usize)
  (shift : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => engine.small.put_bits_loop.body words count first
      shift iter1 out1)
    (iter, out)

/-- [pingo::engine::small::put_bits]:
    Source: 'glaze/shared/src/engine/small.rs' -/
def _root_.pingo.engine.small.put_bits
  (out : Slice Std.U64) («at» : Std.Usize) (words : Slice Std.U64)
  (count : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let first ← «at» / 64#usize
  let shift ← «at» % 64#usize
  let i ← core.num.Usize.div_ceil count 64#usize
  engine.small.put_bits_loop { start := 0#usize, «end» := i } out words count
    first shift

/-- [pingo::engine::small::take_bits]: loop body 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.small.take_bits_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← «at» + k
    let i1 ← i / 8#usize
    let i2 ← Slice.index_usize bytes i1
    let i3 ← «at» + k
    let i4 ← i3 % 8#usize
    let i5 ← i2 >>> i4
    let i6 ← lift (i5 &&& 1#u8)
    let i7 ← lift (UScalar.cast .U64 i6)
    let i8 ← k % 64#usize
    let i9 ← i7 <<< i8
    let i10 ← k / 64#usize
    let (i11, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i10
    let i12 ← lift (i11 ||| i9)
    let out1 := index_mut_back i12
    ok (cont (iter1, out1))

/-- [pingo::engine::small::take_bits]: loop 0:
    Source: 'glaze/shared/src/engine/small.rs' -/
@[rust_loop]
def _root_.pingo.engine.small.take_bits_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => engine.small.take_bits_loop.body bytes «at» iter1
      out1)
    (iter, out)

/-- [pingo::engine::small::take_bits]:
    Source: 'glaze/shared/src/engine/small.rs' -/
def _root_.pingo.engine.small.take_bits
  (bytes : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← core.num.Usize.div_ceil count 64#usize
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  engine.small.take_bits_loop { start := 0#usize, «end» := count } bytes «at»
    out

end pingo
