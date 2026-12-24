-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
import Rust.Frazil.Funs.AllocSrcVecMod
import Rust.Frazil.Funs.Items
import Rust.Frazil.Funs.Profile
import Rust.Frazil.Funs.Rule
import Rust.Frazil.Funs.Sources
import Rust.Frazil.Funs.ZeroizeSrcLib
import Rust.Std.Extra.TrailingZeros
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::draw::MOST]
    Source: 'frazil/src/draw.rs' -/
@[global_simps, irreducible]
def _root_.frazil.draw.MOST : Result Std.Usize := 1#usize <<< 14#i32

/-- [frazil::draw::SPAN]
    Source: 'frazil/src/draw.rs' -/
@[global_simps, irreducible] def _root_.frazil.draw.SPAN : Result Std.Usize := draw.MOST

/-- [frazil::draw::_]
    Source: 'frazil/src/draw.rs' -/
@[global_simps, irreducible]
def _root_.frazil.draw._ : Result Unit := do
  let i ← draw.MOST
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← 15#u64 * i1
  let i3 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i4 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i5 ← i3 * i4
  let i6 ← core.num.U64.MAX / i5
  massert (i2 < i6)

/-- [frazil::draw::N]
    Source: 'frazil/src/draw.rs' -/
@[global_simps, irreducible] def _root_.frazil.draw.N : Std.Usize := 256#usize

/-- [frazil::draw::{impl core::clone::Clone for frazil::draw::Modulus}::clone]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Modulus.Insts.CoreCloneClone.clone
  (self : draw.Modulus) : Result draw.Modulus := do
  ok self

/-- Trait implementation: [frazil::draw::{impl core::clone::Clone for frazil::draw::Modulus}]
    Source: 'frazil/src/draw.rs' -/
@[reducible]
def _root_.frazil.draw.Modulus.Insts.CoreCloneClone : core.clone.Clone draw.Modulus := {
  clone := draw.Modulus.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil::draw::{impl core::marker::Copy for frazil::draw::Modulus}]
    Source: 'frazil/src/draw.rs' -/
@[reducible]
def _root_.frazil.draw.Modulus.Insts.CoreMarkerCopy : core.marker.Copy draw.Modulus := {
  cloneInst := draw.Modulus.Insts.CoreCloneClone
}

/-- [frazil::draw::{frazil::draw::Modulus}::new]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Modulus.new (m : Std.U64) : Result draw.Modulus := do
  let i ← lift (UScalar.cast .Usize m)
  let shift ← core.num.Usize.ilog2 i
  let i1 ← core.num.U64.MAX / m
  let i2 ← i1 * m
  let i3 ← 63#u32 + shift
  let i4 ← 1#u128 <<< i3
  let i5 ← lift (UScalar.cast .U128 m)
  let i6 ← i4 / i5
  let i7 ← lift (UScalar.cast .U64 i6)
  ok { m, room := i2, shift, «over» := i7 }

/-- [frazil::draw::{frazil::draw::Modulus}::divide]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Modulus.divide_loop.body
  (i : Std.U64) (iter : core.ops.range.Range Std.Usize) (quotient : Std.U64)
  (rest : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (quotient, rest))
  | some _ =>
    let i1 ← lift (core.num.U64.wrapping_sub rest i)
    let under ← i1 >>> 63#i32
    let i2 ← lift (1#u64 ^^^ under)
    let quotient1 ← lift (core.num.U64.wrapping_add quotient i2)
    let i3 ← lift (core.num.U64.wrapping_sub under 1#u64)
    let i4 ← lift (i &&& i3)
    let rest1 ← lift (core.num.U64.wrapping_sub rest i4)
    ok (cont (iter1, quotient1, rest1))

/-- [frazil::draw::{frazil::draw::Modulus}::divide]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Modulus.divide_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U64) (quotient : Std.U64)
  (rest : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, quotient1, rest1) => draw.Modulus.divide_loop.body i iter1
      quotient1 rest1)
    (iter, quotient, rest)

/-- [frazil::draw::{frazil::draw::Modulus}::divide]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Modulus.divide
  (self : draw.Modulus) (x : Std.U128) : Result (Std.U64 × Std.U64) := do
  let i ← x >>> self.shift
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← lift (UScalar.cast .U128 self.over)
  let i4 ← lift (core.num.U128.wrapping_mul i2 i3)
  let i5 ← i4 >>> 63#i32
  let guess ← lift (UScalar.cast .U64 i5)
  let i6 ← lift (UScalar.cast .U64 x)
  let i7 ← lift (core.num.U64.wrapping_mul guess self.m)
  let rest ← lift (core.num.U64.wrapping_sub i6 i7)
  draw.Modulus.divide_loop { start := 0#usize, «end» := 2#usize } self.m guess
    rest

/-- [frazil::draw::{frazil::draw::Modulus}::reduce]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Modulus.reduce
  (self : draw.Modulus) (x : Std.U128) : Result Std.U64 := do
  let i ← x >>> 56#i32
  let (_, i1) ← draw.Modulus.divide self i
  let high ← lift (UScalar.cast .U128 i1)
  let i2 ← high <<< 28#i32
  let i3 ← x >>> 28#i32
  let i4 ← lift (i3 &&& 268435455#u128)
  let i5 ← lift (i2 ||| i4)
  let (_, i6) ← draw.Modulus.divide self i5
  let middle ← lift (UScalar.cast .U128 i6)
  let i7 ← middle <<< 28#i32
  let i8 ← lift (x &&& 268435455#u128)
  let i9 ← lift (i7 ||| i8)
  let (_, i10) ← draw.Modulus.divide self i9
  ok i10

/-- [frazil::draw::{frazil::draw::Modulus}::scaled]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Modulus.scaled
  (self : draw.Modulus) (x : Std.U64) (under : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U128 self.m)
  let i1 ← 2#u128 * i
  let i2 ← lift (UScalar.cast .U128 x)
  let i3 ← i1 * i2
  let i4 ← lift (UScalar.cast .U128 under)
  let i5 ← i3 + i4
  let i6 ← lift (UScalar.cast .U128 under)
  let i7 ← 2#u128 * i6
  let i8 ← i5 / i7
  let i9 ← lift (UScalar.cast .U128 self.m)
  let i10 ← i8 % i9
  ok (UScalar.cast .U64 i10)

/-- [frazil::draw::{frazil::draw::Modulus}::add]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Modulus.add
  (self : draw.Modulus) (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.wrapping_add a b)
  let less ← lift (core.num.U64.wrapping_sub i self.m)
  let i1 ← less >>> 63#i32
  let i2 ← core.num.U64.wrapping_neg i1
  let i3 ← lift (self.m &&& i2)
  ok (core.num.U64.wrapping_add less i3)

/-- [frazil::draw::ring_products]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.ring_products_loop0.body
  (t : seed_engine.keys.Terms) (i : Std.Usize) (slot : Std.Usize)
  (e : seed_engine.small.Small) (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some u =>
    let i1 ← 1#u32 <<< u
    let i2 ← lift (UScalar.cast .U8 i)
    let i3 ← i2 + 1#u8
    let i4 ← seed_engine.keys.Terms.slot t slot
    let a ← seed_engine.gr.phi e i1 i3 i4
    let factors1 ← alloc.vec.Vec.push factors a
    ok (cont (iter1, factors1))

/-- [frazil::draw::ring_products]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.ring_products_loop0
  (iter : core.ops.range.Range Std.Usize) (t : seed_engine.keys.Terms)
  (i : Std.Usize) (slot : Std.Usize) (e : seed_engine.small.Small)
  (factors : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, factors1) => draw.ring_products_loop0.body t i slot e iter1
      factors1)
    (iter, factors)

/-- [frazil::draw::ring_products]: loop body 1:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.ring_products_loop1.body
  (e : seed_engine.small.Small)
  (factors : alloc.vec.Vec (Array Std.U64 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ← set - 1#usize
    let i1 ← lift (set &&& i)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) out i1
    let i2 ← core.num.Usize.trailing_zeros set
    let i3 ← lift (UScalar.cast .Usize i2)
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) factors i3
    let a2 ← seed_engine.gr.mul e a a1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U64 8#usize)) out set
    let out1 := index_mut_back a2
    ok (cont (iter1, out1))

/-- [frazil::draw::ring_products]: loop 1:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.ring_products_loop1
  (iter : core.ops.range.Range Std.Usize) (e : seed_engine.small.Small)
  (factors : alloc.vec.Vec (Array Std.U64 8#usize))
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, out1) => draw.ring_products_loop1.body e factors iter1 out1)
    (iter, out)

/-- [frazil::draw::ring_products]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.ring_products
  (keys : seed_engine.keys.Keys) (slot : Std.Usize) (first : Std.Usize)
  («end» : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  let e ← seed_engine.keys.Terms.small keys.terms
  let i ← «end» - first
  let i1 ← 1#usize <<< i
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize core.clone.CloneU64)
      seed_engine.gr.ONE i1
  let factors ←
    draw.ring_products_loop0 { start := first, «end» } keys.terms keys.me slot
      e (alloc.vec.Vec.new (Array Std.U64 8#usize))
  let i2 := alloc.vec.Vec.len out
  draw.ring_products_loop1 { start := 1#usize, «end» := i2 } e factors out

/-- [frazil::draw::narrow_columns]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.narrow_columns_loop.body
  (columns : Array (Array Std.U64 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 8#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    8#usize) 8#usize)) (Array (Array Std.U32 8#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 8#usize
    let i2 ← i % 8#usize
    let a ← Array.index_usize columns i1
    let i3 ← Array.index_usize a i2
    let i4 ← i / 8#usize
    let i5 ← i % 8#usize
    let (a1, index_mut_back) ← Array.index_mut_usize out i4
    let i6 ← lift (UScalar.cast .U32 i3)
    let a2 ← Array.update a1 i5 i6
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [frazil::draw::narrow_columns]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.narrow_columns_loop
  (iter : core.ops.range.Range Std.Usize)
  (columns : Array (Array Std.U64 8#usize) 8#usize)
  (out : Array (Array Std.U32 8#usize) 8#usize) :
  Result (Array (Array Std.U32 8#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1) => draw.narrow_columns_loop.body columns iter1 out1)
    (iter, out)

/-- [frazil::draw::narrow_columns]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.narrow_columns
  (columns : Array (Array Std.U64 8#usize) 8#usize) :
  Result (Array (Array Std.U32 8#usize) 8#usize)
  := do
  let a := Array.repeat 8#usize 0#u32
  let out := Array.repeat 8#usize a
  draw.narrow_columns_loop { start := 0#usize, «end» := 64#usize } columns out

/-- [frazil::draw::{frazil::draw::OverRing}::new]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.OverRing.new_loop.body
  (e : seed_engine.small.Small) (upper : alloc.vec.Vec (Array Std.U64 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (high : alloc.vec.Vec (Array (Array Std.U32 8#usize) 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array Std.U32 8#usize) 8#usize))) (alloc.vec.Vec (Array (Array Std.U32
    8#usize) 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done high)
  | some set =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) upper set
    let a1 ← seed_engine.gr.columns e a
    let a2 ← draw.narrow_columns a1
    let high1 ← alloc.vec.Vec.push high a2
    ok (cont (iter1, high1))

/-- [frazil::draw::{frazil::draw::OverRing}::new]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.OverRing.new_loop
  (iter : core.ops.range.Range Std.Usize) (e : seed_engine.small.Small)
  (upper : alloc.vec.Vec (Array Std.U64 8#usize))
  (high : alloc.vec.Vec (Array (Array Std.U32 8#usize) 8#usize)) :
  Result (alloc.vec.Vec (Array (Array Std.U32 8#usize) 8#usize))
  := do
  loop
    (fun (iter1, high1) => draw.OverRing.new_loop.body e upper iter1 high1)
    (iter, high)

/-- [frazil::draw::{frazil::draw::OverRing}::new]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.OverRing.new
  (keys : seed_engine.keys.Keys) (slot : Std.Usize) :
  Result draw.OverRing
  := do
  let e ← seed_engine.keys.Terms.small keys.terms
  let half ← keys.terms.n / 2#usize
  let upper ← draw.ring_products keys slot half keys.terms.n
  let i := alloc.vec.Vec.len upper
  let high :=
    alloc.vec.Vec.with_capacity (Array (Array Std.U32 8#usize) 8#usize) i
  let i1 := alloc.vec.Vec.len upper
  let high1 ←
    draw.OverRing.new_loop { start := 0#usize, «end» := i1 } e upper high
  let v ← draw.ring_products keys slot 0#usize half
  ok { half, low := v, high := high1 }

/-- [frazil::draw::{frazil::draw::OverRing}::of]: loop body 1:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.OverRing.of_loop0_loop0.body
  (low : Array Std.U64 8#usize) (high : Array (Array Std.U32 8#usize) 8#usize)
  (d : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize out c
    let a ← Array.index_usize high d
    let i1 ← Array.index_usize a c
    let i2 ← Array.index_usize low d
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← lift (core.num.U32.wrapping_mul i1 i3)
    let i5 ← lift (core.num.U32.wrapping_add i i4)
    let a1 ← Array.update out c i5
    ok (cont (iter1, a1))

/-- [frazil::draw::{frazil::draw::OverRing}::of]: loop 1:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.OverRing.of_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (low : Array Std.U64 8#usize)
  (high : Array (Array Std.U32 8#usize) 8#usize) (out : Array Std.U32 8#usize)
  (d : Std.Usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, out1) => draw.OverRing.of_loop0_loop0.body low high d iter1
      out1)
    (iter, out)

/-- [frazil::draw::{frazil::draw::OverRing}::of]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.OverRing.of_loop0.body
  (low : Array Std.U64 8#usize) (high : Array (Array Std.U32 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let out1 ←
      draw.OverRing.of_loop0_loop0 { start := 0#usize, «end» := 8#usize } low
        high out d
    ok (cont (iter1, out1))

/-- [frazil::draw::{frazil::draw::OverRing}::of]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.OverRing.of_loop0
  (iter : core.ops.range.Range Std.Usize) (low : Array Std.U64 8#usize)
  (high : Array (Array Std.U32 8#usize) 8#usize) (out : Array Std.U32 8#usize)
  :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, out1) => draw.OverRing.of_loop0.body low high iter1 out1)
    (iter, out)

/-- [frazil::draw::{frazil::draw::OverRing}::of]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.OverRing.of
  (self : draw.OverRing) (set : Std.U32) : Result (Array Std.U32 8#usize) := do
  let i ← lift (UScalar.cast .Usize set)
  let i1 ← 1#usize <<< self.half
  let i2 ← i1 - 1#usize
  let i3 ← lift (i &&& i2)
  let low ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
      8#usize)) self.low i3
  let i4 ← lift (UScalar.cast .Usize set)
  let i5 ← i4 >>> self.half
  let high ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
      Std.U32 8#usize) 8#usize)) self.high i5
  let out := Array.repeat 8#usize 0#u32
  draw.OverRing.of_loop0 { start := 0#usize, «end» := 8#usize } low high out

/-- [frazil::draw::times_power]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.times_power_loop.body
  (e : Std.U64) (m : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U64) (square : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← e >>> i
    let i2 ← lift (i1 &&& 1#u64)
    let out1 ← if i2 = 1#u64
               then do
                    let i3 ← out * square
                    i3 % m
               else ok out
    let i3 ← square * square
    let square1 ← i3 % m
    ok (cont (iter1, out1, square1))

/-- [frazil::draw::times_power]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.times_power_loop
  (iter : core.ops.range.Range Std.Usize) (e : Std.U64) (m : Std.U64)
  (out : Std.U64) (square : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1, square1) => draw.times_power_loop.body e m iter1 out1
      square1)
    (iter, out, square)

/-- [frazil::draw::times_power]:
    Source: 'frazil/src/draw.rs' -/
@[reducible]
def _root_.frazil.draw.times_power
  (x : Std.U64) (a : Std.U64) (e : Std.U64) (m : Std.U64) :
  Result Std.U64
  := do
  draw.times_power_loop { start := 0#usize, «end» := 32#usize } e m x a

/-- [frazil::draw::products]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.products_loop0.body
  (me : Std.Usize) (m : Std.U64) (order : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (factors : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some u =>
    let i ← lift (UScalar.cast .U64 u)
    let i1 ← i + m
    let i2 ← lift (UScalar.cast .U64 me)
    let i3 ← i1 - i2
    let i4 ← i3 % m
    let i5 ← lift (UScalar.cast .U64 u)
    let i6 ← i5 + 1#u64
    let i7 ← order - 1#u64
    let i8 ← draw.times_power i4 i6 i7 m
    let factors1 ← alloc.vec.Vec.push factors i8
    ok (cont (iter1, factors1))

/-- [frazil::draw::products]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.products_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) (m : Std.U64)
  (order : Std.U64) (factors : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, factors1) => draw.products_loop0.body me m order iter1
      factors1)
    (iter, factors)

/-- [frazil::draw::products]: loop body 1:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.products_loop1.body
  (m : Std.U64) (factors : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ← set - 1#usize
    let i1 ← lift (set &&& i)
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out
        i1
    let i3 ← core.num.Usize.trailing_zeros set
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        factors i4
    let i6 ← i2 * i5
    let next ← i6 % m
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out set
    let out1 := index_mut_back next
    ok (cont (iter1, out1))

/-- [frazil::draw::products]: loop 1:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.products_loop1
  (iter : core.ops.range.Range Std.Usize) (m : Std.U64)
  (factors : alloc.vec.Vec Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => draw.products_loop1.body m factors iter1 out1)
    (iter, out)

/-- [frazil::draw::products]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.products
  (me : Std.Usize) (p : (Std.U64 × Std.U64)) (first : Std.Usize)
  («end» : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let (m, order) := p
  let i ← «end» - first
  let i1 ← 1#usize <<< i
  let out ← alloc.vec.from_elem core.clone.CloneU64 1#u64 i1
  let factors ←
    draw.products_loop0 { start := first, «end» } me m order (alloc.vec.Vec.new
      Std.U64)
  let i2 := alloc.vec.Vec.len out
  draw.products_loop1 { start := 1#usize, «end» := i2 } m factors out

/-- [frazil::draw::{frazil::draw::OverM}::new]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.OverM.new_loop.body
  (primes : Array Std.U32 5#usize) (iter : core.ops.range.Range Std.Usize)
  (order : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done order)
  | some i =>
    let i1 ← Array.index_usize primes i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 - 1#u64
    let order1 ← order * i3
    ok (cont (iter1, order1))

/-- [frazil::draw::{frazil::draw::OverM}::new]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.OverM.new_loop
  (iter : core.ops.range.Range Std.Usize) (primes : Array Std.U32 5#usize)
  (order : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, order1) => draw.OverM.new_loop.body primes iter1 order1)
    (iter, order)

/-- [frazil::draw::{frazil::draw::OverM}::new]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.OverM.new
  (keys : seed_engine.keys.Keys) (p : profile.Profile) :
  Result draw.OverM
  := do
  let half ← keys.terms.n / 2#usize
  let primes ← profile.Profile.primes p
  let m ← profile.Profile.modulus p
  let order ←
    draw.OverM.new_loop { start := 0#usize, «end» := 5#usize } primes 1#u64
  let low ← draw.products keys.me (m, order) 0#usize half
  let high ← draw.products keys.me (m, order) half keys.terms.n
  let m1 ← draw.Modulus.new m
  ok { half, low, high, m := m1 }

/-- [frazil::draw::{frazil::draw::OverM}::of]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.OverM.of (self : draw.OverM) (set : Std.U32) : Result Std.U64 := do
  let i ← lift (UScalar.cast .Usize set)
  let i1 ← 1#usize <<< self.half
  let i2 ← i1 - 1#usize
  let low ← lift (i &&& i2)
  let i3 ← lift (UScalar.cast .Usize set)
  let high ← i3 >>> self.half
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.low low
  let i5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.high high
  let i6 ← i4 * i5
  let i7 ← lift (UScalar.cast .U128 i6)
  let (_, i8) ← draw.Modulus.divide self.m i7
  ok i8

/-- [frazil::draw::{impl core::default::Default for frazil::draw::OfAttempt}::default]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.OfAttempt.Insts.CoreDefaultDefault.default
  : Result draw.OfAttempt := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  let v2 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U64
  let v3 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U64
  let v4 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U64
  let v5 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  let v6 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  ok
    {
      mask := v,
      packed := v1,
      u := v2,
      gamma := v3,
      scaled := v4,
      labels := v5,
      own := v6
    }

/-- Trait implementation: [frazil::draw::{impl core::default::Default for frazil::draw::OfAttempt}]
    Source: 'frazil/src/draw.rs' -/
@[reducible]
def _root_.frazil.draw.OfAttempt.Insts.CoreDefaultDefault : core.default.Default
  draw.OfAttempt := {
  default := draw.OfAttempt.Insts.CoreDefaultDefault.default
}

/-- [frazil::draw::{impl core::ops::drop::Drop for frazil::draw::OfAttempt}::drop]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.OfAttempt.Insts.CoreOpsDropDrop.drop
  (self : draw.OfAttempt) : Result draw.OfAttempt := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.mask
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.packed
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.u
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.gamma
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.scaled
  let v5 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.labels
  let v6 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.own
  ok
    {
      mask := v,
      packed := v1,
      u := v2,
      gamma := v3,
      scaled := v4,
      labels := v5,
      own := v6
    }

/-- Trait implementation: [frazil::draw::{impl core::ops::drop::Drop for frazil::draw::OfAttempt}]
    Source: 'frazil/src/draw.rs' -/
@[reducible]
def _root_.frazil.draw.OfAttempt.Insts.CoreOpsDropDrop : core.ops.drop.Drop draw.OfAttempt
  := {
  drop := draw.OfAttempt.Insts.CoreOpsDropDrop.drop
}

/-- [frazil::draw::{impl core::default::Default for frazil::draw::Drawn}::default]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Drawn.Insts.CoreDefaultDefault.default : Result draw.Drawn := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default draw.OfAttempt
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (alloc.vec.Vec Std.U64)
  let v2 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U64
  let v3 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (alloc.vec.Vec Std.U64)
  let v4 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  let v5 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  ok
    {
      attempts := v,
      r := v1,
      masks := v2,
      scaled := v3,
      steps := v4,
      own_step := v5
    }

/-- Trait implementation: [frazil::draw::{impl core::default::Default for frazil::draw::Drawn}]
    Source: 'frazil/src/draw.rs' -/
@[reducible]
def _root_.frazil.draw.Drawn.Insts.CoreDefaultDefault : core.default.Default draw.Drawn := {
  default := draw.Drawn.Insts.CoreDefaultDefault.default
}

/-- [frazil::draw::{impl core::ops::drop::Drop for frazil::draw::Drawn}::drop]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Drawn.Insts.CoreOpsDropDrop.drop
  (self : draw.Drawn) : Result draw.Drawn := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.r
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.masks
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.scaled
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.steps
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.own_step
  ok
    { self with r := v, masks := v1, scaled := v2, steps := v3, own_step := v4
    }

/-- Trait implementation: [frazil::draw::{impl core::ops::drop::Drop for frazil::draw::Drawn}]
    Source: 'frazil/src/draw.rs' -/
@[reducible]
def _root_.frazil.draw.Drawn.Insts.CoreOpsDropDrop : core.ops.drop.Drop draw.Drawn := {
  drop := draw.Drawn.Insts.CoreOpsDropDrop.drop
}

/-- [frazil::draw::{impl core::ops::drop::Drop for frazil::draw::Labels}::drop]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Labels.Insts.CoreOpsDropDrop.drop
  (self : draw.Labels) : Result draw.Labels := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes) self.points
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes) self.own
  ok { points := v, own := v1 }

/-- Trait implementation: [frazil::draw::{impl core::ops::drop::Drop for frazil::draw::Labels}]
    Source: 'frazil/src/draw.rs' -/
@[reducible]
def _root_.frazil.draw.Labels.Insts.CoreOpsDropDrop : core.ops.drop.Drop draw.Labels := {
  drop := draw.Labels.Insts.CoreOpsDropDrop.drop
}

/-- [frazil::draw::{impl core::ops::drop::Drop for frazil::draw::Sums}::drop]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Sums.Insts.CoreOpsDropDrop.drop
  (self : draw.Sums) : Result draw.Sums := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.mask
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.packed
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.ring
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.low
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.high
  let v5 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes) self.gamma
  let v6 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes) self.scaled
  ok
    {
      self
        with
        mask := v,
        packed := v1,
        ring := v2,
        low := v3,
        high := v4,
        gamma := v5,
        scaled := v6
    }

/-- Trait implementation: [frazil::draw::{impl core::ops::drop::Drop for frazil::draw::Sums}]
    Source: 'frazil/src/draw.rs' -/
@[reducible]
def _root_.frazil.draw.Sums.Insts.CoreOpsDropDrop : core.ops.drop.Drop draw.Sums := {
  drop := draw.Sums.Insts.CoreOpsDropDrop.drop
}

/-- [frazil::draw::{impl core::ops::drop::Drop for frazil::draw::Kits}::drop]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Kits.Insts.CoreOpsDropDrop.drop
  (self : draw.Kits) : Result draw.Kits := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes) self.masks
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      8#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.scaled
  ok { self with masks := v, scaled := v1 }

/-- Trait implementation: [frazil::draw::{impl core::ops::drop::Drop for frazil::draw::Kits}]
    Source: 'frazil/src/draw.rs' -/
@[reducible]
def _root_.frazil.draw.Kits.Insts.CoreOpsDropDrop : core.ops.drop.Drop draw.Kits := {
  drop := draw.Kits.Insts.CoreOpsDropDrop.drop
}

/-- [frazil::draw::{impl core::ops::drop::Drop for frazil::draw::Slot}::drop]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Slot.Insts.CoreOpsDropDrop.drop
  (self : draw.Slot) : Result draw.Slot := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.words
  ok { self with words := v }

/-- Trait implementation: [frazil::draw::{impl core::ops::drop::Drop for frazil::draw::Slot}]
    Source: 'frazil/src/draw.rs' -/
@[reducible]
def _root_.frazil.draw.Slot.Insts.CoreOpsDropDrop : core.ops.drop.Drop draw.Slot := {
  drop := draw.Slot.Insts.CoreOpsDropDrop.drop
}

/-- [frazil::draw::split]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.split_loop.body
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

/-- [frazil::draw::split]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.split_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (mask : Std.U32) (out : Slice (Array Std.U32 2#usize)) :
  Result (Slice (Array Std.U32 2#usize))
  := do
  loop
    (fun (iter1, out1) => draw.split_loop.body words mask iter1 out1)
    (iter, out)

/-- [frazil::draw::split]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.split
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

/-- [frazil::draw::above_q]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.above_q_loop.body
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

/-- [frazil::draw::above_q]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.above_q_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32) («over» : Std.U32)
  :
  Result Std.U32
  := do
  loop
    (fun (iter1, over1) => draw.above_q_loop.body x iter1 over1)
    (iter, «over»)

/-- [frazil::draw::above_q]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.above_q (x : Slice Std.U32) : Result Std.U32 := do
  let i := Slice.len x
  draw.above_q_loop { start := 0#usize, «end» := i } x 0#u32

/-- [frazil::draw::spare_q]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.spare_q_loop.body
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

/-- [frazil::draw::spare_q]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.spare_q_loop
  (iter : core.ops.range.Range Std.Usize) (pieces : seed_engine.pieces.Pieces)
  («at» : Std.Usize) (string : Std.Usize) (x : Slice (Array Std.U32 2#usize)) :
  Result (Slice (Array Std.U32 2#usize))
  := do
  loop
    (fun (iter1, x1) => draw.spare_q_loop.body pieces «at» string iter1 x1)
    (iter, x)

/-- [frazil::draw::spare_q]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.spare_q
  (pieces : seed_engine.pieces.Pieces) («at» : Std.Usize) (string : Std.Usize)
  (x : Slice (Array Std.U32 2#usize)) :
  Result (Slice (Array Std.U32 2#usize))
  := do
  let i := Slice.len x
  let i1 ← 2#usize * i
  draw.spare_q_loop { start := 0#usize, «end» := i1 } pieces «at» string x

/-- [frazil::draw::mend_q]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.mend_q_loop.body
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

/-- [frazil::draw::mend_q]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.mend_q_loop
  (iter : core.ops.range.Range Std.Usize) (pieces : seed_engine.pieces.Pieces)
  («at» : Std.Usize) (string : Std.Usize) (x : Slice (Array Std.U32 2#usize)) :
  Result (Slice (Array Std.U32 2#usize))
  := do
  loop
    (fun (iter1, x1) => draw.mend_q_loop.body pieces «at» string iter1 x1)
    (iter, x)

/-- [frazil::draw::mend_q]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.mend_q
  (pieces : seed_engine.pieces.Pieces) («at» : Std.Usize) (string : Std.Usize)
  (x : Slice (Array Std.U32 2#usize)) :
  Result (Slice (Array Std.U32 2#usize))
  := do
  let i := Slice.len x
  let i1 ← i / 32#usize
  draw.mend_q_loop { start := 0#usize, «end» := i1 } pieces «at» string x

/-- [frazil::draw::add_scaled]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.add_scaled_loop.body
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

/-- [frazil::draw::add_scaled]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64)
  (x : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sums1) => draw.add_scaled_loop.body x weight iter1 sums1)
    (iter, sums)

/-- [frazil::draw::add_scaled]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.add_scaled
  (sums : Slice Std.U64) (x : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len x
  draw.add_scaled_loop { start := 0#usize, «end» := i } sums x weight

/-- [frazil::draw::add_lanes]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.add_lanes_loop.body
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
    let i ← Array.index_usize profile.PLACES 0#usize
    let len ← items.in_slot i lanes s
    let i1 ← «from» + len
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) x { start := «from», «end» := i1 }
    let i2 ← 1#usize + s
    let i3 ← Array.index_usize weights i2
    let sums1 ← draw.add_scaled sums s1 i3
    let from1 ← «from» + len
    ok (cont (iter1, sums1, from1))

/-- [frazil::draw::add_lanes]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.add_lanes_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64)
  (x : Slice Std.U32) (lanes : Std.Usize) (weights : Array Std.U32 16#usize)
  («from» : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sums1, from1) => draw.add_lanes_loop.body x lanes weights
      iter1 sums1 from1)
    (iter, sums, «from»)

/-- [frazil::draw::add_lanes]:
    Source: 'frazil/src/draw.rs' -/
@[reducible]
def _root_.frazil.draw.add_lanes
  (sums : Slice Std.U64) (x : Slice Std.U32) (lanes : Std.Usize)
  (weights : Array Std.U32 16#usize) :
  Result (Slice Std.U64)
  := do
  draw.add_lanes_loop { start := 0#usize, «end» := lanes } sums x lanes weights
    0#usize

/-- [frazil::draw::add_plane]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.add_plane_loop.body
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

/-- [frazil::draw::add_plane]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.add_plane_loop
  (iter : core.ops.range.Range Std.Usize) (plane : Slice Std.U32)
  (x : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, plane1) => draw.add_plane_loop.body x weight iter1 plane1)
    (iter, plane)

/-- [frazil::draw::add_plane]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.add_plane
  (plane : Slice Std.U32) (x : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len plane
  draw.add_plane_loop { start := 0#usize, «end» := i } plane x weight

/-- [frazil::draw::add_planes]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.add_planes_loop.body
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

/-- [frazil::draw::add_planes]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.add_planes_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U32)
  (x : Slice Std.U32) (weights : Array Std.U32 8#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, planes1) => draw.add_planes_loop.body x weights iter1 planes1)
    (iter, planes)

/-- [frazil::draw::add_planes]:
    Source: 'frazil/src/draw.rs' -/
@[reducible]
def _root_.frazil.draw.add_planes
  (planes : Slice Std.U32) (x : Slice Std.U32) (m : Std.Usize)
  (weights : Array Std.U32 8#usize) :
  Result (Slice Std.U32)
  := do
  draw.add_planes_loop { start := 0#usize, «end» := m } planes x weights

/-- [frazil::draw::add_rounded]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.add_rounded_loop.body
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

/-- [frazil::draw::add_rounded]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.add_rounded_loop
  (iter : core.ops.range.Range Std.Usize) (low : Slice Std.U64)
  (high : Slice Std.U64) (x : Slice Std.U32) (n : Std.Usize)
  (h : Array Std.U64 4#usize) (mask : Std.U64) (rest : Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, low1, high1) => draw.add_rounded_loop.body x n h mask rest
      iter1 low1 high1)
    (iter, low, high)

/-- [frazil::draw::add_rounded]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.add_rounded
  (low : Slice Std.U64) (high : Slice Std.U64) (x : Slice Std.U32)
  (n : Std.Usize) (h : Array Std.U64 4#usize) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  let mask ← seed_engine.gr.mask n
  let i ← seed_engine.large.P
  let rest ← lift (i &&& mask)
  draw.add_rounded_loop { start := 0#usize, «end» := draw.N } low high x n h
    mask rest

/-- [frazil::draw::add_tossed]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.add_tossed_loop.body
  (x : Slice Std.U32) (n : Std.Usize) (h : Array Std.U64 4#usize)
  (mask : Std.U64) (m : Std.U64) (coins : Slice Std.U32) (keep : Std.U64)
  (half : Std.U64) (iter : core.ops.range.Range Std.Usize)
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
    let i3 ← lift (i2 &&& mask)
    let i4 ← lift (core.num.U64.wrapping_mul i3 m)
    let i5 ← Slice.index_usize coins i
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← lift (i6 &&& keep)
    let i8 ← lift (i7 ||| half)
    let sum ← lift (core.num.U64.wrapping_add i4 i8)
    let i9 ← sum >>> n
    let i10 ← lift (UScalar.cast .U32 i9)
    let t ← lift (UScalar.cast .U64 i10)
    let i11 ← Slice.index_usize low i
    let i12 ← Array.index_usize h 2#usize
    let i13 ← lift (core.num.U64.wrapping_mul t i12)
    let i14 ← lift (core.num.U64.wrapping_add i11 i13)
    let s ← Slice.update low i i14
    let i15 ← Slice.index_usize high i
    let i16 ← Array.index_usize h 3#usize
    let i17 ← lift (core.num.U64.wrapping_mul t i16)
    let i18 ← lift (core.num.U64.wrapping_add i15 i17)
    let s1 ← Slice.update high i i18
    ok (cont (iter1, s, s1))

/-- [frazil::draw::add_tossed]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.add_tossed_loop
  (iter : core.ops.range.Range Std.Usize) (low : Slice Std.U64)
  (high : Slice Std.U64) (x : Slice Std.U32) (n : Std.Usize)
  (h : Array Std.U64 4#usize) (mask : Std.U64) (m : Std.U64)
  (coins : Slice Std.U32) (keep : Std.U64) (half : Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, low1, high1) => draw.add_tossed_loop.body x n h mask m coins
      keep half iter1 low1 high1)
    (iter, low, high)

/-- [frazil::draw::add_tossed]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.add_tossed
  (low : Slice Std.U64) (high : Slice Std.U64) (x : Slice Std.U32)
  (t : (Std.Usize × Std.U64 × Bool)) (h : Array Std.U64 4#usize) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  let (n, m, fair) := t
  let mask ← seed_engine.gr.mask n
  let i ← lift (UScalar.cast .U32 m)
  let m1 ← lift (UScalar.cast .U64 i)
  let i1 ← 2#usize * draw.N
  let coins ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) x { start := draw.N, «end» := i1 }
  let (keep, half) ←
    if fair
    then ok (mask, 0#u64)
    else do
         let i2 ← n - 1#usize
         let i3 ← 1#u64 <<< i2
         ok (0#u64, i3)
  draw.add_tossed_loop { start := 0#usize, «end» := draw.N } low high x n h
    mask m1 coins keep half

/-- [frazil::draw::add_strings]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.add_strings_loop.body
  (x : Slice Std.U64) (weight : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← lift (UScalar.cast .U128 weight)
    let i5 ← lift (core.num.U128.wrapping_mul i3 i4)
    let i6 ← lift (core.num.U128.wrapping_add i1 i5)
    let s ← Slice.update sums i i6
    ok (cont (iter1, s))

/-- [frazil::draw::add_strings]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.add_strings_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U128)
  (x : Slice Std.U64) (weight : Std.U64) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, sums1) => draw.add_strings_loop.body x weight iter1 sums1)
    (iter, sums)

/-- [frazil::draw::add_strings]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.add_strings
  (sums : Slice Std.U128) (x : Slice Std.U64) (weight : Std.U64) :
  Result (Slice Std.U128)
  := do
  let i := Slice.len x
  draw.add_strings_loop { start := 0#usize, «end» := i } sums x weight

/-- [frazil::draw::scale]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.scale
  («from» : draw.Modulus) («to» : Std.U64) (x : Std.U64) (coin : Std.U64)
  (fair : Bool) :
  Result (Std.U64 × Std.U64)
  := do
  let i ← lift (UScalar.cast .U128 x)
  let (_, value) ← draw.Modulus.divide «from» i
  let i1 ← lift (UScalar.cast .U128 coin)
  let (_, coin1) ← draw.Modulus.divide «from» i1
  let (from1, coin2) ←
    if fair
    then ok («from», coin1)
    else do
         let coin3 ← «from».m / 2#u64
         ok («from», coin3)
  let i2 ← lift (UScalar.cast .U128 value)
  let i3 ← lift (UScalar.cast .U128 «to»)
  let i4 ← lift (core.num.U128.wrapping_mul i2 i3)
  let i5 ← lift (UScalar.cast .U128 coin2)
  let i6 ← lift (core.num.U128.wrapping_add i4 i5)
  let (i7, _) ← draw.Modulus.divide from1 i6
  ok (value, i7)

/-- [frazil::draw::fold_q]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.fold_q_loop.body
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

/-- [frazil::draw::fold_q]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.fold_q_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sums1) => draw.fold_q_loop.body iter1 sums1)
    (iter, sums)

/-- [frazil::draw::fold_q]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.fold_q (sums : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len sums
  draw.fold_q_loop { start := 0#usize, «end» := i } sums

/-- [frazil::draw::fold_halves]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.fold_halves_loop.body
  (m : draw.Modulus) (half : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (low : Slice Std.U64) (high : Slice Std.U64) :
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
    let i6 ← draw.Modulus.reduce m both
    let s ← Slice.update low i i6
    let s1 ← Slice.update high i 0#u64
    ok (cont (iter1, s, s1))

/-- [frazil::draw::fold_halves]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.fold_halves_loop
  (iter : core.ops.range.Range Std.Usize) (m : draw.Modulus) (half : Std.Usize)
  (low : Slice Std.U64) (high : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, low1, high1) => draw.fold_halves_loop.body m half iter1 low1
      high1)
    (iter, low, high)

/-- [frazil::draw::fold_halves]:
    Source: 'frazil/src/draw.rs' -/
@[reducible]
def _root_.frazil.draw.fold_halves
  (m : draw.Modulus) (half : Std.Usize) (low : Slice Std.U64)
  (high : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  draw.fold_halves_loop { start := 0#usize, «end» := draw.N } m half low high

/-- [frazil::draw::by_place]: loop body 1:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.by_place_loop0_loop0.body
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

/-- [frazil::draw::by_place]: loop 1:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.by_place_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (lanes : Std.Usize)
  (sums : Slice Std.U64) (out : alloc.vec.Vec Std.U32) («from» : Std.Usize)
  (s : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => draw.by_place_loop0_loop0.body lanes sums «from» s
      iter1 out1)
    (iter, out)

/-- [frazil::draw::by_place]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.by_place_loop0.body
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
    let i ← Array.index_usize profile.PLACES 0#usize
    let len ← items.in_slot i lanes s
    let out1 ←
      draw.by_place_loop0_loop0 { start := 0#usize, «end» := len } lanes sums
        out «from» s
    let from1 ← «from» + len
    ok (cont (iter1, out1, from1))

/-- [frazil::draw::by_place]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.by_place_loop0
  (iter : core.ops.range.Range Std.Usize) (lanes : Std.Usize)
  (sums : Slice Std.U64) (out : alloc.vec.Vec Std.U32) («from» : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1, from1) => draw.by_place_loop0.body lanes sums iter1 out1
      from1)
    (iter, out, «from»)

/-- [frazil::draw::by_place]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.by_place
  (lanes : Std.Usize) (sums : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← Array.index_usize profile.PLACES 0#usize
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  draw.by_place_loop0 { start := 0#usize, «end» := lanes } lanes sums out
    0#usize

/-- [frazil::draw::narrow]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.narrow_loop.body
  (sums : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let i2 ← lift (UScalar.cast .U32 i1)
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [frazil::draw::narrow]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.narrow_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => draw.narrow_loop.body sums iter1 out1)
    (iter, out)

/-- [frazil::draw::narrow]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.narrow (sums : Slice Std.U64) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len sums
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len sums
  draw.narrow_loop { start := 0#usize, «end» := i1 } sums out

/-- [frazil::draw::reduce_large]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.reduce_large_loop.body
  (sums : Slice Std.U128) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let i2 ← seed_engine.large.reduce_long i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [frazil::draw::reduce_large]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.reduce_large_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U128)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => draw.reduce_large_loop.body sums iter1 out1)
    (iter, out)

/-- [frazil::draw::reduce_large]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.reduce_large
  (sums : Slice Std.U128) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len sums
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := Slice.len sums
  draw.reduce_large_loop { start := 0#usize, «end» := i1 } sums out

/-- [frazil::draw::reduce_all]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.reduce_all_loop.body
  (m : draw.Modulus) (sums : Slice Std.U128)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let i2 ← draw.Modulus.reduce m i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [frazil::draw::reduce_all]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.reduce_all_loop
  (iter : core.ops.range.Range Std.Usize) (m : draw.Modulus)
  (sums : Slice Std.U128) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => draw.reduce_all_loop.body m sums iter1 out1)
    (iter, out)

/-- [frazil::draw::reduce_all]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.reduce_all
  (m : draw.Modulus) (sums : Slice Std.U128) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len sums
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := Slice.len sums
  draw.reduce_all_loop { start := 0#usize, «end» := i1 } m sums out

/-- [frazil::draw::reduce_labels]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.reduce_labels_loop.body
  (m : draw.Modulus) (sums : Slice Std.U128)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let i2 ← draw.Modulus.reduce m i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let i3 ← lift (UScalar.cast .U32 i2)
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [frazil::draw::reduce_labels]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.reduce_labels_loop
  (iter : core.ops.range.Range Std.Usize) (m : draw.Modulus)
  (sums : Slice Std.U128) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => draw.reduce_labels_loop.body m sums iter1 out1)
    (iter, out)

/-- [frazil::draw::reduce_labels]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.reduce_labels
  (m : draw.Modulus) (sums : Slice Std.U128) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len sums
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len sums
  draw.reduce_labels_loop { start := 0#usize, «end» := i1 } m sums out

/-- [frazil::draw::lacks]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.lacks (set : Std.U32) (holder : Std.Usize) : Result Bool := do
  let i ← set >>> holder
  let i1 ← lift (i &&& 1#u32)
  ok (i1 = 0#u32)

/-- [frazil::draw::label]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.label (first : Std.Usize) (rank : Std.Usize) : Result Std.Usize := do
  let i ← first + sources.LABELS
  let i1 ← sources.LABEL_BLOCKS * rank
  i + i1

/-- [frazil::draw::lane_factor]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.lane_factor_loop.body
  (s : Std.Usize) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (above : Std.U32) (below : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U32)
    (Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some t =>
    if t != s
    then
      let i ← j + t
      let i1 ← i + 2#usize
      let i2 ← lift (UScalar.cast .U32 i1)
      let above1 ← mldsa.ring.mul above i2
      let i3 ← lift (UScalar.cast .U32 t)
      let i4 ← lift (UScalar.cast .U32 s)
      let i5 ← mldsa.ring.sub i3 i4
      let below1 ← mldsa.ring.mul below i5
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [frazil::draw::lane_factor]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.lane_factor_loop
  (iter : core.ops.range.Range Std.Usize) (s : Std.Usize) (j : Std.Usize)
  (above : Std.U32) (below : Std.U32) :
  Result (Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, above1, below1) => draw.lane_factor_loop.body s j iter1 above1
      below1)
    (iter, above, below)

/-- [frazil::draw::lane_factor]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.lane_factor
  (lanes : Std.Usize) (s : Std.Usize) (j : Std.Usize) : Result Std.U32 := do
  let (above, below) ←
    draw.lane_factor_loop { start := 0#usize, «end» := lanes } s j 1#u32 1#u32
  let i ← seed_engine.fq.inverse below
  mldsa.ring.mul above i

/-- [frazil::draw::{frazil::draw::Over}::new]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Over.new_loop.body
  (keys : seed_engine.keys.Keys) (p : profile.Profile)
  (iter : core.ops.range.Range Std.Usize) (q : alloc.vec.Vec sources.OverQ)
  (factors : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    sources.OverQ) × (alloc.vec.Vec Std.U32)) (seed_engine.keys.Keys ×
    (alloc.vec.Vec sources.OverQ) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys, q, factors))
  | some s =>
    let i ← s + 1#usize
    let oq ← sources.OverQ.new keys i
    let q1 ← alloc.vec.Vec.push q oq
    let i1 ← profile.Profile.lanes p
    let i2 ← draw.lane_factor i1 s keys.me
    let factors1 ← alloc.vec.Vec.push factors i2
    ok (cont (iter1, q1, factors1))

/-- [frazil::draw::{frazil::draw::Over}::new]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Over.new_loop
  (iter : core.ops.range.Range Std.Usize) (keys : seed_engine.keys.Keys)
  (p : profile.Profile) (q : alloc.vec.Vec sources.OverQ)
  (factors : alloc.vec.Vec Std.U32) :
  Result (seed_engine.keys.Keys × (alloc.vec.Vec sources.OverQ) ×
    (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, q1, factors1) => draw.Over.new_loop.body keys p iter1 q1
      factors1)
    (iter, q, factors)

/-- [frazil::draw::{frazil::draw::Over}::new]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Over.new
  (keys : seed_engine.keys.Keys) (p : profile.Profile) : Result draw.Over := do
  let oq ← sources.OverQ.new keys 0#usize
  let q ← alloc.vec.Vec.push (alloc.vec.Vec.new sources.OverQ) oq
  let factors ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U32) 1#u32
  let i ← profile.Profile.lanes p
  let (keys1, q1, factors1) ←
    draw.Over.new_loop { start := 0#usize, «end» := i } keys p q factors
  let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Two
  let m ←
    if b
    then do
         let om ← draw.OverM.new keys1 p
         ok (some om)
    else ok none
  let op ← sources.OverP.new keys1
  ok { q := q1, factors := factors1, p := op, m }

/-- [frazil::draw::{frazil::draw::Over}::q]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Over.impl.q_loop.body
  (self : draw.Over) (set : Std.U32) (iter : core.ops.range.Range Std.Usize)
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
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sources.OverQ)
        self.q s
    let i ← sources.OverQ.of oq set
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.factors s
    let i2 ← mldsa.ring.mul i i1
    let a ← Array.update out s i2
    ok (cont (iter1, a))

/-- [frazil::draw::{frazil::draw::Over}::q]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Over.impl.q_loop
  (iter : core.ops.range.Range Std.Usize) (self : draw.Over) (set : Std.U32)
  (out : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, out1) => draw.Over.impl.q_loop.body self set iter1 out1)
    (iter, out)

/-- [frazil::draw::{frazil::draw::Over}::q]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Over.impl.q
  (self : draw.Over) (set : Std.U32) (count : Std.Usize) :
  Result (Array Std.U32 16#usize)
  := do
  let out := Array.repeat 16#usize 0#u32
  draw.Over.impl.q_loop { start := 0#usize, «end» := count } self set out

/-- [frazil::draw::{frazil::draw::Over}::m]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Over.impl.m
  (self : draw.Over) (set : Std.U32) (p : Std.U64) : Result Std.U64 := do
  match self.m with
  | none => ok p
  | some «over» => draw.OverM.of «over» set

/-- [frazil::draw::{frazil::draw::Sums}::new]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Sums.new
  (p : profile.Profile) (turn : Std.Usize) (attempt : Std.Usize) :
  Result draw.Sums
  := do
  let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Two
  let two ← lift (UScalar.cast_fromBool .Usize b)
  let i ← sources.attempt attempt
  let v ←
    if two = 1#usize
    then
      do
      let i1 ← profile.Profile.garblers p turn attempt
      seed_engine.program.members i1
    else ok (alloc.vec.Vec.new Std.Usize)
  let i1 ← Array.index_usize profile.PLACES 0#usize
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 ← profile.Profile.bundles p
  let v2 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let s ← profile.Profile.small p
  let i3 ← s.m * draw.N
  let v3 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i3
  let v4 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 draw.N
  let v5 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 draw.N
  let i4 ← two * profile.GAMMA
  let v6 ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i4
  let i5 ← two * profile.GAMMA
  let v7 ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i5
  let i6 ← two * items.LABEL
  let i7 ← profile.Profile.impl.late p
  let i8 ← i7 + 1#usize
  let i9 ← i6 * i8
  let v8 ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i9
  let i10 ← two * items.LABEL
  let v9 ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i10
  ok
    {
      first := i,
      garblers := v,
      mask := v1,
      packed := v2,
      ring := v3,
      low := v4,
      high := v5,
      gamma := v6,
      scaled := v7,
      labels := { points := v8, own := v9 }
    }

/-- [frazil::draw::{frazil::draw::Sums}::runs]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Sums.runs_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.Usize) (set : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done runs)
  | some g =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v g
    let b ← draw.lacks set i1
    if b
    then
      let i2 ← draw.label i g
      let runs1 ← alloc.vec.Vec.push runs (i2, sources.LABEL_BLOCKS)
      ok (cont (iter1, runs1))
    else ok (cont (iter1, runs))

/-- [frazil::draw::{frazil::draw::Sums}::runs]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Sums.runs_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (set : Std.U32)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, runs1) => draw.Sums.runs_loop.body i v set iter1 runs1)
    (iter, runs)

/-- [frazil::draw::{frazil::draw::Sums}::runs]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Sums.runs
  (self : draw.Sums) (set : Std.U32) (blocks : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let runs1 ← alloc.vec.Vec.push runs (self.first, blocks)
  let i := alloc.vec.Vec.len self.garblers
  draw.Sums.runs_loop { start := 0#usize, «end» := i } self.first self.garblers
    set runs1

/-- [frazil::draw::{frazil::draw::Sums}::has]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Sums.has_loop.body
  (v : alloc.vec.Vec Std.Usize) (me : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v g
    ok (cont (iter1, out || (i = me)))

/-- [frazil::draw::{frazil::draw::Sums}::has]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Sums.has_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (me : Std.Usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => draw.Sums.has_loop.body v me iter1 out1)
    (iter, out)

/-- [frazil::draw::{frazil::draw::Sums}::has]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Sums.has (self : draw.Sums) (me : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len self.garblers
  draw.Sums.has_loop { start := 0#usize, «end» := i } self.garblers me false

/-- [frazil::draw::{frazil::draw::Kits}::new]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Kits.new_loop.body
  (p : profile.Profile) (slot : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (firsts : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done firsts)
  | some i =>
    let i1 ← p.slots * i
    let i2 ← i1 + slot
    let i3 ← sources.kit i2
    let firsts1 ← alloc.vec.Vec.push firsts i3
    ok (cont (iter1, firsts1))

/-- [frazil::draw::{frazil::draw::Kits}::new]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Kits.new_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (slot : Std.Usize) (firsts : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, firsts1) => draw.Kits.new_loop.body p slot iter1 firsts1)
    (iter, firsts)

/-- [frazil::draw::{frazil::draw::Kits}::new]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Kits.new
  (p : profile.Profile) (slot : Std.Usize) (count : Std.Usize) :
  Result draw.Kits
  := do
  let firsts := alloc.vec.Vec.with_capacity Std.Usize count
  let firsts1 ←
    draw.Kits.new_loop { start := 0#usize, «end» := count } p slot firsts
  let v ← alloc.vec.from_elem core.clone.CloneU128 0#u128 count
  let a := Array.repeat 8#usize 0#u32
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize core.clone.CloneU32) a
      count
  ok { firsts := firsts1, masks := v, scaled := v1 }

/-- [frazil::draw::{frazil::draw::Kits}::planes]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Kits.planes_loop.body
  (v : alloc.vec.Vec (Array Std.U32 8#usize)) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← k % count
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        8#usize)) v i
    let i1 ← k / count
    let i2 ← Array.index_usize a i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out k
    let i3 ← lift (UScalar.cast .U64 i2)
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [frazil::draw::{frazil::draw::Kits}::planes]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Kits.planes_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 8#usize)) (count : Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => draw.Kits.planes_loop.body v count iter1 out1)
    (iter, out)

/-- [frazil::draw::{frazil::draw::Kits}::planes]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Kits.planes
  (self : draw.Kits) (m : Std.Usize) : Result (alloc.vec.Vec Std.U64) := do
  let count := alloc.vec.Vec.len self.scaled
  let i ← m * count
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := alloc.vec.Vec.len out
  draw.Kits.planes_loop { start := 0#usize, «end» := i1 } self.scaled count out

/-- [frazil::draw::{frazil::draw::Slot}::new]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Slot.new_loop.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (i10 : Std.Usize) (slot : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec draw.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    draw.Sums)) (alloc.vec.Vec draw.Sums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i11 =>
    let i12 ← i3 * i11
    let i13 ← i12 + slot
    let s1 ←
      draw.Sums.new
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        } i10 i13
    let sums1 ← alloc.vec.Vec.push sums s1
    ok (cont (iter1, sums1))

/-- [frazil::draw::{frazil::draw::Slot}::new]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Slot.new_loop
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b : Bool) (s : profile.Seeds) (i7 : Std.Usize)
  (i8 : Std.U32) (b1 : Bool) (g : sealed.Guards) (i9 : Std.U8)
  (i10 : Std.Usize) (slot : Std.Usize) (sums : alloc.vec.Vec draw.Sums) :
  Result (alloc.vec.Vec draw.Sums)
  := do
  loop
    (fun (iter1, sums1) => draw.Slot.new_loop.body f i i1 i2 i3 a i4 r i5 i6 b
      s i7 i8 b1 g i9 i10 slot iter1 sums1)
    (iter, sums)

/-- [frazil::draw::{frazil::draw::Slot}::new]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Slot.new
  (keys : seed_engine.keys.Keys) (p : profile.Profile) (order : items.Order)
  (slot : Std.Usize) (blocks : Std.Usize) :
  Result draw.Slot
  := do
  let attempts ← items.in_slot order.attempts p.slots slot
  let i ← items.Order.made_kits order p
  let kits ← items.in_slot i p.slots slot
  let sums := alloc.vec.Vec.with_capacity draw.Sums attempts
  let sums1 ←
    draw.Slot.new_loop { start := 0#usize, «end» := attempts } p.form 
      p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late 
      p.seeds p.cheaters p.signers p.firm p.guards p.levers order.turn slot
      sums
  let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Two
  let owners ←
    if b
    then if slot = 0#usize
         then ok p.n
         else ok 0#usize
    else ok 0#usize
  let i1 ← 2#usize * blocks
  let i2 ← profile.Profile.impl.late p
  let i3 ← i2 + 1#usize
  let i4 ← items.LABEL * i3
  let i5 ← i1 + i4
  let i6 ← attempts * i5
  let i7 ← 2#usize * kits
  let i8 ← i6 + i7
  let i9 ← items.LABEL * owners
  let i10 ← i8 + i9
  let words ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i10
  let «over» ← draw.OverRing.new keys slot
  let kits1 ← draw.Kits.new p slot kits
  ok
    {
      «over»,
      sums := sums1,
      kits := kits1,
      owners,
      runs := (alloc.vec.Vec.new (Std.Usize × Std.Usize)),
      words
    }

/-- [frazil::draw::{frazil::draw::Slot}::list]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Slot.list_loop0.body
  (v : alloc.vec.Vec draw.Sums) (set : Std.U32) (blocks : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice draw.Sums) v i
    let v2 ← draw.Sums.runs s set blocks v1
    ok (cont (iter1, v2))

/-- [frazil::draw::{frazil::draw::Slot}::list]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Slot.list_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec draw.Sums)
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize)) (set : Std.U32)
  (blocks : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, v2) => draw.Slot.list_loop0.body v set blocks iter1 v2)
    (iter, v1)

/-- [frazil::draw::{frazil::draw::Slot}::list]: loop body 1:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Slot.list_loop1.body
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let v2 ← alloc.vec.Vec.push v1 (i1, 1#usize)
    ok (cont (iter1, v2))

/-- [frazil::draw::{frazil::draw::Slot}::list]: loop 1:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Slot.list_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, v2) => draw.Slot.list_loop1.body v iter1 v2)
    (iter, v1)

/-- [frazil::draw::{frazil::draw::Slot}::list]: loop body 2:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Slot.list_loop2.body
  (set : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let b ← draw.lacks set j
    if b
    then
      let i ← sources.step j
      let v1 ← alloc.vec.Vec.push v (i, sources.LABEL_BLOCKS)
      ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [frazil::draw::{frazil::draw::Slot}::list]: loop 2:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Slot.list_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (set : Std.U32) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, v1) => draw.Slot.list_loop2.body set iter1 v1)
    (iter, v)

/-- [frazil::draw::{frazil::draw::Slot}::list]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Slot.list
  (self : draw.Slot) (set : Std.U32) (blocks : Std.Usize) :
  Result draw.Slot
  := do
  let v ← alloc.vec.Vec.clear Global self.runs
  let i := alloc.vec.Vec.len self.sums
  let v1 ←
    draw.Slot.list_loop0 { start := 0#usize, «end» := i } self.sums v set
      blocks
  let i1 := alloc.vec.Vec.len self.kits.firsts
  let v2 ←
    draw.Slot.list_loop1 { start := 0#usize, «end» := i1 } self.kits.firsts v1
  let v3 ←
    draw.Slot.list_loop2 { start := 0#usize, «end» := self.owners } v2 set
  ok { self with runs := v3 }

/-- [frazil::draw::{frazil::draw::Slot}::planes]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Slot.planes_loop.body
  (v : alloc.vec.Vec draw.Sums) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← k / draw.N
    let i1 ← i % count
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice draw.Sums) v
        i1
    let i2 ← k / draw.N
    let i3 ← i2 / count
    let i4 ← draw.N * i3
    let i5 ← k % draw.N
    let i6 ← i4 + i5
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        s.ring i6
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out k
    let i8 ← lift (UScalar.cast .U64 i7)
    let out1 := index_mut_back i8
    ok (cont (iter1, out1))

/-- [frazil::draw::{frazil::draw::Slot}::planes]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Slot.planes_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec draw.Sums)
  (count : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => draw.Slot.planes_loop.body v count iter1 out1)
    (iter, out)

/-- [frazil::draw::{frazil::draw::Slot}::planes]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Slot.planes
  (self : draw.Slot) (m : Std.Usize) : Result (alloc.vec.Vec Std.U64) := do
  let count := alloc.vec.Vec.len self.sums
  let i ← m * draw.N
  let i1 ← i * count
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 := alloc.vec.Vec.len out
  draw.Slot.planes_loop { start := 0#usize, «end» := i2 } self.sums count out

/-- [frazil::draw::{impl core::ops::drop::Drop for frazil::draw::Task}::drop]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Task.Insts.CoreOpsDropDrop.drop
  (self : draw.Task) : Result draw.Task := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      2#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.x
  ok { self with x := v }

/-- Trait implementation: [frazil::draw::{impl core::ops::drop::Drop for frazil::draw::Task}]
    Source: 'frazil/src/draw.rs' -/
@[reducible]
def _root_.frazil.draw.Task.Insts.CoreOpsDropDrop : core.ops.drop.Drop draw.Task := {
  drop := draw.Task.Insts.CoreOpsDropDrop.drop
}

/-- [frazil::draw::{frazil::draw::Task}::new]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Task.new
  (keys : seed_engine.keys.Keys) (p : profile.Profile)
  (rid : Array Std.U8 64#usize) (fair : Bool) :
  Result draw.Task
  := do
  let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Two
  let (half, blocks) ←
    if b
    then ok (14#usize, sources.LABELS)
    else ok (25#usize, sources.R_COIN)
  let a ← sources.name rid
  let p1 ← seed_engine.pieces.Pieces.new keys a
  let i ← profile.Profile.modulus p
  let m ← draw.Modulus.new i
  let i1 ← seed_engine.large.P
  let m1 ← draw.Modulus.new i1
  let o ← draw.Over.new keys p
  let a1 := Array.repeat 2#usize 0#u32
  let i2 ← Array.index_usize profile.PLACES 0#usize
  let i3 ← i2 / 2#usize
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 2#usize core.clone.CloneU32) a1
      i3
  ok
    {
      p,
      me := keys.me,
      pieces := p1,
      fair,
      half,
      blocks,
      m,
      large := m1,
      «over» := o,
      x := v
    }

/-- [frazil::draw::{frazil::draw::Task}::weights]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Task.weights
  (self : draw.Task) (ring : draw.OverRing) (p : (Std.U32 × Std.U32))
  (count : Std.Usize) :
  Result draw.Weights
  := do
  let (set, signed) := p
  let p1 ← sources.OverP.of self.over.p set
  let mask ← seed_engine.gr.mask self.half
  let p2 ← if signed = set
           then ok p1
           else sources.OverP.of self.over.p signed
  let m ← draw.Over.impl.m self.over signed p2
  let i ← profile.Profile.ring self.p 0#usize
  let i1 ← seed_engine.large.P
  let i2 ← i1 >>> i
  let whole ← seed_engine.large.mul m i2
  let i3 ← lift (whole &&& mask)
  let i4 ← whole >>> self.half
  let i5 ← lift (m &&& mask)
  let i6 ← m >>> self.half
  let a ← draw.OverRing.of ring set
  let a1 ← draw.Over.impl.q self.over signed count
  ok
    {
      ring := a,
      q := a1,
      p := p1,
      m,
      halves := (Array.make 4#usize [ i3, i4, i5, i6 ])
    }

/-- [frazil::draw::{frazil::draw::Task}::add_mu]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Task.add_mu
  (self : draw.Task) («at» : Std.Usize) (words : Slice Std.U64)
  (w : draw.Weights) (sums : draw.Sums) :
  Result (draw.Task × draw.Sums)
  := do
  let i ← 1#u32 <<< 23#i32
  let i1 ← i - 1#u32
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.x)
  let s1 ← draw.split words i1 s
  let i2 ← 4#usize * sums.first
  let v := deref_mut_back s1
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s3 ← draw.mend_q self.pieces «at» i2 s2
  let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut sums.mask)
  let v1 := deref_mut_back1 s3
  let s5 := alloc.vec.Vec.deref v1
  let s6 ← core.slice.SliceArray.as_flattened s5
  let i3 ← Array.index_usize w.q 0#usize
  let s7 ← draw.add_scaled s4 s6 i3
  let (s8, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut sums.packed)
  let s9 := alloc.vec.Vec.deref v1
  let s10 ← core.slice.SliceArray.as_flattened s9
  let i4 ← profile.Profile.lanes self.p
  let s11 ← draw.add_lanes s8 s10 i4 w.q
  let v2 := deref_mut_back2 s7
  let v3 := deref_mut_back3 s11
  ok ({ self with x := v1 }, { sums with mask := v2, packed := v3 })

/-- [frazil::draw::{frazil::draw::Task}::add_r]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Task.add_r
  (self : draw.Task) (words : Slice Std.U64) (w : draw.Weights)
  (sums : draw.Sums) :
  Result (draw.Task × draw.Sums)
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.x)
  let s1 ← draw.split words core.num.U32.MAX s
  let v := deref_mut_back s1
  let s2 := alloc.vec.Vec.deref v
  let x ← core.slice.SliceArray.as_flattened s2
  let n ← profile.Profile.ring self.p 0#usize
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sums.ring)
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) x { «end» := draw.N }
  let s5 ← profile.Profile.small self.p
  let s6 ← draw.add_planes s3 s4 s5.m w.ring
  let b ←
    profile.Form.Insts.CoreCmpPartialEqForm.eq self.p.form profile.Form.Three
  if b
  then
    let (s7, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U64) sums.low { «end» := draw.N }
    let (s8, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U64) sums.high { «end» := draw.N }
    let s9 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) x
        { «end» := draw.N }
    let (s10, s11) ← draw.add_rounded s7 s8 s9 n w.halves
    let v1 := deref_mut_back1 s6
    let v2 := index_mut_back s10
    let v3 := index_mut_back1 s11
    ok ({ self with x := v }, { sums with ring := v1, low := v2, high := v3 })
  else
    let (s7, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U64) sums.low { «end» := draw.N }
    let (s8, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U64) sums.high { «end» := draw.N }
    let i ← 2#usize * draw.N
    let s9 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) x { «end» := i }
    let (s10, s11) ← draw.add_tossed s7 s8 s9 (n, self.m.m, self.fair) w.halves
    let v1 := deref_mut_back1 s6
    let v2 := index_mut_back s10
    let v3 := index_mut_back1 s11
    ok ({ self with x := v }, { sums with ring := v1, low := v2, high := v3 })

/-- [frazil::draw::{frazil::draw::Task}::add_gamma]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Task.add_gamma_loop.body
  (b : Bool) (m : draw.Modulus) (i : Std.U64) (i1 : Std.U64) (i2 : Std.U32)
  (i3 : Std.U64) (words : Slice Std.U64) (w : draw.Weights)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U128)
  (v1 : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128) × (alloc.vec.Vec Std.U128)) ((alloc.vec.Vec Std.U128) ×
    (alloc.vec.Vec Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some i4 =>
    let i5 ← Slice.index_usize words i4
    let i6 ← profile.GAMMA + i4
    let i7 ← Slice.index_usize words i6
    let (value, piece) ←
      draw.scale { m := i, room := i1, shift := i2, «over» := i3 } m.m i5 i7 b
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v i4
    let i9 ← lift (UScalar.cast .U128 value)
    let i10 ← lift (UScalar.cast .U128 w.p)
    let i11 ← lift (core.num.U128.wrapping_mul i9 i10)
    let i12 ← lift (core.num.U128.wrapping_add i8 i11)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        v i4
    let i13 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v1
        i4
    let i14 ← lift (core.num.U64.wrapping_mul piece w.m)
    let i15 ← lift (UScalar.cast .U128 i14)
    let i16 ← lift (core.num.U128.wrapping_add i13 i15)
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        v1 i4
    let v2 := index_mut_back1 i16
    let v3 := index_mut_back i12
    ok (cont (iter1, v3, v2))

/-- [frazil::draw::{frazil::draw::Task}::add_gamma]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Task.add_gamma_loop
  (iter : core.ops.range.Range Std.Usize) (b : Bool) (m : draw.Modulus)
  (i : Std.U64) (i1 : Std.U64) (i2 : Std.U32) (i3 : Std.U64)
  (words : Slice Std.U64) (w : draw.Weights) (v : alloc.vec.Vec Std.U128)
  (v1 : alloc.vec.Vec Std.U128) :
  Result ((alloc.vec.Vec Std.U128) × (alloc.vec.Vec Std.U128))
  := do
  loop
    (fun (iter1, v2, v3) => draw.Task.add_gamma_loop.body b m i i1 i2 i3 words
      w iter1 v2 v3)
    (iter, v, v1)

/-- [frazil::draw::{frazil::draw::Task}::add_gamma]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Task.add_gamma
  (self : draw.Task) («at» : Std.Usize) (words : Slice Std.U64)
  (w : draw.Weights) (sums : draw.Sums) :
  Result ((Slice Std.U64) × draw.Sums)
  := do
  let i ← sums.first + sources.GAMMA
  let words1 ← sources.mend self.pieces «at» i words self.large.room
  let (v, v1) ←
    draw.Task.add_gamma_loop { start := 0#usize, «end» := profile.GAMMA }
      self.fair self.m self.large.m self.large.room self.large.shift
      self.large.over words1 w sums.gamma sums.scaled
  ok (words1, { sums with gamma := v, scaled := v1 })

/-- [frazil::draw::{frazil::draw::Task}::add_label]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Task.add_label
  (self : draw.Task) («at» : Std.Usize)
  (t : (Std.Usize × Std.Usize × Std.Usize)) (x : Slice Std.U64) (w : Std.U64)
  (sums : draw.Labels) :
  Result ((Slice Std.U64) × draw.Labels)
  := do
  let (block, owner, rank) := t
  let x1 ← sources.mend self.pieces «at» block x self.m.room
  let i ← items.LABEL * rank
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U128) sums.points { start := i }
  let s1 ← draw.add_strings s x1 w
  if owner = self.me
  then
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums.own)
    let s3 ← draw.add_strings s2 x1 1#u64
    let v := index_mut_back s1
    let v1 := deref_mut_back s3
    ok (x1, { points := v, own := v1 })
  else let v := index_mut_back s1
       ok (x1, { sums with points := v })

/-- [frazil::draw::{frazil::draw::Task}::add_labels]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Task.add_labels_loop.body
  (self : draw.Task) («at» : Std.Usize) (set : Std.U32) (w : Std.U64)
  (i : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  («from» : Std.Usize) (l : draw.Labels) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    Std.Usize × draw.Labels) ((Slice Std.U64) × Std.Usize × draw.Labels))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (words, «from», l))
  | some g =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v g
    let b ← draw.lacks set i1
    if b
    then
      let i2 ← draw.label i g
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          g
      let i4 ← «from» + items.LABEL
      let (s, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) words
          { start := «from», «end» := i4 }
      let (s1, l1) ← draw.Task.add_label self «at» (i2, i3, g) s w l
      let from1 ← «from» + items.LABEL
      let words1 := index_mut_back s1
      ok (cont (iter1, words1, from1, l1))
    else ok (cont (iter1, words, «from», l))

/-- [frazil::draw::{frazil::draw::Task}::add_labels]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Task.add_labels_loop
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task) («at» : Std.Usize)
  (set : Std.U32) (words : Slice Std.U64) («from» : Std.Usize) (w : Std.U64)
  (i : Std.Usize) (v : alloc.vec.Vec Std.Usize) (l : draw.Labels) :
  Result ((Slice Std.U64) × Std.Usize × draw.Labels)
  := do
  loop
    (fun (iter1, words1, from1, l1) => draw.Task.add_labels_loop.body self «at»
      set w i v iter1 words1 from1 l1)
    (iter, words, «from», l)

/-- [frazil::draw::{frazil::draw::Task}::add_labels]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Task.add_labels
  (self : draw.Task) (p : (Std.Usize × Std.U32)) (words : Slice Std.U64)
  («from» : Std.Usize) (w : Std.U64) (sums : draw.Sums) :
  Result (Std.Usize × (Slice Std.U64) × draw.Sums)
  := do
  let («at», set) := p
  let i := alloc.vec.Vec.len sums.garblers
  let (words1, from1, l) ←
    draw.Task.add_labels_loop { start := 0#usize, «end» := i } self «at» set
      words «from» w sums.first sums.garblers sums.labels
  ok (from1, words1, { sums with labels := l })

/-- [frazil::draw::{frazil::draw::Task}::fold]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Task.fold
  (self : draw.Task) (sums : draw.Sums) : Result draw.Sums := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums.mask)
  let s1 ← draw.fold_q s
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sums.packed)
  let s3 ← draw.fold_q s2
  let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut sums.low)
  let (s5, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut sums.high)
  let (s6, s7) ← draw.fold_halves self.m self.half s4 s5
  let v := deref_mut_back s1
  let v1 := deref_mut_back1 s3
  let v2 := deref_mut_back2 s6
  let v3 := deref_mut_back3 s7
  ok { sums with mask := v, packed := v1, low := v2, high := v3 }

/-- [frazil::draw::{frazil::draw::Task}::add_attempt]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Task.add_attempt
  (self : draw.Task) (p : (Std.Usize × Std.U32)) (words : Slice Std.U64)
  («from» : Std.Usize) (w : draw.Weights) (sums : draw.Sums) :
  Result (Std.Usize × draw.Task × (Slice Std.U64) × draw.Sums)
  := do
  let («at», _) := p
  let i ← 2#usize * sources.R
  let r ← «from» + i
  let i1 ← 2#usize * self.blocks
  let «end» ← «from» + i1
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) words { start := «from», «end» := r }
  let (self1, sums1) ← draw.Task.add_mu self «at» s w sums
  let b ←
    profile.Form.Insts.CoreCmpPartialEqForm.eq self1.p.form profile.Form.Two
  let (self2, words1, sums2) ←
    if b
    then
      do
      let i2 ← 2#usize * sources.GAMMA
      let gamma ← «from» + i2
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) words
          { start := r, «end» := gamma }
      let (self3, sums3) ← draw.Task.add_r self1 s1 w sums1
      let (s2, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) words
          { start := gamma, «end» }
      let (s3, sums4) ← draw.Task.add_gamma self3 «at» s2 w sums3
      let words2 := index_mut_back s3
      ok (self3, words2, sums4)
    else
      do
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) words
          { start := r, «end» }
      let (self3, sums3) ← draw.Task.add_r self1 s1 w sums1
      ok (self3, words, sums3)
  let (next, words2, sums3) ←
    draw.Task.add_labels self2 p words1 «end» w.m sums2
  let i2 ← «at» + 1#usize
  let i3 ← draw.SPAN
  let b1 ← core.num.Usize.is_multiple_of i2 i3
  if b1
  then let sums4 ← draw.Task.fold self2 sums3
       ok (next, self2, words2, sums4)
  else ok (next, self2, words2, sums3)

/-- [frazil::draw::{frazil::draw::Task}::add_kit]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Task.add_kit_loop.body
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

/-- [frazil::draw::{frazil::draw::Task}::add_kit]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Task.add_kit_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 8#usize)
  (piece : Std.U64) (sum : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, sum1) => draw.Task.add_kit_loop.body a piece iter1 sum1)
    (iter, sum)

/-- [frazil::draw::{frazil::draw::Task}::add_kit]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Task.add_kit
  (self : draw.Task) («at» : Std.Usize) (pair : Slice Std.U64)
  (w : draw.Weights) (kits : draw.Kits) (i : Std.Usize) :
  Result ((Slice Std.U64) × draw.Kits)
  := do
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      kits.firsts i
  let pair1 ← sources.mend self.pieces «at» i1 pair self.m.room
  let i2 ← 1#u64 <<< profile.CIRCLE
  let i3 ← Slice.index_usize pair1 0#usize
  let i4 ← Slice.index_usize pair1 1#usize
  let (value, piece) ← draw.scale self.m i2 i3 i4 self.fair
  let i5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128)
      kits.masks i
  let i6 ← lift (UScalar.cast .U128 value)
  let i7 ← lift (UScalar.cast .U128 w.m)
  let i8 ← lift (core.num.U128.wrapping_mul i6 i7)
  let i9 ← lift (core.num.U128.wrapping_add i5 i8)
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
      kits.masks i
  let sum ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
      8#usize)) kits.scaled i
  let v := index_mut_back i9
  let sum1 ←
    draw.Task.add_kit_loop { start := 0#usize, «end» := 8#usize } w.ring piece
      sum
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      Std.U32 8#usize)) kits.scaled i
  let v1 := index_mut_back1 sum1
  ok (pair1, { kits with masks := v, scaled := v1 })

/-- [frazil::draw::{frazil::draw::Task}::add_set]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Task.add_set_loop0.body
  («at» : Std.Usize) (set : Std.U32) (w : draw.Weights)
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task)
  (v : alloc.vec.Vec draw.Sums) (v1 : alloc.vec.Vec Std.U64)
  («from» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Task ×
    (alloc.vec.Vec draw.Sums) × (alloc.vec.Vec Std.U64) × Std.Usize) (draw.Task
    × (alloc.vec.Vec draw.Sums) × (alloc.vec.Vec Std.U64) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, v, v1, «from»))
  | some i =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice draw.Sums)
        v i
    let (from1, self1, s2, s3) ←
      draw.Task.add_attempt self («at», set) s «from» w s1
    let v2 := index_mut_back s3
    let v3 := deref_mut_back s2
    ok (cont (iter1, self1, v2, v3, from1))

/-- [frazil::draw::{frazil::draw::Task}::add_set]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Task.add_set_loop0
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task) («at» : Std.Usize)
  (v : alloc.vec.Vec draw.Sums) (v1 : alloc.vec.Vec Std.U64) (set : Std.U32)
  (w : draw.Weights) («from» : Std.Usize) :
  Result (draw.Task × (alloc.vec.Vec draw.Sums) × (alloc.vec.Vec Std.U64) ×
    Std.Usize)
  := do
  loop
    (fun (iter1, self1, v2, v3, from1) => draw.Task.add_set_loop0.body «at» set
      w iter1 self1 v2 v3 from1)
    (iter, self, v, v1, «from»)

/-- [frazil::draw::{frazil::draw::Task}::add_set]: loop body 1:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Task.add_set_loop1.body
  (self : draw.Task) («at» : Std.Usize) (w : draw.Weights)
  (iter : core.ops.range.Range Std.Usize) (k : draw.Kits)
  (v : alloc.vec.Vec Std.U64) («from» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Kits ×
    (alloc.vec.Vec Std.U64) × Std.Usize) (draw.Kits × (alloc.vec.Vec Std.U64) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (k, v, «from»))
  | some i =>
    let i1 ← «from» + 2#usize
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) v { start := «from», «end» := i1 }
    let (s1, k1) ← draw.Task.add_kit self «at» s w k i
    let from1 ← «from» + 2#usize
    let v1 := index_mut_back s1
    ok (cont (iter1, k1, v1, from1))

/-- [frazil::draw::{frazil::draw::Task}::add_set]: loop 1:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Task.add_set_loop1
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task) («at» : Std.Usize)
  (k : draw.Kits) (v : alloc.vec.Vec Std.U64) (w : draw.Weights)
  («from» : Std.Usize) :
  Result (draw.Kits × (alloc.vec.Vec Std.U64) × Std.Usize)
  := do
  loop
    (fun (iter1, k1, v1, from1) => draw.Task.add_set_loop1.body self «at» w
      iter1 k1 v1 from1)
    (iter, k, v, «from»)

/-- [frazil::draw::{frazil::draw::Task}::add_set]: loop body 2:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Task.add_set_loop2.body
  (self : draw.Task) («at» : Std.Usize) (set : Std.U32) (w : draw.Weights)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (steps : draw.Labels) («from» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × draw.Labels × Std.Usize) ((alloc.vec.Vec Std.U64) ×
    draw.Labels))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, steps))
  | some j =>
    let b ← draw.lacks set j
    if b
    then
      let i ← sources.step j
      let i1 ← «from» + items.LABEL
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U64) v { start := «from», «end» := i1 }
      let (s1, steps1) ← draw.Task.add_label self «at» (i, j, j) s w.m steps
      let from1 ← «from» + items.LABEL
      let v1 := index_mut_back s1
      ok (cont (iter1, v1, steps1, from1))
    else ok (cont (iter1, v, steps, «from»))

/-- [frazil::draw::{frazil::draw::Task}::add_set]: loop 2:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Task.add_set_loop2
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task) («at» : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (steps : draw.Labels) (set : Std.U32)
  (w : draw.Weights) («from» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × draw.Labels)
  := do
  loop
    (fun (iter1, v1, steps1, from1) => draw.Task.add_set_loop2.body self «at»
      set w iter1 v1 steps1 from1)
    (iter, v, steps, «from»)

/-- [frazil::draw::{frazil::draw::Task}::add_set]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Task.add_set
  (self : draw.Task) (p : (seed_engine.keys.Keys × Std.Usize))
  (slot : draw.Slot) (steps : draw.Labels) :
  Result (draw.Task × draw.Slot × draw.Labels)
  := do
  let (keys, «at») := p
  let s ← seed_engine.pieces.Pieces.impl.sets self.pieces
  let set ← Slice.index_usize s «at»
  let b ← alloc.vec.Vec.is_empty Global slot.sums
  let count ←
    if b
    then ok 0#usize
    else do
         let i ← profile.Profile.lanes self.p
         i + 1#usize
  let i ← sources.form keys «at» set
  let w ← draw.Task.weights self slot.over (set, i) count
  let slot1 ← draw.Slot.list slot set self.blocks
  let s1 := alloc.vec.Vec.deref slot1.runs
  let (p1, v) ← seed_engine.pieces.Pieces.read self.pieces «at» s1 slot1.words
  let i1 := alloc.vec.Vec.len slot1.sums
  let (self1, v1, v2, «from») ←
    draw.Task.add_set_loop0 { start := 0#usize, «end» := i1 }
      { self with pieces := p1 } «at» slot1.sums v set w 0#usize
  let i2 := alloc.vec.Vec.len slot1.kits.firsts
  let (k, v3, from1) ←
    draw.Task.add_set_loop1 { start := 0#usize, «end» := i2 } self1 «at»
      slot1.kits v2 w «from»
  let (v4, steps1) ←
    draw.Task.add_set_loop2 { start := 0#usize, «end» := slot1.owners } self1
      «at» v3 steps set w from1
  ok (self1, { slot1 with sums := v1, kits := k, words := v4 }, steps1)

/-- [frazil::draw::{frazil::draw::Task}::finish]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Task.finish
  (self : draw.Task) (sums : draw.Sums) :
  Result (draw.OfAttempt × draw.Sums)
  := do
  let sums1 ← draw.Task.fold self sums
  let i ← profile.Profile.lanes self.p
  let s := alloc.vec.Vec.deref sums1.mask
  let v ← draw.by_place i s
  let s1 := alloc.vec.Vec.deref sums1.packed
  let v1 ← draw.narrow s1
  let s2 := alloc.vec.Vec.deref sums1.low
  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU64 s2
  let s3 := alloc.vec.Vec.deref sums1.gamma
  let v3 ← draw.reduce_large s3
  let s4 := alloc.vec.Vec.deref sums1.scaled
  let v4 ← draw.reduce_all self.m s4
  let s5 := alloc.vec.Vec.deref sums1.labels.points
  let v5 ← draw.reduce_labels self.m s5
  let b ← draw.Sums.has sums1 self.me
  let i1 ← lift (UScalar.cast_fromBool .Usize b)
  let i2 ← items.LABEL * i1
  let s6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U128)
      sums1.labels.own { «end» := i2 }
  let v6 ← draw.reduce_labels self.m s6
  ok
    ({
       mask := v,
       packed := v1,
       u := v2,
       gamma := v3,
       scaled := v4,
       labels := v5,
       own := v6
     }, sums1)

/-- [frazil::draw::{frazil::draw::Task}::slot]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Task.slot_loop0.body
  (keys : seed_engine.keys.Keys) (iter : core.ops.range.Range Std.Usize)
  (self : draw.Task) (slot : draw.Slot) (steps : draw.Labels) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Task × draw.Slot
    × draw.Labels) (draw.Task × draw.Slot × draw.Labels))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, slot, steps))
  | some «at» =>
    let (self1, slot1, steps1) ← draw.Task.add_set self (keys, «at») slot steps
    ok (cont (iter1, self1, slot1, steps1))

/-- [frazil::draw::{frazil::draw::Task}::slot]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Task.slot_loop0
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task) (slot : draw.Slot)
  (steps : draw.Labels) (keys : seed_engine.keys.Keys) :
  Result (draw.Task × draw.Slot × draw.Labels)
  := do
  loop
    (fun (iter1, self1, slot1, steps1) => draw.Task.slot_loop0.body keys iter1
      self1 slot1 steps1)
    (iter, self, slot, steps)

/-- [frazil::draw::{frazil::draw::Task}::slot]: loop body 1:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Task.slot_loop1.body
  (self : draw.Task) (s : Std.Usize) (slots : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec draw.Sums)
  (v1 : alloc.vec.Vec draw.OfAttempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    draw.Sums) × (alloc.vec.Vec draw.OfAttempt)) ((alloc.vec.Vec draw.Sums) ×
    (alloc.vec.Vec draw.OfAttempt)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some i =>
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice draw.Sums)
        v i
    let (oa, s2) ← draw.Task.finish self s1
    let i1 ← slots * i
    let i2 ← i1 + s
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        draw.OfAttempt) v1 i2
    let v2 := index_mut_back1 oa
    let v3 := index_mut_back s2
    ok (cont (iter1, v3, v2))

/-- [frazil::draw::{frazil::draw::Task}::slot]: loop 1:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Task.slot_loop1
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task) (s : Std.Usize)
  (v : alloc.vec.Vec draw.Sums) (v1 : alloc.vec.Vec draw.OfAttempt)
  (slots : Std.Usize) :
  Result ((alloc.vec.Vec draw.Sums) × (alloc.vec.Vec draw.OfAttempt))
  := do
  loop
    (fun (iter1, v2, v3) => draw.Task.slot_loop1.body self s slots iter1 v2 v3)
    (iter, v, v1)

/-- [frazil::draw::{frazil::draw::Task}::slot]: loop body 2:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.Task.slot_loop2.body
  (self : draw.Task) (s : Std.Usize) (v : alloc.vec.Vec Std.U128)
  (slots : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (draw.Task × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, v1))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v i
    let i2 ← draw.Modulus.reduce self.m i1
    let i3 ← slots * i
    let i4 ← i3 + s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v1 i4
    let v2 := index_mut_back i2
    ok (cont (iter1, v2))

/-- [frazil::draw::{frazil::draw::Task}::slot]: loop 2:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.Task.slot_loop2
  (iter : core.ops.range.Range Std.Usize) (self : draw.Task) (s : Std.Usize)
  (v : alloc.vec.Vec Std.U128) (v1 : alloc.vec.Vec Std.U64) (slots : Std.Usize)
  :
  Result (draw.Task × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v2) => draw.Task.slot_loop2.body self s v slots iter1 v2)
    (iter, v1)

/-- [frazil::draw::{frazil::draw::Task}::slot]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.Task.slot
  (self : draw.Task) (p : (seed_engine.keys.Keys × Std.Usize))
  (slot : draw.Slot) (steps : draw.Labels) (out : draw.Drawn) :
  Result (draw.Task × draw.Slot × draw.Labels × draw.Drawn)
  := do
  let (keys, s) := p
  let s1 ← profile.Profile.small self.p
  let i := alloc.vec.Vec.len slot.sums
  let i1 := alloc.vec.Vec.len slot.kits.firsts
  let i2 ← i + i1
  let i3 ←
    if i2 = 0#usize
    then ok 0#usize
    else
      do
      let s2 ← seed_engine.pieces.Pieces.impl.sets self.pieces
      ok (Slice.len s2)
  let (self1, slot1, steps1) ←
    draw.Task.slot_loop0 { start := 0#usize, «end» := i3 } self slot steps keys
  let v ← draw.Slot.planes slot1 s1.m
  let v1 ← alloc.vec.Vec.push out.r v
  let v2 ← draw.Kits.planes slot1.kits s1.m
  let v3 ← alloc.vec.Vec.push out.scaled v2
  let i4 := alloc.vec.Vec.len slot1.sums
  let (v4, v5) ←
    draw.Task.slot_loop1 { start := 0#usize, «end» := i4 } self1 s slot1.sums
      out.attempts self.p.slots
  let i5 := alloc.vec.Vec.len slot1.kits.masks
  let (self2, v6) ←
    draw.Task.slot_loop2 { start := 0#usize, «end» := i5 } self1 s
      slot1.kits.masks out.masks self.p.slots
  ok (self2, { slot1 with sums := v4 }, steps1,
    { out with attempts := v5, r := v1, masks := v6, scaled := v3 })

/-- [frazil::draw::batch]: loop body 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.batch_loop0.body
  (iter : core.ops.range.Range Std.Usize) (out : draw.Drawn) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Drawn)
    draw.Drawn)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let oa ← draw.OfAttempt.Insts.CoreDefaultDefault.default
    let v ← alloc.vec.Vec.push out.attempts oa
    ok (cont (iter1, { out with attempts := v }))

/-- [frazil::draw::batch]: loop 0:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.batch_loop0
  (iter : core.ops.range.Range Std.Usize) (out : draw.Drawn) :
  Result draw.Drawn
  := do
  loop
    (fun (iter1, out1) => draw.batch_loop0.body iter1 out1)
    (iter, out)

/-- [frazil::draw::batch]: loop body 1:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop_body]
def _root_.frazil.draw.batch_loop1.body
  (keys : seed_engine.keys.Keys) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b : Bool) (s : profile.Seeds) (i7 : Std.Usize)
  (i8 : Std.U32) (b1 : Bool) (g : sealed.Guards) (i9 : Std.U8)
  (i10 : Std.Usize) (i11 : Std.Usize) (i12 : Std.Usize) (b2 : Bool)
  (i13 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (task : draw.Task)
  (out : draw.Drawn) (steps : draw.Labels) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Task ×
    draw.Drawn × draw.Labels) (draw.Task × draw.Drawn × draw.Labels))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (task, out, steps))
  | some s1 =>
    let slot ←
      draw.Slot.new keys
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        }
        { attempts := i10, kits := i11, coins := i12, short := b2, turn := i13
        } s1 task.blocks
    let (task1, _, steps1, out1) ←
      draw.Task.slot task (keys, s1) slot steps out
    ok (cont (iter1, task1, out1, steps1))

/-- [frazil::draw::batch]: loop 1:
    Source: 'frazil/src/draw.rs' -/
@[rust_loop]
def _root_.frazil.draw.batch_loop1
  (iter : core.ops.range.Range Std.Usize) (keys : seed_engine.keys.Keys)
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (i10 : Std.Usize) (i11 : Std.Usize)
  (i12 : Std.Usize) (b2 : Bool) (i13 : Std.Usize) (task : draw.Task)
  (out : draw.Drawn) (steps : draw.Labels) :
  Result (draw.Task × draw.Drawn × draw.Labels)
  := do
  loop
    (fun (iter1, task1, out1, steps1) => draw.batch_loop1.body keys f i i1 i2
      i3 a i4 r i5 i6 b s i7 i8 b1 g i9 i10 i11 i12 b2 i13 iter1 task1 out1
      steps1)
    (iter, task, out, steps)

/-- [frazil::draw::batch]:
    Source: 'frazil/src/draw.rs' -/
def _root_.frazil.draw.batch
  (keys : seed_engine.keys.Keys) (p : profile.Profile) (order : items.Order)
  (rid : Array Std.U8 64#usize) (without : Std.U64) :
  Result draw.Drawn
  := do
  let i ← rule.FAIR_ROUNDING
  let b ← rule.holds without i
  let task ← draw.Task.new keys p rid b
  let out ← draw.Drawn.Insts.CoreDefaultDefault.default
  let b1 ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Two
  let two ← lift (UScalar.cast_fromBool .Usize b1)
  let out1 ← draw.batch_loop0 { start := 0#usize, «end» := order.attempts } out
  let i1 ← items.Order.made_kits order p
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 ← two * items.LABEL
  let i3 ← i2 * p.n
  let v1 ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i3
  let i4 ← two * items.LABEL
  let v2 ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i4
  let (task1, out2, steps) ←
    draw.batch_loop1 { start := 0#usize, «end» := p.slots } keys p.form 
      p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late 
      p.seeds p.cheaters p.signers p.firm p.guards p.levers order.attempts
      order.kits order.coins order.short order.turn task
      { out1 with masks := v } { points := v1, own := v2 }
  let s := alloc.vec.Vec.deref steps.points
  let v3 ← draw.reduce_labels task1.m s
  let s1 := alloc.vec.Vec.deref steps.own
  let v4 ← draw.reduce_labels task1.m s1
  ok { out2 with steps := v3, own_step := v4 }

end frazil
