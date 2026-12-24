-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedPieces.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::pieces::check::LANES]
    Source: 'rime-earned/src/pieces/check.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.pieces.check.LANES : Std.Usize := 8#usize

/-- [rime_earned::pieces::check::{impl core::clone::Clone for rime_earned::pieces::check::Entry}::clone]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.Entry.Insts.CoreCloneClone.clone
  (self : pieces.check.Entry) : Result pieces.check.Entry := do
  ok self

/-- Trait implementation: [rime_earned::pieces::check::{impl core::clone::Clone for rime_earned::pieces::check::Entry}]
    Source: 'rime-earned/src/pieces/check.rs' -/
@[reducible]
def _root_.rime_earned.pieces.check.Entry.Insts.CoreCloneClone : core.clone.Clone
  pieces.check.Entry := {
  clone := pieces.check.Entry.Insts.CoreCloneClone.clone
}

/-- [rime_earned::pieces::check::{impl zeroize::Zeroize for rime_earned::pieces::check::Entry}::zeroize]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.Entry.Insts.ZeroizeZeroize.zeroize
  (self : pieces.check.Entry) : Result pieces.check.Entry := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) self
  ok a

/-- Trait implementation: [rime_earned::pieces::check::{impl zeroize::Zeroize for rime_earned::pieces::check::Entry}]
    Source: 'rime-earned/src/pieces/check.rs' -/
@[reducible]
def _root_.rime_earned.pieces.check.Entry.Insts.ZeroizeZeroize : zeroize.Zeroize
  pieces.check.Entry := {
  zeroize := pieces.check.Entry.Insts.ZeroizeZeroize.zeroize
}

/-- [rime_earned::pieces::check::outside]: loop body 1:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.outside_loop0_loop0.body
  (x : Slice (Array Std.I32 256#usize)) (nb : Std.U32) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (any : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some j =>
    let a ← Slice.index_usize x l
    let i ← Array.index_usize a j
    let i1 ← 1#i32 <<< nb
    let i2 ← lift (core.num.I32.wrapping_add i i1)
    let i3 ← lift (IScalar.hcast .U32 i2)
    let i4 ← nb + 1#u32
    let i5 ← i3 >>> i4
    let any1 ← lift (any ||| i5)
    ok (cont (iter1, any1))

/-- [rime_earned::pieces::check::outside]: loop 1:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.outside_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (nb : Std.U32) (any : Std.U32) (l : Std.Usize) :
  Result Std.U32
  := do
  loop
    (fun (iter1, any1) => pieces.check.outside_loop0_loop0.body x nb l iter1
      any1)
    (iter, any)

/-- [rime_earned::pieces::check::outside]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.outside_loop0.body
  (x : Slice (Array Std.I32 256#usize)) (nb : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (any : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some l =>
    let any1 ←
      pieces.check.outside_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        x nb any l
    ok (cont (iter1, any1))

/-- [rime_earned::pieces::check::outside]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.outside_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (nb : Std.U32) (any : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, any1) => pieces.check.outside_loop0.body x nb iter1 any1)
    (iter, any)

/-- [rime_earned::pieces::check::outside]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.outside
  (x : Slice (Array Std.I32 256#usize)) (nb : Std.U32) : Result Std.U32 := do
  let i := Slice.len x
  pieces.check.outside_loop0 { start := 0#usize, «end» := i } x nb 0#u32

/-- [rime_earned::pieces::check::refused]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.refused
  (row : params.Row) (exact : Slice (Array Std.I64 256#usize))
  (x : Slice (Array Std.I32 256#usize)) :
  Result Std.U32
  := do
  let r1 ← row.x1 - 1#u64
  let r2 ← row.x2 - 1#u64
  let den ← params.Row.den row
  let l1 ← params.Row.l1 row
  let i ← row.a1 * r2
  let i1 ← lift (core.convert.num.FromU128U64.from i)
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.I64 256#usize)) exact { «end» := l1 }
  let i2 ← test.squares s
  let i3 ← lift (IScalar.hcast .U128 i2)
  let first ← lift (core.num.U128.wrapping_mul i1 i3)
  let i4 ← row.a2 * r1
  let i5 ← lift (core.convert.num.FromU128U64.from i4)
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I64
      256#usize)) exact { start := l1 }
  let i6 ← test.squares s1
  let i7 ← lift (IScalar.hcast .U128 i6)
  let second ← lift (core.num.U128.wrapping_mul i5 i7)
  let i8 ← lift (core.convert.num.FromU128U64.from row.nr)
  let i9 ← r1 * r2
  let i10 ← lift (core.convert.num.FromU128U64.from i9)
  let i11 ← i8 * i10
  let i12 ← den * den
  let i13 ← lift (core.convert.num.FromU128U64.from i12)
  let bound ← i11 * i13
  let i14 ← lift (core.num.U128.wrapping_add first second)
  let i15 ← lift (core.num.U128.wrapping_sub bound i14)
  let i16 ← i15 >>> 127#i32
  let «over» ← lift (UScalar.cast .U32 i16)
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.I32 256#usize)) x { «end» := l1 }
  let i17 ← pieces.check.outside s2 row.nb1
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I32
      256#usize)) x { start := l1 }
  let i18 ← pieces.check.outside s3 row.nb2
  let i19 ← lift (i17 ||| i18)
  ok (i19 ||| «over»)

/-- [rime_earned::pieces::check::lag]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.lag_loop0.body
  (p : Array Std.I32 256#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some a =>
    let i ← Array.index_usize p a
    let i1 ← lift (core.convert.num.FromI64I32.from i)
    let i2 ← a - j
    let i3 ← Array.index_usize p i2
    let i4 ← lift (core.convert.num.FromI64I32.from i3)
    let i5 ← lift (core.num.I64.wrapping_mul i1 i4)
    let sum1 ← lift (core.num.I64.wrapping_add sum i5)
    ok (cont (iter1, sum1))

/-- [rime_earned::pieces::check::lag]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.lag_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (j : Std.Usize) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => pieces.check.lag_loop0.body p j iter1 sum1)
    (iter, sum)

/-- [rime_earned::pieces::check::lag]: loop body 1:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.lag_loop1.body
  (p : Array Std.I32 256#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some a =>
    let i ← Array.index_usize p a
    let i1 ← lift (core.convert.num.FromI64I32.from i)
    let i2 ← 256#usize + a
    let i3 ← i2 - j
    let i4 ← Array.index_usize p i3
    let i5 ← lift (core.convert.num.FromI64I32.from i4)
    let i6 ← lift (core.num.I64.wrapping_mul i1 i5)
    let sum1 ← lift (core.num.I64.wrapping_sub sum i6)
    ok (cont (iter1, sum1))

/-- [rime_earned::pieces::check::lag]: loop 1:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.lag_loop1
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (j : Std.Usize) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => pieces.check.lag_loop1.body p j iter1 sum1)
    (iter, sum)

/-- [rime_earned::pieces::check::lag]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.lag
  (p : Array Std.I32 256#usize) (j : Std.Usize) : Result Std.I64 := do
  let sum ← pieces.check.lag_loop0 { start := j, «end» := 256#usize } p j 0#i64
  pieces.check.lag_loop1 { start := 0#usize, «end» := j } p j sum

/-- [rime_earned::pieces::check::add_gram]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.add_gram_loop.body
  (p : Array Std.I32 256#usize) (lane : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (gram : Slice (Array Std.I64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    8#usize))) (Slice (Array Std.I64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gram)
  | some j =>
    let a ← Slice.index_usize gram j
    let i ← Array.index_usize a lane
    let i1 ← pieces.check.lag p j
    let i2 ← lift (core.num.I64.wrapping_add i i1)
    let (a1, index_mut_back) ← Slice.index_mut_usize gram j
    let a2 ← Array.update a1 lane i2
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [rime_earned::pieces::check::add_gram]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.add_gram_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (gram : Slice (Array Std.I64 8#usize)) (lane : Std.Usize) :
  Result (Slice (Array Std.I64 8#usize))
  := do
  loop
    (fun (iter1, gram1) => pieces.check.add_gram_loop.body p lane iter1 gram1)
    (iter, gram)

/-- [rime_earned::pieces::check::add_gram]:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[reducible]
def _root_.rime_earned.pieces.check.add_gram
  (p : Array Std.I32 256#usize) (gram : Slice (Array Std.I64 8#usize))
  (lane : Std.Usize) :
  Result (Slice (Array Std.I64 8#usize))
  := do
  pieces.check.add_gram_loop
    { start := 0#usize, «end» := capped.spectrum.ROOTS } p gram lane

/-- [rime_earned::pieces::check::put_twice]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.put_twice_loop.body
  (p : Array Std.I32 256#usize) (lane : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (table : Slice pieces.check.Entry) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    pieces.check.Entry)) (Slice pieces.check.Entry))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some j =>
    let i ← Array.index_usize p j
    let i1 ← core.num.I32.wrapping_neg i
    let (e, index_mut_back) ← Slice.index_mut_usize table j
    let a ← Array.update e lane i1
    let i2 ← Array.index_usize p j
    let i3 ← 256#usize + j
    let table1 := index_mut_back a
    let (e1, index_mut_back1) ← Slice.index_mut_usize table1 i3
    let a1 ← Array.update e1 lane i2
    let s := index_mut_back1 a1
    ok (cont (iter1, s))

/-- [rime_earned::pieces::check::put_twice]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.put_twice_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (table : Slice pieces.check.Entry) (lane : Std.Usize) :
  Result (Slice pieces.check.Entry)
  := do
  loop
    (fun (iter1, table1) => pieces.check.put_twice_loop.body p lane iter1
      table1)
    (iter, table)

/-- [rime_earned::pieces::check::put_twice]:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[reducible]
def _root_.rime_earned.pieces.check.put_twice
  (p : Array Std.I32 256#usize) (table : Slice pieces.check.Entry)
  (lane : Std.Usize) :
  Result (Slice pieces.check.Entry)
  := do
  pieces.check.put_twice_loop { start := 0#usize, «end» := 256#usize } p table
    lane

/-- [rime_earned::pieces::check::norms]: loop body 1:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.norms_loop0_loop0.body
  (gram : Slice (Array Std.I64 8#usize)) (j : Std.Usize) (k : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    8#usize)) (Array Std.I64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some r =>
    let i ← Array.index_usize sum r
    let a ← Slice.index_usize gram j
    let i1 ← Array.index_usize a r
    let i2 ← lift (core.num.I64.wrapping_mul k i1)
    let i3 ← lift (core.num.I64.wrapping_add i i2)
    let a1 ← Array.update sum r i3
    ok (cont (iter1, a1))

/-- [rime_earned::pieces::check::norms]: loop 1:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.norms_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (gram : Slice (Array Std.I64 8#usize)) (sum : Array Std.I64 8#usize)
  (j : Std.Usize) (k : Std.I64) :
  Result (Array Std.I64 8#usize)
  := do
  loop
    (fun (iter1, sum1) => pieces.check.norms_loop0_loop0.body gram j k iter1
      sum1)
    (iter, sum)

/-- [rime_earned::pieces::check::norms]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.norms_loop0.body
  (auto : Array Std.I32 128#usize) (gram : Slice (Array Std.I64 8#usize))
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    8#usize)) (Array Std.I64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Array.index_usize auto j
    let i1 ← lift (core.convert.num.FromI64I32.from i)
    let i2 ← lift (core.convert.num.FromUsizeBool.from (j > 0#usize))
    let k ← i1 <<< i2
    let sum1 ←
      pieces.check.norms_loop0_loop0
        { start := 0#usize, «end» := pieces.check.LANES } gram sum j k
    ok (cont (iter1, sum1))

/-- [rime_earned::pieces::check::norms]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.norms_loop0
  (iter : core.ops.range.Range Std.Usize) (auto : Array Std.I32 128#usize)
  (gram : Slice (Array Std.I64 8#usize)) (sum : Array Std.I64 8#usize) :
  Result (Array Std.I64 8#usize)
  := do
  loop
    (fun (iter1, sum1) => pieces.check.norms_loop0.body auto gram iter1 sum1)
    (iter, sum)

/-- [rime_earned::pieces::check::norms]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.norms
  (auto : Array Std.I32 128#usize) (gram : Slice (Array Std.I64 8#usize)) :
  Result (Array Std.I64 8#usize)
  := do
  let gram1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.I64 8#usize)) gram { «end» := capped.spectrum.ROOTS }
  let sum := Array.repeat 8#usize 0#i64
  pieces.check.norms_loop0 { start := 0#usize, «end» := capped.spectrum.ROOTS }
    auto gram1 sum

/-- [rime_earned::pieces::check::add_lanes]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.add_lanes_loop.body
  (x : Array Std.I32 8#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.I32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    8#usize)) (Array Std.I32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some r =>
    let i ← Array.index_usize sum r
    let i1 ← Array.index_usize x r
    let i2 ← lift (core.num.I32.wrapping_add i i1)
    let a ← Array.update sum r i2
    ok (cont (iter1, a))

/-- [rime_earned::pieces::check::add_lanes]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.add_lanes_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I32 8#usize)
  (x : Array Std.I32 8#usize) :
  Result (Array Std.I32 8#usize)
  := do
  loop
    (fun (iter1, sum1) => pieces.check.add_lanes_loop.body x iter1 sum1)
    (iter, sum)

/-- [rime_earned::pieces::check::add_lanes]:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[reducible]
def _root_.rime_earned.pieces.check.add_lanes
  (sum : Array Std.I32 8#usize) (x : Array Std.I32 8#usize) :
  Result (Array Std.I32 8#usize)
  := do
  pieces.check.add_lanes_loop { start := 0#usize, «end» := pieces.check.LANES }
    sum x

/-- [rime_earned::pieces::check::gather]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.gather_loop.body
  (back : Slice Std.U8) (w0 : Slice pieces.check.Entry)
  (w1 : Slice pieces.check.Entry) (w2 : Slice pieces.check.Entry)
  (w3 : Slice pieces.check.Entry) (iter : core.ops.range.Range Std.Usize)
  (s0 : Array Std.I32 8#usize) (s1 : Array Std.I32 8#usize)
  (s2 : Array Std.I32 8#usize) (s3 : Array Std.I32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    8#usize) × (Array Std.I32 8#usize) × (Array Std.I32 8#usize) × (Array
    Std.I32 8#usize)) ((Array Std.I32 8#usize) × (Array Std.I32 8#usize) ×
    (Array Std.I32 8#usize) × (Array Std.I32 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s0, s1, s2, s3))
  | some a =>
    let i ← Slice.index_usize back a
    let «at» ← lift (core.convert.num.FromUsizeU8.from i)
    let e ← Slice.index_usize w0 «at»
    let s01 ← pieces.check.add_lanes s0 e
    let e1 ← Slice.index_usize w1 «at»
    let s11 ← pieces.check.add_lanes s1 e1
    let e2 ← Slice.index_usize w2 «at»
    let s21 ← pieces.check.add_lanes s2 e2
    let e3 ← Slice.index_usize w3 «at»
    let s31 ← pieces.check.add_lanes s3 e3
    ok (cont (iter1, s01, s11, s21, s31))

/-- [rime_earned::pieces::check::gather]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.gather_loop
  (iter : core.ops.range.Range Std.Usize) (back : Slice Std.U8)
  (w0 : Slice pieces.check.Entry) (w1 : Slice pieces.check.Entry)
  (w2 : Slice pieces.check.Entry) (w3 : Slice pieces.check.Entry)
  (s0 : Array Std.I32 8#usize) (s1 : Array Std.I32 8#usize)
  (s2 : Array Std.I32 8#usize) (s3 : Array Std.I32 8#usize) :
  Result ((Array Std.I32 8#usize) × (Array Std.I32 8#usize) × (Array Std.I32
    8#usize) × (Array Std.I32 8#usize))
  := do
  loop
    (fun (iter1, s01, s11, s21, s31) => pieces.check.gather_loop.body back w0
      w1 w2 w3 iter1 s01 s11 s21 s31)
    (iter, s0, s1, s2, s3)

/-- [rime_earned::pieces::check::gather]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.gather
  (table : Slice pieces.check.Entry) (p : Array Std.Usize 4#usize)
  (back : Slice Std.U8) :
  Result (Array (Array Std.I32 8#usize) 4#usize)
  := do
  let i ← Array.index_usize p 0#usize
  let i1 ← i + 1#usize
  let i2 ← Array.index_usize p 0#usize
  let i3 ← i2 + 257#usize
  let w0 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      pieces.check.Entry) table { start := i1, «end» := i3 }
  let i4 ← Array.index_usize p 1#usize
  let i5 ← i4 + 1#usize
  let i6 ← Array.index_usize p 1#usize
  let i7 ← i6 + 257#usize
  let w1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      pieces.check.Entry) table { start := i5, «end» := i7 }
  let i8 ← Array.index_usize p 2#usize
  let i9 ← i8 + 1#usize
  let i10 ← Array.index_usize p 2#usize
  let i11 ← i10 + 257#usize
  let w2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      pieces.check.Entry) table { start := i9, «end» := i11 }
  let i12 ← Array.index_usize p 3#usize
  let i13 ← i12 + 1#usize
  let i14 ← Array.index_usize p 3#usize
  let i15 ← i14 + 257#usize
  let w3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      pieces.check.Entry) table { start := i13, «end» := i15 }
  let s0 := Array.repeat 8#usize 0#i32
  let s1 := Array.repeat 8#usize 0#i32
  let s2 := Array.repeat 8#usize 0#i32
  let s3 := Array.repeat 8#usize 0#i32
  let i16 := Slice.len back
  let (s01, s11, s21, s31) ←
    pieces.check.gather_loop { start := 0#usize, «end» := i16 } back w0 w1 w2
      w3 s0 s1 s2 s3
  ok (Array.make 4#usize [ s01, s11, s21, s31 ])

/-- [rime_earned::pieces::check::add_square]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.add_square_loop.body
  (up : Array Std.I32 8#usize) (down : Array Std.I32 8#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    8#usize)) (Array Std.I64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some r =>
    let i ← Array.index_usize up r
    let i1 ← Array.index_usize down r
    let i2 ← lift (core.num.I32.wrapping_sub i i1)
    let w ← lift (core.convert.num.FromI64I32.from i2)
    let i3 ← Array.index_usize sum r
    let i4 ← lift (core.num.I64.wrapping_mul w w)
    let i5 ← lift (core.num.I64.wrapping_add i3 i4)
    let a ← Array.update sum r i5
    ok (cont (iter1, a))

/-- [rime_earned::pieces::check::add_square]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.add_square_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I64 8#usize)
  (up : Array Std.I32 8#usize) (down : Array Std.I32 8#usize) :
  Result (Array Std.I64 8#usize)
  := do
  loop
    (fun (iter1, sum1) => pieces.check.add_square_loop.body up down iter1 sum1)
    (iter, sum)

/-- [rime_earned::pieces::check::add_square]:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[reducible]
def _root_.rime_earned.pieces.check.add_square
  (sum : Array Std.I64 8#usize) (up : Array Std.I32 8#usize)
  (down : Array Std.I32 8#usize) :
  Result (Array Std.I64 8#usize)
  := do
  pieces.check.add_square_loop
    { start := 0#usize, «end» := pieces.check.LANES } sum up down

/-- [rime_earned::pieces::check::places_of]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.places_of_loop.body
  (i : Std.Usize) (a : Array Std.U8 64#usize) (a1 : Array Std.I16 512#usize)
  (sign : Std.I16) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a2 =>
    let i1 ← capped.spectrum.Sparse.sign { len := i, «at» := a, back := a1 } a2
    if i1 = sign
    then
      let i2 ← Array.index_usize a a2
      let i3 ← 255#u8 - i2
      let out1 ← alloc.vec.Vec.push out i3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_earned::pieces::check::places_of]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.places_of_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.I16 512#usize) (sign : Std.I16)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => pieces.check.places_of_loop.body i a a1 sign iter1
      out1)
    (iter, out)

/-- [rime_earned::pieces::check::places_of]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.places_of
  (c : capped.spectrum.Sparse) (sign : Std.I16) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U8 c.len
  pieces.check.places_of_loop { start := 0#usize, «end» := c.len } c.len 
    c.at c.back sign out

/-- [rime_earned::pieces::check::pairs_of]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.pairs_of_loop.body
  (found : Slice samples.Sample) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec pieces.check.Pair) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pieces.check.Pair)) (alloc.vec.Vec pieces.check.Pair))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let x ← Slice.index_usize found a
    let v ← pieces.check.places_of x.c 1#i16
    let v1 ← pieces.check.places_of x.c (-1)#i16
    let out1 ←
      alloc.vec.Vec.push out
        ({ plus := v, minus := v1, auto := x.auto, sets := x.sets } :
        pieces.check.Pair)
    ok (cont (iter1, out1))

/-- [rime_earned::pieces::check::pairs_of]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.pairs_of_loop
  (iter : core.ops.range.Range Std.Usize) (found : Slice samples.Sample)
  (out : alloc.vec.Vec pieces.check.Pair) :
  Result (alloc.vec.Vec pieces.check.Pair)
  := do
  loop
    (fun (iter1, out1) => pieces.check.pairs_of_loop.body found iter1 out1)
    (iter, out)

/-- [rime_earned::pieces::check::pairs_of]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.pairs_of
  (found : Slice samples.Sample) :
  Result (alloc.vec.Vec pieces.check.Pair)
  := do
  let i := Slice.len found
  let out := alloc.vec.Vec.with_capacity pieces.check.Pair i
  let i1 := Slice.len found
  pieces.check.pairs_of_loop { start := 0#usize, «end» := i1 } found out

/-- [rime_earned::pieces::check::add_refined]: loop body 1:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.add_refined_loop0_loop0.body
  (up : Array (Array Std.I32 8#usize) 4#usize)
  (down : Array (Array Std.I32 8#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    8#usize)) (Array Std.I64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let a ← Array.index_usize up k
    let a1 ← Array.index_usize down k
    let sum1 ← pieces.check.add_square sum a a1
    ok (cont (iter1, sum1))

/-- [rime_earned::pieces::check::add_refined]: loop 1:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.add_refined_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I64 8#usize)
  (up : Array (Array Std.I32 8#usize) 4#usize)
  (down : Array (Array Std.I32 8#usize) 4#usize) :
  Result (Array Std.I64 8#usize)
  := do
  loop
    (fun (iter1, sum1) => pieces.check.add_refined_loop0_loop0.body up down
      iter1 sum1)
    (iter, sum)

/-- [rime_earned::pieces::check::add_refined]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.add_refined_loop0.body
  (table : Slice pieces.check.Entry) (x : pieces.check.Pair)
  (set : Slice Std.U8) (last : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    8#usize)) (Array Std.I64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some group1 =>
    let n ← 4#usize * group1
    let i ← Slice.index_usize set n
    let p0 ← lift (core.convert.num.FromUsizeU8.from i)
    let i1 ← n + 1#usize
    let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize last i1
    let i3 ← Slice.index_usize set i2
    let p1 ← lift (core.convert.num.FromUsizeU8.from i3)
    let i4 ← n + 2#usize
    let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize last i4
    let i6 ← Slice.index_usize set i5
    let i7 ← lift (core.convert.num.FromUsizeU8.from i6)
    let i8 ← n + 3#usize
    let i9 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize last i8
    let i10 ← Slice.index_usize set i9
    let i11 ← lift (core.convert.num.FromUsizeU8.from i10)
    let s := alloc.vec.Vec.deref x.plus
    let up ←
      pieces.check.gather table (Array.make 4#usize [ p0, p1, i7, i11 ]) s
    let s1 := alloc.vec.Vec.deref x.minus
    let down ←
      pieces.check.gather table (Array.make 4#usize [ p0, p1, i7, i11 ]) s1
    let i12 ← last + 1#usize
    let i13 ← i12 - n
    let i14 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i13 4#usize
    let sum1 ←
      pieces.check.add_refined_loop0_loop0 { start := 0#usize, «end» := i14 }
        sum up down
    ok (cont (iter1, sum1))

/-- [rime_earned::pieces::check::add_refined]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.add_refined_loop0
  (iter : core.ops.range.Range Std.Usize) (table : Slice pieces.check.Entry)
  (x : pieces.check.Pair) (set : Slice Std.U8) (sum : Array Std.I64 8#usize)
  (last : Std.Usize) :
  Result (Array Std.I64 8#usize)
  := do
  loop
    (fun (iter1, sum1) => pieces.check.add_refined_loop0.body table x set last
      iter1 sum1)
    (iter, sum)

/-- [rime_earned::pieces::check::add_refined]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.add_refined
  (table : Slice pieces.check.Entry) (x : pieces.check.Pair)
  (set : Slice Std.U8) (sum : Array Std.I64 8#usize) :
  Result (Array Std.I64 8#usize)
  := do
  let i := Slice.len set
  let last ← i - 1#usize
  let i1 := Slice.len set
  let i2 ← core.num.Usize.div_ceil i1 4#usize
  pieces.check.add_refined_loop0 { start := 0#usize, «end» := i2 } table x set
    sum last

/-- [rime_earned::pieces::check::add_row]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.add_row_loop.body
  (table : Slice pieces.check.Entry) (pairs : Slice pieces.check.Pair)
  (m : Std.Usize) (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.I64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    8#usize))) (Slice (Array Std.I64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some a =>
    let p ← Slice.index_usize pairs a
    let p1 ← Slice.index_usize pairs a
    let i ← m * s
    let i1 ← s + 1#usize
    let i2 ← m * i1
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) p1.sets
        { start := i, «end» := i2 }
    let (a1, index_mut_back) ← Slice.index_mut_usize sums a
    let a2 ← pieces.check.add_refined table p s1 a1
    let s2 := index_mut_back a2
    ok (cont (iter1, s2))

/-- [rime_earned::pieces::check::add_row]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.add_row_loop
  (iter : core.ops.range.Range Std.Usize) (table : Slice pieces.check.Entry)
  (pairs : Slice pieces.check.Pair) (m : Std.Usize) (s : Std.Usize)
  (sums : Slice (Array Std.I64 8#usize)) :
  Result (Slice (Array Std.I64 8#usize))
  := do
  loop
    (fun (iter1, sums1) => pieces.check.add_row_loop.body table pairs m s iter1
      sums1)
    (iter, sums)

/-- [rime_earned::pieces::check::add_row]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.add_row
  (table : Slice pieces.check.Entry) (pairs : Slice pieces.check.Pair)
  (m : Std.Usize) (s : Std.Usize) (sums : Slice (Array Std.I64 8#usize)) :
  Result (Slice (Array Std.I64 8#usize))
  := do
  let i := Slice.len pairs
  pieces.check.add_row_loop { start := 0#usize, «end» := i } table pairs m s
    sums

/-- [rime_earned::pieces::check::raise_all]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.raise_all_loop.body
  (count : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (hits : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hits)
  | some z =>
    let i ← Slice.index_usize hits z
    let i1 ← lift (core.num.U64.wrapping_add i count)
    let s ← Slice.update hits z i1
    ok (cont (iter1, s))

/-- [rime_earned::pieces::check::raise_all]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.raise_all_loop
  (iter : core.ops.range.Range Std.Usize) (hits : Slice Std.U64)
  (count : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, hits1) => pieces.check.raise_all_loop.body count iter1 hits1)
    (iter, hits)

/-- [rime_earned::pieces::check::raise_all]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.raise_all
  (hits : Slice Std.U64) (count : Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len hits
  pieces.check.raise_all_loop { start := 0#usize, «end» := i } hits count

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::empty]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.Sampled.empty
  (row : params.Row) (key : Array Std.U8 32#usize)
  (label : Array Std.U8 64#usize) (rests : Std.Usize) :
  Result pieces.check.Sampled
  := do
  massert (row.nb2 <= 15#u32)
  massert (row.m <= params.MOST_M)
  let blocks ← core.num.Usize.div_ceil rests pieces.check.LANES
  let r ← params.Row.Insts.CoreCloneClone.clone row
  let s ← lift (Array.to_slice key)
  let w ← capped.wipe.cut 32#usize s 0#usize
  let w1 ←
    capped.wipe.Wiped.new (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) 0#u32
  let a := Array.repeat 8#usize 0#i64
  let i ← 3#usize * capped.spectrum.ROOTS
  let i1 ← i * blocks
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize core.clone.CloneI64) a
      i1
  let w2 ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 8#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) v
  let a1 := Array.repeat 8#usize 0#i32
  let i2 ← params.Row.scored row
  let i3 ← 512#usize * i2
  let i4 ← i3 * blocks
  let v1 ← alloc.vec.from_elem pieces.check.Entry.Insts.CoreCloneClone a1 i4
  let w3 ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pieces.check.Entry.Insts.ZeroizeZeroize) v1
  ok { row := r, key := w, label, rests, bad := w1, gram := w2, two := w3 }

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::put]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.Sampled.put_loop0.body
  (v : alloc.vec.Vec (Array Std.I32 256#usize)) (lane : Std.Usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 8#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 8#usize)))) (capped.wipe.Wiped (alloc.vec.Vec
    (Array Std.I64 8#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v l
    let i ← «at» + capped.spectrum.ROOTS
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I64 8#usize)) w { start := «at», «end» := i }
    let s1 ← pieces.check.add_gram a s lane
    let v1 := index_mut_back s1
    ok (cont (iter1, v1))

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::put]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.Sampled.put_loop0
  (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 8#usize)))
  (v : alloc.vec.Vec (Array Std.I32 256#usize)) (lane : Std.Usize)
  («at» : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 8#usize)))
  := do
  loop
    (fun (iter1, w1) => pieces.check.Sampled.put_loop0.body v lane «at» iter1
      w1)
    (iter, w)

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::put]: loop body 1:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.Sampled.put_loop1.body
  (v : alloc.vec.Vec (Array Std.I32 256#usize)) (block : Std.Usize)
  (lane : Std.Usize) («at» : Std.Usize) (l1 : Std.Usize) (scored : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.I64 8#usize))
  (w : capped.wipe.Wiped (alloc.vec.Vec pieces.check.Entry)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 8#usize)) × (capped.wipe.Wiped (alloc.vec.Vec pieces.check.Entry)))
    ((alloc.vec.Vec (Array Std.I64 8#usize)) × (capped.wipe.Wiped
    (alloc.vec.Vec pieces.check.Entry))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, w))
  | some l =>
    let i ← scored * block
    let i1 ← i + l
    let «from» ← 512#usize * i1
    let i2 ← l1 + 1#usize
    let i3 ← i2 + l
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v i3
    let i4 ← 2#usize * capped.spectrum.ROOTS
    let i5 ← «at» + i4
    let i6 ← 3#usize * capped.spectrum.ROOTS
    let i7 ← «at» + i6
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I64 8#usize)) v1 { start := i5, «end» := i7 }
    let s1 ← pieces.check.add_gram a s lane
    let i8 ← l1 + 1#usize
    let i9 ← i8 + l
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v i9
    let i10 ← «from» + 512#usize
    let (s2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        pieces.check.Entry) w { start := «from», «end» := i10 }
    let s3 ← pieces.check.put_twice a1 s2 lane
    let v2 := index_mut_back1 s3
    let v3 := index_mut_back s1
    ok (cont (iter1, v3, v2))

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::put]: loop 1:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.Sampled.put_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I64 8#usize))
  (w : capped.wipe.Wiped (alloc.vec.Vec pieces.check.Entry))
  (v1 : alloc.vec.Vec (Array Std.I32 256#usize)) (block : Std.Usize)
  (lane : Std.Usize) («at» : Std.Usize) (l1 : Std.Usize) (scored : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.I64 8#usize)) × (capped.wipe.Wiped
    (alloc.vec.Vec pieces.check.Entry)))
  := do
  loop
    (fun (iter1, v2, w1) => pieces.check.Sampled.put_loop1.body v1 block lane
      «at» l1 scored iter1 v2 w1)
    (iter, v, w)

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::put]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.Sampled.put
  (self : pieces.check.Sampled) (a : Std.Usize)
  (exact : Slice (Array Std.I64 256#usize)) :
  Result pieces.check.Sampled
  := do
  let x ← pieces.shares.rounded self.row exact
  let block ← a / pieces.check.LANES
  let lane ← a % pieces.check.LANES
  let s := alloc.vec.Vec.deref x
  let i ← pieces.check.refused self.row exact s
  let i1 := self.bad
  let i2 ← lift (i1 ||| i)
  let i3 ← 3#usize * capped.spectrum.ROOTS
  let «at» ← i3 * block
  let l1 ← params.Row.l1 self.row
  let scored ← params.Row.scored self.row
  let w ←
    pieces.check.Sampled.put_loop0 { start := 0#usize, «end» := l1 } 
      self.gram x lane «at»
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
      256#usize)) x l1
  let i4 ← «at» + capped.spectrum.ROOTS
  let i5 ← 2#usize * capped.spectrum.ROOTS
  let i6 ← «at» + i5
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice (Array
      Std.I64 8#usize)) w { start := i4, «end» := i6 }
  let s2 ← pieces.check.add_gram a1 s1 lane
  let v := index_mut_back s2
  let (v1, w1) ←
    pieces.check.Sampled.put_loop1 { start := 0#usize, «end» := scored } v
      self.two x block lane «at» l1 scored
  ok { self with bad := i2, gram := v1, two := w1 }

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::new]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.Sampled.new_loop.body
  (row : params.Row) (shares : pieces.shares.Shares)
  (sets : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (s : pieces.check.Sampled) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pieces.check.Sampled)
    pieces.check.Sampled)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) sets
        a
    let (f, _) ← pieces.shares.Shares.sums shares row i
    let v := f.rest
    let s1 := alloc.vec.Vec.deref v
    let s2 ← pieces.check.Sampled.put s a s1
    ok (cont (iter1, s2))

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::new]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.Sampled.new_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (shares : pieces.shares.Shares) (sets : alloc.vec.Vec Std.U64)
  (s : pieces.check.Sampled) :
  Result pieces.check.Sampled
  := do
  loop
    (fun (iter1, s1) => pieces.check.Sampled.new_loop.body row shares sets
      iter1 s1)
    (iter, s)

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::new]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.Sampled.new
  (row : params.Row) (gid : Array Std.U8 64#usize) (i : Std.U16)
  (shares : pieces.shares.Shares) :
  Result pieces.check.Sampled
  := do
  let sets ← pieces.family.quorums row i
  let a ← pieces.shares.Shares.impl.own shares
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 99#u8, 104#u8, 101#u8, 99#u8, 107#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 i
  let a1 ← frame.Framed.public 64#usize f2
  let i1 := alloc.vec.Vec.len sets
  let s2 ← pieces.check.Sampled.empty row a a1 i1
  let i2 := alloc.vec.Vec.len sets
  pieces.check.Sampled.new_loop { start := 0#usize, «end» := i2 } row shares
    sets s2

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::raise]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.Sampled.raise_loop.body
  (i : Std.U64) (x : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (hits : Slice Std.U64) (level : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    Std.U64) (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hits)
  | some z =>
    let i1 ← Slice.index_usize hits z
    let i2 ← lift (core.num.U64.wrapping_sub level x)
    let i3 ← i2 >>> 63#i32
    let i4 ← lift (core.num.U64.wrapping_add i1 i3)
    let s ← Slice.update hits z i4
    let level1 ← lift (core.num.U64.wrapping_add level i)
    ok (cont (iter1, s, level1))

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::raise]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.Sampled.raise_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U64) (hits : Slice Std.U64)
  (x : Std.U64) (level : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, hits1, level1) => pieces.check.Sampled.raise_loop.body i x
      iter1 hits1 level1)
    (iter, hits, level)

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::raise]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.Sampled.raise
  (self : pieces.check.Sampled) (energy : Std.I128) (hits : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i ← 1#i128 <<< 36#i32
  let i1 ← i - 1#i128
  let i2 ← lift (core.num.I128.wrapping_add energy i1)
  let i3 ← i2 >>> 36#i32
  let x ← lift (IScalar.hcast .U64 i3)
  let i4 := Slice.len hits
  pieces.check.Sampled.raise_loop { start := 0#usize, «end» := i4 } self.row.dl
    hits x self.row.lv

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::count]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.Sampled.count_loop.body
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64)
  (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (w : capped.wipe.Wiped (Array Std.U8 32#usize)) (a : Array Std.U8 64#usize)
  (i47 : Std.Usize) (w1 : capped.wipe.Wiped Std.U32)
  (v2 : alloc.vec.Vec (Array Std.I64 8#usize))
  (w2 : capped.wipe.Wiped (alloc.vec.Vec pieces.check.Entry))
  (block : Std.Usize) (refined : Array Std.I64 8#usize) (levels : Std.Usize)
  (one : Array Std.I64 8#usize) (zero : Array Std.I64 8#usize)
  (two : Array Std.I64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (hits : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hits)
  | some r =>
    let i48 ← pieces.check.LANES * block
    let i49 ← i48 + r
    let «from» ← levels * i49
    let i50 ← Array.index_usize one r
    let a1 ← lift (core.convert.num.FromI128I64.from i50)
    let i51 ← Array.index_usize zero r
    let b ← lift (core.convert.num.FromI128I64.from i51)
    let i52 ← Array.index_usize two r
    let i53 ← lift (core.convert.num.FromI128I64.from i52)
    let i54 ← Array.index_usize refined r
    let i55 ← lift (core.convert.num.FromI128I64.from i54)
    let energy ←
      test.weigh
        {
          number := i,
          kind := k,
          set := s,
          t := i1,
          n := i2,
          h := i3,
          b1 := i4,
          bw := i5,
          ba := i6,
          bb := i7,
          l0 := i8,
          l := i9,
          ratio := i10,
          fine := i11,
          m := i12,
          hw := i13,
          ha := i14,
          hb := i15,
          cw := i16,
          ca := i17,
          cb := i18,
          d0 := i19,
          cap := i20,
          s0 := i21,
          ng := i22,
          nk := i23,
          listed := i24,
          peak := i25,
          squares := i26,
          k := i27,
          price := i28,
          ceiling := i29,
          lm := i30,
          x1 := i31,
          x2 := i32,
          p1 := i33,
          p2 := i34,
          gam := i35,
          nb1 := i36,
          nb2 := i37,
          chi := i38,
          a1 := i39,
          a2 := i40,
          nr := i41,
          fm := i42,
          fe := i43,
          nc := i44,
          lv := i45,
          dl := i46,
          counts := v,
          sizes := v1
        } a1 b i53 i55
    let i56 ← «from» + levels
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) hits
        { start := «from», «end» := i56 }
    let s2 ←
      pieces.check.Sampled.raise
        {
          row :=
            {
              number := i,
              kind := k,
              set := s,
              t := i1,
              n := i2,
              h := i3,
              b1 := i4,
              bw := i5,
              ba := i6,
              bb := i7,
              l0 := i8,
              l := i9,
              ratio := i10,
              fine := i11,
              m := i12,
              hw := i13,
              ha := i14,
              hb := i15,
              cw := i16,
              ca := i17,
              cb := i18,
              d0 := i19,
              cap := i20,
              s0 := i21,
              ng := i22,
              nk := i23,
              listed := i24,
              peak := i25,
              squares := i26,
              k := i27,
              price := i28,
              ceiling := i29,
              lm := i30,
              x1 := i31,
              x2 := i32,
              p1 := i33,
              p2 := i34,
              gam := i35,
              nb1 := i36,
              nb2 := i37,
              chi := i38,
              a1 := i39,
              a2 := i40,
              nr := i41,
              fm := i42,
              fe := i43,
              nc := i44,
              lv := i45,
              dl := i46,
              counts := v,
              sizes := v1
            },
          key := w,
          label := a,
          rests := i47,
          bad := w1,
          gram := v2,
          two := w2
        } energy s1
    let hits1 := index_mut_back s2
    ok (cont (iter1, hits1))

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::count]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.Sampled.count_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U8) (k : params.Kind)
  (s : mldsa.params.Set) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32)
  (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U32) (i12 : Std.Usize)
  (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize) (i16 : Std.U64)
  (i17 : Std.U64) (i18 : Std.U64) (i19 : Std.U32) (i20 : Std.U32)
  (i21 : Std.U32) (i22 : Std.Usize) (i23 : Std.Usize) (i24 : Std.Usize)
  (i25 : Std.U32) (i26 : Std.U32) (i27 : Std.Usize) (i28 : Std.U64)
  (i29 : Std.U64) (i30 : Std.U64) (i31 : Std.U64) (i32 : Std.U64)
  (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U32)
  (i37 : Std.U32) (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U64)
  (i41 : Std.U64) (i42 : Std.U64) (i43 : Std.U32) (i44 : Std.U64)
  (i45 : Std.U64) (i46 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec params.Size)
  (w : capped.wipe.Wiped (Array Std.U8 32#usize)) (a : Array Std.U8 64#usize)
  (i47 : Std.Usize) (w1 : capped.wipe.Wiped Std.U32)
  (v2 : alloc.vec.Vec (Array Std.I64 8#usize))
  (w2 : capped.wipe.Wiped (alloc.vec.Vec pieces.check.Entry))
  (block : Std.Usize) (refined : Array Std.I64 8#usize) (hits : Slice Std.U64)
  (levels : Std.Usize) (one : Array Std.I64 8#usize)
  (zero : Array Std.I64 8#usize) (two : Array Std.I64 8#usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, hits1) => pieces.check.Sampled.count_loop.body i k s i1 i2 i3
      i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23
      i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41
      i42 i43 i44 i45 i46 v v1 w a i47 w1 v2 w2 block refined levels one zero
      two iter1 hits1)
    (iter, hits)

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::count]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.Sampled.count
  (self : pieces.check.Sampled) (block : Std.Usize) (x : pieces.check.Pair)
  (refined : Array Std.I64 8#usize) (hits : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i ← 3#usize * capped.spectrum.ROOTS
  let «at» ← i * block
  let levels := alloc.vec.Vec.len self.row.counts
  let v := self.gram
  let i1 ← «at» + capped.spectrum.ROOTS
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
      Std.I64 8#usize)) v { start := «at», «end» := i1 }
  let one ← pieces.check.norms x.auto s
  let i2 ← «at» + capped.spectrum.ROOTS
  let i3 ← 2#usize * capped.spectrum.ROOTS
  let i4 ← «at» + i3
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
      Std.I64 8#usize)) v { start := i2, «end» := i4 }
  let zero ← pieces.check.norms x.auto s1
  let i5 ← 2#usize * capped.spectrum.ROOTS
  let i6 ← «at» + i5
  let i7 ← 3#usize * capped.spectrum.ROOTS
  let i8 ← «at» + i7
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
      Std.I64 8#usize)) v { start := i6, «end» := i8 }
  let two ← pieces.check.norms x.auto s2
  pieces.check.Sampled.count_loop
    { start := 0#usize, «end» := pieces.check.LANES } self.row.number
    self.row.kind self.row.set self.row.t self.row.n self.row.h self.row.b1
    self.row.bw self.row.ba self.row.bb self.row.l0 self.row.l self.row.ratio
    self.row.fine self.row.m self.row.hw self.row.ha self.row.hb self.row.cw
    self.row.ca self.row.cb self.row.d0 self.row.cap self.row.s0 self.row.ng
    self.row.nk self.row.listed self.row.peak self.row.squares self.row.k
    self.row.price self.row.ceiling self.row.lm self.row.x1 self.row.x2
    self.row.p1 self.row.p2 self.row.gam self.row.nb1 self.row.nb2 self.row.chi
    self.row.a1 self.row.a2 self.row.nr self.row.fm self.row.fe self.row.nc
    self.row.lv self.row.dl self.row.counts self.row.sizes self.key self.label
    self.rests self.bad v self.two block refined hits levels one zero two

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::block]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.Sampled.block_loop0.body
  (r : params.Row) (block : Std.Usize) (pairs : Slice pieces.check.Pair)
  (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec pieces.check.Entry))
  (sums : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 8#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec pieces.check.Entry)) × (capped.wipe.Wiped (alloc.vec.Vec
    (Array Std.I64 8#usize)))) (params.Row × (capped.wipe.Wiped (alloc.vec.Vec
    pieces.check.Entry)) × (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64
    8#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, w, sums))
  | some s =>
    let i ← params.Row.scored r
    let i1 ← i * block
    let i2 ← i1 + s
    let «from» ← 512#usize * i2
    let i3 ← «from» + 512#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        pieces.check.Entry) w { start := «from», «end» := i3 }
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let s3 ← pieces.check.add_row s1 pairs r.m s s2
    let v := deref_mut_back s3
    ok (cont (iter1, w, v))

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::block]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.Sampled.block_loop0
  (iter : core.ops.range.Range Std.Usize) (r : params.Row)
  (w : capped.wipe.Wiped (alloc.vec.Vec pieces.check.Entry))
  (block : Std.Usize) (pairs : Slice pieces.check.Pair)
  (sums : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 8#usize))) :
  Result (params.Row × (capped.wipe.Wiped (alloc.vec.Vec pieces.check.Entry)) ×
    (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 8#usize))))
  := do
  loop
    (fun (iter1, w1, sums1) => pieces.check.Sampled.block_loop0.body r block
      pairs iter1 w1 sums1)
    (iter, w, sums)

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::block]: loop body 1:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.Sampled.block_loop1.body
  (r : params.Row) (w : capped.wipe.Wiped (Array Std.U8 32#usize))
  (a : Array Std.U8 64#usize) (i : Std.Usize) (w1 : capped.wipe.Wiped Std.U32)
  (w2 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 8#usize)))
  (w3 : capped.wipe.Wiped (alloc.vec.Vec pieces.check.Entry))
  (block : Std.Usize) (pairs : Slice pieces.check.Pair)
  (iter : core.ops.range.Range Std.Usize) (hits : Slice Std.U64)
  (sums : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 8#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 8#usize)))) (Slice
    Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hits)
  | some a1 =>
    let p ← Slice.index_usize pairs a1
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        8#usize)) sums a1
    let hits1 ←
      pieces.check.Sampled.count
        {
          row := r,
          key := w,
          label := a,
          rests := i,
          bad := w1,
          gram := w2,
          two := w3
        } block p a2 hits
    ok (cont (iter1, hits1, sums))

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::block]: loop 1:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.Sampled.block_loop1
  (iter : core.ops.range.Range Std.Usize) (r : params.Row)
  (w : capped.wipe.Wiped (Array Std.U8 32#usize)) (a : Array Std.U8 64#usize)
  (i : Std.Usize) (w1 : capped.wipe.Wiped Std.U32)
  (w2 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 8#usize)))
  (w3 : capped.wipe.Wiped (alloc.vec.Vec pieces.check.Entry))
  (block : Std.Usize) (pairs : Slice pieces.check.Pair) (hits : Slice Std.U64)
  (sums : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 8#usize))) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, hits1, sums1) => pieces.check.Sampled.block_loop1.body r w a i
      w1 w2 w3 block pairs iter1 hits1 sums1)
    (iter, hits, sums)

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::block]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.Sampled.block
  (self : pieces.check.Sampled) (block : Std.Usize)
  (pairs : Slice pieces.check.Pair) (hits : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let a := Array.repeat 8#usize 0#i64
  let i := Slice.len pairs
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize core.clone.CloneI64) a i
  let sums ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 8#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 ← params.Row.scored self.row
  let (r, w, sums1) ←
    pieces.check.Sampled.block_loop0 { start := 0#usize, «end» := i1 } 
      self.row self.two block pairs sums
  let i2 := Slice.len pairs
  pieces.check.Sampled.block_loop1 { start := 0#usize, «end» := i2 } r 
    self.key self.label self.rests self.bad self.gram w block pairs hits sums1

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::take]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.Sampled.take_loop.body
  (r : params.Row) (w : capped.wipe.Wiped (Array Std.U8 32#usize))
  (a : Array Std.U8 64#usize) (i : Std.Usize) (w1 : capped.wipe.Wiped Std.U32)
  (w2 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 8#usize)))
  (w3 : capped.wipe.Wiped (alloc.vec.Vec pieces.check.Entry))
  (pairs : alloc.vec.Vec pieces.check.Pair)
  (iter : core.ops.range.Range Std.Usize) (hits : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hits)
  | some block =>
    let s := alloc.vec.Vec.deref pairs
    let hits1 ←
      pieces.check.Sampled.block
        {
          row := r,
          key := w,
          label := a,
          rests := i,
          bad := w1,
          gram := w2,
          two := w3
        } block s hits
    ok (cont (iter1, hits1))

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::take]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.Sampled.take_loop
  (iter : core.ops.range.Range Std.Usize) (r : params.Row)
  (w : capped.wipe.Wiped (Array Std.U8 32#usize)) (a : Array Std.U8 64#usize)
  (i : Std.Usize) (w1 : capped.wipe.Wiped Std.U32)
  (w2 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 8#usize)))
  (w3 : capped.wipe.Wiped (alloc.vec.Vec pieces.check.Entry))
  (hits : Slice Std.U64) (pairs : alloc.vec.Vec pieces.check.Pair) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, hits1) => pieces.check.Sampled.take_loop.body r w a i w1 w2 w3
      pairs iter1 hits1)
    (iter, hits)

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::take]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.Sampled.take
  (self : pieces.check.Sampled) (found : Slice samples.Sample)
  (short : Std.U64) (hits : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let pairs ← pieces.check.pairs_of found
  let hits1 ← pieces.check.raise_all hits short
  let i ← core.num.Usize.div_ceil self.rests pieces.check.LANES
  pieces.check.Sampled.take_loop { start := 0#usize, «end» := i } self.row
    self.key self.label self.rests self.bad self.gram self.two hits1 pairs

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::batch]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.Sampled.batch
  (self : pieces.check.Sampled) (tables : capped.spectrum.Tables)
  (first : Std.U64) (count : Std.Usize) (hits : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let a := self.key
  let (found, short) ← samples.batch self.row tables a self.label first count
  let s := alloc.vec.Vec.deref found
  pieces.check.Sampled.take self s short hits

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::part]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.Sampled.part_loop.body
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64)
  (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (w : capped.wipe.Wiped (Array Std.U8 32#usize)) (a : Array Std.U8 64#usize)
  (i47 : Std.Usize) (w1 : capped.wipe.Wiped Std.U32)
  (w2 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 8#usize)))
  (w3 : capped.wipe.Wiped (alloc.vec.Vec pieces.check.Entry))
  (tables : capped.spectrum.Tables) («to» : Std.U64)
  (hits : capped.wipe.Wiped (alloc.vec.Vec Std.U64)) («at» : Std.U64) :
  Result (ControlFlow ((capped.wipe.Wiped (alloc.vec.Vec Std.U64)) × Std.U64)
    (capped.wipe.Wiped (alloc.vec.Vec Std.U64)))
  := do
  if «at» < «to»
  then
    let count ← samples.batch_len «at» «to»
    let i48 ← lift (UScalar.cast .Usize count)
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut hits)
    let s2 ←
      pieces.check.Sampled.batch
        {
          row :=
            {
              number := i,
              kind := k,
              set := s,
              t := i1,
              n := i2,
              h := i3,
              b1 := i4,
              bw := i5,
              ba := i6,
              bb := i7,
              l0 := i8,
              l := i9,
              ratio := i10,
              fine := i11,
              m := i12,
              hw := i13,
              ha := i14,
              hb := i15,
              cw := i16,
              ca := i17,
              cb := i18,
              d0 := i19,
              cap := i20,
              s0 := i21,
              ng := i22,
              nk := i23,
              listed := i24,
              peak := i25,
              squares := i26,
              k := i27,
              price := i28,
              ceiling := i29,
              lm := i30,
              x1 := i31,
              x2 := i32,
              p1 := i33,
              p2 := i34,
              gam := i35,
              nb1 := i36,
              nb2 := i37,
              chi := i38,
              a1 := i39,
              a2 := i40,
              nr := i41,
              fm := i42,
              fe := i43,
              nc := i44,
              lv := i45,
              dl := i46,
              counts := v,
              sizes := v1
            },
          key := w,
          label := a,
          rests := i47,
          bad := w1,
          gram := w2,
          two := w3
        } tables «at» i48 s1
    let at1 ← «at» + count
    let v2 := deref_mut_back s2
    ok (cont (v2, at1))
  else ok (done hits)

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::part]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.Sampled.part_loop
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64)
  (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (w : capped.wipe.Wiped (Array Std.U8 32#usize)) (a : Array Std.U8 64#usize)
  (i47 : Std.Usize) (w1 : capped.wipe.Wiped Std.U32)
  (w2 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 8#usize)))
  (w3 : capped.wipe.Wiped (alloc.vec.Vec pieces.check.Entry))
  (tables : capped.spectrum.Tables) («to» : Std.U64)
  (hits : capped.wipe.Wiped (alloc.vec.Vec Std.U64)) («at» : Std.U64) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (hits1, at1) => pieces.check.Sampled.part_loop.body i k s i1 i2 i3 i4
      i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23
      i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41
      i42 i43 i44 i45 i46 v v1 w a i47 w1 w2 w3 tables «to» hits1 at1)
    (hits, «at»)

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::part]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.Sampled.part
  (self : pieces.check.Sampled) (tables : capped.spectrum.Tables)
  («from» : Std.U64) («to» : Std.U64) :
  Result pieces.check.Tally
  := do
  let i := alloc.vec.Vec.len self.row.counts
  let i1 ← i * pieces.check.LANES
  let i2 ← core.num.Usize.div_ceil self.rests pieces.check.LANES
  let room ← i1 * i2
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 room
  let hits ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let hits1 ←
    pieces.check.Sampled.part_loop self.row.number self.row.kind self.row.set
      self.row.t self.row.n self.row.h self.row.b1 self.row.bw self.row.ba
      self.row.bb self.row.l0 self.row.l self.row.ratio self.row.fine
      self.row.m self.row.hw self.row.ha self.row.hb self.row.cw self.row.ca
      self.row.cb self.row.d0 self.row.cap self.row.s0 self.row.ng self.row.nk
      self.row.listed self.row.peak self.row.squares self.row.k self.row.price
      self.row.ceiling self.row.lm self.row.x1 self.row.x2 self.row.p1
      self.row.p2 self.row.gam self.row.nb1 self.row.nb2 self.row.chi
      self.row.a1 self.row.a2 self.row.nr self.row.fm self.row.fe self.row.nc
      self.row.lv self.row.dl self.row.counts self.row.sizes self.key
      self.label self.rests self.bad self.gram self.two tables «to» hits «from»
  ok { label := self.label, «from», «to», hits := hits1 }

/-- [rime_earned::pieces::check::follows]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.follows
  (x : pieces.check.Tally) (label : Array Std.U8 64#usize) («at» : Std.U64) :
  Result Bool
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 x.label label
  if b
  then if x.from = «at»
       then ok (x.to >= «at»)
       else ok false
  else ok false

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::tiled]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.Sampled.tiled_loop.body
  (self : pieces.check.Sampled) (tallies : Slice pieces.check.Tally)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.U64) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Bool)
    (pieces.check.Sampled × Std.U64 × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, «at», fine))
  | some a =>
    let t ← Slice.index_usize tallies a
    let b ← pieces.check.follows t self.label «at»
    let t1 ← Slice.index_usize tallies a
    ok (cont (iter1, t1.to, fine && b))

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::tiled]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.Sampled.tiled_loop
  (iter : core.ops.range.Range Std.Usize) (self : pieces.check.Sampled)
  (tallies : Slice pieces.check.Tally) («at» : Std.U64) (fine : Bool) :
  Result (pieces.check.Sampled × Std.U64 × Bool)
  := do
  loop
    (fun (iter1, at1, fine1) => pieces.check.Sampled.tiled_loop.body self
      tallies iter1 at1 fine1)
    (iter, «at», fine)

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::tiled]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.Sampled.tiled
  (self : pieces.check.Sampled) (tallies : Slice pieces.check.Tally) :
  Result Bool
  := do
  let i := Slice.len tallies
  let (self1, «at», fine) ←
    pieces.check.Sampled.tiled_loop { start := 0#usize, «end» := i } self
      tallies 0#u64 true
  if fine
  then ok («at» = self1.row.nc)
  else ok false

/-- [rime_earned::pieces::check::total]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.total_loop.body
  (tallies : Slice pieces.check.Tally) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some a =>
    let t ← Slice.index_usize tallies a
    let v := t.hits
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v p
    let sum1 ← lift (core.num.U64.wrapping_add sum i)
    ok (cont (iter1, sum1))

/-- [rime_earned::pieces::check::total]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.total_loop
  (iter : core.ops.range.Range Std.Usize) (tallies : Slice pieces.check.Tally)
  (p : Std.Usize) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => pieces.check.total_loop.body tallies p iter1 sum1)
    (iter, sum)

/-- [rime_earned::pieces::check::total]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.total
  (tallies : Slice pieces.check.Tally) (p : Std.Usize) : Result Std.U64 := do
  let i := Slice.len tallies
  pieces.check.total_loop { start := 0#usize, «end» := i } tallies p 0#u64

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::passes]: loop body 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.check.Sampled.passes_loop.body
  (v : alloc.vec.Vec Std.U64) (tallies : Slice pieces.check.Tally)
  (levels : Std.Usize) (iter : core.ops.range.Range Std.Usize) («over» : Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some p =>
    let i ← p % levels
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let i2 ← pieces.check.total tallies p
    let i3 ← lift (core.num.U64.wrapping_sub i1 i2)
    let i4 ← i3 >>> 63#i32
    let over1 ← lift («over» ||| i4)
    ok (cont (iter1, over1))

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::passes]: loop 0:
    Source: 'rime-earned/src/pieces/check.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.check.Sampled.passes_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (tallies : Slice pieces.check.Tally) (levels : Std.Usize) («over» : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, over1) => pieces.check.Sampled.passes_loop.body v tallies
      levels iter1 over1)
    (iter, «over»)

/-- [rime_earned::pieces::check::{rime_earned::pieces::check::Sampled}::passes]:
    Source: 'rime-earned/src/pieces/check.rs' -/
def _root_.rime_earned.pieces.check.Sampled.passes
  (self : pieces.check.Sampled) (tallies : Slice pieces.check.Tally) :
  Result Bool
  := do
  let levels := alloc.vec.Vec.len self.row.counts
  let i := self.bad
  let «over» ← lift (core.convert.num.FromU64U32.from i)
  let i1 ← levels * self.rests
  let over1 ←
    pieces.check.Sampled.passes_loop { start := 0#usize, «end» := i1 }
      self.row.counts tallies levels «over»
  let i2 ← core.hint.black_box over1
  ok (i2 = 0#u64)

end rime_earned
