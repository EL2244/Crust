-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedFixed.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::fixed_set::check::outside]: loop body 1:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.outside_loop0_loop0.body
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

/-- [rime_earned::fixed_set::check::outside]: loop 1:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.outside_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (nb : Std.U32) (any : Std.U32) (l : Std.Usize) :
  Result Std.U32
  := do
  loop
    (fun (iter1, any1) => fixed_set.check.outside_loop0_loop0.body x nb l iter1
      any1)
    (iter, any)

/-- [rime_earned::fixed_set::check::outside]: loop body 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.outside_loop0.body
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
      fixed_set.check.outside_loop0_loop0
        { start := 0#usize, «end» := 256#usize } x nb any l
    ok (cont (iter1, any1))

/-- [rime_earned::fixed_set::check::outside]: loop 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.outside_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (nb : Std.U32) (any : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, any1) => fixed_set.check.outside_loop0.body x nb iter1 any1)
    (iter, any)

/-- [rime_earned::fixed_set::check::outside]:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
def _root_.rime_earned.fixed_set.check.outside
  (x : Slice (Array Std.I32 256#usize)) (nb : Std.U32) : Result Std.U32 := do
  let i := Slice.len x
  fixed_set.check.outside_loop0 { start := 0#usize, «end» := i } x nb 0#u32

/-- [rime_earned::fixed_set::check::squares]: loop body 1:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.squares_loop0_loop0.body
  (x : Slice (Array Std.I32 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let a ← Slice.index_usize x l
    let i ← Array.index_usize a j
    let i1 ← lift (core.convert.num.FromI64I32.from i)
    let a1 ← Slice.index_usize x l
    let i2 ← Array.index_usize a1 j
    let i3 ← lift (core.convert.num.FromI64I32.from i2)
    let i4 ← lift (core.num.I64.wrapping_mul i1 i3)
    let sum1 ← lift (core.num.I64.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [rime_earned::fixed_set::check::squares]: loop 1:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.squares_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (sum : Std.I64) (l : Std.Usize) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => fixed_set.check.squares_loop0_loop0.body x l iter1
      sum1)
    (iter, sum)

/-- [rime_earned::fixed_set::check::squares]: loop body 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.squares_loop0.body
  (x : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let sum1 ←
      fixed_set.check.squares_loop0_loop0
        { start := 0#usize, «end» := 256#usize } x sum l
    ok (cont (iter1, sum1))

/-- [rime_earned::fixed_set::check::squares]: loop 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.squares_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => fixed_set.check.squares_loop0.body x iter1 sum1)
    (iter, sum)

/-- [rime_earned::fixed_set::check::squares]:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
def _root_.rime_earned.fixed_set.check.squares
  (x : Slice (Array Std.I32 256#usize)) : Result Std.U128 := do
  let i := Slice.len x
  let sum ←
    fixed_set.check.squares_loop0 { start := 0#usize, «end» := i } x 0#i64
  ok (IScalar.hcast .U128 sum)

/-- [rime_earned::fixed_set::check::norms]:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
def _root_.rime_earned.fixed_set.check.norms
  (row : params.Row) (x : Slice (Array Std.I32 256#usize)) : Result Bool := do
  let i ← params.Row.l1 row
  let one ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.I32 256#usize)) x { «end» := i }
  let i1 ← params.Row.l1 row
  let two ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I32
      256#usize)) x { start := i1 }
  let i2 ← row.a1 * row.x2
  let i3 ← lift (core.convert.num.FromU128U64.from i2)
  let i4 ← fixed_set.check.squares one
  let first ← lift (core.num.U128.wrapping_mul i3 i4)
  let i5 ← row.a2 * row.x1
  let i6 ← lift (core.convert.num.FromU128U64.from i5)
  let i7 ← fixed_set.check.squares two
  let second ← lift (core.num.U128.wrapping_mul i6 i7)
  let i8 ← lift (core.convert.num.FromU128U64.from row.nr)
  let i9 ← row.x1 * row.x2
  let i10 ← lift (core.convert.num.FromU128U64.from i9)
  let bound ← i8 * i10
  let i11 ← lift (core.num.U128.wrapping_add first second)
  let i12 ← lift (core.num.U128.wrapping_sub bound i11)
  let i13 ← i12 >>> 127#i32
  let «over» ← lift (UScalar.cast .U32 i13)
  let i14 ← fixed_set.check.outside one row.nb1
  let i15 ← fixed_set.check.outside two row.nb2
  let i16 ← lift (i14 ||| i15)
  let i17 ← lift (i16 ||| «over»)
  let i18 ← core.hint.black_box i17
  ok (i18 = 0#u32)

/-- [rime_earned::fixed_set::check::add_gram]: loop body 1:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.add_gram_loop0_loop0.body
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

/-- [rime_earned::fixed_set::check::add_gram]: loop 1:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.add_gram_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (j : Std.Usize) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => fixed_set.check.add_gram_loop0_loop0.body p j iter1
      sum1)
    (iter, sum)

/-- [rime_earned::fixed_set::check::add_gram]: loop body 2:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.add_gram_loop0_loop1.body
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

/-- [rime_earned::fixed_set::check::add_gram]: loop 2:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.add_gram_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (j : Std.Usize) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => fixed_set.check.add_gram_loop0_loop1.body p j iter1
      sum1)
    (iter, sum)

/-- [rime_earned::fixed_set::check::add_gram]: loop body 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.add_gram_loop0.body
  (p : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (gram : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gram)
  | some j =>
    let sum ←
      fixed_set.check.add_gram_loop0_loop0 { start := j, «end» := 256#usize } p
        j 0#i64
    let sum1 ←
      fixed_set.check.add_gram_loop0_loop1 { start := 0#usize, «end» := j } p j
        sum
    let i ← Slice.index_usize gram j
    let i1 ← lift (core.num.I64.wrapping_add i sum1)
    let s ← Slice.update gram j i1
    ok (cont (iter1, s))

/-- [rime_earned::fixed_set::check::add_gram]: loop 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.add_gram_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (gram : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, gram1) => fixed_set.check.add_gram_loop0.body p iter1 gram1)
    (iter, gram)

/-- [rime_earned::fixed_set::check::add_gram]:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[reducible]
def _root_.rime_earned.fixed_set.check.add_gram
  (p : Array Std.I32 256#usize) (gram : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  fixed_set.check.add_gram_loop0
    { start := 0#usize, «end» := capped.spectrum.ROOTS } p gram

/-- [rime_earned::fixed_set::check::norm_of]: loop body 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.norm_of_loop.body
  (auto : Array Std.I32 128#usize) (gram : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Array.index_usize auto j
    let i1 ← lift (core.convert.num.FromI64I32.from i)
    let i2 ← Slice.index_usize gram j
    let i3 ← lift (core.num.I64.wrapping_mul i1 i2)
    let sum1 ← lift (core.num.I64.wrapping_add sum i3)
    ok (cont (iter1, sum1))

/-- [rime_earned::fixed_set::check::norm_of]: loop 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.norm_of_loop
  (iter : core.ops.range.Range Std.Usize) (auto : Array Std.I32 128#usize)
  (gram : Slice Std.I64) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => fixed_set.check.norm_of_loop.body auto gram iter1
      sum1)
    (iter, sum)

/-- [rime_earned::fixed_set::check::norm_of]:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
def _root_.rime_earned.fixed_set.check.norm_of
  (auto : Array Std.I32 128#usize) (gram : Slice Std.I64) :
  Result Std.I64
  := do
  let gram1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.I64) gram { «end» := capped.spectrum.ROOTS }
  let sum ←
    fixed_set.check.norm_of_loop
      { start := 1#usize, «end» := capped.spectrum.ROOTS } auto gram1 0#i64
  let i ← lift (core.num.I64.wrapping_mul sum 2#i64)
  let i1 ← Array.index_usize auto 0#usize
  let i2 ← lift (core.convert.num.FromI64I32.from i1)
  let i3 ← Slice.index_usize gram1 0#usize
  let i4 ← lift (core.num.I64.wrapping_mul i2 i3)
  ok (core.num.I64.wrapping_add i i4)

/-- [rime_earned::fixed_set::check::coefficient]: loop body 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.coefficient_loop.body
  (x : Array Std.I16 256#usize) (row : Slice Std.I16)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Slice.index_usize row j
    let i1 ← lift (core.convert.num.FromI32I16.from i)
    let i2 ← Array.index_usize x j
    let i3 ← lift (core.convert.num.FromI32I16.from i2)
    let i4 ← lift (core.num.I32.wrapping_mul i1 i3)
    let sum1 ← lift (core.num.I32.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [rime_earned::fixed_set::check::coefficient]: loop 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.coefficient_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I16 256#usize)
  (row : Slice Std.I16) (sum : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, sum1) => fixed_set.check.coefficient_loop.body x row iter1
      sum1)
    (iter, sum)

/-- [rime_earned::fixed_set::check::coefficient]:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
def _root_.rime_earned.fixed_set.check.coefficient
  (row : Slice Std.I16) (x : Array Std.I16 256#usize) : Result Std.I64 := do
  let row1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.I16) row { «end» := 256#usize }
  let sum ←
    fixed_set.check.coefficient_loop { start := 0#usize, «end» := 256#usize } x
      row1 0#i32
  ok (core.convert.num.FromI64I32.from sum)

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::new]: loop body 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.Sampled.new_loop0.body
  (x : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (gram : capped.wipe.Wiped (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.I64))) (capped.wipe.Wiped (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gram)
  | some l =>
    let a ← Slice.index_usize x l
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.I64) gram { «end» := capped.spectrum.ROOTS }
    let s1 ← fixed_set.check.add_gram a s
    let v := index_mut_back s1
    ok (cont (iter1, v))

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::new]: loop 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.Sampled.new_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (gram : capped.wipe.Wiped (alloc.vec.Vec Std.I64)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, gram1) => fixed_set.check.Sampled.new_loop0.body x iter1
      gram1)
    (iter, gram)

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::new]: loop body 2:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.Sampled.new_loop1_loop0.body
  (x : Slice (Array Std.I32 256#usize)) (l1 : Std.Usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (two : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I16 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I16 256#usize)))) (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I16 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done two)
  | some j =>
    let i ← l1 + 1#usize
    let i1 ← i + l
    let a ← Slice.index_usize x i1
    let i2 ← Array.index_usize a j
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I16 256#usize)) two l
    let i3 ← lift (IScalar.cast .I16 i2)
    let a2 ← Array.update a1 j i3
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::new]: loop 2:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.Sampled.new_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (l1 : Std.Usize)
  (two : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I16 256#usize)))
  (l : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I16 256#usize)))
  := do
  loop
    (fun (iter1, two1) => fixed_set.check.Sampled.new_loop1_loop0.body x l1 l
      iter1 two1)
    (iter, two)

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::new]: loop body 1:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.Sampled.new_loop1.body
  (x : Slice (Array Std.I32 256#usize)) (l1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I64)
  (two : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I16 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64) × (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I16 256#usize))))
    ((alloc.vec.Vec Std.I64) × (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I16
    256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, two))
  | some l =>
    let i ← l1 + 1#usize
    let i1 ← i + l
    let a ← Slice.index_usize x i1
    let i2 ← 2#usize * capped.spectrum.ROOTS
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.I64) v { start := i2 }
    let s1 ← fixed_set.check.add_gram a s
    let v1 := index_mut_back s1
    let two1 ←
      fixed_set.check.Sampled.new_loop1_loop0
        { start := 0#usize, «end» := 256#usize } x l1 two l
    ok (cont (iter1, v1, two1))

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::new]: loop 1:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.Sampled.new_loop1
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (l1 : Std.Usize) (v : alloc.vec.Vec Std.I64)
  (two : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I16 256#usize))) :
  Result ((alloc.vec.Vec Std.I64) × (capped.wipe.Wiped (alloc.vec.Vec (Array
    Std.I16 256#usize))))
  := do
  loop
    (fun (iter1, v1, two1) => fixed_set.check.Sampled.new_loop1.body x l1 iter1
      v1 two1)
    (iter, v, two)

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::new]:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
def _root_.rime_earned.fixed_set.check.Sampled.new
  (row : params.Row) (x : Slice (Array Std.I32 256#usize))
  (key : Array Std.U8 32#usize) (label : Array Std.U8 64#usize) :
  Result fixed_set.check.Sampled
  := do
  massert (row.nb2 <= 15#u32)
  massert (row.m <= params.MOST_M)
  let i ← 1#u64 <<< 40#i32
  massert (row.nc < i)
  let l1 ← params.Row.l1 row
  let scored ← params.Row.scored row
  let i1 ← 3#usize * capped.spectrum.ROOTS
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i1
  let gram ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v
  let a := Array.repeat 256#usize 0#i16
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI16) a
      scored
  let two ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I16.Insts.ZeroizeDefaultIsZeroes))) v1
  let gram1 ←
    fixed_set.check.Sampled.new_loop0 { start := 0#usize, «end» := l1 } x gram
  let a1 ← Slice.index_usize x l1
  let i2 ← 2#usize * capped.spectrum.ROOTS
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I64) gram1 { start := capped.spectrum.ROOTS, «end» := i2 }
  let s1 ← fixed_set.check.add_gram a1 s
  let v2 := index_mut_back s1
  let (v3, two1) ←
    fixed_set.check.Sampled.new_loop1 { start := 0#usize, «end» := scored } x
      l1 v2 two
  let r ← params.Row.Insts.CoreCloneClone.clone row
  let s2 ← lift (Array.to_slice key)
  let w ← capped.wipe.cut 32#usize s2 0#usize
  ok { row := r, key := w, label, gram := v3, two := two1 }

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::level]: loop body 1:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.Sampled.level_loop0_loop0.body
  (self : fixed_set.check.Sampled) (s : samples.Sample) (r : Std.Usize)
  (x : Array Std.I16 256#usize) (iter : core.ops.range.Range Std.Usize)
  (refined : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64)
    (samples.Sample × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, refined))
  | some n =>
    let i ← self.row.m * r
    let i1 ← i + n
    let i2 ← Array.index_usize s.sets i1
    let s1 ← capped.spectrum.Sparse.row s.c i2
    let w ← fixed_set.check.coefficient s1 x
    let i3 ← lift (core.num.I64.wrapping_mul w w)
    let refined1 ← lift (core.num.I64.wrapping_add refined i3)
    ok (cont (iter1, refined1))

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::level]: loop 1:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.Sampled.level_loop0_loop0
  (self : fixed_set.check.Sampled) (iter : core.ops.range.Range Std.Usize)
  (s : samples.Sample) (refined : Std.I64) (r : Std.Usize)
  (x : Array Std.I16 256#usize) :
  Result (samples.Sample × Std.I64)
  := do
  loop
    (fun (iter1, refined1) => fixed_set.check.Sampled.level_loop0_loop0.body
      self s r x iter1 refined1)
    (iter, refined)

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::level]: loop body 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.Sampled.level_loop0.body
  (self : fixed_set.check.Sampled)
  (v : alloc.vec.Vec (Array Std.I16 256#usize))
  (iter : core.ops.range.Range Std.Usize) (s : samples.Sample)
  (refined : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × samples.Sample ×
    Std.I64) (samples.Sample × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, refined))
  | some r =>
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I16
        256#usize)) v r
    let (s1, refined1) ←
      fixed_set.check.Sampled.level_loop0_loop0 self
        { start := 0#usize, «end» := self.row.m } s refined r x
    ok (cont (iter1, s1, refined1))

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::level]: loop 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.Sampled.level_loop0
  (self : fixed_set.check.Sampled) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I16 256#usize)) (s : samples.Sample)
  (refined : Std.I64) :
  Result (samples.Sample × Std.I64)
  := do
  loop
    (fun (iter1, s1, refined1) => fixed_set.check.Sampled.level_loop0.body self
      v iter1 s1 refined1)
    (iter, s, refined)

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::level]:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
def _root_.rime_earned.fixed_set.check.Sampled.level
  (self : fixed_set.check.Sampled) (s : samples.Sample) : Result Std.U64 := do
  let gram := self.gram
  let v := self.two
  let i := alloc.vec.Vec.len v
  let (s1, refined) ←
    fixed_set.check.Sampled.level_loop0 self { start := 0#usize, «end» := i } v
      s 0#i64
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.I64)
      gram { «end» := capped.spectrum.ROOTS }
  let one ← fixed_set.check.norm_of s1.auto s2
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.I64) gram { start := capped.spectrum.ROOTS }
  let zero ← fixed_set.check.norm_of s1.auto s3
  let i1 ← 2#usize * capped.spectrum.ROOTS
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.I64) gram { start := i1 }
  let two ← fixed_set.check.norm_of s1.auto s4
  let i2 ← lift (core.convert.num.FromI128I64.from one)
  let i3 ← lift (core.convert.num.FromI128I64.from zero)
  let i4 ← lift (core.convert.num.FromI128I64.from two)
  let i5 ← lift (core.convert.num.FromI128I64.from refined)
  let energy ← test.weigh self.row i2 i3 i4 i5
  let i6 ← 1#i128 <<< 36#i32
  let i7 ← i6 - 1#i128
  let i8 ← lift (core.num.I128.wrapping_add energy i7)
  let i9 ← i8 >>> 36#i32
  ok (IScalar.hcast .U64 i9)

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::raise]: loop body 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.Sampled.raise_loop.body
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

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::raise]: loop 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.Sampled.raise_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U64) (x : Std.U64)
  (hits : Slice Std.U64) (level : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, hits1, level1) => fixed_set.check.Sampled.raise_loop.body i x
      iter1 hits1 level1)
    (iter, hits, level)

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::raise]:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
def _root_.rime_earned.fixed_set.check.Sampled.raise
  (self : fixed_set.check.Sampled) (x : Std.U64) (hits : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len hits
  fixed_set.check.Sampled.raise_loop { start := 0#usize, «end» := i }
    self.row.dl x hits self.row.lv

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::take]: loop body 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.Sampled.take_loop0.body
  (short : Std.U64) (iter : core.ops.range.Range Std.Usize)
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
    let i1 ← lift (core.num.U64.wrapping_add i short)
    let s ← Slice.update hits z i1
    ok (cont (iter1, s))

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::take]: loop 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.Sampled.take_loop0
  (iter : core.ops.range.Range Std.Usize) (short : Std.U64)
  (hits : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, hits1) => fixed_set.check.Sampled.take_loop0.body short iter1
      hits1)
    (iter, hits)

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::take]: loop body 1:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.Sampled.take_loop1.body
  (self : fixed_set.check.Sampled) (found : Slice samples.Sample)
  (iter : core.ops.range.Range Std.Usize) (hits : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hits)
  | some a =>
    let s ← Slice.index_usize found a
    let i ← fixed_set.check.Sampled.level self s
    let hits1 ← fixed_set.check.Sampled.raise self i hits
    ok (cont (iter1, hits1))

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::take]: loop 1:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.Sampled.take_loop1
  (iter : core.ops.range.Range Std.Usize) (self : fixed_set.check.Sampled)
  (found : Slice samples.Sample) (hits : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, hits1) => fixed_set.check.Sampled.take_loop1.body self found
      iter1 hits1)
    (iter, hits)

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::take]:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
def _root_.rime_earned.fixed_set.check.Sampled.take
  (self : fixed_set.check.Sampled) (found : Slice samples.Sample)
  (short : Std.U64) (hits : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len hits
  let hits1 ←
    fixed_set.check.Sampled.take_loop0 { start := 0#usize, «end» := i } short
      hits
  let i1 := Slice.len found
  fixed_set.check.Sampled.take_loop1 { start := 0#usize, «end» := i1 } self
    found hits1

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::batch]:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
def _root_.rime_earned.fixed_set.check.Sampled.batch
  (self : fixed_set.check.Sampled) (tables : capped.spectrum.Tables)
  (first : Std.U64) (count : Std.Usize) (hits : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let a := self.key
  let (found, short) ← samples.batch self.row tables a self.label first count
  let s := alloc.vec.Vec.deref found
  fixed_set.check.Sampled.take self s short hits

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::part]: loop body 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.Sampled.part_loop.body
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
  (w1 : capped.wipe.Wiped (alloc.vec.Vec Std.I64))
  (w2 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I16 256#usize)))
  (tables : capped.spectrum.Tables) («to» : Std.U64)
  (hits : capped.wipe.Wiped (alloc.vec.Vec Std.U64)) («at» : Std.U64) :
  Result (ControlFlow ((capped.wipe.Wiped (alloc.vec.Vec Std.U64)) × Std.U64)
    (capped.wipe.Wiped (alloc.vec.Vec Std.U64)))
  := do
  if «at» < «to»
  then
    let count ← samples.batch_len «at» «to»
    let i47 ← lift (UScalar.cast .Usize count)
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut hits)
    let s2 ←
      fixed_set.check.Sampled.batch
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
          gram := w1,
          two := w2
        } tables «at» i47 s1
    let at1 ← «at» + count
    let v2 := deref_mut_back s2
    ok (cont (v2, at1))
  else ok (done hits)

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::part]: loop 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.Sampled.part_loop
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
  (w1 : capped.wipe.Wiped (alloc.vec.Vec Std.I64))
  (w2 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I16 256#usize)))
  (tables : capped.spectrum.Tables) («to» : Std.U64)
  (hits : capped.wipe.Wiped (alloc.vec.Vec Std.U64)) («at» : Std.U64) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (hits1, at1) => fixed_set.check.Sampled.part_loop.body i k s i1 i2 i3
      i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23
      i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41
      i42 i43 i44 i45 i46 v v1 w a w1 w2 tables «to» hits1 at1)
    (hits, «at»)

/-- [rime_earned::fixed_set::check::{rime_earned::fixed_set::check::Sampled}::part]:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
def _root_.rime_earned.fixed_set.check.Sampled.part
  (self : fixed_set.check.Sampled) (tables : capped.spectrum.Tables)
  («from» : Std.U64) («to» : Std.U64) :
  Result fixed_set.check.Tally
  := do
  let i := alloc.vec.Vec.len self.row.counts
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let hits ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let hits1 ←
    fixed_set.check.Sampled.part_loop self.row.number self.row.kind
      self.row.set self.row.t self.row.n self.row.h self.row.b1 self.row.bw
      self.row.ba self.row.bb self.row.l0 self.row.l self.row.ratio
      self.row.fine self.row.m self.row.hw self.row.ha self.row.hb self.row.cw
      self.row.ca self.row.cb self.row.d0 self.row.cap self.row.s0 self.row.ng
      self.row.nk self.row.listed self.row.peak self.row.squares self.row.k
      self.row.price self.row.ceiling self.row.lm self.row.x1 self.row.x2
      self.row.p1 self.row.p2 self.row.gam self.row.nb1 self.row.nb2
      self.row.chi self.row.a1 self.row.a2 self.row.nr self.row.fm self.row.fe
      self.row.nc self.row.lv self.row.dl self.row.counts self.row.sizes
      self.key self.label self.gram self.two tables «to» hits «from»
  ok { label := self.label, «from», «to», hits := hits1 }

/-- [rime_earned::fixed_set::check::passes]: loop body 1:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.passes_loop0_loop0.body
  (tallies : Slice fixed_set.check.Tally) (z : Std.Usize)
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
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v z
    let sum1 ← lift (core.num.U64.wrapping_add sum i)
    ok (cont (iter1, sum1))

/-- [rime_earned::fixed_set::check::passes]: loop 1:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.passes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (tallies : Slice fixed_set.check.Tally) (z : Std.Usize) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => fixed_set.check.passes_loop0_loop0.body tallies z
      iter1 sum1)
    (iter, sum)

/-- [rime_earned::fixed_set::check::passes]: loop body 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.check.passes_loop0.body
  (v : alloc.vec.Vec Std.U64) (tallies : Slice fixed_set.check.Tally)
  (iter : core.ops.range.Range Std.Usize) («over» : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some z =>
    let i := Slice.len tallies
    let sum ←
      fixed_set.check.passes_loop0_loop0 { start := 0#usize, «end» := i }
        tallies z 0#u64
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v z
    let i2 ← lift (core.num.U64.wrapping_sub i1 sum)
    let i3 ← i2 >>> 63#i32
    let over1 ← lift («over» ||| i3)
    ok (cont (iter1, over1))

/-- [rime_earned::fixed_set::check::passes]: loop 0:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.check.passes_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (tallies : Slice fixed_set.check.Tally) («over» : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, over1) => fixed_set.check.passes_loop0.body v tallies iter1
      over1)
    (iter, «over»)

/-- [rime_earned::fixed_set::check::passes]:
    Source: 'rime-earned/src/fixed_set/check.rs' -/
def _root_.rime_earned.fixed_set.check.passes
  (row : params.Row) (tallies : Slice fixed_set.check.Tally) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len row.counts
  let «over» ←
    fixed_set.check.passes_loop0 { start := 0#usize, «end» := i } row.counts
      tallies 0#u64
  let i1 ← core.hint.black_box «over»
  ok (i1 = 0#u64)

end rime_earned
