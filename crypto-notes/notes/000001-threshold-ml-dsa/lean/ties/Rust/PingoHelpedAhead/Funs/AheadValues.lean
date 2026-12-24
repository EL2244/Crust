-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedAhead.Types
import Rust.PingoHelpedAhead.Funs.AheadBinary
import Rust.PingoHelpedAhead.Funs.AheadFold
import Rust.PingoHelpedAhead.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::first]: loop body 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.Held.first_loop.body
  (weight : pingo.field.Fe) (iter : core.ops.range.Range Std.Usize)
  (first : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec pingo.field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec
    pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some x =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) first
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v x
    let f1 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul weight f
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) first
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 x
    let v2 := index_mut_back f1
    let first1 := deref_mut_back v2
    ok (cont (iter1, first1))

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::first]: loop 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.Held.first_loop
  (iter : core.ops.range.Range Std.Usize) (weight : pingo.field.Fe)
  (first : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  loop
    (fun (iter1, first1) => ahead.values.Held.first_loop.body weight iter1
      first1)
    (iter, first)

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::first]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.Held.first
  (self : ahead.values.Held) (series : Std.Usize) (weight : pingo.field.Fe) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  if self.sizes.coin
  then
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) self.powers
    let i ← ahead.powers.TOP + 1#usize
    let i1 ← i * series
    let i2 ← ahead.powers.TOP + 1#usize
    let i3 ← series + 1#usize
    let i4 ← i2 * i3
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        pingo.field.Fe) v { start := i1, «end» := i4 }
    let first ← ahead.fold.Basis.at self.basis s
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) first
    let i5 := alloc.vec.Vec.len v1
    ahead.values.Held.first_loop { start := 0#usize, «end» := i5 } weight first
  else
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pingo.field.Fe.Insts.ZeroizeZeroize) (alloc.vec.Vec.new pingo.field.Fe)

/-- [glaze_helped::ahead::values::SERIES]
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.ahead.values.SERIES : Str := Rust.toStr "pingo/helped-series"

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::of_bits]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.Held.of_bits
  (self : ahead.values.Held) (p : pingo.engine.Parts) (series : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big))
  := do
  let s := alloc.vec.Vec.deref self.small
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ series ]))
  let v ← pingo.names.input self.pid s1
  let s2 := alloc.vec.Vec.deref v
  ahead.binary.bits p.seeds s ahead.values.SERIES s2 self.sizes.signers 1#usize

/-- [glaze_helped::ahead::values::add_times]: loop body 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.add_times_loop.body
  (one : pingo.field.Fe) (values : Slice pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec pingo.field.Fe)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let f ← Slice.index_usize values x
    let f1 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul one f
    let out1 ← alloc.vec.Vec.push out f1
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::values::add_times]: loop 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.add_times_loop
  (iter : core.ops.range.Range Std.Usize) (one : pingo.field.Fe)
  (values : Slice pingo.field.Fe) (out : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, out1) => ahead.values.add_times_loop.body one values iter1
      out1)
    (iter, out)

/-- [glaze_helped::ahead::values::add_times]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.add_times
  (one : pingo.field.Fe) (values : Slice pingo.field.Fe)
  (out : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  let i := Slice.len values
  ahead.values.add_times_loop { start := 0#usize, «end» := i } one values out

/-- [glaze_helped::ahead::values::add_points]: loop body 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.add_points_loop.body
  (first : Slice pingo.field.Fe) (fields : Slice pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize) (sum : pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.field.Fe)
    pingo.field.Fe)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some m =>
    let i ← ahead.fold.WIDE + m
    let f ← Slice.index_usize first i
    let f1 ← Slice.index_usize fields m
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
    let sum1 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add sum f2
    ok (cont (iter1, sum1))

/-- [glaze_helped::ahead::values::add_points]: loop 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.add_points_loop
  (iter : core.ops.range.Range Std.Usize) (first : Slice pingo.field.Fe)
  (fields : Slice pingo.field.Fe) (sum : pingo.field.Fe) :
  Result pingo.field.Fe
  := do
  loop
    (fun (iter1, sum1) => ahead.values.add_points_loop.body first fields iter1
      sum1)
    (iter, sum)

/-- [glaze_helped::ahead::values::add_points]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.add_points
  (first : Slice pingo.field.Fe) (fields : Slice pingo.field.Fe)
  (out : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  let sum ←
    ahead.values.add_points_loop
      { start := 0#usize, «end» := ahead.fold.POINTS } first fields
      pingo.field.Fe.ZERO
  alloc.vec.Vec.push out sum

/-- [glaze_helped::ahead::values::add_rows]: loop body 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.add_rows_loop0_loop0.body
  (first : Slice pingo.field.Fe) (early : Slice pingo.field.Fe)
  (row : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.field.Fe)
    pingo.field.Fe)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some column =>
    let i ← ahead.fold.WIDE * row
    let i1 ← i + column
    if i1 < pingo.params.DIM
    then
      let f ← Slice.index_usize first column
      let i2 ← ahead.fold.WIDE * row
      let i3 ← i2 + column
      let f1 ← Slice.index_usize early i3
      let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
      let sum1 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add sum f2
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [glaze_helped::ahead::values::add_rows]: loop 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.add_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (first : Slice pingo.field.Fe)
  (early : Slice pingo.field.Fe) (row : Std.Usize) (sum : pingo.field.Fe) :
  Result pingo.field.Fe
  := do
  loop
    (fun (iter1, sum1) => ahead.values.add_rows_loop0_loop0.body first early
      row iter1 sum1)
    (iter, sum)

/-- [glaze_helped::ahead::values::add_rows]: loop body 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.add_rows_loop0.body
  (first : Slice pingo.field.Fe) (early : Slice pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec pingo.field.Fe)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some row =>
    let sum ←
      ahead.values.add_rows_loop0_loop0
        { start := 0#usize, «end» := ahead.fold.WIDE } first early row
        pingo.field.Fe.ZERO
    let out1 ← alloc.vec.Vec.push out sum
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::values::add_rows]: loop 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.add_rows_loop0
  (iter : core.ops.range.Range Std.Usize) (first : Slice pingo.field.Fe)
  (early : Slice pingo.field.Fe) (out : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, out1) => ahead.values.add_rows_loop0.body first early iter1
      out1)
    (iter, out)

/-- [glaze_helped::ahead::values::add_rows]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.values.add_rows
  (first : Slice pingo.field.Fe) (early : Slice pingo.field.Fe)
  (out : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  ahead.values.add_rows_loop0
    { start := 0#usize, «end» := ahead.fold.ROWS_OF_A } first early out

/-- [glaze_helped::ahead::values::add_masks]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.add_masks
  (coin : Bool) (one : pingo.field.Fe) (first : Slice pingo.field.Fe)
  (early : Slice pingo.field.Fe) (late : Slice pingo.field.Fe)
  (fields : Slice pingo.field.Fe) (out : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  if coin
  then
    let out1 ← ahead.values.add_rows first early out
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice pingo.field.Fe) early
        { start := pingo.params.DIM }
    let out2 ← ahead.values.add_times one s out1
    let out3 ← ahead.values.add_times one late out2
    let out4 ← ahead.values.add_points first fields out3
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice pingo.field.Fe) fields
        { start := ahead.fold.POINTS }
    ahead.values.add_times one s1 out4
  else
    let out1 ← ahead.values.add_times one early out
    let out2 ← ahead.values.add_times one late out1
    ahead.values.add_times one fields out2

/-- [glaze_helped::ahead::values::LATE]
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.ahead.values.LATE : Str := Rust.toStr "pingo/late"

/-- [glaze_helped::ahead::values::late_points]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.late_points
  (p : pingo.engine.Parts) (pid : Array Std.U8 64#usize) (series : Std.Usize)
  (a : Std.Usize) (folds : Std.Usize) :
  Result pingo.seeds.Points
  := do
  let i ← Slice.index_usize p.set a
  let s ← lift (Array.to_slice (Array.make 2#usize [ series, i ]))
  let v ← pingo.names.input pid s
  let s1 := alloc.vec.Vec.deref v
  let a1 ← pingo.params.SIZES
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a1
      { start := pingo.params.LEAF }
  pingo.seeds.Seeds.points p.seeds a ahead.values.LATE s1 s2 folds

/-- [glaze_helped::ahead::values::EARLY]
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.ahead.values.EARLY : Str := Rust.toStr "pingo/early"

/-- [glaze_helped::ahead::values::early_points]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.early_points
  (p : pingo.engine.Parts) (pid : Array Std.U8 64#usize) (series : Std.Usize)
  (a : Std.Usize) :
  Result pingo.seeds.Points
  := do
  let i ← Slice.index_usize p.set a
  let s ← lift (Array.to_slice (Array.make 2#usize [ series, i ]))
  let v ← pingo.names.input pid s
  let s1 := alloc.vec.Vec.deref v
  let a1 ← pingo.params.SIZES
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
      { «end» := pingo.params.LEAF }
  pingo.seeds.Seeds.points p.seeds a ahead.values.EARLY s1 s2 0#usize

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::weigh]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.Held.weigh
  (self : ahead.values.Held) (p : pingo.engine.Parts) (series : Std.Usize)
  (a : Std.Usize) (sums : Slice pingo.field.Fe) (first : Slice pingo.field.Fe)
  (out : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  let early ← ahead.values.early_points p self.pid series a
  let i ← ahead.Sizes.folds self.sizes
  let late ← ahead.values.late_points p self.pid series a i
  let i1 := Slice.len p.set
  let v ← pingo.seeds.lagrange i1
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pingo.field.Fe)
      v p.place
  let one ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f self.lambda
  let s := alloc.vec.Vec.deref early.ints
  let s1 := alloc.vec.Vec.deref late.ints
  let s2 := alloc.vec.Vec.deref late.fields
  let out1 ← ahead.values.add_masks self.sizes.coin one first s s1 s2 out
  ahead.values.add_times one sums out1

/-- [glaze_helped::ahead::values::count_bits]: loop body 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.count_bits_loop.body
  (x : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sums : Array Std.U16 13#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    13#usize)) (Array Std.U16 13#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let i ← Array.index_usize sums l
    let i1 ← x >>> l
    let i2 ← lift (i1 &&& 1#u64)
    let i3 ← lift (UScalar.cast .U16 i2)
    let i4 ← lift (core.num.U16.wrapping_add i i3)
    let a ← Array.update sums l i4
    ok (cont (iter1, a))

/-- [glaze_helped::ahead::values::count_bits]: loop 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.count_bits_loop
  (iter : core.ops.range.Range Std.Usize) (x : Std.U64)
  (sums : Array Std.U16 13#usize) :
  Result (Array Std.U16 13#usize)
  := do
  loop
    (fun (iter1, sums1) => ahead.values.count_bits_loop.body x iter1 sums1)
    (iter, sums)

/-- [glaze_helped::ahead::values::count_bits]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.values.count_bits
  (x : Std.U64) (sums : Array Std.U16 13#usize) :
  Result (Array Std.U16 13#usize)
  := do
  ahead.values.count_bits_loop
    { start := 0#usize, «end» := pingo.params.SCORE_BITS } x sums

/-- [glaze_helped::ahead::values::add_bits]: loop body 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.add_bits_loop0_loop0.body
  (phi : Array Std.U64 8#usize) (l : Std.Usize) (set : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    8#usize))) (Slice (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some h =>
    let a ← Slice.index_usize sums l
    let i ← Array.index_usize a h
    let i1 ← Array.index_usize phi h
    let i2 ← lift (set &&& i1)
    let i3 ← lift (core.num.U64.wrapping_add i i2)
    let (a1, index_mut_back) ← Slice.index_mut_usize sums l
    let a2 ← Array.update a1 h i3
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [glaze_helped::ahead::values::add_bits]: loop 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.add_bits_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (phi : Array Std.U64 8#usize)
  (sums : Slice (Array Std.U64 8#usize)) (l : Std.Usize) (set : Std.U64) :
  Result (Slice (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, sums1) => ahead.values.add_bits_loop0_loop0.body phi l set
      iter1 sums1)
    (iter, sums)

/-- [glaze_helped::ahead::values::add_bits]: loop body 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.add_bits_loop0.body
  (x : Std.U64) (phi : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    8#usize))) (Slice (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let i ← x >>> l
    let i1 ← lift (i &&& 1#u64)
    let i2 ← core.hint.black_box i1
    let set ← core.num.U64.wrapping_neg i2
    let sums1 ←
      ahead.values.add_bits_loop0_loop0 { start := 0#usize, «end» := 8#usize }
        phi sums l set
    ok (cont (iter1, sums1))

/-- [glaze_helped::ahead::values::add_bits]: loop 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.add_bits_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Std.U64)
  (phi : Array Std.U64 8#usize) (sums : Slice (Array Std.U64 8#usize)) :
  Result (Slice (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, sums1) => ahead.values.add_bits_loop0.body x phi iter1 sums1)
    (iter, sums)

/-- [glaze_helped::ahead::values::add_bits]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.values.add_bits
  (x : Std.U64) (phi : Array Std.U64 8#usize)
  (sums : Slice (Array Std.U64 8#usize)) :
  Result (Slice (Array Std.U64 8#usize))
  := do
  ahead.values.add_bits_loop0
    { start := 0#usize, «end» := pingo.params.SCORE_BITS } x phi sums

/-- [glaze_helped::ahead::values::series_start]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.series_start
  (pid : Array Std.U8 64#usize) (series : Std.Usize) :
  Result pingo.stream.Start
  := do
  let l ← pingo.stream.Label.new ahead.values.SERIES
  let s ← lift (Array.to_slice (Array.make 1#usize [ series ]))
  let v ← pingo.names.input pid s
  let s1 := alloc.vec.Vec.deref v
  pingo.stream.Label.on l s1

/-- [glaze_helped::ahead::values::{impl core::ops::drop::Drop for glaze_helped::ahead::values::Bits}::drop]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.Bits.Insts.CoreOpsDropDrop.drop
  (self : ahead.values.Bits) : Result ahead.values.Bits := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U16.Insts.ZeroizeDefaultIsZeroes) self.own
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      pingo.field.Fe.Insts.ZeroizeZeroize self.points
  ok { own := a, points := v }

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::bits]: loop body 2:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.Held.bits_loop0_loop0_loop0.body
  (v : alloc.vec.Vec (Array Std.U64 8#usize)) (i : Std.Usize) (points : Bool)
  (v1 : alloc.vec.Vec Std.U32) (step : Std.Usize)
  (i1 : Array Std.Usize 4#usize) (block : Slice (Array Std.U64 4#usize))
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 8#usize)))
  (a : Array Std.U16 13#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U64 8#usize))) × (Array Std.U16 13#usize))
    ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 8#usize))) × (Array
    Std.U16 13#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, a))
  | some a1 =>
    let i2 ← pingo.stream.LANES * step
    let i3 ← i2 + l
    let i4 := alloc.vec.Vec.len v1
    if i3 < i4
    then
      let i5 ← Array.index_usize i1 l
      let i6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1
          i5
      let i7 ← i6 >>> a1
      let i8 ← lift (i7 &&& 1#u32)
      if i8 = 0#u32
      then
        let i9 ← a1 / 4#usize
        let a2 ← Slice.index_usize block i9
        let i10 ← Array.index_usize a2 l
        let i11 ← a1 % 4#usize
        let i12 ← 16#usize * i11
        let x ← i10 >>> i12
        let sums1 ←
          if points
          then
            do
            let i13 ← Array.index_usize i1 l
            let a3 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
                Std.U64 8#usize)) v i13
            let (v2, deref_mut_back) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
                8#usize (zeroize.Zeroize.Blanket
                U64.Insts.ZeroizeDefaultIsZeroes))) sums
            let i14 ← pingo.params.SCORE_BITS * a1
            let i15 ← a1 + 1#usize
            let i16 ← pingo.params.SCORE_BITS * i15
            let (s, index_mut_back) ←
              alloc.vec.Vec.index_mut
                (core.slice.index.SliceIndexRangeUsizeSlice (Array Std.U64
                8#usize)) v2 { start := i14, «end» := i16 }
            let s1 ← ahead.values.add_bits x a3 s
            let v3 := index_mut_back s1
            ok (deref_mut_back v3)
          else ok sums
        if a1 = i
        then let a3 ← ahead.values.count_bits x a
             ok (cont (iter1, sums1, a3))
        else ok (cont (iter1, sums1, a))
      else ok (cont (iter1, sums, a))
    else ok (cont (iter1, sums, a))

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::bits]: loop 2:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.Held.bits_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 8#usize)) (i : Std.Usize) (points : Bool)
  (v1 : alloc.vec.Vec Std.U32)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 8#usize)))
  (a : Array Std.U16 13#usize) (step : Std.Usize)
  (i1 : Array Std.Usize 4#usize) (block : Slice (Array Std.U64 4#usize))
  (l : Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 8#usize))) × (Array
    Std.U16 13#usize))
  := do
  loop
    (fun (iter1, sums1, a1) => ahead.values.Held.bits_loop0_loop0_loop0.body v
      i points v1 step i1 block l iter1 sums1 a1)
    (iter, sums, a)

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::bits]: loop body 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.Held.bits_loop0_loop0.body
  (self : ahead.values.Held) (v : alloc.vec.Vec (Array Std.U64 8#usize))
  (i : Std.Usize) (points : Bool) (v1 : alloc.vec.Vec Std.U32)
  (step : Std.Usize) (i1 : Array Std.Usize 4#usize)
  (block : Slice (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 8#usize)))
  (a : Array Std.U16 13#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U64 8#usize))) × (Array Std.U16 13#usize))
    ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 8#usize))) × (Array
    Std.U16 13#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, a))
  | some l =>
    let (sums1, a1) ←
      ahead.values.Held.bits_loop0_loop0_loop0
        { start := 0#usize, «end» := self.sizes.signers } v i points v1 sums a
        step i1 block l
    ok (cont (iter1, sums1, a1))

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::bits]: loop 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.Held.bits_loop0_loop0
  (self : ahead.values.Held) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 8#usize)) (i : Std.Usize) (points : Bool)
  (v1 : alloc.vec.Vec Std.U32)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 8#usize)))
  (a : Array Std.U16 13#usize) (step : Std.Usize)
  (i1 : Array Std.Usize 4#usize) (block : Slice (Array Std.U64 4#usize)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 8#usize))) × (Array
    Std.U16 13#usize))
  := do
  loop
    (fun (iter1, sums1, a1) => ahead.values.Held.bits_loop0_loop0.body self v i
      points v1 step i1 block iter1 sums1 a1)
    (iter, sums, a)

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::bits]: loop body 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.Held.bits_loop0.body
  (self : ahead.values.Held) (v : alloc.vec.Vec (Array Std.U64 8#usize))
  (i : Std.Usize) (points : Bool) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec (Array Std.U8 32#usize)) (v4 : alloc.vec.Vec Std.I64)
  (f : pingo.field.Fe) (on : pingo.stream.Start)
  (iter : core.ops.range.Range Std.Usize) (four : pingo.stream.Four)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 8#usize)))
  (a : Array Std.U16 13#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.stream.Four ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 8#usize))) × (Array
    Std.U16 13#usize)) ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64
    8#usize))) × (Array Std.U16 13#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, a))
  | some step =>
    let i4 ← pingo.stream.LANES * step
    let i5 ←
      ahead.binary.lanes
        {
          t := i1,
          f := i2,
          me := i3,
          sets := v1,
          groups := v2,
          seeds := v3,
          weights := v4,
          unscale := f
        } i4
    let four1 ←
      ahead.binary.turn
        {
          t := i1,
          f := i2,
          me := i3,
          sets := v1,
          groups := v2,
          seeds := v3,
          weights := v4,
          unscale := f
        } i5 on four
    let (block, four2) ← pingo.stream.Four.block four1
    let (sums1, a1) ←
      ahead.values.Held.bits_loop0_loop0 self
        { start := 0#usize, «end» := pingo.stream.LANES } v i points v1 sums a
        step i5 block
    ok (cont (iter1, four2, sums1, a1))

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::bits]: loop 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.Held.bits_loop0
  (self : ahead.values.Held) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 8#usize)) (i : Std.Usize) (points : Bool)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec (Array Std.U8 32#usize)) (v4 : alloc.vec.Vec Std.I64)
  (f : pingo.field.Fe) (on : pingo.stream.Start) (four : pingo.stream.Four)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 8#usize)))
  (a : Array Std.U16 13#usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 8#usize))) × (Array
    Std.U16 13#usize))
  := do
  loop
    (fun (iter1, four1, sums1, a1) => ahead.values.Held.bits_loop0.body self v
      i points i1 i2 i3 v1 v2 v3 v4 f on iter1 four1 sums1 a1)
    (iter, four, sums, a)

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::bits]: loop body 4:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.Held.bits_loop1_loop0.body
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 8#usize)))
  (x : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (value : pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.field.Fe)
    pingo.field.Fe)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some h =>
    let i ← 1#u64 <<< 32#i32
    let f ← pingo.field.Fe.small i
    let f1 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul value f
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 8#usize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) sums
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) v x
    let i1 ← 7#usize - h
    let i2 ← Array.index_usize a i1
    let f2 ← pingo.field.Fe.small i2
    let value1 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f1 f2
    ok (cont (iter1, value1))

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::bits]: loop 4:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.Held.bits_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 8#usize)))
  (x : Std.Usize) (value : pingo.field.Fe) :
  Result pingo.field.Fe
  := do
  loop
    (fun (iter1, value1) => ahead.values.Held.bits_loop1_loop0.body sums x
      iter1 value1)
    (iter, value)

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::bits]: loop body 3:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.Held.bits_loop1.body
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 8#usize)))
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some x =>
    let value ←
      ahead.values.Held.bits_loop1_loop0 { start := 0#usize, «end» := 8#usize }
        sums x pingo.field.Fe.ZERO
    let v1 ← alloc.vec.Vec.push v value
    ok (cont (iter1, v1))

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::bits]: loop 3:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.Held.bits_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 8#usize)))
  (v : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, v1) => ahead.values.Held.bits_loop1.body sums iter1 v1)
    (iter, v)

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::bits]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.Held.bits
  (self : ahead.values.Held) (p : pingo.engine.Parts) (series : Std.Usize)
  (points : Bool) :
  Result ahead.values.Bits
  := do
  let on ← ahead.values.series_start self.pid series
  let four ← pingo.stream.Four.idle
  let a := Array.repeat 8#usize 0#u64
  let i ← pingo.params.SCORE_BITS * self.sizes.signers
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize core.clone.CloneU64) a i
  let sums ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 8#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) v
  let a1 := Array.repeat 13#usize 0#u16
  let i1 ← pingo.params.SCORE_BITS * self.sizes.signers
  let v1 := alloc.vec.Vec.with_capacity pingo.field.Fe i1
  let i2 := alloc.vec.Vec.len p.seeds.sets
  let i3 ← core.num.Usize.div_ceil i2 pingo.stream.LANES
  let (sums1, a2) ←
    ahead.values.Held.bits_loop0 self { start := 0#usize, «end» := i3 }
      self.phi p.place points p.seeds.t p.seeds.f p.seeds.me p.seeds.sets
      p.seeds.groups p.seeds.seeds p.seeds.weights p.seeds.unscale on four sums
      a1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 8#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) sums1
  let i4 := alloc.vec.Vec.len v2
  let v3 ←
    ahead.values.Held.bits_loop1 { start := 0#usize, «end» := i4 } sums1 v1
  ok { own := a2, points := v3 }

/-- [glaze_helped::ahead::values::ends]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.ends
  (p : pingo.engine.Parts) (signers : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  if p.place < signers
  then let i := Slice.len p.set
       ok (signers, i)
  else ok (0#usize, signers)

/-- [glaze_helped::ahead::values::with]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.with
  (p : pingo.engine.Parts) (other : Std.Usize) (label : Str)
  («name» : Slice Std.U8) :
  Result mldsa.keccak.Stream
  := do
  let a ← Slice.index_usize p.pairs other
  let i ← Slice.index_usize p.set p.place
  let i1 ← 1#u64 <<< i
  let i2 ← Slice.index_usize p.set other
  let i3 ← 1#u64 <<< i2
  let i4 ← lift (i1 ||| i3)
  pingo.stream.one label a i4 «name»

/-- [glaze_helped::ahead::values::hand]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.hand
  (p : pingo.engine.Parts) (signers : Std.Usize) (other : Std.Usize)
  (label : Str) (pid : Array Std.U8 64#usize) (kind : Std.U8)
  («at» : Std.Usize) :
  Result mldsa.keccak.Stream
  := do
  let (helper, signer) ←
    if p.place < signers
    then ok (other, p.place)
    else ok (p.place, other)
  let i ← Slice.index_usize p.set helper
  let i1 ← Slice.index_usize p.set signer
  let s ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let «name» ← pingo.names.input pid s
  let name1 ← alloc.vec.Vec.push «name» kind
  let a ← pingo.hash.number «at»
  let s1 ← lift (Array.to_slice a)
  let name2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 name1 s1
  let s2 := alloc.vec.Vec.deref name2
  ahead.values.with p other label s2

/-- [glaze_helped::ahead::values::big]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.big
  (s : mldsa.keccak.Stream) :
  Result (ahead.binary.Big × mldsa.keccak.Stream)
  := do
  let a := Array.repeat 32#usize 0#u8
  let b ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let a2 := index_mut_back s3
  let b1 := deref_mut_back a2
  let a3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) b1
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
  let b2 ← ahead.binary.Big.decode s4
  ok (b2, s2)

/-- [glaze_helped::ahead::values::handed_big]: loop body 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.handed_big_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize) (values : Slice ahead.binary.Big)
  (s : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    ahead.binary.Big) × mldsa.keccak.Stream) (Slice ahead.binary.Big))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some x =>
    let b ← Slice.index_usize values x
    let (b1, s1) ← ahead.values.big s
    let b2 ← ahead.binary.Big.plus b b1
    let s2 ← Slice.update values x b2
    ok (cont (iter1, s2, s1))

/-- [glaze_helped::ahead::values::handed_big]: loop 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.handed_big_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice ahead.binary.Big)
  (s : mldsa.keccak.Stream) :
  Result (Slice ahead.binary.Big)
  := do
  loop
    (fun (iter1, values1, s1) => ahead.values.handed_big_loop0_loop0.body iter1
      values1 s1)
    (iter, values, s)

/-- [glaze_helped::ahead::values::handed_big]: loop body 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.handed_big_loop0.body
  (d : pingo.params.Derived) (s : Slice Std.Usize) (i : Std.Usize)
  (s1 : pingo.seeds.Seeds) (s2 : Slice (Array Std.U8 32#usize))
  (signers : Std.Usize) (pid : Array Std.U8 64#usize) (kind : Std.U8)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : Slice ahead.binary.Big) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    ahead.binary.Big)) (Slice ahead.binary.Big))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some other =>
    let s3 ←
      ahead.values.hand { d, set := s, place := i, seeds := s1, pairs := s2 }
        signers other (Rust.toStr "pingo/helped-hand-l") pid kind «at»
    let i1 := Slice.len values
    let values1 ←
      ahead.values.handed_big_loop0_loop0 { start := 0#usize, «end» := i1 }
        values s3
    ok (cont (iter1, values1))

/-- [glaze_helped::ahead::values::handed_big]: loop 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.handed_big_loop0
  (iter : core.ops.range.Range Std.Usize) (d : pingo.params.Derived)
  (s : Slice Std.Usize) (i : Std.Usize) (s1 : pingo.seeds.Seeds)
  (s2 : Slice (Array Std.U8 32#usize)) (signers : Std.Usize)
  (pid : Array Std.U8 64#usize) (kind : Std.U8) («at» : Std.Usize)
  (values : Slice ahead.binary.Big) :
  Result (Slice ahead.binary.Big)
  := do
  loop
    (fun (iter1, values1) => ahead.values.handed_big_loop0.body d s i s1 s2
      signers pid kind «at» iter1 values1)
    (iter, values)

/-- [glaze_helped::ahead::values::handed_big]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.handed_big
  (p : pingo.engine.Parts) (signers : Std.Usize) (pid : Array Std.U8 64#usize)
  (kind : Std.U8) («at» : Std.Usize) (values : Slice ahead.binary.Big) :
  Result (Slice ahead.binary.Big)
  := do
  let («from», «to») ← ahead.values.ends p signers
  ahead.values.handed_big_loop0 { start := «from», «end» := «to» } p.d 
    p.set p.place p.seeds p.pairs signers pid kind «at» values

/-- [glaze_helped::ahead::values::handed]: loop body 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.handed_loop0_loop0.body
  (i : Std.Usize) (signers : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : Slice pingo.field.Fe) (s : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    pingo.field.Fe) × mldsa.keccak.Stream) (Slice pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some x =>
    let (y, s1) ← pingo.hash.field s
    let f ←
      if i < signers
      then
        do
        let f1 ← Slice.index_usize values x
        pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub f1 y
      else
        do
        let f1 ← Slice.index_usize values x
        pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f1 y
    let s2 ← Slice.update values x f
    ok (cont (iter1, s2, s1))

/-- [glaze_helped::ahead::values::handed]: loop 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.handed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (signers : Std.Usize)
  (values : Slice pingo.field.Fe) (s : mldsa.keccak.Stream) :
  Result (Slice pingo.field.Fe)
  := do
  loop
    (fun (iter1, values1, s1) => ahead.values.handed_loop0_loop0.body i signers
      iter1 values1 s1)
    (iter, values, s)

/-- [glaze_helped::ahead::values::handed]: loop body 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.handed_loop0.body
  (d : pingo.params.Derived) (s : Slice Std.Usize) (i : Std.Usize)
  (s1 : pingo.seeds.Seeds) (s2 : Slice (Array Std.U8 32#usize))
  (signers : Std.Usize) (pid : Array Std.U8 64#usize) (kind : Std.U8)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : Slice pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    pingo.field.Fe)) (Slice pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some other =>
    let s3 ←
      ahead.values.hand { d, set := s, place := i, seeds := s1, pairs := s2 }
        signers other (Rust.toStr "pingo/helped-hand-p") pid kind «at»
    let i1 := Slice.len values
    let values1 ←
      ahead.values.handed_loop0_loop0 { start := 0#usize, «end» := i1 } i
        signers values s3
    ok (cont (iter1, values1))

/-- [glaze_helped::ahead::values::handed]: loop 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.handed_loop0
  (iter : core.ops.range.Range Std.Usize) (d : pingo.params.Derived)
  (s : Slice Std.Usize) (i : Std.Usize) (s1 : pingo.seeds.Seeds)
  (s2 : Slice (Array Std.U8 32#usize)) (signers : Std.Usize)
  (pid : Array Std.U8 64#usize) (kind : Std.U8) («at» : Std.Usize)
  (values : Slice pingo.field.Fe) :
  Result (Slice pingo.field.Fe)
  := do
  loop
    (fun (iter1, values1) => ahead.values.handed_loop0.body d s i s1 s2 signers
      pid kind «at» iter1 values1)
    (iter, values)

/-- [glaze_helped::ahead::values::handed]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.handed
  (p : pingo.engine.Parts) (signers : Std.Usize) (pid : Array Std.U8 64#usize)
  (kind : Std.U8) («at» : Std.Usize) (values : Slice pingo.field.Fe) :
  Result (Slice pingo.field.Fe)
  := do
  let («from», «to») ← ahead.values.ends p signers
  ahead.values.handed_loop0 { start := «from», «end» := «to» } p.d p.set
    p.place p.seeds p.pairs signers pid kind «at» values

/-- [glaze_helped::ahead::values::kind::SERIES]
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.ahead.values.kind.SERIES : Std.U8 := 1#u8

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::of_series]: loop body 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.Held.of_series_loop0.body
  (a : Array Std.U8 64#usize) (b : Bool) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (count : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 8#usize)) (v1 : alloc.vec.Vec Std.U8)
  (b1 : ahead.fold.Basis) (f : pingo.field.Fe) (b2 : ahead.binary.Big)
  (z : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (d : pingo.params.Derived) (s : Slice Std.Usize) (i4 : Std.Usize)
  (s1 : pingo.seeds.Seeds) (s2 : Slice (Array Std.U8 32#usize))
  (series : Std.Usize)
  (first : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (bits : ahead.values.Bits) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec pingo.field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec
    pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a1 =>
    let i5 ← pingo.params.SCORE_BITS * a1
    let i6 ← a1 + 1#usize
    let i7 ← pingo.params.SCORE_BITS * i6
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        pingo.field.Fe) bits.points { start := i5, «end» := i7 }
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) first
    let s4 := alloc.vec.Vec.deref v2
    let (v3, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) out
    let v4 ←
      ahead.values.Held.weigh
        {
          pid := a,
          sizes :=
            {
              coin := b,
              series := i,
              blocks := i1,
              attempts := i2,
              holders := i3,
              signers := count
            },
          phi := v,
          small := v1,
          basis := b1,
          lambda := f,
          twin := b2,
          powers := z
        } { d, set := s, place := i4, seeds := s1, pairs := s2 } series a1 s3
        s4 v3
    let out1 := deref_mut_back v4
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::of_series]: loop 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.Held.of_series_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (b : Bool) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (count : Std.Usize) (v : alloc.vec.Vec (Array Std.U64 8#usize))
  (v1 : alloc.vec.Vec Std.U8) (b1 : ahead.fold.Basis) (f : pingo.field.Fe)
  (b2 : ahead.binary.Big)
  (z : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (d : pingo.params.Derived) (s : Slice Std.Usize) (i4 : Std.Usize)
  (s1 : pingo.seeds.Seeds) (s2 : Slice (Array Std.U8 32#usize))
  (series : Std.Usize)
  (first : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (bits : ahead.values.Bits)
  (out : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  loop
    (fun (iter1, out1) => ahead.values.Held.of_series_loop0.body a b i i1 i2 i3
      count v v1 b1 f b2 z d s i4 s1 s2 series first bits iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::of_series]: loop body 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.Held.of_series_loop1.body
  (s : ahead.values.Screens) (weight : pingo.field.Fe) (small : Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (twin : zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec pingo.field.Fe)) × (zeroize.Zeroizing (alloc.vec.Vec
    ahead.binary.Big))) ((zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) ×
    (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, twin))
  | some a =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) out
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) s.prime
    let i ← 1#usize + a
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 i
    let f1 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul weight f
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) s.prime
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v2 0#usize
    let f3 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f1 f2
    let v3 ← alloc.vec.Vec.push v f3
    let (v4, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        ahead.binary.Big.Insts.ZeroizeZeroize) twin
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        ahead.binary.Big.Insts.ZeroizeZeroize) s.binary
    let i1 ← 1#usize + a
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ahead.binary.Big) v5 i1
    let v6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        ahead.binary.Big.Insts.ZeroizeZeroize) s.binary
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ahead.binary.Big) v6 0#usize
    let b2 ← ahead.binary.Big.times b b1
    let b3 ← ahead.binary.Big.scale b2 small
    let v7 ← alloc.vec.Vec.push v4 b3
    let twin1 := deref_mut_back1 v7
    let out1 := deref_mut_back v3
    ok (cont (iter1, out1, twin1))

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::of_series]: loop 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.Held.of_series_loop1
  (iter : core.ops.range.Range Std.Usize) (s : ahead.values.Screens)
  (weight : pingo.field.Fe) (small : Std.U8)
  (out : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (twin : zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) ×
    (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)))
  := do
  loop
    (fun (iter1, out1, twin1) => ahead.values.Held.of_series_loop1.body s
      weight small iter1 out1 twin1)
    (iter, out, twin)

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::of_series]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.Held.of_series
  (self : ahead.values.Held) (p : pingo.engine.Parts) (series : Std.Usize)
  (s : ahead.values.Screens) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) ×
    (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)))
  := do
  let t := Slice.len p.set
  let v ← pingo.seeds.lagrange t
  let weight ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pingo.field.Fe)
      v p.place
  let small ← ahead.binary.lagrange t p.place
  let first ← ahead.values.Held.first self series weight
  let bits ← ahead.values.Held.bits self p series true
  let i ← ahead.Sizes.of_series self.sizes
  let v1 := alloc.vec.Vec.with_capacity pingo.field.Fe i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pingo.field.Fe.Insts.ZeroizeZeroize) v1
  let out1 ←
    ahead.values.Held.of_series_loop0
      { start := 0#usize, «end» := self.sizes.signers } self.pid
      self.sizes.coin self.sizes.series self.sizes.blocks self.sizes.attempts
      self.sizes.holders self.sizes.signers self.phi self.small self.basis
      self.lambda self.twin self.powers p.d p.set p.place p.seeds p.pairs
      series first bits out
  let y ← ahead.values.Held.of_bits self p series
  let i1 ← 1#usize + self.sizes.signers
  let v2 := alloc.vec.Vec.with_capacity ahead.binary.Big i1
  let twin ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      ahead.binary.Big.Insts.ZeroizeZeroize) v2
  let (v3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize
      ahead.binary.Big.Insts.ZeroizeZeroize) twin
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize
      ahead.binary.Big.Insts.ZeroizeZeroize) y
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      ahead.binary.Big) v4 0#usize
  let b1 ← ahead.binary.Big.times self.twin b
  let v5 ← alloc.vec.Vec.push v3 b1
  let twin1 := deref_mut_back v5
  let (out2, twin2) ←
    ahead.values.Held.of_series_loop1
      { start := 0#usize, «end» := self.sizes.signers } s weight small out1
      twin1
  let (v6, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      out2
  let (s1, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v6)
  let s2 ←
    ahead.values.handed p self.sizes.signers self.pid ahead.values.kind.SERIES
      series s1
  let (v7, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize
      ahead.binary.Big.Insts.ZeroizeZeroize) twin2
  let (s3, deref_mut_back4) ← lift (alloc.vec.Vec.deref_mut v7)
  let s4 ←
    ahead.values.handed_big p self.sizes.signers self.pid
      ahead.values.kind.SERIES series s3
  let v8 := deref_mut_back2 s2
  let out3 := deref_mut_back1 v8
  let v9 := deref_mut_back4 s4
  let twin3 := deref_mut_back3 v9
  ok (out3, twin3)

/-- [glaze_helped::ahead::values::common]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.common
  (p : pingo.engine.Parts) (label : Str) («name» : Slice Std.U8)
  (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let known ← pingo.seeds.Seeds.known p.seeds label «name» s count
  let (v, _) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault pingo.field.Fe)
      known.points.fields
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    pingo.field.Fe.Insts.ZeroizeZeroize) v

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::screens]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.Held.screens
  (self : ahead.values.Held) (p : pingo.engine.Parts) (series : Std.Usize) :
  Result ahead.values.Screens
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ series ]))
  let «name» ← pingo.names.input self.pid s
  let i ← 1#usize + self.sizes.signers
  let v := alloc.vec.Vec.with_capacity pingo.field.Fe i
  let prime ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pingo.field.Fe.Insts.ZeroizeZeroize) v
  let i1 ← 1#usize + self.sizes.signers
  let v1 := alloc.vec.Vec.with_capacity ahead.binary.Big i1
  let binary ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      ahead.binary.Big.Insts.ZeroizeZeroize) v1
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      prime
  let s1 := alloc.vec.Vec.deref «name»
  let z ← ahead.values.common p (Rust.toStr "pingo/helped-screen-p") s1 1#usize
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      z
  let s2 := alloc.vec.Vec.deref v3
  let v4 ←
    alloc.vec.Vec.extend_from_slice pingo.field.Fe.Insts.CoreCloneClone v2 s2
  let prime1 := deref_mut_back v4
  let (v5, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      prime1
  let s3 := alloc.vec.Vec.deref «name»
  let z1 ←
    ahead.values.common p (Rust.toStr "pingo/helped-factor-p") s3 self.sizes.signers
  let v6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      z1
  let s4 := alloc.vec.Vec.deref v6
  let v7 ←
    alloc.vec.Vec.extend_from_slice pingo.field.Fe.Insts.CoreCloneClone v5 s4
  let (v8, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize
      ahead.binary.Big.Insts.ZeroizeZeroize) binary
  let s5 := alloc.vec.Vec.deref self.small
  let s6 := alloc.vec.Vec.deref «name»
  let z2 ←
    ahead.binary.common p.seeds s5 (Rust.toStr "pingo/helped-screen-l") s6 1#usize
  let v9 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize
      ahead.binary.Big.Insts.ZeroizeZeroize) z2
  let s7 := alloc.vec.Vec.deref v9
  let v10 ←
    alloc.vec.Vec.extend_from_slice ahead.binary.Big.Insts.CoreCloneClone v8 s7
  let binary1 := deref_mut_back2 v10
  let (v11, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize
      ahead.binary.Big.Insts.ZeroizeZeroize) binary1
  let s8 := alloc.vec.Vec.deref self.small
  let s9 := alloc.vec.Vec.deref «name»
  let z3 ←
    ahead.binary.common p.seeds s8 (Rust.toStr "pingo/helped-factor-l") s9
      self.sizes.signers
  let v12 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize
      ahead.binary.Big.Insts.ZeroizeZeroize) z3
  let s10 := alloc.vec.Vec.deref v12
  let v13 ←
    alloc.vec.Vec.extend_from_slice ahead.binary.Big.Insts.CoreCloneClone v11
      s10
  let prime2 := deref_mut_back1 v7
  let binary2 := deref_mut_back3 v13
  ok { prime := prime2, binary := binary2 }

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::gap]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.Held.gap
  (self : ahead.values.Held) (series : Std.Usize) (z : pingo.field.Fe) :
  Result pingo.field.Fe
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      self.powers
  let i ← ahead.powers.TOP + 1#usize
  let i1 ← i * series
  let i2 ← i1 + 1#usize
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pingo.field.Fe)
      v i2
  let f1 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul z self.lambda
  pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub f f1

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::basis]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.Held.impl.basis
  (self : ahead.values.Held) : Result ahead.fold.Basis := do
  ok self.basis

/-- [glaze_helped::ahead::values::late_known]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.late_known
  (p : pingo.engine.Parts) (pid : Array Std.U8 64#usize) (series : Std.Usize)
  (folds : Std.Usize) :
  Result pingo.seeds.Known
  := do
  let i ← Slice.index_usize p.set p.place
  let s ← lift (Array.to_slice (Array.make 2#usize [ series, i ]))
  let v ← pingo.names.input pid s
  let s1 := alloc.vec.Vec.deref v
  let a ← pingo.params.SIZES
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a
      { start := pingo.params.LEAF }
  pingo.seeds.Seeds.known p.seeds ahead.values.LATE s1 s2 folds

/-- [glaze_helped::ahead::values::write]: loop body 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.write_loop.body
  (values : Slice pingo.field.Fe) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let f ← Slice.index_usize values x
    let a ← pingo.field.Fe.encode f
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::values::write]: loop 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.write_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice pingo.field.Fe)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => ahead.values.write_loop.body values iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::values::write]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.write
  (values : Slice pingo.field.Fe) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len values
  let i1 ← 32#usize * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len values
  let out1 ←
    ahead.values.write_loop { start := 0#usize, «end» := i2 } values out
  let s := alloc.vec.Vec.deref out1
  ct.open_slice core.marker.CopyU8 s
  ok out1

/-- [glaze_helped::ahead::values::read]: loop body 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.read_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : pingo.wire.Reader)
  (out : alloc.vec.Vec pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.wire.Reader ×
    (alloc.vec.Vec pingo.field.Fe)) (core.result.Result (alloc.vec.Vec
    pingo.field.Fe) pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some x =>
    let out1 ← alloc.vec.Vec.push out pingo.field.Fe.ZERO
    let (r1, r2) ← pingo.wire.Reader.field r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          pingo.field.Fe) out1 x
      let out2 := index_mut_back val
      ok (cont (iter1, r2, out2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec pingo.field.Fe) (core.convert.FromSame pingo.Abort)
          residual
      ok (done r3)

/-- [glaze_helped::ahead::values::read]: loop 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.read_loop
  (iter : core.ops.range.Range Std.Usize) (r : pingo.wire.Reader)
  (out : alloc.vec.Vec pingo.field.Fe) :
  Result (core.result.Result (alloc.vec.Vec pingo.field.Fe) pingo.Abort)
  := do
  loop
    (fun (iter1, r1, out1) => ahead.values.read_loop.body iter1 r1 out1)
    (iter, r, out)

/-- [glaze_helped::ahead::values::read]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.read
  (bytes : Slice Std.U8) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec pingo.field.Fe) pingo.Abort)
  := do
  let r ← pingo.wire.Reader.new bytes
  let out := alloc.vec.Vec.with_capacity pingo.field.Fe count
  let i := Slice.len bytes
  let i1 ← 32#usize * count
  if i != i1
  then ok (core.result.Result.Err pingo.Abort.Malformed)
  else ahead.values.read_loop { start := 0#usize, «end» := count } r out

/-- [glaze_helped::ahead::values::coin]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.coin
  (p : pingo.engine.Parts) (pid : Array Std.U8 64#usize) (series : Std.Usize) :
  Result pingo.field.Fe
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ series ]))
  let v ← pingo.names.input pid s
  let s1 := alloc.vec.Vec.deref v
  let z ← ahead.values.common p (Rust.toStr "pingo/helped-first-coin") s1 1#usize
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      z
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pingo.field.Fe) v1
    0#usize

/-- [glaze_helped::ahead::values::pad]: loop body 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.pad_loop0_loop0.body
  (i : Std.Usize) (other : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : Slice pingo.field.Fe) (s : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    pingo.field.Fe) × mldsa.keccak.Stream) (Slice pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some x =>
    let (y, s1) ← pingo.hash.field s
    let f ←
      if other > i
      then
        do
        let f1 ← Slice.index_usize values x
        pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f1 y
      else
        do
        let f1 ← Slice.index_usize values x
        pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub f1 y
    let s2 ← Slice.update values x f
    ok (cont (iter1, s2, s1))

/-- [glaze_helped::ahead::values::pad]: loop 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.pad_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (values : Slice pingo.field.Fe) (other : Std.Usize) (s : mldsa.keccak.Stream)
  :
  Result (Slice pingo.field.Fe)
  := do
  loop
    (fun (iter1, values1, s1) => ahead.values.pad_loop0_loop0.body i other
      iter1 values1 s1)
    (iter, values, s)

/-- [glaze_helped::ahead::values::pad]: loop body 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.pad_loop0.body
  (d : pingo.params.Derived) (s : Slice Std.Usize) (i : Std.Usize)
  (s1 : pingo.seeds.Seeds) (s2 : Slice (Array Std.U8 32#usize)) (label : Str)
  («name» : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (values : Slice pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    pingo.field.Fe)) (Slice pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some other =>
    if other != i
    then
      let s3 ←
        ahead.values.with { d, set := s, place := i, seeds := s1, pairs := s2 }
          other label «name»
      let i1 := Slice.len values
      let values1 ←
        ahead.values.pad_loop0_loop0 { start := 0#usize, «end» := i1 } i values
          other s3
      ok (cont (iter1, values1))
    else ok (cont (iter1, values))

/-- [glaze_helped::ahead::values::pad]: loop 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.pad_loop0
  (iter : core.ops.range.Range Std.Usize) (d : pingo.params.Derived)
  (s : Slice Std.Usize) (i : Std.Usize) (s1 : pingo.seeds.Seeds)
  (s2 : Slice (Array Std.U8 32#usize)) (label : Str) («name» : Slice Std.U8)
  (values : Slice pingo.field.Fe) :
  Result (Slice pingo.field.Fe)
  := do
  loop
    (fun (iter1, values1) => ahead.values.pad_loop0.body d s i s1 s2 label
      «name» iter1 values1)
    (iter, values)

/-- [glaze_helped::ahead::values::pad]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.values.pad
  (p : pingo.engine.Parts) (count : Std.Usize) (label : Str)
  («name» : Slice Std.U8) (values : Slice pingo.field.Fe) :
  Result (Slice pingo.field.Fe)
  := do
  ahead.values.pad_loop0 { start := 0#usize, «end» := count } p.d p.set 
    p.place p.seeds p.pairs label «name» values

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::of_scores]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.Held.of_scores
  (self : ahead.values.Held) (p : pingo.engine.Parts) (b : Std.Usize)
  (attempts : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big))
  := do
  let s := alloc.vec.Vec.deref self.small
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ b ]))
  let v ← pingo.names.input self.pid s1
  let s2 := alloc.vec.Vec.deref v
  ahead.binary.bits p.seeds s pingo.seeds.BIT s2 self.sizes.signers attempts

/-- [glaze_helped::ahead::values::kind::BLOCK]
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.ahead.values.kind.BLOCK : Std.U8 := 2#u8

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::of_block]: loop body 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.Held.of_block_loop.body
  (b : ahead.binary.Big) (iter : core.ops.range.Range Std.Usize)
  (y : zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec ahead.binary.Big))) (zeroize.Zeroizing (alloc.vec.Vec
    ahead.binary.Big)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some k =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        ahead.binary.Big.Insts.ZeroizeZeroize) y
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ahead.binary.Big) v k
    let b2 ← ahead.binary.Big.times b b1
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        ahead.binary.Big.Insts.ZeroizeZeroize) y
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        ahead.binary.Big) v1 k
    let v2 := index_mut_back b2
    let y1 := deref_mut_back v2
    ok (cont (iter1, y1))

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::of_block]: loop 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.Held.of_block_loop
  (iter : core.ops.range.Range Std.Usize) (b : ahead.binary.Big)
  (y : zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big))
  := do
  loop
    (fun (iter1, y1) => ahead.values.Held.of_block_loop.body b iter1 y1)
    (iter, y)

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::of_block]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.Held.of_block
  (self : ahead.values.Held) (p : pingo.engine.Parts) (b : Std.Usize)
  (attempts : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big))
  := do
  let y ← ahead.values.Held.of_scores self p b attempts
  let y1 ←
    ahead.values.Held.of_block_loop { start := 0#usize, «end» := attempts }
      self.twin y
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize
      ahead.binary.Big.Insts.ZeroizeZeroize) y1
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ←
    ahead.values.handed_big p self.sizes.signers self.pid
      ahead.values.kind.BLOCK b s
  let v1 := deref_mut_back1 s1
  ok (deref_mut_back v1)

/-- [glaze_helped::ahead::values::pad_big]: loop body 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.pad_big_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize) (values : Slice ahead.binary.Big)
  (s : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    ahead.binary.Big) × mldsa.keccak.Stream) (Slice ahead.binary.Big))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some x =>
    let b ← Slice.index_usize values x
    let (b1, s1) ← ahead.values.big s
    let b2 ← ahead.binary.Big.plus b b1
    let s2 ← Slice.update values x b2
    ok (cont (iter1, s2, s1))

/-- [glaze_helped::ahead::values::pad_big]: loop 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.pad_big_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice ahead.binary.Big)
  (s : mldsa.keccak.Stream) :
  Result (Slice ahead.binary.Big)
  := do
  loop
    (fun (iter1, values1, s1) => ahead.values.pad_big_loop0_loop0.body iter1
      values1 s1)
    (iter, values, s)

/-- [glaze_helped::ahead::values::pad_big]: loop body 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.pad_big_loop0.body
  (d : pingo.params.Derived) (s : Slice Std.Usize) (i : Std.Usize)
  (s1 : pingo.seeds.Seeds) (s2 : Slice (Array Std.U8 32#usize)) (label : Str)
  («name» : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (values : Slice ahead.binary.Big) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    ahead.binary.Big)) (Slice ahead.binary.Big))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some other =>
    if other != i
    then
      let s3 ←
        ahead.values.with { d, set := s, place := i, seeds := s1, pairs := s2 }
          other label «name»
      let i1 := Slice.len values
      let values1 ←
        ahead.values.pad_big_loop0_loop0 { start := 0#usize, «end» := i1 }
          values s3
      ok (cont (iter1, values1))
    else ok (cont (iter1, values))

/-- [glaze_helped::ahead::values::pad_big]: loop 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.pad_big_loop0
  (iter : core.ops.range.Range Std.Usize) (d : pingo.params.Derived)
  (s : Slice Std.Usize) (i : Std.Usize) (s1 : pingo.seeds.Seeds)
  (s2 : Slice (Array Std.U8 32#usize)) (label : Str) («name» : Slice Std.U8)
  (values : Slice ahead.binary.Big) :
  Result (Slice ahead.binary.Big)
  := do
  loop
    (fun (iter1, values1) => ahead.values.pad_big_loop0.body d s i s1 s2 label
      «name» iter1 values1)
    (iter, values)

/-- [glaze_helped::ahead::values::pad_big]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.values.pad_big
  (p : pingo.engine.Parts) (count : Std.Usize) (label : Str)
  («name» : Slice Std.U8) (values : Slice ahead.binary.Big) :
  Result (Slice ahead.binary.Big)
  := do
  ahead.values.pad_big_loop0 { start := 0#usize, «end» := count } p.d 
    p.set p.place p.seeds p.pairs label «name» values

/-- [glaze_helped::ahead::pool::write_big]: loop body 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.pool.write_big_loop.body
  (values : Slice ahead.binary.Big) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let b ← Slice.index_usize values x
    let a ← ahead.binary.Big.encode b
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::pool::write_big]: loop 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.pool.write_big_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice ahead.binary.Big)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => ahead.pool.write_big_loop.body values iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::pool::write_big]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.write_big
  (values : Slice ahead.binary.Big) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let «from» := alloc.vec.Vec.len out
  let i := Slice.len values
  let out1 ←
    ahead.pool.write_big_loop { start := 0#usize, «end» := i } values out
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      out1 { start := «from» }
  ct.open_slice core.marker.CopyU8 s
  ok out1

/-- [glaze_helped::ahead::values::{impl core::ops::drop::Drop for glaze_helped::ahead::values::Held}::drop]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.Held.Insts.CoreOpsDropDrop.drop
  (self : ahead.values.Held) : Result ahead.values.Held := do
  let f ← pingo.field.Fe.Insts.ZeroizeZeroize.zeroize self.lambda
  let b ← ahead.binary.Big.Insts.ZeroizeZeroize.zeroize self.twin
  ok { self with lambda := f, twin := b }

/-- [glaze_helped::ahead::values::blind]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.blind
  (p : pingo.engine.Parts) (pid : Array Std.U8 64#usize) :
  Result pingo.field.Fe
  := do
  let s ← lift (Array.to_slice pid)
  let z ← ahead.values.common p (Rust.toStr "pingo/helped-blind-p") s 1#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      z
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pingo.field.Fe) v
    0#usize

/-- [glaze_helped::ahead::values::weights]: loop body 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.weights_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (ratio : alloc.vec.Vec pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ratio)
  | some u =>
    let i1 ← lift (UScalar.hcast .I128 u)
    let i2 ← lift (UScalar.hcast .I128 i)
    let i3 ← i1 - i2
    let f ← pingo.field.Fe.signed i3
    let i4 ← lift (UScalar.cast .U64 u)
    let i5 ← i4 + 1#u64
    let f1 ← pingo.field.Fe.small i5
    let f2 ← pingo.field.Fe.inverse f1
    let f3 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f f2
    let ratio1 ← alloc.vec.Vec.push ratio f3
    ok (cont (iter1, ratio1))

/-- [glaze_helped::ahead::values::weights]: loop 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.weights_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (ratio : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, ratio1) => ahead.values.weights_loop0.body i iter1 ratio1)
    (iter, ratio)

/-- [glaze_helped::ahead::values::weights]: loop body 2:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.weights_loop1_loop0.body
  (v : alloc.vec.Vec Std.U32) (ratio : alloc.vec.Vec pingo.field.Fe)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (phi : pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.field.Fe)
    pingo.field.Fe)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done phi)
  | some u =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i2 ← i1 >>> u
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          pingo.field.Fe) ratio u
      let phi1 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul phi f
      ok (cont (iter1, phi1))
    else ok (cont (iter1, phi))

/-- [glaze_helped::ahead::values::weights]: loop 2:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.weights_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (ratio : alloc.vec.Vec pingo.field.Fe) (i : Std.Usize) (phi : pingo.field.Fe)
  :
  Result pingo.field.Fe
  := do
  loop
    (fun (iter1, phi1) => ahead.values.weights_loop1_loop0.body v ratio i iter1
      phi1)
    (iter, phi)

/-- [glaze_helped::ahead::values::weights]: loop body 3:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.weights_loop1_loop1.body
  (words : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (halves : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done halves)
  | some h =>
    let i ← h / 2#usize
    let i1 ← Array.index_usize words i
    let i2 ← h % 2#usize
    let i3 ← 32#usize * i2
    let i4 ← i1 >>> i3
    let i5 ← lift (i4 &&& 4294967295#u64)
    let a ← Array.update halves h i5
    ok (cont (iter1, a))

/-- [glaze_helped::ahead::values::weights]: loop 3:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.weights_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U64 4#usize)
  (halves : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, halves1) => ahead.values.weights_loop1_loop1.body words iter1
      halves1)
    (iter, halves)

/-- [glaze_helped::ahead::values::weights]: loop body 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.weights_loop1.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (ratio : alloc.vec.Vec pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let phi ←
      ahead.values.weights_loop1_loop0 { start := 0#usize, «end» := i } v ratio
        i1 pingo.field.Fe.ONE
    let words ← pingo.field.Fe.words phi
    let halves := Array.repeat 8#usize 0#u64
    let halves1 ←
      ahead.values.weights_loop1_loop1 { start := 0#usize, «end» := 8#usize }
        words halves
    let out1 ← alloc.vec.Vec.push out halves1
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::values::weights]: loop 1:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.weights_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U32) (ratio : alloc.vec.Vec pingo.field.Fe)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, out1) => ahead.values.weights_loop1.body i v ratio iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::values::weights]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.weights
  (s : pingo.seeds.Seeds) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  let ratio := alloc.vec.Vec.with_capacity pingo.field.Fe s.t
  let ratio1 ←
    ahead.values.weights_loop0 { start := 0#usize, «end» := s.t } s.me ratio
  let i := alloc.vec.Vec.len s.sets
  let out := alloc.vec.Vec.with_capacity (Array Std.U64 8#usize) i
  let i1 := alloc.vec.Vec.len s.sets
  ahead.values.weights_loop1 { start := 0#usize, «end» := i1 } s.t s.sets
    ratio1 out

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::new]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.Held.new
  (p : pingo.engine.Parts) (pid : Array Std.U8 64#usize) (sizes : ahead.Sizes)
  (powers : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result ahead.values.Held
  := do
  let small ← ahead.binary.weights p.seeds
  let s := alloc.vec.Vec.deref small
  let s1 ← lift (Array.to_slice pid)
  let z ←
    ahead.binary.common p.seeds s (Rust.toStr "pingo/helped-blind-l") s1 1#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize
      ahead.binary.Big.Insts.ZeroizeZeroize) z
  let twin ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      ahead.binary.Big) v 0#usize
  let v1 ← ahead.values.weights p.seeds
  let b ← ahead.fold.Basis.new sizes.coin
  let f ← ahead.values.blind p pid
  let i := Slice.len p.set
  let i1 ← ahead.binary.lagrange i p.place
  let b1 ← ahead.binary.Big.scale twin i1
  ok
    { pid, sizes, phi := v1, small, basis := b, lambda := f, twin := b1, powers
    }

/-- [glaze_helped::ahead::values::early_known]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.early_known
  (p : pingo.engine.Parts) (pid : Array Std.U8 64#usize) (series : Std.Usize) :
  Result pingo.seeds.Known
  := do
  let i ← Slice.index_usize p.set p.place
  let s ← lift (Array.to_slice (Array.make 2#usize [ series, i ]))
  let v ← pingo.names.input pid s
  let s1 := alloc.vec.Vec.deref v
  let a ← pingo.params.SIZES
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
      { «end» := pingo.params.LEAF }
  pingo.seeds.Seeds.known p.seeds ahead.values.EARLY s1 s2 0#usize

/-- [glaze_helped::ahead::values::KAPPA_MASK]
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.ahead.values.KAPPA_MASK : Str := Rust.toStr "pingo/kappa"

/-- [glaze_helped::ahead::values::kappa_known]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.kappa_known
  (p : pingo.engine.Parts) (pid : Array Std.U8 64#usize) :
  Result pingo.seeds.Known
  := do
  let i ← Slice.index_usize p.set p.place
  let s ← lift (Array.to_slice (Array.make 2#usize [ 0#usize, i ]))
  let v ← pingo.names.input pid s
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice pingo.names.KAPPA_SIZES)
  pingo.seeds.Seeds.known p.seeds ahead.values.KAPPA_MASK s1 s2 0#usize

/-- [glaze_helped::ahead::values::kappa_points]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.kappa_points
  (p : pingo.engine.Parts) (pid : Array Std.U8 64#usize) (a : Std.Usize) :
  Result pingo.seeds.Points
  := do
  let i ← Slice.index_usize p.set a
  let s ← lift (Array.to_slice (Array.make 2#usize [ 0#usize, i ]))
  let v ← pingo.names.input pid s
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice pingo.names.KAPPA_SIZES)
  pingo.seeds.Seeds.points p.seeds a ahead.values.KAPPA_MASK s1 s2 0#usize

/-- [glaze_helped::ahead::values::kind::POOL]
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.ahead.values.kind.POOL : Std.U8 := 0#u8

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::of_pool]: loop body 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.values.Held.of_pool_loop.body
  (a : Array Std.U8 64#usize) (d : pingo.params.Derived) (s : Slice Std.Usize)
  (i : Std.Usize) (s1 : pingo.seeds.Seeds) (s2 : Slice (Array Std.U8 32#usize))
  (one : pingo.field.Fe) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec pingo.field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec
    pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a1 =>
    let p ←
      ahead.values.kappa_points
        { d, set := s, place := i, seeds := s1, pairs := s2 } a a1
    let s3 := alloc.vec.Vec.deref p.ints
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) out
    let v1 ← ahead.values.add_times one s3 v
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::of_pool]: loop 0:
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.values.Held.of_pool_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (d : pingo.params.Derived) (s : Slice Std.Usize) (i : Std.Usize)
  (s1 : pingo.seeds.Seeds) (s2 : Slice (Array Std.U8 32#usize))
  (out : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (one : pingo.field.Fe) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  loop
    (fun (iter1, out1) => ahead.values.Held.of_pool_loop.body a d s i s1 s2 one
      iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::values::{glaze_helped::ahead::values::Held}::of_pool]:
    Source: 'glaze/helped/src/ahead/values.rs' -/
def _root_.glaze_helped.ahead.values.Held.of_pool
  (self : ahead.values.Held) (p : pingo.engine.Parts) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) ×
    (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)))
  := do
  let i ← pingo.params.KAPPA * self.sizes.signers
  let i1 ← 1#usize + i
  let v := alloc.vec.Vec.with_capacity pingo.field.Fe i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pingo.field.Fe.Insts.ZeroizeZeroize) v
  let i2 := Slice.len p.set
  let v1 ← pingo.seeds.lagrange i2
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pingo.field.Fe)
      v1 p.place
  let one ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f self.lambda
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      out
  let v3 ← alloc.vec.Vec.push v2 one
  let out1 := deref_mut_back v3
  let out2 ←
    ahead.values.Held.of_pool_loop
      { start := 0#usize, «end» := self.sizes.signers } self.pid p.d 
      p.set p.place p.seeds p.pairs out1 one
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ self.twin ] : Array
      ahead.binary.Big 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let twin ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      ahead.binary.Big.Insts.ZeroizeZeroize) ret
  let (v4, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      out2
  let (s, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v4)
  let s1 ←
    ahead.values.handed p self.sizes.signers self.pid ahead.values.kind.POOL
      0#usize s
  let (v5, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize
      ahead.binary.Big.Insts.ZeroizeZeroize) twin
  let (s2, deref_mut_back4) ← lift (alloc.vec.Vec.deref_mut v5)
  let s3 ←
    ahead.values.handed_big p self.sizes.signers self.pid
      ahead.values.kind.POOL 0#usize s2
  let v6 := deref_mut_back2 s1
  let out3 := deref_mut_back1 v6
  let v7 := deref_mut_back4 s3
  let twin1 := deref_mut_back3 v7
  ok (out3, twin1)

/-- Trait implementation: [glaze_helped::ahead::values::{impl core::ops::drop::Drop for glaze_helped::ahead::values::Held}]
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.values.Held.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  ahead.values.Held := {
  drop := ahead.values.Held.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [glaze_helped::ahead::values::{impl core::ops::drop::Drop for glaze_helped::ahead::values::Bits}]
    Source: 'glaze/helped/src/ahead/values.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.values.Bits.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  ahead.values.Bits := {
  drop := ahead.values.Bits.Insts.CoreOpsDropDrop.drop
}

end glaze_helped
