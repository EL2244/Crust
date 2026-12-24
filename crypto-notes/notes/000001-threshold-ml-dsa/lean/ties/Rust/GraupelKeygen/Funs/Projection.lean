-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
import Rust.GraupelKeygen.Funs.Draws
import Rust.GraupelKeygen.Funs.Upload
import Rust.GraupelKeygen.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel_keygen::projection::HIGH]
    Source: 'graupel/keygen/src/projection.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.projection.HIGH : Result Std.I128 := 1#i128 <<< 16#i32

/-- [graupel_keygen::projection::entry]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.entry (code : Std.U8) : Result Std.I16 := do
  let i ← lift (code &&& 1#u8)
  let i1 ← lift (UScalar.hcast .I16 i)
  let i2 ← lift (code &&& 2#u8)
  let i3 ← lift (UScalar.hcast .I16 i2)
  let i4 ← 1#i16 - i3
  i1 * i4

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::transposed]: loop body 2:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.Projection.transposed_loop0_loop0_loop0.body
  (beta : Slice Std.U64) (four : Std.Usize) (code : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let i ← 2#usize * k
    let i1 ← code >>> i
    let i2 ← lift (UScalar.cast .U8 i1)
    let i3 ← projection.entry i2
    let i4 ← lift (IScalar.cast .I64 i3)
    let i5 ← 4#usize * four
    let i6 ← i5 + k
    let i7 ← Slice.index_usize beta i6
    let i8 ← lift (UScalar.hcast .I64 i7)
    let i9 ← i4 * i8
    let i10 ← Array.index_usize sums code
    let i11 ← i10 + i9
    let a ← Array.update sums code i11
    ok (cont (iter1, a))

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::transposed]: loop 2:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.Projection.transposed_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (beta : Slice Std.U64)
  (four : Std.Usize) (sums : Array Std.I64 256#usize) (code : Std.Usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, sums1) =>
      projection.Projection.transposed_loop0_loop0_loop0.body beta four code
      iter1 sums1)
    (iter, sums)

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::transposed]: loop body 1:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.Projection.transposed_loop0_loop0.body
  (beta : Slice Std.U64) (four : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some code =>
    let sums1 ←
      projection.Projection.transposed_loop0_loop0_loop0
        { start := 0#usize, «end» := 4#usize } beta four sums code
    ok (cont (iter1, sums1))

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::transposed]: loop 1:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.Projection.transposed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (beta : Slice Std.U64)
  (four : Std.Usize) (sums : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, sums1) => projection.Projection.transposed_loop0_loop0.body
      beta four iter1 sums1)
    (iter, sums)

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::transposed]: loop body 3:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.Projection.transposed_loop0_loop1.body
  (sums : Array Std.I64 256#usize) (column : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) out i
    let i2 ← Slice.index_usize column i
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← Array.index_usize sums i3
    let i5 ← lift (core.num.I64.wrapping_add i1 i4)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        out i
    let out1 := index_mut_back i5
    ok (cont (iter1, out1))

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::transposed]: loop 3:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.Projection.transposed_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64)
  (sums : Array Std.I64 256#usize) (column : Slice Std.U8) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, out1) => projection.Projection.transposed_loop0_loop1.body
      sums column iter1 out1)
    (iter, out)

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::transposed]: loop body 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.Projection.transposed_loop0.body
  (self : projection.Projection) (beta : Slice Std.U64) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some four =>
    let sums := Array.repeat 256#usize 0#i64
    let sums1 ←
      projection.Projection.transposed_loop0_loop0
        { start := 0#usize, «end» := 256#usize } beta four sums
    let i ← four * draws.places.MAIN
    let i1 ← four * draws.places.MAIN
    let i2 ← i1 + count
    let column ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        self.columns { start := i, «end» := i2 }
    let out1 ←
      projection.Projection.transposed_loop0_loop1
        { start := 0#usize, «end» := count } out sums1 column
    ok (cont (iter1, out1))

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::transposed]: loop 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.Projection.transposed_loop0
  (iter : core.ops.range.Range Std.Usize) (self : projection.Projection)
  (beta : Slice Std.U64) (count : Std.Usize) (out : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, out1) => projection.Projection.transposed_loop0.body self beta
      count iter1 out1)
    (iter, out)

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::transposed]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.Projection.transposed
  (self : projection.Projection) (beta : Slice Std.U64) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.I64)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneI64 0#i64 count
  let i ← draws.places.PROJECTION / 4#usize
  projection.Projection.transposed_loop0 { start := 0#usize, «end» := i } self
    beta count out

/-- [graupel_keygen::projection::width]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.width (group : Std.Usize) : Result Std.U32 := do
  if group < draws.places.LONG_GROUPS
  then ok 16#u32
  else let i ← draws.places.GROUPS
       if group < i
       then ok 22#u32
       else ok 38#u32

/-- [graupel_keygen::projection::ALL_GROUPS]
    Source: 'graupel/keygen/src/projection.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.projection.ALL_GROUPS : Result Std.Usize := do
  let i ← draws.places.GROUPS
  i + 1#usize

/-- [graupel_keygen::projection::masked]: loop body 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.masked_loop.body
  (sums : Slice Std.I128) (masks : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize)
  (raised : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) («over» : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64)) × Std.I128) ((zeroize.Zeroizing (alloc.vec.Vec
    Std.U64)) × Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (raised, «over»))
  | some i =>
    let i1 ← draws.places.GROUPS
    let i2 ← i1 * draws.places.PROJECTION
    let high ←
      if i >= i2
      then
        do
        let i3 ← i + draws.places.PROJECTION
        let i4 ← Slice.index_usize masks i3
        let i5 ← lift (IScalar.cast .I128 i4)
        let i6 ← projection.HIGH
        ok (core.num.I128.wrapping_mul i6 i5)
      else ok 0#i128
    let i3 ← i / draws.places.PROJECTION
    let bits ← projection.width i3
    let i4 ← Slice.index_usize sums i
    let i5 ← Slice.index_usize masks i
    let i6 ← lift (IScalar.cast .I128 i5)
    let i7 ← lift (core.num.I128.wrapping_add i4 i6)
    let i8 ← lift (core.num.I128.wrapping_add i7 high)
    let i9 ← bits - 1#u32
    let i10 ← 1#i128 <<< i9
    let value ← lift (core.num.I128.wrapping_add i8 i10)
    let i11 ← value >>> bits
    let over1 ← lift («over» ||| i11)
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) raised
    let i12 ← lift (IScalar.hcast .U64 value)
    let v1 ← alloc.vec.Vec.push v i12
    let raised1 := deref_mut_back v1
    ok (cont (iter1, raised1, over1))

/-- [graupel_keygen::projection::masked]: loop 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.masked_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.I128)
  (masks : Slice Std.I64) (raised : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  («over» : Std.I128) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × Std.I128)
  := do
  loop
    (fun (iter1, raised1, over1) => projection.masked_loop.body sums masks
      iter1 raised1 over1)
    (iter, raised, «over»)

/-- [graupel_keygen::projection::masked]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.masked
  (sums : Slice Std.I128) (masks : Slice Std.I64) :
  Result (Option (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let i := Slice.len sums
  let v := alloc.vec.Vec.with_capacity Std.U64 i
  let raised ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := Slice.len sums
  let (raised1, «over») ←
    projection.masked_loop { start := 0#usize, «end» := i1 } sums masks raised
      0#i128
  let b ← ct.open core.core.marker.CopyBool («over» = 0#i128)
  core.bool.Bool.then_some b raised1

/-- [graupel_keygen::projection::tie]: loop body 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.tie_loop.body
  (gamma : Slice Std.I64) (a : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← lift (UScalar.cast_fromBool .Usize (k > 0#usize))
    let i1 ← Array.index_usize upload.GAMMA_WEIGHT i
    let i2 ← Slice.index_usize a k
    let i3 ← lift (IScalar.cast .I128 i2)
    let weighted ← lift (core.num.I128.wrapping_mul i1 i3)
    let i4 ← Slice.index_usize gamma k
    let i5 ← lift (IScalar.cast .I128 i4)
    let i6 ← i5 <<< 24#i32
    let i7 ← lift (core.num.I128.wrapping_sub i6 weighted)
    let out1 ← alloc.vec.Vec.push out i7
    ok (cont (iter1, out1))

/-- [graupel_keygen::projection::tie]: loop 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.tie_loop
  (iter : core.ops.range.Range Std.Usize) (gamma : Slice Std.I64)
  (a : Slice Std.I64) (out : alloc.vec.Vec Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, out1) => projection.tie_loop.body gamma a iter1 out1)
    (iter, out)

/-- [graupel_keygen::projection::tie]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.tie
  (gamma : Slice Std.I64) (a : Slice Std.I64) :
  Result (alloc.vec.Vec Std.I128)
  := do
  let out := alloc.vec.Vec.with_capacity Std.I128 draws.places.GAMMA
  projection.tie_loop { start := 0#usize, «end» := draws.places.GAMMA } gamma a
    out

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::row]: loop body 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.Projection.row_loop.body
  (self : projection.Projection) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I16)) (alloc.vec.Vec Std.I16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← k * draws.places.MAIN
    let i2 ← i1 / 4#usize
    let i3 ← i / 4#usize
    let i4 ← i2 + i3
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        self.rows i4
    let i6 ← i % 4#usize
    let i7 ← 2#usize * i6
    let i8 ← i5 >>> i7
    let i9 ← projection.entry i8
    let out1 ← alloc.vec.Vec.push out i9
    ok (cont (iter1, out1))

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::row]: loop 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.Projection.row_loop
  (iter : core.ops.range.Range Std.Usize) (self : projection.Projection)
  (k : Std.Usize) (out : alloc.vec.Vec Std.I16) :
  Result (alloc.vec.Vec Std.I16)
  := do
  loop
    (fun (iter1, out1) => projection.Projection.row_loop.body self k iter1
      out1)
    (iter, out)

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::row]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.Projection.row
  (self : projection.Projection) (k : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.I16)
  := do
  let out := alloc.vec.Vec.with_capacity Std.I16 count
  projection.Projection.row_loop { start := 0#usize, «end» := count } self k
    out

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::of_integers]: loop body 1:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.Projection.of_integers_loop0_loop0.body
  (x : Slice Std.I128) (row : alloc.vec.Vec Std.I16)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I16) row i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ← Slice.index_usize x i
    let i4 ← lift (core.num.I128.wrapping_mul i2 i3)
    let sum1 ← lift (core.num.I128.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::of_integers]: loop 1:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.Projection.of_integers_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I128)
  (row : alloc.vec.Vec Std.I16) (sum : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, sum1) => projection.Projection.of_integers_loop0_loop0.body x
      row iter1 sum1)
    (iter, sum)

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::of_integers]: loop body 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.Projection.of_integers_loop0.body
  (self : projection.Projection) (x : Slice Std.I128)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i := Slice.len x
    let row ← projection.Projection.row self k i
    let i1 := Slice.len x
    let sum ←
      projection.Projection.of_integers_loop0_loop0
        { start := 0#usize, «end» := i1 } x row 0#i128
    let out1 ← alloc.vec.Vec.push out sum
    ok (cont (iter1, out1))

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::of_integers]: loop 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.Projection.of_integers_loop0
  (iter : core.ops.range.Range Std.Usize) (self : projection.Projection)
  (x : Slice Std.I128) (out : alloc.vec.Vec Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, out1) => projection.Projection.of_integers_loop0.body self x
      iter1 out1)
    (iter, out)

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::of_integers]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.Projection.of_integers
  (self : projection.Projection) (x : Slice Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  let out := alloc.vec.Vec.with_capacity Std.I128 draws.places.PROJECTION
  projection.Projection.of_integers_loop0
    { start := 0#usize, «end» := draws.places.PROJECTION } self x out

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::of_errors]: loop body 2:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.Projection.of_errors_loop0_loop0_loop0.body
  (row : alloc.vec.Vec Std.I16) (group : Slice Std.I16)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I16) row i
    let i2 ← lift (IScalar.cast .I32 i1)
    let i3 ← Slice.index_usize group i
    let i4 ← lift (IScalar.cast .I32 i3)
    let i5 ← lift (core.num.I32.wrapping_mul i2 i4)
    let sum1 ← lift (core.num.I32.wrapping_add sum i5)
    ok (cont (iter1, sum1))

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::of_errors]: loop 2:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.Projection.of_errors_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec Std.I16)
  (group : Slice Std.I16) (sum : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, sum1) =>
      projection.Projection.of_errors_loop0_loop0_loop0.body row group iter1
      sum1)
    (iter, sum)

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::of_errors]: loop body 1:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.Projection.of_errors_loop0_loop0.body
  (errors : Slice Std.I16) (k : Std.Usize) (row : alloc.vec.Vec Std.I16)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← b * draws.places.MAIN
    let i1 ← b + 1#usize
    let i2 ← i1 * draws.places.MAIN
    let group ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I16) errors { start := i, «end» := i2 }
    let sum ←
      projection.Projection.of_errors_loop0_loop0_loop0
        { start := 0#usize, «end» := draws.places.MAIN } row group 0#i32
    let i3 ← b * draws.places.PROJECTION
    let i4 ← i3 + k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        out i4
    let i5 ← lift (IScalar.cast .I128 sum)
    let out1 := index_mut_back i5
    ok (cont (iter1, out1))

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::of_errors]: loop 1:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.Projection.of_errors_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (errors : Slice Std.I16)
  (out : alloc.vec.Vec Std.I128) (k : Std.Usize) (row : alloc.vec.Vec Std.I16)
  :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, out1) => projection.Projection.of_errors_loop0_loop0.body
      errors k row iter1 out1)
    (iter, out)

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::of_errors]: loop body 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.Projection.of_errors_loop0.body
  (self : projection.Projection) (errors : Slice Std.I16) (groups : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let row ← projection.Projection.row self k draws.places.MAIN
    let out1 ←
      projection.Projection.of_errors_loop0_loop0
        { start := 0#usize, «end» := groups } errors out k row
    ok (cont (iter1, out1))

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::of_errors]: loop 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.Projection.of_errors_loop0
  (iter : core.ops.range.Range Std.Usize) (self : projection.Projection)
  (errors : Slice Std.I16) (groups : Std.Usize) (out : alloc.vec.Vec Std.I128)
  :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, out1) => projection.Projection.of_errors_loop0.body self
      errors groups iter1 out1)
    (iter, out)

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::of_errors]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.Projection.of_errors
  (self : projection.Projection) (errors : Slice Std.I16) :
  Result (alloc.vec.Vec Std.I128)
  := do
  let i := Slice.len errors
  let groups ← i / draws.places.MAIN
  let i1 ← groups * draws.places.PROJECTION
  let out ← alloc.vec.from_elem core.clone.CloneI128 0#i128 i1
  projection.Projection.of_errors_loop0
    { start := 0#usize, «end» := draws.places.PROJECTION } self errors groups
    out

/-- [graupel_keygen::projection::signed]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.signed (x : Std.I64) : Result moulin_core.field.Fp := do
  let i ← lift (IScalar.hcast .U64 x)
  let i1 ← moulin_core.field.P
  let i2 ← i1 <<< 17#i32
  let i3 ← lift (core.num.U64.wrapping_add i i2)
  moulin_core.field.Fp.reduce i3

/-- [graupel_keygen::projection::CENTRE]
    Source: 'graupel/keygen/src/projection.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.projection.CENTRE : Std.I64 := 116906#i64

/-- [graupel_keygen::projection::centre]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.centre : Result moulin_core.field.Fp := do
  moulin_core.field.Fp.from_i64 projection.CENTRE

/-- [graupel_keygen::projection::ROUNDED_WEIGHT]
    Source: 'graupel/keygen/src/projection.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.projection.ROUNDED_WEIGHT : Array Std.I64 2#usize :=
  Array.make 2#usize [ 207#i64, 8#i64 ]

/-- [graupel_keygen::projection::rounded_weight]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.rounded_weight
  (k : Std.Usize) : Result moulin_core.field.Fp := do
  let i ← lift (UScalar.cast_fromBool .Usize (k > 0#usize))
  let i1 ← Array.index_usize projection.ROUNDED_WEIGHT i
  moulin_core.field.Fp.from_i64 i1

/-- [graupel_keygen::projection::coordinate]: loop body 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.coordinate_loop.body
  (x : Slice moulin_core.field.F3) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize x i
    let f1 ← Array.index_usize f l
    let i1 ← moulin_core.field.Fp.value f1
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [graupel_keygen::projection::coordinate]: loop 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.coordinate_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.F3)
  (l : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => projection.coordinate_loop.body x l iter1 out1)
    (iter, out)

/-- [graupel_keygen::projection::coordinate]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.coordinate
  (x : Slice moulin_core.field.F3) (l : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len x
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := Slice.len x
  projection.coordinate_loop { start := 0#usize, «end» := i1 } x l out

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::transposed_wide]: loop body 1:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.Projection.transposed_wide_loop0_loop0.body
  (l : Std.Usize) (sums : alloc.vec.Vec Std.I64)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) sums
        i
    let f ← moulin_core.field.Fp.from_i64 i1
    let (f1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) out i
    let a ← Array.update f1 l f
    let v := index_mut_back a
    ok (cont (iter1, v))

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::transposed_wide]: loop 1:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.Projection.transposed_wide_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.F3) (l : Std.Usize)
  (sums : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, out1) =>
      projection.Projection.transposed_wide_loop0_loop0.body l sums iter1 out1)
    (iter, out)

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::transposed_wide]: loop body 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.Projection.transposed_wide_loop0.body
  (self : projection.Projection) (beta : Slice moulin_core.field.F3)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v ← projection.coordinate beta l
    let s := alloc.vec.Vec.deref v
    let sums ← projection.Projection.transposed self s count
    let out1 ←
      projection.Projection.transposed_wide_loop0_loop0
        { start := 0#usize, «end» := count } out l sums
    ok (cont (iter1, out1))

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::transposed_wide]: loop 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.Projection.transposed_wide_loop0
  (iter : core.ops.range.Range Std.Usize) (self : projection.Projection)
  (beta : Slice moulin_core.field.F3) (count : Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.F3) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, out1) => projection.Projection.transposed_wide_loop0.body self
      beta count iter1 out1)
    (iter, out)

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::transposed_wide]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.Projection.transposed_wide
  (self : projection.Projection) (beta : Slice moulin_core.field.F3)
  (count : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  let out ←
    alloc.vec.from_elem moulin_core.field.F3.Insts.CoreCloneClone
      moulin_core.field.F3.ZERO count
  projection.Projection.transposed_wide_loop0
    { start := 0#usize, «end» := 3#usize } self beta count out

/-- [graupel_keygen::projection::centred]: loop body 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.centred_loop.body
  (x : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize x i
    let i1 ← moulin_core.field.Fp.centred f
    let i2 ← lift (IScalar.cast .I128 i1)
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [graupel_keygen::projection::centred]: loop 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.centred_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  (out : alloc.vec.Vec Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, out1) => projection.centred_loop.body x iter1 out1)
    (iter, out)

/-- [graupel_keygen::projection::centred]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.centred
  (x : Slice moulin_core.field.Fp) : Result (alloc.vec.Vec Std.I128) := do
  let i := Slice.len x
  let out := alloc.vec.Vec.with_capacity Std.I128 i
  let i1 := Slice.len x
  projection.centred_loop { start := 0#usize, «end» := i1 } x out

/-- [graupel_keygen::projection::short]: loop body 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.short_loop.body
  (x : Slice Std.I128) (iter : core.ops.range.Range Std.Usize) (sum : Std.U128)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize x i
    let i3 ← i1 * i2
    let i4 ← lift (IScalar.hcast .U128 i3)
    let sum1 ← sum + i4
    ok (cont (iter1, sum1))

/-- [graupel_keygen::projection::short]: loop 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.short_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I128) (sum : Std.U128)
  :
  Result Std.U128
  := do
  loop
    (fun (iter1, sum1) => projection.short_loop.body x iter1 sum1)
    (iter, sum)

/-- [graupel_keygen::projection::short]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.short
  (x : Slice Std.I128) (uploaders : Std.Usize) (squared : Std.U128) :
  Result Bool
  := do
  let i := Slice.len x
  let sum ← projection.short_loop { start := 0#usize, «end» := i } x 0#u128
  let i1 ← 128#u128 * sum
  let i2 ← lift (UScalar.cast .U128 uploaders)
  let i3 ← 88#u128 * i2
  let i4 ← i3 * squared
  ok (i1 <= i4)

/-- [graupel_keygen::projection::gamma_near]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.gamma_near
  (opened : Slice moulin_core.field.Fp) (uploaders : Std.Usize) :
  Result Bool
  := do
  let v ← projection.centred opened
  let s := alloc.vec.Vec.deref v
  let i ← 1#u128 <<< 69#i32
  projection.short s uploaders i

/-- [graupel_keygen::projection::masks_short]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.masks_short
  (opened : Slice moulin_core.field.Fp) (uploaders : Std.Usize) :
  Result Bool
  := do
  let v ← projection.centred opened
  let s := alloc.vec.Vec.deref v
  let i ← 1#u128 <<< 63#i32
  projection.short s uploaders i

/-- [graupel_keygen::projection::bound_squared]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.bound_squared (group : Std.Usize) : Result Std.U128 := do
  if group < draws.places.LONG_GROUPS
  then 42193#u128 * 42193#u128
  else
    let i ← draws.places.GROUPS
    if group < i
    then 2665511#u128 * 2665511#u128
    else 1#u128 <<< 75#i32

/-- [graupel_keygen::projection::groups_short]: loop body 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.groups_short_loop.body
  (projected : Slice Std.I128) (uploaders : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some b =>
    if all
    then
      let i ← b * draws.places.PROJECTION
      let i1 ← b + 1#usize
      let i2 ← i1 * draws.places.PROJECTION
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.I128) projected
          { start := i, «end» := i2 }
      let i3 ← projection.bound_squared b
      let all1 ← projection.short s uploaders i3
      ok (cont (iter1, all1))
    else ok (cont (iter1, false))

/-- [graupel_keygen::projection::groups_short]: loop 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.groups_short_loop
  (iter : core.ops.range.Range Std.Usize) (projected : Slice Std.I128)
  (uploaders : Std.Usize) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => projection.groups_short_loop.body projected uploaders
      iter1 all1)
    (iter, all)

/-- [graupel_keygen::projection::groups_short]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.groups_short
  (projected : Slice Std.I128) (uploaders : Std.Usize) : Result Bool := do
  let i ← projection.ALL_GROUPS
  projection.groups_short_loop { start := 0#usize, «end» := i } projected
    uploaders true

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::of_values]: loop body 1:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.Projection.of_values_loop0_loop0.body
  (x : Slice moulin_core.field.Fp) (row : alloc.vec.Vec Std.I16)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I16) row i
    let i2 ← lift (IScalar.cast .I64 i1)
    let f ← Slice.index_usize x i
    let i3 ← moulin_core.field.Fp.value f
    let i4 ← lift (UScalar.hcast .I64 i3)
    let i5 ← lift (core.num.I64.wrapping_mul i2 i4)
    let sum1 ← lift (core.num.I64.wrapping_add sum i5)
    ok (cont (iter1, sum1))

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::of_values]: loop 1:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.Projection.of_values_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  (row : alloc.vec.Vec Std.I16) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => projection.Projection.of_values_loop0_loop0.body x
      row iter1 sum1)
    (iter, sum)

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::of_values]: loop body 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.Projection.of_values_loop0.body
  (self : projection.Projection) (x : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i := Slice.len x
    let row ← projection.Projection.row self k i
    let i1 := Slice.len x
    let sum ←
      projection.Projection.of_values_loop0_loop0
        { start := 0#usize, «end» := i1 } x row 0#i64
    let f ← projection.signed sum
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::of_values]: loop 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.Projection.of_values_loop0
  (iter : core.ops.range.Range Std.Usize) (self : projection.Projection)
  (x : Slice moulin_core.field.Fp) (out : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, out1) => projection.Projection.of_values_loop0.body self x
      iter1 out1)
    (iter, out)

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::of_values]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.Projection.of_values
  (self : projection.Projection) (x : Slice moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  let out :=
    alloc.vec.Vec.with_capacity moulin_core.field.Fp draws.places.PROJECTION
  projection.Projection.of_values_loop0
    { start := 0#usize, «end» := draws.places.PROJECTION } self x out

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::new]: loop body 1:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.Projection.new_loop0_loop0.body
  (k : Std.Usize) (row : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (columns : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done columns)
  | some i =>
    let i1 ← i / 4#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) row i1
    let i3 ← i % 4#usize
    let i4 ← 2#usize * i3
    let i5 ← i2 >>> i4
    let i6 ← lift (i5 &&& 3#u8)
    let i7 ← k % 4#usize
    let i8 ← 2#usize * i7
    let i9 ← i6 <<< i8
    let i10 ← k / 4#usize
    let i11 ← i10 * draws.places.MAIN
    let i12 ← i11 + i
    let (i13, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        columns i12
    let i14 ← lift (i13 ||| i9)
    let columns1 := index_mut_back i14
    ok (cont (iter1, columns1))

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::new]: loop 1:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.Projection.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (columns : alloc.vec.Vec Std.U8)
  (k : Std.Usize) (row : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, columns1) => projection.Projection.new_loop0_loop0.body k row
      iter1 columns1)
    (iter, columns)

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::new]: loop body 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.projection.Projection.new_loop0.body
  (sid : Array Std.U8 64#usize) (coin : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U8)
  (columns : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, columns))
  | some k =>
    let i ← draws.places.MAIN / 4#usize
    let row ← hash.projection_row sid coin k i
    let columns1 ←
      projection.Projection.new_loop0_loop0
        { start := 0#usize, «end» := draws.places.MAIN } columns k row
    let s := alloc.vec.Vec.deref row
    let rows1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 rows s
    ok (cont (iter1, rows1, columns1))

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::new]: loop 0:
    Source: 'graupel/keygen/src/projection.rs' -/
@[rust_loop]
def _root_.graupel_keygen.projection.Projection.new_loop0
  (iter : core.ops.range.Range Std.Usize) (sid : Array Std.U8 64#usize)
  (coin : Slice moulin_core.field.Fp) (rows : alloc.vec.Vec Std.U8)
  (columns : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, rows1, columns1) => projection.Projection.new_loop0.body sid
      coin iter1 rows1 columns1)
    (iter, rows, columns)

/-- [graupel_keygen::projection::{graupel_keygen::projection::Projection}::new]:
    Source: 'graupel/keygen/src/projection.rs' -/
def _root_.graupel_keygen.projection.Projection.new
  (sid : Array Std.U8 64#usize) (coin : Slice moulin_core.field.Fp) :
  Result projection.Projection
  := do
  let i ← draws.places.PROJECTION * draws.places.MAIN
  let i1 ← i / 4#usize
  let rows := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 ← draws.places.PROJECTION * draws.places.MAIN
  let i3 ← i2 / 4#usize
  let columns ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
  let (rows1, columns1) ←
    projection.Projection.new_loop0
      { start := 0#usize, «end» := draws.places.PROJECTION } sid coin rows
      columns
  ok { rows := rows1, columns := columns1 }

end graupel_keygen
