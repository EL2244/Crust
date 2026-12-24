-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Lib
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.LinkReceived
import Rust.MoulinMajorityFull.Funs.Program
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Shamir
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Ring
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Dealt
import Rust.MoulinMajorityFull.Types.EngineCheck
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.Program
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::engine::check::PLAIN_Q]
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.engine.check.PLAIN_Q : Std.Usize := 16#usize

/-- [moulin_majority_full::engine::check::PAIR]
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.engine.check.PAIR : Std.Usize := 2#usize

/-- [moulin_majority_full::engine::check::COINS]
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.engine.check.COINS : Std.Usize := 3#usize

/-- [moulin_majority_full::engine::check::pieces]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.pieces_loop.body
  (products : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (k1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done k1)
  | some log =>
    let next ← 1#usize <<< log
    let i ← core.num.Usize.div_ceil products next
    let i1 ← next + i
    let i2 ← core.num.Usize.div_ceil products k1
    let i3 ← k1 + i2
    if i1 < i3
    then ok (cont (iter1, next))
    else ok (cont (iter1, k1))

/-- [moulin_majority_full::engine::check::pieces]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.pieces_loop
  (iter : core.ops.range.Range Std.Usize) (products : Std.Usize)
  (k1 : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, k11) => engine.check.pieces_loop.body products iter1 k11)
    (iter, k1)

/-- [moulin_majority_full::engine::check::pieces]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.pieces
  (products : Std.Usize) : Result (Array Std.Usize 2#usize) := do
  let k1 ←
    engine.check.pieces_loop { start := 1#usize, «end» := 17#usize } products
      1#usize
  let i ← core.num.Usize.div_ceil products k1
  ok (Array.make 2#usize [ k1, i ])

/-- [moulin_majority_full::engine::check::sums]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.sums
  (products : Std.Usize) : Result (Array Std.Usize 2#usize) := do
  let pieces ← engine.check.pieces products
  let i ← Array.index_usize pieces 0#usize
  let i1 ← 2#usize * i
  let i2 ← i1 - 2#usize
  let i3 ← Array.index_usize pieces 1#usize
  let i4 ← 2#usize * i3
  ok (Array.make 2#usize [ i2, i4 ])

/-- [moulin_majority_full::engine::check::values]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.values (products : Std.Usize) : Result Std.Usize := do
  let sums ← engine.check.sums products
  let i ← engine.check.COINS + engine.check.PAIR
  let i1 ← Array.index_usize sums 0#usize
  let i2 ← i + i1
  let i3 ← Array.index_usize sums 1#usize
  let i4 ← i2 + i3
  let i5 ← i4 + 1#usize
  8#usize * i5

/-- [moulin_majority_full::engine::check::fit_sum]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.fit_sum
  {F : Type} {W : Type} (fieldScalarInst : field.Scalar F) (fieldElementInst :
  field.Element W F) (r : W) (first : Slice F) (last : Slice F) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len last
  let i1 ← fieldElementInst.DEGREE
  let i2 ← i - i1
  let (last1, blind) ← core.slice.Slice.split_at last i2
  let t ← fieldElementInst.read blind 0#usize
  let t1 ← field.weigh fieldScalarInst fieldElementInst r first last1
  let t2 ← fieldElementInst.coreopsarithAddInst.add t t1
  let s ← fieldElementInst.values t2
  let v ← wire.write_values fieldScalarInst s
  secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
    U8.Insts.ZeroizeDefaultIsZeroes) v

/-- [moulin_majority_full::engine::check::joined]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.joined
  (first : Slice Std.U8) (second : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len first
  let i1 := Slice.len second
  let i2 ← i + i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out first
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 second

/-- [moulin_majority_full::engine::check::less]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.less_loop.body
  (h : Slice (field.Ext field.Fp 8#usize 7#usize))
  (iter : core.ops.range.Range Std.Usize)
  (left : field.Ext field.Fp 8#usize 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Ext field.Fp
    8#usize 7#usize)) (field.Ext field.Fp 8#usize 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some i =>
    let e ← Slice.index_usize h i
    let left1 ←
      field.Ext.Insts.CoreOpsArithSubExtExt.sub
        field.Fp.Insts.Moulin_majority_fullFieldScalar left e
    ok (cont (iter1, left1))

/-- [moulin_majority_full::engine::check::less]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.less_loop
  (iter : core.ops.range.Range Std.Usize)
  (h : Slice (field.Ext field.Fp 8#usize 7#usize))
  (left : field.Ext field.Fp 8#usize 7#usize) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  loop
    (fun (iter1, left1) => engine.check.less_loop.body h iter1 left1)
    (iter, left)

/-- [moulin_majority_full::engine::check::less]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.less
  (z : field.Ext field.Fp 8#usize 7#usize)
  (h : Slice (field.Ext field.Fp 8#usize 7#usize)) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  let i := Slice.len h
  engine.check.less_loop { start := 0#usize, «end» := i } h z

/-- [moulin_majority_full::engine::check::inner]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.inner_loop.body
  (a : Slice (field.Ext field.Fp 8#usize 7#usize))
  (b : Slice (field.Ext field.Fp 8#usize 7#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sum : field.Ext field.Fp 8#usize 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Ext field.Fp
    8#usize 7#usize)) (field.Ext field.Fp 8#usize 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let e ← Slice.index_usize a i
    let e1 ← Slice.index_usize b i
    let e2 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar e e1
    let sum1 ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar sum e2
    ok (cont (iter1, sum1))

/-- [moulin_majority_full::engine::check::inner]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.inner_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Slice (field.Ext field.Fp 8#usize 7#usize))
  (b : Slice (field.Ext field.Fp 8#usize 7#usize))
  (sum : field.Ext field.Fp 8#usize 7#usize) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  loop
    (fun (iter1, sum1) => engine.check.inner_loop.body a b iter1 sum1)
    (iter, sum)

/-- [moulin_majority_full::engine::check::inner]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.inner
  (a : Slice (field.Ext field.Fp 8#usize 7#usize))
  (b : Slice (field.Ext field.Fp 8#usize 7#usize)) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  let sum ←
    field.Ext.zero 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar
  let i := Slice.len a
  engine.check.inner_loop { start := 0#usize, «end» := i } a b sum

/-- [moulin_majority_full::engine::check::factorials]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.factorials_loop0.body
  (iter : core.ops.range.Range Std.Usize) (up : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done up)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) up i
    let i1 ← lift (UScalar.hcast .I64 i)
    let i2 ← i1 + 1#i64
    let f1 ← field.Fp.from_i64 i2
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let i3 ← i + 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        up i3
    let up1 := index_mut_back f2
    ok (cont (iter1, up1))

/-- [moulin_majority_full::engine::check::factorials]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.factorials_loop0
  (iter : core.ops.range.Range Std.Usize) (up : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, up1) => engine.check.factorials_loop0.body iter1 up1)
    (iter, up)

/-- [moulin_majority_full::engine::check::factorials]: loop body 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.factorials_loop1.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (down : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done down)
  | some back =>
    let i ← n - back
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) down
        i
    let i1 ← lift (UScalar.hcast .I64 i)
    let f1 ← field.Fp.from_i64 i1
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let i2 ← i - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        down i2
    let down1 := index_mut_back f2
    ok (cont (iter1, down1))

/-- [moulin_majority_full::engine::check::factorials]: loop 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.factorials_loop1
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (down : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, down1) => engine.check.factorials_loop1.body n iter1 down1)
    (iter, down)

/-- [moulin_majority_full::engine::check::factorials]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.factorials
  (n : Std.Usize) :
  Result ((alloc.vec.Vec field.Fp) × (alloc.vec.Vec field.Fp))
  := do
  let i ← n + 1#usize
  let up ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ONE i
  let up1 ← engine.check.factorials_loop0 { start := 0#usize, «end» := n } up
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) up1 n
  let f1 ← field.Fp.inv f
  let i1 ← n + 1#usize
  let down ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone f1 i1
  let down1 ←
    engine.check.factorials_loop1 { start := 0#usize, «end» := n } n down
  ok (up1, down1)

/-- [moulin_majority_full::engine::check::integers_as_points]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.integers_as_points_loop.body
  (n : Std.Usize) (down : alloc.vec.Vec field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec (Array field.Fp 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    field.Fp 2#usize))) (alloc.vec.Vec (Array field.Fp 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some a =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) down
        a
    let i ← n - a
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) down
        i
    let both ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let i1 ← lift (UScalar.hcast .I64 a)
    let f2 ← field.Fp.from_i64 i1
    let i2 ← n - a
    let i3 ← i2 % 2#usize
    if i3 = 1#usize
    then
      let both1 ← field.Fp.Insts.CoreOpsArithNegFp.neg both
      let points1 ←
        alloc.vec.Vec.push points (Array.make 2#usize [ f2, both1 ] : Array
          field.Fp 2#usize)
      ok (cont (iter1, points1))
    else
      let points1 ←
        alloc.vec.Vec.push points (Array.make 2#usize [ f2, both ] : Array
          field.Fp 2#usize)
      ok (cont (iter1, points1))

/-- [moulin_majority_full::engine::check::integers_as_points]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.integers_as_points_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (down : alloc.vec.Vec field.Fp)
  (points : alloc.vec.Vec (Array field.Fp 2#usize)) :
  Result (alloc.vec.Vec (Array field.Fp 2#usize))
  := do
  loop
    (fun (iter1, points1) => engine.check.integers_as_points_loop.body n down
      iter1 points1)
    (iter, points)

/-- [moulin_majority_full::engine::check::integers_as_points]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.integers_as_points
  (n : Std.Usize) : Result (alloc.vec.Vec (Array field.Fp 2#usize)) := do
  let p ← engine.check.factorials n
  let i ← n + 1#usize
  let points := alloc.vec.Vec.with_capacity (Array field.Fp 2#usize) i
  let (_, down) := p
  let i1 ← n + 1#usize
  engine.check.integers_as_points_loop { start := 0#usize, «end» := i1 } n down
    points

/-- [moulin_majority_full::engine::check::weights_at]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.weights_at_loop0.body
  (r : field.Ext field.Fp 8#usize 7#usize)
  (points : Slice (Array field.Fp 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (product : field.Ext field.Fp 8#usize 7#usize)
  (weights : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Ext field.Fp
    8#usize 7#usize) × (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let weights1 ← alloc.vec.Vec.push weights product
    let a ← Slice.index_usize points i
    let f ← Array.index_usize a 0#usize
    let e ←
      field.Ext.of 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar f
    let e1 ←
      field.Ext.Insts.CoreOpsArithSubExtExt.sub
        field.Fp.Insts.Moulin_majority_fullFieldScalar r e
    let product1 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar product e1
    ok (cont (iter1, product1, weights1))

/-- [moulin_majority_full::engine::check::weights_at]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.weights_at_loop0
  (iter : core.ops.range.Range Std.Usize)
  (r : field.Ext field.Fp 8#usize 7#usize)
  (points : Slice (Array field.Fp 2#usize))
  (product : field.Ext field.Fp 8#usize 7#usize)
  (weights : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)) :
  Result (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  := do
  loop
    (fun (iter1, product1, weights1) => engine.check.weights_at_loop0.body r
      points iter1 product1 weights1)
    (iter, product, weights)

/-- [moulin_majority_full::engine::check::weights_at]: loop body 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.weights_at_loop1.body
  (r : field.Ext field.Fp 8#usize 7#usize)
  (points : Slice (Array field.Fp 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (product : field.Ext field.Fp 8#usize 7#usize)
  (weights : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Ext field.Fp
    8#usize 7#usize) × (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some back =>
    let i := Slice.len points
    let i1 ← i - 1#usize
    let i2 ← i1 - back
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) weights i2
    let e1 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar e product
    let a ← Slice.index_usize points i2
    let f ← Array.index_usize a 1#usize
    let e2 ←
      field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar e1 f
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) weights i2
    let a1 ← Slice.index_usize points i2
    let f1 ← Array.index_usize a1 0#usize
    let e3 ←
      field.Ext.of 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar f1
    let e4 ←
      field.Ext.Insts.CoreOpsArithSubExtExt.sub
        field.Fp.Insts.Moulin_majority_fullFieldScalar r e3
    let product1 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar product e4
    let weights1 := index_mut_back e2
    ok (cont (iter1, product1, weights1))

/-- [moulin_majority_full::engine::check::weights_at]: loop 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.weights_at_loop1
  (iter : core.ops.range.Range Std.Usize)
  (r : field.Ext field.Fp 8#usize 7#usize)
  (points : Slice (Array field.Fp 2#usize))
  (product : field.Ext field.Fp 8#usize 7#usize)
  (weights : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)) :
  Result (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  := do
  loop
    (fun (iter1, product1, weights1) => engine.check.weights_at_loop1.body r
      points iter1 product1 weights1)
    (iter, product, weights)

/-- [moulin_majority_full::engine::check::weights_at]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.weights_at
  (r : field.Ext field.Fp 8#usize 7#usize)
  (points : Slice (Array field.Fp 2#usize)) :
  Result (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  := do
  let product ←
    field.Ext.of 8#usize 7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar
      field.Fp.ONE
  let i := Slice.len points
  let weights :=
    alloc.vec.Vec.with_capacity (field.Ext field.Fp 8#usize 7#usize) i
  let i1 := Slice.len points
  let weights1 ←
    engine.check.weights_at_loop0 { start := 0#usize, «end» := i1 } r points
      product weights
  let product1 ←
    field.Ext.of 8#usize 7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar
      field.Fp.ONE
  let i2 := Slice.len points
  engine.check.weights_at_loop1 { start := 0#usize, «end» := i2 } r points
    product1 weights1

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Long}::reduced]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.Long.reduced_loop.body
  (self : engine.check.Long) (iter : core.ops.range.Range Std.Usize)
  (values : Array field.Fp 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array field.Fp
    8#usize)) (Array field.Fp 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some c =>
    let i ← Array.index_usize self.sums c
    let f ← field.Fp.reduce_sum i
    let a ← Array.update values c f
    ok (cont (iter1, a))

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Long}::reduced]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.Long.reduced_loop
  (iter : core.ops.range.Range Std.Usize) (self : engine.check.Long)
  (values : Array field.Fp 8#usize) :
  Result (Array field.Fp 8#usize)
  := do
  loop
    (fun (iter1, values1) => engine.check.Long.reduced_loop.body self iter1
      values1)
    (iter, values)

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Long}::reduced]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.Long.reduced
  (self : engine.check.Long) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  let values := Array.repeat 8#usize field.Fp.ZERO
  let values1 ←
    engine.check.Long.reduced_loop { start := 0#usize, «end» := 8#usize } self
      values
  ok values1

/-- [moulin_majority_full::engine::check::reduced]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.reduced_loop.body
  (sums : Slice engine.check.Long) (iter : core.ops.range.Range Std.Usize)
  (values : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))) (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let l ← Slice.index_usize sums i
    let e ← engine.check.Long.reduced l
    let values1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) values e
    ok (cont (iter1, values1))

/-- [moulin_majority_full::engine::check::reduced]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.reduced_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice engine.check.Long)
  (values : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  loop
    (fun (iter1, values1) => engine.check.reduced_loop.body sums iter1 values1)
    (iter, values)

/-- [moulin_majority_full::engine::check::reduced]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.reduced
  (first : field.Ext field.Fp 8#usize 7#usize) (sums : Slice engine.check.Long)
  :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  let i := Slice.len sums
  let i1 ← i + 1#usize
  let v := alloc.vec.Vec.with_capacity (field.Ext field.Fp 8#usize 7#usize) i1
  let values ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) v
  let values1 ←
    secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) values first
  let i2 := Slice.len sums
  engine.check.reduced_loop { start := 0#usize, «end» := i2 } sums values1

/-- [moulin_majority_full::engine::check::along]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.along_loop.body
  (row : Array field.Fp 8#usize) (iter : core.ops.range.Range Std.Usize)
  (x : field.Ext field.Fp 8#usize 7#usize) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Ext field.Fp
    8#usize 7#usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some s =>
    let f ← Array.index_usize row s
    let f1 ← Array.index_usize x s
    let i ← field.Fp.times f f1
    let sum1 ← lift (core.num.U128.wrapping_add sum i)
    ok (cont (iter1, x, sum1))

/-- [moulin_majority_full::engine::check::along]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.along_loop
  (iter : core.ops.range.Range Std.Usize) (row : Array field.Fp 8#usize)
  (x : field.Ext field.Fp 8#usize 7#usize) (sum : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, x1, sum1) => engine.check.along_loop.body row iter1 x1 sum1)
    (iter, x, sum)

/-- [moulin_majority_full::engine::check::along]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.check.along
  (row : Array field.Fp 8#usize) (x : field.Ext field.Fp 8#usize 7#usize) :
  Result Std.U128
  := do
  engine.check.along_loop { start := 0#usize, «end» := 8#usize } row x 0#u128

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Long}::add_under]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.Long.add_under_loop.body
  (x : field.Ext field.Fp 8#usize 7#usize)
  (matrix : Array (Array field.Fp 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (self : engine.check.Long) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.check.Long)
    engine.check.Long)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let i ← Array.index_usize self.sums c
    let a ← Array.index_usize matrix c
    let i1 ← engine.check.along a x
    let i2 ← lift (core.num.U128.wrapping_add i i1)
    let a1 ← Array.update self.sums c i2
    ok (cont (iter1, { sums := a1 }))

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Long}::add_under]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.Long.add_under_loop
  (iter : core.ops.range.Range Std.Usize) (self : engine.check.Long)
  (x : field.Ext field.Fp 8#usize 7#usize)
  (matrix : Array (Array field.Fp 8#usize) 8#usize) :
  Result engine.check.Long
  := do
  loop
    (fun (iter1, self1) => engine.check.Long.add_under_loop.body x matrix iter1
      self1)
    (iter, self)

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Long}::add_under]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.check.Long.add_under
  (self : engine.check.Long) (x : field.Ext field.Fp 8#usize 7#usize)
  (matrix : Array (Array field.Fp 8#usize) 8#usize) :
  Result engine.check.Long
  := do
  engine.check.Long.add_under_loop { start := 0#usize, «end» := 8#usize } self
    x matrix

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Long}::add_scaled]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.Long.add_scaled_loop.body
  (y : field.Fp) (iter : core.ops.range.Range Std.Usize)
  (self : engine.check.Long) (x : field.Ext field.Fp 8#usize 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.check.Long ×
    (field.Ext field.Fp 8#usize 7#usize)) engine.check.Long)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let i ← Array.index_usize self.sums c
    let f ← Array.index_usize x c
    let i1 ← field.Fp.times f y
    let i2 ← lift (core.num.U128.wrapping_add i i1)
    let a ← Array.update self.sums c i2
    ok (cont (iter1, { sums := a }, x))

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Long}::add_scaled]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.Long.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (self : engine.check.Long)
  (x : field.Ext field.Fp 8#usize 7#usize) (y : field.Fp) :
  Result engine.check.Long
  := do
  loop
    (fun (iter1, self1, x1) => engine.check.Long.add_scaled_loop.body y iter1
      self1 x1)
    (iter, self, x)

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Long}::add_scaled]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.check.Long.add_scaled
  (self : engine.check.Long) (x : field.Ext field.Fp 8#usize 7#usize)
  (y : field.Fp) :
  Result engine.check.Long
  := do
  engine.check.Long.add_scaled_loop { start := 0#usize, «end» := 8#usize } self
    x y

/-- [moulin_majority_full::engine::check::add_piece]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.add_piece_loop.body
  (weight : field.Ext field.Fp 8#usize 7#usize)
  (matrix : Array (Array field.Fp 8#usize) 8#usize)
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (y : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize) (xs : Slice engine.check.Long)
  (ys : Slice engine.check.Long) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    engine.check.Long) × (Slice engine.check.Long)) ((Slice engine.check.Long)
    × (Slice engine.check.Long)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, ys))
  | some i =>
    let (l, index_mut_back) ← Slice.index_mut_usize xs i
    let e ← Slice.index_usize x i
    let l1 ← engine.check.Long.add_under l e matrix
    let (l2, index_mut_back1) ← Slice.index_mut_usize ys i
    let f ← Slice.index_usize y i
    let l3 ← engine.check.Long.add_scaled l2 weight f
    let s := index_mut_back1 l3
    let s1 := index_mut_back l1
    ok (cont (iter1, s1, s))

/-- [moulin_majority_full::engine::check::add_piece]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.add_piece_loop
  (iter : core.ops.range.Range Std.Usize) (xs : Slice engine.check.Long)
  (weight : field.Ext field.Fp 8#usize 7#usize)
  (matrix : Array (Array field.Fp 8#usize) 8#usize)
  (ys : Slice engine.check.Long)
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (y : Slice field.Fp) :
  Result ((Slice engine.check.Long) × (Slice engine.check.Long))
  := do
  loop
    (fun (iter1, xs1, ys1) => engine.check.add_piece_loop.body weight matrix x
      y iter1 xs1 ys1)
    (iter, xs, ys)

/-- [moulin_majority_full::engine::check::add_piece]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.add_piece
  (xs : Slice engine.check.Long) (ys : Slice engine.check.Long)
  (weight : field.Ext field.Fp 8#usize 7#usize)
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (y : Slice field.Fp) :
  Result ((Slice engine.check.Long) × (Slice engine.check.Long))
  := do
  let matrix ←
    field.Ext.matrix field.Fp.Insts.Moulin_majority_fullFieldScalar weight
  let k2 := Slice.len xs
  let (ys1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice engine.check.Long) ys
      { «end» := k2 }
  let x1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (field.Ext field.Fp 8#usize 7#usize)) x { «end» := k2 }
  let y1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fp) y { «end» := k2 }
  let (xs1, ys2) ←
    engine.check.add_piece_loop { start := 0#usize, «end» := k2 } xs weight
      matrix ys1 x1 y1
  let ys3 := index_mut_back ys2
  ok (xs1, ys3)

/-- [moulin_majority_full::engine::check::add_pieces]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.add_pieces_loop.body
  (weights : Slice (field.Ext field.Fp 8#usize 7#usize))
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (y : Slice field.Fp)
  (k2 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (xs : Slice engine.check.Long) (ys : Slice engine.check.Long) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    engine.check.Long) × (Slice engine.check.Long)) ((Slice engine.check.Long)
    × (Slice engine.check.Long)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, ys))
  | some j =>
    let e ← Slice.index_usize weights j
    let i ← k2 * j
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice (field.Ext field.Fp
        8#usize 7#usize)) x { start := i }
    let i1 ← k2 * j
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp) y
        { start := i1 }
    let (xs1, ys1) ← engine.check.add_piece xs ys e s s1
    ok (cont (iter1, xs1, ys1))

/-- [moulin_majority_full::engine::check::add_pieces]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.add_pieces_loop
  (iter : core.ops.range.Range Std.Usize) (xs : Slice engine.check.Long)
  (ys : Slice engine.check.Long)
  (weights : Slice (field.Ext field.Fp 8#usize 7#usize))
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (y : Slice field.Fp)
  (k2 : Std.Usize) :
  Result ((Slice engine.check.Long) × (Slice engine.check.Long))
  := do
  loop
    (fun (iter1, xs1, ys1) => engine.check.add_pieces_loop.body weights x y k2
      iter1 xs1 ys1)
    (iter, xs, ys)

/-- [moulin_majority_full::engine::check::add_pieces]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.add_pieces
  (xs : Slice engine.check.Long) (ys : Slice engine.check.Long)
  (weights : Slice (field.Ext field.Fp 8#usize 7#usize))
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (y : Slice field.Fp) :
  Result ((Slice engine.check.Long) × (Slice engine.check.Long))
  := do
  let k2 := Slice.len xs
  let i := Slice.len weights
  engine.check.add_pieces_loop { start := 0#usize, «end» := i } xs ys weights x
    y k2

/-- [moulin_majority_full::engine::check::{impl core::default::Default for moulin_majority_full::engine::check::Long}::default]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.Long.Insts.CoreDefaultDefault.default
  : Result engine.check.Long := do
  let a ← core.default.DefaultArray.default 8#usize core.default.DefaultU128
  ok { sums := a }

/-- Trait implementation: [moulin_majority_full::engine::check::{impl core::default::Default for moulin_majority_full::engine::check::Long}]
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.check.Long.Insts.CoreDefaultDefault : core.default.Default
  engine.check.Long := {
  default := engine.check.Long.Insts.CoreDefaultDefault.default
}

/-- [moulin_majority_full::engine::check::{impl core::clone::Clone for moulin_majority_full::engine::check::Long}::clone]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.Long.Insts.CoreCloneClone.clone
  (self : engine.check.Long) : Result engine.check.Long := do
  ok self

/-- Trait implementation: [moulin_majority_full::engine::check::{impl core::clone::Clone for moulin_majority_full::engine::check::Long}]
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.check.Long.Insts.CoreCloneClone : core.clone.Clone engine.check.Long
  := {
  clone := engine.check.Long.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::engine::check::{impl core::marker::Copy for moulin_majority_full::engine::check::Long}]
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.check.Long.Insts.CoreMarkerCopy : core.marker.Copy engine.check.Long
  := {
  cloneInst := engine.check.Long.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_majority_full::engine::check::{impl zeroize::DefaultIsZeroes for moulin_majority_full::engine::check::Long}]
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.check.Long.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  engine.check.Long := {
  coremarkerCopyInst := engine.check.Long.Insts.CoreMarkerCopy
  coredefaultDefaultInst := engine.check.Long.Insts.CoreDefaultDefault
}

/-- [moulin_majority_full::engine::check::fold]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.fold
  (weights : Slice (field.Ext field.Fp 8#usize 7#usize))
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (y : Slice field.Fp)
  (pair : Array (field.Ext field.Fp 8#usize 7#usize) 2#usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))))
  := do
  let i := Slice.len y
  let i1 := Slice.len weights
  let k2 ← i / i1
  let l ← engine.check.Long.Insts.CoreDefaultDefault.default
  let v ← alloc.vec.from_elem engine.check.Long.Insts.CoreCloneClone l k2
  let xs ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      engine.check.Long.Insts.ZeroizeDefaultIsZeroes) v
  let l1 ← engine.check.Long.Insts.CoreDefaultDefault.default
  let v1 ← alloc.vec.from_elem engine.check.Long.Insts.CoreCloneClone l1 k2
  let ys ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      engine.check.Long.Insts.ZeroizeDefaultIsZeroes) v1
  let (v2, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      engine.check.Long.Insts.ZeroizeDefaultIsZeroes) xs
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let (v3, deref_mut_back2) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      engine.check.Long.Insts.ZeroizeDefaultIsZeroes) ys
  let (s1, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v3)
  let (s2, s3) ← engine.check.add_pieces s s1 weights x y
  let e ← Array.index_usize pair 0#usize
  let v4 := deref_mut_back1 s2
  let xs1 := deref_mut_back v4
  let v5 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      engine.check.Long.Insts.ZeroizeDefaultIsZeroes) xs1
  let s4 := alloc.vec.Vec.deref v5
  let s5 ← engine.check.reduced e s4
  let e1 ← Array.index_usize pair 1#usize
  let v6 := deref_mut_back3 s3
  let ys1 := deref_mut_back2 v6
  let v7 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      engine.check.Long.Insts.ZeroizeDefaultIsZeroes) ys1
  let s6 := alloc.vec.Vec.deref v7
  let s7 ← engine.check.reduced e1 s6
  ok (s5, s7)

/-- [moulin_majority_full::engine::check::dots]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.dots_loop.body
  (rows : Slice field.Fp) (count : Std.Usize) (weights : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize) (values : Array field.Fp 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array field.Fp
    8#usize)) (Array field.Fp 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some c =>
    let i ← count * c
    let i1 ← count * c
    let i2 ← i1 + count
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        field.Fp) rows { start := i, «end» := i2 }
    let f ← field.Fp.dot s weights
    let a ← Array.update values c f
    ok (cont (iter1, a))

/-- [moulin_majority_full::engine::check::dots]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.dots_loop
  (iter : core.ops.range.Range Std.Usize) (rows : Slice field.Fp)
  (count : Std.Usize) (weights : Slice field.Fp)
  (values : Array field.Fp 8#usize) :
  Result (Array field.Fp 8#usize)
  := do
  loop
    (fun (iter1, values1) => engine.check.dots_loop.body rows count weights
      iter1 values1)
    (iter, values)

/-- [moulin_majority_full::engine::check::dots]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.dots
  (rows : Slice field.Fp) (count : Std.Usize) (weights : Slice field.Fp) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  let values := Array.repeat 8#usize field.Fp.ZERO
  let values1 ←
    engine.check.dots_loop { start := 0#usize, «end» := 8#usize } rows count
      weights values
  ok values1

/-- [moulin_majority_full::engine::check::scaled]: loop body 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.scaled_loop0_loop0.body
  (x : Slice (field.Ext field.Fp 8#usize 7#usize))
  (points : Slice (Array field.Fp 2#usize)) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let e ← Slice.index_usize x j
    let f ← Array.index_usize e c
    let a ← Slice.index_usize points j
    let f1 ← Array.index_usize a 1#usize
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let rows1 ←
      secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes rows f2
    ok (cont (iter1, rows1))

/-- [moulin_majority_full::engine::check::scaled]: loop 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.scaled_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Slice (field.Ext field.Fp 8#usize 7#usize))
  (points : Slice (Array field.Fp 2#usize))
  (rows : secret.Secret (alloc.vec.Vec field.Fp)) (c : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, rows1) => engine.check.scaled_loop0_loop0.body x points c
      iter1 rows1)
    (iter, rows)

/-- [moulin_majority_full::engine::check::scaled]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.scaled_loop0.body
  (x : Slice (field.Ext field.Fp 8#usize 7#usize))
  (points : Slice (Array field.Fp 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (rows : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some c =>
    let i := Slice.len x
    let rows1 ←
      engine.check.scaled_loop0_loop0 { start := 0#usize, «end» := i } x points
        rows c
    ok (cont (iter1, rows1))

/-- [moulin_majority_full::engine::check::scaled]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.scaled_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Slice (field.Ext field.Fp 8#usize 7#usize))
  (points : Slice (Array field.Fp 2#usize))
  (rows : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, rows1) => engine.check.scaled_loop0.body x points iter1 rows1)
    (iter, rows)

/-- [moulin_majority_full::engine::check::scaled]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.scaled
  (x : Slice (field.Ext field.Fp 8#usize 7#usize))
  (points : Slice (Array field.Fp 2#usize)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  let i := Slice.len x
  let i1 ← 8#usize * i
  let v := alloc.vec.Vec.with_capacity field.Fp i1
  let rows ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  engine.check.scaled_loop0 { start := 0#usize, «end» := 8#usize } x points
    rows

/-- [moulin_majority_full::engine::check::second_products]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.second_products_loop0.body
  (k2 : Std.Usize) (up : alloc.vec.Vec field.Fp)
  (down : alloc.vec.Vec field.Fp) (iter : core.ops.range.Range Std.Usize)
  (inverses : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inverses)
  | some back =>
    let i ← 2#usize * k2
    let i1 ← i - back
    let i2 ← i1 - 1#usize
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) up
        i2
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) down
        i1
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let inverses1 ← alloc.vec.Vec.push inverses f2
    ok (cont (iter1, inverses1))

/-- [moulin_majority_full::engine::check::second_products]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.second_products_loop0
  (iter : core.ops.range.Range Std.Usize) (k2 : Std.Usize)
  (up : alloc.vec.Vec field.Fp) (down : alloc.vec.Vec field.Fp)
  (inverses : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, inverses1) => engine.check.second_products_loop0.body k2 up
      down iter1 inverses1)
    (iter, inverses)

/-- [moulin_majority_full::engine::check::second_products]: loop body 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.second_products_loop1.body
  (x : Slice (field.Ext field.Fp 8#usize 7#usize))
  (y : Slice (field.Ext field.Fp 8#usize 7#usize))
  (iter : core.ops.range.Range Std.Usize)
  (products : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize
  7#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))) (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done products)
  | some e =>
    let e1 ← Slice.index_usize x e
    let e2 ← Slice.index_usize y e
    let e3 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar e1 e2
    let products1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) products e3
    ok (cont (iter1, products1))

/-- [moulin_majority_full::engine::check::second_products]: loop 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.second_products_loop1
  (iter : core.ops.range.Range Std.Usize)
  (x : Slice (field.Ext field.Fp 8#usize 7#usize))
  (y : Slice (field.Ext field.Fp 8#usize 7#usize))
  (products : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize
  7#usize))) :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  loop
    (fun (iter1, products1) => engine.check.second_products_loop1.body x y
      iter1 products1)
    (iter, products)

/-- [moulin_majority_full::engine::check::second_products]: loop body 2:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.second_products_loop2.body
  (k2 : Std.Usize) (up : alloc.vec.Vec field.Fp)
  (down : alloc.vec.Vec field.Fp) (inverses : alloc.vec.Vec field.Fp)
  (xs : secret.Secret (alloc.vec.Vec field.Fp))
  (ys : secret.Secret (alloc.vec.Vec field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (products : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize
  7#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))) (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done products)
  | some e =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) up e
    let i ← e - k2
    let i1 ← i - 1#usize
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) down
        i1
    let whole ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let i2 ← 2#usize * k2
    let i3 ← i2 - e
    let i4 ← 3#usize * k2
    let i5 ← i4 + 1#usize
    let i6 ← i5 - e
    let inverses1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice field.Fp)
        inverses { start := i3, «end» := i6 }
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) xs
    let s := alloc.vec.Vec.deref v
    let i7 ← k2 + 1#usize
    let e1 ← engine.check.dots s i7 inverses1
    let e2 ←
      field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar e1 whole
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) ys
    let s1 := alloc.vec.Vec.deref v1
    let i8 ← k2 + 1#usize
    let e3 ← engine.check.dots s1 i8 inverses1
    let e4 ←
      field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar e3 whole
    let e5 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar e2 e4
    let products1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) products e5
    ok (cont (iter1, products1))

/-- [moulin_majority_full::engine::check::second_products]: loop 2:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.second_products_loop2
  (iter : core.ops.range.Range Std.Usize) (k2 : Std.Usize)
  (up : alloc.vec.Vec field.Fp) (down : alloc.vec.Vec field.Fp)
  (inverses : alloc.vec.Vec field.Fp)
  (xs : secret.Secret (alloc.vec.Vec field.Fp))
  (ys : secret.Secret (alloc.vec.Vec field.Fp))
  (products : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize
  7#usize))) :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  loop
    (fun (iter1, products1) => engine.check.second_products_loop2.body k2 up
      down inverses xs ys iter1 products1)
    (iter, products)

/-- [moulin_majority_full::engine::check::second_products]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.second_products
  (x : Slice (field.Ext field.Fp 8#usize 7#usize))
  (y : Slice (field.Ext field.Fp 8#usize 7#usize)) :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  let i := Slice.len x
  let k2 ← i - 1#usize
  let i1 := Slice.len x
  let i2 ← i1 - 1#usize
  let points ← engine.check.integers_as_points i2
  let i3 ← 2#usize * k2
  let (up, down) ← engine.check.factorials i3
  let i4 ← 2#usize * k2
  let inverses := alloc.vec.Vec.with_capacity field.Fp i4
  let i5 ← 2#usize * k2
  let inverses1 ←
    engine.check.second_products_loop0 { start := 0#usize, «end» := i5 } k2 up
      down inverses
  let s := alloc.vec.Vec.deref points
  let xs ← engine.check.scaled x s
  let s1 := alloc.vec.Vec.deref points
  let ys ← engine.check.scaled y s1
  let i6 ← 2#usize * k2
  let v := alloc.vec.Vec.with_capacity (field.Ext field.Fp 8#usize 7#usize) i6
  let products ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) v
  let e ← Slice.index_usize x 0#usize
  let e1 ← Slice.index_usize y 0#usize
  let e2 ←
    field.Ext.Insts.CoreOpsArithMulExtExt.mul
      field.Fp.Insts.Moulin_majority_fullFieldScalar e e1
  let products1 ←
    secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) products e2
  let i7 ← k2 + 1#usize
  let products2 ←
    engine.check.second_products_loop1 { start := 2#usize, «end» := i7 } x y
      products1
  let i8 ← k2 + 1#usize
  let i9 ← 2#usize * k2
  let i10 ← i9 + 1#usize
  engine.check.second_products_loop2 { start := i8, «end» := i10 } k2 up down
    inverses1 xs ys products2

/-- [moulin_majority_full::engine::check::roots]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.roots_loop.body
  (w : field.Fp) (iter : core.ops.range.Range Std.Usize) (power : field.Fp)
  (roots : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fp ×
    (alloc.vec.Vec field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done roots)
  | some _ =>
    let roots1 ← alloc.vec.Vec.push roots power
    let power1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul power w
    ok (cont (iter1, power1, roots1))

/-- [moulin_majority_full::engine::check::roots]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.roots_loop
  (iter : core.ops.range.Range Std.Usize) (w : field.Fp) (power : field.Fp)
  (roots : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, power1, roots1) => engine.check.roots_loop.body w iter1 power1
      roots1)
    (iter, power, roots)

/-- [moulin_majority_full::engine::check::roots]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.roots (k1 : Std.Usize) : Result (alloc.vec.Vec field.Fp) := do
  let f ← field.Fp.from_i64 7#i64
  let i ← field.P
  let i1 ← i - 1#u64
  let i2 ← lift (UScalar.cast .U64 k1)
  let i3 ← 2#u64 * i2
  let i4 ← i1 / i3
  let w ← field.Fp.pow f i4
  let i5 ← 2#usize * k1
  let roots := alloc.vec.Vec.with_capacity field.Fp i5
  let i6 ← 2#usize * k1
  engine.check.roots_loop { start := 0#usize, «end» := i6 } w field.Fp.ONE
    roots

/-- [moulin_majority_full::engine::check::roots_as_points]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.roots_as_points_loop0.body
  (roots : alloc.vec.Vec field.Fp) (once : field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (pieces : alloc.vec.Vec (Array field.Fp 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    field.Fp 2#usize))) (alloc.vec.Vec (Array field.Fp 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pieces)
  | some j =>
    let i ← 2#usize * j
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
        roots i
    let i1 ← 2#usize * j
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
        roots i1
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 once
    let pieces1 ←
      alloc.vec.Vec.push pieces (Array.make 2#usize [ f, f2 ] : Array field.Fp
        2#usize)
    ok (cont (iter1, pieces1))

/-- [moulin_majority_full::engine::check::roots_as_points]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.roots_as_points_loop0
  (iter : core.ops.range.Range Std.Usize) (roots : alloc.vec.Vec field.Fp)
  (once : field.Fp) (pieces : alloc.vec.Vec (Array field.Fp 2#usize)) :
  Result (alloc.vec.Vec (Array field.Fp 2#usize))
  := do
  loop
    (fun (iter1, pieces1) => engine.check.roots_as_points_loop0.body roots once
      iter1 pieces1)
    (iter, pieces)

/-- [moulin_majority_full::engine::check::roots_as_points]: loop body 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.roots_as_points_loop1.body
  (k1 : Std.Usize) (roots : alloc.vec.Vec field.Fp) (twice : field.Fp)
  (last : field.Fp) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array field.Fp 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    field.Fp 2#usize))) (alloc.vec.Vec (Array field.Fp 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let a ←
      if j < k1
      then
        do
        let i ← 2#usize * j
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
          roots i
      else
        do
        let i ← j - k1
        let i1 ← 2#usize * i
        let i2 ← i1 + 1#usize
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
          roots i2
    let f ← field.Fp.Insts.CoreOpsArithSubFpFp.sub a last
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul a f
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 twice
    let all1 ←
      alloc.vec.Vec.push all (Array.make 2#usize [ a, f2 ] : Array field.Fp
        2#usize)
    ok (cont (iter1, all1))

/-- [moulin_majority_full::engine::check::roots_as_points]: loop 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.roots_as_points_loop1
  (iter : core.ops.range.Range Std.Usize) (k1 : Std.Usize)
  (roots : alloc.vec.Vec field.Fp) (twice : field.Fp)
  (all : alloc.vec.Vec (Array field.Fp 2#usize)) (last : field.Fp) :
  Result (alloc.vec.Vec (Array field.Fp 2#usize))
  := do
  loop
    (fun (iter1, all1) => engine.check.roots_as_points_loop1.body k1 roots
      twice last iter1 all1)
    (iter, all)

/-- [moulin_majority_full::engine::check::roots_as_points]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.roots_as_points
  (k1 : Std.Usize) :
  Result ((alloc.vec.Vec (Array field.Fp 2#usize)) × (alloc.vec.Vec (Array
    field.Fp 2#usize)))
  := do
  let roots ← engine.check.roots k1
  let i ← lift (UScalar.hcast .I64 k1)
  let f ← field.Fp.from_i64 i
  let once ← field.Fp.inv f
  let i1 ← lift (UScalar.hcast .I64 k1)
  let i2 ← 2#i64 * i1
  let f1 ← field.Fp.from_i64 i2
  let twice ← field.Fp.inv f1
  let pieces := alloc.vec.Vec.with_capacity (Array field.Fp 2#usize) k1
  let i3 ← 2#usize * k1
  let i4 ← i3 - 1#usize
  let all := alloc.vec.Vec.with_capacity (Array field.Fp 2#usize) i4
  let i5 ← 2#usize * k1
  let i6 ← i5 - 1#usize
  let last ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) roots
      i6
  let pieces1 ←
    engine.check.roots_as_points_loop0 { start := 0#usize, «end» := k1 } roots
      once pieces
  let i7 ← 2#usize * k1
  let i8 ← i7 - 1#usize
  let all1 ←
    engine.check.roots_as_points_loop1 { start := 0#usize, «end» := i8 } k1
      roots twice all last
  ok (pieces1, all1)

/-- [moulin_majority_full::engine::check::COLUMNS]
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.engine.check.COLUMNS : Std.Usize := 8#usize

/-- [moulin_majority_full::engine::check::add_columns]: loop body 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.add_columns_loop0_loop0.body
  (x : engine.check.Row 64#usize) (i : Std.Usize) (y : ring.integer.Held)
  (iter : core.ops.range.Range Std.Usize)
  (whole : Array ring.integer.Held 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    ring.integer.Held 8#usize)) ((engine.check.Row 64#usize) × (Array
    ring.integer.Held 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, whole))
  | some c =>
    let h ← Array.index_usize whole c
    let i1 ← 8#usize * i
    let i2 ← i1 + c
    let h1 ← Array.index_usize x.held i2
    let h2 ← ring.integer.Held.times h1 y
    let h3 ← ring.integer.Held.Insts.CoreOpsArithAddHeldHeld.add h h2
    let a ← Array.update whole c h3
    ok (cont (iter1, a))

/-- [moulin_majority_full::engine::check::add_columns]: loop 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.add_columns_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : engine.check.Row 64#usize)
  (whole : Array ring.integer.Held 8#usize) (i : Std.Usize)
  (y : ring.integer.Held) :
  Result ((engine.check.Row 64#usize) × (Array ring.integer.Held 8#usize))
  := do
  loop
    (fun (iter1, whole1) => engine.check.add_columns_loop0_loop0.body x i y
      iter1 whole1)
    (iter, whole)

/-- [moulin_majority_full::engine::check::add_columns]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.add_columns_loop0.body
  (y : engine.check.Row 8#usize) (iter : core.ops.range.Range Std.Usize)
  (x : engine.check.Row 64#usize) (whole : Array ring.integer.Held 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (engine.check.Row
    64#usize) × (Array ring.integer.Held 8#usize)) (Array ring.integer.Held
    8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done whole)
  | some i =>
    let h ← Array.index_usize y.held i
    let y1 ← ring.integer.Held.least h
    let (x1, whole1) ←
      engine.check.add_columns_loop0_loop0
        { start := 0#usize, «end» := 8#usize } x whole i y1
    ok (cont (iter1, x1, whole1))

/-- [moulin_majority_full::engine::check::add_columns]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.add_columns_loop0
  (iter : core.ops.range.Range Std.Usize) (x : engine.check.Row 64#usize)
  (y : engine.check.Row 8#usize) (whole : Array ring.integer.Held 8#usize) :
  Result (Array ring.integer.Held 8#usize)
  := do
  loop
    (fun (iter1, x1, whole1) => engine.check.add_columns_loop0.body y iter1 x1
      whole1)
    (iter, x, whole)

/-- [moulin_majority_full::engine::check::add_columns]: loop body 2:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.add_columns_loop1.body
  (whole : Array ring.integer.Held 8#usize)
  (iter : core.ops.range.Range Std.Usize) (a : Array ring.integer.Held 8#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    ring.integer.Held 8#usize)) (Array ring.integer.Held 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some c =>
    let h ← Array.index_usize whole c
    let h1 ← ring.integer.Held.least h
    let a1 ← Array.update a c h1
    ok (cont (iter1, a1))

/-- [moulin_majority_full::engine::check::add_columns]: loop 2:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.add_columns_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array ring.integer.Held 8#usize)
  (whole : Array ring.integer.Held 8#usize) :
  Result (Array ring.integer.Held 8#usize)
  := do
  loop
    (fun (iter1, a1) => engine.check.add_columns_loop1.body whole iter1 a1)
    (iter, a)

/-- [moulin_majority_full::engine::check::add_columns]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.add_columns
  (sum : engine.check.Row 8#usize) (x : engine.check.Row 64#usize)
  (y : engine.check.Row 8#usize) :
  Result (engine.check.Row 8#usize)
  := do
  let whole ←
    engine.check.add_columns_loop0
      { start := 0#usize, «end» := engine.check.COLUMNS } x y sum.held
  let a ←
    engine.check.add_columns_loop1 { start := 0#usize, «end» := 8#usize }
      sum.held whole
  ok { held := a }

/-- [moulin_majority_full::engine::check::add_rows]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.add_rows_loop.body
  (xs : Slice (engine.check.Row 64#usize))
  (ys : Slice (engine.check.Row 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (engine.check.Row 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (engine.check.Row 8#usize))) (Slice (engine.check.Row 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let (r, index_mut_back) ← Slice.index_mut_usize sums j
    let r1 ← Slice.index_usize xs j
    let r2 ← Slice.index_usize ys j
    let r3 ← engine.check.add_columns r r1 r2
    let s := index_mut_back r3
    ok (cont (iter1, s))

/-- [moulin_majority_full::engine::check::add_rows]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.add_rows_loop
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (engine.check.Row 8#usize))
  (xs : Slice (engine.check.Row 64#usize))
  (ys : Slice (engine.check.Row 8#usize)) :
  Result (Slice (engine.check.Row 8#usize))
  := do
  loop
    (fun (iter1, sums1) => engine.check.add_rows_loop.body xs ys iter1 sums1)
    (iter, sums)

/-- [moulin_majority_full::engine::check::add_rows]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.add_rows
  (sums : Slice (engine.check.Row 8#usize))
  (xs : Slice (engine.check.Row 64#usize))
  (ys : Slice (engine.check.Row 8#usize)) :
  Result (Slice (engine.check.Row 8#usize))
  := do
  let i := Slice.len sums
  engine.check.add_rows_loop { start := 0#usize, «end» := i } sums xs ys

/-- [moulin_majority_full::engine::check::held]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.held (x : field.Fp) : Result ring.integer.Held := do
  let i ← field.Fp.value x
  let i1 ← lift (UScalar.hcast .I64 i)
  ring.integer.Held.of i1

/-- [moulin_majority_full::engine::check::fill_y]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.fill_y_loop.body
  (piece : Slice field.Fp) (iter : core.ops.range.Range Std.Usize)
  (row : engine.check.Row 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (engine.check.Row
    8#usize)) (engine.check.Row 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let i1 := Slice.len piece
    let f ← if i < i1
            then Slice.index_usize piece i
            else ok field.Fp.ZERO
    let h ← engine.check.held f
    let a ← Array.update row.held i h
    ok (cont (iter1, { held := a }))

/-- [moulin_majority_full::engine::check::fill_y]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.fill_y_loop
  (iter : core.ops.range.Range Std.Usize) (row : engine.check.Row 8#usize)
  (piece : Slice field.Fp) :
  Result (engine.check.Row 8#usize)
  := do
  loop
    (fun (iter1, row1) => engine.check.fill_y_loop.body piece iter1 row1)
    (iter, row)

/-- [moulin_majority_full::engine::check::fill_y]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.check.fill_y
  (row : engine.check.Row 8#usize) (piece : Slice field.Fp) :
  Result (engine.check.Row 8#usize)
  := do
  engine.check.fill_y_loop { start := 0#usize, «end» := engine.check.COLUMNS }
    row piece

/-- [moulin_majority_full::engine::check::gather_y]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.gather_y_loop.body
  (y : Slice field.Fp) (first : Std.Usize) (k2 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (engine.check.Row 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (engine.check.Row 8#usize))) (Slice (engine.check.Row 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let (r, index_mut_back) ← Slice.index_mut_usize rows j
    let i ← k2 * j
    let i1 ← i + first
    let i2 ← k2 * j
    let i3 ← i2 + k2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        field.Fp) y { start := i1, «end» := i3 }
    let r1 ← engine.check.fill_y r s
    let s1 := index_mut_back r1
    ok (cont (iter1, s1))

/-- [moulin_majority_full::engine::check::gather_y]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.gather_y_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (engine.check.Row 8#usize)) (y : Slice field.Fp)
  (first : Std.Usize) (k2 : Std.Usize) :
  Result (Slice (engine.check.Row 8#usize))
  := do
  loop
    (fun (iter1, rows1) => engine.check.gather_y_loop.body y first k2 iter1
      rows1)
    (iter, rows)

/-- [moulin_majority_full::engine::check::gather_y]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.gather_y
  (rows : Slice (engine.check.Row 8#usize)) (y : Slice field.Fp)
  (first : Std.Usize) :
  Result (Slice (engine.check.Row 8#usize))
  := do
  let i := Slice.len y
  let i1 := Slice.len rows
  let k2 ← i / i1
  let i2 := Slice.len rows
  engine.check.gather_y_loop { start := 0#usize, «end» := i2 } rows y first k2

/-- [moulin_majority_full::engine::check::fill_x]: loop body 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.fill_x_loop0_loop0.body
  (i : Std.Usize) (entry : Array field.Fp 8#usize)
  (iter : core.ops.range.Range Std.Usize) (row : engine.check.Row 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (engine.check.Row
    64#usize)) (engine.check.Row 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some c =>
    let f ← Array.index_usize entry c
    let h ← engine.check.held f
    let i1 ← 8#usize * i
    let i2 ← i1 + c
    let a ← Array.update row.held i2 h
    ok (cont (iter1, { held := a }))

/-- [moulin_majority_full::engine::check::fill_x]: loop 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.fill_x_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (row : engine.check.Row 64#usize)
  (i : Std.Usize) (entry : Array field.Fp 8#usize) :
  Result (engine.check.Row 64#usize)
  := do
  loop
    (fun (iter1, row1) => engine.check.fill_x_loop0_loop0.body i entry iter1
      row1)
    (iter, row)

/-- [moulin_majority_full::engine::check::fill_x]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.fill_x_loop0.body
  (piece : Slice (field.Ext field.Fp 8#usize 7#usize))
  (iter : core.ops.range.Range Std.Usize) (row : engine.check.Row 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (engine.check.Row
    64#usize)) (engine.check.Row 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let i1 := Slice.len piece
    let entry ←
      if i < i1
      then Slice.index_usize piece i
      else ok (Array.repeat 8#usize field.Fp.ZERO)
    let row1 ←
      engine.check.fill_x_loop0_loop0 { start := 0#usize, «end» := 8#usize }
        row i entry
    ok (cont (iter1, row1))

/-- [moulin_majority_full::engine::check::fill_x]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.fill_x_loop0
  (iter : core.ops.range.Range Std.Usize) (row : engine.check.Row 64#usize)
  (piece : Slice (field.Ext field.Fp 8#usize 7#usize)) :
  Result (engine.check.Row 64#usize)
  := do
  loop
    (fun (iter1, row1) => engine.check.fill_x_loop0.body piece iter1 row1)
    (iter, row)

/-- [moulin_majority_full::engine::check::fill_x]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.check.fill_x
  (row : engine.check.Row 64#usize)
  (piece : Slice (field.Ext field.Fp 8#usize 7#usize)) :
  Result (engine.check.Row 64#usize)
  := do
  engine.check.fill_x_loop0 { start := 0#usize, «end» := engine.check.COLUMNS }
    row piece

/-- [moulin_majority_full::engine::check::gather_x]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.gather_x_loop.body
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (first : Std.Usize)
  (k2 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (engine.check.Row 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (engine.check.Row 64#usize))) (Slice (engine.check.Row 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let (r, index_mut_back) ← Slice.index_mut_usize rows j
    let i ← k2 * j
    let i1 ← i + first
    let i2 ← k2 * j
    let i3 ← i2 + k2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (field.Ext field.Fp 8#usize 7#usize)) x { start := i1, «end» := i3 }
    let r1 ← engine.check.fill_x r s
    let s1 := index_mut_back r1
    ok (cont (iter1, s1))

/-- [moulin_majority_full::engine::check::gather_x]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.gather_x_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (engine.check.Row 64#usize))
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (first : Std.Usize)
  (k2 : Std.Usize) :
  Result (Slice (engine.check.Row 64#usize))
  := do
  loop
    (fun (iter1, rows1) => engine.check.gather_x_loop.body x first k2 iter1
      rows1)
    (iter, rows)

/-- [moulin_majority_full::engine::check::gather_x]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.gather_x
  (rows : Slice (engine.check.Row 64#usize))
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (first : Std.Usize) :
  Result (Slice (engine.check.Row 64#usize))
  := do
  let i := Slice.len x
  let i1 := Slice.len rows
  let k2 ← i / i1
  let i2 := Slice.len rows
  engine.check.gather_x_loop { start := 0#usize, «end» := i2 } rows x first k2

/-- [moulin_majority_full::engine::check::twist]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.twist_loop.body
  {L : Std.Usize} (root : ring.integer.Held)
  (iter : core.ops.range.Range Std.Usize) (row : engine.check.Row L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (engine.check.Row L))
    (engine.check.Row L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some c =>
    let h ← Array.index_usize row.held c
    let h1 ← ring.integer.Held.times h root
    let a ← Array.update row.held c h1
    ok (cont (iter1, { held := a }))

/-- [moulin_majority_full::engine::check::twist]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.twist_loop
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (row : engine.check.Row L) (root : ring.integer.Held) :
  Result (engine.check.Row L)
  := do
  loop
    (fun (iter1, row1) => engine.check.twist_loop.body root iter1 row1)
    (iter, row)

/-- [moulin_majority_full::engine::check::twist]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.check.twist
  {L : Std.Usize} (row : engine.check.Row L) (root : ring.integer.Held) :
  Result (engine.check.Row L)
  := do
  engine.check.twist_loop { start := 0#usize, «end» := L } row root

/-- [moulin_majority_full::engine::check::split]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.split_loop.body
  {L : Std.Usize} (root : ring.integer.Held)
  (iter : core.ops.range.Range Std.Usize) (a : engine.check.Row L)
  (b : engine.check.Row L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (engine.check.Row L)
    × (engine.check.Row L)) ((engine.check.Row L) × (engine.check.Row L)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some c =>
    let x ← Array.index_usize a.held c
    let h ← Array.index_usize b.held c
    let t ← ring.integer.Held.times h root
    let h1 ← ring.integer.Held.Insts.CoreOpsArithAddHeldHeld.add x t
    let a1 ← Array.update a.held c h1
    let h2 ← ring.integer.Held.Insts.CoreOpsArithSubHeldHeld.sub x t
    let a2 ← Array.update b.held c h2
    ok (cont (iter1, { held := a1 }, { held := a2 }))

/-- [moulin_majority_full::engine::check::split]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.split_loop
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (a : engine.check.Row L) (b : engine.check.Row L) (root : ring.integer.Held)
  :
  Result ((engine.check.Row L) × (engine.check.Row L))
  := do
  loop
    (fun (iter1, a1, b1) => engine.check.split_loop.body root iter1 a1 b1)
    (iter, a, b)

/-- [moulin_majority_full::engine::check::split]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.check.split
  {L : Std.Usize} (a : engine.check.Row L) (b : engine.check.Row L)
  (root : ring.integer.Held) :
  Result ((engine.check.Row L) × (engine.check.Row L))
  := do
  engine.check.split_loop { start := 0#usize, «end» := L } a b root

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Extension}::extend]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.Extension.extend_loop0.body
  {L : Std.Usize} (root : ring.integer.Held)
  (iter : core.ops.range.Range Std.Usize) (low : Slice (engine.check.Row L))
  (high : Slice (engine.check.Row L)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (engine.check.Row L)) × (Slice (engine.check.Row L))) ((Slice
    (engine.check.Row L)) × (Slice (engine.check.Row L))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some j =>
    let (r, index_mut_back) ← Slice.index_mut_usize low j
    let (r1, index_mut_back1) ← Slice.index_mut_usize high j
    let (r2, r3) ← engine.check.split r r1 root
    let s := index_mut_back1 r3
    let s1 := index_mut_back r2
    ok (cont (iter1, s1, s))

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Extension}::extend]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.Extension.extend_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (low : Slice (engine.check.Row L)) (high : Slice (engine.check.Row L))
  (root : ring.integer.Held) :
  Result ((Slice (engine.check.Row L)) × (Slice (engine.check.Row L)))
  := do
  loop
    (fun (iter1, low1, high1) => engine.check.Extension.extend_loop0.body root
      iter1 low1 high1)
    (iter, low, high)

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Extension}::extend]: loop body 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.Extension.extend_loop1.body
  {L : Std.Usize} (roots : Slice ring.integer.Held)
  (iter : core.ops.range.Range Std.Usize) (low : Slice (engine.check.Row L))
  (high : Slice (engine.check.Row L)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (engine.check.Row L)) × (Slice (engine.check.Row L))) ((Slice
    (engine.check.Row L)) × (Slice (engine.check.Row L))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some j =>
    let (r, index_mut_back) ← Slice.index_mut_usize low j
    let (r1, index_mut_back1) ← Slice.index_mut_usize high j
    let h ← Slice.index_usize roots j
    let (r2, r3) ← engine.check.split r r1 h
    let s := index_mut_back1 r3
    let s1 := index_mut_back r2
    ok (cont (iter1, s1, s))

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Extension}::extend]: loop 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.Extension.extend_loop1
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (low : Slice (engine.check.Row L)) (high : Slice (engine.check.Row L))
  (roots : Slice ring.integer.Held) :
  Result ((Slice (engine.check.Row L)) × (Slice (engine.check.Row L)))
  := do
  loop
    (fun (iter1, low1, high1) => engine.check.Extension.extend_loop1.body roots
      iter1 low1 high1)
    (iter, low, high)

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Extension}::extend]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.Extension.extend
  {L : Std.Usize} (self : engine.check.Extension)
  (rows : Slice (engine.check.Row L)) (node : Std.Usize) :
  Result (Slice (engine.check.Row L))
  := do
  let i := Slice.len rows
  if i = 1#usize
  then
    let (r, index_mut_back) ← Slice.index_mut_usize rows 0#usize
    let i1 := alloc.vec.Vec.len self.twist
    let i2 ← node - i1
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.integer.Held) self.twist i2
    let r1 ← engine.check.twist r h
    ok (index_mut_back r1)
  else
    let i1 := Slice.len rows
    let half ← i1 / 2#usize
    let ((low, high), split_at_mut_back) ←
      core.slice.Slice.split_at_mut rows half
    let root ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.integer.Held) self.down node
    let (low1, high1) ←
      engine.check.Extension.extend_loop0 { start := 0#usize, «end» := half }
        low high root
    let i2 ← 2#usize * node
    let low2 ← engine.check.Extension.extend self low1 i2
    let i3 ← 2#usize * node
    let i4 ← i3 + 1#usize
    let high2 ← engine.check.Extension.extend self high1 i4
    let i5 ← 2#usize * half
    let roots ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        ring.integer.Held) self.up { start := half, «end» := i5 }
    let (low3, high3) ←
      engine.check.Extension.extend_loop1 { start := 0#usize, «end» := half }
        low2 high2 roots
    ok (split_at_mut_back (low3, high3))
partial_fixpoint

/-- [moulin_majority_full::engine::check::passes]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.passes_loop.body
  (extension : engine.check.Extension)
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (y : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (engine.check.Row 8#usize))
  (xs : Slice (engine.check.Row 64#usize))
  (ys : Slice (engine.check.Row 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (engine.check.Row 8#usize)) × (Slice (engine.check.Row 64#usize)) × (Slice
    (engine.check.Row 8#usize))) ((Slice (engine.check.Row 8#usize)) × (Slice
    (engine.check.Row 64#usize)) × (Slice (engine.check.Row 8#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, xs, ys))
  | some pass =>
    let i ← engine.check.COLUMNS * pass
    let xs1 ← engine.check.gather_x xs x i
    let i1 ← engine.check.COLUMNS * pass
    let ys1 ← engine.check.gather_y ys y i1
    let xs2 ← engine.check.Extension.extend extension xs1 1#usize
    let ys2 ← engine.check.Extension.extend extension ys1 1#usize
    let sums1 ← engine.check.add_rows sums xs2 ys2
    ok (cont (iter1, sums1, xs2, ys2))

/-- [moulin_majority_full::engine::check::passes]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.passes_loop
  (iter : core.ops.range.Range Std.Usize) (extension : engine.check.Extension)
  (sums : Slice (engine.check.Row 8#usize))
  (xs : Slice (engine.check.Row 64#usize))
  (ys : Slice (engine.check.Row 8#usize))
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (y : Slice field.Fp) :
  Result ((Slice (engine.check.Row 8#usize)) × (Slice (engine.check.Row
    64#usize)) × (Slice (engine.check.Row 8#usize)))
  := do
  loop
    (fun (iter1, sums1, xs1, ys1) => engine.check.passes_loop.body extension x
      y iter1 sums1 xs1 ys1)
    (iter, sums, xs, ys)

/-- [moulin_majority_full::engine::check::passes]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.passes
  (extension : engine.check.Extension)
  (sums : Slice (engine.check.Row 8#usize))
  (xs : Slice (engine.check.Row 64#usize))
  (ys : Slice (engine.check.Row 8#usize))
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (y : Slice field.Fp)
  (k2 : Std.Usize) :
  Result ((Slice (engine.check.Row 8#usize)) × (Slice (engine.check.Row
    64#usize)) × (Slice (engine.check.Row 8#usize)))
  := do
  let i ← core.num.Usize.div_ceil k2 engine.check.COLUMNS
  engine.check.passes_loop { start := 0#usize, «end» := i } extension sums xs
    ys x y

/-- [moulin_majority_full::engine::check::turned]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.turned_loop.body
  (k1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (turned : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done turned)
  | some node =>
    let i ← node / 2#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        turned i
    let i2 ← i1 / 2#usize
    let i3 ← node % 2#usize
    let i4 ← k1 / 2#usize
    let i5 ← i3 * i4
    let entry ← i2 + i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        turned node
    let turned1 := index_mut_back entry
    ok (cont (iter1, turned1))

/-- [moulin_majority_full::engine::check::turned]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.turned_loop
  (iter : core.ops.range.Range Std.Usize) (k1 : Std.Usize)
  (turned : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, turned1) => engine.check.turned_loop.body k1 iter1 turned1)
    (iter, turned)

/-- [moulin_majority_full::engine::check::turned]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.turned
  (k1 : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← 2#usize * k1
  let turned ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i
  let i1 ← 2#usize * k1
  engine.check.turned_loop { start := 2#usize, «end» := i1 } k1 turned

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Extension}::new]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.Extension.new_loop.body
  (k1 : Std.Usize) (roots : alloc.vec.Vec field.Fp)
  (turned : alloc.vec.Vec Std.Usize) (once : field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (down : alloc.vec.Vec ring.integer.Held)
  (twist : alloc.vec.Vec ring.integer.Held)
  (up : alloc.vec.Vec ring.integer.Held) (m : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.integer.Held) × (alloc.vec.Vec ring.integer.Held) × (alloc.vec.Vec
    ring.integer.Held) × Std.Usize) ((alloc.vec.Vec ring.integer.Held) ×
    (alloc.vec.Vec ring.integer.Held) × (alloc.vec.Vec ring.integer.Held)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (down, twist, up))
  | some i =>
    let i1 ← 2#usize * m
    let m1 ← if i = i1
             then ok i
             else ok m
    let i2 ← 2#usize * k1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        turned i
    let i4 ← i2 - i3
    let i5 ← 2#usize * k1
    let i6 ← i4 % i5
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
        roots i6
    let i7 ← field.Fp.centred f
    let h ← ring.integer.Held.of i7
    let down1 ← alloc.vec.Vec.push down h
    let i8 ← k1 + i
    let i9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        turned i8
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
        roots i9
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 once
    let i10 ← field.Fp.centred f2
    let h1 ← ring.integer.Held.of i10
    let twist1 ← alloc.vec.Vec.push twist h1
    let i11 ← i % m1
    let i12 ← k1 / m1
    let i13 ← i11 * i12
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
        roots i13
    let i14 ← field.Fp.centred f3
    let h2 ← ring.integer.Held.of i14
    let up1 ← alloc.vec.Vec.push up h2
    ok (cont (iter1, down1, twist1, up1, m1))

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Extension}::new]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.Extension.new_loop
  (iter : core.ops.range.Range Std.Usize) (k1 : Std.Usize)
  (roots : alloc.vec.Vec field.Fp) (turned : alloc.vec.Vec Std.Usize)
  (once : field.Fp) (down : alloc.vec.Vec ring.integer.Held)
  (twist : alloc.vec.Vec ring.integer.Held)
  (up : alloc.vec.Vec ring.integer.Held) (m : Std.Usize) :
  Result ((alloc.vec.Vec ring.integer.Held) × (alloc.vec.Vec ring.integer.Held)
    × (alloc.vec.Vec ring.integer.Held))
  := do
  loop
    (fun (iter1, down1, twist1, up1, m1) =>
      engine.check.Extension.new_loop.body k1 roots turned once iter1 down1
      twist1 up1 m1)
    (iter, down, twist, up, m)

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Extension}::new]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.Extension.new
  (k1 : Std.Usize) : Result engine.check.Extension := do
  let roots ← engine.check.roots k1
  let turned ← engine.check.turned k1
  let i ← lift (UScalar.hcast .I64 k1)
  let f ← field.Fp.from_i64 i
  let once ← field.Fp.inv f
  let down := alloc.vec.Vec.with_capacity ring.integer.Held k1
  let twist := alloc.vec.Vec.with_capacity ring.integer.Held k1
  let up := alloc.vec.Vec.with_capacity ring.integer.Held k1
  let (down1, twist1, up1) ←
    engine.check.Extension.new_loop { start := 0#usize, «end» := k1 } k1 roots
      turned once down twist up 1#usize
  ok { down := down1, twist := twist1, up := up1 }

/-- [moulin_majority_full::engine::check::{impl core::default::Default for moulin_majority_full::engine::check::Row<L>}::default]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.Row.Insts.CoreDefaultDefault.default
  (L : Std.Usize) : Result (engine.check.Row L) := do
  let h ← ring.integer.Held.ZERO
  let a := Array.repeat L h
  ok { held := a }

/-- Trait implementation: [moulin_majority_full::engine::check::{impl core::default::Default for moulin_majority_full::engine::check::Row<L>}]
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.check.Row.Insts.CoreDefaultDefault (L : Std.Usize) :
  core.default.Default (engine.check.Row L) := {
  default := engine.check.Row.Insts.CoreDefaultDefault.default L
}

/-- [moulin_majority_full::engine::check::{impl core::clone::Clone for moulin_majority_full::engine::check::Row<L>}::clone]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.Row.Insts.CoreCloneClone.clone
  {L : Std.Usize} (self : engine.check.Row L) :
  Result (engine.check.Row L)
  := do
  ok self

/-- Trait implementation: [moulin_majority_full::engine::check::{impl core::clone::Clone for moulin_majority_full::engine::check::Row<L>}]
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.check.Row.Insts.CoreCloneClone (L : Std.Usize) : core.clone.Clone
  (engine.check.Row L) := {
  clone := engine.check.Row.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::engine::check::{impl core::marker::Copy for moulin_majority_full::engine::check::Row<L>}]
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.check.Row.Insts.CoreMarkerCopy (L : Std.Usize) : core.marker.Copy
  (engine.check.Row L) := {
  cloneInst := engine.check.Row.Insts.CoreCloneClone L
}

/-- Trait implementation: [moulin_majority_full::engine::check::{impl zeroize::DefaultIsZeroes for moulin_majority_full::engine::check::Row<L>}]
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.check.Row.Insts.ZeroizeDefaultIsZeroes (L : Std.Usize) :
  zeroize.DefaultIsZeroes (engine.check.Row L) := {
  coremarkerCopyInst := engine.check.Row.Insts.CoreMarkerCopy L
  coredefaultDefaultInst := engine.check.Row.Insts.CoreDefaultDefault L
}

/-- [moulin_majority_full::engine::check::odd_products]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.odd_products
  (k1 : Std.Usize) (x : Slice (field.Ext field.Fp 8#usize 7#usize))
  (y : Slice field.Fp) :
  Result (secret.Secret (alloc.vec.Vec (engine.check.Row 8#usize)))
  := do
  let i := Slice.len y
  let k2 ← i / k1
  let extension ← engine.check.Extension.new k1
  let r ← engine.check.Row.Insts.CoreDefaultDefault.default 8#usize
  let v ←
    alloc.vec.from_elem (engine.check.Row.Insts.CoreCloneClone 8#usize) r k1
  let sums ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (engine.check.Row.Insts.ZeroizeDefaultIsZeroes 8#usize)) v
  let r1 ← engine.check.Row.Insts.CoreDefaultDefault.default 64#usize
  let v1 ←
    alloc.vec.from_elem (engine.check.Row.Insts.CoreCloneClone 64#usize) r1 k1
  let xs ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (engine.check.Row.Insts.ZeroizeDefaultIsZeroes 64#usize)) v1
  let r2 ← engine.check.Row.Insts.CoreDefaultDefault.default 8#usize
  let v2 ←
    alloc.vec.from_elem (engine.check.Row.Insts.CoreCloneClone 8#usize) r2 k1
  let ys ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (engine.check.Row.Insts.ZeroizeDefaultIsZeroes 8#usize)) v2
  let (v3, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (engine.check.Row.Insts.ZeroizeDefaultIsZeroes 8#usize)) sums
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let (v4, _) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (engine.check.Row.Insts.ZeroizeDefaultIsZeroes 64#usize)) xs
  let (s1, _) ← lift (alloc.vec.Vec.deref_mut v4)
  let (v5, _) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (engine.check.Row.Insts.ZeroizeDefaultIsZeroes 8#usize)) ys
  let (s2, _) ← lift (alloc.vec.Vec.deref_mut v5)
  let (s3, _, _) ← engine.check.passes extension s s1 s2 x y k2
  let v6 := deref_mut_back1 s3
  ok (deref_mut_back v6)

/-- [moulin_majority_full::engine::check::weighted]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.weighted_loop.body
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (y : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sum : engine.check.Long) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.check.Long)
    engine.check.Long)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let e ← Slice.index_usize x i
    let f ← Slice.index_usize y i
    let sum1 ← engine.check.Long.add_scaled sum e f
    ok (cont (iter1, sum1))

/-- [moulin_majority_full::engine::check::weighted]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.weighted_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (sum : engine.check.Long)
  (y : Slice field.Fp) :
  Result engine.check.Long
  := do
  loop
    (fun (iter1, sum1) => engine.check.weighted_loop.body x y iter1 sum1)
    (iter, sum)

/-- [moulin_majority_full::engine::check::weighted]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.weighted
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (y : Slice field.Fp) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  let sum ← engine.check.Long.Insts.CoreDefaultDefault.default
  let i := Slice.len x
  let y1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fp) y { «end» := i }
  let i1 := Slice.len x
  let sum1 ←
    engine.check.weighted_loop { start := 0#usize, «end» := i1 } x sum y1
  engine.check.Long.reduced sum1

/-- [moulin_majority_full::engine::check::residue]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.residue (x : ring.integer.Held) : Result field.Fp := do
  let i ← ring.integer.Held.integer x
  let i1 ← field.P
  let i2 ← lift (UScalar.hcast .I64 i1)
  let i3 ← lift (core.num.I64.wrapping_add i i2)
  let i4 ← lift (IScalar.hcast .U64 i3)
  field.Fp.reduce i4

/-- [moulin_majority_full::engine::check::residues]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.residues_loop.body
  (row : engine.check.Row 8#usize) (iter : core.ops.range.Range Std.Usize)
  (values : Array field.Fp 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array field.Fp
    8#usize)) (Array field.Fp 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some c =>
    let h ← Array.index_usize row.held c
    let f ← engine.check.residue h
    let a ← Array.update values c f
    ok (cont (iter1, a))

/-- [moulin_majority_full::engine::check::residues]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.residues_loop
  (iter : core.ops.range.Range Std.Usize) (row : engine.check.Row 8#usize)
  (values : Array field.Fp 8#usize) :
  Result (Array field.Fp 8#usize)
  := do
  loop
    (fun (iter1, values1) => engine.check.residues_loop.body row iter1 values1)
    (iter, values)

/-- [moulin_majority_full::engine::check::residues]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.residues
  (row : engine.check.Row 8#usize) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  let values := Array.repeat 8#usize field.Fp.ZERO
  let values1 ←
    engine.check.residues_loop { start := 0#usize, «end» := 8#usize } row
      values
  ok values1

/-- [moulin_majority_full::engine::check::first_products]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.first_products_loop0.body
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (y : Slice field.Fp)
  (k2 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (products : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize
  7#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))) (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done products)
  | some j =>
    let i ← k2 * j
    let i1 ← k2 * j
    let i2 ← i1 + k2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (field.Ext field.Fp 8#usize 7#usize)) x { start := i, «end» := i2 }
    let i3 ← k2 * j
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp) y
        { start := i3 }
    let e ← engine.check.weighted s s1
    let products1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) products e
    ok (cont (iter1, products1))

/-- [moulin_majority_full::engine::check::first_products]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.first_products_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (y : Slice field.Fp)
  (k2 : Std.Usize)
  (products : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize
  7#usize))) :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  loop
    (fun (iter1, products1) => engine.check.first_products_loop0.body x y k2
      iter1 products1)
    (iter, products)

/-- [moulin_majority_full::engine::check::first_products]: loop body 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.first_products_loop1.body
  (odd : secret.Secret (alloc.vec.Vec (engine.check.Row 8#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (products : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize
  7#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))) (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done products)
  | some j =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (engine.check.Row.Insts.ZeroizeDefaultIsZeroes 8#usize)) odd
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (engine.check.Row 8#usize)) v j
    let e ← engine.check.residues r
    let products1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) products e
    ok (cont (iter1, products1))

/-- [moulin_majority_full::engine::check::first_products]: loop 1:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.first_products_loop1
  (iter : core.ops.range.Range Std.Usize)
  (odd : secret.Secret (alloc.vec.Vec (engine.check.Row 8#usize)))
  (products : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize
  7#usize))) :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  loop
    (fun (iter1, products1) => engine.check.first_products_loop1.body odd iter1
      products1)
    (iter, products)

/-- [moulin_majority_full::engine::check::first_products]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.first_products
  (k1 : Std.Usize) (x : Slice (field.Ext field.Fp 8#usize 7#usize))
  (y : Slice field.Fp) :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  let i := Slice.len y
  let k2 ← i / k1
  let odd ← engine.check.odd_products k1 x y
  let i1 ← 2#usize * k1
  let i2 ← i1 - 2#usize
  let v := alloc.vec.Vec.with_capacity (field.Ext field.Fp 8#usize 7#usize) i2
  let products ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) v
  let products1 ←
    engine.check.first_products_loop0 { start := 1#usize, «end» := k1 } x y k2
      products
  let i3 ← k1 - 1#usize
  engine.check.first_products_loop1 { start := 0#usize, «end» := i3 } odd
    products1

/-- [moulin_majority_full::engine::check::misses]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.misses_loop.body
  (r : field.Ext field.Fp 8#usize 7#usize)
  (iter : core.ops.range.Range Std.Usize) (apart : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done apart)
  | some e =>
    let i ← lift (UScalar.hcast .I64 e)
    let f ← field.Fp.from_i64 i
    let e1 ←
      field.Ext.of 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar f
    let b ←
      core.cmp.PartialEq.ne.trait_default (field.Ext.Insts.CoreCmpPartialEqExt
        8#usize 7#usize field.Fp.Insts.CoreCmpPartialEqFp) r e1
    ok (cont (iter1, apart && b))

/-- [moulin_majority_full::engine::check::misses]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.misses_loop
  (iter : core.ops.range.Range Std.Usize)
  (r : field.Ext field.Fp 8#usize 7#usize) (apart : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, apart1) => engine.check.misses_loop.body r iter1 apart1)
    (iter, apart)

/-- [moulin_majority_full::engine::check::misses]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.misses
  (r : field.Ext field.Fp 8#usize 7#usize) (k2 : Std.Usize) : Result Bool := do
  let i ← k2 + 1#usize
  engine.check.misses_loop { start := 1#usize, «end» := i } r true

/-- [moulin_majority_full::engine::check::vector]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.vector
  (received : link.received.Received) (place : Std.Usize) (k : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let f ← link.received.Received.field received 0#usize
  let q ← link.received.Received.impl.quorum received
  let forms ← wire.Field.entry_of f q place
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      wire.Vector) forms { «end» := k }
  let start ← wire.len s
  let s1 ← link.received.Received.entry received 0#usize place
  let v ← Slice.index_usize forms k
  let i ← wire.Vector.len v
  let i1 ← start + i
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) s1 { start, «end» := i1 }

/-- [moulin_majority_full::engine::check::opened]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.opened_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (received : link.received.Received) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some place =>
    let s ← engine.check.vector received place k
    let rows1 ← wire.read_into fieldScalarInst s rows
    ok (cont (iter1, rows1))

/-- [moulin_majority_full::engine::check::opened]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.opened_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (received : link.received.Received)
  (k : Std.Usize) (rows : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, rows1) => engine.check.opened_loop.body fieldScalarInst
      received k iter1 rows1)
    (iter, rows)

/-- [moulin_majority_full::engine::check::opened]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.opened
  {F : Type} (fieldScalarInst : field.Scalar F)
  (received : link.received.Received) (side : quorum.Side) (k : Std.Usize) :
  Result ((alloc.vec.Vec F) × Bool)
  := do
  let quorum1 ← link.received.Received.impl.quorum received
  let iter ← quorum.Quorum.places quorum1 side
  let rows ←
    engine.check.opened_loop fieldScalarInst iter received k (alloc.vec.Vec.new
      F)
  let v ← quorum.Quorum.points quorum1 side
  let s := alloc.vec.Vec.deref v
  let f ← shamir.Fit.at_zero fieldScalarInst s quorum1.f
  let s1 := alloc.vec.Vec.deref rows
  let (values, misfit) ← shamir.Fit.read fieldScalarInst f s1
  let b := core.option.Option.is_none misfit
  ok (values, b)

/-- [moulin_majority_full::engine::check::listed]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.listed
  {F : Type} {Clause0_Wide : Type} (fieldExtendedInst : field.Extended F
  Clause0_Wide) (received : link.received.Received) (k : Std.Usize) :
  Result (core.result.Result Clause0_Wide End)
  := do
  let (value, fits) ←
    engine.check.opened fieldExtendedInst.ScalarInst received
      quorum.Side.Dealers k
  let r ← check Test.CoinDegree fits
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← core.hint.black_box received
    let (again, _) ←
      engine.check.opened fieldExtendedInst.ScalarInst r1 quorum.Side.Dealers k
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice F) value
        ()
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice F) again
        ()
    let b ←
      core.slice.cmp.PartialEqSlice.eq
        fieldExtendedInst.ScalarInst.corecmpPartialEqInst s s1
    if b
    then
      let s2 := alloc.vec.Vec.deref value
      let t ← fieldExtendedInst.ElementInst.read s2 0#usize
      ok (core.result.Result.Ok t)
    else ok (core.result.Result.Err End.Source)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Clause0_Wide (core.convert.FromSame End) residual

/-- [moulin_majority_full::engine::check::coin]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.coin
  (received : link.received.Received) :
  Result (core.result.Result (field.Ext field.Fp 8#usize 7#usize) End)
  := do
  engine.check.listed field.Fp.Insts.Moulin_majority_fullFieldExtendedExtFp87
    received 0#usize

/-- [moulin_majority_full::engine::check::last_coin]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.last_coin
  (received : link.received.Received) (products : Std.Usize) :
  Result (core.result.Result (field.Ext field.Fp 8#usize 7#usize) End)
  := do
  let r ← engine.check.coin received
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← engine.check.pieces products
    let i ← Array.index_usize a 1#usize
    let b ← engine.check.misses val i
    let r1 ← check Test.CoinRange b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok val)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (field.Ext field.Fp 8#usize 7#usize) (core.convert.FromSame End)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (field.Ext field.Fp 8#usize 7#usize) (core.convert.FromSame End) residual

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Check}::unmasked]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.Check.unmasked_loop.body
  (self : engine.check.Check) (sums : Slice field.Fp) (masks : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (h : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))) (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h)
  | some e =>
    let e1 ←
      field.Ext.at 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar sums e
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points.plain
    let s := alloc.vec.Vec.deref v
    let i ← masks + e
    let e2 ←
      field.Ext.at 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar s i
    let e3 ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar e1 e2
    let h1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) h e3
    ok (cont (iter1, h1))

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Check}::unmasked]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.Check.unmasked_loop
  (iter : core.ops.range.Range Std.Usize) (self : engine.check.Check)
  (sums : Slice field.Fp) (masks : Std.Usize)
  (h : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  loop
    (fun (iter1, h1) => engine.check.Check.unmasked_loop.body self sums masks
      iter1 h1)
    (iter, h)

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Check}::unmasked]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.Check.unmasked
  (self : engine.check.Check) (sums : Slice field.Fp) (masks : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  let i := Slice.len sums
  let i1 ← i / 8#usize
  let v := alloc.vec.Vec.with_capacity (field.Ext field.Fp 8#usize 7#usize) i1
  let h ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) v
  let i2 := Slice.len sums
  let i3 ← i2 / 8#usize
  engine.check.Check.unmasked_loop { start := 0#usize, «end» := i3 } self sums
    masks h

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Check}::starts]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.Check.starts
  (self : engine.check.Check) : Result (Array Std.Usize 3#usize) := do
  let a ← engine.check.sums self.products
  let i ← Array.index_usize a 0#usize
  let pair ← engine.check.COINS + i
  let i1 ← pair + engine.check.PAIR
  ok (Array.make 3#usize [ engine.check.COINS, pair, i1 ])

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Check}::last]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.Check.last
  (self : engine.check.Check) (sums : Slice field.Fp)
  (r : field.Ext field.Fp 8#usize 7#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points.plain
  let b ← alloc.vec.Vec.is_empty Global v
  if b
  then
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) self.kept_fits
    let s := alloc.vec.Vec.deref v1
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  else
    let a ← engine.check.pieces self.products
    let k2 ← Array.index_usize a 1#usize
    let a1 ← engine.check.Check.starts self
    let i ← Array.index_usize a1 2#usize
    let h ← engine.check.Check.unmasked self sums i
    let i1 ← 2#usize * k2
    let v1 ← engine.check.integers_as_points i1
    let s := alloc.vec.Vec.deref v1
    let all ← engine.check.weights_at r s
    let v2 ← engine.check.integers_as_points k2
    let s1 := alloc.vec.Vec.deref v2
    let weights ← engine.check.weights_at r s1
    let v3 := alloc.vec.Vec.with_capacity field.Fp 24#usize
    let left ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) v3
    let s2 := alloc.vec.Vec.deref weights
    let v4 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) self.folded_x
    let s3 := alloc.vec.Vec.deref v4
    let e ← engine.check.inner s2 s3
    let s4 ← lift (Array.to_slice e)
    let left1 ←
      secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
        left s4
    let s5 := alloc.vec.Vec.deref weights
    let v5 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) self.folded_y
    let s6 := alloc.vec.Vec.deref v5
    let e1 ← engine.check.inner s5 s6
    let s7 ← lift (Array.to_slice e1)
    let left2 ←
      secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
        left1 s7
    let e2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) all 0#usize
    let v6 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) h
    let e3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v6 0#usize
    let e4 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar e2 e3
    let e5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) all 1#usize
    let v7 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) self.z
    let e6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v7 0#usize
    let v8 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) h
    let s8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        (field.Ext field.Fp 8#usize 7#usize)) v8
        { start := 1#usize, «end» := k2 }
    let e7 ← engine.check.less e6 s8
    let e8 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar e5 e7
    let e9 ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar e4 e8
    let s9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        (field.Ext field.Fp 8#usize 7#usize)) all { start := 2#usize }
    let v9 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) h
    let s10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        (field.Ext field.Fp 8#usize 7#usize)) v9 { start := 1#usize }
    let e10 ← engine.check.inner s9 s10
    let e11 ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar e9 e10
    let s11 ← lift (Array.to_slice e11)
    let left3 ←
      secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
        left2 s11
    let v10 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) left3
    let s12 := alloc.vec.Vec.deref v10
    let v11 ←
      wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s12
    let s13 ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v11
    let v12 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s13
    let s14 := alloc.vec.Vec.deref v12
    let v13 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) self.plain_fit
    let s15 := alloc.vec.Vec.deref v13
    let v14 ← engine.check.joined s14 s15
    let dealers ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v14
    let v15 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) self.kept_fits
    let s16 := alloc.vec.Vec.deref v15
    let v16 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) dealers
    let s17 := alloc.vec.Vec.deref v16
    engine.check.joined s16 s17

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Check}::masked]: loop body 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.engine.check.Check.masked_loop.body
  (self : engine.check.Check)
  (products : Slice (field.Ext field.Fp 8#usize 7#usize)) (masks : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (values : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some e =>
    let e1 ← Slice.index_usize products e
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points.plain
    let s := alloc.vec.Vec.deref v
    let i ← masks + e
    let e2 ←
      field.Ext.at 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar s i
    let e3 ←
      field.Ext.Insts.CoreOpsArithSubExtExt.sub
        field.Fp.Insts.Moulin_majority_fullFieldScalar e1 e2
    let s1 ← lift (Array.to_slice e3)
    let values1 ←
      secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
        values s1
    ok (cont (iter1, values1))

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Check}::masked]: loop 0:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.engine.check.Check.masked_loop
  (iter : core.ops.range.Range Std.Usize) (self : engine.check.Check)
  (products : Slice (field.Ext field.Fp 8#usize 7#usize)) (masks : Std.Usize)
  (values : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, values1) => engine.check.Check.masked_loop.body self products
      masks iter1 values1)
    (iter, values)

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Check}::masked]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.Check.masked
  (self : engine.check.Check) (link1 : link.Link)
  (products : Slice (field.Ext field.Fp 8#usize 7#usize)) (masks : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len products
  let i1 ← 8#usize * i
  let v := alloc.vec.Vec.with_capacity field.Fp i1
  let values ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i2 := Slice.len products
  let values1 ←
    engine.check.Check.masked_loop { start := 0#usize, «end» := i2 } self
      products masks values
  engine.padded link1 values1

/-- [moulin_majority_full::engine::check::none]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.none
  {T : Type} (zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes T) :
  Result (secret.Secret (alloc.vec.Vec T))
  := do
  secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
    zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new T)

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Check}::second]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.Check.second
  (self : engine.check.Check) (link1 : link.Link) (sums : Slice field.Fp)
  (r : field.Ext field.Fp 8#usize 7#usize) :
  Result ((alloc.vec.Vec Std.U8) × engine.check.Check)
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points.plain
  let b ← alloc.vec.Vec.is_empty Global v
  if b
  then ok (alloc.vec.Vec.new Std.U8, self)
  else
    let a ← engine.check.pieces self.products
    let k1 ← Array.index_usize a 0#usize
    let starts ← engine.check.Check.starts self
    let p ← engine.check.roots_as_points k1
    let i ← Array.index_usize starts 0#usize
    let h ← engine.check.Check.unmasked self sums i
    let (pieces, all) := p
    let s := alloc.vec.Vec.deref all
    let weights ← engine.check.weights_at r s
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) weights 0#usize
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) self.z
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v1 0#usize
    let v2 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) h
    let i1 ← k1 - 1#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        (field.Ext field.Fp 8#usize 7#usize)) v2 { «end» := i1 }
    let e2 ← engine.check.less e1 s1
    let e3 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar e e2
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        (field.Ext field.Fp 8#usize 7#usize)) weights { start := 1#usize }
    let v3 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) h
    let s3 := alloc.vec.Vec.deref v3
    let e4 ← engine.check.inner s2 s3
    let e5 ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar e3 e4
    let (v4, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) self.z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v4 0#usize
    let s4 ←
      engine.check.none (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)
    let (x, s5) := core.mem.replace self.x s4
    let s6 ← engine.check.none field.Fp.Insts.ZeroizeDefaultIsZeroes
    let (y, s7) := core.mem.replace self.y s6
    let v5 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points.plain
    let s8 := alloc.vec.Vec.deref v5
    let i2 ← Array.index_usize starts 1#usize
    let e6 ←
      field.Ext.at 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar s8 i2
    let v6 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points.plain
    let s9 := alloc.vec.Vec.deref v6
    let i3 ← Array.index_usize starts 1#usize
    let i4 ← i3 + 1#usize
    let e7 ←
      field.Ext.at 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar s9 i4
    let s10 := alloc.vec.Vec.deref pieces
    let v7 ← engine.check.weights_at r s10
    let s11 := alloc.vec.Vec.deref v7
    let v8 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) x
    let s12 := alloc.vec.Vec.deref v8
    let v9 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) y
    let s13 := alloc.vec.Vec.deref v9
    let (s14, s15) ←
      engine.check.fold s11 s12 s13 (Array.make 2#usize [ e6, e7 ])
    core.mem.drop (x, y)
    let v10 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) s14
    let s16 := alloc.vec.Vec.deref v10
    let v11 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) s15
    let s17 := alloc.vec.Vec.deref v11
    let products ← engine.check.second_products s16 s17
    let v12 := index_mut_back e5
    let s18 := deref_mut_back v12
    let v13 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) products
    let s19 := alloc.vec.Vec.deref v13
    let i5 ← Array.index_usize starts 2#usize
    let v14 ←
      engine.check.Check.masked
        {
          self
            with
            x := s5, y := s7, folded_x := s14, folded_y := s15, z := s18
        } link1 s19 i5
    ok (v14,
      { self with x := s5, y := s7, folded_x := s14, folded_y := s15, z := s18
      })

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Check}::first]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.Check.first
  (self : engine.check.Check) (link1 : link.Link)
  (coins : ((field.Ext field.Fp 8#usize 7#usize) × (field.Ext field.Fq 16#usize
  5#usize))) (program1 : program.Program) :
  Result ((alloc.vec.Vec Std.U8) × engine.check.Check)
  := do
  let s ← engine.check.none field.Fp.Insts.ZeroizeDefaultIsZeroes
  let (kept, s1) := core.mem.replace self.points.kept s
  let s2 ← engine.check.none field.Fq.Insts.ZeroizeDefaultIsZeroes
  let (kept_q, s3) := core.mem.replace self.points.kept_q s2
  let s4 ← engine.check.none field.Fq.Insts.ZeroizeDefaultIsZeroes
  let (e, e1) := coins
  let s5 ← lift (Array.to_slice (Std.Array.empty field.Fp))
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) kept
  let s6 := alloc.vec.Vec.deref v
  let s7 ←
    engine.check.fit_sum field.Fp.Insts.Moulin_majority_fullFieldScalar
      (field.Ext.Insts.Moulin_majority_fullFieldElement 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar) e s5 s6
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s7
  let s8 := alloc.vec.Vec.deref v1
  let s9 ← lift (Array.to_slice (Std.Array.empty field.Fq))
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) kept_q
  let s10 := alloc.vec.Vec.deref v2
  let s11 ←
    engine.check.fit_sum field.Fq.Insts.Moulin_majority_fullFieldScalar
      (field.Ext.Insts.Moulin_majority_fullFieldElement 16#usize 5#usize
      field.Fq.Insts.Moulin_majority_fullFieldScalar) e1 s9 s10
  let v3 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s11
  let s12 := alloc.vec.Vec.deref v3
  let v4 ← engine.check.joined s8 s12
  let s13 ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v4
  let v5 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points.plain
  let b ← alloc.vec.Vec.is_empty Global v5
  if b
  then
    ok (alloc.vec.Vec.new Std.U8,
      {
        self
          with
          points :=
            { self.points with plain_q := s4, kept := s1, kept_q := s3 },
          kept_fits := s13
      })
  else
    let s14 ← program.Program.plain program1
    let v6 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points.plain
    let s15 := alloc.vec.Vec.deref v6
    let s16 ←
      engine.check.fit_sum field.Fp.Insts.Moulin_majority_fullFieldScalar
        (field.Ext.Insts.Moulin_majority_fullFieldElement 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar) e s14 s15
    let pieces ← engine.check.pieces self.products
    let i ← Array.index_usize pieces 0#usize
    let i1 ← Array.index_usize pieces 1#usize
    let i2 ← i * i1
    let (s17, s18, s19) ← program.Program.weigh program1 e i2
    let i3 ← Array.index_usize pieces 0#usize
    let v7 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) s17
    let s20 := alloc.vec.Vec.deref v7
    let v8 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) s18
    let s21 := alloc.vec.Vec.deref v8
    let products ← engine.check.first_products i3 s20 s21
    let v9 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) products
    let s22 := alloc.vec.Vec.deref v9
    let a ←
      engine.check.Check.starts
        {
          self
            with
            points :=
              { self.points with plain_q := s4, kept := s1, kept_q := s3 },
            x := s17,
            y := s18,
            z := s19,
            kept_fits := s13,
            plain_fit := s16
        }
    let i4 ← Array.index_usize a 0#usize
    let v10 ←
      engine.check.Check.masked
        {
          self
            with
            points :=
              { self.points with plain_q := s4, kept := s1, kept_q := s3 },
            x := s17,
            y := s18,
            z := s19,
            kept_fits := s13,
            plain_fit := s16
        } link1 s22 i4
    ok (v10,
      {
        self
          with
          points :=
            { self.points with plain_q := s4, kept := s1, kept_q := s3 },
          x := s17,
          y := s18,
          z := s19,
          kept_fits := s13,
          plain_fit := s16
      })

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Check}::listed]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.Check.listed
  (self : engine.check.Check) (coin : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points.plain
  let b ← alloc.vec.Vec.is_empty Global v
  if b
  then ok (alloc.vec.Vec.new Std.U8)
  else
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points.plain
    let i ← 8#usize * coin
    let i1 ← 8#usize * coin
    let i2 ← i1 + 8#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice field.Fp)
        v1 { start := i, «end» := i2 }
    let v2 ← wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s
    let first ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v2
    let count ← if coin = 0#usize
                then ok engine.check.PLAIN_Q
                else ok 0#usize
    let v3 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) self.points.plain_q
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        field.Fq) v3 { «end» := count }
    let v4 ←
      wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar s1
    let second ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v4
    let v5 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) first
    let s2 := alloc.vec.Vec.deref v5
    let v6 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) second
    let s3 := alloc.vec.Vec.deref v6
    engine.check.joined s2 s3

/-- [moulin_majority_full::engine::check::{moulin_majority_full::engine::check::Check}::new]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.Check.new
  (products : Std.Usize) (points : dealt.Points) :
  Result engine.check.Check
  := do
  let x ←
    engine.check.none (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)
  let y ← engine.check.none field.Fp.Insts.ZeroizeDefaultIsZeroes
  let z ←
    engine.check.none (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)
  let s ←
    engine.check.none (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)
  let s1 ←
    engine.check.none (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)
  let s2 ← engine.check.none U8.Insts.ZeroizeDefaultIsZeroes
  let s3 ← engine.check.none U8.Insts.ZeroizeDefaultIsZeroes
  ok
    {
      products,
      points,
      x,
      y,
      folded_x := s,
      folded_y := s1,
      z,
      kept_fits := s2,
      plain_fit := s3
    }

/-- [moulin_majority_full::engine::check::test]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.test
  (received : link.received.Received) :
  Result (core.result.Result Unit End)
  := do
  let (values, fits) ←
    engine.check.opened field.Fp.Insts.Moulin_majority_fullFieldScalar received
      quorum.Side.Dealers 2#usize
  let b : Bool ←
    if fits
    then
      do
      let s := alloc.vec.Vec.deref values
      let e ←
        field.Ext.at 8#usize 7#usize
          field.Fp.Insts.Moulin_majority_fullFieldScalar s 0#usize
      let s1 := alloc.vec.Vec.deref values
      let e1 ←
        field.Ext.at 8#usize 7#usize
          field.Fp.Insts.Moulin_majority_fullFieldScalar s1 1#usize
      let e2 ←
        field.Ext.Insts.CoreOpsArithMulExtExt.mul
          field.Fp.Insts.Moulin_majority_fullFieldScalar e e1
      let s2 := alloc.vec.Vec.deref values
      let e3 ←
        field.Ext.at 8#usize 7#usize
          field.Fp.Insts.Moulin_majority_fullFieldScalar s2 2#usize
      field.Ext.Insts.CoreCmpPartialEqExt.eq field.Fp.Insts.CoreCmpPartialEqFp
        e2 e3
    else ok false
  let r ← check Test.Products b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (_, plain) ←
      engine.check.opened field.Fp.Insts.Moulin_majority_fullFieldScalar
        received quorum.Side.Dealers 3#usize
    let b1 : Bool ←
      if plain
      then
        do
        let (_, b2) ←
          engine.check.opened field.Fp.Insts.Moulin_majority_fullFieldScalar
            received quorum.Side.Old 0#usize
        if b2
        then
          let (_, b3) ←
            engine.check.opened field.Fq.Insts.Moulin_majority_fullFieldScalar
              received quorum.Side.Old 1#usize
          ok b3
        else ok false
      else ok false
    check Test.DealtDegree b1
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame End) residual

/-- [moulin_majority_full::engine::check::first_coins]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.first_coins
  (received : link.received.Received) :
  Result (core.result.Result ((field.Ext field.Fp 8#usize 7#usize) × (field.Ext
    field.Fq 16#usize 5#usize)) End)
  := do
  let r ←
    engine.check.listed field.Fp.Insts.Moulin_majority_fullFieldExtendedExtFp87
      received 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ←
      engine.check.listed
        field.Fq.Insts.Moulin_majority_fullFieldExtendedExtFq165 received
        1#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok (val, val1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((field.Ext field.Fp 8#usize 7#usize) × (field.Ext field.Fq 16#usize
        5#usize)) (core.convert.FromSame End) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((field.Ext field.Fp 8#usize 7#usize) × (field.Ext field.Fq 16#usize
      5#usize)) (core.convert.FromSame End) residual

/-- [moulin_majority_full::engine::check::gate]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.gate : Result (alloc.vec.Vec wire.Field) := do
  let p ← wire.Vector.values 8#usize
  let q ← wire.Vector.values_q 16#usize
  let v ← wire.Vector.values 24#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ p, q, v, p ] : Array
      wire.Vector 4#usize))
  let ret := alloc.slice.Slice.into_vec y
  let f ← wire.Field.of (wire.Route.Echo wire.Name.Gate) ret
  let y1 ←
    lift (Std.Array.to_slice (Array.make 2#usize [ p, q ] : Array wire.Vector
      2#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let f1 ← wire.Field.with_other_entry f ret1
  let y2 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f1 ] : Array wire.Field
      1#usize))
  ok (alloc.slice.Slice.into_vec y2)

/-- [moulin_majority_full::engine::check::summed]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.summed
  (count : Std.Usize) : Result (alloc.vec.Vec wire.Field) := do
  let i ← 8#usize * count
  let f ← wire.Field.revealed i
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array wire.Field
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [moulin_majority_full::engine::check::coins]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.coins (first : Bool) : Result (alloc.vec.Vec wire.Field) := do
  let v ← wire.Vector.values 8#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array wire.Vector
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let entry ←
    if first
    then do
         let v1 ← wire.Vector.values_q 16#usize
         alloc.vec.Vec.push ret v1
    else ok ret
  let f ← wire.Field.of wire.Route.Listed entry
  let f1 ← wire.Field.impl.from f quorum.Side.Dealers
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f1 ] : Array wire.Field
      1#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [moulin_majority_full::engine::check::run]:
    Source: 'moulin/majority-full/src/engine/check.rs' -/
def _root_.moulin_majority_full.engine.check.run
  (link1 : link.Link) (program1 : program.Program) (points : dealt.Points) :
  Result ((core.result.Result Unit End) × link.Link)
  := do
  let products ← program.Program.closed program1
  let counts ← engine.check.sums products
  let check1 ← engine.check.Check.new products points
  let v ← engine.check.coins true
  let v1 ← engine.check.Check.listed check1 0#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v1 ] : Array (alloc.vec.Vec
      Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (r, link2) ← link.Link.exchange link1 v ret
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← engine.check.first_coins val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (data, check2) ← engine.check.Check.first check1 link2 val1 program1
      let i ← Array.index_usize counts 0#usize
      let v2 ← engine.check.summed i
      let y1 ←
        lift (Std.Array.to_slice (Array.make 1#usize [ data ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret1 := alloc.slice.Slice.into_vec y1
      let (r2, link3) ← link.Link.exchange link2 v2 ret1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let v3 ← engine.check.coins false
        let v4 ← engine.check.Check.listed check2 1#usize
        let y2 ←
          lift (Std.Array.to_slice (Array.make 1#usize [ v4 ] : Array
            (alloc.vec.Vec Std.U8) 1#usize))
        let ret2 := alloc.slice.Slice.into_vec y2
        let (r3, link4) ← link.Link.exchange link3 v3 ret2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let r4 ← engine.check.coin val3
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let v5 ←
              link.received.Received.values
                field.Fp.Insts.Moulin_majority_fullFieldScalar val2 0#usize
            let s := alloc.vec.Vec.deref v5
            let (data1, check3) ← engine.check.Check.second check2 link4 s val4
            let i1 ← Array.index_usize counts 1#usize
            let v6 ← engine.check.summed i1
            let y3 ←
              lift (Std.Array.to_slice (Array.make 1#usize [ data1 ] : Array
                (alloc.vec.Vec Std.U8) 1#usize))
            let ret3 := alloc.slice.Slice.into_vec y3
            let (r5, link5) ← link.Link.exchange link4 v6 ret3
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let v7 ← engine.check.coins false
              let v8 ← engine.check.Check.listed check3 2#usize
              let y4 ←
                lift (Std.Array.to_slice (Array.make 1#usize [ v8 ] : Array
                  (alloc.vec.Vec Std.U8) 1#usize))
              let ret4 := alloc.slice.Slice.into_vec y4
              let (r6, link6) ← link.Link.exchange link5 v7 ret4
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val6 =>
                let r7 ← engine.check.last_coin val6 products
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val7 =>
                  let v9 ←
                    link.received.Received.values
                      field.Fp.Insts.Moulin_majority_fullFieldScalar val5
                      0#usize
                  let s1 := alloc.vec.Vec.deref v9
                  let data2 ← engine.check.Check.last check3 s1 val7
                  let v10 ← engine.check.gate
                  let y5 ←
                    lift (Std.Array.to_slice (Array.make 1#usize [ data2 ] :
                      Array (alloc.vec.Vec Std.U8) 1#usize))
                  let ret5 := alloc.slice.Slice.into_vec y5
                  let (r8, link7) ← link.Link.exchange link6 v10 ret5
                  let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue val8 =>
                    let r9 ← engine.check.test val8
                    ok (r9, link7)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r9 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit (core.convert.FromSame End) residual
                    ok (r9, link7)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r8 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit (core.convert.FromSame End) residual
                  ok (r8, link6)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r7 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame End) residual
                ok (r7, link6)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame End) residual
              ok (r6, link5)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame End) residual
            ok (r5, link4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame End) residual
          ok (r4, link4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame End) residual
        ok (r3, link3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame End) residual
      ok (r2, link2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame End) residual
    ok (r1, link2)

end moulin_majority_full
