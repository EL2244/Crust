-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.Extension
import Rust.MoulinMajority.Funs.Relations
import Rust.MoulinMajority.Funs.Suite
import Rust.MoulinMajority.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::fold::pieces]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.pieces_loop.body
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

/-- [moulin_majority::fold::pieces]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.pieces_loop
  (iter : core.ops.range.Range Std.Usize) (products : Std.Usize)
  (k1 : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, k11) => fold.pieces_loop.body products iter1 k11)
    (iter, k1)

/-- [moulin_majority::fold::pieces]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.pieces (products : Std.Usize) : Result (Array Std.Usize 2#usize) := do
  let k1 ←
    fold.pieces_loop { start := 1#usize, «end» := 17#usize } products 1#usize
  let i ← core.num.Usize.div_ceil products k1
  ok (Array.make 2#usize [ k1, i ])

/-- [moulin_majority::fold::misses]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.misses_loop.body
  (r : extension.Ext moulin_core.field.Fp 8#usize)
  (iter : core.ops.range.Range Std.Usize) (apart : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done apart)
  | some e =>
    let i ← lift (UScalar.hcast .I64 e)
    let f ← moulin_core.field.Fp.from_i64 i
    let e1 ←
      extension.Ext.of 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar f
    let b ←
      core.cmp.PartialEq.ne.trait_default
        (extension.Ext.Insts.CoreCmpPartialEqExt 8#usize
        moulin_core.field.Fp.Insts.CoreCmpPartialEqFp) r e1
    ok (cont (iter1, apart && b))

/-- [moulin_majority::fold::misses]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.misses_loop
  (iter : core.ops.range.Range Std.Usize)
  (r : extension.Ext moulin_core.field.Fp 8#usize) (apart : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, apart1) => fold.misses_loop.body r iter1 apart1)
    (iter, apart)

/-- [moulin_majority::fold::misses]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.misses
  (r : extension.Ext moulin_core.field.Fp 8#usize) (k2 : Std.Usize) :
  Result Bool
  := do
  let i ← k2 + 1#usize
  fold.misses_loop { start := 1#usize, «end» := i } r true

/-- [moulin_majority::fold::less]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.less_loop.body
  (h : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (left : extension.Ext moulin_core.field.Fp 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext
    moulin_core.field.Fp 8#usize)) (extension.Ext moulin_core.field.Fp
    8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some i =>
    let e ← Slice.index_usize h i
    let left1 ←
      extension.Ext.Insts.CoreOpsArithSubExtExt.sub
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar left e
    ok (cont (iter1, left1))

/-- [moulin_majority::fold::less]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.less_loop
  (iter : core.ops.range.Range Std.Usize)
  (h : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (left : extension.Ext moulin_core.field.Fp 8#usize) :
  Result (extension.Ext moulin_core.field.Fp 8#usize)
  := do
  loop
    (fun (iter1, left1) => fold.less_loop.body h iter1 left1)
    (iter, left)

/-- [moulin_majority::fold::less]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.less
  (z : extension.Ext moulin_core.field.Fp 8#usize)
  (h : Slice (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (extension.Ext moulin_core.field.Fp 8#usize)
  := do
  let i := Slice.len h
  fold.less_loop { start := 0#usize, «end» := i } h z

/-- [moulin_majority::fold::inner]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.inner_loop.body
  (a : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (b : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sum : extension.Ext moulin_core.field.Fp 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext
    moulin_core.field.Fp 8#usize)) (extension.Ext moulin_core.field.Fp
    8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let e ← Slice.index_usize a i
    let e1 ← Slice.index_usize b i
    let e2 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e e1
    let sum1 ←
      extension.Ext.Insts.CoreOpsArithAddExtExt.add
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar sum e2
    ok (cont (iter1, sum1))

/-- [moulin_majority::fold::inner]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.inner_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (b : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (sum : extension.Ext moulin_core.field.Fp 8#usize) :
  Result (extension.Ext moulin_core.field.Fp 8#usize)
  := do
  loop
    (fun (iter1, sum1) => fold.inner_loop.body a b iter1 sum1)
    (iter, sum)

/-- [moulin_majority::fold::inner]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.inner
  (a : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (b : Slice (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (extension.Ext moulin_core.field.Fp 8#usize)
  := do
  let sum ←
    extension.Ext.ZERO
      8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
  let i := Slice.len a
  fold.inner_loop { start := 0#usize, «end» := i } a b sum

/-- [moulin_majority::fold::factorials]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.factorials_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (up : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done up)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) up i
    let i1 ← lift (UScalar.hcast .I64 i)
    let i2 ← i1 + 1#i64
    let f1 ← moulin_core.field.Fp.from_i64 i2
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let i3 ← i + 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) up i3
    let up1 := index_mut_back f2
    ok (cont (iter1, up1))

/-- [moulin_majority::fold::factorials]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.factorials_loop0
  (iter : core.ops.range.Range Std.Usize)
  (up : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, up1) => fold.factorials_loop0.body iter1 up1)
    (iter, up)

/-- [moulin_majority::fold::factorials]: loop body 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.factorials_loop1.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (down : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done down)
  | some back =>
    let i ← n - back
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) down i
    let i1 ← n - back
    let i2 ← lift (UScalar.hcast .I64 i1)
    let f1 ← moulin_core.field.Fp.from_i64 i2
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let i3 ← n - back
    let i4 ← i3 - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) down i4
    let down1 := index_mut_back f2
    ok (cont (iter1, down1))

/-- [moulin_majority::fold::factorials]: loop 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.factorials_loop1
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (down : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, down1) => fold.factorials_loop1.body n iter1 down1)
    (iter, down)

/-- [moulin_majority::fold::factorials]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.factorials
  (n : Std.Usize) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fp))
  := do
  let i ← n + 1#usize
  let up ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ONE i
  let up1 ← fold.factorials_loop0 { start := 0#usize, «end» := n } up
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) up1 n
  let f1 ← moulin_core.field.Fp.inv f
  let i1 ← n + 1#usize
  let down ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone f1 i1
  let down1 ← fold.factorials_loop1 { start := 0#usize, «end» := n } n down
  ok (up1, down1)

/-- [moulin_majority::fold::integers_as_points]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.integers_as_points_loop.body
  (n : Std.Usize) (down : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec (Array moulin_core.field.Fp 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    moulin_core.field.Fp 2#usize))) (alloc.vec.Vec (Array moulin_core.field.Fp
    2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some a =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) down a
    let i ← n - a
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) down i
    let both ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let i1 ← lift (UScalar.hcast .I64 a)
    let f2 ← moulin_core.field.Fp.from_i64 i1
    let i2 ← n - a
    let i3 ← i2 % 2#usize
    if i3 = 1#usize
    then
      let both1 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg both
      let points1 ←
        alloc.vec.Vec.push points (Array.make 2#usize [ f2, both1 ] : Array
          moulin_core.field.Fp 2#usize)
      ok (cont (iter1, points1))
    else
      let points1 ←
        alloc.vec.Vec.push points (Array.make 2#usize [ f2, both ] : Array
          moulin_core.field.Fp 2#usize)
      ok (cont (iter1, points1))

/-- [moulin_majority::fold::integers_as_points]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.integers_as_points_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (down : alloc.vec.Vec moulin_core.field.Fp)
  (points : alloc.vec.Vec (Array moulin_core.field.Fp 2#usize)) :
  Result (alloc.vec.Vec (Array moulin_core.field.Fp 2#usize))
  := do
  loop
    (fun (iter1, points1) => fold.integers_as_points_loop.body n down iter1
      points1)
    (iter, points)

/-- [moulin_majority::fold::integers_as_points]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.integers_as_points
  (n : Std.Usize) :
  Result (alloc.vec.Vec (Array moulin_core.field.Fp 2#usize))
  := do
  let p ← fold.factorials n
  let i ← n + 1#usize
  let points :=
    alloc.vec.Vec.with_capacity (Array moulin_core.field.Fp 2#usize) i
  let (_, down) := p
  let i1 ← n + 1#usize
  fold.integers_as_points_loop { start := 0#usize, «end» := i1 } n down points

/-- [moulin_majority::fold::weights_at]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.weights_at_loop0.body
  (r : extension.Ext moulin_core.field.Fp 8#usize)
  (points : Slice (Array moulin_core.field.Fp 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (product : extension.Ext moulin_core.field.Fp 8#usize)
  (weights : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext
    moulin_core.field.Fp 8#usize) × (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize))) (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))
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
      extension.Ext.of 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar f
    let e1 ←
      extension.Ext.Insts.CoreOpsArithSubExtExt.sub
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar r e
    let product1 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar product e1
    ok (cont (iter1, product1, weights1))

/-- [moulin_majority::fold::weights_at]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.weights_at_loop0
  (iter : core.ops.range.Range Std.Usize)
  (r : extension.Ext moulin_core.field.Fp 8#usize)
  (points : Slice (Array moulin_core.field.Fp 2#usize))
  (product : extension.Ext moulin_core.field.Fp 8#usize)
  (weights : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  := do
  loop
    (fun (iter1, product1, weights1) => fold.weights_at_loop0.body r points
      iter1 product1 weights1)
    (iter, product, weights)

/-- [moulin_majority::fold::weights_at]: loop body 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.weights_at_loop1.body
  (r : extension.Ext moulin_core.field.Fp 8#usize)
  (points : Slice (Array moulin_core.field.Fp 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (product : extension.Ext moulin_core.field.Fp 8#usize)
  (weights : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext
    moulin_core.field.Fp 8#usize) × (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize))) (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))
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
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        moulin_core.field.Fp 8#usize)) weights i2
    let e1 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e product
    let a ← Slice.index_usize points i2
    let f ← Array.index_usize a 1#usize
    let e2 ←
      extension.Ext.scale moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e1
        f
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (extension.Ext moulin_core.field.Fp 8#usize)) weights i2
    let a1 ← Slice.index_usize points i2
    let f1 ← Array.index_usize a1 0#usize
    let e3 ←
      extension.Ext.of 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar f1
    let e4 ←
      extension.Ext.Insts.CoreOpsArithSubExtExt.sub
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar r e3
    let product1 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar product e4
    let weights1 := index_mut_back e2
    ok (cont (iter1, product1, weights1))

/-- [moulin_majority::fold::weights_at]: loop 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.weights_at_loop1
  (iter : core.ops.range.Range Std.Usize)
  (r : extension.Ext moulin_core.field.Fp 8#usize)
  (points : Slice (Array moulin_core.field.Fp 2#usize))
  (product : extension.Ext moulin_core.field.Fp 8#usize)
  (weights : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  := do
  loop
    (fun (iter1, product1, weights1) => fold.weights_at_loop1.body r points
      iter1 product1 weights1)
    (iter, product, weights)

/-- [moulin_majority::fold::weights_at]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.weights_at
  (r : extension.Ext moulin_core.field.Fp 8#usize)
  (points : Slice (Array moulin_core.field.Fp 2#usize)) :
  Result (alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  := do
  let i := Slice.len points
  let weights :=
    alloc.vec.Vec.with_capacity (extension.Ext moulin_core.field.Fp 8#usize) i
  let product ←
    extension.Ext.ONE 8#usize moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
  let i1 := Slice.len points
  let weights1 ←
    fold.weights_at_loop0 { start := 0#usize, «end» := i1 } r points product
      weights
  let product1 ←
    extension.Ext.ONE 8#usize moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
  let i2 := Slice.len points
  fold.weights_at_loop1 { start := 0#usize, «end» := i2 } r points product1
    weights1

/-- [moulin_majority::fold::second_value]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.second_value
  (r : extension.Ext moulin_core.field.Fp 8#usize)
  (z : extension.Ext moulin_core.field.Fp 8#usize)
  (h : Slice (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (extension.Ext moulin_core.field.Fp 8#usize)
  := do
  let i := Slice.len h
  let v ← fold.integers_as_points i
  let s := alloc.vec.Vec.deref v
  let weights ← fold.weights_at r s
  let e ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
      moulin_core.field.Fp 8#usize)) weights 0#usize
  let e1 ← Slice.index_usize h 0#usize
  let e2 ←
    extension.Ext.Insts.CoreOpsArithMulExtExt.mul
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e e1
  let e3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
      moulin_core.field.Fp 8#usize)) weights 1#usize
  let i1 := Slice.len h
  let i2 ← i1 / 2#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      (extension.Ext moulin_core.field.Fp 8#usize)) h
      { start := 1#usize, «end» := i2 }
  let e4 ← fold.less z s1
  let e5 ←
    extension.Ext.Insts.CoreOpsArithMulExtExt.mul
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e3 e4
  let e6 ←
    extension.Ext.Insts.CoreOpsArithAddExtExt.add
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e2 e5
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      (extension.Ext moulin_core.field.Fp 8#usize)) weights
      { start := 2#usize }
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (extension.Ext
      moulin_core.field.Fp 8#usize)) h { start := 1#usize }
  let e7 ← fold.inner s2 s3
  extension.Ext.Insts.CoreOpsArithAddExtExt.add
    moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e6 e7

/-- [moulin_majority::fold::second_fold]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.second_fold
  (r : extension.Ext moulin_core.field.Fp 8#usize)
  (x : Slice (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (extension.Ext moulin_core.field.Fp 8#usize)
  := do
  let i := Slice.len x
  let i1 ← i - 1#usize
  let v ← fold.integers_as_points i1
  let s := alloc.vec.Vec.deref v
  let v1 ← fold.weights_at r s
  let s1 := alloc.vec.Vec.deref v1
  fold.inner s1 x

/-- [moulin_majority::fold::add_scaled]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.add_scaled_loop.body
  (y : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice Std.U128) (x : extension.Ext moulin_core.field.Fp 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128) ×
    (extension.Ext moulin_core.field.Fp 8#usize)) (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some c =>
    let i ← Slice.index_usize sums c
    let f ← Array.index_usize x c
    let i1 ← moulin_core.field.Fp.times f y
    let i2 ← lift (core.num.U128.wrapping_add i i1)
    let s ← Slice.update sums c i2
    ok (cont (iter1, s, x))

/-- [moulin_majority::fold::add_scaled]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U128)
  (x : extension.Ext moulin_core.field.Fp 8#usize) (y : moulin_core.field.Fp) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, sums1, x1) => fold.add_scaled_loop.body y iter1 sums1 x1)
    (iter, sums, x)

/-- [moulin_majority::fold::add_scaled]:
    Source: 'moulin/majority/src/fold.rs' -/
@[reducible]
def _root_.moulin_majority.fold.add_scaled
  (sums : Slice Std.U128) (x : extension.Ext moulin_core.field.Fp 8#usize)
  (y : moulin_core.field.Fp) :
  Result (Slice Std.U128)
  := do
  fold.add_scaled_loop { start := 0#usize, «end» := suite.D } sums x y

/-- [moulin_majority::fold::reduced]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.reduced_loop.body
  (sums : Slice Std.U128) (iter : core.ops.range.Range Std.Usize)
  (values : Array moulin_core.field.Fp 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    moulin_core.field.Fp 8#usize)) (Array moulin_core.field.Fp 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some c =>
    let i ← Slice.index_usize sums c
    let f ← moulin_core.field.Fp.reduce_sum i
    let a ← Array.update values c f
    ok (cont (iter1, a))

/-- [moulin_majority::fold::reduced]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.reduced_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U128)
  (values : Array moulin_core.field.Fp 8#usize) :
  Result (Array moulin_core.field.Fp 8#usize)
  := do
  loop
    (fun (iter1, values1) => fold.reduced_loop.body sums iter1 values1)
    (iter, values)

/-- [moulin_majority::fold::reduced]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.reduced
  (sums : Slice Std.U128) :
  Result (extension.Ext moulin_core.field.Fp 8#usize)
  := do
  let values := Array.repeat 8#usize moulin_core.field.Fp.ZERO
  let values1 ←
    fold.reduced_loop { start := 0#usize, «end» := suite.D } sums values
  ok values1

/-- [moulin_majority::fold::scaled_sum]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.scaled_sum_loop.body
  (x : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (y : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (sums : Array Std.U128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    8#usize)) (Array Std.U128 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut sums)
    let e ← Slice.index_usize x i
    let f ← Slice.index_usize y i
    let s1 ← fold.add_scaled s e f
    let sums1 := to_slice_mut_back s1
    ok (cont (iter1, sums1))

/-- [moulin_majority::fold::scaled_sum]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.scaled_sum_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (y : Slice moulin_core.field.Fp) (sums : Array Std.U128 8#usize) :
  Result (Array Std.U128 8#usize)
  := do
  loop
    (fun (iter1, sums1) => fold.scaled_sum_loop.body x y iter1 sums1)
    (iter, sums)

/-- [moulin_majority::fold::scaled_sum]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.scaled_sum
  (x : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (y : Slice moulin_core.field.Fp) :
  Result (extension.Ext moulin_core.field.Fp 8#usize)
  := do
  let sums := Array.repeat 8#usize 0#u128
  let i := Slice.len x
  let sums1 ← fold.scaled_sum_loop { start := 0#usize, «end» := i } x y sums
  let s ← lift (Array.to_slice sums1)
  fold.reduced s

/-- [moulin_majority::fold::second_products]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.second_products_loop0.body
  (k2 : Std.Usize) (up : alloc.vec.Vec moulin_core.field.Fp)
  (down : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (inverses : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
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
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) up i2
    let i3 ← 2#usize * k2
    let i4 ← i3 - back
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) down i4
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let inverses1 ← alloc.vec.Vec.push inverses f2
    ok (cont (iter1, inverses1))

/-- [moulin_majority::fold::second_products]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.second_products_loop0
  (iter : core.ops.range.Range Std.Usize) (k2 : Std.Usize)
  (up : alloc.vec.Vec moulin_core.field.Fp)
  (down : alloc.vec.Vec moulin_core.field.Fp)
  (inverses : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, inverses1) => fold.second_products_loop0.body k2 up down iter1
      inverses1)
    (iter, inverses)

/-- [moulin_majority::fold::second_products]: loop body 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.second_products_loop1.body
  (x : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (y : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (points : alloc.vec.Vec (Array moulin_core.field.Fp 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (xs : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (ys : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (h : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize))) × (moulin_core.secret.Secret (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize))) × (moulin_core.secret.Secret
    (alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))))
    ((moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize))) × (moulin_core.secret.Secret (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize))) × (moulin_core.secret.Secret
    (alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, ys, h))
  | some j =>
    let e ← Slice.index_usize x j
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        moulin_core.field.Fp 2#usize)) points j
    let f ← Array.index_usize a 1#usize
    let e1 ←
      extension.Ext.scale moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e f
    let xs1 ←
      moulin_core.secret.SecretVec.push
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) xs e1
    let e2 ← Slice.index_usize y j
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        moulin_core.field.Fp 2#usize)) points j
    let f1 ← Array.index_usize a1 1#usize
    let e3 ←
      extension.Ext.scale moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e2
        f1
    let ys1 ←
      moulin_core.secret.SecretVec.push
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) ys e3
    if j != 1#usize
    then
      let e4 ← Slice.index_usize x j
      let e5 ← Slice.index_usize y j
      let e6 ←
        extension.Ext.Insts.CoreOpsArithMulExtExt.mul
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e4 e5
      let h1 ←
        moulin_core.secret.SecretVec.push
          (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) h e6
      ok (cont (iter1, xs1, ys1, h1))
    else ok (cont (iter1, xs1, ys1, h))

/-- [moulin_majority::fold::second_products]: loop 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.second_products_loop1
  (iter : core.ops.range.Range Std.Usize)
  (x : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (y : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (points : alloc.vec.Vec (Array moulin_core.field.Fp 2#usize))
  (xs : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (ys : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (h : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize))) × (moulin_core.secret.Secret (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize))) × (moulin_core.secret.Secret
    (alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))))
  := do
  loop
    (fun (iter1, xs1, ys1, h1) => fold.second_products_loop1.body x y points
      iter1 xs1 ys1 h1)
    (iter, xs, ys, h)

/-- [moulin_majority::fold::second_products]: loop body 2:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.second_products_loop2.body
  (k2 : Std.Usize) (up : alloc.vec.Vec moulin_core.field.Fp)
  (down : alloc.vec.Vec moulin_core.field.Fp)
  (inverses : alloc.vec.Vec moulin_core.field.Fp)
  (xs : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (ys : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) (iter : core.ops.range.Range Std.Usize)
  (h : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))) (moulin_core.secret.Secret (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h)
  | some e =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) up e
    let i ← e - k2
    let i1 ← i - 1#usize
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) down i1
    let whole ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let i2 ← 2#usize * k2
    let i3 ← i2 - e
    let i4 ← 3#usize * k2
    let i5 ← i4 + 1#usize
    let i6 ← i5 - e
    let inverses1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) inverses { start := i3, «end» := i6 }
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) xs
    let s := alloc.vec.Vec.deref v
    let e1 ← fold.scaled_sum s inverses1
    let e2 ←
      extension.Ext.scale moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e1
        whole
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) ys
    let s1 := alloc.vec.Vec.deref v1
    let e3 ← fold.scaled_sum s1 inverses1
    let e4 ←
      extension.Ext.scale moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e3
        whole
    let e5 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e2 e4
    let h1 ←
      moulin_core.secret.SecretVec.push
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) h e5
    ok (cont (iter1, h1))

/-- [moulin_majority::fold::second_products]: loop 2:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.second_products_loop2
  (iter : core.ops.range.Range Std.Usize) (k2 : Std.Usize)
  (up : alloc.vec.Vec moulin_core.field.Fp)
  (down : alloc.vec.Vec moulin_core.field.Fp)
  (inverses : alloc.vec.Vec moulin_core.field.Fp)
  (xs : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (ys : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (h : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))
  := do
  loop
    (fun (iter1, h1) => fold.second_products_loop2.body k2 up down inverses xs
      ys iter1 h1)
    (iter, h)

/-- [moulin_majority::fold::second_products]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.second_products
  (x : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (y : Slice (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))
  := do
  let i := Slice.len x
  let k2 ← i - 1#usize
  let i1 := Slice.len x
  let i2 ← i1 - 1#usize
  let points ← fold.integers_as_points i2
  let i3 ← 2#usize * k2
  let p ← fold.factorials i3
  let i4 ← 2#usize * k2
  let inverses := alloc.vec.Vec.with_capacity moulin_core.field.Fp i4
  let (up, down) := p
  let i5 ← 2#usize * k2
  let inverses1 ←
    fold.second_products_loop0 { start := 0#usize, «end» := i5 } k2 up down
      inverses
  let xs ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) (alloc.vec.Vec.new
      (extension.Ext moulin_core.field.Fp 8#usize))
  let ys ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) (alloc.vec.Vec.new
      (extension.Ext moulin_core.field.Fp 8#usize))
  let h ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) (alloc.vec.Vec.new
      (extension.Ext moulin_core.field.Fp 8#usize))
  let i6 ← k2 + 1#usize
  let (xs1, ys1, h1) ←
    fold.second_products_loop1 { start := 0#usize, «end» := i6 } x y points xs
      ys h
  let i7 ← k2 + 1#usize
  let i8 ← 2#usize * k2
  let i9 ← i8 + 1#usize
  fold.second_products_loop2 { start := i7, «end» := i9 } k2 up down inverses1
    xs1 ys1 h1

/-- [moulin_majority::fold::roots]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.roots_loop.body
  (w : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (power : moulin_core.field.Fp) (roots : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.Fp
    × (alloc.vec.Vec moulin_core.field.Fp)) (alloc.vec.Vec
    moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done roots)
  | some _ =>
    let roots1 ← alloc.vec.Vec.push roots power
    let power1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul power w
    ok (cont (iter1, power1, roots1))

/-- [moulin_majority::fold::roots]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.roots_loop
  (iter : core.ops.range.Range Std.Usize) (w : moulin_core.field.Fp)
  (power : moulin_core.field.Fp) (roots : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, power1, roots1) => fold.roots_loop.body w iter1 power1 roots1)
    (iter, power, roots)

/-- [moulin_majority::fold::roots]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.roots
  (k1 : Std.Usize) : Result (alloc.vec.Vec moulin_core.field.Fp) := do
  let f ← moulin_core.field.Fp.from_i64 7#i64
  let i ← moulin_core.field.P
  let i1 ← i - 1#u64
  let i2 ← lift (UScalar.cast .U64 k1)
  let i3 ← 2#u64 * i2
  let i4 ← i1 / i3
  let w ← moulin_core.field.Fp.pow f i4
  let i5 ← 2#usize * k1
  fold.roots_loop { start := 0#usize, «end» := i5 } w moulin_core.field.Fp.ONE
    (alloc.vec.Vec.new moulin_core.field.Fp)

/-- [moulin_majority::fold::roots_as_points]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.roots_as_points_loop0.body
  (roots : alloc.vec.Vec moulin_core.field.Fp) (once : moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (pieces : alloc.vec.Vec (Array moulin_core.field.Fp 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    moulin_core.field.Fp 2#usize))) (alloc.vec.Vec (Array moulin_core.field.Fp
    2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pieces)
  | some j =>
    let i ← 2#usize * j
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) roots i
    let i1 ← 2#usize * j
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) roots i1
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 once
    let pieces1 ←
      alloc.vec.Vec.push pieces (Array.make 2#usize [ f, f2 ] : Array
        moulin_core.field.Fp 2#usize)
    ok (cont (iter1, pieces1))

/-- [moulin_majority::fold::roots_as_points]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.roots_as_points_loop0
  (iter : core.ops.range.Range Std.Usize)
  (roots : alloc.vec.Vec moulin_core.field.Fp) (once : moulin_core.field.Fp)
  (pieces : alloc.vec.Vec (Array moulin_core.field.Fp 2#usize)) :
  Result (alloc.vec.Vec (Array moulin_core.field.Fp 2#usize))
  := do
  loop
    (fun (iter1, pieces1) => fold.roots_as_points_loop0.body roots once iter1
      pieces1)
    (iter, pieces)

/-- [moulin_majority::fold::roots_as_points]: loop body 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.roots_as_points_loop1.body
  (k1 : Std.Usize) (roots : alloc.vec.Vec moulin_core.field.Fp)
  (twice : moulin_core.field.Fp) (last : moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array moulin_core.field.Fp 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    moulin_core.field.Fp 2#usize))) (alloc.vec.Vec (Array moulin_core.field.Fp
    2#usize)))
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
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) roots i
      else
        do
        let i ← j - k1
        let i1 ← 2#usize * i
        let i2 ← i1 + 1#usize
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) roots i2
    let f ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub a last
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul a f
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 twice
    let all1 ←
      alloc.vec.Vec.push all (Array.make 2#usize [ a, f2 ] : Array
        moulin_core.field.Fp 2#usize)
    ok (cont (iter1, all1))

/-- [moulin_majority::fold::roots_as_points]: loop 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.roots_as_points_loop1
  (iter : core.ops.range.Range Std.Usize) (k1 : Std.Usize)
  (roots : alloc.vec.Vec moulin_core.field.Fp) (twice : moulin_core.field.Fp)
  (all : alloc.vec.Vec (Array moulin_core.field.Fp 2#usize))
  (last : moulin_core.field.Fp) :
  Result (alloc.vec.Vec (Array moulin_core.field.Fp 2#usize))
  := do
  loop
    (fun (iter1, all1) => fold.roots_as_points_loop1.body k1 roots twice last
      iter1 all1)
    (iter, all)

/-- [moulin_majority::fold::roots_as_points]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.roots_as_points
  (k1 : Std.Usize) :
  Result ((alloc.vec.Vec (Array moulin_core.field.Fp 2#usize)) × (alloc.vec.Vec
    (Array moulin_core.field.Fp 2#usize)))
  := do
  let roots ← fold.roots k1
  let i ← lift (UScalar.hcast .I64 k1)
  let f ← moulin_core.field.Fp.from_i64 i
  let once ← moulin_core.field.Fp.inv f
  let i1 ← lift (UScalar.hcast .I64 k1)
  let i2 ← 2#i64 * i1
  let f1 ← moulin_core.field.Fp.from_i64 i2
  let twice ← moulin_core.field.Fp.inv f1
  let i3 ← 2#usize * k1
  let i4 ← i3 - 1#usize
  let last ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) roots i4
  let pieces ←
    fold.roots_as_points_loop0 { start := 0#usize, «end» := k1 } roots once
      (alloc.vec.Vec.new (Array moulin_core.field.Fp 2#usize))
  let i5 ← 2#usize * k1
  let i6 ← i5 - 1#usize
  let all ←
    fold.roots_as_points_loop1 { start := 0#usize, «end» := i6 } k1 roots twice
      (alloc.vec.Vec.new (Array moulin_core.field.Fp 2#usize)) last
  ok (pieces, all)

/-- [moulin_majority::fold::first_value]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.first_value
  (k1 : Std.Usize) (r : extension.Ext moulin_core.field.Fp 8#usize)
  (z : extension.Ext moulin_core.field.Fp 8#usize)
  (h : Slice (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (extension.Ext moulin_core.field.Fp 8#usize)
  := do
  let (_, v) ← fold.roots_as_points k1
  let s := alloc.vec.Vec.deref v
  let weights ← fold.weights_at r s
  let e ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
      moulin_core.field.Fp 8#usize)) weights 0#usize
  let i ← k1 - 1#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (extension.Ext moulin_core.field.Fp 8#usize)) h { «end» := i }
  let e1 ← fold.less z s1
  let e2 ←
    extension.Ext.Insts.CoreOpsArithMulExtExt.mul
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e e1
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      (extension.Ext moulin_core.field.Fp 8#usize)) weights
      { start := 1#usize }
  let e3 ← fold.inner s2 h
  extension.Ext.Insts.CoreOpsArithAddExtExt.add
    moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e2 e3

/-- [moulin_majority::fold::first_weights]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.first_weights
  (k1 : Std.Usize) (r : extension.Ext moulin_core.field.Fp 8#usize) :
  Result (alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  := do
  let (v, _) ← fold.roots_as_points k1
  let s := alloc.vec.Vec.deref v
  fold.weights_at r s

/-- [moulin_majority::fold::first_fold]: loop body 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.first_fold_loop0_loop0.body
  (claim : relations.Claim)
  (weights : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  (step : Array (Array moulin_core.field.Fp 8#usize) 8#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U128))
  (readers : alloc.vec.Vec relations.Reader) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U128)) × (alloc.vec.Vec
    relations.Reader)) ((moulin_core.secret.Secret (alloc.vec.Vec Std.U128)) ×
    (alloc.vec.Vec relations.Reader)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, readers))
  | some i =>
    let (r, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        relations.Reader) readers j
    let ((weight, x, y), r1) ← relations.Claim.read claim r step
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U128.Insts.ZeroizeDefaultIsZeroes) sums
    let i1 ← 2#usize * suite.D
    let i2 ← i1 * i
    let (s, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U128) v { start := i2 }
    let s1 ← fold.add_scaled s weight x
    let v1 := index_mut_back1 s1
    let sums1 := deref_mut_back v1
    let (v2, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U128.Insts.ZeroizeDefaultIsZeroes) sums1
    let i3 ← 2#usize * suite.D
    let i4 ← i3 * i
    let i5 ← i4 + suite.D
    let (s2, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U128) v2 { start := i5 }
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        moulin_core.field.Fp 8#usize)) weights j
    let s3 ← fold.add_scaled s2 e y
    let v3 := index_mut_back2 s3
    let sums2 := deref_mut_back1 v3
    let readers1 := index_mut_back r1
    ok (cont (iter1, sums2, readers1))

/-- [moulin_majority::fold::first_fold]: loop 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.first_fold_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (claim : relations.Claim)
  (weights : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  (step : Array (Array moulin_core.field.Fp 8#usize) 8#usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U128))
  (readers : alloc.vec.Vec relations.Reader) (j : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.U128)) × (alloc.vec.Vec
    relations.Reader))
  := do
  loop
    (fun (iter1, sums1, readers1) => fold.first_fold_loop0_loop0.body claim
      weights step j iter1 sums1 readers1)
    (iter, sums, readers)

/-- [moulin_majority::fold::first_fold]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.first_fold_loop0.body
  (claim : relations.Claim) (k2 : Std.Usize)
  (weights : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  (step : Array (Array moulin_core.field.Fp 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U128))
  (readers : alloc.vec.Vec relations.Reader) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U128)) × (alloc.vec.Vec
    relations.Reader)) (moulin_core.secret.Secret (alloc.vec.Vec Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let (sums1, readers1) ←
      fold.first_fold_loop0_loop0 { start := 0#usize, «end» := k2 } claim
        weights step sums readers j
    ok (cont (iter1, sums1, readers1))

/-- [moulin_majority::fold::first_fold]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.first_fold_loop0
  (iter : core.ops.range.Range Std.Usize) (claim : relations.Claim)
  (k2 : Std.Usize)
  (weights : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  (step : Array (Array moulin_core.field.Fp 8#usize) 8#usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U128))
  (readers : alloc.vec.Vec relations.Reader) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U128))
  := do
  loop
    (fun (iter1, sums1, readers1) => fold.first_fold_loop0.body claim k2
      weights step iter1 sums1 readers1)
    (iter, sums, readers)

/-- [moulin_majority::fold::first_fold]: loop body 2:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.first_fold_loop1.body
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U128))
  (iter : core.ops.range.Range Std.Usize)
  (xs : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (ys : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize))) × (moulin_core.secret.Secret (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize)))) ((moulin_core.secret.Secret
    (alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))) ×
    (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, ys))
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U128.Insts.ZeroizeDefaultIsZeroes) sums
    let i1 ← 2#usize * suite.D
    let i2 ← i1 * i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U128) v { start := i2 }
    let e ← fold.reduced s
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U128.Insts.ZeroizeDefaultIsZeroes) sums
    let i3 ← 2#usize * suite.D
    let i4 ← i3 * i
    let i5 ← i4 + suite.D
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U128) v1 { start := i5 }
    let e1 ← fold.reduced s1
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) xs
    let i6 ← i + 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (extension.Ext moulin_core.field.Fp 8#usize)) v2 i6
    let (v3, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) ys
    let i7 ← i + 1#usize
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (extension.Ext moulin_core.field.Fp 8#usize)) v3 i7
    let v4 := index_mut_back1 e1
    let ys1 := deref_mut_back1 v4
    let v5 := index_mut_back e
    let xs1 := deref_mut_back v5
    ok (cont (iter1, xs1, ys1))

/-- [moulin_majority::fold::first_fold]: loop 2:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.first_fold_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U128))
  (xs : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (ys : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize))) × (moulin_core.secret.Secret (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize))))
  := do
  loop
    (fun (iter1, xs1, ys1) => fold.first_fold_loop1.body sums iter1 xs1 ys1)
    (iter, xs, ys)

/-- [moulin_majority::fold::first_fold]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.first_fold
  (a : Array Std.Usize 2#usize)
  (r : extension.Ext moulin_core.field.Fp 8#usize) (claim : relations.Claim)
  (pair : Array (extension.Ext moulin_core.field.Fp 8#usize) 2#usize) :
  Result (Array (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize))) 2#usize)
  := do
  let k1 ← Array.index_usize a 0#usize
  let k2 ← Array.index_usize a 1#usize
  let weights ← fold.first_weights k1 r
  let step ← relations.Claim.step claim
  let i ← 2#usize * suite.D
  let i1 ← i * k2
  let v ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i1
  let sums ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U128.Insts.ZeroizeDefaultIsZeroes) v
  let s := alloc.vec.Vec.deref weights
  let readers ← relations.Claim.readers claim 0#usize k2 s
  let i2 ← relations.Claim.entries claim
  let i3 ← core.num.Usize.div_ceil i2 k2
  let sums1 ←
    fold.first_fold_loop0 { start := 0#usize, «end» := i3 } claim k2 weights
      step sums readers
  let e ← Array.index_usize pair 0#usize
  let i4 ← k2 + 1#usize
  let v1 ←
    alloc.vec.from_elem (extension.Ext.Insts.CoreCloneClone 8#usize
      moulin_core.field.Fp.Insts.CoreCloneClone) e i4
  let xs ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) v1
  let e1 ← Array.index_usize pair 1#usize
  let i5 ← k2 + 1#usize
  let v2 ←
    alloc.vec.from_elem (extension.Ext.Insts.CoreCloneClone 8#usize
      moulin_core.field.Fp.Insts.CoreCloneClone) e1 i5
  let ys ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) v2
  let (xs1, ys1) ←
    fold.first_fold_loop1 { start := 0#usize, «end» := k2 } sums1 xs ys
  ok (Array.make 2#usize [ xs1, ys1 ])

/-- [moulin_majority::fold::COLUMNS]
    Source: 'moulin/majority/src/fold.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.fold.COLUMNS : Std.Usize := 8#usize

/-- [moulin_majority::fold::ROW]
    Source: 'moulin/majority/src/fold.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.fold.ROW : Result Std.Usize := do
  let i ← suite.D + 1#usize
  i * fold.COLUMNS

/-- [moulin_majority::fold::add_rows]: loop body 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.add_rows_loop0_loop0.body
  (row : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some n =>
    let i ← n % suite.D
    let i1 ← Slice.index_usize sums i
    let i2 ← Slice.index_usize row n
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← suite.D * fold.COLUMNS
    let i5 ← n / suite.D
    let i6 ← i4 + i5
    let i7 ← Slice.index_usize row i6
    let i8 ← lift (UScalar.cast .U128 i7)
    let i9 ← i3 * i8
    let i10 ← lift (core.num.U128.wrapping_add i1 i9)
    let i11 ← n % suite.D
    let s ← Slice.update sums i11 i10
    ok (cont (iter1, s))

/-- [moulin_majority::fold::add_rows]: loop 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.add_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U128)
  (row : Slice Std.U64) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, sums1) => fold.add_rows_loop0_loop0.body row iter1 sums1)
    (iter, sums)

/-- [moulin_majority::fold::add_rows]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.add_rows_loop0.body
  (rows : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let i ← suite.D * j
    let i1 ← j + 1#usize
    let i2 ← suite.D * i1
    let (sums1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U128) sums
        { start := i, «end» := i2 }
    let i3 ← fold.ROW
    let i4 ← i3 * j
    let i5 ← j + 1#usize
    let i6 ← fold.ROW
    let i7 ← i6 * i5
    let row ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) rows { start := i4, «end» := i7 }
    let i8 ← suite.D * fold.COLUMNS
    let sums2 ←
      fold.add_rows_loop0_loop0 { start := 0#usize, «end» := i8 } sums1 row
    let sums3 := index_mut_back sums2
    ok (cont (iter1, sums3))

/-- [moulin_majority::fold::add_rows]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.add_rows_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U128)
  (rows : Slice Std.U64) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, sums1) => fold.add_rows_loop0.body rows iter1 sums1)
    (iter, sums)

/-- [moulin_majority::fold::add_rows]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.add_rows
  (sums : Slice Std.U128) (rows : Slice Std.U64) :
  Result (Slice Std.U128)
  := do
  let i := Slice.len rows
  let i1 ← fold.ROW
  let i2 ← i / i1
  fold.add_rows_loop0 { start := 0#usize, «end» := i2 } sums rows

/-- [moulin_majority::fold::gather]: loop body 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.gather_loop0_loop0.body
  (i : Std.Usize) (x : moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U64)
  (weight : extension.Ext moulin_core.field.Fp 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (extension.Ext moulin_core.field.Fp 8#usize)) (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some c =>
    let f ← Array.index_usize weight c
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f x
    let i1 ← moulin_core.field.Fp.value f1
    let i2 ← suite.D * i
    let i3 ← i2 + c
    let s ← Slice.update row i3 i1
    ok (cont (iter1, s, weight))

/-- [moulin_majority::fold::gather]: loop 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.gather_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U64) (i : Std.Usize)
  (weight : extension.Ext moulin_core.field.Fp 8#usize)
  (x : moulin_core.field.Fp) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, row1, weight1) => fold.gather_loop0_loop0.body i x iter1 row1
      weight1)
    (iter, row, weight)

/-- [moulin_majority::fold::gather]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.gather_loop0.body
  (claim : relations.Claim)
  (step : Array (Array moulin_core.field.Fp 8#usize) 8#usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (row : Slice Std.U64) («at» : relations.Reader) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    relations.Reader) ((Slice Std.U64) × relations.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (row, «at»))
  | some i =>
    let (at1, (weight, x, y)) ←
      if i < count
      then do
           let (t, at2) ← relations.Claim.read claim «at» step
           ok (at2, t)
      else
        do
        let e ←
          extension.Ext.ZERO
            8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        ok («at», (e, moulin_core.field.Fp.ZERO, moulin_core.field.Fp.ZERO))
    let row1 ←
      fold.gather_loop0_loop0 { start := 0#usize, «end» := suite.D } row i
        weight x
    let i1 ← moulin_core.field.Fp.value y
    let i2 ← suite.D * fold.COLUMNS
    let i3 ← i2 + i
    let s ← Slice.update row1 i3 i1
    ok (cont (iter1, s, at1))

/-- [moulin_majority::fold::gather]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.gather_loop0
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U64)
  (claim : relations.Claim) («at» : relations.Reader)
  (step : Array (Array moulin_core.field.Fp 8#usize) 8#usize)
  (count : Std.Usize) :
  Result ((Slice Std.U64) × relations.Reader)
  := do
  loop
    (fun (iter1, row1, at1) => fold.gather_loop0.body claim step count iter1
      row1 at1)
    (iter, row, «at»)

/-- [moulin_majority::fold::gather]:
    Source: 'moulin/majority/src/fold.rs' -/
@[reducible]
def _root_.moulin_majority.fold.gather
  (row : Slice Std.U64) (claim : relations.Claim) («at» : relations.Reader)
  (step : Array (Array moulin_core.field.Fp 8#usize) 8#usize)
  (count : Std.Usize) :
  Result ((Slice Std.U64) × relations.Reader)
  := do
  fold.gather_loop0 { start := 0#usize, «end» := fold.COLUMNS } row claim «at»
    step count

/-- [moulin_majority::fold::factor]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.factor
  (w : moulin_core.field.Fp) : Result (Array Std.U64 2#usize) := do
  let i ← moulin_core.field.Fp.value w
  let i1 ← moulin_core.field.Fp.value w
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← i2 <<< 64#i32
  let i4 ← moulin_core.field.P
  let i5 ← lift (UScalar.cast .U128 i4)
  let i6 ← i3 / i5
  let i7 ← lift (UScalar.cast .U64 i6)
  ok (Array.make 2#usize [ i, i7 ])

/-- [moulin_majority::fold::table]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.table_loop.body
  (k1 : Std.Usize) (roots : alloc.vec.Vec moulin_core.field.Fp)
  (once : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (table : alloc.vec.Vec (Array Std.U64 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 2#usize))) (alloc.vec.Vec (Array Std.U64 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some i =>
    let i1 ← 2#usize * k1
    if i < i1
    then
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) roots i
      let a ← fold.factor f
      let table1 ← alloc.vec.Vec.push table a
      ok (cont (iter1, table1))
    else
      let i2 ← 2#usize * k1
      let i3 ← i - i2
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) roots i3
      let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f once
      let a ← fold.factor f1
      let table1 ← alloc.vec.Vec.push table a
      ok (cont (iter1, table1))

/-- [moulin_majority::fold::table]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.table_loop
  (iter : core.ops.range.Range Std.Usize) (k1 : Std.Usize)
  (roots : alloc.vec.Vec moulin_core.field.Fp) (once : moulin_core.field.Fp)
  (table : alloc.vec.Vec (Array Std.U64 2#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 2#usize))
  := do
  loop
    (fun (iter1, table1) => fold.table_loop.body k1 roots once iter1 table1)
    (iter, table)

/-- [moulin_majority::fold::table]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.table
  (k1 : Std.Usize) : Result (alloc.vec.Vec (Array Std.U64 2#usize)) := do
  let roots ← fold.roots k1
  let i ← lift (UScalar.hcast .I64 k1)
  let f ← moulin_core.field.Fp.from_i64 i
  let once ← moulin_core.field.Fp.inv f
  let i1 ← 3#usize * k1
  let table := alloc.vec.Vec.with_capacity (Array Std.U64 2#usize) i1
  let i2 ← 3#usize * k1
  fold.table_loop { start := 0#usize, «end» := i2 } k1 roots once table

/-- [moulin_majority::fold::times]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.times (a : Std.U64) (w : Array Std.U64 2#usize) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U128 a)
  let i1 ← Array.index_usize w 1#usize
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← i * i2
  let i4 ← i3 >>> 64#i32
  let estimate ← lift (UScalar.cast .U64 i4)
  let i5 ← Array.index_usize w 0#usize
  let i6 ← lift (core.num.U64.wrapping_mul a i5)
  let i7 ← moulin_core.field.P
  let i8 ← lift (core.num.U64.wrapping_mul estimate i7)
  ok (core.num.U64.wrapping_sub i6 i8)

/-- [moulin_majority::fold::butterfly]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.butterfly_loop.body
  (root : Array Std.U64 2#usize) (iter : core.ops.range.Range Std.Usize)
  (low : Slice Std.U64) (high : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U64)) ((Slice Std.U64) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some c =>
    let x ← Slice.index_usize low c
    let i ← Slice.index_usize high c
    let t ← fold.times i root
    let i1 ← lift (core.num.U64.wrapping_add x t)
    let s ← Slice.update low c i1
    let i2 ← moulin_core.field.P
    let i3 ← 2#u64 * i2
    let i4 ← lift (core.num.U64.wrapping_add x i3)
    let i5 ← lift (core.num.U64.wrapping_sub i4 t)
    let s1 ← Slice.update high c i5
    ok (cont (iter1, s, s1))

/-- [moulin_majority::fold::butterfly]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.butterfly_loop
  (iter : core.ops.range.Range Std.Usize) (root : Array Std.U64 2#usize)
  (low : Slice Std.U64) (high : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, low1, high1) => fold.butterfly_loop.body root iter1 low1
      high1)
    (iter, low, high)

/-- [moulin_majority::fold::butterfly]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.butterfly
  (rows : Slice Std.U64) (a : Std.Usize) (b : Std.Usize)
  (root : Array Std.U64 2#usize) :
  Result (Slice Std.U64)
  := do
  let i ← fold.ROW
  let i1 ← i * b
  let ((low, high), split_at_mut_back) ← core.slice.Slice.split_at_mut rows i1
  let i2 ← fold.ROW
  let i3 ← i2 * a
  let i4 ← a + 1#usize
  let i5 ← fold.ROW
  let i6 ← i5 * i4
  let (low1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) low
      { start := i3, «end» := i6 }
  let i7 ← fold.ROW
  let (high1, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) high
      { «end» := i7 }
  let i8 ← fold.ROW
  let (low2, high2) ←
    fold.butterfly_loop { start := 0#usize, «end» := i8 } root low1 high1
  let low3 := index_mut_back low2
  let high3 := index_mut_back1 high2
  ok (split_at_mut_back (low3, high3))

/-- [moulin_majority::fold::extend]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.extend_loop0.body
  (turned : Std.Usize) (table : Slice (Array Std.U64 2#usize)) (k1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some c =>
    let i ← Slice.index_usize rows c
    let i1 ← 2#usize * k1
    let i2 ← i1 + turned
    let a ← Slice.index_usize table i2
    let i3 ← fold.times i a
    let s ← Slice.update rows c i3
    ok (cont (iter1, s))

/-- [moulin_majority::fold::extend]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.extend_loop0
  (iter : core.ops.range.Range Std.Usize) (rows : Slice Std.U64)
  (turned : Std.Usize) (table : Slice (Array Std.U64 2#usize)) (k1 : Std.Usize)
  :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, rows1) => fold.extend_loop0.body turned table k1 iter1 rows1)
    (iter, rows)

/-- [moulin_majority::fold::extend]: loop body 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.extend_loop1.body
  (first : Std.Usize) (turned : Std.Usize)
  (table : Slice (Array Std.U64 2#usize)) (k1 : Std.Usize) (half : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let i ← first + j
    let i1 ← first + half
    let i2 ← i1 + j
    let i3 ← 2#usize * k1
    let i4 ← i3 - turned
    let i5 ← 2#usize * k1
    let i6 ← i4 % i5
    let a ← Slice.index_usize table i6
    let rows1 ← fold.butterfly rows i i2 a
    ok (cont (iter1, rows1))

/-- [moulin_majority::fold::extend]: loop 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.extend_loop1
  (iter : core.ops.range.Range Std.Usize) (rows : Slice Std.U64)
  (first : Std.Usize) (turned : Std.Usize)
  (table : Slice (Array Std.U64 2#usize)) (k1 : Std.Usize) (half : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, rows1) => fold.extend_loop1.body first turned table k1 half
      iter1 rows1)
    (iter, rows)

/-- [moulin_majority::fold::extend]: loop body 2:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.extend_loop2.body
  (first : Std.Usize) (table : Slice (Array Std.U64 2#usize)) (k1 : Std.Usize)
  (half : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let i ← first + j
    let i1 ← first + half
    let i2 ← i1 + j
    let i3 ← k1 / half
    let i4 ← j * i3
    let a ← Slice.index_usize table i4
    let rows1 ← fold.butterfly rows i i2 a
    ok (cont (iter1, rows1))

/-- [moulin_majority::fold::extend]: loop 2:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.extend_loop2
  (iter : core.ops.range.Range Std.Usize) (rows : Slice Std.U64)
  (first : Std.Usize) (table : Slice (Array Std.U64 2#usize)) (k1 : Std.Usize)
  (half : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, rows1) => fold.extend_loop2.body first table k1 half iter1
      rows1)
    (iter, rows)

/-- [moulin_majority::fold::extend]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.extend
  (rows : Slice Std.U64) (first : Std.Usize) (count : Std.Usize)
  (turned : Std.Usize) (table : Slice (Array Std.U64 2#usize)) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len table
  let k1 ← i / 3#usize
  let half ← count / 2#usize
  if count = 1#usize
  then
    let i1 ← fold.ROW
    let i2 ← i1 * first
    let i3 ← first + 1#usize
    let i4 ← fold.ROW
    let i5 ← i4 * i3
    fold.extend_loop0 { start := i2, «end» := i5 } rows turned table k1
  else
    let rows1 ←
      fold.extend_loop1 { start := 0#usize, «end» := half } rows first turned
        table k1 half
    let i1 ← turned / 2#usize
    let rows2 ← fold.extend rows1 first half i1 table
    let i2 ← first + half
    let i3 ← turned / 2#usize
    let i4 ← k1 / 2#usize
    let i5 ← i3 + i4
    let rows3 ← fold.extend rows2 i2 half i5 table
    fold.extend_loop2 { start := 0#usize, «end» := half } rows3 first table k1
      half
partial_fixpoint

/-- [moulin_majority::fold::first_products]: loop body 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.first_products_loop0_loop0.body
  (claim : relations.Claim) (k2 : Std.Usize)
  (step : Array (Array moulin_core.field.Fp 8#usize) 8#usize)
  (pass : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (readers : alloc.vec.Vec relations.Reader)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    relations.Reader) × (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    ((alloc.vec.Vec relations.Reader) × (moulin_core.secret.Secret
    (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (readers, rows))
  | some j =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) rows
    let i ← fold.ROW
    let i1 ← i * j
    let i2 ← j + 1#usize
    let i3 ← fold.ROW
    let i4 ← i3 * i2
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) v { start := i1, «end» := i4 }
    let (r, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        relations.Reader) readers j
    let i5 ← fold.COLUMNS * pass
    let i6 ← k2 - i5
    let (s1, r1) ← fold.gather s claim r step i6
    let readers1 := index_mut_back1 r1
    let v1 := index_mut_back s1
    let rows1 := deref_mut_back v1
    ok (cont (iter1, readers1, rows1))

/-- [moulin_majority::fold::first_products]: loop 1:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.first_products_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (claim : relations.Claim)
  (k2 : Std.Usize) (step : Array (Array moulin_core.field.Fp 8#usize) 8#usize)
  (readers : alloc.vec.Vec relations.Reader)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (pass : Std.Usize)
  :
  Result ((alloc.vec.Vec relations.Reader) × (moulin_core.secret.Secret
    (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, readers1, rows1) => fold.first_products_loop0_loop0.body claim
      k2 step pass iter1 readers1 rows1)
    (iter, readers, rows)

/-- [moulin_majority::fold::first_products]: loop body 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.first_products_loop0.body
  (claim : relations.Claim) (k1 : Std.Usize) (k2 : Std.Usize)
  (table : alloc.vec.Vec (Array Std.U64 2#usize))
  (step : Array (Array moulin_core.field.Fp 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (readers : alloc.vec.Vec relations.Reader)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    relations.Reader) × (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U128)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some pass =>
    let (readers1, rows1) ←
      fold.first_products_loop0_loop0 { start := 0#usize, «end» := k1 } claim
        k2 step readers rows pass
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U128.Insts.ZeroizeDefaultIsZeroes) sums
    let i ← suite.D * k1
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U128) v { «end» := i }
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) rows1
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← fold.add_rows s s1
    let (v2, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) rows1
    let (s3, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v2)
    let s4 := alloc.vec.Vec.deref table
    let s5 ← fold.extend s3 0#usize k1 0#usize s4
    let v3 := index_mut_back s2
    let sums1 := deref_mut_back v3
    let (v4, deref_mut_back3) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U128.Insts.ZeroizeDefaultIsZeroes) sums1
    let i1 ← suite.D * k1
    let (s6, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U128) v4 { start := i1 }
    let v5 := deref_mut_back2 s5
    let rows2 := deref_mut_back1 v5
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) rows2
    let s7 := alloc.vec.Vec.deref v6
    let s8 ← fold.add_rows s6 s7
    let v7 := index_mut_back1 s8
    let sums2 := deref_mut_back3 v7
    ok (cont (iter1, readers1, rows2, sums2))

/-- [moulin_majority::fold::first_products]: loop 0:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.first_products_loop0
  (iter : core.ops.range.Range Std.Usize) (claim : relations.Claim)
  (k1 : Std.Usize) (k2 : Std.Usize)
  (table : alloc.vec.Vec (Array Std.U64 2#usize))
  (step : Array (Array moulin_core.field.Fp 8#usize) 8#usize)
  (readers : alloc.vec.Vec relations.Reader)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U128)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U128))
  := do
  loop
    (fun (iter1, readers1, rows1, sums1) => fold.first_products_loop0.body
      claim k1 k2 table step iter1 readers1 rows1 sums1)
    (iter, readers, rows, sums)

/-- [moulin_majority::fold::first_products]: loop body 2:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.fold.first_products_loop1.body
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U128))
  (iter : core.ops.range.Range Std.Usize)
  (h : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))) (moulin_core.secret.Secret (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h)
  | some e =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U128.Insts.ZeroizeDefaultIsZeroes) sums
    let i ← suite.D * e
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U128) v { start := i }
    let e1 ← fold.reduced s
    let h1 ←
      moulin_core.secret.SecretVec.push
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) h e1
    ok (cont (iter1, h1))

/-- [moulin_majority::fold::first_products]: loop 2:
    Source: 'moulin/majority/src/fold.rs' -/
@[rust_loop]
def _root_.moulin_majority.fold.first_products_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U128))
  (h : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))
  := do
  loop
    (fun (iter1, h1) => fold.first_products_loop1.body sums iter1 h1)
    (iter, h)

/-- [moulin_majority::fold::first_products]:
    Source: 'moulin/majority/src/fold.rs' -/
def _root_.moulin_majority.fold.first_products
  (a : Array Std.Usize 2#usize) (claim : relations.Claim) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))
  := do
  let k1 ← Array.index_usize a 0#usize
  let k2 ← Array.index_usize a 1#usize
  let table ← fold.table k1
  let step ← relations.Claim.step claim
  let e ←
    extension.Ext.ONE 8#usize moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
  let v ←
    alloc.vec.from_elem (extension.Ext.Insts.CoreCloneClone 8#usize
      moulin_core.field.Fp.Insts.CoreCloneClone) e k1
  let s := alloc.vec.Vec.deref v
  let readers ← relations.Claim.readers claim 0#usize k2 s
  let i ← fold.ROW
  let i1 ← i * k1
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let rows ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) v1
  let i2 ← 2#usize * suite.D
  let i3 ← i2 * k1
  let v2 ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i3
  let sums ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U128.Insts.ZeroizeDefaultIsZeroes) v2
  let i4 ← core.num.Usize.div_ceil k2 fold.COLUMNS
  let sums1 ←
    fold.first_products_loop0 { start := 0#usize, «end» := i4 } claim k1 k2
      table step readers rows sums
  let i5 ← 2#usize * k1
  let i6 ← i5 - 2#usize
  let v3 :=
    alloc.vec.Vec.with_capacity (extension.Ext moulin_core.field.Fp 8#usize) i6
  let h ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) v3
  let i7 ← 2#usize * k1
  let i8 ← i7 - 1#usize
  fold.first_products_loop1 { start := 1#usize, «end» := i8 } sums1 h

end moulin_majority
