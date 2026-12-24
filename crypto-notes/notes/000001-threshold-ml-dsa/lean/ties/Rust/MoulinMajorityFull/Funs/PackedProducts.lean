-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.EngineCheck
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::products::tailed_fold]: loop body 0:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.products.tailed_fold_loop.body
  (weights : Slice (field.Ext field.Fp 8#usize 7#usize)) («at» : Std.Usize)
  (tail : Slice (field.Ext field.Fp 8#usize 7#usize)) (k2 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (folded_y : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize
  7#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))) (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done folded_y)
  | some i =>
    let place ← «at» + i
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) folded_y
    let i1 ← place % k2
    let i2 ← 1#usize + i1
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v i2
    let i3 ← place / k2
    let e1 ← Slice.index_usize weights i3
    let e2 ← Slice.index_usize tail i
    let e3 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar e1 e2
    let e4 ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar e e3
    let (v1, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) folded_y
    let i4 ← place % k2
    let i5 ← 1#usize + i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v1 i5
    let v2 := index_mut_back e4
    let folded_y1 := deref_mut_back v2
    ok (cont (iter1, folded_y1))

/-- [moulin_majority_full::packed::products::tailed_fold]: loop 0:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.products.tailed_fold_loop
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice (field.Ext field.Fp 8#usize 7#usize)) («at» : Std.Usize)
  (tail : Slice (field.Ext field.Fp 8#usize 7#usize)) (k2 : Std.Usize)
  (folded_y : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize
  7#usize))) :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  loop
    (fun (iter1, folded_y1) => packed.products.tailed_fold_loop.body weights
      «at» tail k2 iter1 folded_y1)
    (iter, folded_y)

/-- [moulin_majority_full::packed::products::tailed_fold]:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
def _root_.moulin_majority_full.packed.products.tailed_fold
  (weights : Slice (field.Ext field.Fp 8#usize 7#usize))
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (y : Slice field.Fp)
  («at» : Std.Usize) (tail : Slice (field.Ext field.Fp 8#usize 7#usize))
  (pair : Array (field.Ext field.Fp 8#usize 7#usize) 2#usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))))
  := do
  let i := Slice.len y
  let i1 := Slice.len weights
  let k2 ← i / i1
  let (folded_x, folded_y) ← engine.check.fold weights x y pair
  let i2 := Slice.len tail
  let folded_y1 ←
    packed.products.tailed_fold_loop { start := 0#usize, «end» := i2 } weights
      «at» tail k2 folded_y
  ok (folded_x, folded_y1)

/-- [moulin_majority_full::packed::products::sub_lists]: loop body 1:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.products.sub_lists_loop0_loop0.body
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (columns : Slice Std.Usize)
  (k2 : Std.Usize) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (xs : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))) (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done xs)
  | some o1 =>
    let i ← k2 * j
    let i1 ← Slice.index_usize columns o1
    let i2 ← i + i1
    let e ← Slice.index_usize x i2
    let xs1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) xs e
    ok (cont (iter1, xs1))

/-- [moulin_majority_full::packed::products::sub_lists]: loop 1:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.products.sub_lists_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (columns : Slice Std.Usize)
  (k2 : Std.Usize)
  (xs : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (j : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  loop
    (fun (iter1, xs1) => packed.products.sub_lists_loop0_loop0.body x columns
      k2 j iter1 xs1)
    (iter, xs)

/-- [moulin_majority_full::packed::products::sub_lists]: loop body 0:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.products.sub_lists_loop0.body
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (columns : Slice Std.Usize)
  (k2 : Std.Usize) (width : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (xs : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))) (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done xs)
  | some j =>
    let xs1 ←
      packed.products.sub_lists_loop0_loop0
        { start := 0#usize, «end» := width } x columns k2 xs j
    ok (cont (iter1, xs1))

/-- [moulin_majority_full::packed::products::sub_lists]: loop 0:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.products.sub_lists_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (columns : Slice Std.Usize)
  (k2 : Std.Usize) (width : Std.Usize)
  (xs : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  loop
    (fun (iter1, xs1) => packed.products.sub_lists_loop0.body x columns k2
      width iter1 xs1)
    (iter, xs)

/-- [moulin_majority_full::packed::products::sub_lists]: loop body 2:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.products.sub_lists_loop1.body
  («at» : Std.Usize) (tail : Slice (field.Ext field.Fp 8#usize 7#usize))
  (c : Std.Usize) (k2 : Std.Usize) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (ys : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ys)
  | some i =>
    let place ← «at» + i
    let e ← Slice.index_usize tail i
    let f ← Array.index_usize e c
    let (v, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) ys
    let i1 ← place / k2
    let i2 ← width * i1
    let i3 ← i2 + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v i3
    let v1 := index_mut_back f
    let ys1 := deref_mut_back v1
    ok (cont (iter1, ys1))

/-- [moulin_majority_full::packed::products::sub_lists]: loop 2:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.products.sub_lists_loop1
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  (tail : Slice (field.Ext field.Fp 8#usize 7#usize)) (c : Std.Usize)
  (k2 : Std.Usize) (width : Std.Usize)
  (ys : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, ys1) => packed.products.sub_lists_loop1.body «at» tail c k2
      width iter1 ys1)
    (iter, ys)

/-- [moulin_majority_full::packed::products::sub_lists]:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
def _root_.moulin_majority_full.packed.products.sub_lists
  (k1 : Std.Usize) (x : Slice (field.Ext field.Fp 8#usize 7#usize))
  (columns : Slice Std.Usize) («at» : Std.Usize)
  (tail : Slice (field.Ext field.Fp 8#usize 7#usize)) (c : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let i := Slice.len x
  let k2 ← i / k1
  let width := Slice.len columns
  let i1 ← k1 * width
  let v := alloc.vec.Vec.with_capacity (field.Ext field.Fp 8#usize 7#usize) i1
  let xs ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) v
  let i2 ← k1 * width
  let v1 ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO i2
  let ys ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let xs1 ←
    packed.products.sub_lists_loop0 { start := 0#usize, «end» := k1 } x columns
      k2 width xs
  let i3 := Slice.len tail
  let ys1 ←
    packed.products.sub_lists_loop1 { start := 0#usize, «end» := i3 } «at» tail
      c k2 width ys
  ok (xs1, ys1)

/-- [moulin_majority_full::packed::products::tail_columns]: loop body 0:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.products.tail_columns_loop.body
  (k2 : Std.Usize) («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (columns : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done columns)
  | some i =>
    let i1 ← «at» + i
    let i2 ← i1 % k2
    let columns1 ← alloc.vec.Vec.push columns i2
    ok (cont (iter1, columns1))

/-- [moulin_majority_full::packed::products::tail_columns]: loop 0:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.products.tail_columns_loop
  (iter : core.ops.range.Range Std.Usize) (k2 : Std.Usize) («at» : Std.Usize)
  (columns : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, columns1) => packed.products.tail_columns_loop.body k2 «at»
      iter1 columns1)
    (iter, columns)

/-- [moulin_majority_full::packed::products::tail_columns]:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
def _root_.moulin_majority_full.packed.products.tail_columns
  (k2 : Std.Usize) («at» : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let columns := alloc.vec.Vec.with_capacity Std.Usize count
  packed.products.tail_columns_loop { start := 0#usize, «end» := count } k2
    «at» columns

/-- [moulin_majority_full::packed::products::times_z]: loop body 0:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.products.times_z_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (out : field.Ext field.Fp 8#usize 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Ext field.Fp
    8#usize 7#usize)) (field.Ext field.Fp 8#usize 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let f ← Array.index_usize out 7#usize
    let f1 ← field.Fp.residue 7#u64
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let f3 ← Array.index_usize out 0#usize
    let f4 ← Array.index_usize out 1#usize
    let f5 ← Array.index_usize out 2#usize
    let f6 ← Array.index_usize out 3#usize
    let f7 ← Array.index_usize out 4#usize
    let f8 ← Array.index_usize out 5#usize
    let f9 ← Array.index_usize out 6#usize
    ok (cont (iter1, Array.make 8#usize [ f2, f3, f4, f5, f6, f7, f8, f9 ]))

/-- [moulin_majority_full::packed::products::times_z]: loop 0:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.products.times_z_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : field.Ext field.Fp 8#usize 7#usize) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  loop
    (fun (iter1, out1) => packed.products.times_z_loop.body iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::products::times_z]:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
@[reducible]
def _root_.moulin_majority_full.packed.products.times_z
  (x : field.Ext field.Fp 8#usize 7#usize) (c : Std.Usize) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  packed.products.times_z_loop { start := 0#usize, «end» := c } x

/-- [moulin_majority_full::packed::products::tailed_products]: loop body 1:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.products.tailed_products_loop0_loop0.body
  (c : Std.Usize)
  (part : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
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
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) products
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v e
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) part
    let e2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v1 e
    let e3 ← packed.products.times_z e2 c
    let e4 ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar e1 e3
    let (v2, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) products
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v2 e
    let v3 := index_mut_back e4
    let products1 := deref_mut_back v3
    ok (cont (iter1, products1))

/-- [moulin_majority_full::packed::products::tailed_products]: loop 1:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.products.tailed_products_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (products : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize
  7#usize))) (c : Std.Usize)
  (part : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  loop
    (fun (iter1, products1) => packed.products.tailed_products_loop0_loop0.body
      c part iter1 products1)
    (iter, products)

/-- [moulin_majority_full::packed::products::tailed_products]: loop body 0:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.products.tailed_products_loop0.body
  (k1 : Std.Usize) (x : Slice (field.Ext field.Fp 8#usize 7#usize))
  («at» : Std.Usize) (tail : Slice (field.Ext field.Fp 8#usize 7#usize))
  (columns : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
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
  | some c =>
    let s := alloc.vec.Vec.deref columns
    let (xs, ys) ← packed.products.sub_lists k1 x s «at» tail c
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) xs
    let s1 := alloc.vec.Vec.deref v
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) ys
    let s2 := alloc.vec.Vec.deref v1
    let part ← engine.check.first_products k1 s1 s2
    let v2 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) products
    let i := alloc.vec.Vec.len v2
    let products1 ←
      packed.products.tailed_products_loop0_loop0
        { start := 0#usize, «end» := i } products c part
    ok (cont (iter1, products1))

/-- [moulin_majority_full::packed::products::tailed_products]: loop 0:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.products.tailed_products_loop0
  (iter : core.ops.range.Range Std.Usize) (k1 : Std.Usize)
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) («at» : Std.Usize)
  (tail : Slice (field.Ext field.Fp 8#usize 7#usize))
  (products : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize
  7#usize))) (columns : alloc.vec.Vec Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  loop
    (fun (iter1, products1) => packed.products.tailed_products_loop0.body k1 x
      «at» tail columns iter1 products1)
    (iter, products)

/-- [moulin_majority_full::packed::products::tailed_products]:
    Source: 'moulin/majority-full/src/packed/products.rs' -/
def _root_.moulin_majority_full.packed.products.tailed_products
  (k1 : Std.Usize) (x : Slice (field.Ext field.Fp 8#usize 7#usize))
  (y : Slice field.Fp) («at» : Std.Usize)
  (tail : Slice (field.Ext field.Fp 8#usize 7#usize)) :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  let i := Slice.len x
  let k2 ← i / k1
  let i1 := Slice.len tail
  massert (i1 <= k2)
  let i2 := Slice.len tail
  let i3 ← «at» + i2
  let i4 := Slice.len x
  massert (i3 <= i4)
  let i5 := Slice.len y
  let i6 := Slice.len x
  massert (i5 = i6)
  let products ← engine.check.first_products k1 x y
  let b ← core.slice.Slice.is_empty tail
  if b
  then ok products
  else
    let i7 := Slice.len tail
    let columns ← packed.products.tail_columns k2 «at» i7
    packed.products.tailed_products_loop0
      { start := 0#usize, «end» := 8#usize } k1 x «at» tail products columns

end moulin_majority_full
