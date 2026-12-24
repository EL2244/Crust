-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.Extension
import Rust.MoulinMajority.Funs.Fold
import Rust.MoulinMajority.Funs.PackedLayout
import Rust.MoulinMajority.Funs.Relations
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::packed::verify::over_slots]: loop body 0:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.verify.over_slots_loop.body
  (sigma : extension.Ext moulin_core.field.Fp 8#usize)
  (values : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sum : extension.Ext moulin_core.field.Fp 8#usize)
  (power : extension.Ext moulin_core.field.Fp 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext
    moulin_core.field.Fp 8#usize) × (extension.Ext moulin_core.field.Fp
    8#usize)) (extension.Ext moulin_core.field.Fp 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some s =>
    let e ← Slice.index_usize values s
    let e1 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar power e
    let sum1 ←
      extension.Ext.Insts.CoreOpsArithAddExtExt.add
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar sum e1
    let power1 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar power sigma
    ok (cont (iter1, sum1, power1))

/-- [moulin_majority::packed::verify::over_slots]: loop 0:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.verify.over_slots_loop
  (iter : core.ops.range.Range Std.Usize)
  (sigma : extension.Ext moulin_core.field.Fp 8#usize)
  (values : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (sum : extension.Ext moulin_core.field.Fp 8#usize)
  (power : extension.Ext moulin_core.field.Fp 8#usize) :
  Result (extension.Ext moulin_core.field.Fp 8#usize)
  := do
  loop
    (fun (iter1, sum1, power1) => packed.verify.over_slots_loop.body sigma
      values iter1 sum1 power1)
    (iter, sum, power)

/-- [moulin_majority::packed::verify::over_slots]:
    Source: 'moulin/majority/src/packed/verify.rs' -/
def _root_.moulin_majority.packed.verify.over_slots
  (sigma : extension.Ext moulin_core.field.Fp 8#usize)
  (values : Slice (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (extension.Ext moulin_core.field.Fp 8#usize)
  := do
  let sum ←
    extension.Ext.ZERO
      8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
  let i := Slice.len values
  packed.verify.over_slots_loop { start := 0#usize, «end» := i } sigma values
    sum sigma

/-- [moulin_majority::packed::verify::{moulin_majority::packed::verify::Part}::add_wide]: loop body 0:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.verify.Part.add_wide_loop.body
  (i : Std.Usize)
  (v : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  (k2 : Std.Usize)
  (weights : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (ys : Slice (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (extension.Ext
    moulin_core.field.Fp 8#usize))) (Slice (extension.Ext moulin_core.field.Fp
    8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ys)
  | some e =>
    let place ← i + e
    let i1 ← place % k2
    let i2 ← i1 + 1#usize
    let e1 ← Slice.index_usize ys i2
    let i3 ← place / k2
    let e2 ← Slice.index_usize weights i3
    let e3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        moulin_core.field.Fp 8#usize)) v e
    let e4 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e2 e3
    let e5 ←
      extension.Ext.Insts.CoreOpsArithAddExtExt.add
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e1 e4
    let i4 ← place % k2
    let i5 ← i4 + 1#usize
    let s ← Slice.update ys i5 e5
    ok (cont (iter1, s))

/-- [moulin_majority::packed::verify::{moulin_majority::packed::verify::Part}::add_wide]: loop 0:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.verify.Part.add_wide_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  (k2 : Std.Usize)
  (weights : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (ys : Slice (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (Slice (extension.Ext moulin_core.field.Fp 8#usize))
  := do
  loop
    (fun (iter1, ys1) => packed.verify.Part.add_wide_loop.body i v k2 weights
      iter1 ys1)
    (iter, ys)

/-- [moulin_majority::packed::verify::{moulin_majority::packed::verify::Part}::add_wide]:
    Source: 'moulin/majority/src/packed/verify.rs' -/
def _root_.moulin_majority.packed.verify.Part.add_wide
  (self : packed.verify.Part) (k2 : Std.Usize)
  (weights : Slice (extension.Ext moulin_core.field.Fp 8#usize))
  (ys : Slice (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (Slice (extension.Ext moulin_core.field.Fp 8#usize))
  := do
  let i := alloc.vec.Vec.len self.wide
  packed.verify.Part.add_wide_loop { start := 0#usize, «end» := i } self.at
    self.wide k2 weights ys

/-- [moulin_majority::packed::verify::{moulin_majority::packed::verify::Part}::fold]:
    Source: 'moulin/majority/src/packed/verify.rs' -/
def _root_.moulin_majority.packed.verify.Part.fold
  (self : packed.verify.Part) (a : Array Std.Usize 2#usize)
  (r : extension.Ext moulin_core.field.Fp 8#usize)
  (pair : Slice moulin_core.field.Fp) :
  Result (Array (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize))) 2#usize)
  := do
  let k1 ← Array.index_usize a 0#usize
  let k2 ← Array.index_usize a 1#usize
  let e ←
    extension.Ext.at 8#usize moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      pair 0#usize
  let e1 ←
    extension.Ext.at 8#usize moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      pair 1#usize
  let both ←
    fold.first_fold (Array.make 2#usize [ k1, k2 ]) r self.claim
      (Array.make 2#usize [ e, e1 ])
  let v ← fold.first_weights k1 r
  let s := alloc.vec.Vec.deref v
  let (s1, index_mut_back) ← Array.index_mut_usize both 1#usize
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) s1
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s3 ← packed.verify.Part.add_wide self k2 s s2
  let v2 := deref_mut_back1 s3
  let s4 := deref_mut_back v2
  ok (index_mut_back s4)

/-- [moulin_majority::packed::verify::slot_weight]: loop body 0:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.verify.slot_weight_loop.body
  (place : Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (own : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize))) (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some s =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.field.Fp)) weights s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v place
    let e ←
      extension.Ext.of 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar f
    let own1 ← alloc.vec.Vec.push own e
    ok (cont (iter1, own1))

/-- [moulin_majority::packed::verify::slot_weight]: loop 0:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.verify.slot_weight_loop
  (iter : core.ops.range.Range Std.Usize) (place : Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (own : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  := do
  loop
    (fun (iter1, own1) => packed.verify.slot_weight_loop.body place weights
      iter1 own1)
    (iter, own)

/-- [moulin_majority::packed::verify::slot_weight]:
    Source: 'moulin/majority/src/packed/verify.rs' -/
def _root_.moulin_majority.packed.verify.slot_weight
  (points : Slice Std.U8) (place : Std.Usize) (k : Std.Usize)
  (sigma : extension.Ext moulin_core.field.Fp 8#usize) :
  Result (extension.Ext moulin_core.field.Fp 8#usize)
  := do
  let v ←
    moulin_core.shamir.numbers
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar points
  let s := alloc.vec.Vec.deref v
  let i := Slice.len points
  let v1 ←
    packed.layout.slots moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      0#usize k
  let s1 := alloc.vec.Vec.deref v1
  let weights ←
    packed.layout.weights moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s i
      s1
  let own ←
    packed.verify.slot_weight_loop { start := 0#usize, «end» := k } place
      weights (alloc.vec.Vec.new (extension.Ext moulin_core.field.Fp 8#usize))
  let s2 := alloc.vec.Vec.deref own
  packed.verify.over_slots sigma s2

/-- [moulin_majority::packed::verify::{moulin_majority::packed::verify::Part}::columns]: loop body 0:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.verify.Part.columns_loop.body
  (c : relations.Claim) (count : Std.Usize)
  (step : Array (Array moulin_core.field.Fp 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (readers : alloc.vec.Vec relations.Reader)
  (out : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    relations.Reader) × (moulin_core.secret.Secret (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize)))) (moulin_core.secret.Secret
    (alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let i ← n / count
    let (r, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        relations.Reader) readers i
    let ((weight, x, _), r1) ← relations.Claim.read c r step
    let e ←
      extension.Ext.scale moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        weight x
    let out1 ←
      moulin_core.secret.SecretVec.push
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) out e
    let readers1 := index_mut_back r1
    ok (cont (iter1, readers1, out1))

/-- [moulin_majority::packed::verify::{moulin_majority::packed::verify::Part}::columns]: loop 0:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.verify.Part.columns_loop
  (iter : core.ops.range.Range Std.Usize) (c : relations.Claim)
  (count : Std.Usize)
  (step : Array (Array moulin_core.field.Fp 8#usize) 8#usize)
  (readers : alloc.vec.Vec relations.Reader)
  (out : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))
  := do
  loop
    (fun (iter1, readers1, out1) => packed.verify.Part.columns_loop.body c
      count step iter1 readers1 out1)
    (iter, readers, out)

/-- [moulin_majority::packed::verify::{moulin_majority::packed::verify::Part}::columns]:
    Source: 'moulin/majority/src/packed/verify.rs' -/
def _root_.moulin_majority.packed.verify.Part.columns
  (self : packed.verify.Part) (a : Array Std.Usize 2#usize) (first : Std.Usize)
  (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))
  := do
  let k1 ← Array.index_usize a 0#usize
  let k2 ← Array.index_usize a 1#usize
  let step ← relations.Claim.step self.claim
  let e ←
    extension.Ext.ONE 8#usize moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
  let v ←
    alloc.vec.from_elem (extension.Ext.Insts.CoreCloneClone 8#usize
      moulin_core.field.Fp.Insts.CoreCloneClone) e k1
  let s := alloc.vec.Vec.deref v
  let readers ← relations.Claim.readers self.claim first k2 s
  let i ← k1 * count
  let v1 :=
    alloc.vec.Vec.with_capacity (extension.Ext moulin_core.field.Fp 8#usize) i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) v1
  let i1 ← k1 * count
  packed.verify.Part.columns_loop { start := 0#usize, «end» := i1 } self.claim
    count step readers out

/-- [moulin_majority::packed::verify::{moulin_majority::packed::verify::Part}::products]: loop body 0:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.verify.Part.products_loop0.body
  (i : Std.Usize)
  (v : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  (k2 : Std.Usize) (count : Std.Usize) (near : Std.Usize)
  (first : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (second : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) (iter : core.ops.range.Range Std.Usize)
  (more : relations.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relations.Claim)
    relations.Claim)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done more)
  | some n =>
    let j ← n / count
    let e ← n % count
    let x ←
      if e < near
      then
        do
        let v1 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) first
        let i1 ← near * j
        let i2 ← i1 + e
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (extension.Ext moulin_core.field.Fp 8#usize)) v1 i2
      else
        do
        let v1 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) second
        let i1 ← count - near
        let i2 ← i1 * j
        let i3 ← i2 + e
        let i4 ← i3 - near
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (extension.Ext moulin_core.field.Fp 8#usize)) v1 i4
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        moulin_core.field.Fp 8#usize)) v e
    let e2 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar x e1
    let i1 ← i + e
    let i2 ← i1 / k2
    if j = i2
    then
      let more1 ← relations.Claim.push more e2 moulin_core.field.Fp.ONE
      ok (cont (iter1, more1))
    else
      let more1 ← relations.Claim.push more e2 moulin_core.field.Fp.ZERO
      ok (cont (iter1, more1))

/-- [moulin_majority::packed::verify::{moulin_majority::packed::verify::Part}::products]: loop 0:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.verify.Part.products_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  (k2 : Std.Usize) (count : Std.Usize) (near : Std.Usize)
  (first : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (second : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) (more : relations.Claim) :
  Result relations.Claim
  := do
  loop
    (fun (iter1, more1) => packed.verify.Part.products_loop0.body i v k2 count
      near first second iter1 more1)
    (iter, more)

/-- [moulin_majority::packed::verify::{moulin_majority::packed::verify::Part}::products]: loop body 1:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.verify.Part.products_loop1.body
  (more : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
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
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) h
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        moulin_core.field.Fp 8#usize)) v e
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) more
    let e2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        moulin_core.field.Fp 8#usize)) v1 e
    let e3 ←
      extension.Ext.Insts.CoreOpsArithAddExtExt.add
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e1 e2
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) h
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (extension.Ext moulin_core.field.Fp 8#usize)) v2 e
    let v3 := index_mut_back e3
    let h1 := deref_mut_back v3
    ok (cont (iter1, h1))

/-- [moulin_majority::packed::verify::{moulin_majority::packed::verify::Part}::products]: loop 1:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.verify.Part.products_loop1
  (iter : core.ops.range.Range Std.Usize)
  (h : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize)))
  (more : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
  moulin_core.field.Fp 8#usize))) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))
  := do
  loop
    (fun (iter1, h1) => packed.verify.Part.products_loop1.body more iter1 h1)
    (iter, h)

/-- [moulin_majority::packed::verify::{moulin_majority::packed::verify::Part}::products]:
    Source: 'moulin/majority/src/packed/verify.rs' -/
def _root_.moulin_majority.packed.verify.Part.products
  (self : packed.verify.Part) (a : Array Std.Usize 2#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))
  := do
  let k1 ← Array.index_usize a 0#usize
  let k2 ← Array.index_usize a 1#usize
  let h ← fold.first_products (Array.make 2#usize [ k1, k2 ]) self.claim
  let count := alloc.vec.Vec.len self.wide
  let column ← self.at % k2
  if count = 0#usize
  then ok h
  else
    let i ← k2 - column
    let near ← if i < count
               then k2 - column
               else ok count
    let first ←
      packed.verify.Part.columns self (Array.make 2#usize [ k1, k2 ]) column
        near
    let i1 ← count - near
    let second ←
      packed.verify.Part.columns self (Array.make 2#usize [ k1, k2 ]) 0#usize
        i1
    let more ← relations.Claim.empty
    let i2 ← k1 * count
    let more1 ←
      packed.verify.Part.products_loop0 { start := 0#usize, «end» := i2 }
        self.at self.wide k2 count near first second more
    let more2 ← fold.first_products (Array.make 2#usize [ k1, count ]) more1
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)) h
    let i3 := alloc.vec.Vec.len v
    packed.verify.Part.products_loop1 { start := 0#usize, «end» := i3 } h more2

/-- [moulin_majority::packed::verify::unmixers]: loop body 0:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.verify.unmixers_loop0.body
  (i : Std.Usize) (r : extension.Ext moulin_core.field.Fp 8#usize)
  (sigma : extension.Ext moulin_core.field.Fp 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (unit : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize))) (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done unit)
  | some p =>
    let i1 ← p % i
    let i2 ← lift (UScalar.cast .U64 i1)
    let e ←
      extension.Ext.pow moulin_core.field.Fp.Insts.Moulin_coreFieldScalar r i2
    let i3 ← p / i
    let i4 ← i3 + 1#usize
    let i5 ← lift (UScalar.cast .U64 i4)
    let e1 ←
      extension.Ext.pow moulin_core.field.Fp.Insts.Moulin_coreFieldScalar sigma
        i5
    let e2 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e e1
    let unit1 ← alloc.vec.Vec.push unit e2
    ok (cont (iter1, unit1))

/-- [moulin_majority::packed::verify::unmixers]: loop 0:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.verify.unmixers_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (r : extension.Ext moulin_core.field.Fp 8#usize)
  (sigma : extension.Ext moulin_core.field.Fp 8#usize)
  (unit : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  := do
  loop
    (fun (iter1, unit1) => packed.verify.unmixers_loop0.body i r sigma iter1
      unit1)
    (iter, unit)

/-- [moulin_majority::packed::verify::unmixers]: loop body 2:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.verify.unmixers_loop1_loop0.body
  (i : Std.Usize)
  (unit : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  («over» : moulin_core.field.Fp)
  («at» : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (over_sigma : extension.Ext moulin_core.field.Fp 8#usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize))) (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let i1 ← i * s
    let p ← i1 + e
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        moulin_core.field.Fp 8#usize)) out e
    let e2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        moulin_core.field.Fp 8#usize)) unit p
    let e3 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e2 over_sigma
    let f ←
      if p < moulin_core.ntt.N
      then
        do
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec moulin_core.field.Fp)) «at» 0#usize
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.field.Fp) v s
        moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 «over»
      else
        do
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec moulin_core.field.Fp)) «at» 0#usize
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) v s
    let e4 ←
      extension.Ext.scale moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e3
        f
    let e5 ←
      extension.Ext.Insts.CoreOpsArithAddExtExt.add
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e1 e4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (extension.Ext moulin_core.field.Fp 8#usize)) out e
    let out1 := index_mut_back e5
    ok (cont (iter1, out1))

/-- [moulin_majority::packed::verify::unmixers]: loop 2:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.verify.unmixers_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (unit : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  (out : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  («over» : moulin_core.field.Fp)
  («at» : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (over_sigma : extension.Ext moulin_core.field.Fp 8#usize) (s : Std.Usize) :
  Result (alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  := do
  loop
    (fun (iter1, out1) => packed.verify.unmixers_loop1_loop0.body i unit «over»
      «at» over_sigma s iter1 out1)
    (iter, out)

/-- [moulin_majority::packed::verify::unmixers]: loop body 1:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.verify.unmixers_loop1.body
  (i : Std.Usize)
  (unit : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  («over» : moulin_core.field.Fp)
  («at» : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (back : extension.Ext moulin_core.field.Fp 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  (over_sigma : extension.Ext moulin_core.field.Fp 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize)) × (extension.Ext
    moulin_core.field.Fp 8#usize)) (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let out1 ←
      packed.verify.unmixers_loop1_loop0 { start := 0#usize, «end» := i } i
        unit out «over» «at» over_sigma s
    let over_sigma1 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar over_sigma back
    ok (cont (iter1, out1, over_sigma1))

/-- [moulin_majority::packed::verify::unmixers]: loop 1:
    Source: 'moulin/majority/src/packed/verify.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.verify.unmixers_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (unit : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  (out : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  («over» : moulin_core.field.Fp)
  («at» : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (back : extension.Ext moulin_core.field.Fp 8#usize)
  (over_sigma : extension.Ext moulin_core.field.Fp 8#usize) :
  Result (alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  := do
  loop
    (fun (iter1, out1, over_sigma1) => packed.verify.unmixers_loop1.body i unit
      «over» «at» back iter1 out1 over_sigma1)
    (iter, out, over_sigma)

/-- [moulin_majority::packed::verify::unmixers]:
    Source: 'moulin/majority/src/packed/verify.rs' -/
def _root_.moulin_majority.packed.verify.unmixers
  (l : packed.layout.Layout) (r : extension.Ext moulin_core.field.Fp 8#usize)
  (sigma : extension.Ext moulin_core.field.Fp 8#usize) (x : Std.U8) :
  Result (alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize))
  := do
  let i ← l.c * l.k
  let unit :=
    alloc.vec.Vec.with_capacity (extension.Ext moulin_core.field.Fp 8#usize) i
  let e ←
    extension.Ext.ZERO
      8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
  let out ←
    alloc.vec.from_elem (extension.Ext.Insts.CoreCloneClone 8#usize
      moulin_core.field.Fp.Insts.CoreCloneClone) e l.c
  let «over» ← packed.layout.over_256
  let i1 ← l.c * l.k
  let unit1 ←
    packed.verify.unmixers_loop0 { start := 0#usize, «end» := i1 } l.c r sigma
      unit
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut unit1)
  let s1 ←
    packed.layout.sylvester (extension.Ext.Insts.CoreMarkerCopy 8#usize
      moulin_core.field.Fp.Insts.CoreMarkerCopy)
      (extension.Ext.Insts.CoreOpsArithAddExtExt 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)
      (extension.Ext.Insts.CoreOpsArithSubExtExt 8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) s
  let v ←
    packed.layout.slots moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      0#usize l.k
  let s2 := alloc.vec.Vec.deref v
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ x ]))
  let v1 ←
    moulin_core.shamir.numbers
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s3
  let s4 := alloc.vec.Vec.deref v1
  let «at» ←
    packed.layout.weights moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2
      l.k s4
  let back ←
    extension.Ext.inv moulin_core.field.Fp.Insts.Moulin_coreFieldScalar sigma
  let unit2 := deref_mut_back s1
  packed.verify.unmixers_loop1 { start := 0#usize, «end» := l.k } l.c unit2 out
    «over» «at» back back

end moulin_majority
