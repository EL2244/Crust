-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Shamir
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::shamir::gather]: loop body 1:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.gather_loop0_loop0.body
  {F : Type} (rows : Slice F) (length : Std.Usize) (first : Std.Usize)
  (count : Std.Usize) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (columns : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done columns)
  | some g =>
    let i1 ← length * i
    let i2 ← i1 + g
    let t ← Slice.index_usize rows i2
    let i3 ← g - first
    let i4 ← count * i3
    let i5 ← i4 + i
    let s ← Slice.update columns i5 t
    ok (cont (iter1, s))

/-- [moulin_majority_full::shamir::gather]: loop 1:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.gather_loop0_loop0
  {F : Type} (iter : core.ops.range.Range Std.Usize) (rows : Slice F)
  (length : Std.Usize) (first : Std.Usize) (columns : Slice F)
  (count : Std.Usize) (i : Std.Usize) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, columns1) => shamir.gather_loop0_loop0.body rows length first
      count i iter1 columns1)
    (iter, columns)

/-- [moulin_majority_full::shamir::gather]: loop body 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.gather_loop0.body
  {F : Type} (rows : Slice F) (length : Std.Usize) (first : Std.Usize)
  (last : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (columns : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done columns)
  | some i =>
    let columns1 ←
      shamir.gather_loop0_loop0 { start := first, «end» := last } rows length
        first columns count i
    ok (cont (iter1, columns1))

/-- [moulin_majority_full::shamir::gather]: loop 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.gather_loop0
  {F : Type} (iter : core.ops.range.Range Std.Usize) (rows : Slice F)
  (length : Std.Usize) (first : Std.Usize) (last : Std.Usize)
  (columns : Slice F) (count : Std.Usize) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, columns1) => shamir.gather_loop0.body rows length first last
      count iter1 columns1)
    (iter, columns)

/-- [moulin_majority_full::shamir::gather]:
    Source: 'moulin/majority-full/src/shamir.rs' -/
def _root_.moulin_majority_full.shamir.gather
  {F : Type} (fieldScalarInst : field.Scalar F) (rows : Slice F)
  (length : Std.Usize) (first : Std.Usize) (last : Std.Usize)
  (columns : Slice F) :
  Result (Slice F)
  := do
  let i := Slice.len rows
  let count ← i / length
  shamir.gather_loop0 { start := 0#usize, «end» := count } rows length first
    last columns count

/-- [moulin_majority_full::shamir::mix::BLOCK]
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.shamir.mix.BLOCK : Std.Usize := 64#usize

/-- [moulin_majority_full::shamir::weigh]:
    Source: 'moulin/majority-full/src/shamir.rs' -/
def _root_.moulin_majority_full.shamir.weigh
  {F : Type} (fieldScalarInst : field.Scalar F) (weights : Slice F)
  (column : Slice F) :
  Result F
  := do
  let i := Slice.len weights
  let i1 := Slice.len column
  let count ← if i < i1
              then ok (Slice.len weights)
              else ok (Slice.len column)
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      F) weights { «end» := count }
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      F) column { «end» := count }
  fieldScalarInst.dot s s1

/-- [moulin_majority_full::shamir::mix]: loop body 2:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.mix_loop0_loop0_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (weights : Slice (alloc.vec.Vec F)) (across : Std.Usize) (down : Std.Usize)
  (g : Std.Usize) (column : Slice F) (iter : core.ops.range.Range Std.Usize)
  (out : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let i ← across * g
    let i1 ← down * r
    let «at» ← i + i1
    let i2 := Slice.len out
    if «at» < i2
    then
      let v ← Slice.index_usize weights r
      let s := alloc.vec.Vec.deref v
      let t ← shamir.weigh fieldScalarInst s column
      let s1 ← Slice.update out «at» t
      ok (cont (iter1, s1))
    else ok (cont (iter1, out))

/-- [moulin_majority_full::shamir::mix]: loop 2:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.mix_loop0_loop0_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (weights : Slice (alloc.vec.Vec F))
  (out : Slice F) (across : Std.Usize) (down : Std.Usize) (g : Std.Usize)
  (column : Slice F) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, out1) => shamir.mix_loop0_loop0_loop0.body fieldScalarInst
      weights across down g column iter1 out1)
    (iter, out)

/-- [moulin_majority_full::shamir::mix]: loop body 1:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.mix_loop0_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (weights : Slice (alloc.vec.Vec F)) (across : Std.Usize) (down : Std.Usize)
  (count : Std.Usize) (columns : secret.Secret (alloc.vec.Vec F))
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) columns
    let i ← g - first
    let i1 ← count * i
    let i2 ← g - first
    let i3 ← i2 + 1#usize
    let i4 ← count * i3
    let column ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice F) v
        { start := i1, «end» := i4 }
    let i5 := Slice.len weights
    let out1 ←
      shamir.mix_loop0_loop0_loop0 fieldScalarInst
        { start := 0#usize, «end» := i5 } weights out across down g column
    ok (cont (iter1, out1))

/-- [moulin_majority_full::shamir::mix]: loop 1:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.mix_loop0_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (weights : Slice (alloc.vec.Vec F))
  (out : Slice F) (across : Std.Usize) (down : Std.Usize) (count : Std.Usize)
  (columns : secret.Secret (alloc.vec.Vec F)) (first : Std.Usize) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, out1) => shamir.mix_loop0_loop0.body fieldScalarInst weights
      across down count columns first iter1 out1)
    (iter, out)

/-- [moulin_majority_full::shamir::mix]: loop body 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.mix_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (rows : Slice F)
  (length : Std.Usize) (weights : Slice (alloc.vec.Vec F)) (across : Std.Usize)
  (down : Std.Usize) (count : Std.Usize) (out : Slice F)
  (columns : secret.Secret (alloc.vec.Vec F)) (first : Std.Usize) :
  Result (ControlFlow ((Slice F) × (secret.Secret (alloc.vec.Vec F)) ×
    Std.Usize) (Slice F))
  := do
  if first < length
  then
    let i ← length - first
    let last ←
      if i < shamir.mix.BLOCK
      then ok length
      else first + shamir.mix.BLOCK
    let (v, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) columns
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← shamir.gather fieldScalarInst rows length first last s
    let v1 := deref_mut_back1 s1
    let columns1 := deref_mut_back v1
    let out1 ←
      shamir.mix_loop0_loop0 fieldScalarInst { start := first, «end» := last }
        weights out across down count columns1 first
    ok (cont (out1, columns1, last))
  else ok (done out)

/-- [moulin_majority_full::shamir::mix]: loop 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.mix_loop0
  {F : Type} (fieldScalarInst : field.Scalar F) (rows : Slice F)
  (length : Std.Usize) (weights : Slice (alloc.vec.Vec F)) (out : Slice F)
  (across : Std.Usize) (down : Std.Usize) (count : Std.Usize)
  (columns : secret.Secret (alloc.vec.Vec F)) (first : Std.Usize) :
  Result (Slice F)
  := do
  loop
    (fun (out1, columns1, first1) => shamir.mix_loop0.body fieldScalarInst rows
      length weights across down count out1 columns1 first1)
    (out, columns, first)

/-- [moulin_majority_full::shamir::mix]:
    Source: 'moulin/majority-full/src/shamir.rs' -/
def _root_.moulin_majority_full.shamir.mix
  {F : Type} (fieldScalarInst : field.Scalar F) (rows : Slice F)
  (length : Std.Usize) (weights : Slice (alloc.vec.Vec F)) (out : Slice F)
  (a : Array Std.Usize 2#usize) :
  Result (Slice F)
  := do
  let across ← Array.index_usize a 0#usize
  let down ← Array.index_usize a 1#usize
  let count ←
    if length = 0#usize
    then ok 0#usize
    else let i := Slice.len rows
         i / length
  let i ← shamir.mix.BLOCK * count
  let t ← fieldScalarInst.ZERO
  let v ← alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t i
  let columns ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v
  shamir.mix_loop0 fieldScalarInst rows length weights out across down count
    columns 0#usize

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::read]: loop body 1:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.Fit.read_loop0_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (i : Std.Usize)
  (rows : Slice F) (length : Std.Usize) (base : Std.Usize) (all : Std.Usize)
  (mixed : secret.Secret (alloc.vec.Vec F)) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (opened : alloc.vec.Vec F)
  (differs : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    Bool) ((alloc.vec.Vec F) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (opened, differs))
  | some r =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) mixed
    let i1 ← all * g
    let i2 ← i1 + r
    let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v i2
    if r < i
    then
      let opened1 ← alloc.vec.Vec.push opened x
      ok (cont (iter1, opened1, differs))
    else
      let i3 ← base + r
      let i4 ← i3 - i
      let i5 ← length * i4
      let i6 ← i5 + g
      let t ← Slice.index_usize rows i6
      let b ← fieldScalarInst.corecmpPartialEqInst.ne x t
      ok (cont (iter1, opened, differs || b))

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::read]: loop 1:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.Fit.read_loop0_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (rows : Slice F)
  (length : Std.Usize) (base : Std.Usize) (all : Std.Usize)
  (mixed : secret.Secret (alloc.vec.Vec F)) (opened : alloc.vec.Vec F)
  (differs : Bool) (g : Std.Usize) :
  Result ((alloc.vec.Vec F) × Bool)
  := do
  loop
    (fun (iter1, opened1, differs1) => shamir.Fit.read_loop0_loop0.body
      fieldScalarInst i rows length base all mixed g iter1 opened1 differs1)
    (iter, opened, differs)

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::read]: loop body 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.Fit.read_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (i : Std.Usize)
  (rows : Slice F) (length : Std.Usize) (base : Std.Usize) (all : Std.Usize)
  (mixed : secret.Secret (alloc.vec.Vec F))
  (iter : core.ops.range.Range Std.Usize) (opened : alloc.vec.Vec F)
  (first : Std.Usize) (differs : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    Std.Usize × Bool) ((alloc.vec.Vec F) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (opened, first))
  | some g =>
    let (opened1, differs1) ←
      shamir.Fit.read_loop0_loop0 fieldScalarInst
        { start := 0#usize, «end» := all } i rows length base all mixed opened
        differs g
    let i1 ← lift (UScalar.cast_fromBool .Usize (¬ differs1))
    let first1 ← lift (core.num.Usize.wrapping_add first i1)
    ok (cont (iter1, opened1, first1, differs1))

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::read]: loop 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.Fit.read_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (rows : Slice F)
  (length : Std.Usize) (base : Std.Usize) (all : Std.Usize)
  (mixed : secret.Secret (alloc.vec.Vec F)) (opened : alloc.vec.Vec F)
  (first : Std.Usize) (differs : Bool) :
  Result ((alloc.vec.Vec F) × Std.Usize)
  := do
  loop
    (fun (iter1, opened1, first1, differs1) => shamir.Fit.read_loop0.body
      fieldScalarInst i rows length base all mixed iter1 opened1 first1
      differs1)
    (iter, opened, first, differs)

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::read]:
    Source: 'moulin/majority-full/src/shamir.rs' -/
def _root_.moulin_majority_full.shamir.Fit.read
  {F : Type} (fieldScalarInst : field.Scalar F) (self : shamir.Fit F)
  (rows : Slice F) :
  Result ((alloc.vec.Vec F) × (Option Std.Usize))
  := do
  let i := Slice.len rows
  let length ← i / self.parties
  let i1 ← self.parties + self.opens
  let i2 := alloc.vec.Vec.len self.weights
  let base ← i1 - i2
  let all := alloc.vec.Vec.len self.weights
  let left_val := Slice.len rows
  let right_val ← length * self.parties
  if left_val = right_val
  then
    let i3 ← length * all
    let t ← fieldScalarInst.ZERO
    let v ←
      alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t i3
    let mixed ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) v
    let i4 ← length * base
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice F) rows { «end» := i4 }
    let s1 := alloc.vec.Vec.deref self.weights
    let (v1, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) mixed
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s3 ←
      shamir.mix fieldScalarInst s length s1 s2
        (Array.make 2#usize [ all, 1#usize ])
    let i5 ← length * self.opens
    let opened := alloc.vec.Vec.with_capacity F i5
    let v2 := deref_mut_back1 s3
    let mixed1 := deref_mut_back v2
    let (opened1, first) ←
      shamir.Fit.read_loop0 fieldScalarInst
        { start := 0#usize, «end» := length } self.opens rows length base all
        mixed1 opened 0#usize false
    if first < length
    then ok (opened1, some first)
    else ok (opened1, none)
  else
    let _ ←
      core.fmt.Arguments.from_str (Rust.toStr
        "each party has one row, and all have one length")
    fail panic

/-- [moulin_majority_full::shamir::weight]: loop body 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.weight_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (points : Slice F) (a : F)
  (x : F) (iter : core.ops.range.Range Std.Usize) (above : F) (below : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F × F) (F × F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some k =>
    let b ← Slice.index_usize points k
    let b1 ← fieldScalarInst.corecmpPartialEqInst.ne b a
    if b1
    then
      let t ← fieldScalarInst.coreopsarithSubInst.sub x b
      let above1 ← fieldScalarInst.coreopsarithMulInst.mul above t
      let t1 ← fieldScalarInst.coreopsarithSubInst.sub a b
      let below1 ← fieldScalarInst.coreopsarithMulInst.mul below t1
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [moulin_majority_full::shamir::weight]: loop 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.weight_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (points : Slice F) (a : F) 
  (x : F) (above : F) (below : F) :
  Result (F × F)
  := do
  loop
    (fun (iter1, above1, below1) => shamir.weight_loop.body fieldScalarInst
      points a x iter1 above1 below1)
    (iter, above, below)

/-- [moulin_majority_full::shamir::weight]:
    Source: 'moulin/majority-full/src/shamir.rs' -/
def _root_.moulin_majority_full.shamir.weight
  {F : Type} (fieldScalarInst : field.Scalar F) (points : Slice F) (a : F)
  (x : F) :
  Result F
  := do
  let above ← fieldScalarInst.ONE
  let below ← fieldScalarInst.ONE
  let i := Slice.len points
  let (above1, below1) ←
    shamir.weight_loop fieldScalarInst { start := 0#usize, «end» := i } points
      a x above below
  let t ← fieldScalarInst.inv below1
  fieldScalarInst.coreopsarithMulInst.mul above1 t

/-- [moulin_majority_full::shamir::lagrange]: loop body 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.lagrange_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (points : Slice F) (x : F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let t ← Slice.index_usize points k
    let t1 ← shamir.weight fieldScalarInst points t x
    let out1 ← alloc.vec.Vec.push out t1
    ok (cont (iter1, out1))

/-- [moulin_majority_full::shamir::lagrange]: loop 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.lagrange_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (points : Slice F) (x : F)
  (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => shamir.lagrange_loop.body fieldScalarInst points x
      iter1 out1)
    (iter, out)

/-- [moulin_majority_full::shamir::lagrange]:
    Source: 'moulin/majority-full/src/shamir.rs' -/
def _root_.moulin_majority_full.shamir.lagrange
  {F : Type} (fieldScalarInst : field.Scalar F) (points : Slice F) (x : F) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len points
  let out := alloc.vec.Vec.with_capacity F i
  let i1 := Slice.len points
  shamir.lagrange_loop fieldScalarInst { start := 0#usize, «end» := i1 } points
    x out

/-- [moulin_majority_full::shamir::numbers]: loop body 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.numbers_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (parties : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize parties i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let t ← fieldScalarInst.small i2
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [moulin_majority_full::shamir::numbers]: loop 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.numbers_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => shamir.numbers_loop.body fieldScalarInst parties
      iter1 out1)
    (iter, out)

/-- [moulin_majority_full::shamir::numbers]:
    Source: 'moulin/majority-full/src/shamir.rs' -/
def _root_.moulin_majority_full.shamir.numbers
  {F : Type} (fieldScalarInst : field.Scalar F) (parties : Slice Std.U8) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len parties
  let out := alloc.vec.Vec.with_capacity F i
  let i1 := Slice.len parties
  shamir.numbers_loop fieldScalarInst { start := 0#usize, «end» := i1 } parties
    out

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::new]: loop body 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.Fit.new_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (points : alloc.vec.Vec F)
  (base : Slice F) (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some k =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) points k
    let v ← shamir.lagrange fieldScalarInst base t
    let weights1 ← alloc.vec.Vec.push weights v
    ok (cont (iter1, weights1))

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::new]: loop 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.Fit.new_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) (points : alloc.vec.Vec F)
  (base : Slice F) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, weights1) => shamir.Fit.new_loop.body fieldScalarInst points
      base iter1 weights1)
    (iter, weights)

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::new]:
    Source: 'moulin/majority-full/src/shamir.rs' -/
def _root_.moulin_majority_full.shamir.Fit.new
  {F : Type} (fieldScalarInst : field.Scalar F) (parties : Slice Std.U8)
  (degree : Std.Usize) (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (shamir.Fit F)
  := do
  let points ← shamir.numbers fieldScalarInst parties
  let opens := alloc.vec.Vec.len weights
  let i ← degree + 1#usize
  let base ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice F) points
      { «end» := i }
  let i1 ← degree + 1#usize
  let i2 := alloc.vec.Vec.len points
  let weights1 ←
    shamir.Fit.new_loop fieldScalarInst { start := i1, «end» := i2 } weights
      points base
  let i3 := Slice.len parties
  ok { parties := i3, weights := weights1, opens }

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::at_zero]:
    Source: 'moulin/majority-full/src/shamir.rs' -/
def _root_.moulin_majority_full.shamir.Fit.at_zero
  {F : Type} (fieldScalarInst : field.Scalar F) (parties : Slice Std.U8)
  (degree : Std.Usize) :
  Result (shamir.Fit F)
  := do
  let weights := alloc.vec.Vec.with_capacity (alloc.vec.Vec F) 1#usize
  let i ← degree + 1#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) parties { «end» := i }
  let v ← shamir.numbers fieldScalarInst s
  let s1 := alloc.vec.Vec.deref v
  let t ← fieldScalarInst.ZERO
  let v1 ← shamir.lagrange fieldScalarInst s1 t
  let weights1 ← alloc.vec.Vec.push weights v1
  shamir.Fit.new fieldScalarInst parties degree weights1

/-- [moulin_majority_full::shamir::groups]:
    Source: 'moulin/majority-full/src/shamir.rs' -/
def _root_.moulin_majority_full.shamir.groups
  (count : Std.Usize) (degree : Std.Usize) : Result Std.Usize := do
  let size ← degree + 1#usize
  let i ← count / size
  let i1 ← count % size
  let i2 ← if i1 = 0#usize
           then ok 0#usize
           else ok 1#usize
  i + i2

/-- [moulin_majority_full::shamir::powers]: loop body 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.powers_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (x : F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) (power : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    F) (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let out1 ← alloc.vec.Vec.push out power
    let power1 ← fieldScalarInst.coreopsarithMulInst.mul power x
    ok (cont (iter1, out1, power1))

/-- [moulin_majority_full::shamir::powers]: loop 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.powers_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (x : F) (out : alloc.vec.Vec F)
  (power : F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1, power1) => shamir.powers_loop.body fieldScalarInst x
      iter1 out1 power1)
    (iter, out, power)

/-- [moulin_majority_full::shamir::powers]:
    Source: 'moulin/majority-full/src/shamir.rs' -/
def _root_.moulin_majority_full.shamir.powers
  {F : Type} (fieldScalarInst : field.Scalar F) (x : F) (count : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let out := alloc.vec.Vec.with_capacity F count
  let power ← fieldScalarInst.ONE
  shamir.powers_loop fieldScalarInst { start := 0#usize, «end» := count } x out
    power

/-- [moulin_majority_full::shamir::symbols]: loop body 1:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.symbols_loop0_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (values : Slice F)
  (size : Std.Usize) (powers : alloc.vec.Vec F)
  (iter : core.ops.range.Range Std.Usize)
  (rows : secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F))) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some g =>
    let i := Slice.len values
    let i1 ← size * g
    let i2 ← i - i1
    let last ←
      if i2 < size
      then ok (Slice.len values)
      else do
           let i3 ← size * g
           i3 + size
    let i3 ← size * g
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        F) values { start := i3, «end» := last }
    let s1 := alloc.vec.Vec.deref powers
    let t ← shamir.weigh fieldScalarInst s s1
    let rows1 ←
      secret.SecretVec.push fieldScalarInst.zeroizeDefaultIsZeroesInst rows t
    ok (cont (iter1, rows1))

/-- [moulin_majority_full::shamir::symbols]: loop 1:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.symbols_loop0_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (values : Slice F) (size : Std.Usize)
  (rows : secret.Secret (alloc.vec.Vec F)) (powers : alloc.vec.Vec F) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, rows1) => shamir.symbols_loop0_loop0.body fieldScalarInst
      values size powers iter1 rows1)
    (iter, rows)

/-- [moulin_majority_full::shamir::symbols]: loop body 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.symbols_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (values : Slice F)
  (parties : Slice Std.U8) (size : Std.Usize) (length : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F))) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let i ← Slice.index_usize parties j
    let i1 ← lift (UScalar.hcast .I64 i)
    let t ← fieldScalarInst.small i1
    let powers ← shamir.powers fieldScalarInst t size
    let rows1 ←
      shamir.symbols_loop0_loop0 fieldScalarInst
        { start := 0#usize, «end» := length } values size rows powers
    ok (cont (iter1, rows1))

/-- [moulin_majority_full::shamir::symbols]: loop 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.symbols_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (values : Slice F)
  (parties : Slice Std.U8) (size : Std.Usize) (length : Std.Usize)
  (rows : secret.Secret (alloc.vec.Vec F)) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, rows1) => shamir.symbols_loop0.body fieldScalarInst values
      parties size length iter1 rows1)
    (iter, rows)

/-- [moulin_majority_full::shamir::symbols]:
    Source: 'moulin/majority-full/src/shamir.rs' -/
def _root_.moulin_majority_full.shamir.symbols
  {F : Type} (fieldScalarInst : field.Scalar F) (values : Slice F)
  (parties : Slice Std.U8) (degree : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let size ← degree + 1#usize
  let i := Slice.len values
  let length ← shamir.groups i degree
  let i1 := Slice.len parties
  let i2 ← i1 * length
  let v := alloc.vec.Vec.with_capacity F i2
  let rows ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let i3 := Slice.len parties
  shamir.symbols_loop0 fieldScalarInst { start := 0#usize, «end» := i3 } values
    parties size length rows

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::open]:
    Source: 'moulin/majority-full/src/shamir.rs' -/
def _root_.moulin_majority_full.shamir.Fit.open
  {F : Type} (fieldScalarInst : field.Scalar F) (self : shamir.Fit F)
  (rows : Slice F) :
  Result (Option (alloc.vec.Vec F))
  := do
  let (opened, misfit) ← shamir.Fit.read fieldScalarInst self rows
  let b := core.option.Option.is_none misfit
  if b
  then ok (some opened)
  else ok none

/-- [moulin_majority_full::shamir::product]: loop body 1:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.product_loop0_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (points : Slice F)
  (k : Std.Usize) (all : alloc.vec.Vec F) (c : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec F) × Std.Usize) (alloc.vec.Vec F))
  := do
  if c > 0#usize
  then
    let i ← c - 1#usize
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) all i
    let t1 ← Slice.index_usize points k
    let t2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) all c
    let t3 ← fieldScalarInst.coreopsarithMulInst.mul t1 t2
    let t4 ← fieldScalarInst.coreopsarithSubInst.sub t t3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) all c
    let c1 ← c - 1#usize
    let all1 := index_mut_back t4
    ok (cont (all1, c1))
  else ok (done all)

/-- [moulin_majority_full::shamir::product]: loop 1:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.product_loop0_loop0
  {F : Type} (fieldScalarInst : field.Scalar F) (points : Slice F)
  (all : alloc.vec.Vec F) (k : Std.Usize) (c : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (all1, c1) => shamir.product_loop0_loop0.body fieldScalarInst points k
      all1 c1)
    (all, c)

/-- [moulin_majority_full::shamir::product]: loop body 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.product_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (points : Slice F)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    let top := alloc.vec.Vec.len all
    let i ← top - 1#usize
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) all i
    let all1 ← alloc.vec.Vec.push all t
    let c ← top - 1#usize
    let all2 ← shamir.product_loop0_loop0 fieldScalarInst points all1 k c
    let t1 ← Slice.index_usize points k
    let t2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) all2
        0#usize
    let t3 ← fieldScalarInst.coreopsarithMulInst.mul t1 t2
    let t4 ← fieldScalarInst.ZERO
    let t5 ← fieldScalarInst.coreopsarithSubInst.sub t4 t3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) all2
        0#usize
    let all3 := index_mut_back t5
    ok (cont (iter1, all3))

/-- [moulin_majority_full::shamir::product]: loop 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.product_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (points : Slice F)
  (all : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, all1) => shamir.product_loop0.body fieldScalarInst points
      iter1 all1)
    (iter, all)

/-- [moulin_majority_full::shamir::product]:
    Source: 'moulin/majority-full/src/shamir.rs' -/
def _root_.moulin_majority_full.shamir.product
  {F : Type} (fieldScalarInst : field.Scalar F) (points : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len points
  let i1 ← i + 1#usize
  let all := alloc.vec.Vec.with_capacity F i1
  let t ← fieldScalarInst.ONE
  let all1 ← alloc.vec.Vec.push all t
  let i2 := Slice.len points
  shamir.product_loop0 fieldScalarInst { start := 0#usize, «end» := i2 } points
    all1

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::coefficients]: loop body 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.Fit.coefficients_loop0.body
  {F : Type} (base : alloc.vec.Vec F) (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some _ =>
    let i := alloc.vec.Vec.len base
    let v := alloc.vec.Vec.with_capacity F i
    let weights1 ← alloc.vec.Vec.push weights v
    ok (cont (iter1, weights1))

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::coefficients]: loop 0:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.Fit.coefficients_loop0
  {F : Type} (iter : core.ops.range.Range Std.Usize) (base : alloc.vec.Vec F)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, weights1) => shamir.Fit.coefficients_loop0.body base iter1
      weights1)
    (iter, weights)

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::coefficients]: loop body 2:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.Fit.coefficients_loop1_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (base : alloc.vec.Vec F)
  (a : F) (iter : core.ops.range.Range Std.Usize) (below : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some m =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) base m
    let b ← fieldScalarInst.corecmpPartialEqInst.ne t a
    if b
    then
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) base m
      let t2 ← fieldScalarInst.coreopsarithSubInst.sub a t1
      let below1 ← fieldScalarInst.coreopsarithMulInst.mul below t2
      ok (cont (iter1, below1))
    else ok (cont (iter1, below))

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::coefficients]: loop 2:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.Fit.coefficients_loop1_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (base : alloc.vec.Vec F) (a : F)
  (below : F) :
  Result F
  := do
  loop
    (fun (iter1, below1) => shamir.Fit.coefficients_loop1_loop0.body
      fieldScalarInst base a iter1 below1)
    (iter, below)

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::coefficients]: loop body 3:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.Fit.coefficients_loop1_loop1.body
  {F : Type} (fieldScalarInst : field.Scalar F) (all : alloc.vec.Vec F) 
  (a : F) («over» : F) (weights : alloc.vec.Vec (alloc.vec.Vec F)) (quotient : F)
  (c : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (alloc.vec.Vec F)) × F × Std.Usize)
    (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  if c > 0#usize
  then
    let c1 ← c - 1#usize
    let i ← c1 + 1#usize
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) all i
    let t1 ← fieldScalarInst.coreopsarithMulInst.mul a quotient
    let quotient1 ← fieldScalarInst.coreopsarithAddInst.add t t1
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec F)) weights c1
    let t2 ← fieldScalarInst.coreopsarithMulInst.mul quotient1 «over»
    let v1 ← alloc.vec.Vec.push v t2
    let weights1 := index_mut_back v1
    ok (cont (weights1, quotient1, c1))
  else ok (done weights)

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::coefficients]: loop 3:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.Fit.coefficients_loop1_loop1
  {F : Type} (fieldScalarInst : field.Scalar F) (all : alloc.vec.Vec F)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) (a : F) (quotient : F) 
  («over» : F) (c : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (weights1, quotient1, c1) => shamir.Fit.coefficients_loop1_loop1.body
      fieldScalarInst all a «over» weights1 quotient1 c1)
    (weights, quotient, c)

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::coefficients]: loop body 1:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.shamir.Fit.coefficients_loop1.body
  {F : Type} (fieldScalarInst : field.Scalar F) (degree : Std.Usize)
  (base : alloc.vec.Vec F) (all : alloc.vec.Vec F)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some k =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) base k
    let below ← fieldScalarInst.ONE
    let quotient ← fieldScalarInst.ZERO
    let i := alloc.vec.Vec.len base
    let below1 ←
      shamir.Fit.coefficients_loop1_loop0 fieldScalarInst
        { start := 0#usize, «end» := i } base a below
    let «over» ← fieldScalarInst.inv below1
    let c ← degree + 1#usize
    let weights1 ←
      shamir.Fit.coefficients_loop1_loop1 fieldScalarInst all weights a
        quotient «over» c
    ok (cont (iter1, weights1))

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::coefficients]: loop 1:
    Source: 'moulin/majority-full/src/shamir.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.shamir.Fit.coefficients_loop1
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (degree : Std.Usize)
  (base : alloc.vec.Vec F) (all : alloc.vec.Vec F)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, weights1) => shamir.Fit.coefficients_loop1.body
      fieldScalarInst degree base all iter1 weights1)
    (iter, weights)

/-- [moulin_majority_full::shamir::{moulin_majority_full::shamir::Fit<F>}::coefficients]:
    Source: 'moulin/majority-full/src/shamir.rs' -/
def _root_.moulin_majority_full.shamir.Fit.coefficients
  {F : Type} (fieldScalarInst : field.Scalar F) (parties : Slice Std.U8)
  (degree : Std.Usize) :
  Result (shamir.Fit F)
  := do
  let i ← degree + 1#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) parties { «end» := i }
  let base ← shamir.numbers fieldScalarInst s
  let s1 := alloc.vec.Vec.deref base
  let all ← shamir.product fieldScalarInst s1
  let i1 ← degree + 1#usize
  let weights := alloc.vec.Vec.with_capacity (alloc.vec.Vec F) i1
  let i2 ← degree + 1#usize
  let weights1 ←
    shamir.Fit.coefficients_loop0 { start := 0#usize, «end» := i2 } base
      weights
  let i3 := alloc.vec.Vec.len base
  let weights2 ←
    shamir.Fit.coefficients_loop1 fieldScalarInst
      { start := 0#usize, «end» := i3 } degree base all weights1
  shamir.Fit.new fieldScalarInst parties degree weights2

end moulin_majority_full
