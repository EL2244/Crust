-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Shamir
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.PackedCover
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::cover::cover]: loop body 0:
    Source: 'moulin/majority-full/src/packed/cover.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.cover.cover_loop0.body
  (dealers : Slice Std.U8) (dealer : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done me)
  | some i =>
    let i1 ← Slice.index_usize dealers i
    if i1 = dealer
    then ok (cont (iter1, i))
    else ok (cont (iter1, me))

/-- [moulin_majority_full::packed::cover::cover]: loop 0:
    Source: 'moulin/majority-full/src/packed/cover.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.cover.cover_loop0
  (iter : core.ops.range.Range Std.Usize) (dealers : Slice Std.U8)
  (dealer : Std.U8) (me : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, me1) => packed.cover.cover_loop0.body dealers dealer iter1
      me1)
    (iter, me)

/-- [moulin_majority_full::packed::cover::cover]: loop body 2:
    Source: 'moulin/majority-full/src/packed/cover.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.cover.cover_loop1_loop0.body
  {F : Type} (me : Std.Usize) (all : alloc.vec.Vec F)
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    if i != me
    then
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) all i
      let row1 ← alloc.vec.Vec.push row t
      ok (cont (iter1, row1))
    else ok (cont (iter1, row))

/-- [moulin_majority_full::packed::cover::cover]: loop 2:
    Source: 'moulin/majority-full/src/packed/cover.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.cover.cover_loop1_loop0
  {F : Type} (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (all : alloc.vec.Vec F) (row : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, row1) => packed.cover.cover_loop1_loop0.body me all iter1
      row1)
    (iter, row)

/-- [moulin_majority_full::packed::cover::cover]: loop body 1:
    Source: 'moulin/majority-full/src/packed/cover.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.cover.cover_loop1.body
  {F : Type} (fieldScalarInst : field.Scalar F) (slots : Slice F)
  (m : Std.Usize) (me : Std.Usize) (points : alloc.vec.Vec F)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) (mine : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F)) × (alloc.vec.Vec F)) ((alloc.vec.Vec (alloc.vec.Vec F))
    × (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (weights, mine))
  | some s =>
    let s1 := alloc.vec.Vec.deref points
    let t ← Slice.index_usize slots s
    let all ← shamir.lagrange fieldScalarInst s1 t
    let i ← m - 1#usize
    let row := alloc.vec.Vec.with_capacity F i
    let row1 ←
      packed.cover.cover_loop1_loop0 { start := 0#usize, «end» := m } me all
        row
    let weights1 ← alloc.vec.Vec.push weights row1
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) all me
    let mine1 ← alloc.vec.Vec.push mine t1
    ok (cont (iter1, weights1, mine1))

/-- [moulin_majority_full::packed::cover::cover]: loop 1:
    Source: 'moulin/majority-full/src/packed/cover.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.cover.cover_loop1
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (slots : Slice F) (m : Std.Usize)
  (me : Std.Usize) (points : alloc.vec.Vec F)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) (mine : alloc.vec.Vec F) :
  Result ((alloc.vec.Vec (alloc.vec.Vec F)) × (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, weights1, mine1) => packed.cover.cover_loop1.body
      fieldScalarInst slots m me points iter1 weights1 mine1)
    (iter, weights, mine)

/-- [moulin_majority_full::packed::cover::cover]: loop body 4:
    Source: 'moulin/majority-full/src/packed/cover.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.cover.cover_loop2_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (ties : Slice F)
  (k : Std.Usize) (mine : alloc.vec.Vec F)
  (parts : secret.Secret (alloc.vec.Vec F))
  (own : secret.Secret (alloc.vec.Vec F)) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (told : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done told)
  | some s =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) parts
    let i ← k * g
    let i1 ← i + s
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v i1
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) mine s
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) own
    let t2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v1 g
    let t3 ← fieldScalarInst.coreopsarithMulInst.mul t1 t2
    let t4 ← fieldScalarInst.coreopsarithAddInst.add t t3
    let i2 ← k * g
    let i3 ← i2 + s
    let t5 ← Slice.index_usize ties i3
    let t6 ← fieldScalarInst.coreopsarithSubInst.sub t4 t5
    let i4 ← k - 1#usize
    let i5 ← i4 * g
    let i6 ← i5 + s
    let i7 ← i6 - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) told i7
    let told1 := index_mut_back t6
    ok (cont (iter1, told1))

/-- [moulin_majority_full::packed::cover::cover]: loop 4:
    Source: 'moulin/majority-full/src/packed/cover.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.cover.cover_loop2_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (ties : Slice F) (k : Std.Usize)
  (mine : alloc.vec.Vec F) (parts : secret.Secret (alloc.vec.Vec F))
  (own : secret.Secret (alloc.vec.Vec F)) (told : alloc.vec.Vec F)
  (g : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, told1) => packed.cover.cover_loop2_loop0.body fieldScalarInst
      ties k mine parts own g iter1 told1)
    (iter, told)

/-- [moulin_majority_full::packed::cover::cover]: loop body 3:
    Source: 'moulin/majority-full/src/packed/cover.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.cover.cover_loop2.body
  {F : Type} (fieldScalarInst : field.Scalar F) (ties : Slice F)
  (k : Std.Usize) (mine : alloc.vec.Vec F)
  (parts : secret.Secret (alloc.vec.Vec F)) («over» : F)
  (iter : core.ops.range.Range Std.Usize)
  (own : secret.Secret (alloc.vec.Vec F)) (told : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F)) × (alloc.vec.Vec F)) ((secret.Secret (alloc.vec.Vec F))
    × (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (own, told))
  | some g =>
    let i ← k * g
    let t ← Slice.index_usize ties i
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) parts
    let i1 ← k * g
    let t1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v i1
    let t2 ← fieldScalarInst.coreopsarithSubInst.sub t t1
    let t3 ← fieldScalarInst.coreopsarithMulInst.mul «over» t2
    let (v1, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) own
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) v1 g
    let v2 := index_mut_back t3
    let own1 := deref_mut_back v2
    let told1 ←
      packed.cover.cover_loop2_loop0 fieldScalarInst
        { start := 1#usize, «end» := k } ties k mine parts own1 told g
    ok (cont (iter1, own1, told1))

/-- [moulin_majority_full::packed::cover::cover]: loop 3:
    Source: 'moulin/majority-full/src/packed/cover.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.cover.cover_loop2
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (ties : Slice F) (k : Std.Usize)
  (mine : alloc.vec.Vec F) (parts : secret.Secret (alloc.vec.Vec F)) 
  («over» : F) (own : secret.Secret (alloc.vec.Vec F)) (told : alloc.vec.Vec F) :
  Result ((secret.Secret (alloc.vec.Vec F)) × (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, own1, told1) => packed.cover.cover_loop2.body fieldScalarInst
      ties k mine parts «over» iter1 own1 told1)
    (iter, own, told)

/-- [moulin_majority_full::packed::cover::cover]:
    Source: 'moulin/majority-full/src/packed/cover.rs' -/
def _root_.moulin_majority_full.packed.cover.cover
  {F : Type} (fieldScalarInst : field.Scalar F) (dealers : Slice Std.U8)
  (dealer : Std.U8) (streams : Slice F) (ties : Slice F) (slots : Slice F) :
  Result (packed.cover.Covered F)
  := do
  let m := Slice.len dealers
  let k := Slice.len slots
  let me ←
    packed.cover.cover_loop0 { start := 0#usize, «end» := m } dealers dealer m
  if me = m
  then
    let s ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new F)
    ok { own := s, told := (alloc.vec.Vec.new F) }
  else
    if k = 0#usize
    then
      let s ←
        secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          fieldScalarInst.zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new F)
      ok { own := s, told := (alloc.vec.Vec.new F) }
    else
      let i := Slice.len ties
      let dealings ← i / k
      let points ← shamir.numbers fieldScalarInst dealers
      let weights := alloc.vec.Vec.with_capacity (alloc.vec.Vec F) k
      let mine := alloc.vec.Vec.with_capacity F k
      let (weights1, mine1) ←
        packed.cover.cover_loop1 fieldScalarInst
          { start := 0#usize, «end» := k } slots m me points weights mine
      let i1 ← k * dealings
      let t ← fieldScalarInst.ZERO
      let v ←
        alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t i1
      let parts ←
        secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          fieldScalarInst.zeroizeDefaultIsZeroesInst) v
      let i2 ← m - 1#usize
      let i3 ← i2 * dealings
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice F) streams
          { «end» := i3 }
      let s1 := alloc.vec.Vec.deref weights1
      let (v1, deref_mut_back) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          fieldScalarInst.zeroizeDefaultIsZeroesInst) parts
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let s3 ←
        shamir.mix fieldScalarInst s dealings s1 s2
          (Array.make 2#usize [ k, 1#usize ])
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) mine1
          0#usize
      let «over» ← fieldScalarInst.inv t1
      let t2 ← fieldScalarInst.ZERO
      let v2 ←
        alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t2
          dealings
      let own ←
        secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          fieldScalarInst.zeroizeDefaultIsZeroesInst) v2
      let i4 ← k - 1#usize
      let i5 ← i4 * dealings
      let t3 ← fieldScalarInst.ZERO
      let told ←
        alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t3 i5
      let v3 := deref_mut_back1 s3
      let parts1 := deref_mut_back v3
      let (own1, told1) ←
        packed.cover.cover_loop2 fieldScalarInst
          { start := 0#usize, «end» := dealings } ties k mine1 parts1 «over» own
          told
      ok { own := own1, told := told1 }

end moulin_majority_full
