-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.Channel
import Rust.MoulinMajority.Funs.Deal
import Rust.MoulinMajority.Funs.Group
import Rust.MoulinMajority.Funs.PackedLayout
import Rust.MoulinMajority.Funs.Rounding
import Rust.MoulinMajority.Funs.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::new]:
    Source: 'moulin/majority/src/packed/desk.rs' -/
def _root_.moulin_majority.packed.desk.Desk.new
  (task : committee.Task) : Result packed.desk.Desk := do
  let layout ←
    if task.group.k = 0#usize
    then ok none
    else do
         let l ← packed.layout.Layout.of task
         ok (some l)
  ok
    {
      layout,
      covers := (alloc.vec.Vec.new moulin_core.field.Fp),
      nonces := (alloc.vec.Vec.new moulin_core.field.Fq)
    }

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::plus_nonce]: loop body 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.Desk.plus_nonce_loop.body
  (v : alloc.vec.Vec moulin_core.field.Fq) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fq)) (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) out g
    let i1 ← moulin_core.dist.COORDINATES * i
    let i2 ← i1 + g
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v i2
    let f2 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) out g
    let out1 := index_mut_back f2
    ok (cont (iter1, out1))

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::plus_nonce]: loop 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.Desk.plus_nonce_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fq) (i : Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fq) :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  loop
    (fun (iter1, out1) => packed.desk.Desk.plus_nonce_loop.body v i iter1 out1)
    (iter, out)

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::plus_nonce]:
    Source: 'moulin/majority/src/packed/desk.rs' -/
def _root_.moulin_majority.packed.desk.Desk.plus_nonce
  (self : packed.desk.Desk) (i : Std.Usize) (x : Slice moulin_core.field.Fq) :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  let out ←
    alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone x
  let b ← alloc.vec.Vec.is_empty Global self.nonces
  let i1 ← if b
           then ok 0#usize
           else ok (alloc.vec.Vec.len out)
  packed.desk.Desk.plus_nonce_loop { start := 0#usize, «end» := i1 }
    self.nonces i out

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::round_nonces]: loop body 1:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.Desk.round_nonces_loop0_loop0.body
  (l : packed.layout.Layout) (values : Slice moulin_core.field.Fp)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (y : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (packed.layout.Layout × (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (l, y))
  | some g =>
    let a ← packed.layout.Layout.coordinate l i g
    let p ← Array.index_usize a 0#usize
    let s ← Array.index_usize a 1#usize
    let i1 ← l.k * p
    let i2 ← i1 + s
    let f ← Slice.index_usize values i2
    let y1 ← alloc.vec.Vec.push y f
    ok (cont (iter1, y1))

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::round_nonces]: loop 1:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.Desk.round_nonces_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (l : packed.layout.Layout)
  (values : Slice moulin_core.field.Fp) (i : Std.Usize)
  (y : alloc.vec.Vec moulin_core.field.Fp) :
  Result (packed.layout.Layout × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, y1) => packed.desk.Desk.round_nonces_loop0_loop0.body l values
      i iter1 y1)
    (iter, y)

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::round_nonces]: loop body 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.Desk.round_nonces_loop0.body
  (p : moulin_core.params.Params) (values : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (self : packed.desk.Desk)
  (l : packed.layout.Layout) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.desk.Desk ×
    packed.layout.Layout) packed.desk.Desk)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let y :=
      alloc.vec.Vec.with_capacity moulin_core.field.Fp
        moulin_core.dist.COORDINATES
    let (l1, y1) ←
      packed.desk.Desk.round_nonces_loop0_loop0
        { start := 0#usize, «end» := moulin_core.dist.COORDINATES } l values i
        y
    let s := alloc.vec.Vec.deref y1
    let a := Array.repeat 2816#usize 0#i64
    let s1 ← lift (Array.to_slice a)
    let s2 ← rounding.rounded p s s1
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
    let s3 := alloc.vec.Vec.deref v
    let v1 ←
      alloc.vec.Vec.extend_from_slice moulin_core.field.Fq.Insts.CoreCloneClone
        self.nonces s3
    ok (cont (iter1, { self with nonces := v1 }, l1))

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::round_nonces]: loop 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.Desk.round_nonces_loop0
  (iter : core.ops.range.Range Std.Usize) (self : packed.desk.Desk)
  (p : moulin_core.params.Params) (l : packed.layout.Layout)
  (values : Slice moulin_core.field.Fp) :
  Result packed.desk.Desk
  := do
  loop
    (fun (iter1, self1, l1) => packed.desk.Desk.round_nonces_loop0.body p
      values iter1 self1 l1)
    (iter, self, l)

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::round_nonces]:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[reducible]
def _root_.moulin_majority.packed.desk.Desk.round_nonces
  (self : packed.desk.Desk) (e : prepare.Early) (l : packed.layout.Layout)
  (values : Slice moulin_core.field.Fp) :
  Result packed.desk.Desk
  := do
  packed.desk.Desk.round_nonces_loop0
    { start := 0#usize, «end» := e.task.attempts } self e.params l values

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::read]: loop body 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.Desk.read_loop0.body
  (n : Std.Usize) (messages : Slice wire.Cut)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let c ← Slice.index_usize messages i
    let i1 ← if n = 7#usize
             then ok 2#usize
             else ok 0#usize
    let s ← wire.Cut.at c i1
    let rows1 ←
      moulin_core.pack.read_into
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s rows
    ok (cont (iter1, rows1))

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::read]: loop 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.Desk.read_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (messages : Slice wire.Cut) (rows : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, rows1) => packed.desk.Desk.read_loop0.body n messages iter1
      rows1)
    (iter, rows)

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::read]: loop body 2:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.Desk.read_loop1_loop0.body
  (self : packed.desk.Desk) (i : Std.Usize) (i1 : Std.Usize) (j : Std.Usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (packed.desk.Desk × (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, values))
  | some s =>
    let i2 ← i * j
    let i3 ← i2 + s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) values i3
    let i4 ← s - 1#usize
    let i5 ← i1 * i4
    let i6 ← «at» + i5
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) self.covers i6
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let i7 ← i * j
    let i8 ← i7 + s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) values i8
    let values1 := index_mut_back f2
    ok (cont (iter1, values1))

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::read]: loop 2:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.Desk.read_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : packed.desk.Desk)
  (i : Std.Usize) (i1 : Std.Usize)
  (values : alloc.vec.Vec moulin_core.field.Fp) (j : Std.Usize)
  («at» : Std.Usize) :
  Result (packed.desk.Desk × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, values1) => packed.desk.Desk.read_loop1_loop0.body self i i1 j
      «at» iter1 values1)
    (iter, values)

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::read]: loop body 1:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.Desk.read_loop1.body
  (a : rounding.Audit) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (i9 : Std.Usize)
  (a1 : Array Std.Usize 2#usize) (a2 : Array Std.Usize 3#usize) (n : Std.Usize)
  (start : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : packed.desk.Desk) (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.desk.Desk ×
    (alloc.vec.Vec moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some j =>
    let s := alloc.vec.Vec.deref a.live
    let cover ←
      packed.layout.Layout.cover_of
        {
          k := i,
          d := i1,
          c := i2,
          groups := i3,
          b := i4,
          width := i5,
          roots := i6,
          mixing := i7,
          tied := i8,
          candidates := i9,
          pieces := a1,
          counts := a2
        } s n start j
    let i10 ← i - 1#usize
    let i11 ← i5 * i10
    let i12 ← cover / i5
    let i13 ← i11 * i12
    let i14 ← cover % i5
    let «at» ← i13 + i14
    let (self1, values1) ←
      packed.desk.Desk.read_loop1_loop0 { start := 1#usize, «end» := i } self i
        i5 values j «at»
    ok (cont (iter1, self1, values1))

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::read]: loop 1:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.Desk.read_loop1
  (iter : core.ops.range.Range Std.Usize) (self : packed.desk.Desk)
  (a : rounding.Audit) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (i9 : Std.Usize)
  (a1 : Array Std.Usize 2#usize) (a2 : Array Std.Usize 3#usize) (n : Std.Usize)
  (start : Std.Usize) (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, self1, values1) => packed.desk.Desk.read_loop1.body a i i1 i2
      i3 i4 i5 i6 i7 i8 i9 a1 a2 n start iter1 self1 values1)
    (iter, self, values)

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::read]:
    Source: 'moulin/majority/src/packed/desk.rs' -/
def _root_.moulin_majority.packed.desk.Desk.read
  (self : packed.desk.Desk) (e : prepare.Early) (l : packed.layout.Layout)
  (n : Std.Usize) (messages : Slice wire.Cut) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  let count ← packed.layout.Layout.shown l n
  let start ← packed.layout.Layout.start l n
  let i := Slice.len messages
  let rows ←
    packed.desk.Desk.read_loop0 { start := 0#usize, «end» := i } n messages
      (alloc.vec.Vec.new moulin_core.field.Fp)
  let s := alloc.vec.Vec.deref e.ch.group.old
  let nodes ←
    moulin_core.shamir.numbers
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
  let i1 ← l.k * count
  let values ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i1
  let s1 := alloc.vec.Vec.deref rows
  let s2 := alloc.vec.Vec.deref nodes
  let i2 := alloc.vec.Vec.len nodes
  let v ←
    packed.layout.slots moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      0#usize l.k
  let s3 := alloc.vec.Vec.deref v
  let v1 ←
    packed.layout.weights moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2
      i2 s3
  let s4 := alloc.vec.Vec.deref v1
  let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values)
  let s6 ←
    moulin_core.shamir.mix moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1
      count s4 s5 (Array.make 2#usize [ l.k, 1#usize ])
  let values1 := deref_mut_back s6
  packed.desk.Desk.read_loop1 { start := 0#usize, «end» := count } self 
    e.audit l.k l.d l.c l.groups l.b l.width l.roots l.mixing l.tied
    l.candidates l.pieces l.counts n start values1

/-- [moulin_majority::packed::desk::told]: loop body 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.told_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (forms : Slice (alloc.vec.Vec moulin_core.pack.Vector)) (v : Std.Usize)
  (messages : Slice wire.Cut) (iter : core.ops.range.Range Std.Usize)
  (told : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done told)
  | some i =>
    let v1 ← Slice.index_usize forms i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        moulin_core.pack.Vector) v1 { «end» := v }
    let start ← moulin_core.pack.len s
    let c ← Slice.index_usize messages i
    let s1 ← wire.Cut.at c 0#usize
    let v2 ← Slice.index_usize forms i
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) v2 v
    let i1 ← moulin_core.pack.Vector.len v3
    let i2 ← start + i1
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) s1 { start, «end» := i2 }
    let v4 ← moulin_core.pack.read_values moulin_corefieldScalarInst s2
    let told1 ← alloc.vec.Vec.push told v4
    ok (cont (iter1, told1))

/-- [moulin_majority::packed::desk::told]: loop 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.told_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (forms : Slice (alloc.vec.Vec moulin_core.pack.Vector)) (v : Std.Usize)
  (messages : Slice wire.Cut) (told : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, told1) => packed.desk.told_loop.body
      moulin_corefieldScalarInst forms v messages iter1 told1)
    (iter, told)

/-- [moulin_majority::packed::desk::told]:
    Source: 'moulin/majority/src/packed/desk.rs' -/
def _root_.moulin_majority.packed.desk.told
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (forms : Slice (alloc.vec.Vec moulin_core.pack.Vector)) (v : Std.Usize)
  (messages : Slice wire.Cut) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  let i := Slice.len messages
  let told := alloc.vec.Vec.with_capacity (alloc.vec.Vec F) i
  let i1 := Slice.len messages
  packed.desk.told_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i1 } forms v messages told

/-- [moulin_majority::packed::desk::sums_for]: loop body 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.sums_for_loop0.body
  (j : Std.Usize) (side : alloc.vec.Vec Std.Usize) (open1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (dealings : alloc.vec.Vec Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dealings)
  | some g =>
    let i := alloc.vec.Vec.len side
    let i1 ← packed.layout.rank j g i
    if i1 < open1
    then
      let dealings1 ← alloc.vec.Vec.push dealings g
      ok (cont (iter1, dealings1))
    else ok (cont (iter1, dealings))

/-- [moulin_majority::packed::desk::sums_for]: loop 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.sums_for_loop0
  (iter : core.ops.range.Range Std.Usize) (j : Std.Usize)
  (side : alloc.vec.Vec Std.Usize) (open1 : Std.Usize)
  (dealings : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, dealings1) => packed.desk.sums_for_loop0.body j side open1
      iter1 dealings1)
    (iter, dealings)

/-- [moulin_majority::packed::desk::sums_for]: loop body 2:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.sums_for_loop1_loop0.body
  {F : Type} (j : Std.Usize) (told : Slice (alloc.vec.Vec F))
  (side : alloc.vec.Vec Std.Usize) (open1 : Std.Usize)
  (dealings : alloc.vec.Vec Std.Usize) (i : Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (next : Slice Std.Usize)
  (rows : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.Usize) ×
    (alloc.vec.Vec F)) ((Slice Std.Usize) × (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (next, rows))
  | some n =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        dealings n
    let i2 := alloc.vec.Vec.len side
    let b ← packed.layout.tells «at» j i1 i2 open1
    if b
    then
      let v ← Slice.index_usize told i
      let i3 ← Slice.index_usize next i
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v i3
      let i4 := alloc.vec.Vec.len dealings
      let i5 ← i4 * i
      let i6 ← i5 + n
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) rows
          i6
      let i7 ← Slice.index_usize next i
      let i8 ← i7 + 1#usize
      let s ← Slice.update next i i8
      let rows1 := index_mut_back t
      ok (cont (iter1, s, rows1))
    else ok (cont (iter1, next, rows))

/-- [moulin_majority::packed::desk::sums_for]: loop 2:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.sums_for_loop1_loop0
  {F : Type} (iter : core.ops.range.Range Std.Usize) (j : Std.Usize)
  (told : Slice (alloc.vec.Vec F)) (next : Slice Std.Usize)
  (side : alloc.vec.Vec Std.Usize) (open1 : Std.Usize)
  (dealings : alloc.vec.Vec Std.Usize) (rows : alloc.vec.Vec F) (i : Std.Usize)
  («at» : Std.Usize) :
  Result ((Slice Std.Usize) × (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, next1, rows1) => packed.desk.sums_for_loop1_loop0.body j told
      side open1 dealings i «at» iter1 next1 rows1)
    (iter, next, rows)

/-- [moulin_majority::packed::desk::sums_for]: loop body 1:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.sums_for_loop1.body
  {F : Type} (j : Std.Usize) (told : Slice (alloc.vec.Vec F))
  (side : alloc.vec.Vec Std.Usize) (open1 : Std.Usize)
  (dealings : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (next : Slice Std.Usize) (rows : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.Usize) ×
    (alloc.vec.Vec F)) ((Slice Std.Usize) × (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (next, rows))
  | some i =>
    let s := alloc.vec.Vec.deref side
    let «at» ← group.position s i
    let i1 := alloc.vec.Vec.len dealings
    let (next1, rows1) ←
      packed.desk.sums_for_loop1_loop0 { start := 0#usize, «end» := i1 } j told
        next side open1 dealings rows i «at»
    ok (cont (iter1, next1, rows1))

/-- [moulin_majority::packed::desk::sums_for]: loop 1:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.sums_for_loop1
  {F : Type} (iter : core.ops.range.Range Std.Usize) (j : Std.Usize)
  (told : Slice (alloc.vec.Vec F)) (next : Slice Std.Usize)
  (side : alloc.vec.Vec Std.Usize) (open1 : Std.Usize)
  (dealings : alloc.vec.Vec Std.Usize) (rows : alloc.vec.Vec F) :
  Result ((Slice Std.Usize) × (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, next1, rows1) => packed.desk.sums_for_loop1.body j told side
      open1 dealings iter1 next1 rows1)
    (iter, next, rows)

/-- [moulin_majority::packed::desk::sums_for]:
    Source: 'moulin/majority/src/packed/desk.rs' -/
def _root_.moulin_majority.packed.desk.sums_for
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (group1 : group.Group) (l : packed.layout.Layout) (v : Std.Usize)
  (j : Std.Usize) (told : Slice (alloc.vec.Vec F)) (next : Slice Std.Usize) :
  Result ((alloc.vec.Vec F) × (Slice Std.Usize))
  := do
  let (side, open1) ← packed.layout.Layout.side l group1 v
  let i ← Array.index_usize l.counts v
  let i1 ← deal.per i l.width
  let dealings ←
    packed.desk.sums_for_loop0 { start := 0#usize, «end» := i1 } j side open1
      (alloc.vec.Vec.new Std.Usize)
  let i2 := Slice.len told
  let i3 := alloc.vec.Vec.len dealings
  let i4 ← i2 * i3
  let t ← moulin_corefieldScalarInst.ZERO
  let rows ←
    alloc.vec.from_elem moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst
      t i4
  let i5 := Slice.len told
  let (next1, rows1) ←
    packed.desk.sums_for_loop1 { start := 0#usize, «end» := i5 } j told next
      side open1 dealings rows
  let i6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) side
      j
  let v1 ← packed.layout.Layout.got l group1 2#usize v i6
  let i7 := alloc.vec.Vec.len v1
  let t1 ← moulin_corefieldScalarInst.ZERO
  let out ←
    alloc.vec.from_elem moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst
      t1 i7
  let s := alloc.vec.Vec.deref rows1
  let i8 := alloc.vec.Vec.len dealings
  let s1 := alloc.vec.Vec.deref group1.old
  let v2 ← deal.vandermonde moulin_corefieldScalarInst s1 l.width
  let s2 := alloc.vec.Vec.deref v2
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s4 ←
    moulin_core.shamir.mix moulin_corefieldScalarInst s i8 s2 s3
      (Array.make 2#usize [ l.width, 1#usize ])
  let out1 := deref_mut_back s4
  ok (out1, next1)

/-- [moulin_majority::packed::desk::sums]: loop body 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.sums_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (g : group.Group) (l : packed.layout.Layout) (v : Std.Usize)
  (told : alloc.vec.Vec (alloc.vec.Vec F)) (side : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (given : Slice (alloc.vec.Vec Std.U8)) (next : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8)) × (alloc.vec.Vec Std.Usize)) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done given)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        side j
    let (v1, index_mut_back) ← Slice.index_mut_usize given i
    let s := alloc.vec.Vec.deref told
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut next)
    let (v2, s2) ← packed.desk.sums_for moulin_corefieldScalarInst g l v j s s1
    let s3 := alloc.vec.Vec.deref v2
    let v3 ← moulin_core.pack.write_values moulin_corefieldScalarInst s3
    let s4 := alloc.vec.Vec.deref v3
    let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s4
    let next1 := deref_mut_back s2
    let s5 := index_mut_back v4
    ok (cont (iter1, s5, next1))

/-- [moulin_majority::packed::desk::sums]: loop 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.sums_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (l : packed.layout.Layout) (v : Std.Usize)
  (given : Slice (alloc.vec.Vec Std.U8))
  (told : alloc.vec.Vec (alloc.vec.Vec F)) (side : alloc.vec.Vec Std.Usize)
  (next : alloc.vec.Vec Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, given1, next1) => packed.desk.sums_loop.body
      moulin_corefieldScalarInst g l v told side iter1 given1 next1)
    (iter, given, next)

/-- [moulin_majority::packed::desk::sums]:
    Source: 'moulin/majority/src/packed/desk.rs' -/
def _root_.moulin_majority.packed.desk.sums
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (e : prepare.Early) (l : packed.layout.Layout) (v : Std.Usize)
  (messages : Slice wire.Cut) (given : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let s ← channel.Channel.impl.fields e.ch
  let f ← Slice.index_usize s 0#usize
  let s1 := alloc.vec.Vec.deref f.entry
  let told ← packed.desk.told moulin_corefieldScalarInst s1 v messages
  let (side, _) ← packed.layout.Layout.side l e.ch.group v
  let i := alloc.vec.Vec.len told
  let next ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i
  let i1 := alloc.vec.Vec.len side
  packed.desk.sums_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i1 } e.ch.group l v given told side next

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::deal]: loop body 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.Desk.deal_loop.body
  (told : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.field.Fp)) told i
    let s := alloc.vec.Vec.deref v
    let rows1 ←
      alloc.vec.Vec.extend_from_slice moulin_core.field.Fp.Insts.CoreCloneClone
        rows s
    ok (cont (iter1, rows1))

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::deal]: loop 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.Desk.deal_loop
  (iter : core.ops.range.Range Std.Usize)
  (told : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (rows : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, rows1) => packed.desk.Desk.deal_loop.body told iter1 rows1)
    (iter, rows)

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::deal]:
    Source: 'moulin/majority/src/packed/desk.rs' -/
def _root_.moulin_majority.packed.desk.Desk.deal
  (self : packed.desk.Desk) (e : prepare.Early) (l : packed.layout.Layout)
  (messages : Slice wire.Cut) (given : Slice (alloc.vec.Vec Std.U8)) :
  Result (packed.desk.Desk × (Slice (alloc.vec.Vec Std.U8)))
  := do
  let given1 ←
    packed.desk.sums moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e l
      0#usize messages given
  let given2 ←
    packed.desk.sums moulin_core.field.Fp.Insts.Moulin_coreFieldScalar e l
      1#usize messages given1
  let given3 ←
    packed.desk.sums moulin_core.field.Fq.Insts.Moulin_coreFieldScalar e l
      2#usize messages given2
  let s ← channel.Channel.impl.fields e.ch
  let f ← Slice.index_usize s 0#usize
  let s1 := alloc.vec.Vec.deref f.entry
  let told ←
    packed.desk.told moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1
      3#usize messages
  let i ← l.k - 1#usize
  let i1 ← packed.layout.Layout.coverings l
  let length ← i * i1
  let i2 := alloc.vec.Vec.len told
  let rows ←
    packed.desk.Desk.deal_loop { start := 0#usize, «end» := i2 } told
      (alloc.vec.Vec.new moulin_core.field.Fp)
  let i3 ← l.width * length
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i3
  let s2 := alloc.vec.Vec.deref rows
  let s3 := alloc.vec.Vec.deref e.ch.group.old
  let v1 ←
    deal.vandermonde moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s3
      l.width
  let s4 := alloc.vec.Vec.deref v1
  let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
  let s6 ←
    moulin_core.shamir.mix moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2
      length s4 s5 (Array.make 2#usize [ l.width, 1#usize ])
  let v2 := deref_mut_back s6
  ok ({ self with covers := v2 }, given3)

/-- [moulin_majority::packed::desk::mix_units]: loop body 1:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.mix_units_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (values : Slice moulin_core.field.Fp)
  (u : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (unit : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done unit)
  | some p =>
    let i2 ← i1 * u
    let i3 ← p % i1
    let i4 ← i2 + i3
    let i5 ← i * i4
    let i6 ← p / i1
    let i7 ← i5 + i6
    let f ← Slice.index_usize values i7
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) unit p
    let unit1 := index_mut_back f
    ok (cont (iter1, unit1))

/-- [moulin_majority::packed::desk::mix_units]: loop 1:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.mix_units_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (values : Slice moulin_core.field.Fp)
  (unit : alloc.vec.Vec moulin_core.field.Fp) (u : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, unit1) => packed.desk.mix_units_loop0_loop0.body i i1 values u
      iter1 unit1)
    (iter, unit)

/-- [moulin_majority::packed::desk::mix_units]: loop body 2:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.mix_units_loop0_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (unit : alloc.vec.Vec moulin_core.field.Fp)
  (u : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some p =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) unit p
    let i2 ← i1 * u
    let i3 ← p % i1
    let i4 ← i2 + i3
    let i5 ← i * i4
    let i6 ← p / i1
    let i7 ← i5 + i6
    let s ← Slice.update values i7 f
    ok (cont (iter1, s))

/-- [moulin_majority::packed::desk::mix_units]: loop 2:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.mix_units_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (values : Slice moulin_core.field.Fp)
  (unit : alloc.vec.Vec moulin_core.field.Fp) (u : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, values1) => packed.desk.mix_units_loop0_loop1.body i i1 unit u
      iter1 values1)
    (iter, values)

/-- [moulin_majority::packed::desk::mix_units]: loop body 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.mix_units_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : Slice moulin_core.field.Fp)
  (unit : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp) × (alloc.vec.Vec moulin_core.field.Fp)) (Slice
    moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some u =>
    let i2 := alloc.vec.Vec.len unit
    let unit1 ←
      packed.desk.mix_units_loop0_loop0 { start := 0#usize, «end» := i2 } i i1
        values unit u
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut unit1)
    let s1 ←
      packed.layout.sylvester moulin_core.field.Fp.Insts.CoreMarkerCopy
        moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp
        moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp s
    let unit2 := deref_mut_back s1
    let i3 := alloc.vec.Vec.len unit2
    let values1 ←
      packed.desk.mix_units_loop0_loop1 { start := 0#usize, «end» := i3 } i i1
        values unit2 u
    ok (cont (iter1, values1, unit2))

/-- [moulin_majority::packed::desk::mix_units]: loop 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.mix_units_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (values : Slice moulin_core.field.Fp)
  (unit : alloc.vec.Vec moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, values1, unit1) => packed.desk.mix_units_loop0.body i i1 iter1
      values1 unit1)
    (iter, values, unit)

/-- [moulin_majority::packed::desk::mix_units]:
    Source: 'moulin/majority/src/packed/desk.rs' -/
def _root_.moulin_majority.packed.desk.mix_units
  (l : packed.layout.Layout) (values : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i ← l.c * l.k
  let unit ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i
  let i1 ← l.b / l.c
  packed.desk.mix_units_loop0 { start := 0#usize, «end» := i1 } l.k l.c values
    unit

/-- [moulin_majority::packed::desk::roots]: loop body 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.roots_loop.body
  (squares : Slice moulin_core.field.Fp)
  (inverses : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fp) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp) × Bool) ((alloc.vec.Vec moulin_core.field.Fp) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, all))
  | some n =>
    let all1 : Bool ←
      if all
      then
        do
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.field.Fp) inverses n
        core.cmp.PartialEq.ne.trait_default
          moulin_core.field.Fp.Insts.CoreCmpPartialEqFp f
          moulin_core.field.Fp.ZERO
      else ok false
    let f ← Slice.index_usize squares n
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) inverses n
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let out1 ← alloc.vec.Vec.push out f2
    ok (cont (iter1, out1, all1))

/-- [moulin_majority::packed::desk::roots]: loop 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.roots_loop
  (iter : core.ops.range.Range Std.Usize)
  (squares : Slice moulin_core.field.Fp)
  (inverses : alloc.vec.Vec moulin_core.field.Fp)
  (out : alloc.vec.Vec moulin_core.field.Fp) (all : Bool) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × Bool)
  := do
  loop
    (fun (iter1, out1, all1) => packed.desk.roots_loop.body squares inverses
      iter1 out1 all1)
    (iter, out, all)

/-- [moulin_majority::packed::desk::roots]:
    Source: 'moulin/majority/src/packed/desk.rs' -/
def _root_.moulin_majority.packed.desk.roots
  (squares : Slice moulin_core.field.Fp) :
  Result (Option (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let inverses ← moulin_core.field.Fp.inverse_roots squares
  let i := Slice.len squares
  let i1 ← 2#usize * i
  let out := alloc.vec.Vec.with_capacity moulin_core.field.Fp i1
  let i2 := Slice.len squares
  let (out1, all) ←
    packed.desk.roots_loop { start := 0#usize, «end» := i2 } squares inverses
      out true
  let s := alloc.vec.Vec.deref inverses
  let out2 ←
    alloc.vec.Vec.extend_from_slice moulin_core.field.Fp.Insts.CoreCloneClone
      out1 s
  if all
  then ok (some out2)
  else ok none

/-- [moulin_majority::packed::desk::share]: loop body 1:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.share_loop0_loop0.body
  (m : Std.Usize) (all : alloc.vec.Vec moulin_core.field.Fp)
  («class» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some z =>
    let i ← «class» + z
    let i1 ← i % m
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) all i1
    let nodes1 ← alloc.vec.Vec.push nodes f
    ok (cont (iter1, nodes1))

/-- [moulin_majority::packed::desk::share]: loop 1:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.share_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (all : alloc.vec.Vec moulin_core.field.Fp) («class» : Std.Usize)
  (nodes : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, nodes1) => packed.desk.share_loop0_loop0.body m all «class»
      iter1 nodes1)
    (iter, nodes)

/-- [moulin_majority::packed::desk::share]: loop body 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.share_loop0.body
  (group1 : group.Group) (count : Std.Usize) (m : Std.Usize)
  (all : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (table : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)))) (group.Group ×
    (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (group1, table))
  | some «class» =>
    let nodes ←
      packed.layout.slots moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        0#usize count
    let nodes1 ←
      packed.desk.share_loop0_loop0 { start := 0#usize, «end» := group1.f } m
        all «class» nodes
    let s := alloc.vec.Vec.deref nodes1
    let s1 := alloc.vec.Vec.deref all
    let v ←
      packed.layout.weights moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
        count s1
    let table1 ← alloc.vec.Vec.push table v
    ok (cont (iter1, table1))

/-- [moulin_majority::packed::desk::share]: loop 0:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.share_loop0
  (iter : core.ops.range.Range Std.Usize) (group1 : group.Group)
  (count : Std.Usize) (m : Std.Usize)
  (all : alloc.vec.Vec moulin_core.field.Fp)
  (table : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)))
  :
  Result (group.Group × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp))))
  := do
  loop
    (fun (iter1, table1) => packed.desk.share_loop0.body group1 count m all
      iter1 table1)
    (iter, table)

/-- [moulin_majority::packed::desk::share]: loop body 3:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.share_loop1_loop0.body
  (group1 : group.Group) (count : Std.Usize) (y : Slice moulin_core.field.Fp)
  (m : Std.Usize)
  (table : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)))
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (group.Group × (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (group1, points))
  | some g =>
    let i ← packed.layout.rank j g m
    if i >= group1.f
    then
      let i1 ← g % m
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))) table i1
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec moulin_core.field.Fp)) v j
      let s := alloc.vec.Vec.deref v1
      let i2 ← count * g
      let i3 ← g + 1#usize
      let i4 ← count * i3
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fp) y
          { start := i2, «end» := i4 }
      let f ← moulin_core.field.Fp.dot s s1
      let points1 ← alloc.vec.Vec.push points f
      ok (cont (iter1, points1))
    else ok (cont (iter1, points))

/-- [moulin_majority::packed::desk::share]: loop 3:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.share_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (group1 : group.Group)
  (count : Std.Usize) (y : Slice moulin_core.field.Fp) (m : Std.Usize)
  (table : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)))
  (j : Std.Usize) (points : alloc.vec.Vec moulin_core.field.Fp) :
  Result (group.Group × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, points1) => packed.desk.share_loop1_loop0.body group1 count y
      m table j iter1 points1)
    (iter, points)

/-- [moulin_majority::packed::desk::share]: loop body 2:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.desk.share_loop1.body
  (count : Std.Usize) (y : Slice moulin_core.field.Fp)
  (side : alloc.vec.Vec Std.Usize) (m : Std.Usize)
  (table : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)))
  (iter : core.ops.range.Range Std.Usize) (group1 : group.Group)
  (given : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × group.Group × (Slice
    (alloc.vec.Vec Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done given)
  | some j =>
    let i := Slice.len y
    let i1 ← i / count
    let points := alloc.vec.Vec.with_capacity moulin_core.field.Fp i1
    let i2 := Slice.len y
    let i3 ← i2 / count
    let (group2, points1) ←
      packed.desk.share_loop1_loop0 { start := 0#usize, «end» := i3 } group1
        count y m table j points
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        side j
    let (v, index_mut_back) ← Slice.index_mut_usize given i4
    let s := alloc.vec.Vec.deref points1
    let v1 ←
      moulin_core.pack.write_values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
    let s1 := alloc.vec.Vec.deref v1
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s1
    let s2 := index_mut_back v2
    ok (cont (iter1, group2, s2))

/-- [moulin_majority::packed::desk::share]: loop 2:
    Source: 'moulin/majority/src/packed/desk.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.desk.share_loop1
  (iter : core.ops.range.Range Std.Usize) (group1 : group.Group)
  (count : Std.Usize) (y : Slice moulin_core.field.Fp)
  (given : Slice (alloc.vec.Vec Std.U8)) (side : alloc.vec.Vec Std.Usize)
  (m : Std.Usize)
  (table : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)))
  :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, group2, given1) => packed.desk.share_loop1.body count y side m
      table iter1 group2 given1)
    (iter, group1, given)

/-- [moulin_majority::packed::desk::share]:
    Source: 'moulin/majority/src/packed/desk.rs' -/
def _root_.moulin_majority.packed.desk.share
  (group1 : group.Group) (l : packed.layout.Layout) (v : Std.Usize)
  (count : Std.Usize) (y : Slice moulin_core.field.Fp)
  (given : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let (side, _) ← packed.layout.Layout.side l group1 v
  let m := alloc.vec.Vec.len side
  let s := alloc.vec.Vec.deref side
  let v1 ← group.Group.points group1 s
  let s1 := alloc.vec.Vec.deref v1
  let all ←
    moulin_core.shamir.numbers
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1
  let (group2, table) ←
    packed.desk.share_loop0 { start := 0#usize, «end» := m } group1 count m all
      (alloc.vec.Vec.new (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)))
  packed.desk.share_loop1 { start := 0#usize, «end» := m } group2 count y given
    side m table

/-- [moulin_majority::packed::desk::{moulin_majority::packed::desk::Desk}::give]:
    Source: 'moulin/majority/src/packed/desk.rs' -/
def _root_.moulin_majority.packed.desk.Desk.give
  (self : packed.desk.Desk) (e : prepare.Early) (n : Std.Usize)
  (messages : Slice wire.Cut) :
  Result ((Option ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))) × packed.desk.Desk)
  := do
  match self.layout with
  | none =>
    ok (some (alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new (alloc.vec.Vec
      Std.U8)), self)
  | some l =>
    if n >= 2#usize
    then
      if n <= 11#usize
      then
        let i ← group.Group.size e.ch.group
        let given ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
            (alloc.vec.Vec.new Std.U8) i
        if n = 2#usize
        then
          let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut given)
          let (self1, s1) ← packed.desk.Desk.deal self e l messages s
          let given1 := deref_mut_back s1
          ok (some (alloc.vec.Vec.new Std.U8, given1), self1)
        else
          let values ← packed.desk.Desk.read self e l n messages
          if n = 11#usize
          then
            let s := alloc.vec.Vec.deref values
            let v ←
              moulin_core.pack.write_values
                moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
            ok (some (v, given), self)
          else
            if n = 3#usize
            then
              let s := alloc.vec.Vec.deref values
              let o ← packed.desk.roots s
              let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
              match cf with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let (l1, l2, lead) ←
                  if n = 6#usize
                  then do
                       let lead1 ← l.k * l.b
                       ok (l, l, lead1)
                  else ok (l, l, 0#usize)
                let s1 ←
                  alloc.vec.Vec.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice
                    moulin_core.field.Fp) val { start := lead }
                let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut given)
                let s3 ← packed.desk.share e.ch.group l2 0#usize l2.k s1 s2
                let (self1, given1) ←
                  if n = 6#usize
                  then
                    do
                    let s4 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexRangeToUsizeSlice
                        moulin_core.field.Fp) val { «end» := lead }
                    let given2 := deref_mut_back s3
                    let (s5, deref_mut_back1) ←
                      lift (alloc.vec.Vec.deref_mut given2)
                    let s6 ←
                      packed.desk.share e.ch.group l2 1#usize 1#usize s4 s5
                    let s7 := alloc.vec.Vec.deref val
                    let self2 ←
                      packed.desk.Desk.round_nonces
                        { self with layout := (some l1) } e l2 s7
                    let given3 := deref_mut_back1 s6
                    ok (self2, given3)
                  else
                    let given2 := deref_mut_back s3
                    ok ({ self with layout := (some l1) }, given2)
                ok (some (alloc.vec.Vec.new Std.U8, given1), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let o1 ←
                  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                    ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec
                    Std.U8))) residual
                ok (o1, self)
            else
              let val ←
                if n = 5#usize
                then
                  do
                  let (s, deref_mut_back) ←
                    lift (alloc.vec.Vec.deref_mut values)
                  let s1 ← packed.desk.mix_units l s
                  ok (deref_mut_back s1)
                else ok values
              let (l1, l2, lead) ←
                if n = 6#usize
                then do
                     let lead1 ← l.k * l.b
                     ok (l, l, lead1)
                else ok (l, l, 0#usize)
              let s ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice
                  moulin_core.field.Fp) val { start := lead }
              let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut given)
              let s2 ← packed.desk.share e.ch.group l2 0#usize l2.k s s1
              let (self1, given1) ←
                if n = 6#usize
                then
                  do
                  let s3 ←
                    alloc.vec.Vec.index
                      (core.slice.index.SliceIndexRangeToUsizeSlice
                      moulin_core.field.Fp) val { «end» := lead }
                  let given2 := deref_mut_back s2
                  let (s4, deref_mut_back1) ←
                    lift (alloc.vec.Vec.deref_mut given2)
                  let s5 ←
                    packed.desk.share e.ch.group l2 1#usize 1#usize s3 s4
                  let s6 := alloc.vec.Vec.deref val
                  let self2 ←
                    packed.desk.Desk.round_nonces
                      { self with layout := (some l1) } e l2 s6
                  let given3 := deref_mut_back1 s5
                  ok (self2, given3)
                else
                  let given2 := deref_mut_back s2
                  ok ({ self with layout := (some l1) }, given2)
              ok (some (alloc.vec.Vec.new Std.U8, given1), self1)
      else
        ok (some (alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new (alloc.vec.Vec
          Std.U8)), self)
    else
      ok (some (alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new (alloc.vec.Vec
        Std.U8)), self)

end moulin_majority
